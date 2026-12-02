#!/usr/bin/env python3
# Renders the class table of direct.tex as Java, for random Turing machines,
# and checks that javac accepts the query exactly when the machine halts.
# The programs go to NN-halt/Main.java and NN-loop/Main.java, next to this script.
# On the looping machines, javac is expected to fail by running out of stack.

import os, random, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

def flip(d): return 'L' if d == 'R' else 'R'

# (subclass, superclass) -> (w, open): the rule `sub x <:: super w x` if open,
# and `sub x <:: super w Z` otherwise. The blank is None, and L_None is L_#.
def table(Q, Sigma, delta, halt):
    rules = {}
    for d in 'LR':
        for q in Q:
            for a in Sigma + [None]:
                if q == halt:
                    rules[('Q', d, q), ('L', a)] = (['A'], False)
                    continue
                q2, b, mv = delta[q, a]
                if mv == d:     w = ['C', ('Q', d, q2), ('L', b), 'P']
                elif mv == 'S': w = [('S', flip(d), q2), 'N', ('L', b), 'P']
                else:           w = [('T', flip(d), q2, b), 'N']
                rules[('Q', d, q), ('L', a)] = (w, True)
    for pad, end in ('P', []), ('E', [('L', None), 'E']):
        rules[pad, 'C'] = (end, True)
        rules[pad, 'A'] = ([], False)
        for d in 'LR':
            for q in Q:
                rules[pad, ('S', d, q)] = (['N', ('Q', d, q)] + end, True)
                for b in Sigma:
                    rules[pad, ('T', d, q, b)] = (['N', ('Q', d, q), ('L', b), 'P'] + end, True)
    return rules

def name(c):
    if isinstance(c, str): return c
    if c[0] == 'L': return 'Lhash' if c[1] is None else 'L' + c[1]
    return c[0] + ''.join(map(str, c[1:]))

def ty(w, tail):
    for c in reversed(w): tail = f'{name(c)}<? super {tail}>'
    return tail

# Java does not allow a wildcard as the argument of a superinterface.
def supertype(d, w, tail):
    arg = f'{name(w[0])}<? super {ty(w[1:], tail)}>' if w else tail
    return f'{name(d)}<{arg}>'

def enc(cells):
    return [c for a in cells for c in (('L', a), 'P')] + [('L', None), 'E']

def java(Q, Sigma, delta, halt, init, tape):
    rules = table(Q, Sigma, delta, halt)
    classes, supers = set(), {}
    for (c, d), (w, open_) in rules.items():
        classes |= {c, d, *w}
        supers.setdefault(c, []).append(supertype(d, w, 'x' if open_ else 'Z'))
    out = ['interface Z {}']
    for c in sorted(classes, key=name):
        ext = ' extends\n  ' + ',\n  '.join(supers[c]) if c in supers else ''
        out.append(f'interface {name(c)}<x>{ext} {{}}')
    out.append('class Main {\n  %s\n  doit(%s v) {return v;}\n}'
        % (ty(enc([]), 'Z'), ty([('Q', 'L', init)] + enc(tape), 'Z')))
    return '\n'.join(out) + '\n'

# Returns the number of steps to the halt state (None if more than `limit`)
# and the set of moves made.
def run(delta, halt, init, tape, limit):
    q, left, cur, right = init, [], None, list(tape)
    moves = set()
    for steps in range(limit):
        if q == halt: return steps, moves
        q, b, mv = delta[q, cur]
        moves.add(mv)
        if mv == 'S': cur = b
        elif mv == 'L':
            right = [b] + right
            cur, left = (left[0], left[1:]) if left else (None, [])
        else:
            left = [b] + left
            cur, right = (right[0], right[1:]) if right else (None, [])
    return None, moves

def javac(path):
    with tempfile.TemporaryDirectory() as out:
        r = subprocess.run(['javac', '-d', out, path], capture_output=True, text=True)
    return r.returncode == 0, r.stdout + r.stderr

random.seed(7)
Q, Sigma, init, halt = [0, 1, 2], ['a', 'b'], 0, 2
wanted = {'halt': 6, 'loop': 4}
k = 0
while any(wanted.values()):
    delta = {(q, a): (random.choice(Q), random.choice(Sigma), random.choice('LSR'))
        for q in Q for a in Sigma + [None]}
    tape = [random.choice(Sigma) for _ in range(random.randint(0, 3))]
    steps, moves = run(delta, halt, init, tape, 3000)
    kind = 'loop' if steps is None else 'halt'
    # Keep only the halting runs that are long enough and make all three moves.
    if kind == 'halt' and (steps < 8 or len(moves) < 3): continue
    if not wanted[kind]: continue
    wanted[kind] -= 1
    k += 1
    path = os.path.join(HERE, f'{k:02d}-{kind}', 'Main.java')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f: f.write(java(Q, Sigma, delta, halt, init, tape))
    ok, msg = javac(path)
    print(f'{k:02d} {kind}: steps={steps} tape={"".join(tape) or "-"}',
        'javac', 'accepts' if ok else 'rejects', msg.strip().split('\n')[0][:60])
    assert ok == (kind == 'halt'), msg
