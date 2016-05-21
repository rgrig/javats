#!/usr/bin/python3

from string import ascii_lowercase
import sys

L = { '0' : 'a', '1' : 'b' }
D = { 'L' : 'Left', 'R' : 'Right' } # stay??

state_names = dict()

delta = [x.split() for x in sys.stdin.readlines()]
for oq, _, o0nl, o0d, o0nq, o1nl, o1d, o1nq in delta:
  state_names[oq] = ''
  state_names[o0nq] = ''
  state_names[o1nq] = ''
k, n = 0, 1
while n < len(state_names):
  k += 1
  n *= len(ascii_lowercase)
all_names = list(state_names.keys())
for i in range(len(all_names)):
  if all_names[i] == '!ENTRY':
    new_name = 'start'
  else:
    new_name = ''
    ii = i
    for j in range(k):
      new_name += ascii_lowercase[ii % len(ascii_lowercase)]
      ii //= len(ascii_lowercase)
  state_names[all_names[i]] = new_name
sys.stdout.write('States {\n')
for q in state_names.values():
  sys.stdout.write('  {}\n'.format(q))
sys.stdout.write('}\n')
sys.stdout.write('Alphabet { a b }\n')
sys.stdout.write('Transitions {\n')
for oq, _, o0nl, o0d, o0nq, o1nl, o1d, o1nq in delta:
  if o0nq == 'HALT':
    sys.stdout.write('  {} {} -> Halt\n'.format(state_names[oq], 'a'))
    sys.stdout.write('  {} {} -> Halt\n'.format(state_names[oq], 'hash'))
  else:
    sys.stdout.write('  {} {} -> {} {} {}\n'.format(
      state_names[oq], 'a', state_names[o0nq], L[o0nl], D[o0d]))
    sys.stdout.write('  {} {} -> {} {} {}\n'.format(
      state_names[oq], 'hash', state_names[o0nq], L[o0nl], D[o0d]))
  if o1nq == 'HALT':
    sys.stdout.write('  {} {} -> Halt\n'.format(state_names[oq], 'b'))
  else:
    sys.stdout.write('  {} {} -> {} {} {}\n'.format(
      state_names[oq], 'b', state_names[o1nq], L[o1nl], D[o1d]))
sys.stdout.write('}\n')
