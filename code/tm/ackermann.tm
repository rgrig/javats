# builtin:
#   local vars (natural numbers only)
#   ++x
#   x == y
#   x > y
#   if else
#   halt
#   procedures & (recursive) calls

def succ(x):
  ++x
  return x

def pred(x):
  --x
  return x

def ack(m, n):
  if m == 0:
    return succ(n)
  if n == 0:
    return ack(pred(m), 1)
  else:
    --n
    return ack(pred(m), ack(m, pred(n-1)))

def main():
  if ack(2,2) > 10:
    halt
  main()
