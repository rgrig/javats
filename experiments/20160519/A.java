interface Z {
  E<? super Z> E();
  L0<? super Z> L0();
  L1<? super Z> L1();
}
interface E<x> {
  E<? super E<x>> E();
  L0<? super E<x>> L0();
  L1<? super E<x>> L1();
}
interface L0<x> {
  E<? super L0<x>> E();
  L0<? super L0<x>> L0();
  L1<? super L0<x>> L1();
}
interface L1<x> {
  E<? super L1<x>> E();
  L0<? super L1<x>> L0();
  L1<? super L1<x>> L1();
}

public class A {
  void f(Z Start) {
    L0<?> x1 = Start.L0();
    L1<?> x2 = Start.L0().L1().L0().L1().L1().L1().L0().L1();
  }
}
