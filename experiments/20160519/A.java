interface Z {}
interface E<x> {}
interface L0<x> {}
interface L1<x> {}

class cZ implements Z {
  static cZ Start;
  cE<? super Z> E() { return null; }
  cL0<? super Z> L0() { return null; }
  cL1<? super Z> L1() { return null; }
}
class cE<x> implements E<x> {
  cE<? super E<x>> E() { return null; }
  cL0<? super E<x>> L0() { return null; }
  cL1<? super E<x>> L1() { return null; }
}
class cL0<x> implements L0<x> {
  cE<? super L0<x>> E() { return null; }
  cL0<? super L0<x>> L0() { return null; }
  cL1<? super L0<x>> L1() { return null; }
}
class cL1<x> implements L1<x> {
  cE<? super L1<x>> E() { return null; }
  cL0<? super L1<x>> L0() { return null; }
  cL1<? super L1<x>> L1() { return null; }
}

public class A {
  void f() {
    Z x0 = cZ.Start;
    L0<?> x1 = cZ.Start.L0();
    L1<?> x2 = cZ.Start.L0().L1().L0().L1().L1().L1().L0().L1();
  }
}
