interface Z {}
interface N<x> {}
interface L<x> {}
interface Qlr<x> {}
interface Qrl<x> {}
interface E<x> extends
  Qlr<N<Qr<E<E<x>>>>>,
  Qrl<N<Ql<E<E<x>>>>>
{}
interface Ql<x> extends
  L<N<Ql<L<N<x>>>>>,
  E<Qlr<N<x>>>
{}
interface Qr<x> extends
  L<N<Qr<L<N<x>>>>>,
  E<Qrl<N<x>>>
{}

class Y {
  void f() {
  }
}
