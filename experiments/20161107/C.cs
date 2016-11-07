interface Z {}
interface N<in x> {}
interface L<in x> {}
interface Qlr<in x> {}
interface Qrl<in x> {}
interface E<in x> :
  Qlr<N<Qr<E<E<x>>>>>,
  Qrl<N<Ql<E<E<x>>>>> {}
interface Ql<in x> :
  L<N<Ql<L<N<x>>>>>,
  E<Qlr<N<x>>> {}
interface Qr<in x> :
  L<N<Qr<L<N<x>>>>>,
  E<Qrl<N<x>>> {}
class DoIt {
  L<N<L<N<L<N<E<E<Z>>>>>>>>
  doit(Qr<E<E<Z>>> v) {return v;}
  static void Main() {}
}
