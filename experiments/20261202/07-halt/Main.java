interface Z {}
interface A<x> {}
interface C<x> {}
interface E<x> extends
  C<Lhash<? super E<? super x>>>,
  A<Z>,
  SL0<N<? super QL0<? super Lhash<? super E<? super x>>>>>,
  TL0a<N<? super QL0<? super La<? super P<? super Lhash<? super E<? super x>>>>>>>,
  TL0b<N<? super QL0<? super Lb<? super P<? super Lhash<? super E<? super x>>>>>>>,
  SL1<N<? super QL1<? super Lhash<? super E<? super x>>>>>,
  TL1a<N<? super QL1<? super La<? super P<? super Lhash<? super E<? super x>>>>>>>,
  TL1b<N<? super QL1<? super Lb<? super P<? super Lhash<? super E<? super x>>>>>>>,
  SL2<N<? super QL2<? super Lhash<? super E<? super x>>>>>,
  TL2a<N<? super QL2<? super La<? super P<? super Lhash<? super E<? super x>>>>>>>,
  TL2b<N<? super QL2<? super Lb<? super P<? super Lhash<? super E<? super x>>>>>>>,
  SR0<N<? super QR0<? super Lhash<? super E<? super x>>>>>,
  TR0a<N<? super QR0<? super La<? super P<? super Lhash<? super E<? super x>>>>>>>,
  TR0b<N<? super QR0<? super Lb<? super P<? super Lhash<? super E<? super x>>>>>>>,
  SR1<N<? super QR1<? super Lhash<? super E<? super x>>>>>,
  TR1a<N<? super QR1<? super La<? super P<? super Lhash<? super E<? super x>>>>>>>,
  TR1b<N<? super QR1<? super Lb<? super P<? super Lhash<? super E<? super x>>>>>>>,
  SR2<N<? super QR2<? super Lhash<? super E<? super x>>>>>,
  TR2a<N<? super QR2<? super La<? super P<? super Lhash<? super E<? super x>>>>>>>,
  TR2b<N<? super QR2<? super Lb<? super P<? super Lhash<? super E<? super x>>>>>>> {}
interface La<x> {}
interface Lb<x> {}
interface Lhash<x> {}
interface N<x> {}
interface P<x> extends
  C<x>,
  A<Z>,
  SL0<N<? super QL0<? super x>>>,
  TL0a<N<? super QL0<? super La<? super P<? super x>>>>>,
  TL0b<N<? super QL0<? super Lb<? super P<? super x>>>>>,
  SL1<N<? super QL1<? super x>>>,
  TL1a<N<? super QL1<? super La<? super P<? super x>>>>>,
  TL1b<N<? super QL1<? super Lb<? super P<? super x>>>>>,
  SL2<N<? super QL2<? super x>>>,
  TL2a<N<? super QL2<? super La<? super P<? super x>>>>>,
  TL2b<N<? super QL2<? super Lb<? super P<? super x>>>>>,
  SR0<N<? super QR0<? super x>>>,
  TR0a<N<? super QR0<? super La<? super P<? super x>>>>>,
  TR0b<N<? super QR0<? super Lb<? super P<? super x>>>>>,
  SR1<N<? super QR1<? super x>>>,
  TR1a<N<? super QR1<? super La<? super P<? super x>>>>>,
  TR1b<N<? super QR1<? super Lb<? super P<? super x>>>>>,
  SR2<N<? super QR2<? super x>>>,
  TR2a<N<? super QR2<? super La<? super P<? super x>>>>>,
  TR2b<N<? super QR2<? super Lb<? super P<? super x>>>>> {}
interface QL0<x> extends
  La<SR2<? super N<? super Lb<? super P<? super x>>>>>,
  Lb<SR1<? super N<? super Lb<? super P<? super x>>>>>,
  Lhash<SR1<? super N<? super La<? super P<? super x>>>>> {}
interface QL1<x> extends
  La<TR1b<? super N<? super x>>>,
  Lb<C<? super QL1<? super La<? super P<? super x>>>>>,
  Lhash<SR2<? super N<? super La<? super P<? super x>>>>> {}
interface QL2<x> extends
  La<A<? super Z>>,
  Lb<A<? super Z>>,
  Lhash<A<? super Z>> {}
interface QR0<x> extends
  La<SL2<? super N<? super Lb<? super P<? super x>>>>>,
  Lb<SL1<? super N<? super Lb<? super P<? super x>>>>>,
  Lhash<SL1<? super N<? super La<? super P<? super x>>>>> {}
interface QR1<x> extends
  La<C<? super QR1<? super Lb<? super P<? super x>>>>>,
  Lb<TL1a<? super N<? super x>>>,
  Lhash<SL2<? super N<? super La<? super P<? super x>>>>> {}
interface QR2<x> extends
  La<A<? super Z>>,
  Lb<A<? super Z>>,
  Lhash<A<? super Z>> {}
interface SL0<x> {}
interface SL1<x> {}
interface SL2<x> {}
interface SR0<x> {}
interface SR1<x> {}
interface SR2<x> {}
interface TL0a<x> {}
interface TL0b<x> {}
interface TL1a<x> {}
interface TL1b<x> {}
interface TL2a<x> {}
interface TL2b<x> {}
interface TR0a<x> {}
interface TR0b<x> {}
interface TR1a<x> {}
interface TR1b<x> {}
interface TR2a<x> {}
interface TR2b<x> {}
class Main {
  Lhash<? super E<? super Z>>
  doit(QL0<? super La<? super P<? super La<? super P<? super Lb<? super P<? super Lhash<? super E<? super Z>>>>>>>>> v) {return v;}
}
