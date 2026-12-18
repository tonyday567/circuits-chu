{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | Set-based Chu connectives and their two-legged structural morphisms.
-- Tensor and par pairings are defined on law-abiding 'ChuTensorNeg' and
-- 'ChuParPos' values; their public constructors remain raw so countermodels
-- can be expressed.  The oracles enumerate only values satisfying the
-- respective bilinear equation.
module Circuit.Chu.Set
  ( ChuTensorNeg (..),
    ChuParPos (..),
    ChuUnit (..),
    ChuTensor (..),
    ChuDual (..),
    ChuLolli (..),
    ChuWith (..),
    ChuPlus (..),
    ChuPar (..),
    ChuTop (..),
    ChuZero (..),
    tensorChuObj,
    parChuObj,
    lolliChuObj,
    withChuObj,
    oplusChuObj,
    topChuObj,
    zeroChuObj,
    chuUnitObj,
    chuBottomObj,
    tensorChu,
    parChu,
    unitlChu,
    unitlChuInv,
    unitrChu,
    unitrChuInv,
    swapChu,
    assocChu,
    assocChuInv,
    slideChu,
    unitlParChu,
    unitlParChuInv,
    unitrParChu,
    unitrParChuInv,
    assocParChu,
    assocParChuInv,
    swapParChu,
    dnUnitChu,
    dnCounitChu,
    evalChu,
    curryChu,
    uncurryChu,
    proj1Chu,
    proj2Chu,
    inj1Chu,
    inj2Chu,
    unitTopChu,
    unitZeroChu,
    pairChu,
    copairChu,
    withTopLChu,
    withTopLInvChu,
    withTopRChu,
    withTopRInvChu,
    zeroPlusLChu,
    zeroPlusLInvChu,
    zeroPlusRChu,
    zeroPlusRInvChu,
  )
where

import Circuit.Category (Category (..))
import Circuit.Chu.Core
import Circuit.Linear (Bot)
import Circuit.Tensor (Unit)
import Data.Void (Void, absurd)
import Prelude hiding (curry, id, uncurry, (.))
import Prelude qualified as Pre

-- | A raw tensor-negative pair.  It belongs to the tensor carrier exactly
-- when @eA(a,g c) = eB(c,f a)@ for every positive @a@ and @c@.
data ChuTensorNeg a b c d = ChuTensorNeg
  { ctnForward :: a -> d,
    ctnBackward :: c -> b
  }

-- | A raw par-positive pair.  It belongs to the par carrier exactly when
-- @eA(g d,b) = eB(f b,d)@ for every negative @b@ and @d@.
data ChuParPos a b c d = ChuParPos
  { cppForward :: b -> c,
    cppBackward :: d -> a
  }

tensorChuObj ::
  (Eq r) =>
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  ChuObj (,) r (->) (a, c) (ChuTensorNeg a b c d)
tensorChuObj (ChuObj r) (ChuObj s) = ChuObj $ \((x, y), ChuTensorNeg f g) ->
  let lhs = r (x, g y)
      rhs = s (y, f x)
   in if lhs == rhs then lhs else error "tensorChuObj: non-bilinear tensor negative"

parChuObj ::
  (Eq r) =>
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  ChuObj (,) r (->) (ChuParPos a b c d) (b, d)
parChuObj (ChuObj r) (ChuObj s) = ChuObj $ \(ChuParPos f g, (x, y)) ->
  let lhs = r (g y, x)
      rhs = s (f x, y)
   in if lhs == rhs then lhs else error "parChuObj: non-bilinear par positive"

lolliChuObj ::
  (Eq r) =>
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  ChuObj (,) r (->) (ChuParPos b a c d) (a, d)
lolliChuObj a b = parChuObj (negateChu a) b

withChuObj ::
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  ChuObj (,) r (->) (a, c) (Either b d)
withChuObj (ChuObj eA) (ChuObj eB) = ChuObj $ \((x, y), q) ->
  case q of
    Left b -> eA (x, b)
    Right d -> eB (y, d)

oplusChuObj ::
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  ChuObj (,) r (->) (Either a c) (b, d)
oplusChuObj (ChuObj eA) (ChuObj eB) = ChuObj $ \(q, (x, y)) ->
  case q of
    Left a -> eA (a, x)
    Right c -> eB (c, y)

topChuObj :: ChuObj (,) r (->) () Void
topChuObj = ChuObj (absurd . snd)

zeroChuObj :: ChuObj (,) r (->) Void ()
zeroChuObj = ChuObj (absurd . fst)

chuUnitObj :: ChuObj (,) r (->) () r
chuUnitObj = ChuObj snd

chuBottomObj :: ChuObj (,) r (->) r ()
chuBottomObj = ChuObj fst

data ChuUnit r = ChuUnit

instance ChuObject r (ChuUnit r) where
  type ChuPos (ChuUnit r) = ()
  type ChuNeg (ChuUnit r) = r
  chuObject = chuUnitObj

data ChuTensor r a b = ChuTensor

type instance Unit (ChuTensor r) = ChuUnit r

instance (Eq r, ChuObject r a, ChuObject r b) => ChuObject r (ChuTensor r a b) where
  type ChuPos (ChuTensor r a b) = (ChuPos a, ChuPos b)
  type ChuNeg (ChuTensor r a b) = ChuTensorNeg (ChuPos a) (ChuNeg a) (ChuPos b) (ChuNeg b)
  chuObject = tensorChuObj (chuObject @r @a) (chuObject @r @b)

data ChuDual r a = ChuNeg

instance (ChuObject r a) => ChuObject r (ChuDual r a) where
  type ChuPos (ChuDual r a) = ChuNeg a
  type ChuNeg (ChuDual r a) = ChuPos a
  chuObject = negateChu (chuObject @r @a)

data ChuLolli r a b = ChuLolli

instance (Eq r, ChuObject r a, ChuObject r b) => ChuObject r (ChuLolli r a b) where
  type ChuPos (ChuLolli r a b) = ChuParPos (ChuNeg a) (ChuPos a) (ChuPos b) (ChuNeg b)
  type ChuNeg (ChuLolli r a b) = (ChuPos a, ChuNeg b)
  chuObject = lolliChuObj (chuObject @r @a) (chuObject @r @b)

data ChuWith r a b = ChuWith

instance (ChuObject r a, ChuObject r b) => ChuObject r (ChuWith r a b) where
  type ChuPos (ChuWith r a b) = (ChuPos a, ChuPos b)
  type ChuNeg (ChuWith r a b) = Either (ChuNeg a) (ChuNeg b)
  chuObject = withChuObj (chuObject @r @a) (chuObject @r @b)

data ChuPlus r a b = ChuPlus

instance (ChuObject r a, ChuObject r b) => ChuObject r (ChuPlus r a b) where
  type ChuPos (ChuPlus r a b) = Either (ChuPos a) (ChuPos b)
  type ChuNeg (ChuPlus r a b) = (ChuNeg a, ChuNeg b)
  chuObject = oplusChuObj (chuObject @r @a) (chuObject @r @b)

data ChuPar r a b = ChuPar

type instance Bot (ChuPar r) = ChuDual r (ChuUnit r)

instance (Eq r, ChuObject r a, ChuObject r b) => ChuObject r (ChuPar r a b) where
  type ChuPos (ChuPar r a b) = ChuParPos (ChuPos a) (ChuNeg a) (ChuPos b) (ChuNeg b)
  type ChuNeg (ChuPar r a b) = (ChuNeg a, ChuNeg b)
  chuObject = parChuObj (chuObject @r @a) (chuObject @r @b)

data ChuTop r = ChuTop

instance ChuObject r (ChuTop r) where
  type ChuPos (ChuTop r) = ()
  type ChuNeg (ChuTop r) = Void
  chuObject = topChuObj

data ChuZero r = ChuZero

instance ChuObject r (ChuZero r) where
  type ChuPos (ChuZero r) = Void
  type ChuNeg (ChuZero r) = ()
  chuObject = zeroChuObj

-- | Parallel composition of raw adjoint pairs, exposed on the single
-- object-indexed arrow path.
tensorChu :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c, ChuObject r d) => Chu r a b -> Chu r c d -> Chu r (ChuTensor r a c) (ChuTensor r b d)
tensorChu (Chu (ChuMorphism fPos fNeg)) (Chu (ChuMorphism gPos gNeg)) =
  Chu $
    ChuMorphism
      (\(x, y) -> (fPos x, gPos y))
      (\(ChuTensorNeg h k) -> ChuTensorNeg (gNeg . h . fPos) (fNeg . k . gPos))

parChu :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c, ChuObject r d) => Chu r a b -> Chu r c d -> Chu r (ChuPar r a c) (ChuPar r b d)
parChu (Chu (ChuMorphism fPos fNeg)) (Chu (ChuMorphism gPos gNeg)) =
  Chu $
    ChuMorphism
      (\(ChuParPos h k) -> ChuParPos (gPos . h . fNeg) (fPos . k . gNeg))
      (\(x, y) -> (fNeg x, gNeg y))

unitlChu :: forall r a. (Eq r, ChuObject r a) => Chu r (ChuTensor r (ChuUnit r) a) a
unitlChu =
  case chuObject @r @a of
    ChuObj e -> Chu $ ChuMorphism snd (\b -> ChuTensorNeg (const b) (\a -> e (a, b)))

unitlChuInv :: (Eq r, ChuObject r a) => Chu r a (ChuTensor r (ChuUnit r) a)
unitlChuInv = Chu $ ChuMorphism ((),) (\(ChuTensorNeg f _) -> f ())

unitrChu :: forall r a. (Eq r, ChuObject r a) => Chu r (ChuTensor r a (ChuUnit r)) a
unitrChu =
  case chuObject @r @a of
    ChuObj e -> Chu $ ChuMorphism fst (\b -> ChuTensorNeg (\a -> e (a, b)) (const b))

unitrChuInv :: (Eq r, ChuObject r a) => Chu r a (ChuTensor r a (ChuUnit r))
unitrChuInv = Chu $ ChuMorphism (,()) (\(ChuTensorNeg _ g) -> g ())

swapChu :: (Eq r, ChuObject r a, ChuObject r b) => Chu r (ChuTensor r a b) (ChuTensor r b a)
swapChu = Chu $ ChuMorphism (\(x, y) -> (y, x)) (\(ChuTensorNeg h k) -> ChuTensorNeg k h)

assocChu :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c) => Chu r (ChuTensor r (ChuTensor r a b) c) (ChuTensor r a (ChuTensor r b c))
assocChu =
  Chu $
    ChuMorphism
      (\((x, y), z) -> (x, (y, z)))
      ( \(ChuTensorNeg h k) ->
          ChuTensorNeg
            (\(x, y) -> ctnForward (h x) y)
            (\z -> ChuTensorNeg (\x -> ctnBackward (h x) z) (\y -> k (y, z)))
      )

assocChuInv :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c) => Chu r (ChuTensor r a (ChuTensor r b c)) (ChuTensor r (ChuTensor r a b) c)
assocChuInv =
  Chu $
    ChuMorphism
      (\(x, (y, z)) -> ((x, y), z))
      ( \(ChuTensorNeg f g) ->
          ChuTensorNeg
            (\x -> ChuTensorNeg (\y -> f (x, y)) (\z -> ctnForward (g z) x))
            (\(y, z) -> ctnBackward (g z) y)
      )

slideChu :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c) => Chu r (ChuTensor r a (ChuTensor r b c)) (ChuTensor r b (ChuTensor r a c))
slideChu =
  Chu $
    ChuMorphism
      (\(x, (y, z)) -> (y, (x, z)))
      ( \(ChuTensorNeg h k) ->
          ChuTensorNeg
            (\x -> ChuTensorNeg (\y -> ctnForward (h y) x) (\z -> k (x, z)))
            (\(y, z) -> ctnBackward (h y) z)
      )

dnUnitChu :: (ChuObject r a) => Chu r a (ChuDual r (ChuDual r a))
dnUnitChu = Chu idChu

dnCounitChu :: (ChuObject r a) => Chu r (ChuDual r (ChuDual r a)) a
dnCounitChu = Chu idChu

unitlParChu :: (Eq r, ChuObject r a) => Chu r (ChuPar r (ChuDual r (ChuUnit r)) a) a
unitlParChu = Chu $ ChuMorphism (\q -> cppForward q ()) (\d -> ((), d))

unitlParChuInv :: forall r a. (Eq r, ChuObject r a) => Chu r a (ChuPar r (ChuDual r (ChuUnit r)) a)
unitlParChuInv =
  case chuObject @r @a of
    ChuObj e ->
      Chu $
        ChuMorphism
          (\x -> ChuParPos (const x) (\d -> e (x, d)))
          snd

unitrParChu :: (Eq r, ChuObject r a) => Chu r (ChuPar r a (ChuDual r (ChuUnit r))) a
unitrParChu = Chu $ ChuMorphism (\q -> cppBackward q ()) (\d -> (d, ()))

unitrParChuInv :: forall r a. (Eq r, ChuObject r a) => Chu r a (ChuPar r a (ChuDual r (ChuUnit r)))
unitrParChuInv =
  case chuObject @r @a of
    ChuObj e ->
      Chu $
        ChuMorphism
          (\x -> ChuParPos (\d -> e (x, d)) (const x))
          fst

assocParChu :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c) => Chu r (ChuPar r (ChuPar r a b) c) (ChuPar r a (ChuPar r b c))
assocParChu =
  Chu $
    ChuMorphism
      ( \p ->
          ChuParPos
            ( \x ->
                ChuParPos
                  (\y -> cppForward p (x, y))
                  (\z -> cppForward (cppBackward p z) x)
            )
            (\(y, z) -> cppBackward (cppBackward p z) y)
      )
      (\(x, (y, z)) -> ((x, y), z))

assocParChuInv :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c) => Chu r (ChuPar r a (ChuPar r b c)) (ChuPar r (ChuPar r a b) c)
assocParChuInv =
  Chu $
    ChuMorphism
      ( \q ->
          ChuParPos
            (\(x, y) -> cppForward (cppForward q x) y)
            ( \z ->
                ChuParPos
                  (\x -> cppBackward (cppForward q x) z)
                  (\y -> cppBackward q (y, z))
            )
      )
      (\((x, y), z) -> (x, (y, z)))

swapParChu :: (Eq r, ChuObject r a, ChuObject r b) => Chu r (ChuPar r a b) (ChuPar r b a)
swapParChu = Chu $ ChuMorphism (\(ChuParPos f g) -> ChuParPos g f) (\(x, y) -> (y, x))

evalChu :: (Eq r, ChuObject r a, ChuObject r b) => Chu r (ChuTensor r a (ChuLolli r a b)) b
evalChu =
  Chu $
    ChuMorphism
      (\(x, m) -> cppForward m x)
      (\d -> ChuTensorNeg (\x -> (x, d)) (\m -> cppBackward m d))

curryChu :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c) => Chu r (ChuTensor r a b) c -> Chu r a (ChuLolli r b c)
curryChu (Chu (ChuMorphism fPos fNeg)) =
  Chu $
    ChuMorphism
      (\x -> ChuParPos (\y -> fPos (x, y)) (\z -> ctnForward (fNeg z) x))
      (\(y, z) -> ctnBackward (fNeg z) y)

uncurryChu :: (Eq r, ChuObject r a, ChuObject r b, ChuObject r c) => Chu r a (ChuLolli r b c) -> Chu r (ChuTensor r a b) c
uncurryChu (Chu (ChuMorphism gPos gNeg)) =
  Chu $
    ChuMorphism
      (\(x, y) -> cppForward (gPos x) y)
      (\z -> ChuTensorNeg (\x -> cppBackward (gPos x) z) (\y -> gNeg (y, z)))

proj1Chu :: (ChuObject r a, ChuObject r b) => Chu r (ChuWith r a b) a
proj1Chu = Chu $ ChuMorphism fst Left

proj2Chu :: (ChuObject r a, ChuObject r b) => Chu r (ChuWith r a b) b
proj2Chu = Chu $ ChuMorphism snd Right

inj1Chu :: (ChuObject r a, ChuObject r b) => Chu r a (ChuPlus r a b)
inj1Chu = Chu $ ChuMorphism Left fst

inj2Chu :: (ChuObject r a, ChuObject r b) => Chu r b (ChuPlus r a b)
inj2Chu = Chu $ ChuMorphism Right snd

unitTopChu :: (ChuObject r a) => Chu r a (ChuTop r)
unitTopChu = Chu $ ChuMorphism (const ()) absurd

unitZeroChu :: (ChuObject r a) => Chu r (ChuZero r) a
unitZeroChu = Chu $ ChuMorphism absurd (const ())

pairChu :: (ChuObject r a, ChuObject r b, ChuObject r c) => Chu r c a -> Chu r c b -> Chu r c (ChuWith r a b)
pairChu (Chu (ChuMorphism fPos fNeg)) (Chu (ChuMorphism gPos gNeg)) =
  Chu $ ChuMorphism (\c -> (fPos c, gPos c)) (either fNeg gNeg)

copairChu :: (ChuObject r a, ChuObject r b, ChuObject r c) => Chu r a c -> Chu r b c -> Chu r (ChuPlus r a b) c
copairChu (Chu (ChuMorphism fPos fNeg)) (Chu (ChuMorphism gPos gNeg)) =
  Chu $ ChuMorphism (either fPos gPos) (\d -> (fNeg d, gNeg d))

withTopRChu :: (ChuObject r a) => Chu r a (ChuWith r a (ChuTop r))
withTopRChu = Chu $ ChuMorphism (,()) (either id absurd)

withTopRInvChu :: (ChuObject r a) => Chu r (ChuWith r a (ChuTop r)) a
withTopRInvChu = Chu $ ChuMorphism fst Left

withTopLChu :: (ChuObject r a) => Chu r a (ChuWith r (ChuTop r) a)
withTopLChu = Chu $ ChuMorphism ((),) (either absurd id)

withTopLInvChu :: (ChuObject r a) => Chu r (ChuWith r (ChuTop r) a) a
withTopLInvChu = Chu $ ChuMorphism snd Right

zeroPlusLChu :: (ChuObject r a) => Chu r a (ChuPlus r (ChuZero r) a)
zeroPlusLChu = Chu $ ChuMorphism Right snd

zeroPlusLInvChu :: (ChuObject r a) => Chu r (ChuPlus r (ChuZero r) a) a
zeroPlusLInvChu = Chu $ ChuMorphism (either absurd id) ((),)

zeroPlusRChu :: (ChuObject r a) => Chu r a (ChuPlus r a (ChuZero r))
zeroPlusRChu = Chu $ ChuMorphism Left fst

zeroPlusRInvChu :: (ChuObject r a) => Chu r (ChuPlus r a (ChuZero r)) a
zeroPlusRInvChu = Chu $ ChuMorphism (either id absurd) (,())
