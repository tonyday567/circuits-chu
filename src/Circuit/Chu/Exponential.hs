{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | Set-based exponential modalities.  The only numeric requirement is
-- NumHask's 'Additive' zero for the additive zero morphism into @?A@; no
-- package-local numeric prelude or unused semiring abstraction remains.
module Circuit.Chu.Exponential
  ( ChuBang (..),
    ChuWhyNot (..),
    bangChuObj,
    whyNotChuObj,
    copyChu,
    discardChu,
    mergeChu,
    unitBangChu,
    derelictChu,
    introduceChu,
    digChu,
    promoteChu,
    mergeWhyNotChu,
    unitWhyNotParChu,
    zeroWhyNotChu,
  )
where

import Circuit.Category (Category (id))
import Circuit.Chu.Core
import Circuit.Chu.Set
import NumHask.Algebra.Additive (Additive (zero))
import Prelude hiding (id)
import Prelude qualified as Pre

data ChuBang r a = ChuBang

instance (ChuObject r a) => ChuObject r (ChuBang r a) where
  type ChuPos (ChuBang r a) = ChuPos a
  type ChuNeg (ChuBang r a) = ChuPos a -> r
  chuObject = bangChuObj (chuObject @r @a)

data ChuWhyNot r a = ChuWhyNot

instance (ChuObject r a) => ChuObject r (ChuWhyNot r a) where
  type ChuPos (ChuWhyNot r a) = ChuNeg a -> r
  type ChuNeg (ChuWhyNot r a) = ChuNeg a
  chuObject = whyNotChuObj (chuObject @r @a)

-- | Positives are retained and negatives become all functionals into the
-- dualiser.  Original negatives embed by the pairing's transpose.
bangChuObj :: ChuObj (,) r (->) a b -> ChuObj (,) r (->) a (a -> r)
bangChuObj _ = ChuObj (\(x, f) -> f x)

whyNotChuObj :: ChuObj (,) r (->) a b -> ChuObj (,) r (->) (b -> r) b
whyNotChuObj a = negateChu (bangChuObj (negateChu a))

copyChu :: (Eq r, ChuObject r a) => Chu r (ChuBang r a) (ChuTensor r (ChuBang r a) (ChuBang r a))
copyChu = Chu $ ChuMorphism (\x -> (x, x)) (\n x -> ctnBackward n x x)

discardChu :: (ChuObject r a) => Chu r (ChuBang r a) (ChuUnit r)
discardChu = Chu $ ChuMorphism (const ()) const

mergeChu :: (Eq r, ChuObject r a, Monoid (ChuPos a)) => Chu r (ChuTensor r (ChuBang r a) (ChuBang r a)) (ChuBang r a)
mergeChu =
  Chu $
    ChuMorphism
      (Pre.uncurry (<>))
      (\k -> ChuTensorNeg (\x y -> k (x <> y)) (\y x -> k (x <> y)))

unitBangChu :: (ChuObject r a, Monoid (ChuPos a)) => Chu r (ChuUnit r) (ChuBang r a)
unitBangChu = Chu $ ChuMorphism (const mempty) (\k -> k mempty)

derelictChu :: forall r a. (ChuObject r a) => Chu r (ChuBang r a) a
derelictChu =
  case chuObject @r @a of
    ChuObj e -> Chu $ ChuMorphism id (\d a -> e (a, d))

introduceChu :: forall r a. (ChuObject r a) => Chu r a (ChuWhyNot r a)
introduceChu =
  case chuObject @r @a of
    ChuObj e -> Chu $ ChuMorphism (\x d -> e (x, d)) id

-- | In this Set model the positive and negative carriers of @!A@ and @!!A@
-- are definitionally equal, so digging is the identity on both legs.
digChu :: (ChuObject r a) => Chu r (ChuBang r a) (ChuBang r (ChuBang r a))
digChu = Chu idChu

promoteChu :: (Eq r, ChuObject r a, ChuObject r b) => Chu r (ChuTensor r (ChuBang r a) (ChuBang r b)) (ChuBang r (ChuWith r a b))
promoteChu =
  Chu $
    ChuMorphism
      id
      (\n -> ChuTensorNeg (\x y -> n (x, y)) (\y x -> n (x, y)))

mergeWhyNotChu :: (Eq r, ChuObject r a) => Chu r (ChuPar r (ChuWhyNot r a) (ChuWhyNot r a)) (ChuWhyNot r a)
mergeWhyNotChu = Chu $ ChuMorphism (\(ChuParPos _ g) x -> g x x) (\d -> (d, d))

unitWhyNotParChu :: (ChuObject r a) => Chu r (ChuDual r (ChuUnit r)) (ChuWhyNot r a)
unitWhyNotParChu = Chu $ ChuMorphism const (const ())

-- | Additive zero @I -> ?A@, using NumHask's actual 'zero'.
zeroWhyNotChu :: (ChuObject r a, Additive r) => Chu r (ChuUnit r) (ChuWhyNot r a)
zeroWhyNotChu = Chu $ ChuMorphism (const (const zero)) (const zero)
