{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | Raw and checked Chu morphisms over a monoidal base category.
--
-- 'ChuMorphism' and 'Chu' deliberately expose raw adjoint pairs.  Their types
-- do not establish the adjoint equation.  'checkChu' is a finite Set boundary
-- that admits a pair into 'LawfulChu' only when that equation holds on the
-- supplied exhaustive carriers.  No status or marker instance substitutes for
-- this evidence.
module Circuit.Chu.Core
  ( ChuObj (..),
    negateChu,
    ChuMorphism (..),
    idChu,
    composeChu,
    chuLaw,
    chuLawAt,
    ChuObject (..),
    Chu (..),
    LawfulChu,
    checkChu,
    idLawfulChu,
    composeLawfulChu,
    lawfulChu,
    lawfulMorphism,
  )
where

import Circuit.Category (Category (..))
import Circuit.Tensor (Symmetric (..))
import Data.Kind (Type)
import Prelude hiding (id, (.))

-- | A pairing from a positive and a negative carrier into the dualiser.
newtype ChuObj t r arr a b = ChuObj
  { chuPair :: arr (t a b) r
  }

-- | Swap the carriers and the pairing through the symmetric braiding.
negateChu ::
  (Symmetric t arr) =>
  ChuObj t r arr a b ->
  ChuObj t r arr b a
negateChu (ChuObj e) = ChuObj (e . braid)

-- | A raw pair of base arrows with the polarities of a Chu morphism.
-- Constructing this value does not establish 'chuLaw'.
data ChuMorphism t r arr a b c d = ChuMorphism
  { chuForward :: arr a c,
    chuBackward :: arr d b
  }

idChu :: (Category arr) => ChuMorphism t r arr a b a b
idChu = ChuMorphism id id

composeChu ::
  (Category arr) =>
  ChuMorphism t r arr c d e f ->
  ChuMorphism t r arr a b c d ->
  ChuMorphism t r arr a b e f
composeChu (ChuMorphism f2 g2) (ChuMorphism f1 g1) =
  ChuMorphism (f2 . f1) (g1 . g2)

-- | The adjoint equation at one positive and one negative point.
chuLaw ::
  (Eq r) =>
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  ChuMorphism (,) r (->) a b c d ->
  a ->
  d ->
  Bool
chuLaw src tgt (ChuMorphism f g) a d =
  chuPair tgt (f a, d) == chuPair src (a, g d)

-- | 'chuLaw' observed through a probe when the dualiser lacks 'Eq'.
chuLawAt ::
  (Eq s) =>
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  ChuMorphism (,) r (->) a b c d ->
  a ->
  d ->
  (r -> s) ->
  Bool
chuLawAt src tgt (ChuMorphism f g) a d k =
  k (chuPair tgt (f a, d)) == k (chuPair src (a, g d))

-- | An extensible object tag.  Clients supply their own associated carriers;
-- connective instances compose those carriers without a closed type family.
class ChuObject r a where
  type ChuPos a :: Type
  type ChuNeg a :: Type
  chuObject :: ChuObj (,) r (->) (ChuPos a) (ChuNeg a)

-- | The single object-indexed arrow path.  It wraps a raw pair, not a proof of
-- the adjoint equation.  Use 'checkChu' when a lawful arrow is required.
newtype Chu r a b = Chu
  { chuMorphism ::
      ChuMorphism (,) r (->) (ChuPos a) (ChuNeg a) (ChuPos b) (ChuNeg b)
  }

instance Category (Chu r) where
  id = Chu idChu
  Chu g . Chu f = Chu (composeChu g f)

-- | An object-indexed arrow checked against exhaustive finite carriers.
-- The constructor is hidden.  Identity requires a canonical object and
-- composition preserves the adjoint equation.
newtype LawfulChu r a b = LawfulChu (Chu r a b)

idLawfulChu :: (ChuObject r a) => LawfulChu r a a
idLawfulChu = LawfulChu (Chu idChu)

composeLawfulChu :: LawfulChu r b c -> LawfulChu r a b -> LawfulChu r a c
composeLawfulChu (LawfulChu (Chu g)) (LawfulChu (Chu f)) =
  LawfulChu (Chu (composeChu g f))

-- | Check both directions of the adjoint equation.  The lists must enumerate
-- the complete source-positive and target-negative carriers; an incomplete
-- list is an incomplete proof and is not silently repaired.
checkChu ::
  forall r a b.
  (ChuObject r a, ChuObject r b, Eq r) =>
  [ChuPos a] ->
  [ChuNeg b] ->
  Chu r a b ->
  Maybe (LawfulChu r a b)
checkChu poss negs chu@(Chu mor)
  | all (\a -> all (chuLaw (chuObject @r @a) (chuObject @r @b) mor a) negs) poss =
      Just (LawfulChu chu)
  | otherwise = Nothing

-- | Forget the checked status, retaining both legs.
lawfulChu :: LawfulChu r a b -> Chu r a b
lawfulChu (LawfulChu chu) = chu

lawfulMorphism ::
  LawfulChu r a b ->
  ChuMorphism (,) r (->) (ChuPos a) (ChuNeg a) (ChuPos b) (ChuNeg b)
lawfulMorphism = chuMorphism . lawfulChu
