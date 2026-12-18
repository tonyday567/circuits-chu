{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | A named continuation-transformer client of the internal hom.
--
-- A 'Transformer' is built only from a checked 'LawfulChu' arrow and is stored
-- as a point of @A ⊸ B@.  Evaluation supplies both the forward transformation
-- and the backward continuation.  This excludes the extra arbitrary wire pairs
-- admitted by the compact encoding @A⊥ ⊗ B@.
module Circuit.Chu.Client
  ( Transformer,
    transformer,
    runTransformer,
    continueTransformer,
  )
where

import Circuit.Chu.Core
import Circuit.Chu.Set

newtype Transformer r a b
  = Transformer (ChuParPos (ChuNeg a) (ChuPos a) (ChuPos b) (ChuNeg b))

transformer :: LawfulChu r a b -> Transformer r a b
transformer lawful =
  case lawfulMorphism lawful of
    ChuMorphism f g -> Transformer (ChuParPos f g)

runTransformer :: forall r a b. (Eq r, ChuObject r a, ChuObject r b) => Transformer r a b -> ChuPos a -> ChuPos b
runTransformer t a = chuForward (chuMorphism (evalChu @r @a @b)) (a, transformerPoint t)

-- | Feed an output continuation through evaluation's backward leg.
continueTransformer :: forall r a b. (Eq r, ChuObject r a, ChuObject r b) => Transformer r a b -> ChuNeg b -> ChuNeg a
continueTransformer t d =
  ctnBackward (chuBackward (chuMorphism (evalChu @r @a @b)) d) (transformerPoint t)

transformerPoint ::
  Transformer r a b ->
  ChuParPos (ChuNeg a) (ChuPos a) (ChuPos b) (ChuNeg b)
transformerPoint (Transformer point) = point
