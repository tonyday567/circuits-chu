{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | Finite evidence for separated extensional Chu objects.
--
-- The former marker classes asserted properties without supplying a witness.
-- Here 'sepObject' constructs evidence only after deciding both predicates on
-- exhaustive finite carriers.  Empty carriers and singleton dualisers are
-- handled by the same equations as every other model; there is no closed
-- non-emptiness family to contradict them.
module Circuit.Chu.Finite
  ( Fin (..),
    fin,
    finUnit,
    finVoid,
    finPair,
    finEither,
    finFun,
    functions,
    separated,
    extensional,
    SepObject,
    sepObject,
    sepChuObject,
    sepPositives,
    sepNegatives,
    SepChu,
    sepChu,
    idSepChu,
    composeSepChu,
    rawSepChu,
  )
where

import Circuit.Category (Category (..))
import Circuit.Chu.Core
import Data.Kind (Type)
import Data.Void (Void)
import Prelude hiding (id, (.))

-- | An exhaustive finite enumeration together with extensional equality.
-- Constructing one asserts exhaustiveness; all decision procedures quantify
-- over exactly this list.
data Fin a = Fin
  { finValues :: [a],
    finEq :: a -> a -> Bool
  }

fin :: (Eq a) => [a] -> Fin a
fin xs = Fin xs (==)

finUnit :: Fin ()
finUnit = fin [()]

finVoid :: Fin Void
finVoid = fin []

finPair :: Fin a -> Fin b -> Fin (a, b)
finPair as bs =
  Fin
    [(a, b) | a <- finValues as, b <- finValues bs]
    (\(a, b) (a', b') -> finEq as a a' && finEq bs b b')

finEither :: Fin a -> Fin b -> Fin (Either a b)
finEither as bs =
  Fin
    (map Left (finValues as) ++ map Right (finValues bs))
    ( \x y -> case (x, y) of
        (Left a, Left a') -> finEq as a a'
        (Right b, Right b') -> finEq bs b b'
        _ -> False
    )

-- | All functions between finite carriers, with pointwise equality.  The
-- empty-domain case is the unique function on that empty enumeration; its
-- error branch is unreachable when the supplied domain really is exhaustive.
finFun :: Fin a -> Fin b -> Fin (a -> b)
finFun as bs =
  Fin
    (functions as bs)
    (\f g -> all (\a -> finEq bs (f a) (g a)) (finValues as))

functions :: Fin a -> Fin b -> [a -> b]
functions as bs = map (listToFunction as) choices
  where
    choices = sequenceA (replicate (length (finValues as)) (finValues bs))
    listToFunction dom values x =
      case [v | (a, v) <- zip (finValues dom) values, finEq dom x a] of
        v : _ -> v
        [] -> error "Circuit.Chu.Finite.functions: input outside the supplied finite domain"

separated :: (Eq r) => ChuObj (,) r (->) a b -> Fin a -> Fin b -> Bool
separated (ChuObj e) as bs =
  all
    (\(a, a') -> finEq as a a' || any (\b -> e (a, b) /= e (a', b)) (finValues bs))
    [(a, a') | a <- finValues as, a' <- finValues as]

extensional :: (Eq r) => ChuObj (,) r (->) a b -> Fin a -> Fin b -> Bool
extensional (ChuObj e) as bs =
  all
    (\(b, b') -> finEq bs b b' || any (\a -> e (a, b) /= e (a, b')) (finValues as))
    [(b, b') | b <- finValues bs, b' <- finValues bs]

-- | Checked evidence that one canonical object is separated and extensional.
data SepObject r a where
  SepObject ::
    (ChuObject r a) =>
    { sepChuObject :: ChuObj (,) r (->) (ChuPos a) (ChuNeg a),
      sepPositives :: Fin (ChuPos a),
      sepNegatives :: Fin (ChuNeg a)
    } ->
    SepObject r a

sepObject ::
  forall r a.
  (ChuObject r a, Eq r) =>
  Fin (ChuPos a) ->
  Fin (ChuNeg a) ->
  Maybe (SepObject r a)
sepObject poss negs
  | separated obj poss negs && extensional obj poss negs = Just (SepObject obj poss negs)
  | otherwise = Nothing
  where
    obj = chuObject @r @a

-- | A lawful morphism between checked separated-extensional objects.
--
-- 'Circuit.Category.Category' has no object constraint and therefore cannot
-- represent this restriction.  'idSepChu' and 'composeSepChu' are the honest
-- constrained category interface instead of an unrestricted type alias.
newtype SepChu (r :: Type) (a :: Type) (b :: Type) = SepChu (LawfulChu r a b)

sepChu ::
  (Eq r) =>
  SepObject r a ->
  SepObject r b ->
  Chu r a b ->
  Maybe (SepChu r a b)
sepChu (SepObject _ poss _) (SepObject _ _ negs) chu =
  SepChu <$> checkChu (finValues poss) (finValues negs) chu

idSepChu :: SepObject r a -> SepChu r a a
idSepChu SepObject {} = SepChu idLawfulChu

composeSepChu :: SepChu r b c -> SepChu r a b -> SepChu r a c
composeSepChu (SepChu g) (SepChu f) = SepChu (composeLawfulChu g f)

rawSepChu :: SepChu r a b -> Chu r a b
rawSepChu (SepChu lawful) = lawfulChu lawful
