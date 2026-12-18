{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | Oracle-owned finite models.  None of these objects is known to the library.
module Oracle.Fixture
  ( Two (..),
    Three (..),
    Double01 (..),
    SingletonTwo (..),
    AnyObject (..),
    ExternalObject (..),
    bools,
    doubles,
    threes,
    anys,
    twoObj,
    threeObj,
    doubleObj,
    singletonObj,
    anyObj,
    raw,
    idOn,
    lawChu,
    eqChu,
    tensorNegFin,
    parPosFin,
    lolliPosFin,
    selfDual,
  )
where

import Circuit.Chu
import Data.List (permutations)
import Data.Monoid (Any (..))
import Prelude hiding (id, (.))
import Prelude qualified as Pre

data Two = Two

instance ChuObject Bool Two where
  type ChuPos Two = Bool
  type ChuNeg Two = Bool
  chuObject = ChuObj (Pre.uncurry (==))

data Three = Three

-- The total order is self-dual by reversal; it is not the asymmetric model.
instance ChuObject Bool Three where
  type ChuPos Three = Maybe Bool
  type ChuNeg Three = Maybe Bool
  chuObject = ChuObj (Pre.uncurry (<=))

data Double01 = Double01

-- A genuinely non-self-dual two-point object over Double.
instance ChuObject Double Double01 where
  type ChuPos Double01 = Bool
  type ChuNeg Double01 = Bool
  chuObject = ChuObj pair
    where
      pair (False, False) = 0
      pair (False, True) = 0.5
      pair (True, False) = 0
      pair (True, True) = 1

data SingletonTwo = SingletonTwo

-- With a singleton dualiser both Bool functionals are constant.
instance ChuObject () SingletonTwo where
  type ChuPos SingletonTwo = Bool
  type ChuNeg SingletonTwo = Bool
  chuObject = ChuObj (const ())

data AnyObject = AnyObject

instance ChuObject Bool AnyObject where
  type ChuPos AnyObject = Any
  type ChuNeg AnyObject = Any
  chuObject = ChuObj (\(Any x, Any y) -> x == y)

-- | A client extension not mentioned by any library module.
data ExternalObject = ExternalObject

instance ChuObject Bool ExternalObject where
  type ChuPos ExternalObject = Either Bool ()
  type ChuNeg ExternalObject = Bool
  chuObject = ChuObj pair
    where
      pair (Left p, n) = p == n
      pair (Right (), _) = False

bools :: Fin Bool
bools = fin [False, True]

doubles :: Fin Double
doubles = fin [0, 0.5, 1]

threes :: Fin (Maybe Bool)
threes = fin [Nothing, Just False, Just True]

anys :: Fin Any
anys = fin [Any False, Any True]

twoObj :: ChuObj (,) Bool (->) Bool Bool
twoObj = chuObject @Bool @Two

threeObj :: ChuObj (,) Bool (->) (Maybe Bool) (Maybe Bool)
threeObj = chuObject @Bool @Three

doubleObj :: ChuObj (,) Double (->) Bool Bool
doubleObj = chuObject @Double @Double01

singletonObj :: ChuObj (,) () (->) Bool Bool
singletonObj = chuObject @() @SingletonTwo

anyObj :: ChuObj (,) Bool (->) Any Any
anyObj = chuObject @Bool @AnyObject

raw ::
  Chu r a b ->
  ChuMorphism (,) r (->) (ChuPos a) (ChuNeg a) (ChuPos b) (ChuNeg b)
raw = chuMorphism

-- | An identity with its object fixed independently of its dualiser.
idOn :: forall a r. Chu r a a
idOn = Chu idChu

lawChu ::
  forall r a b.
  (ChuObject r a, ChuObject r b, Eq r) =>
  Fin (ChuPos a) ->
  Fin (ChuNeg b) ->
  Chu r a b ->
  Bool
lawChu as ds (Chu mor) =
  all (\a -> all (chuLaw (chuObject @r @a) (chuObject @r @b) mor a) (finValues ds)) (finValues as)

eqChu ::
  Fin a ->
  Fin d ->
  Fin c ->
  Fin b ->
  ChuMorphism (,) r (->) a b c d ->
  ChuMorphism (,) r (->) a b c d ->
  Bool
eqChu as ds cs bs m n =
  all (\a -> finEq cs (chuForward m a) (chuForward n a)) (finValues as)
    && all (\d -> finEq bs (chuBackward m d) (chuBackward n d)) (finValues ds)

tensorNegFin ::
  (Eq r) =>
  Fin a ->
  Fin b ->
  Fin c ->
  Fin d ->
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  Fin (ChuTensorNeg a b c d)
tensorNegFin as bs cs ds objA (ChuObj s) =
  Fin values eq
  where
    ChuObj r = objA
    funsAD = finFun as ds
    funsCB = finFun cs bs
    values =
      [ ChuTensorNeg f g
      | f <- finValues funsAD,
        g <- finValues funsCB,
        all (\(a, c) -> r (a, g c) == s (c, f a)) [(a, c) | a <- finValues as, c <- finValues cs]
      ]
    eq (ChuTensorNeg f g) (ChuTensorNeg f' g') = finEq funsAD f f' && finEq funsCB g g'

parPosFin ::
  (Eq r) =>
  Fin a ->
  Fin b ->
  Fin c ->
  Fin d ->
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  Fin (ChuParPos a b c d)
parPosFin as bs cs ds objA (ChuObj s) =
  Fin values eq
  where
    ChuObj r = objA
    funsBC = finFun bs cs
    funsDA = finFun ds as
    values =
      [ ChuParPos f g
      | f <- finValues funsBC,
        g <- finValues funsDA,
        all (\(b, d) -> r (g d, b) == s (f b, d)) [(b, d) | b <- finValues bs, d <- finValues ds]
      ]
    eq (ChuParPos f g) (ChuParPos f' g') = finEq funsBC f f' && finEq funsDA g g'

lolliPosFin ::
  (Eq r) =>
  Fin a ->
  Fin b ->
  Fin c ->
  Fin d ->
  ChuObj (,) r (->) a b ->
  ChuObj (,) r (->) c d ->
  Fin (ChuParPos b a c d)
lolliPosFin as bs cs ds objA objB =
  parPosFin bs as cs ds (negateChu objA) objB

selfDual :: (Eq r) => ChuObj (,) r (->) a a -> Fin a -> Bool
selfDual obj points =
  or
    [ all (\p -> all (\n -> e (p, backward n) == e (n, forward p)) values) values
    | forward <- bijections,
      backward <- bijections
    ]
  where
    ChuObj e = obj
    values = finValues points
    bijections = map fromList (permutations values)
    fromList ys x = case [y | (x', y) <- zip values ys, finEq points x x'] of
      y : _ -> y
      [] -> error "selfDual: non-exhaustive bijection"
