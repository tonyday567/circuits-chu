-- | The shared-medium fixture: a two-body shared channel whose schedule is
-- the Chu pairing.
--
-- Each 'Bias' reading of @Circuit.Shared.sharedBy@ becomes a pairing on the
-- same two-point object: the positive point is the left body's input, the
-- negative point the right body's input, and the pairing is the shared state
-- the schedule leaves behind.  The Chu adjoint law for the identity between
-- the two order-objects is then exactly the commuting square — it holds when
-- the bodies commute on the shared channel and fails when they do not.
module Oracle.Shared (checks) where

import Circuit.Chu
import Circuit.Shared (Pick (..), Schedule (..), sharedBy)
import Circuit.Tensor (Bias (..))
import Oracle.Check (runCheck)
import Oracle.Fixture (bools)

-- | One shared-channel body over a @Bool@ state and @Bool@ payload.
type Body = (Bool, Bool) -> (Bool, Bool)

-- | The object whose pairing runs both bodies under one schedule order and
-- returns the shared state it leaves behind.
--
-- The carriers are two-point and the dualiser is @Double@, the shape of the
-- existing @Double01@ model; the pairing is the schedule, not @Double01@'s
-- asymmetric form.
scheduled :: Bias -> Body -> Body -> ChuObj (,) Double (->) Bool Bool
scheduled order f g = ChuObj $ \(a, d) ->
  let (s, _) = sharedBy (Schedule (\x -> (x, Both order))) f g (False, (a, d))
   in if s then 1 else 0

-- | Two distinct bodies that touch the shared channel and commute on it.
commutingBodies :: (Body, Body)
commutingBodies =
  ( \(s, a) -> (s || a, a),
    \(s, c) -> (s || c, not c)
  )

-- | Two bodies that touch the shared channel and do not commute: the left
-- body overwrites the state with its payload, the right body negates it.
nonCommutingBodies :: (Body, Body)
nonCommutingBodies =
  ( \(_, a) -> (a, a),
    \(s, c) -> (not s, c)
  )

-- | The adjoint law at every point of the two-point carriers.
lawAtAll ::
  ChuObj (,) Double (->) Bool Bool ->
  ChuObj (,) Double (->) Bool Bool ->
  ChuMorphism (,) Double (->) Bool Bool Bool Bool ->
  Bool
lawAtAll src tgt mor =
  all (\a -> all (chuLaw src tgt mor a) [False, True]) [False, True]

checks :: IO [Bool]
checks =
  sequence
    [ runCheck "the scheduled shared-channel pairing is separated and extensional" $
        let (f, g) = commutingBodies
            obj = scheduled LeftFirst f g
         in separated obj bools bools && extensional obj bools bools,
      runCheck "commuting bodies: identity between the two order objects is lawful in both directions" $
        let (f, g) = commutingBodies
            left = scheduled LeftFirst f g
            right = scheduled RightFirst f g
            mor = ChuMorphism id id
         in lawAtAll left right mor && lawAtAll right left mor,
      runCheck "commuting witness: both orders leave state True at (True, True)" $
        let (f, g) = commutingBodies
         in chuPair (scheduled LeftFirst f g) (True, True) == 1
              && chuPair (scheduled RightFirst f g) (True, True) == 1,
      runCheck "non-commuting bodies: both order comparisons fail the adjoint law" $
        let (f, g) = nonCommutingBodies
            left = scheduled LeftFirst f g
            right = scheduled RightFirst f g
            mor = ChuMorphism id id
         in not (lawAtAll left right mor) && not (lawAtAll right left mor),
      runCheck "non-commuting witness: LeftFirst leaves False and RightFirst True at (True, True)" $
        let (f, g) = nonCommutingBodies
         in chuPair (scheduled LeftFirst f g) (True, True) == 0
              && chuPair (scheduled RightFirst f g) (True, True) == 1
    ]
