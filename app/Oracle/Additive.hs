{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

module Oracle.Additive (checks) where

import Circuit.Axioma.Test (runCheck)
import Circuit.Category (Category (..))
import Circuit.Chu
import Data.Maybe (isJust, isNothing)
import Oracle.Fixture
import Prelude hiding (id, (.))

type TwoWith = ChuWith Bool Two Two

type TwoPlus = ChuPlus Bool Two Two

twoNot :: Chu Bool Two Two
twoNot = Chu (ChuMorphism not not)

twoId :: Chu Bool Two Two
twoId = id

twoWithNegs :: Fin (ChuNeg TwoWith)
twoWithNegs = finEither bools bools

twoPlusPoss :: Fin (ChuPos TwoPlus)
twoPlusPoss = finEither bools bools

pairCandidates :: [Chu Bool Two TwoWith]
pairCandidates =
  [ Chu (ChuMorphism f g)
  | f <- functions bools (finPair bools bools),
    g <- functions twoWithNegs bools
  ]

copairCandidates :: [Chu Bool TwoPlus Two]
copairCandidates =
  [ Chu (ChuMorphism f g)
  | f <- functions twoPlusPoss bools,
    g <- functions bools (finPair bools bools)
  ]

checks :: IO [Bool]
checks =
  sequence
    [ runCheck "Additive projections and injections satisfy their adjoint equations" $
        lawChu (finPair bools bools) bools (proj1Chu @Bool @Two @Two)
          && lawChu (finPair bools bools) bools (proj2Chu @Bool @Two @Two)
          && lawChu bools (finPair bools bools) (inj1Chu @Bool @Two @Two)
          && lawChu bools (finPair bools bools) (inj2Chu @Bool @Two @Two),
      runCheck "Additive pairing recovers both components on both legs" $
        let paired = pairChu twoNot id
         in lawChu bools twoWithNegs paired
              && eqChu bools bools bools bools (raw (proj1Chu . paired)) (raw twoNot)
              && eqChu bools bools bools bools (raw (proj2Chu . paired)) (raw twoId),
      runCheck "Additive pairing is unique among finite lawful candidates" $
        let paired = pairChu twoNot id
            candidates =
              [ candidate
              | candidate <- pairCandidates,
                lawChu bools twoWithNegs candidate,
                eqChu bools bools bools bools (raw (proj1Chu . candidate)) (raw twoNot),
                eqChu bools bools bools bools (raw (proj2Chu . candidate)) (raw twoId)
              ]
         in length candidates == 1
              && all (eqChu bools twoWithNegs (finPair bools bools) bools (raw paired) . raw) candidates,
      runCheck "MUTATION pairing with swapped backward branches is rejected" $
        let bad :: Chu Bool Two TwoWith
            bad = Chu $ ChuMorphism (\a -> (not a, a)) (either id not)
         in not (lawChu bools twoWithNegs bad),
      runCheck "Additive copairing recovers both components on both legs" $
        let copaired = copairChu twoNot id
         in lawChu twoPlusPoss bools copaired
              && eqChu bools bools bools bools (raw (copaired . inj1Chu)) (raw twoNot)
              && eqChu bools bools bools bools (raw (copaired . inj2Chu)) (raw twoId),
      runCheck "Additive copairing is unique among finite lawful candidates" $
        let copaired = copairChu twoNot id
            candidates =
              [ candidate
              | candidate <- copairCandidates,
                lawChu twoPlusPoss bools candidate,
                eqChu bools bools bools bools (raw (candidate . inj1Chu)) (raw twoNot),
                eqChu bools bools bools bools (raw (candidate . inj2Chu)) (raw twoId)
              ]
         in length candidates == 1
              && all (eqChu twoPlusPoss bools bools (finPair bools bools) (raw copaired) . raw) candidates,
      runCheck "Top has exactly one finite incoming morphism on both legs" $
        let candidates =
              [ Chu (ChuMorphism f g) :: Chu Bool Two (ChuTop Bool)
              | f <- functions bools finUnit,
                g <- functions finVoid bools
              ]
         in length candidates == 1
              && all (lawChu bools finVoid) candidates
              && all (eqChu bools finVoid finUnit bools (raw (unitTopChu @Bool @Two)) . raw) candidates,
      runCheck "Zero has exactly one finite outgoing morphism on both legs" $
        let candidates =
              [ Chu (ChuMorphism f g) :: Chu Bool (ChuZero Bool) Two
              | f <- functions finVoid bools,
                g <- functions bools finUnit
              ]
         in length candidates == 1
              && all (lawChu finVoid bools) candidates
              && all (eqChu finVoid bools bools finUnit (raw (unitZeroChu @Bool @Two)) . raw) candidates,
      runCheck "Additive top units are two-legged isomorphisms" $
        let rr = withTopRChu @Bool @Two
            rr' = withTopRInvChu @Bool @Two
            ll = withTopLChu @Bool @Two
            ll' = withTopLInvChu @Bool @Two
            rpos = finPair bools finUnit
            rneg = finEither bools finVoid
            lpos = finPair finUnit bools
            lneg = finEither finVoid bools
            idR = id :: Chu Bool (ChuWith Bool Two (ChuTop Bool)) (ChuWith Bool Two (ChuTop Bool))
            idL = id :: Chu Bool (ChuWith Bool (ChuTop Bool) Two) (ChuWith Bool (ChuTop Bool) Two)
         in eqChu bools bools bools bools (raw (rr' . rr)) (raw twoId)
              && eqChu rpos rneg rpos rneg (raw (rr . rr')) (raw idR)
              && eqChu bools bools bools bools (raw (ll' . ll)) (raw twoId)
              && eqChu lpos lneg lpos lneg (raw (ll . ll')) (raw idL),
      runCheck "Additive zero units are two-legged isomorphisms" $
        let rl = zeroPlusLChu @Bool @Two
            rl' = zeroPlusLInvChu @Bool @Two
            rr = zeroPlusRChu @Bool @Two
            rr' = zeroPlusRInvChu @Bool @Two
            lpos = finEither finVoid bools
            lneg = finPair finUnit bools
            rpos = finEither bools finVoid
            rneg = finPair bools finUnit
            idL = id :: Chu Bool (ChuPlus Bool (ChuZero Bool) Two) (ChuPlus Bool (ChuZero Bool) Two)
            idR = id :: Chu Bool (ChuPlus Bool Two (ChuZero Bool)) (ChuPlus Bool Two (ChuZero Bool))
         in eqChu bools bools bools bools (raw (rl' . rl)) (raw twoId)
              && eqChu lpos lneg lpos lneg (raw (rl . rl')) (raw idL)
              && eqChu bools bools bools bools (raw (rr' . rr)) (raw twoId)
              && eqChu rpos rneg rpos rneg (raw (rr . rr')) (raw idR),
      runCheck "Empty positives falsify extensionality of Two & Zero" $
        let obj = chuObject @Bool @(ChuWith Bool Two (ChuZero Bool))
            poss = finPair bools finVoid
            negs = finEither bools finUnit
         in not (extensional obj poss negs)
              && isNothing (sepObject @Bool @(ChuWith Bool Two (ChuZero Bool)) poss negs),
      runCheck "Empty negatives falsify separation of Top + Top" $
        let obj = chuObject @Bool @(ChuPlus Bool (ChuTop Bool) (ChuTop Bool))
            poss = finEither finUnit finUnit
            negs = finPair finVoid finVoid
         in not (separated obj poss negs)
              && isNothing (sepObject @Bool @(ChuPlus Bool (ChuTop Bool) (ChuTop Bool)) poss negs),
      runCheck "Nondegenerate additives retain checked evidence" $
        isJust (sepObject @Bool @TwoWith (finPair bools bools) twoWithNegs)
          && isJust (sepObject @Bool @TwoPlus twoPlusPoss (finPair bools bools))
    ]
