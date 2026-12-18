{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

module Oracle.Exponential (checks) where

import Circuit.Axioma.Test (runCheck)
import Circuit.Category (Category (..))
import Circuit.Chu
import Data.Maybe (isNothing)
import Data.Monoid (Any (..))
import Oracle.Fixture
import Prelude hiding (id, (.))

type D = Double01

type BD = ChuBang Double D

type WD = ChuWhyNot Double D

type BA = ChuBang Bool AnyObject

type WPar = ChuPar Double WD WD

doubleFuns :: Fin (Bool -> Double)
doubleFuns = finFun bools doubles

bangObj :: ChuObj (,) Double (->) Bool (Bool -> Double)
bangObj = chuObject @Double @BD

whyObj :: ChuObj (,) Double (->) (Bool -> Double) Bool
whyObj = chuObject @Double @WD

bangTensorNegs :: Fin (ChuNeg (ChuTensor Double BD BD))
bangTensorNegs = tensorNegFin bools doubleFuns bools doubleFuns bangObj bangObj

whyParPoss :: Fin (ChuPos WPar)
whyParPoss = parPosFin doubleFuns bools doubleFuns bools whyObj whyObj

anyFuns :: Fin (Any -> Bool)
anyFuns = finFun anys (fin [False, True])

checks :: IO [Bool]
checks =
  sequence
    [ runCheck "Singleton dualiser falsifies ! separation but not ! extensionality" $
        let funs = finFun bools finUnit
            obj = chuObject @() @(ChuBang () SingletonTwo)
         in not (separated obj bools funs)
              && extensional obj bools funs
              && isNothing (sepObject @() @(ChuBang () SingletonTwo) bools funs),
      runCheck "Singleton dualiser falsifies ? extensionality despite trivial separation" $
        let funs = finFun bools finUnit
            obj = chuObject @() @(ChuWhyNot () SingletonTwo)
         in separated obj funs bools
              && not (extensional obj funs bools)
              && isNothing (sepObject @() @(ChuWhyNot () SingletonTwo) funs bools),
      runCheck "Double01 copy and discard satisfy the adjoint laws" $
        lawChu bools bangTensorNegs (copyChu @Double @D)
          && lawChu bools doubles (discardChu @Double @D),
      runCheck "Double01 copy counits are identities on both legs" $
        let left = unitlChu . tensorChu discardChu (idOn @BD) . copyChu :: Chu Double BD BD
            right = unitrChu . tensorChu (idOn @BD) discardChu . copyChu :: Chu Double BD BD
         in eqChu bools doubleFuns bools doubleFuns (raw left) (raw (idOn @BD))
              && eqChu bools doubleFuns bools doubleFuns (raw right) (raw (idOn @BD)),
      runCheck "Double01 copy is coassociative on both legs" $
        let left = assocChu . tensorChu copyChu (idOn @BD) . copyChu :: Chu Double BD (ChuTensor Double BD (ChuTensor Double BD BD))
            right = tensorChu (idOn @BD) copyChu . copyChu :: Chu Double BD (ChuTensor Double BD (ChuTensor Double BD BD))
            pos = finPair bools (finPair bools bools)
            bang2 = tensorChuObj bangObj bangObj
            neg2 = bangTensorNegs
            neg3R = tensorNegFin bools doubleFuns (finPair bools bools) neg2 bangObj bang2
         in eqChu bools neg3R pos doubleFuns (raw left) (raw right)
              && lawChu bools neg3R left,
      runCheck "MUTATION copy with a constant backward functional is rejected" $
        let bad :: Chu Double BD (ChuTensor Double BD BD)
            bad = Chu $ ChuMorphism (\x -> (x, x)) (const (const 0))
         in not (lawChu bools bangTensorNegs bad),
      runCheck "Double01 dereliction and introduction preserve both legs" $
        lawChu bools bools (derelictChu @Double @D)
          && lawChu bools bools (introduceChu @Double @D)
          && all (\a -> chuForward (raw (derelictChu @Double @D)) a == a) (finValues bools)
          && all (\d -> chuBackward (raw (introduceChu @Double @D)) d == d) (finValues bools),
      runCheck "MUTATION introduction with a flipped backward map is rejected" $
        let bad :: Chu Double D WD
            bad = Chu $ ChuMorphism (\x d -> chuPair doubleObj (x, d)) not
         in not (lawChu bools bools bad),
      runCheck "Double01 digging is the identity on both legs" $
        eqChu bools doubleFuns bools doubleFuns (raw (digChu @Double @D)) (raw (id :: Chu Double BD BD)),
      runCheck "Double01 promotion satisfies the adjoint law on every functional" $
        let targetNegs = finFun (finPair bools bools) doubles
         in lawChu (finPair bools bools) targetNegs (promoteChu @Double @D @D),
      runCheck "MUTATION promotion swapping only the forward input is rejected" $
        let bad :: Chu Double (ChuTensor Double BD BD) (ChuBang Double (ChuWith Double D D))
            bad = Chu $ ChuMorphism (\(x, y) -> (y, x)) (chuBackward (raw (promoteChu @Double @D @D)))
            targetNegs = finFun (finPair bools bools) doubles
         in not (lawChu (finPair bools bools) targetNegs bad),
      runCheck "NumHask zero gives the additive I-to-? morphism" $
        let mor = zeroWhyNotChu @Double @D
            f = chuForward (raw mor) ()
         in lawChu finUnit bools mor
              && all (\d -> f d == 0) (finValues bools)
              && all (\d -> chuBackward (raw mor) d == 0) (finValues bools),
      runCheck "MUTATION one remains adjoint but fails the behavioural zero specification" $
        let bad :: Chu Double (ChuUnit Double) WD
            bad = Chu $ ChuMorphism (const (const 1)) (const 1)
            f = chuForward (raw bad) ()
         in lawChu finUnit bools bad
              && not (all (\d -> f d == 0 && chuBackward (raw bad) d == 0) (finValues bools)),
      runCheck "Double01 ? merge and par-unit satisfy the adjoint laws" $
        not (null (finValues whyParPoss))
          && lawChu whyParPoss bools (mergeWhyNotChu @Double @D)
          && lawChu doubles bools (unitWhyNotParChu @Double @D),
      runCheck "Double01 ? par-monoid units and commutativity hold on both legs" $
        let left = mergeWhyNotChu . parChu unitWhyNotParChu (idOn @WD) :: Chu Double (ChuPar Double (ChuDual Double (ChuUnit Double)) WD) WD
            right = mergeWhyNotChu . parChu (idOn @WD) unitWhyNotParChu :: Chu Double (ChuPar Double WD (ChuDual Double (ChuUnit Double))) WD
            commute = mergeWhyNotChu . swapParChu :: Chu Double WPar WD
            leftPoss = parPosFin doubles finUnit doubleFuns bools chuBottomObj whyObj
            rightPoss = parPosFin doubleFuns bools doubles finUnit whyObj chuBottomObj
         in eqChu leftPoss bools doubleFuns (finPair finUnit bools) (raw left) (raw (unitlParChu @Double @WD))
              && eqChu rightPoss bools doubleFuns (finPair bools finUnit) (raw right) (raw (unitrParChu @Double @WD))
              && eqChu whyParPoss bools doubleFuns (finPair bools bools) (raw commute) (raw (mergeWhyNotChu @Double @D)),
      runCheck "Double01 ? merge is associative on both legs" $
        let left = mergeWhyNotChu . parChu (idOn @WD) mergeWhyNotChu . assocParChu :: Chu Double (ChuPar Double WPar WD) WD
            right = mergeWhyNotChu . parChu mergeWhyNotChu (idOn @WD) :: Chu Double (ChuPar Double WPar WD) WD
            par2 = parChuObj whyObj whyObj
            poss = parPosFin whyParPoss (finPair bools bools) doubleFuns bools par2 whyObj
         in eqChu poss bools doubleFuns (finPair (finPair bools bools) bools) (raw left) (raw right),
      runCheck "Any merge and unit satisfy adjoint and two-legged monoid unit laws" $
        let left = mergeChu . tensorChu unitBangChu (idOn @BA) . unitlChuInv :: Chu Bool BA BA
            right = mergeChu . tensorChu (idOn @BA) unitBangChu . unitrChuInv :: Chu Bool BA BA
         in lawChu (finPair anys anys) anyFuns (mergeChu @Bool @AnyObject)
              && lawChu finUnit anyFuns (unitBangChu @Bool @AnyObject)
              && all (\(Any x, Any y) -> chuForward (raw (mergeChu @Bool @AnyObject)) (Any x, Any y) == Any (x || y)) (finValues (finPair anys anys))
              && eqChu anys anyFuns anys anyFuns (raw left) (raw (idOn @BA))
              && eqChu anys anyFuns anys anyFuns (raw right) (raw (idOn @BA))
    ]
