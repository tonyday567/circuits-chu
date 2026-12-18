{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

module Oracle.Multiplicative (checks) where

import Circuit.Axioma.Test (runCheck)
import Circuit.Category (Category (..))
import Circuit.Chu
import Data.Maybe (isJust, isNothing)
import Oracle.Fixture
import Prelude hiding (id, (.))

type D = Double01

type DUnit = ChuUnit Double

type DT = ChuTensor Double D D

type DLeft = ChuTensor Double DT D

type DRight = ChuTensor Double D DT

type DFourLeft = ChuTensor Double DLeft D

type DFourRight = ChuTensor Double D (ChuTensor Double D DT)

twoNot :: Chu Bool Two Two
twoNot = Chu (ChuMorphism not not)

doubleTensorNegs :: Fin (ChuNeg DT)
doubleTensorNegs = tensorNegFin bools bools bools bools doubleObj doubleObj

doubleParPoss :: Fin (ChuPos (ChuPar Double D D))
doubleParPoss = parPosFin bools bools bools bools doubleObj doubleObj

doubleLolliPoss :: Fin (ChuPos (ChuLolli Double D D))
doubleLolliPoss = lolliPosFin bools bools bools bools doubleObj doubleObj

checks :: IO [Bool]
checks =
  sequence
    [ runCheck "Tensor identity and nontrivial composition preserve both legs" $
        let idT = id :: Chu Bool Two Two
            lhs = tensorChu (twoNot . twoNot) idT
            rhs = tensorChu twoNot idT . tensorChu twoNot idT
            neg = tensorNegFin bools bools bools bools twoObj twoObj
            pos = finPair bools bools
         in eqChu pos neg pos neg (raw lhs) (raw rhs),
      runCheck "Double01 tensor negative carrier is nonempty" $
        not (null (finValues doubleTensorNegs)),
      runCheck "Double01 par positive carrier is empty without fabricated points" $
        null (finValues doubleParPoss),
      runCheck "Double01 tensor and par morphisms satisfy the adjoint law" $
        lawChu (finPair bools bools) doubleTensorNegs (tensorChu (idOn @D @Double) (idOn @D @Double))
          && lawChu doubleParPoss (finPair bools bools) (parChu (idOn @D @Double) (idOn @D @Double)),
      runCheck "Double01 tensor swap is a two-legged inverse" $
        let ss = swapChu @Double @D @D . swapChu
            pos = finPair bools bools
         in eqChu pos doubleTensorNegs pos doubleTensorNegs (raw ss) (raw (idOn @DT))
              && lawChu pos doubleTensorNegs (swapChu @Double @D @D),
      runCheck "MUTATION tensor swap dropping the forward exchange fails" $
        let bad :: Chu Bool (ChuTensor Bool Two Two) (ChuTensor Bool Two Two)
            bad = Chu (ChuMorphism (const (False, False)) (\(ChuTensorNeg f g) -> ChuTensorNeg g f))
            negs = tensorNegFin bools bools bools bools twoObj twoObj
         in not (lawChu (finPair bools bools) negs bad),
      runCheck "Double01 left unitor is a two-legged isomorphism" $
        let u = unitlChu @Double @D
            u' = unitlChuInv @Double @D
            pos = finPair finUnit bools
            neg = tensorNegFin finUnit doubles bools bools chuUnitObj doubleObj
         in eqChu bools bools bools bools (raw (u . u')) (raw (idOn @D @Double))
              && eqChu pos neg pos neg (raw (u' . u)) (raw (idOn @(ChuTensor Double DUnit D)))
              && lawChu pos bools u,
      runCheck "Double01 right unitor is a two-legged isomorphism" $
        let u = unitrChu @Double @D
            u' = unitrChuInv @Double @D
            pos = finPair bools finUnit
            neg = tensorNegFin bools bools finUnit doubles doubleObj chuUnitObj
         in eqChu bools bools bools bools (raw (u . u')) (raw (idOn @D @Double))
              && eqChu pos neg pos neg (raw (u' . u)) (raw (idOn @(ChuTensor Double D DUnit)))
              && lawChu pos bools u,
      runCheck "Double01 associator satisfies adjoint and inverse laws on both legs" $
        let posL = finPair (finPair bools bools) bools
            posR = finPair bools (finPair bools bools)
            obj2 = tensorChuObj doubleObj doubleObj
            negL = tensorNegFin (finPair bools bools) doubleTensorNegs bools bools obj2 doubleObj
            negR = tensorNegFin bools bools (finPair bools bools) doubleTensorNegs doubleObj obj2
            a = assocChu @Double @D @D @D
            a' = assocChuInv @Double @D @D @D
         in lawChu posL negR a
              && eqChu posL negL posL negL (raw (a' . a)) (raw (idOn @DLeft))
              && eqChu posR negR posR negR (raw (a . a')) (raw (idOn @DRight)),
      runCheck "Double01 double negation is a two-legged identity" $
        let eta = dnUnitChu @Double @D
            eps = dnCounitChu @Double @D
         in eqChu bools bools bools bools (raw (eps . eta)) (raw (idOn @D @Double))
              && eqChu bools bools bools bools (raw (eta . eps)) (raw (idOn @D @Double)),
      runCheck "Double01 outer slide equals its associator-braid derivation on both legs" $
        let direct = slideChu @Double @D @D @D
            derived = assocChu . tensorChu swapChu (idOn @D @Double) . assocChuInv :: Chu Double DRight DRight
            pos = finPair bools (finPair bools bools)
            obj2 = tensorChuObj doubleObj doubleObj
            neg = tensorNegFin bools bools (finPair bools bools) doubleTensorNegs doubleObj obj2
         in eqChu pos neg pos neg (raw direct) (raw derived),
      runCheck "Double01 associator pentagon commutes on both legs" $
        let pos2 = finPair bools bools
            pos3L = finPair pos2 bools
            pos3R = finPair bools pos2
            pos4L = finPair pos3L bools
            pos4R = finPair bools pos3R
            obj2 = tensorChuObj doubleObj doubleObj
            obj3L = tensorChuObj obj2 doubleObj
            obj3R = tensorChuObj doubleObj obj2
            neg2 = doubleTensorNegs
            neg3L = tensorNegFin pos2 neg2 bools bools obj2 doubleObj
            neg3R = tensorNegFin bools bools pos2 neg2 doubleObj obj2
            neg4L = tensorNegFin pos3L neg3L bools bools obj3L doubleObj
            neg4R = tensorNegFin bools bools pos3R neg3R doubleObj obj3R
            lhs = assocChu . assocChu :: Chu Double DFourLeft DFourRight
            rhs = tensorChu (idOn @D @Double) assocChu . assocChu . tensorChu assocChu (idOn @D @Double) :: Chu Double DFourLeft DFourRight
         in eqChu pos4L neg4R pos4R neg4L (raw lhs) (raw rhs),
      runCheck "Double01 lolli evaluation satisfies the adjoint law" $
        lawChu (finPair bools doubleLolliPoss) bools (evalChu @Double @D @D),
      runCheck "Double01 curry and uncurry round-trip the right unitor on both legs" $
        let u = unitrChu @Double @D
            recovered = uncurryChu (curryChu u)
            pos = finPair bools finUnit
            neg = tensorNegFin bools bools finUnit doubles doubleObj chuUnitObj
         in eqChu pos bools bools neg (raw recovered) (raw u),
      runCheck "MUTATION evaluation with a constant continuation is rejected" $
        let bad :: Chu Double (ChuTensor Double D (ChuLolli Double D D)) D
            bad =
              Chu $
                ChuMorphism
                  (\(x, m) -> cppForward m x)
                  (\d -> ChuTensorNeg (\x -> (x, not d)) (\m -> cppBackward m (not d)))
         in not (lawChu (finPair bools doubleLolliPoss) bools bad),
      runCheck "Empty par carrier has no fabricated inhabitant" $
        let ps = parPosFin finVoid finUnit finVoid finUnit (chuObject @Bool @(ChuZero Bool)) (chuObject @Bool @(ChuZero Bool))
         in null (finValues ps)
              && isJust (sepObject @Bool @(ChuPar Bool (ChuZero Bool) (ChuZero Bool)) ps (finPair finUnit finUnit)),
      runCheck "Empty lolli carriers follow function existence in both directions" $
        let noMorphisms = lolliPosFin bools bools finVoid finUnit twoObj zeroChuObj
            fromEmpty = lolliPosFin finVoid finUnit bools bools zeroChuObj twoObj
         in null (finValues noMorphisms)
              && length (finValues fromEmpty) == 1
              && isNothing (sepObject @Bool @(ChuLolli Bool Two (ChuZero Bool)) noMorphisms (finPair bools finUnit))
    ]
