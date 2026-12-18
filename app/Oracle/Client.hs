{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

module Oracle.Client (checks) where

import Circuit.Axioma.Test (runCheck)
import Circuit.Category (Category (id))
import Circuit.Chu
import Circuit.Chu.Client
import Data.Maybe (isNothing)
import Oracle.Fixture
import Prelude hiding (id)

twoNot :: Chu Bool Two Two
twoNot = Chu (ChuMorphism not not)

checks :: IO [Bool]
checks =
  sequence
    [ runCheck
        "ContinuationTransformer runs id and not through Chu evaluation"
        ( case (checkChu (finValues bools) (finValues bools) (idOn @Two @Bool), checkChu (finValues bools) (finValues bools) twoNot) of
            (Just identityLawful, Just notLawful) ->
              let identityTransformer = transformer identityLawful
                  notTransformer = transformer notLawful
               in map (runTransformer identityTransformer) (finValues bools) == finValues bools
                    && map (runTransformer notTransformer) (finValues bools) == map not (finValues bools)
                    && map (continueTransformer notTransformer) (finValues bools) == map not (finValues bools)
            _ -> False
        ),
      runCheck "ContinuationTransformer has two lawful points, not four compact wire pairs" $
        let homPoints = lolliPosFin bools bools bools bools twoObj twoObj
            compactPositives = finPair bools bools
            compactNegatives = tensorNegFin bools bools bools bools (negateChu twoObj) twoObj
         in length (finValues homPoints) == 2
              && length (finValues compactPositives) == 4
              && length (finValues compactNegatives) == 2,
      runCheck "ContinuationTransformer cannot be built from an unlawful wire pair" $
        isNothing (checkChu (finValues bools) (finValues bools) (Chu (ChuMorphism not id) :: Chu Bool Two Two)),
      runCheck "ContinuationTransformer continuation agrees with eval's backward leg" $
        case checkChu (finValues bools) (finValues bools) twoNot of
          Nothing -> False
          Just lawful ->
            let client = transformer lawful
                evalBackward d = chuBackward (raw (evalChu @Bool @Two @Two)) d
                point = ChuParPos not not
             in all
                  (\d -> continueTransformer client d == ctnBackward (evalBackward d) point)
                  (finValues bools)
    ]
