{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

module Oracle.Core (checks) where

import Circuit.Axioma.Test (runCheck)
import Circuit.Category (Category (..))
import Circuit.Chu
import Data.Maybe (isJust, isNothing)
import Oracle.Fixture
import Prelude hiding (id, (.))

twoNot :: Chu Bool Two Two
twoNot = Chu (ChuMorphism not not)

unlawfulTwo :: Chu Bool Two Two
unlawfulTwo = Chu (ChuMorphism not id)

checks :: IO [Bool]
checks =
  sequence
    [ runCheck "Core raw composition computes both legs" $
        eqChu bools bools bools bools (composeChu (raw twoNot) (raw twoNot)) (raw (idOn @Two)),
      runCheck
        "Core checked boundary admits the lawful not pair"
        ( case checkChu (finValues bools) (finValues bools) twoNot of
            Just lawful ->
              eqChu bools bools bools bools (lawfulMorphism lawful) (raw twoNot)
            Nothing -> False
        ),
      runCheck "Core checked boundary rejects an unlawful backward map" $
        isNothing (checkChu (finValues bools) (finValues bools) unlawfulTwo)
          && not (chuLaw twoObj twoObj (raw unlawfulTwo) False False),
      runCheck
        "Core lawful composition preserves the checked equation"
        ( case (checkChu (finValues bools) (finValues bools) twoNot, checkChu (finValues bools) (finValues bools) twoNot) of
            (Just f, Just g) ->
              let composed = lawfulChu (composeLawfulChu f g)
               in eqChu bools bools bools bools (raw composed) (raw (idOn @Two))
            _ -> False
        ),
      runCheck "Singleton dualiser cannot separate or extend a two-point object" $
        not (separated singletonObj bools bools)
          && not (extensional singletonObj bools bools)
          && isNothing (sepObject @() @SingletonTwo bools bools),
      runCheck "SepChu admits lawful arrows only between checked objects" $
        case sepObject @Bool @Two bools bools of
          Nothing -> False
          Just evidence ->
            isJust (sepChu evidence evidence twoNot)
              && isNothing (sepChu evidence evidence unlawfulTwo),
      runCheck "SepChu identity and composition are behavioural, not a type alias" $
        case sepObject @Bool @Two bools bools of
          Nothing -> False
          Just evidence ->
            let i = rawSepChu (idSepChu evidence)
                notNot = composeSepChu <$> sepChu evidence evidence twoNot <*> sepChu evidence evidence twoNot
             in case notNot of
                  Nothing -> False
                  Just composed ->
                    eqChu bools bools bools bools (raw (rawSepChu composed)) (raw i),
      runCheck "Client-defined associated carriers extend the object language" $
        case sepObject @Bool @ExternalObject (finEither bools finUnit) bools of
          Nothing -> False
          Just evidence -> isJust (sepChu evidence evidence id),
      runCheck "Empty additive carriers still admit checked unit evidence" $
        isJust (sepObject @Bool @(ChuTop Bool) finUnit finVoid)
          && isJust (sepObject @Bool @(ChuZero Bool) finVoid finUnit),
      runCheck "Three's total order is self-dual by reversal" $
        selfDual threeObj threes,
      runCheck "Double01 is a genuine non-self-dual model" $
        not (selfDual doubleObj bools),
      runCheck "Negation swaps orientation on the non-self-dual model" $
        let dual = negateChu doubleObj
         in chuPair dual (False, True) == chuPair doubleObj (True, False)
              && chuPair dual (False, True) == 0
              && chuPair doubleObj (False, True) == 0.5,
      runCheck "MUTATION wrong negation orientation is observable" $
        chuPair (negateChu doubleObj) (False, True)
          /= chuPair doubleObj (False, True)
    ]
