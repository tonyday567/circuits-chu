module Main where

import Oracle.Additive qualified as Additive
import Oracle.Client qualified as Client
import Oracle.Core qualified as Core
import Oracle.Exponential qualified as Exponential
import Oracle.Multiplicative qualified as Multiplicative
import Oracle.Shared qualified as Shared

main :: IO ()
main = do
  results <-
    concat
      <$> sequence
        [ Core.checks,
          Multiplicative.checks,
          Additive.checks,
          Exponential.checks,
          Client.checks,
          Shared.checks
        ]
  if and results
    then putStrLn "\nAll tests passed."
    else error "Some tests failed."
