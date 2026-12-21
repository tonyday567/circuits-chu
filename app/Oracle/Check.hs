-- | Local verdict-row check for the circuits-chu Axioma executable.
module Oracle.Check
  ( runCheck,
  )
where

-- | Print one named check's verdict and return it.
runCheck :: String -> Bool -> IO Bool
runCheck label ok = do
  putStrLn ((if ok then "PASS " else "FAIL ") <> label)
  pure ok
