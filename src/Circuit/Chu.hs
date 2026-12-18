-- | The Chu construction over Set, with checked finite evidence.
--
-- The implementation is split by semantic dependency: raw objects and the
-- lawful boundary, connectives, finite separated-extensional evidence, and
-- exponentials.  Delivery, Net and the test-object zoo are not core clients.
module Circuit.Chu
  ( module Circuit.Chu.Core,
    module Circuit.Chu.Set,
    module Circuit.Chu.Finite,
    module Circuit.Chu.Exponential,
  )
where

import Circuit.Chu.Core
import Circuit.Chu.Exponential
import Circuit.Chu.Finite
import Circuit.Chu.Set
