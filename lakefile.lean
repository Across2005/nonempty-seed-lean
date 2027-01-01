import Lake
open Lake DSL

package «nonempty-seed-lean» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "3b2fec77445bc056c5a530b305e8b8bdeceb4d33"

@[default_target]
lean_lib «NonemptySeed» where
  roots := #[`QnPeano, `QnEncodings, `SetTheoryCore, `PhysicsAlgebra, `MeasurementAndKraus, `QuantumStructures, `SupplementaryMath, `AllVerified]
  globs := #[.one `QnPeano, .one `QnEncodings, .one `SetTheoryCore, .one `PhysicsAlgebra, .one `MeasurementAndKraus, .one `QuantumStructures, .one `SupplementaryMath, .one `AllVerified]
