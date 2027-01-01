import QnPeano
import QnEncodings
import SetTheoryCore
import PhysicsAlgebra
import MeasurementAndKraus
import QuantumStructures
import SupplementaryMath

/-!
# AllVerified: single umbrella entry importing all seven verified modules

Each imported module is compiled independently with zero `sorry` / `admit` and zero warnings
by `verify.py`; every public theorem's axiom dependencies are audited in `AxiomCheck.lean`.
See `README.md` for the module-to-section mapping and the verification boundaries.
-/
