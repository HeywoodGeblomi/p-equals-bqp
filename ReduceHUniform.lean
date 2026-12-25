import SparseHadamardAttack
import ReduceHUniformElim
import ReduceHUniformSlide
import ReduceHUniformStrip

/-!
# P-Uniformity of `reduceH` (Closing `ReduceHPUniformOpen`)

This file composes the three polynomial-time register-machine / Turing-machine
emitters proved in:

* `ReduceHUniformElim` (`elimHCNOTH_pUniform`): 4-Hadamard `H-CNOT-H` conjugation.
* `ReduceHUniformSlide` (`slideCancelHOut_pUniform`): non-adjacent `H`-sliding,
  cancellation, and unmeasured-wire `H`-dropping.
* `ReduceHUniformStrip` (`stripTrailing_pUniform`): trailing non-output gate
  elimination.

Because `reduceH c = stripTrailingCircuit (slideCancelHOutCircuit (elimHCNOTHCircuit c))`
definitionally and each pass preserves wire count while never increasing gate count,
the three-stage composition closes the engineering seam
`PvsBQP.SparseHadamardAttack.ReduceHPUniformOpen`.

## Consequences

* `reduceH_pUniform`: `PvsBQP.SparseHadamardAttack.ReduceHPUniformOpen`.
* `sparseHadamard_of_irreducible_seam`: reduces `SparseHadamardConjecture` to
  `IrreducibleHadamardCompressionOpen` alone.
* `P_eq_BQP_of_irreducible_seam`: reduces `P_eq_BQP_uniform` to
  `IrreducibleHadamardCompressionOpen` alone.
* `reduced_logHadamard_in_uniformP_direct`: any P-uniform polynomial-size deciding
  family whose `reduceH` normal form has `O(log n)` Hadamards decides a language
  in `UniformP`, without any extra uniformity hypothesis on `reduceH`.

Nothing in this file proves `P = BQP` or `SparseHadamardConjecture`; the
irreducible complexity-theoretic seam `IrreducibleHadamardCompressionOpen` remains open.
-/

namespace PvsBQP
namespace ReduceHUniform

open SparseHadamardAttack

/-- Definitionally, `reduceH` is the 3-pass composition
    `stripTrailingCircuit ∘ slideCancelHOutCircuit ∘ elimHCNOTHCircuit`. -/
theorem reduceH_eq_comp {n : Nat} (c : QuantumCircuit n) :
    reduceH c = stripTrailingCircuit (slideCancelHOutCircuit (elimHCNOTHCircuit c)) :=
  rfl

/-- **PROVED (closes `ReduceHPUniformOpen`).**
    `reduceH` preserves `PUniformQuantum` on polynomial-size quantum circuit families. -/
theorem reduceH_pUniform : PvsBQP.SparseHadamardAttack.ReduceHPUniformOpen := by
  intro f hU hAnc hGates
  let f1 : QuantumFamily := fun n => elimHCNOTHCircuit (f n)
  have hU1 : Uniformity.pUniform.quantum f1 :=
    elimHCNOTH_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (f1 n).gates.length) :=
    PolyBounded.mono (fun n => elimHCNOTH_length (f n).gates) hGates
  let f2 : QuantumFamily := fun n => slideCancelHOutCircuit (f1 n)
  have hU2 : Uniformity.pUniform.quantum f2 :=
    slideCancelHOut_pUniform f1 hU1 hAnc hG1
  have hG2 : PolyBounded (fun n => (f2 n).gates.length) :=
    PolyBounded.mono (fun n => slideCancelHOut_length (f1 n).output (f1 n).gates) hG1
  exact stripTrailing_pUniform f2 hU2 hAnc hG2

/-- **PROVED.** With `ReduceHPUniformOpen` closed, `IrreducibleHadamardCompressionOpen`
    alone implies `SparseHadamardConjecture`. -/
theorem sparseHadamard_of_irreducible_seam :
    PvsBQP.SparseHadamardAttack.IrreducibleHadamardCompressionOpen →
    SparseHadamardConjecture :=
  sparseHadamard_of_reduceH_seams reduceH_pUniform

/-- **PROVED.** With `ReduceHPUniformOpen` closed, `IrreducibleHadamardCompressionOpen`
    alone implies `P_eq_BQP_uniform`. -/
theorem P_eq_BQP_of_irreducible_seam :
    PvsBQP.SparseHadamardAttack.IrreducibleHadamardCompressionOpen →
    P_eq_BQP_uniform :=
  P_eq_BQP_of_reduceH_seams reduceH_pUniform

/-- **PROVED.** Direct `UniformP` closure for any P-uniform polynomial-size deciding
    family whose `reduceH` normal form has `O(log n)` Hadamards, without requiring
    a separate `PUniformQuantum (fun n => reduceH (f n))` assumption. -/
theorem reduced_logHadamard_in_uniformP_direct {f : QuantumFamily} {L : Language}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogRed : LogHadamard (fun n => reduceH (f n))) :
    UniformP L :=
  reduced_logHadamard_in_uniformP hAnc hGates hDec
    (reduceH_pUniform f hU hAnc hGates) hLogRed

end ReduceHUniform
end PvsBQP
