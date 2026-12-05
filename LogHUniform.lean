import RMTop
import SimAcceptGap
import RegisterMachine

/-!
# PR 2: the uniform field of `LogHCompiler`

`RM.emitter` is a structured register-machine program which, run on the buffer
`encodeQuantumCircuit c` (cursor at the end, register `0 = n`), emits exactly
`encodeClassicalCircuit (LHC.compile c)` within `300000 * (B + 1) ^ 5` steps, where
`B = 100 * (n + Ac c) + 100 + |encodeQuantumCircuit c|` (`RM.emitter_spec`).
The degree-5 exponent and the constant `300000` are loose (see the note above `RM.emitter_spec`
in `RMTop.lean`); only polynomiality is used here.
`RegisterMachine.polyTime_compose` turns this into a multi-tape DTM, so `LHC.compile`
preserves P-uniformity on polynomial-size log-Hadamard families. Plugging this into
`SimAcceptGap.lean` closes `SimAcceptTMGap` unconditionally. As a special case (zero Hadamards,
`c = d = 0`), `hfree_puniform_bqp_in_uniformP` puts every language decided by a P-uniform
Hadamard-free polynomial-size quantum family in `UniformP`.
-/

namespace PvsBQP
namespace LogHUniform

open LHC RM

theorem PolyBounded.pow' {f : Nat → Nat} (hf : PolyBounded f) : ∀ k, PolyBounded (fun n => f n ^ k)
  | 0 => PolyBounded.mono (fun n => by simp) (PolyBounded.const 1)
  | k + 1 => PolyBounded.mono (fun n => by rw [Nat.pow_succ]; exact Nat.le_refl _)
      (PolyBounded.mul (PolyBounded.pow' hf k) hf)

/-- **PROVED.** `LHC.compile` preserves P-uniformity on polynomial-size log-Hadamard families. -/
theorem compile_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas)) (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogHadamard f) : PUniformClassical (fun n => compile (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hA : PolyBounded (fun n => Ac (f n)) := (compile_size_poly f hAnc hGates hLog).1
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hB : PolyBounded (fun n => 100 * (n + Ac (f n)) + 100 + Lb n + 1) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.scale 100 (PolyBounded.add hn hA))
      (PolyBounded.const 100)) hLb) (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (100 * (n + Ac (f n)) + 100 + Lb n) 300000 5) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 300000 (PolyBounded.pow' hB 5))
  unfold PUniformClassical
  refine polyTime_compose hU emitter (fun n => encodeClassicalCircuit (compile (f n))) _ hcost ?_
  intro n
  obtain ⟨c, hc, he⟩ := emitter_spec (f n) (100 * (n + Ac (f n)) + 100 + Lb n) (by have := hlen n; omega)
  exact ⟨G (f n), _, c, hc, he⟩

/-- **PROVED.** The full compiler: correctness, size, and P-uniformity. -/
def logHCompiler : LogHCompiler :=
  { logHCircuitCompiler with
    uniform := fun f hU hAnc hGates hLog => compile_pUniform f hU hAnc hGates hLog }

/-- **PROVED (unconditional).** The engineering gap is closed. -/
theorem simAcceptTMGap : SimAcceptTMGap := simAcceptTMGap_of_compiler ⟨logHCompiler⟩

/-- **PROVED (unconditional).** `UniformP` membership for P-uniform Hadamard-free BQP families.
    A Hadamard-free family has `hCount = 0 ≤ 0 * log₂ n + 0`, so it is a log-Hadamard family with
    `c = d = 0` (`hFree_logHadamard`), and the unconditional `simAcceptTMGap` applies directly.
    This is the uniform counterpart of `hfree_bqp_in_P_nonUniform` (`ClassicalSimulation.lean`).
    Note: the route goes through the general log-Hadamard compiler `LHC.compile` and
    `RM.emitter`, so the polynomial overhead is that of the general emitter, not the linear
    overhead a direct gate-by-gate compiler (`compileHFree`, with its own emitting machine)
    would have; such a dedicated P-uniformity proof for `compileHFree` is NOT done here. -/
theorem hfree_puniform_bqp_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : Uniformity.pUniform.quantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) (hDec : DecidesQuantum f L)
    (hH : ∀ n, hCount (f n).gates = 0) :
    UniformP L :=
  simAcceptTMGap f L hU hAnc hGates hDec (hFree_logHadamard hH)

/-- **PROVED (unconditional).** The sparse-Hadamard conjecture implies uniform `P = BQP`. -/
theorem P_eq_BQP_of_sparseHadamard (h : SparseHadamardConjecture) : P_eq_BQP_uniform :=
  _root_.PvsBQP.P_eq_BQP_of_sparseHadamard simAcceptTMGap h

/-- **PROVED (unconditional).** The sparse-Hadamard conjecture is equivalent to uniform `P = BQP`. -/
theorem sparseHadamard_iff_P_eq_BQP : SparseHadamardConjecture ↔ P_eq_BQP_uniform :=
  _root_.PvsBQP.sparseHadamard_iff_P_eq_BQP simAcceptTMGap

end LogHUniform
end PvsBQP
