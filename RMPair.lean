import RMEmit

/-!
# The pair gadget `pairGates` as a counter-machine program
-/

namespace PvsBQP
namespace RM

open LHC Ex

def eX : Ex NR := .reg rX
def eD : Ex NR := .add (.add eX (.reg rNN)) (.reg rI3)
def eAa : Ex NR := .add (.add eX (.reg rNN)) (.reg rM)
def eAai : Ex NR := .add eAa (.reg rI3)
def eAai1 : Ex NR := .add eAai (.const 1)
def eS : Ex NR := .add (.add (.add eX (.reg rNN)) (.mul (.const 2) (.reg rM))) (.const 1)
def eS1 : Ex NR := .add eS (.const 1)
def eS2 : Ex NR := .add eS (.const 2)
def eS3 : Ex NR := .add eS (.const 3)
def eAaM : Ex NR := .add eAa (.reg rM)
def eB1i : Ex NR := .add (.reg rB1) (.reg rI3)
def eB2i : Ex NR := .add (.reg rB2) (.reg rI3)
def eB1o : Ex NR := .add (.reg rB1) (.reg rOQ)
def eB1M : Ex NR := .add (.reg rB1) (.reg rM)
def eB2M : Ex NR := .add (.reg rB2) (.reg rM)
def eQl : Ex NR := .add (.add (.reg rNN) (.mul (.const 2) (.reg rM))) (.const 5)
def eXQi : Ex NR := .add (.add eX eQl) (.reg rI3)
def eXim1 : Ex NR := .sub (.add eX (.reg rI3)) (.const 1)
def eXip1 : Ex NR := .add (.add eX (.reg rI3)) (.const 1)
def eXi : Ex NR := .add eX (.reg rI3)
def eNi1 : Ex NR := .sub (.reg rNN) (.add (.reg rI3) (.const 1))

def segD : Stmt NR := .seq (copyM eB1i eD) (.seq (copyM eB2i eD) (notM eD))
def segA : Stmt NR := andM eAai eD eAai1
def segS : Stmt NR :=
  .seq (copyM eB1M eS) (.seq (copyM eB2M eS) (.seq (notM eS) (.seq (andM eAaM eS eS1)
    (.seq (copyM eAaM eS2) (.seq (copyM eS1 eS2) (.seq (copyM eAaM eS3) (notM eS3)))))))
def segC : Stmt NR :=
  .seq (ifE (.reg rI3) .skip (andM eS1 eXim1 eXQi))
    (.seq (ifE eNi1 .skip (andM eS2 eXip1 eXQi)) (andM eS3 eXi eXQi))

def pairBlock : Stmt NR :=
  .seq (loopE rI3 rC3 (.reg rM) segD) (.seq (copyM eB1o eAa) (.seq (loopE rI3 rC3 (.reg rM) segA)
    (.seq segS (loopE rI3 rC3 (.reg rNN) segC))))

theorem rd (ρ : Regs NR) {i m : Nat} (r : Rg) (h1 : r ≠ rI3) (h2 : r ≠ rC3) :
    setR (setR ρ rI3 i) rC3 m r = ρ r := by
  rw [setR_other _ _ h2, setR_other _ _ h1]

set_option hygiene false in
macro "rds" : tactic => `(tactic| try simp (disch := decide) only [setR_other, setR_same, Ex.eval, Ex.AllLe,
  eX, eD, eAa, eAai, eAai1, eS, eS1, eS2, eS3, eAaM, eB1i, eB2i, eB1o, eB1M, eB2M, eQl, eXQi, eXim1,
  eXip1, eXi, eNi1, hX, hB1, hB2, hN, hM, hO, hW, hI, hC])

set_option hygiene false in
macro "rdsh" h:ident : tactic => `(tactic| simp (disch := decide) only [setR_other, setR_same, Ex.eval, Ex.AllLe,
  eX, eD, eAa, eAai, eAai1, eS, eS1, eS2, eS3, eAaM, eB1i, eB2i, eB1o, eB1M, eB2M, eQl, eXQi, eXim1,
  eXip1, eXi, eNi1, hX, hB1, hB2, hN, hM, hO, hW, hI, hC] at $h:ident)

section Block
variable {w : List OutSym}
variable (B : Nat) (ρ : Regs NR) (p x b1 b2 N M oq W : Nat)
variable (hc : Clean ρ) (hX : ρ rX = x) (hB1 : ρ rB1 = b1) (hB2 : ρ rB2 = b2) (hN : ρ rNN = N)
  (hM : ρ rM = M) (hO : ρ rOQ = oq) (hW : ρ rW = W) (hI : ρ rI3 = 0) (hC : ρ rC3 = 0)
  (hbd : 3 * (x + 2 * N + 4 * M + b1 + b2 + oq + 20) + W ≤ B)
include hc hX hB1 hB2 hN hM hO hW hI hC hbd

theorem pairBlock_spec :
    Runs w pairBlock ρ p ρ p (cb B 200000 3) (E W (pairGates M oq N x b1 b2)) := by
  have hcl : ∀ i m, Clean (setR (setR ρ rI3 i) rC3 m) := fun i m =>
    (hc.setR _ (by decide) _).setR _ (by decide) _
  -- segment D
  have s1 := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide) (.reg rM) (by decide)
    segD ρ p hc hI hC (by simp only [AllLe, hM]; omega) 18000 2 (by decide)
    (fun i => E W (copyG (b1 + i) (x + N + i) ++ copyG (b2 + i) (x + N + i) ++ notG (x + N + i)))
    (by
      intro i hi
      simp only [Ex.eval, hM] at hi ⊢
      have v : ∀ r : Rg, r ≠ rI3 → r ≠ rC3 → setR (setR ρ rI3 i) rC3 (M - i) r = ρ r :=
        fun r h1 h2 => rd ρ r h1 h2
      have vI : setR (setR ρ rI3 i) rC3 (M - i) rI3 = i := by
        rw [setR_other _ _ (by decide), setR_same]
      have e1 := copyM_spec (w := w) B eB1i eD (by decide) (by decide) _ p (hcl i (M - i))
        (by simp only [eB1i, eD, eX, AllLe, Ex.eval, vI, v rB1 (by decide) (by decide), hB1]; omega)
        (by simp only [eD, eX, AllLe, Ex.eval, vI, v rX (by decide) (by decide), hX,
              v rNN (by decide) (by decide), hN]; omega)
        (by simp only [eB1i, eD, eX, Ex.eval, vI, v rB1 (by decide) (by decide), hB1,
              v rX (by decide) (by decide), hX, v rNN (by decide) (by decide), hN,
              v rW (by decide) (by decide), hW]; omega)
      have e2 := copyM_spec (w := w) B eB2i eD (by decide) (by decide) _ p (hcl i (M - i))
        (by simp only [eB2i, eD, eX, AllLe, Ex.eval, vI, v rB2 (by decide) (by decide), hB2]; omega)
        (by simp only [eD, eX, AllLe, Ex.eval, vI, v rX (by decide) (by decide), hX,
              v rNN (by decide) (by decide), hN]; omega)
        (by simp only [eB2i, eD, eX, Ex.eval, vI, v rB2 (by decide) (by decide), hB2,
              v rX (by decide) (by decide), hX, v rNN (by decide) (by decide), hN,
              v rW (by decide) (by decide), hW]; omega)
      have e3 := notM_spec (w := w) B eD (by decide) _ p (hcl i (M - i))
        (by simp only [eD, eX, AllLe, Ex.eval, vI, v rX (by decide) (by decide), hX,
              v rNN (by decide) (by decide), hN]; omega)
        (by simp only [eD, eX, Ex.eval, vI, v rX (by decide) (by decide), hX,
              v rNN (by decide) (by decide), hN, v rW (by decide) (by decide), hW]; omega)
      simp only [eB1i, eB2i, eD, eX, Ex.eval, vI, v rB1 (by decide) (by decide), hB1,
        v rB2 (by decide) (by decide), hB2, v rX (by decide) (by decide), hX,
        v rNN (by decide) (by decide), hN, v rW (by decide) (by decide), hW] at e1 e2 e3
      refine Runs.out (Runs.mono (e1.seq (e2.seq e3)) ?_) ?_
      · simp only [cb]; omega
      · rw [E_append, E_append, List.append_assoc])
  have s2 := copyM_spec (w := w) B eB1o eAa (by decide) (by decide) ρ p hc (by rds; omega) (by rds; omega)
    (by rds; omega)
  have s3 := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide) (.reg rM) (by decide)
    segA ρ p hc hI hC (by simp only [AllLe, hM]; omega) 6000 2 (by decide)
    (fun i => E W (andG (x + N + M + i) (x + N + i) (x + N + M + i + 1)))
    (by
      intro i hi
      simp only [Ex.eval, hM] at hi ⊢
      have e := andM_spec (w := w) B eAai eD eAai1 (by decide) (by decide) (by decide) _ p (hcl i (M - i))
        (by rds; omega) (by rds; omega) (by rds; omega) (by rds; omega)
      rdsh e
      exact e)
  have s4 : Runs w segS ρ p ρ p (cb B 50000 2)
      (E W (copyG (b1 + M) (x + N + 2 * M + 1) ++ copyG (b2 + M) (x + N + 2 * M + 1) ++
        notG (x + N + 2 * M + 1) ++ andG (x + N + M + M) (x + N + 2 * M + 1) (x + N + 2 * M + 1 + 1) ++
        (copyG (x + N + M + M) (x + N + 2 * M + 1 + 2) ++ copyG (x + N + 2 * M + 1 + 1) (x + N + 2 * M + 1 + 2)) ++
        (copyG (x + N + M + M) (x + N + 2 * M + 1 + 3) ++ notG (x + N + 2 * M + 1 + 3)))) := by
    have a1 := copyM_spec (w := w) B eB1M eS (by decide) (by decide) ρ p hc (by rds; omega) (by rds; omega) (by rds; omega)
    have a2 := copyM_spec (w := w) B eB2M eS (by decide) (by decide) ρ p hc (by rds; omega) (by rds; omega) (by rds; omega)
    have a3 := notM_spec (w := w) B eS (by decide) ρ p hc (by rds; omega) (by rds; omega)
    have a4 := andM_spec (w := w) B eAaM eS eS1 (by decide) (by decide) (by decide) ρ p hc (by rds; omega)
      (by rds; omega) (by rds; omega) (by rds; omega)
    have a5 := copyM_spec (w := w) B eAaM eS2 (by decide) (by decide) ρ p hc (by rds; omega) (by rds; omega) (by rds; omega)
    have a6 := copyM_spec (w := w) B eS1 eS2 (by decide) (by decide) ρ p hc (by rds; omega) (by rds; omega) (by rds; omega)
    have a7 := copyM_spec (w := w) B eAaM eS3 (by decide) (by decide) ρ p hc (by rds; omega) (by rds; omega) (by rds; omega)
    have a8 := notM_spec (w := w) B eS3 (by decide) ρ p hc (by rds; omega) (by rds; omega)
    rds
    refine Runs.out (Runs.mono (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq a8))))))) ?_) ?_
    · simp only [cb]; omega
    · simp only [E_append, List.append_assoc]; rds
  have s5 := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide) (.reg rNN) (by decide)
    segC ρ p hc hI hC (by simp only [AllLe, hN]; omega) 30000 2 (by decide)
    (fun i => E W (cellGates N x (N + 2 * M + 5) (x + N + 2 * M + 1) i))
    (by
      intro i hi
      simp only [Ex.eval, hN] at hi ⊢
      have z := hcl i (N - i) rCF (by decide)
      have c1 : Runs w (ifE (.reg rI3) .skip (andM eS1 eXim1 eXQi)) (setR (setR ρ rI3 i) rC3 (N - i)) p
          (setR (setR ρ rI3 i) rC3 (N - i)) p (cb B 7000 2)
          (E W (if 0 < i then andG (x + N + 2 * M + 1 + 1) (x + i - 1) (x + (N + 2 * M + 5) + i) else [])) := by
        refine (ifE_spec B (.reg rI3) _ _ _ _ p p (cb B 6000 2) _ z (hcl i (N - i)).tz (by decide) (by decide)
          (by rds; omega) ?_ ?_).mono ?_
        · intro h; rdsh h; rds
          have : ¬ 0 < i := by omega
          simp only [this, ↓reduceIte, E_nil]
          exact (Runs.skip _ p).mono (Nat.zero_le _)
        · intro h; rdsh h; rds
          have : 0 < i := by omega
          simp only [this, ↓reduceIte]
          have e := andM_spec (w := w) B eS1 eXim1 eXQi (by decide) (by decide) (by decide) _ p (hcl i (N - i))
            (by rds; omega) (by rds; omega) (by rds; omega) (by rds; omega)
          rdsh e
          exact e
        · have : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (by omega))
          have : cb B (Ex.reg rI3 : Ex NR).cc (Ex.reg rI3 : Ex NR).dd ≤ cb B 19 2 := cb_d (by decide)
          simp only [cb] at *; omega
      have c2 : Runs w (ifE eNi1 .skip (andM eS2 eXip1 eXQi)) (setR (setR ρ rI3 i) rC3 (N - i)) p
          (setR (setR ρ rI3 i) rC3 (N - i)) p (cb B 7000 2)
          (E W (if i + 1 < N then andG (x + N + 2 * M + 1 + 2) (x + i + 1) (x + (N + 2 * M + 5) + i) else [])) := by
        refine (ifE_spec B eNi1 _ _ _ _ p p (cb B 6000 2) _ z (hcl i (N - i)).tz (by decide) (by decide)
          (by rds; omega) ?_ ?_).mono ?_
        · intro h; rdsh h; rds
          have : ¬ i + 1 < N := by omega
          simp only [this, ↓reduceIte, E_nil]
          exact (Runs.skip _ p).mono (Nat.zero_le _)
        · intro h; rdsh h; rds
          have : i + 1 < N := by omega
          simp only [this, ↓reduceIte]
          have e := andM_spec (w := w) B eS2 eXip1 eXQi (by decide) (by decide) (by decide) _ p (hcl i (N - i))
            (by rds; omega) (by rds; omega) (by rds; omega) (by rds; omega)
          rdsh e
          exact e
        · have : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (by omega))
          have : cb B eNi1.cc eNi1.dd ≤ cb B 200 2 := by
            simp only [eNi1, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_d (by decide)) (cb_c (by decide))
          simp only [cb] at *; omega
      have c3 := andM_spec (w := w) B eS3 eXi eXQi (by decide) (by decide) (by decide) _ p (hcl i (N - i))
        (by rds; omega) (by rds; omega) (by rds; omega) (by rds; omega)
      rds
      refine Runs.out (Runs.mono (c1.seq (c2.seq c3)) ?_) ?_
      · simp only [cb]; omega
      · simp only [cellGates, E_append, List.append_assoc]; rds)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq s5)))
  simp only [Ex.eval, hM, hN] at hall
  refine Runs.out (Runs.mono hall ?_) ?_
  · have hp : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Ex.cc, cb, Nat.reduceAdd] at *; omega
  · simp only [pairGates, E_append, E_flatMap, List.append_assoc]
    rds

end Block

end RM
end PvsBQP
