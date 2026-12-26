import Mathlib

namespace OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir

/-- Boolean functions on `n` input bits. -/
abbrev BoolFn (n : ℕ) := (Fin n → Bool) → Bool

/-- Straight-line Boolean circuit over the universal NAND basis with `n` input wires,
two constant wires (`false`, `true`), and `s` NAND gates. -/
structure Circuit (n s : ℕ) where
  left : (i : Fin s) → Fin (n + 2 + i.val)
  right : (i : Fin s) → Fin (n + 2 + i.val)
  out : Fin (n + 2 + s)

/-- Evaluates all wires `0 .. n + 1 + k` of a circuit `C` on input `x`. -/
def evalWires {n s : ℕ} (C : Circuit n s) (x : Fin n → Bool) :
    (k : ℕ) → k ≤ s → Fin (n + 2 + k) → Bool
  | 0, _, w =>
      if h : w.val < n then x ⟨w.val, h⟩
      else if w.val = n then false
      else true
  | k + 1, hk, w =>
      if h : w.val < n + 2 + k then
        evalWires C x k (Nat.le_of_succ_le hk) ⟨w.val, h⟩
      else
        let prev := evalWires C x k (Nat.le_of_succ_le hk)
        let g : Fin s := ⟨k, hk⟩
        !(prev (C.left g) && prev (C.right g))

/-- Output value of a circuit `C` on input `x`. -/
def Circuit.eval {n s : ℕ} (C : Circuit n s) (x : Fin n → Bool) : Bool :=
  evalWires C x s le_rfl C.out

/-- `f` has a NAND circuit of size at most `s`. -/
def HasCircuitOfSize (n s : ℕ) (f : BoolFn n) : Prop :=
  ∃ C : Circuit n s, ∀ x, C.eval x = f x

/-- YES instances of Gap-MCSP with upper threshold `sYes`. -/
def GapMCSPYes (n sYes : ℕ) (f : BoolFn n) : Prop :=
  HasCircuitOfSize n sYes f

/-- NO instances of Gap-MCSP with lower threshold `sNo`. -/
def GapMCSPNo (n sNo : ℕ) (f : BoolFn n) : Prop :=
  ¬ HasCircuitOfSize n sNo f

/-- Input-coordinate permutation equivalence of Boolean functions. -/
def BoolFnIso {n : ℕ} (f g : BoolFn n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ x, g x = f (x ∘ π)

/-- Verifier acceptance predicate for the 3-round interactive proof of Boolean function
permutation equivalence. -/
def isoVerify {n : ℕ} (f g : BoolFn n) (t : BoolFn n × Bool × Equiv.Perm (Fin n)) : Prop :=
  ∀ x, t.1 x = (if t.2.1 then g else f) (x ∘ t.2.2)

/-- Real prover-verifier transcript given witness `π`, prover randomness `σ`, and challenge `b`. -/
def realTranscript {n : ℕ} (f : BoolFn n) (π σ : Equiv.Perm (Fin n)) (b : Bool) :
    BoolFn n × Bool × Equiv.Perm (Fin n) :=
  (fun x => f (x ∘ σ), b, if b then σ * π⁻¹ else σ)

/-- Honest-verifier zero-knowledge simulator transcript. -/
def simTranscript {n : ℕ} (f g : BoolFn n) (τ : Equiv.Perm (Fin n)) (b : Bool) :
    BoolFn n × Bool × Equiv.Perm (Fin n) :=
  (fun x => (if b then g else f) (x ∘ τ), b, τ)

/-- Structural and unconditional zero-knowledge theorem for Gap-MCSP:
(1) For every `k ≥ 6` (`n = 4k`, truth-table length `N = 2^n`), the promise problem
`Gap_{1/4} MCSP` distinguishing circuit size `≤ N^{1/4} = 2^k` from `> N^{3/4} = 2^{3k}`
has disjoint, nonempty YES and NO instance sets (via Shannon's counting lower bound).
(2) Input-coordinate permutations preserve circuit complexity (and hence both YES and NO
instances of Gap-MCSP), and permutation equivalence admits an unconditional 3-round
interactive proof system with perfect completeness, soundness `1/2`, and exact perfect
zero-knowledge simulation. -/
theorem main :
    (∀ k : ℕ, 6 ≤ k →
      (∀ f : BoolFn (4 * k), ¬ (GapMCSPYes (4 * k) (2 ^ k) f ∧ GapMCSPNo (4 * k) (2 ^ (3 * k)) f)) ∧
      (∃ f : BoolFn (4 * k), GapMCSPYes (4 * k) (2 ^ k) f) ∧
      (∃ f : BoolFn (4 * k), GapMCSPNo (4 * k) (2 ^ (3 * k)) f)) ∧
    (∀ {n s : ℕ} {f g : BoolFn n}, BoolFnIso f g → (HasCircuitOfSize n s f ↔ HasCircuitOfSize n s g)) ∧
    (∀ {n : ℕ} (f g : BoolFn n),
      (∀ π : Equiv.Perm (Fin n), (∀ x, g x = f (x ∘ π)) →
        (∀ σ b, isoVerify f g (realTranscript f π σ b)) ∧
        (∀ t, open Classical in
          (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Bool =>
            realTranscript f π p.1 p.2 = t)).card =
          (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Bool =>
            simTranscript f g p.1 p.2 = t)).card)) ∧
      (¬ BoolFnIso f g →
        ∀ (h : BoolFn n) (resp : Bool → Equiv.Perm (Fin n)),
          ¬ (isoVerify f g (h, false, resp false) ∧ isoVerify f g (h, true, resp true)))) := by
  sorry

end OMA.S_tcs500_4754_unconditional_zero_knowledge_for_gap_cir
