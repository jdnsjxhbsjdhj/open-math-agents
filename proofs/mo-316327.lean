import OMAStatements.S_mo_316327
import Mathlib

open OMA.S_mo_316327

theorem OMA.solution : type_of% @OMA.S_mo_316327.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Nilpotency of Hodge-bundle Higgs field
    intro R _ V _ _ n E θ hstep hzero
    have hpow : ∀ k i, k ≤ i → i ≤ n → ∀ v ∈ E i, (θ ^ k) v ∈ E (i - k) := by
      intro k
      induction k with
      | zero => intro i _ _ v hv; simpa using hv
      | succ k ih =>
        intro i hki hin v hv
        have h1 : (θ ^ (k + 1)) v = θ ((θ ^ k) v) := by rw [pow_succ']; rfl
        rw [h1]
        have hmem : (θ ^ k) v ∈ E (i - k) := ih i (by omega) hin v hv
        have hres := hstep (i - k) (by omega) (by omega) ((θ ^ k) v) hmem
        simpa [Nat.sub_sub] using hres
    refine ⟨hpow, fun i hin v hv => ?_⟩
    have hsplit : n + 1 = (n - i) + (1 + i) := by omega
    rw [hsplit, pow_add, pow_add]
    have hmem0 : (θ ^ i) v ∈ E 0 := by simpa using hpow i i le_rfl hin v hv
    have h0 : (θ ^ 1) ((θ ^ i) v) = 0 := by simpa using hzero _ hmem0
    change (θ ^ (n - i)) ((θ ^ 1) ((θ ^ i) v)) = 0
    rw [h0, map_zero]
  · -- (2) sl_2-triple eigenspace shifting by +-2
    intro R _ A _ _ h e f he hf μ v hv
    have hjac : ∀ a b c : A,
        h * (a * b - b * a) - (a * b - b * a) * h =
        (h * a - a * h) * b - b * (h * a - a * h) +
        (a * (h * b - b * h) - (h * b - b * h) * a) := fun a b c => by
      noncomm_ring
    constructor
    · rw [hjac e v h, he, hv]
      simp only [two_smul, add_smul, sub_smul, add_mul, mul_add, sub_mul, mul_sub,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_add]
      abel
    · rw [hjac f v h, hf, hv]
      simp only [two_smul, add_smul, sub_smul, neg_mul, mul_neg, add_mul, mul_add,
        sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_add,
        smul_neg]
      abel
  · -- (3) Centralizer Levi subalgebra closure
    intro R _ A _ _ h x y hx hy
    have h1 : h * x = x * h := sub_eq_zero.mp hx
    have h2 : h * y = y * h := sub_eq_zero.mp hy
    calc h * (x * y - y * x) - (x * y - y * x) * h
        = (h * x) * y - (h * y) * x - x * (y * h) + y * (x * h) := by noncomm_ring
      _ = (x * h) * y - (y * h) * x - x * (h * y) + y * (h * x) := by rw [h1, h2]
      _ = x * (h * y) - y * (h * x) - x * (h * y) + y * (h * x) := by noncomm_ring
      _ = 0 := by noncomm_ring
  · -- (4) Abelian 1-eigenspace integrability when g_2 = 0
    intro R _ A _ _ h x y μ hx hy
    have h2 : h * (x * y - y * x) - (x * y - y * x) * h = 2 • (x * y - y * x) := by
      have h1 : h * x = x * h + x := eq_add_of_sub_eq' hx
      have h1' : h * y = y * h + y := eq_add_of_sub_eq' hy
      calc h * (x * y - y * x) - (x * y - y * x) * h
          = (h * x) * y - (h * y) * x - (x * y - y * x) * h := by noncomm_ring
        _ = (x * h + x) * y - (y * h + y) * x - (x * y - y * x) * h := by rw [h1, h1']
        _ = x * (h * y) - y * (h * x) + (x * y - y * x) - (x * y - y * x) * h := by noncomm_ring
        _ = x * (y * h + y) - y * (x * h + x) + (x * y - y * x) - (x * y - y * x) * h := by
            rw [h1, h1']
        _ = 2 • (x * y - y * x) := by rw [two_smul]; noncomm_ring
    exact ⟨h2, fun hvan => hvan (x * y - y * x) h2⟩
