import OMAStatements.S_mo_349577
import Mathlib

open OMA.S_mo_349577

theorem OMA.solution : type_of% @OMA.S_mo_349577.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Lax commutator derivation and power rule
    intro A _ B L M n
    have hleib : ∀ X Y : A, OMA.S_mo_349577.comm B (X * Y) =
        OMA.S_mo_349577.comm B X * Y + X * OMA.S_mo_349577.comm B Y := fun X Y => by
      unfold OMA.S_mo_349577.comm; noncomm_ring
    refine ⟨hleib L M, ?_⟩
    induction n with
    | zero => simp [OMA.S_mo_349577.comm]
    | succ n ih =>
      rw [pow_succ', hleib L (L ^ n), ih, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, add_comm]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) = n - 1 - k := by omega
      rw [hsub, ← mul_assoc, ← mul_assoc, ← pow_succ']
  · -- (2) Matrix trace of commutator vanishes (isospectrality)
    intro R _ n m B L
    unfold OMA.S_mo_349577.comm
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · -- (3) Baker-Akhiezer plane-wave compatibility
    intro k t x
    have hdx : ∀ s : ℝ, HasDerivAt (kdvBA k t) (k * kdvBA k t s) s := fun s => by
      unfold kdvBA
      have hl : HasDerivAt (fun u : ℝ => k * u - 4 * k ^ 3 * t) k s :=
        (((hasDerivAt_id s).const_mul k).sub_const _).congr_deriv (mul_one k)
      exact hl.exp.congr_deriv (by ring)
    have hdx_eq : deriv (kdvBA k t) = fun s => k * kdvBA k t s := funext fun s => (hdx s).deriv
    have hdx2 : ∀ s : ℝ, HasDerivAt (deriv (kdvBA k t)) (k ^ 2 * kdvBA k t s) s := fun s => by
      rw [hdx_eq]
      exact ((hdx s).const_mul k).congr_deriv (by ring)
    have hdx2_eq : deriv (deriv (kdvBA k t)) = fun s => k ^ 2 * kdvBA k t s :=
      funext fun s => (hdx2 s).deriv
    have hdx3 : HasDerivAt (deriv (deriv (kdvBA k t))) (k ^ 3 * kdvBA k t x) x := by
      rw [hdx2_eq]
      exact ((hdx x).const_mul (k ^ 2)).congr_deriv (by ring)
    have hdt : HasDerivAt (fun s : ℝ => kdvBA k s x) (-4 * k ^ 3 * kdvBA k t x) t := by
      unfold kdvBA
      have hl : HasDerivAt (fun u : ℝ => k * x - 4 * k ^ 3 * u) (-4 * k ^ 3) t :=
        ((hasDerivAt_const t (k * x)).fun_sub ((hasDerivAt_id t).const_mul (4 * k ^ 3))).congr_deriv
          (by ring)
      exact hl.exp.congr_deriv (by ring)
    rw [(hdx2 x).deriv, hdt.deriv, hdx3.deriv]
    exact ⟨rfl, by ring⟩
  · -- (4) Hirota D_1 and D_2 identities
    intro f f' f'' g g' g''
    refine ⟨by unfold hirotaD1; ring, by unfold hirotaD1; ring, by unfold hirotaD2; ring,
      fun hf hg => ?_⟩
    unfold hirotaD1
    field_simp [hf, hg]
    ring
  · -- (5) Exact KdV 1-soliton Hirota bilinear equation
    intro k x t
    dsimp only
    refine ⟨by ring, ?_, ?_⟩
    · unfold hirotaTau
      have hl : HasDerivAt (fun s : ℝ => k * s - k ^ 3 * t) k x :=
        (((hasDerivAt_id x).const_mul k).sub_const _).congr_deriv (mul_one k)
      exact (((hasDerivAt_const x (1 : ℝ)).fun_add hl.exp).congr_deriv (by ring)).deriv
    · unfold hirotaTau
      have hl : HasDerivAt (fun s : ℝ => k * x - k ^ 3 * s) (-k ^ 3) t :=
        ((hasDerivAt_const t (k * x)).fun_sub ((hasDerivAt_id t).const_mul (k ^ 3))).congr_deriv
          (by ring)
      exact (((hasDerivAt_const t (1 : ℝ)).fun_add hl.exp).congr_deriv (by ring)).deriv
