import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Polynomial_exists_approximants_at_infty.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Polynomial_exists_branch_near_root.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_exists_polynomial_eq_on_arithProg.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Polynomial_exists_forall_not_isRoot_of_weighted.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_separable_Psi3.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_forall_not_isRoot_Psi3_specialization.lean

/-!
# Avoiding rational 3-isogenies by specialisation

Adapted from Fermat's Last Theorem in Lean 4, copyright 2026 Anthropic, PBC,
licensed under Apache 2.0 (see LICENSE). The proofs are consolidated here with
the external dependencies, duplicated lemmas and intermediate wrappers removed.

Each simple root of the leading form gives a polynomial approximation to a
branch at infinity. The error at a large integer parameter is bounded by a
constant divided by that parameter. If all sufficiently large multiples of M
had rational roots, their bounded denominators would force a vanishing finite
difference on a long monochromatic progression. Interpolation there would
produce a polynomial root of the original family. For the short Weierstrass
model, the leading form is itself a 3-division polynomial of a smooth curve.
-/

namespace HasseWeilSpecialisation

/-! ## Weighted homogeneous parts and polynomial expansions at infinity -/

section

open Polynomial Finset

variable {K : Type*} [Field K]

def WtLe (w D : ℕ) (H : K[X][X]) : Prop := ∀ k j : ℕ, D < j + w * k → (H.coeff k).coeff j = 0

theorem WtLe.coeff_eval_eq_zero {w D : ℕ} {H : K[X][X]} (h : WtLe w D H) {P : K[X]}
    (hP : P.natDegree ≤ w) {e : ℕ} (he : D < e) : (H.eval P).coeff e = 0 := by
  rw [eval_eq_sum_range, finsetSum_coeff]
  refine sum_eq_zero fun k _ => ?_
  rw [coeff_mul]
  refine sum_eq_zero fun cd hcd => ?_
  have hcd' := mem_antidiagonal.mp hcd
  by_cases hc : D < cd.1 + w * k
  · rw [h k cd.1 hc, zero_mul]
  · push Not at hc
    have hd : (P ^ k).natDegree < cd.2 :=
      lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left k hP)) (by lia)
    rw [coeff_eq_zero_of_natDegree_lt hd, mul_zero]

noncomputable def topPart (w D : ℕ) (H : K[X][X]) : K[X] :=
  ∑ k ∈ range (H.natDegree + 1), C ((H.coeff k).coeff (D - w * k)) * X ^ k

theorem coeff_topPart (w D : ℕ) (H : K[X][X]) (k : ℕ) :
    (topPart w D H).coeff k = (H.coeff k).coeff (D - w * k) := by
  rw [topPart, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (p := H)]
    · simp
    · simpa [Nat.lt_succ_iff] using hk

theorem eval_topPart (w D : ℕ) (H : K[X][X]) (y : K) :
    (topPart w D H).eval y = ∑ k ∈ range (H.natDegree + 1), (H.coeff k).coeff (D - w * k) * y ^ k := by
  simp only [topPart, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

set_option maxHeartbeats 4000000 in
theorem WtLe.coeff_eval_top {w D : ℕ} {H : K[X][X]} (h : WtLe w D H) {P : K[X]}
    (hP : P.natDegree ≤ w) : (H.eval P).coeff D = (topPart w D H).eval (P.coeff w) := by
  rw [eval_eq_sum_range, finsetSum_coeff, eval_topPart]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_mul]
  by_cases hwk : w * k ≤ D
  · rw [sum_eq_single (D - w * k, w * k)]
    · rw [mul_comm w k, coeff_pow_of_natDegree_le hP]
    · intro cd hcd hne
      have hcd' := mem_antidiagonal.mp hcd
      rcases lt_trichotomy cd.1 (D - w * k) with hlt | heq | hgt
      · have hd : (P ^ k).natDegree < cd.2 :=
          lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left k hP)) (by lia)
        rw [coeff_eq_zero_of_natDegree_lt hd, mul_zero]
      · exfalso; apply hne; ext <;> simp <;> lia
      · rw [h k cd.1 (by lia), zero_mul]
    · intro hmem
      exfalso; exact hmem (mem_antidiagonal.mpr (by simp; lia))
  · push Not at hwk
    have h0 : (H.coeff k).coeff (D - w * k) = 0 := by
      rw [Nat.sub_eq_zero_of_le hwk.le]; exact h k 0 (by lia)
    rw [h0, zero_mul]
    refine sum_eq_zero fun cd hcd => ?_
    rw [h k cd.1 (by lia), zero_mul]

set_option maxHeartbeats 4000000 in
theorem WtLe.hasseDeriv {w D : ℕ} {H : K[X][X]} (h : WtLe w D H) (m : ℕ) :
    WtLe w (D - m * w) (hasseDeriv m H) := by
  intro k j hj
  rw [hasseDeriv_coeff, ← C_eq_natCast, coeff_C_mul, h (k + m) j (by
    rcases le_or_gt (m * w) D with hm | hm
    · have : D - m * w + m * w = D := Nat.sub_add_cancel hm
      nlinarith
    · nlinarith), mul_zero]

theorem topPart_derivative {w D : ℕ} (H : K[X][X]) :
    topPart w (D - w) (derivative H) = derivative (topPart w D H) := by
  ext k
  rw [coeff_derivative, coeff_topPart, coeff_topPart, coeff_derivative, ← Nat.cast_succ,
    coeff_mul_natCast, Nat.cast_succ]
  congr 2
  rw [Nat.mul_succ]
  lia

theorem eval_add_eq_sum_hasseDeriv (F : K[X][X]) (P Q : K[X]) :
    F.eval (P + Q) = ∑ m ∈ range (F.natDegree + 1), (hasseDeriv m F).eval P * Q ^ m := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

theorem coeff_mul_C_mul_X_pow' (A : K[X]) (a : K) (i e : ℕ) :
    (A * (C a * X ^ i)).coeff e = if i ≤ e then a * A.coeff (e - i) else 0 := by
  split_ifs with hi
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← mul_assoc, mul_comm A, mul_assoc, coeff_C_mul, add_comm i d, coeff_mul_X_pow,
      Nat.add_sub_cancel]
  · push Not at hi
    rw [← mul_assoc, mul_comm A, mul_assoc, coeff_C_mul, coeff_mul_X_pow', if_neg hi.not_ge,
      mul_zero]

theorem sum_range_eq_of_vanish {M : Type*} [AddCommMonoid M] {f : ℕ → M} {A B : ℕ}
    (hA : ∀ k, A ≤ k → f k = 0) (hB : ∀ k, B ≤ k → f k = 0) :
    ∑ k ∈ range A, f k = ∑ k ∈ range B, f k := by
  have key : ∀ {X Y : ℕ}, (∀ k, X ≤ k → f k = 0) → X ≤ Y → ∑ k ∈ range X, f k = ∑ k ∈ range Y, f k :=
    fun hX hXY => sum_subset (range_subset_range.mpr hXY) fun k _ hk =>
      hX k (not_lt.mp fun h => hk (mem_range.mpr h))
  rcases le_total A B with h | h
  · exact key hA h
  · exact (key hB h).symm

set_option maxHeartbeats 4000000 in
theorem coeff_eval_add_monomial {n w : ℕ} {F : K[X][X]} (hF : F.natDegree ≤ n)
    (hwt : WtLe w (n * w) F) {P : K[X]} (hP : P.natDegree ≤ w) {j : ℕ} (hj : j < w) (δ : K)
    (hn : 0 < n) (e : ℕ) (he : n * w - w + j ≤ e) :
    (F.eval (P + C δ * X ^ j)).coeff e = (F.eval P).coeff e +
      if e = n * w - w + j then δ * (derivative (topPart w (n * w) F)).eval (P.coeff w) else 0 := by
  have hwle : w ≤ n * w := Nat.le_mul_of_pos_left w hn
  rw [eval_add_eq_sum_hasseDeriv, finsetSum_coeff]

  have key2 : ∀ m, 2 ≤ m → ((hasseDeriv m F).eval P * (C δ * X ^ j) ^ m).coeff e = 0 := by
    intro m h2
    rcases le_or_gt m n with hmn | hmn
    · rw [mul_pow, ← C_pow, ← pow_mul, coeff_mul_C_mul_X_pow']
      split_ifs with hi
      · rw [(hwt.hasseDeriv m).coeff_eval_eq_zero hP, mul_zero]
        have h1 : m * w ≤ n * w := Nat.mul_le_mul_right w hmn
        zify [h1, hi, hwle] at he ⊢
        nlinarith
      · rfl
    · rw [hasseDeriv_eq_zero_of_lt_natDegree F m (lt_of_le_of_lt hF hmn), eval_zero, zero_mul,
        coeff_zero]
  have keyN : ∀ m, F.natDegree + 1 ≤ m → ((hasseDeriv m F).eval P * (C δ * X ^ j) ^ m).coeff e = 0 :=
    fun m hm => by
      rw [hasseDeriv_eq_zero_of_lt_natDegree F m (by lia), eval_zero, zero_mul, coeff_zero]
  rw [sum_range_eq_of_vanish keyN key2, sum_range_succ, sum_range_one, pow_zero, mul_one,
    hasseDeriv_zero', pow_one, hasseDeriv_one', coeff_mul_C_mul_X_pow', if_pos (by lia)]
  congr 1
  split_ifs with heq
  · subst heq
    rw [show n * w - w + j - j = n * w - w by lia]
    have h1 : WtLe w (n * w - w) (derivative F) := by
      have := hwt.hasseDeriv 1
      rwa [one_mul, hasseDeriv_one'] at this
    rw [h1.coeff_eval_top hP, topPart_derivative F]
  · have h1 : WtLe w (n * w - w) (derivative F) := by
      have := hwt.hasseDeriv 1
      rwa [one_mul, hasseDeriv_one'] at this
    rw [h1.coeff_eval_eq_zero hP (by lia), mul_zero]

theorem stage_zero {n w : ℕ} {F : K[X][X]} (hwt : WtLe w (n * w) F) (r : K)
    (h0 : (topPart w (n * w) F).eval r = 0) :
    ∀ e, n * w ≤ e → (F.eval (C r * X ^ w)).coeff e = 0 := by
  have hP : (C r * X ^ w : K[X]).natDegree ≤ w := (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le w)
  intro e he
  rcases he.lt_or_eq with hlt | heq
  · exact hwt.coeff_eval_eq_zero hP hlt
  · subst heq
    rw [hwt.coeff_eval_top hP, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, h0]

set_option maxHeartbeats 4000000 in
theorem exists_approximant {n w : ℕ} {F : K[X][X]} (hF : F.natDegree ≤ n) (hn : 0 < n)
    (hwt : WtLe w (n * w) F) (r : K) (h0 : (topPart w (n * w) F).eval r = 0)
    (h1 : (derivative (topPart w (n * w) F)).eval r ≠ 0) :
    ∃ P : K[X], P.natDegree ≤ w ∧ P.coeff w = r ∧ ∀ e, n * w - w ≤ e → (F.eval P).coeff e = 0 := by

  suffices ∀ s, s ≤ w → ∃ P : K[X], P.natDegree ≤ w ∧ P.coeff w = r ∧
      ∀ e, n * w - s ≤ e → (F.eval P).coeff e = 0 by
    exact this w le_rfl
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨C r * X ^ w, (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le w), ?_, ?_⟩
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    · simpa using stage_zero hwt r h0
  | succ s ih =>
    intro hs
    obtain ⟨P, hPdeg, hPw, hPe⟩ := ih (Nat.le_of_succ_le hs)
    have hwle : w ≤ n * w := Nat.le_mul_of_pos_left w hn

    set j := w - (s + 1) with hj
    have hjw : j < w := by lia
    have hej : n * w - w + j = n * w - (s + 1) := by lia
    set δ : K := -(F.eval P).coeff (n * w - (s + 1)) / (derivative (topPart w (n * w) F)).eval r
    refine ⟨P + C δ * X ^ j, ?_, ?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le hPdeg ((natDegree_C_mul_le _ _).trans
        ((natDegree_X_pow_le j).trans hjw.le)))
    · rw [coeff_add, coeff_C_mul, coeff_X_pow, if_neg (by lia), mul_zero, add_zero, hPw]
    · intro e he
      rw [coeff_eval_add_monomial hF hwt hPdeg hjw δ hn e (by lia), hPw]
      split_ifs with heq
      · rw [heq, hej, div_mul_cancel₀ _ h1, add_neg_cancel]
      · rw [add_zero]
        exact hPe e (by lia)

set_option maxHeartbeats 4000000 in
theorem wt_lt_of_eval_approximants {n w D₀ : ℕ} {R : K[X][X]}
    (hRdeg : ∀ k, n ≤ k → R.coeff k = 0) (P : Fin n → K[X]) (hP : ∀ i, (P i).natDegree ≤ w)
    (hinj : Function.Injective fun i => (P i).coeff w)
    (heval : ∀ i e, D₀ ≤ e → ((R.eval (P i)).coeff e) = 0) :
    ∀ k j, D₀ ≤ j + w * k → (R.coeff k).coeff j = 0 := by
  classical
  by_contra hcon
  push Not at hcon

  set S : Finset ℕ := R.support.biUnion fun k => ((R.coeff k).support).image fun j => j + w * k
    with hS
  have hmemS : ∀ {k j}, (R.coeff k).coeff j ≠ 0 → j + w * k ∈ S := by
    intro k j h
    refine mem_biUnion.mpr ⟨k, mem_support_iff.mpr ?_, mem_image.mpr ⟨j, mem_support_iff.mpr h, rfl⟩⟩
    intro hk; rw [hk, coeff_zero] at h; exact h rfl
  obtain ⟨k₀, j₀, hkj₀, hne₀⟩ := hcon
  have hSne : S.Nonempty := ⟨_, hmemS hne₀⟩
  set d := S.max' hSne with hd
  have hdmem : d ∈ S := max'_mem S hSne
  have hdle : ∀ {k j}, (R.coeff k).coeff j ≠ 0 → j + w * k ≤ d := fun h => le_max' S _ (hmemS h)

  have hRd : WtLe w d R := fun k j hj => by
    by_contra h; exact absurd (hdle h) (not_le.mpr hj)
  have hD₀d : D₀ ≤ d := hkj₀.trans (hdle hne₀)

  set ρ := topPart w d R with hρ
  have hρdeg : ρ.natDegree < n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · exfalso
      subst hn0
      obtain ⟨k, hk, hk'⟩ := mem_biUnion.mp hdmem
      exact (mem_support_iff.mp hk) (hRdeg k (Nat.zero_le k))
    · rw [Nat.lt_iff_le_pred hnpos]
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [hρ, coeff_topPart, hRdeg k (by exact_mod_cast Nat.le_of_pred_lt hk), coeff_zero]
  have hρne : ρ ≠ 0 := by
    obtain ⟨k, hk, hk'⟩ := mem_biUnion.mp hdmem
    obtain ⟨j, hj, hjk⟩ := mem_image.mp hk'
    intro h0
    have := congr_arg (fun q => q.coeff k) h0
    simp only [hρ, coeff_topPart, coeff_zero] at this
    rw [← hjk, Nat.add_sub_cancel] at this
    exact (mem_support_iff.mp hj) this
  have hroots : ∀ i, ρ.eval ((P i).coeff w) = 0 := fun i => by
    rw [hρ, ← hRd.coeff_eval_top (hP i), heval i d hD₀d]
  have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero ρ hinj hroots (by simpa using hρdeg)
  exact hρne this

theorem topPart_eq_sum {n w : ℕ} (F : K[X][X]) (hF : F.natDegree ≤ n) :
    topPart w (n * w) F = ∑ k ∈ range (n + 1), C ((F.coeff k).coeff (w * (n - k))) * X ^ k := by
  ext k
  rw [coeff_topPart, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with hk
  · congr 1
    rw [Nat.mul_sub, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (p := F) (by simp at hk; lia), coeff_zero]

set_option maxHeartbeats 4000000 in
theorem exists_approximants_at_infty (n w : ℕ) (F : K[X][X]) (hF : F.natDegree ≤ n)
    (hwt : ∀ k j : ℕ, w * (n - k) < j → (F.coeff k).coeff j = 0) (c : K) (hlead : F.coeff n = C c)
    (r : Fin n → K) (hr : Function.Injective r)
    (h0 : ∀ i, (∑ k ∈ Finset.range (n + 1), C ((F.coeff k).coeff (w * (n - k))) * X ^ k).eval (r i) = 0)
    (h1 : ∀ i, (derivative (∑ k ∈ Finset.range (n + 1),
      C ((F.coeff k).coeff (w * (n - k))) * X ^ k)).eval (r i) ≠ 0) :
    ∃ P : Fin n → K[X], (∀ i, (P i).natDegree ≤ w) ∧ (∀ i, (P i).coeff w = r i) ∧
      ∀ k j : ℕ, w * (n - k) ≤ j + w →
        ((F - C (C c) * ∏ i, (X - C (P i))).coeff k).coeff j = 0 := by
  classical

  have hwtF : WtLe w (n * w) F := by
    intro k j hj
    rcases le_or_gt k n with hk | hk
    · have hwk : w * k ≤ w * n := Nat.mul_le_mul_left w hk
      rw [mul_comm n w] at hj
      exact hwt k j (by rw [Nat.mul_sub]; lia)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hk), coeff_zero]
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  ·
    subst hn0
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun k j hkj => ?_⟩
    have hFC : F = C (C c) := by
      rw [eq_C_of_natDegree_le_zero hF, ← hlead]
    rw [hFC, Finset.univ_eq_empty, prod_empty, mul_one, sub_self, coeff_zero, coeff_zero]
  rw [← topPart_eq_sum F hF] at h0 h1

  choose P hPdeg hPw hPe using fun i => exists_approximant hF hn hwtF (r i) (h0 i) (h1 i)
  refine ⟨P, hPdeg, hPw, ?_⟩

  set R := F - C (C c) * ∏ i, (X - C (P i)) with hRdef
  have hRdeg : ∀ k, n ≤ k → R.coeff k = 0 := by
    intro k hk
    have hmonic : (∏ i, (X - C (P i)) : K[X][X]).Monic := monic_prod_of_monic _ _ fun i _ =>
      monic_X_sub_C (P i)
    have hdegp : (∏ i, (X - C (P i)) : K[X][X]).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (P i)]
      simp
    rcases hk.lt_or_eq with hlt | heq
    · rw [hRdef, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hlt),
        coeff_eq_zero_of_natDegree_lt (by rw [hdegp]; exact hlt), mul_zero, sub_zero]
    · subst heq
      rw [hRdef, coeff_sub, coeff_C_mul, hlead]
      have : (∏ i, (X - C (P i)) : K[X][X]).coeff n = 1 := by
        have h1 := hmonic.coeff_natDegree; rwa [hdegp] at h1
      rw [this, mul_one, sub_self]
  have heval : ∀ i e, n * w - w ≤ e → (R.eval (P i)).coeff e = 0 := by
    intro i e he
    rw [hRdef, eval_sub, eval_mul, eval_C, eval_prod, coeff_sub]
    rw [prod_eq_zero (mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self]), mul_zero,
      coeff_zero, sub_zero]
    exact hPe i e he
  have hinj : Function.Injective fun i => (P i).coeff w := by
    intro i j hij; apply hr; simp only [hPw] at hij; exact hij
  intro k j hkj
  refine wt_lt_of_eval_approximants hRdeg P hPdeg hinj heval k j ?_
  rcases le_or_gt k n with hk | hk
  · have hwk : w * k ≤ w * n := Nat.mul_le_mul_left w hk
    rw [Nat.mul_sub] at hkj
    rw [mul_comm n w]
    lia
  · have : n * w ≤ w * k := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left w hk.le
    lia

end

/-! ## Complex estimates for the distance to a branch -/

section

open Polynomial Finset

noncomputable def bnd (p : ℂ[X]) (d : ℕ) : ℝ := ∑ i ∈ range (d + 1), ‖p.coeff i‖

theorem bnd_nonneg (p : ℂ[X]) (d : ℕ) : 0 ≤ bnd p d := sum_nonneg fun _ _ => norm_nonneg _

theorem norm_eval_le_bnd (p : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d) {t : ℂ} (ht : 1 ≤ ‖t‖) :
    ‖p.eval t‖ ≤ bnd p d * ‖t‖ ^ d := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), bnd, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    (norm_nonneg _)

set_option maxHeartbeats 4000000 in
theorem norm_eval_ge (q : ℂ[X]) {w : ℕ} (hq : q.natDegree ≤ w) {t : ℂ} (ht : 1 ≤ ‖t‖) :
    ‖q.coeff w‖ * ‖t‖ ^ w - bnd (q - C (q.coeff w) * X ^ w) (w - 1) * ‖t‖ ^ (w - 1) ≤ ‖q.eval t‖ := by
  set q' := q - C (q.coeff w) * X ^ w with hq'
  have hq'deg : q'.natDegree ≤ w - 1 := by
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      have : q' = 0 := by
        rw [hq', eq_C_of_natDegree_le_zero hq, coeff_C_zero, pow_zero, mul_one, sub_self]
      rw [this, natDegree_zero]
    · rw [Nat.le_sub_one_iff_lt hw]
      refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) (Nat.sub_one_lt hw.ne')
      have hi' : w - 1 < i := by exact_mod_cast hi
      rw [hq', coeff_sub, coeff_C_mul, coeff_X_pow]
      have hwi : w ≤ i := by lia
      rcases hwi.lt_or_eq with hlt | heq
      · rw [if_neg hlt.ne', mul_zero, sub_zero]; exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hlt)
      · subst heq; simp
  have hdecomp : q.eval t = q.coeff w * t ^ w + q'.eval t := by
    rw [hq', eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
  have h1 := norm_eval_le_bnd q' hq'deg ht
  rw [hdecomp]
  have h2 : ‖q.coeff w * t ^ w‖ - ‖q'.eval t‖ ≤ ‖q.coeff w * t ^ w + q'.eval t‖ := by
    have := norm_sub_norm_le (q.coeff w * t ^ w) (-q'.eval t)
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_mul, norm_pow] at h2
  linarith only [h1, h2]

theorem eval_map_eval (H : ℂ[X][X]) (t x : ℂ) :
    (H.map (evalRingHom t)).eval x = ∑ k ∈ range (H.natDegree + 1), (H.coeff k).eval t * x ^ k := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map, coe_evalRingHom]

theorem eval_map_factorization (F : ℂ[X][X]) (c : ℂ) {n : ℕ} (P : Fin n → ℂ[X]) (t x : ℂ) :
    (F.map (evalRingHom t)).eval x = c * ∏ i, (x - (P i).eval t) +
      ((F - C (C c) * ∏ i, (X - C (P i))).map (evalRingHom t)).eval x := by
  have : F = C (C c) * ∏ i, (X - C (P i)) + (F - C (C c) * ∏ i, (X - C (P i))) := by ring
  conv_lhs => rw [this]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_C,
    map_X, coe_evalRingHom, eval_C, eval_add, eval_mul, eval_prod, eval_sub, eval_X]

set_option maxHeartbeats 4000000 in
theorem root_bound {n : ℕ} (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) (f : ℕ → ℂ) (hf : f n = c) {M : ℝ}
    (hM : 0 ≤ M) (hfk : ∀ k, k < n → ‖f k‖ ≤ ‖c‖ * M ^ (n - k)) {x : ℂ}
    (hx : ∑ k ∈ range (n + 1), f k * x ^ k = 0) : ‖x‖ ≤ 2 * n * M := by
  by_contra hxM
  push Not at hxM
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hxM
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMx : M ≤ ‖x‖ := by nlinarith only [hxM, hn1, hM]

  rw [sum_range_succ, hf] at hx
  have heq : ‖c‖ * ‖x‖ ^ n = ‖∑ k ∈ range n, f k * x ^ k‖ := by
    rw [← norm_pow, ← norm_mul, ← norm_neg, show -(c * x ^ n) = ∑ k ∈ range n, f k * x ^ k by
      rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add, hx]]

  have hterm : ∀ k ∈ range n, ‖f k * x ^ k‖ ≤ ‖c‖ * (M * ‖x‖ ^ (n - 1)) := by
    intro k hk
    have hkn := mem_range.mp hk
    rw [norm_mul, norm_pow]
    obtain ⟨m, hm, hmk⟩ : ∃ m, n - k = m + 1 ∧ m + k = n - 1 := ⟨n - k - 1, by lia, by lia⟩
    calc ‖f k‖ * ‖x‖ ^ k ≤ ‖c‖ * M ^ (n - k) * ‖x‖ ^ k :=
          mul_le_mul_of_nonneg_right (hfk k hkn) (by positivity)
      _ = ‖c‖ * (M * (M ^ m * ‖x‖ ^ k)) := by
          rw [hm, pow_succ]; ring
      _ ≤ ‖c‖ * (M * (‖x‖ ^ m * ‖x‖ ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hMx _) (by positivity)) hM) hcpos.le
      _ = ‖c‖ * (M * ‖x‖ ^ (n - 1)) := by
          rw [← pow_add, hmk]
  have hsum : ‖∑ k ∈ range n, f k * x ^ k‖ ≤ n * (‖c‖ * (M * ‖x‖ ^ (n - 1))) := by
    refine (norm_sum_le _ _).trans ?_
    have := sum_le_sum hterm
    rwa [sum_const, card_range, nsmul_eq_mul] at this

  have hlt : n * (‖c‖ * (M * ‖x‖ ^ (n - 1))) < ‖c‖ * ‖x‖ ^ n := by
    have : ‖x‖ ^ n = ‖x‖ * ‖x‖ ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by lia]
    rw [this]
    have h1 : 0 < ‖x‖ ^ (n - 1) := by positivity
    have h2 : (n : ℝ) * M < ‖x‖ := by nlinarith only [hxM, hnpos, hM]
    calc (n : ℝ) * (‖c‖ * (M * ‖x‖ ^ (n - 1))) = ‖c‖ * ‖x‖ ^ (n - 1) * (n * M) := by ring
      _ < ‖c‖ * ‖x‖ ^ (n - 1) * ‖x‖ := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ‖c‖ * (‖x‖ * ‖x‖ ^ (n - 1)) := by ring
  linarith only [heq, hsum, hlt]

set_option maxHeartbeats 4000000 in
theorem exists_branch_near_root {n w : ℕ} (F : ℂ[X][X]) (hF : F.natDegree ≤ n)
    (hwt : ∀ k j : ℕ, w * (n - k) < j → (F.coeff k).coeff j = 0) (c : ℂ) (hc : c ≠ 0)
    (hlead : F.coeff n = C c) (P : Fin n → ℂ[X]) (hP : ∀ i, (P i).natDegree ≤ w)
    (hPinj : Function.Injective fun i => (P i).coeff w)
    (hR : ∀ k j : ℕ, w * (n - k) ≤ j + w → ((F - C (C c) * ∏ i, (X - C (P i))).coeff k).coeff j = 0) :
    ∃ C₀ T : ℝ, 0 < C₀ ∧ ∀ t : ℂ, T ≤ ‖t‖ → ∀ x : ℂ, (F.map (Polynomial.evalRingHom t)).IsRoot x →
      ∃ i, ‖x - (P i).eval t‖ ≤ C₀ / ‖t‖ := by
  classical
  set R := F - C (C c) * ∏ i, (X - C (P i)) with hRdef

  by_cases hR0 : R = 0
  · refine ⟨1, 1, one_pos, fun t ht x hx => ?_⟩
    have h := eval_map_factorization F c P t x
    rw [← hRdef, hR0, Polynomial.map_zero, eval_zero, add_zero, hx.eq_zero] at h
    obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left hc)
    exact ⟨i, by rw [sub_eq_zero.mp hi, sub_self, norm_zero]; positivity⟩

  obtain ⟨k₁, j₁, hne₁⟩ : ∃ k j, (R.coeff k).coeff j ≠ 0 := by
    by_contra h; push Not at h
    exact hR0 (Polynomial.ext fun k => Polynomial.ext fun j => by rw [h k j]; simp)
  have hslot₁ : j₁ + w < w * (n - k₁) := not_le.mp fun h => hne₁ (hR k₁ j₁ h)
  have hn2 : 2 ≤ n := by
    by_contra h; push Not at h
    have : n - k₁ ≤ 1 := by lia
    have := Nat.mul_le_mul_left w this; lia
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hslot₁
    · exact h
  have hn : 0 < n := by lia
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc

  have hRcoeff : ∀ k, n - 1 ≤ k → R.coeff k = 0 := fun k hk =>
    Polynomial.ext fun j => by
      rw [coeff_zero]; exact hR k j (by have : n - k ≤ 1 := by lia
                                        have := Nat.mul_le_mul_left w this; lia)
  have hRnat : R.natDegree < n := by
    have : R.natDegree ≤ n - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hRcoeff k hk.le
    lia
  have hRdeg : ∀ k, k + 2 ≤ n → (R.coeff k).natDegree ≤ w * (n - k) - w - 1 := by
    intro k hk
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hR k j ?_
    have hj' : w * (n - k) - w - 1 < j := by exact_mod_cast hj
    lia

  set L : ℝ := 1 + ∑ k ∈ range n, bnd (F.coeff k) (w * (n - k)) / ‖c‖ with hL
  have hL1 : 1 ≤ L := by
    rw [hL]; refine le_add_of_nonneg_right (sum_nonneg fun k _ => div_nonneg (bnd_nonneg _ _) hcpos.le)
  have hLk : ∀ k, k < n → bnd (F.coeff k) (w * (n - k)) ≤ ‖c‖ * L := by
    intro k hk
    have : bnd (F.coeff k) (w * (n - k)) / ‖c‖ ≤ ∑ k ∈ range n, bnd (F.coeff k) (w * (n - k)) / ‖c‖ :=
      single_le_sum (f := fun k => bnd (F.coeff k) (w * (n - k)) / ‖c‖)
        (fun k _ => div_nonneg (bnd_nonneg _ _) hcpos.le) (mem_range.mpr hk)
    rw [div_le_iff₀ hcpos] at this
    rw [hL]
    linarith only [this, hcpos]

  set pairs := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2 with hpairs
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, hn⟩, ⟨1, hn2⟩), by simp [hpairs, Fin.ext_iff]⟩
  set dif : Fin n × Fin n → ℂ[X] := fun p => P p.1 - P p.2 with hdif
  set κ : ℝ := pairs.inf' hpairs_ne fun p => ‖(dif p).coeff w‖ / 2 with hκ
  set T₁ : ℝ := pairs.sup' hpairs_ne fun p =>
    2 * bnd (dif p - C ((dif p).coeff w) * X ^ w) (w - 1) / ‖(dif p).coeff w‖ with hT₁
  have hdw : ∀ p ∈ pairs, (dif p).coeff w ≠ 0 := by
    intro p hp
    have hp' : p.1 ≠ p.2 := (mem_filter.mp hp).2
    rw [hdif]; dsimp only; rw [coeff_sub, sub_ne_zero]
    exact fun h => hp' (hPinj h)
  have hκpos : 0 < κ := by
    rw [hκ, Finset.lt_inf'_iff]
    intro p hp
    exact div_pos (norm_pos_iff.mpr (hdw p hp)) two_pos

  have hsep : ∀ t : ℂ, 1 ≤ ‖t‖ → T₁ ≤ ‖t‖ → ∀ i j, i ≠ j →
      κ * ‖t‖ ^ w ≤ ‖(P i).eval t - (P j).eval t‖ := by
    intro t ht1 htT i j hij
    have hp : (i, j) ∈ pairs := by simp [hpairs, hij]
    have hdeg : (dif (i, j)).natDegree ≤ w := (natDegree_sub_le _ _).trans (max_le (hP i) (hP j))
    have hlow := norm_eval_ge (dif (i, j)) hdeg ht1
    rw [show (dif (i, j)).eval t = (P i).eval t - (P j).eval t by simp [hdif]] at hlow
    set a := ‖(dif (i, j)).coeff w‖
    set Bq := bnd (dif (i, j) - C ((dif (i, j)).coeff w) * X ^ w) (w - 1)
    have hapos : 0 < a := norm_pos_iff.mpr (hdw _ hp)
    have hκle : κ ≤ a / 2 := Finset.inf'_le _ hp
    have hTle : 2 * Bq / a ≤ ‖t‖ := le_trans (Finset.le_sup' (f := fun p =>
      2 * bnd (dif p - C ((dif p).coeff w) * X ^ w) (w - 1) / ‖(dif p).coeff w‖) hp) htT
    have hBq0 : 0 ≤ Bq := bnd_nonneg _ _

    have hpow : ‖t‖ ^ w = ‖t‖ * ‖t‖ ^ (w - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hw1]
    have h1 : Bq * ‖t‖ ^ (w - 1) ≤ a / 2 * ‖t‖ ^ w := by
      rw [hpow]
      have h2 : Bq ≤ a / 2 * ‖t‖ := by
        rw [div_le_iff₀ hapos] at hTle; linarith only [hTle]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : κ * ‖t‖ ^ w ≤ a / 2 * ‖t‖ ^ w := mul_le_mul_of_nonneg_right hκle (by positivity)
    linarith only [h1, h4, hlow]

  set Λ : ℝ := 2 * n * L with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set C₂ : ℝ := ∑ k ∈ range n, bnd (R.coeff k) (w * (n - k) - w - 1) * Λ ^ k with hC₂
  have hC₂0 : 0 ≤ C₂ := sum_nonneg fun k _ => mul_nonneg (bnd_nonneg _ _) (by positivity)

  set C₀ : ℝ := C₂ / (‖c‖ * (κ / 2) ^ (n - 1)) + 1 with hC₀
  have hden : 0 < ‖c‖ * (κ / 2) ^ (n - 1) := by positivity
  have hC₀pos : 0 < C₀ := by rw [hC₀]; positivity
  refine ⟨C₀, max 1 T₁, hC₀pos, fun t ht x hx => ?_⟩
  have ht1 : 1 ≤ ‖t‖ := le_trans (le_max_left _ _) ht
  have htT : T₁ ≤ ‖t‖ := le_trans (le_max_right _ _) ht
  have htpos : 0 < ‖t‖ := lt_of_lt_of_le one_pos ht1

  have hdegF : ∀ k, (F.coeff k).natDegree ≤ w * (n - k) := fun k =>
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hwt k j (by exact_mod_cast hj)

  have hxroot : ∑ k ∈ range (n + 1), (F.coeff k).eval t * x ^ k = 0 := by
    have h : (F.map (evalRingHom t)).eval x = 0 := hx
    rw [eval_map_eval] at h
    rw [← h]
    symm
    refine sum_subset (range_subset_range.mpr (by lia)) fun k _ hk' => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hk'; lia), eval_zero, zero_mul]
  have hxbd : ‖x‖ ≤ Λ * ‖t‖ ^ w := by
    have key := root_bound hn hc (fun k => (F.coeff k).eval t) (by simp [hlead])
      (M := L * ‖t‖ ^ w) (by positivity) ?_ hxroot
    · simpa [hΛ, mul_assoc] using key
    · intro k hk
      calc ‖(F.coeff k).eval t‖ ≤ bnd (F.coeff k) (w * (n - k)) * ‖t‖ ^ (w * (n - k)) :=
            norm_eval_le_bnd _ (hdegF k) ht1
        _ ≤ ‖c‖ * L * ‖t‖ ^ (w * (n - k)) :=
            mul_le_mul_of_nonneg_right (hLk k hk) (by positivity)
        _ ≤ ‖c‖ * L ^ (n - k) * ‖t‖ ^ (w * (n - k)) := by
            gcongr
            exact le_self_pow₀ hL1 (by lia)
        _ = ‖c‖ * (L * ‖t‖ ^ w) ^ (n - k) := by
            rw [mul_pow, ← pow_mul, mul_comm w (n - k)]; ring

  have hRx : ‖(R.map (evalRingHom t)).eval x‖ ≤ C₂ * ‖t‖ ^ (n * w - w - 1) := by
    rw [eval_map_eval]
    have hext : ∑ k ∈ range (R.natDegree + 1), (R.coeff k).eval t * x ^ k =
        ∑ k ∈ range n, (R.coeff k).eval t * x ^ k := by
      refine sum_subset (range_subset_range.mpr (by lia)) fun k _ hk' => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by simp at hk'; lia), eval_zero, zero_mul]
    rw [hext, hC₂, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    have hkn := mem_range.mp hk
    rcases Nat.lt_or_ge k (n - 1) with hk2 | hk2
    · rw [norm_mul, norm_pow]
      have hwk : w * k + 2 * w ≤ w * n := by
        have := Nat.mul_le_mul_left w (show k + 2 ≤ n by lia); rw [Nat.mul_add] at this; lia
      have hexp : w * (n - k) - w - 1 + w * k = n * w - w - 1 := by
        rw [Nat.mul_sub, mul_comm n w]; lia
      calc ‖(R.coeff k).eval t‖ * ‖x‖ ^ k
          ≤ (bnd (R.coeff k) (w * (n - k) - w - 1) * ‖t‖ ^ (w * (n - k) - w - 1)) *
              (Λ * ‖t‖ ^ w) ^ k :=
            mul_le_mul (norm_eval_le_bnd _ (hRdeg k (by lia)) ht1)
              (pow_le_pow_left₀ (norm_nonneg _) hxbd k) (by positivity)
              (mul_nonneg (bnd_nonneg _ _) (by positivity))
        _ = bnd (R.coeff k) (w * (n - k) - w - 1) * Λ ^ k * ‖t‖ ^ (n * w - w - 1) := by
            rw [mul_pow, ← pow_mul, ← hexp, pow_add]; ring
    · rw [hRcoeff k hk2, eval_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (bnd_nonneg _ _) (pow_nonneg hΛ0 k)) (by positivity)

  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := exists_min_image univ (fun i => ‖x - (P i).eval t‖) univ_nonempty
  refine ⟨i₀, ?_⟩
  have hfar : ∀ i, i ≠ i₀ → κ * ‖t‖ ^ w / 2 ≤ ‖x - (P i).eval t‖ := by
    intro i hi
    have h1 := hsep t ht1 htT i₀ i (Ne.symm hi)
    have h2 : ‖(P i₀).eval t - (P i).eval t‖ ≤ ‖x - (P i₀).eval t‖ + ‖x - (P i).eval t‖ := by
      calc ‖(P i₀).eval t - (P i).eval t‖ = ‖(x - (P i).eval t) - (x - (P i₀).eval t)‖ := by
            congr 1; ring
        _ ≤ ‖x - (P i).eval t‖ + ‖x - (P i₀).eval t‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have h3 := hi₀ i (mem_univ i)
    linarith only [h1, h2, h3]

  have hprod : ‖c‖ * ∏ i, ‖x - (P i).eval t‖ = ‖(R.map (evalRingHom t)).eval x‖ := by
    have h := eval_map_factorization F c P t x
    rw [← hRdef, show (F.map (evalRingHom t)).eval x = 0 from hx] at h
    have h' : c * ∏ i, (x - (P i).eval t) = -((R.map (evalRingHom t)).eval x) :=
      eq_neg_of_add_eq_zero_left h.symm
    rw [← norm_neg ((R.map (evalRingHom t)).eval x), ← h', norm_mul, norm_prod]

  have hlow : ‖c‖ * (‖x - (P i₀).eval t‖ * (κ * ‖t‖ ^ w / 2) ^ (n - 1)) ≤
      ‖c‖ * ∏ i, ‖x - (P i).eval t‖ := by
    apply mul_le_mul_of_nonneg_left _ hcpos.le
    rw [← mul_prod_erase univ (fun i => ‖x - (P i).eval t‖) (mem_univ i₀)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc (κ * ‖t‖ ^ w / 2) ^ (n - 1) = ∏ _i ∈ univ.erase i₀, (κ * ‖t‖ ^ w / 2) := by
          rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      _ ≤ ∏ i ∈ univ.erase i₀, ‖x - (P i).eval t‖ :=
          prod_le_prod (fun i _ => by positivity) fun i hi => hfar i (ne_of_mem_erase hi)

  set Dκ : ℝ := ‖c‖ * (κ / 2) ^ (n - 1) with hDκ
  have hpowsplit : (κ * ‖t‖ ^ w / 2) ^ (n - 1) = (κ / 2) ^ (n - 1) * ‖t‖ ^ (w * (n - 1)) := by
    rw [show κ * ‖t‖ ^ w / 2 = κ / 2 * ‖t‖ ^ w by ring, mul_pow, ← pow_mul]
  have hexp2 : w * (n - 1) = n * w - w - 1 + 1 := by
    rw [Nat.mul_sub, mul_one, mul_comm n w]
    have : 2 * w ≤ w * n := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left w hn2
    lia
  have hmain : ‖x - (P i₀).eval t‖ * Dκ * ‖t‖ * ‖t‖ ^ (n * w - w - 1) ≤
      C₂ * ‖t‖ ^ (n * w - w - 1) := by
    calc ‖x - (P i₀).eval t‖ * Dκ * ‖t‖ * ‖t‖ ^ (n * w - w - 1)
        = ‖c‖ * (‖x - (P i₀).eval t‖ * (κ * ‖t‖ ^ w / 2) ^ (n - 1)) := by
          rw [hpowsplit, hexp2, pow_succ, hDκ]; ring
      _ ≤ ‖c‖ * ∏ i, ‖x - (P i).eval t‖ := hlow
      _ = ‖(R.map (evalRingHom t)).eval x‖ := hprod
      _ ≤ C₂ * ‖t‖ ^ (n * w - w - 1) := hRx
  have htpow : 0 < ‖t‖ ^ (n * w - w - 1) := by positivity
  have hmain' : ‖x - (P i₀).eval t‖ * Dκ * ‖t‖ ≤ C₂ := le_of_mul_le_mul_right hmain htpow
  have hmain'' : ‖x - (P i₀).eval t‖ * ‖t‖ ≤ C₂ / Dκ := by
    rw [le_div_iff₀ hden]; linarith only [hmain']
  rw [le_div_iff₀ htpos, hC₀]
  exact hmain''.trans (by rw [hDκ]; exact le_add_of_nonneg_right one_pos.le)

end

/-! ## Interpolation on monochromatic arithmetic progressions -/

section

open Polynomial Finset fwdDiff

theorem fwdDiff_iter_natCast (Q : ℂ[X]) (N j : ℕ) :
    ((fwdDiff 1)^[N] fun m : ℕ => Q.eval (m : ℂ)) j = ((fwdDiff (1 : ℂ))^[N] Q.eval) (j : ℂ) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun k _ => ?_
  simp [Nat.cast_add]

theorem fwdDiff_iter_intCast (y : ℕ → ℤ) (N j : ℕ) :
    ((((fwdDiff 1)^[N] y) j : ℤ) : ℂ) = ((fwdDiff 1)^[N] fun m : ℕ => ((y m : ℤ) : ℂ)) j := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  simp [zsmul_eq_mul]

set_option maxHeartbeats 4000000 in
theorem norm_fwdDiff_iter_lt (e : ℕ → ℂ) (N j : ℕ) {ε : ℝ}
    (he : ∀ k, k ≤ N → ‖e (j + k)‖ < ε) : ‖((fwdDiff 1)^[N] e) j‖ < 2 ^ N * ε := by
  rw [fwdDiff_iter_eq_sum_shift]
  have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (he 0 (Nat.zero_le _))
  calc ‖∑ k ∈ range (N + 1), ((-1 : ℤ) ^ (N - k) * N.choose k) • e (j + k • 1)‖
      ≤ ∑ k ∈ range (N + 1), ‖((-1 : ℤ) ^ (N - k) * N.choose k) • e (j + k • 1)‖ := norm_sum_le _ _
    _ < ∑ k ∈ range (N + 1), (N.choose k : ℝ) * ε := by
        apply sum_lt_sum_of_nonempty nonempty_range_add_one
        intro k hk
        rw [zsmul_eq_mul, norm_mul]
        have h1 : ‖(((-1 : ℤ) ^ (N - k) * N.choose k : ℤ) : ℂ)‖ = N.choose k := by
          rw [Complex.norm_intCast]; push_cast; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, Nat.abs_cast]
        rw [h1, smul_eq_mul, mul_one]
        rcases Nat.eq_zero_or_pos (N.choose k) with h0 | hpos
        · exfalso; exact absurd h0 (Nat.choose_ne_zero (Nat.lt_succ_iff.mp (mem_range.mp hk)))
        · exact mul_lt_mul_of_pos_left (he k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
            (by exact_mod_cast hpos)
    _ = 2 ^ N * ε := by
        rw [← sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose N

theorem int_eq_zero_of_norm_lt_one {z : ℤ} (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast h)

noncomputable def newtonPoly (D : ℕ) (w : ℕ) (d : ℕ → ℤ) : ℚ[X] :=
  C ((D : ℚ)⁻¹) * ∑ k ∈ range (w + 1), C ((d k : ℚ) / k.factorial) * descPochhammer ℚ k

theorem natDegree_newtonPoly (D w : ℕ) (d : ℕ → ℤ) : (newtonPoly D w d).natDegree ≤ w := by
  unfold newtonPoly
  refine (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  exact Nat.lt_succ_iff.mp (mem_range.mp hk)

theorem eval_newtonPoly (D w : ℕ) (d : ℕ → ℤ) (j : ℕ) :
    (newtonPoly D w d).eval (j : ℚ) = (D : ℚ)⁻¹ * ∑ k ∈ range (w + 1), (j.choose k : ℚ) * d k := by
  unfold newtonPoly
  rw [eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial ℚ j k,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  field_simp

set_option maxHeartbeats 4000000 in
theorem exists_polynomial_eq_on_arithProg {n w L m₀ D : ℕ} (hD : 0 < D) (μ : ℂ)
    (P : Fin n → ℂ[X]) (hP : ∀ i, (P i).natDegree ≤ w) (x : ℕ → ℚ)
    (hint : ∀ m, m₀ ≤ m → ∃ z : ℤ, (D : ℚ) * x m = z)
    (hnear : ∀ m, m₀ ≤ m → ∃ i, ‖(x m : ℂ) - (P i).eval (μ * m)‖ < 1 / ((D : ℝ) * 2 ^ (w + 1))) :
    ∃ a b : ℕ, 0 < a ∧ m₀ ≤ b ∧ ∃ G : ℚ[X], G.natDegree ≤ w ∧
      ∀ j < L, x (b + a * j) = G.eval (j : ℚ) := by
  classical
  set ε : ℝ := 1 / ((D : ℝ) * 2 ^ (w + 1)) with hε
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD

  choose col hcol using fun m => hnear (m₀ + m) (Nat.le_add_right _ _)
  obtain ⟨a, ha, b, c, hmono⟩ := Combinatorics.exists_mono_homothetic_copy (range L) col
  refine ⟨a, m₀ + b, ha, Nat.le_add_right _ _, ?_⟩

  set mj : ℕ → ℕ := fun j => m₀ + b + a * j with hmj
  have hmj' : ∀ j, mj j = m₀ + (a • j + b) := fun j => by simp only [hmj, smul_eq_mul]; ring
  have hclose : ∀ j, j < L → ‖(x (mj j) : ℂ) - (P c).eval (μ * (mj j : ℕ))‖ < ε := by
    intro j hj
    have := hcol (a • j + b)
    rw [hmono j (mem_range.mpr hj)] at this
    rwa [hmj']

  choose y hy using fun j => hint (mj j) (by simp only [hmj]; omega)

  set Q : ℂ[X] := C (D : ℂ) * (P c).comp (C (μ * (m₀ + b : ℕ)) + C (μ * a) * X) with hQ
  have hlin : (C (μ * (m₀ + b : ℕ)) + C (μ * a) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hQdeg : Q.natDegree < w + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_))
    exact (Nat.mul_le_mul (hP c) hlin).trans (mul_one w).le
  have hQeval : ∀ j : ℕ, Q.eval (j : ℂ) = D * (P c).eval (μ * (mj j : ℕ)) := by
    intro j
    simp only [hQ, hmj, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    congr 2
    push_cast
    ring

  set e : ℕ → ℂ := fun j => (x (mj j) : ℂ) - (P c).eval (μ * (mj j : ℕ)) with he
  have hsplit : (fun j : ℕ => ((y j : ℤ) : ℂ)) = (D : ℂ) • e + fun j : ℕ => Q.eval (j : ℂ) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, hQeval]
    have : (((D : ℚ) * x (mj j) : ℚ) : ℂ) = ((y j : ℤ) : ℂ) := by rw [hy j]; norm_cast
    push_cast at this
    rw [← this]
    ring

  have hvan : ∀ j, j + (w + 1) < L → ((fwdDiff 1)^[w + 1] y) j = 0 := by
    intro j hj
    apply int_eq_zero_of_norm_lt_one
    rw [fwdDiff_iter_intCast, hsplit, fwdDiff_iter_add, fwdDiff_iter_const_smul, Pi.add_apply,
      Pi.smul_apply, fwdDiff_iter_natCast, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQdeg,
      Pi.zero_apply, add_zero, smul_eq_mul, norm_mul, Complex.norm_natCast]
    have hlt : ‖((fwdDiff 1)^[w + 1] e) j‖ < 2 ^ (w + 1) * ε :=
      norm_fwdDiff_iter_lt e (w + 1) j fun k hk => hclose (j + k) (by omega)
    calc (D : ℝ) * ‖((fwdDiff 1)^[w + 1] e) j‖ < D * (2 ^ (w + 1) * ε) := mul_lt_mul_of_pos_left hlt hDpos
      _ = 1 := by rw [hε]; field_simp

  set d : ℕ → ℤ := fun k => ((fwdDiff 1)^[k] y) 0 with hd
  have hGN : ∀ j, j < L → y j = ∑ k ∈ range (w + 1), (j.choose k : ℤ) * d k := by
    intro j hj
    have h0 := shift_eq_sum_fwdDiff_iter (1 : ℕ) y j 0
    rw [zero_add, smul_eq_mul, mul_one] at h0
    rw [h0]
    simp only [hd, nsmul_eq_mul]
    apply sum_range_eq_of_vanish
    · intro k hk
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk), Nat.cast_zero, zero_mul]
    · intro k hk
      rcases lt_or_ge j k with hjk | hjk
      · rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul]
      ·
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [add_comm (w + 1) l, Function.iterate_add_apply, fwdDiff_iter_eq_sum_shift]
        rw [sum_eq_zero, mul_zero]
        intro i hi
        rw [zero_add, smul_eq_mul, smul_eq_mul, mul_one, hvan i (by have := mem_range.mp hi; omega),
          mul_zero]
  refine ⟨newtonPoly D w d, natDegree_newtonPoly D w d, fun j hj => ?_⟩
  rw [eval_newtonPoly]
  have hyj : (y j : ℚ) = ∑ k ∈ range (w + 1), (j.choose k : ℚ) * d k := by
    rw [hGN j hj]; push_cast; rfl
  rw [← hyj, ← hy j, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hD.ne'), one_mul]

end

/-! ## Specialisation for a weighted family with separable leading form -/

section

open Polynomial Finset

section Homs

variable {R S : Type*} [CommRing R] [CommRing S]

theorem eval_eval_eq_eval_map (H : R[X][X]) (G : R[X]) (r : R) :
    (H.eval G).eval r = (H.map (evalRingHom r)).eval (G.eval r) := by
  rw [← coe_evalRingHom, ← eval₂_id (p := H) (x := G), hom_eval₂, RingHom.comp_id, eval_map,
    coe_evalRingHom]

theorem ringHom_eval (H : R[X][X]) (G : R[X]) (ψ : R[X] →+* S) :
    ψ (H.eval G) = (H.map ψ).eval (ψ G) := by
  rw [← eval₂_id (p := H) (x := G), hom_eval₂, RingHom.comp_id, eval_map]

theorem map_evalRingHom_comp (F : R[X][X]) (ℓ : R[X]) (r : R) :
    (F.map (compRingHom ℓ)).map (evalRingHom r) = F.map (evalRingHom (ℓ.eval r)) := by
  rw [Polynomial.map_map]
  congr 1
  ext p <;> simp

end Homs

noncomputable def commonDen (F : ℚ[X][X]) (n N : ℕ) : ℕ :=
  ∏ k ∈ range (n + 1), ∏ j ∈ range (N + 1), ((F.coeff k).coeff j).den

theorem commonDen_pos (F : ℚ[X][X]) (n N : ℕ) : 0 < commonDen F n N :=
  prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _

theorem den_dvd_commonDen (F : ℚ[X][X]) {n N k j : ℕ} (hk : k ≤ n) (hj : j ≤ N) :
    ((F.coeff k).coeff j).den ∣ commonDen F n N :=
  (Finset.dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ j ∈ range (N + 1), ((F.coeff k).coeff j).den)
      (mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem exists_int_of_den_dvd {q : ℚ} {E : ℕ} (h : q.den ∣ E) : ∃ z : ℤ, (E : ℚ) * q = z := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u * q.num, ?_⟩
  rw [hu]; push_cast
  rw [mul_comm (q.den : ℚ) u, mul_assoc, Rat.den_mul_eq_num]

theorem exists_int_coeff (F : ℚ[X][X]) {n w : ℕ} (hF : F.natDegree ≤ n)
    (hdeg : ∀ k, (F.coeff k).natDegree ≤ w * n) (t₀ : ℤ) (k : ℕ) :
    ∃ z : ℤ, (commonDen F n (w * n) : ℚ) * (F.coeff k).eval (t₀ : ℚ) = z := by
  rcases le_or_gt k n with hk | hk
  · rw [eval_eq_sum_range, mul_sum]
    have : ∀ j ∈ range ((F.coeff k).natDegree + 1),
        ∃ z : ℤ, (commonDen F n (w * n) : ℚ) * ((F.coeff k).coeff j * (t₀ : ℚ) ^ j) = z := by
      intro j hj
      have hj' : j ≤ w * n := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (hdeg k)
      obtain ⟨z, hz⟩ := exists_int_of_den_dvd (den_dvd_commonDen F hk hj')
      exact ⟨z * t₀ ^ j, by rw [← mul_assoc, hz]; push_cast; ring⟩
    choose z hz using this
    refine ⟨∑ j ∈ (range ((F.coeff k).natDegree + 1)).attach, z j j.2, ?_⟩
    rw [← sum_attach]; push_cast
    exact sum_congr rfl fun j _ => hz j j.2
  · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hk), eval_zero, mul_zero]; simp⟩

set_option maxHeartbeats 4000000 in
theorem exists_uniform_den (F : ℚ[X][X]) {n w : ℕ} (hF : F.natDegree ≤ n)
    (hdeg : ∀ k, (F.coeff k).natDegree ≤ w * n) {c : ℚ} (hc : c ≠ 0) (hlead : F.coeff n = C c) :
    ∃ D : ℕ, 0 < D ∧ ∀ (t₀ : ℤ) (x : ℚ), (F.map (evalRingHom (t₀ : ℚ))).IsRoot x →
      ∃ z : ℤ, (D : ℚ) * x = z := by
  set E := commonDen F n (w * n) with hE
  have hEpos : 0 < E := commonDen_pos F n (w * n)

  obtain ⟨zc, hzc⟩ : ∃ z : ℤ, (E : ℚ) * c = z := by
    have := exists_int_coeff F hF hdeg 0 n
    rwa [hlead, eval_C] at this
  have hzc0 : zc ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_eq_zero, Nat.cast_eq_zero] at hzc
    exact hzc.elim (fun h => hEpos.ne' h) hc
  refine ⟨zc.natAbs, Int.natAbs_pos.mpr hzc0, fun t₀ x hx => ?_⟩

  choose z hz using fun k => exists_int_coeff F hF hdeg t₀ k
  set G : ℤ[X] := ∑ k ∈ range (n + 1), C (z k) * X ^ k with hG
  have hGcoeff : ∀ k, G.coeff k = if k < n + 1 then z k else 0 := fun k => by
    rw [hG, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  have hGmap : G.map (Int.castRingHom ℚ) = C (E : ℚ) * F.map (evalRingHom (t₀ : ℚ)) := by
    ext k
    rw [coeff_map, hGcoeff, coeff_C_mul, coeff_map, coe_evalRingHom, hz k]
    split_ifs with hk
    · simp
    · have h0 := hz k
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF (by lia)), eval_zero, mul_zero] at h0
      simp only [eq_intCast, Int.cast_zero]
      exact_mod_cast h0
  have hGn : G.coeff n = zc := by
    rw [hGcoeff, if_pos (Nat.lt_succ_self n)]
    have := hz n
    rw [hlead, eval_C, hzc] at this
    exact_mod_cast this.symm
  have hGdeg : G.natDegree ≤ n := by
    rw [hG]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_X_pow_le k).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hGnat : G.natDegree = n := by
    refine le_antisymm hGdeg (le_natDegree_of_ne_zero ?_)
    rw [hGn]; exact hzc0
  have hGlead : G.leadingCoeff = zc := by rw [leadingCoeff, hGnat, hGn]

  have hroot : aeval x G = 0 := by
    rw [aeval_def, ← eval_map, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, hGmap, eval_mul,
      eval_C, hx.eq_zero, mul_zero]

  obtain ⟨u, hu⟩ := (hGlead ▸ den_dvd_of_is_root hroot :
    ((IsFractionRing.den ℤ x : ℤ)) ∣ zc)
  have hx' : x * ((IsFractionRing.den ℤ x : ℤ) : ℚ) = (IsFractionRing.num ℤ x : ℚ) := by
    have := IsLocalization.mk'_spec ℚ (IsFractionRing.num ℤ x) (IsFractionRing.den ℤ x)
    rw [IsFractionRing.mk'_num_den] at this
    simpa using this
  have key : (zc : ℚ) * x = ((u * IsFractionRing.num ℤ x : ℤ) : ℚ) := by
    rw [hu]; push_cast
    rw [← hx']; ring
  have hq : ((zc.natAbs : ℕ) : ℚ) = |(zc : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rcases abs_choice (zc : ℚ) with h | h
  · exact ⟨u * IsFractionRing.num ℤ x, by rw [hq, h, key]⟩
  · exact ⟨-(u * IsFractionRing.num ℤ x), by rw [hq, h, neg_mul, key]; push_cast; ring⟩

theorem isRoot_complexify (F : ℚ[X][X]) (t₀ x : ℚ) (hx : (F.map (evalRingHom t₀)).IsRoot x) :
    ((F.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t₀ : ℂ)))).IsRoot (x : ℂ) := by
  have hι : ∀ q : ℚ, algebraMap ℚ ℂ q = (q : ℂ) := fun q => rfl
  have hmap : (F.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t₀ : ℂ))) =
      (F.map (evalRingHom t₀)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext p <;> simp [hι]
  rw [IsRoot, hmap, eval_map, ← hι x, eval₂_at_apply, hx.eq_zero, map_zero]

set_option maxHeartbeats 4000000 in
theorem exists_forall_not_isRoot_of_weighted (n w : ℕ) (F : ℚ[X][X]) (hF : F.natDegree ≤ n)
    (hwt : ∀ k j : ℕ, w * (n - k) < j → (F.coeff k).coeff j = 0) (hlead : (F.coeff n).coeff 0 ≠ 0)
    (hsep : (∑ k ∈ Finset.range (n + 1), C ((F.coeff k).coeff (w * (n - k))) * X ^ k : ℚ[X]).Separable)
    (hroot : ∀ g : ℚ[X], F.eval g ≠ 0) (M : ℕ) (hM : M ≠ 0) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ ∀ x : ℚ, ¬ (F.map (evalRingHom ((M : ℚ) * m))).IsRoot x := by
  classical
  by_contra hcon
  push Not at hcon

  set c : ℚ := (F.coeff n).coeff 0 with hc
  have hleadC : F.coeff n = C c := by
    ext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [coeff_C_zero]
    · rw [coeff_C, if_neg hj.ne', hwt n j (by rw [Nat.sub_self, mul_zero]; exact hj)]
  have hdegF : ∀ k, (F.coeff k).natDegree ≤ w * (n - k) := fun k =>
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hwt k j hj
  have hdegF' : ∀ k, (F.coeff k).natDegree ≤ w * n := fun k =>
    (hdegF k).trans (Nat.mul_le_mul_left w (Nat.sub_le n k))

  obtain ⟨D, hD, hDint⟩ := exists_uniform_den F hF hdegF' hlead hleadC

  set Fc : ℂ[X][X] := F.map (mapRingHom (algebraMap ℚ ℂ)) with hFc
  have hFcdeg : Fc.natDegree ≤ n := natDegree_map_le.trans hF
  have hFccoeff : ∀ k j, (Fc.coeff k).coeff j = algebraMap ℚ ℂ ((F.coeff k).coeff j) :=
    fun k j => by rw [hFc, coeff_map, coe_mapRingHom, coeff_map]
  have hwtc : ∀ k j : ℕ, w * (n - k) < j → (Fc.coeff k).coeff j = 0 := fun k j h => by
    rw [hFccoeff, hwt k j h, map_zero]
  have hleadc : Fc.coeff n = C (algebraMap ℚ ℂ c) := by
    rw [hFc, coeff_map, coe_mapRingHom, hleadC, map_C]
  have hcC : algebraMap ℚ ℂ c ≠ 0 := (_root_.map_ne_zero _).mpr hlead

  set Tc : ℂ[X] := ∑ k ∈ Finset.range (n + 1), C ((Fc.coeff k).coeff (w * (n - k))) * X ^ k
    with hTc
  have hTmap : Tc = (∑ k ∈ Finset.range (n + 1), C ((F.coeff k).coeff (w * (n - k))) * X ^ k :
      ℚ[X]).map (algebraMap ℚ ℂ) := by
    rw [hTc, Polynomial.map_sum]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, hFccoeff]
  have hTcsep : Tc.Separable := by rw [hTmap]; exact hsep.map
  have hTc0 : Tc ≠ 0 := hTcsep.ne_zero
  have hTcdeg : Tc.natDegree = n := by
    have hle : Tc.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le k).trans
        (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    rw [hTc, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range,
      Nat.lt_succ_self, if_true, Nat.sub_self, hFccoeff]
    exact hcC
  have hcard : Tc.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hTcdeg]
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = Tc.roots := Quotient.exists_rep Tc.roots
  have hlen : l.length = n := by rw [← Multiset.coe_card, hl, hcard]
  have hlnodup : l.Nodup := by rw [← Multiset.coe_nodup, hl]; exact nodup_roots hTcsep
  set r : Fin n → ℂ := fun i => l.get (Fin.cast hlen.symm i) with hr
  have hrinj : Function.Injective r := by
    intro i j hij
    have := (List.nodup_iff_injective_get.mp hlnodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hrmem : ∀ i, r i ∈ Tc.roots := fun i => by rw [← hl]; exact Multiset.mem_coe.mpr (List.get_mem _ _)
  have h0 : ∀ i, Tc.eval (r i) = 0 := fun i => (mem_roots hTc0).mp (hrmem i)
  have h1 : ∀ i, (derivative Tc).eval (r i) ≠ 0 := fun i => by
    have := hTcsep.aeval_derivative_ne_zero (x := r i) (by rw [coe_aeval_eq_eval]; exact h0 i)
    rwa [coe_aeval_eq_eval] at this

  obtain ⟨P, hPdeg, hPw, hRslot⟩ :=
    exists_approximants_at_infty n w Fc hFcdeg hwtc (algebraMap ℚ ℂ c) hleadc r hrinj h0 h1
  have hPinj : Function.Injective fun i => (P i).coeff w := by
    intro i j h; apply hrinj; simpa only [hPw] using h

  obtain ⟨C₀, T₀, hC₀, hest⟩ :=
    exists_branch_near_root Fc hFcdeg hwtc (algebraMap ℚ ℂ c) hcC hleadc P hPdeg hPinj hRslot

  set ε : ℝ := 1 / ((D : ℝ) * 2 ^ (w + 1)) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  set m₁ : ℕ := max m₀ (⌈T₀ / M⌉₊ + ⌈C₀ / (ε * M)⌉₊ + 1) with hm₁
  have hnormMm : ∀ m : ℕ, ‖((M : ℂ) * m)‖ = (M : ℝ) * m := fun m => by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hm₁' : ∀ m, m₁ ≤ m → ⌈T₀ / M⌉₊ + ⌈C₀ / (ε * M)⌉₊ + 1 ≤ m := fun m hm =>
    le_trans (le_max_right _ _) hm
  have hm₁T : ∀ m, m₁ ≤ m → T₀ ≤ ‖((M : ℂ) * m)‖ := fun m hm => by
    rw [hnormMm]
    have h1 : (⌈T₀ / M⌉₊ : ℝ) ≤ m := by
      have := hm₁' m hm
      exact_mod_cast (by omega : ⌈T₀ / M⌉₊ ≤ m)
    have h2 : T₀ / M ≤ m := (Nat.le_ceil _).trans h1
    rw [div_le_iff₀ hMpos] at h2; linarith only [h2]
  have hm₁ε : ∀ m, m₁ ≤ m → C₀ / ‖((M : ℂ) * m)‖ < ε := fun m hm => by
    rw [hnormMm]
    have h1 : (⌈C₀ / (ε * M)⌉₊ : ℝ) + 1 ≤ m := by
      have := hm₁' m hm
      exact_mod_cast (by omega : ⌈C₀ / (ε * M)⌉₊ + 1 ≤ m)
    have h2 : C₀ / (ε * M) < m := lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)) h1
    have hmpos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) h2
    rw [div_lt_iff₀ (by positivity)] at h2 ⊢
    linarith only [h2]

  choose xs hxs using hcon
  set x : ℕ → ℚ := fun m => if h : m₀ ≤ m then xs m h else 0 with hxdef
  have hxroot : ∀ m, m₀ ≤ m → (F.map (evalRingHom ((M : ℚ) * m))).IsRoot (x m) := fun m h => by
    simp only [hxdef, dif_pos h]; exact hxs m h
  have hm₀₁ : m₀ ≤ m₁ := le_max_left _ _
  have hint : ∀ m, m₁ ≤ m → ∃ z : ℤ, (D : ℚ) * x m = z := fun m hm => by
    have e : (((M * m : ℕ) : ℤ) : ℚ) = (M : ℚ) * m := by push_cast; ring
    exact hDint _ (x m) (by rw [e]; exact hxroot m (hm₀₁.trans hm))
  have hnear : ∀ m, m₁ ≤ m → ∃ i, ‖(x m : ℂ) - (P i).eval ((M : ℂ) * m)‖ < ε := fun m hm => by
    have hcx : (Fc.map (evalRingHom ((M : ℂ) * m))).IsRoot ((x m : ℚ) : ℂ) := by
      have := isRoot_complexify F ((M : ℚ) * m) (x m) (hxroot m (hm₀₁.trans hm))
      push_cast at this
      exact this
    obtain ⟨i, hi⟩ := hest ((M : ℂ) * m) (hm₁T m hm) _ hcx
    exact ⟨i, lt_of_le_of_lt hi (hm₁ε m hm)⟩
  obtain ⟨a, b, ha, hb, G, hGdeg, hGeval⟩ := exists_polynomial_eq_on_arithProg (L := n * w + 1)
    hD ((M : ℂ)) P hPdeg x hint hnear

  set ℓ : ℚ[X] := C ((M : ℚ) * b) + C ((M : ℚ) * a) * X with hℓ
  have hℓdeg : ℓ.natDegree ≤ 1 := (natDegree_add_le _ _).trans
    (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  set H : ℚ[X] := (F.map (compRingHom ℓ)).eval G with hH
  have hHeval : ∀ j : ℕ, j < n * w + 1 → H.eval (j : ℚ) = 0 := fun j hj => by
    rw [hH, eval_eval_eq_eval_map, map_evalRingHom_comp]
    have hℓj : ℓ.eval (j : ℚ) = (M : ℚ) * (b + a * j : ℕ) := by
      simp only [hℓ, eval_add, eval_mul, eval_C, eval_X]; push_cast; ring
    rw [hℓj, ← hGeval j hj]
    exact hxroot (b + a * j) (hm₀₁.trans (hb.trans (Nat.le_add_right _ _)))
  have hHdeg : H.natDegree ≤ n * w := by
    rw [hH, eval_eq_sum_range]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    rw [coeff_map, coe_compRingHom_apply]
    rcases le_or_gt k n with hkn | hkn
    · have hwk : w * k ≤ w * n := Nat.mul_le_mul_left w hkn
      calc ((F.coeff k).comp ℓ * G ^ k).natDegree
          ≤ ((F.coeff k).comp ℓ).natDegree + (G ^ k).natDegree := natDegree_mul_le
        _ ≤ w * (n - k) * 1 + k * w :=
            Nat.add_le_add (natDegree_comp_le.trans (Nat.mul_le_mul (hdegF k) hℓdeg))
              (natDegree_pow_le.trans (Nat.mul_le_mul_left k hGdeg))
        _ = n * w := by rw [mul_one, Nat.mul_sub, mul_comm k w, Nat.sub_add_cancel hwk, mul_comm]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hkn), zero_comp, zero_mul,
        natDegree_zero]
      exact Nat.zero_le _
  have hH0 : H = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero H
      (f := fun j : Fin (n * w + 1) => ((j : ℕ) : ℚ)) (Nat.cast_injective.comp Fin.val_injective)
      (fun j => hHeval j j.2) ?_
    simpa using Nat.lt_succ_of_le hHdeg

  have hMa : ((M : ℚ) * a) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hM) (Nat.cast_ne_zero.mpr ha.ne')
  set ℓ' : ℚ[X] := C ((M : ℚ) * a)⁻¹ * (X - C ((M : ℚ) * b)) with hℓ'
  have hℓℓ' : ℓ.comp ℓ' = X := by
    rw [hℓ, hℓ']
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hMa, C_1, one_mul, add_sub_cancel]
  have hid : (compRingHom ℓ').comp (compRingHom ℓ) = RingHom.id _ := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_compRingHom_apply, RingHom.id_apply]
    rw [comp_assoc, hℓℓ', comp_X]
  have hg : F.eval (G.comp ℓ') = 0 := by
    have := congrArg (compRingHom ℓ') hH0
    rw [map_zero, hH, ringHom_eval, Polynomial.map_map, hid, Polynomial.map_id,
      coe_compRingHom_apply] at this
    exact this
  exact hroot _ hg

end

/-! ## Weight ten for the 3-division polynomial of a short model -/

section

open Polynomial

theorem psi3_short {S : Type*} [CommRing S] (a b : S) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve S).Ψ₃ = C 3 * X ^ 4 + C (6 * a) * X ^ 2 + C (12 * b) * X
      + C (-a ^ 2) := by
  simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, map_ofNat, map_neg, map_add, map_sub, map_mul, map_pow, map_zero]
  ring

/- The Bézout identity for a short model uses only two coefficients. -/
set_option maxHeartbeats 800000 in
theorem separable_psi3_short (a b : ℚ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ).Ψ₃.Separable := by
  rw [separable_def', psi3_short]
  let d : ℚ := 4 * (4 * a ^ 3 + 27 * b ^ 2)
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) h
  have hk : C d⁻¹ * C d = 1 := by rw [← C_mul, inv_mul_cancel₀ hd, C_1]
  refine ⟨C d⁻¹ * (-12 * X ^ 2 - 16 * C a), C d⁻¹ * (3 * X ^ 3 + 7 * C a * X + 9 * C b), ?_⟩
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp only [d, map_neg, map_mul, map_pow, map_add, map_ofNat] at hk ⊢
  linear_combination hk

theorem coeff_psi3_short {S : Type*} [CommRing S] (a b : S) (k : ℕ) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve S).Ψ₃.coeff k =
      if k = 4 then 3 else if k = 2 then 6 * a else if k = 1 then 12 * b else if k = 0 then -a ^ 2
        else 0 := by
  rw [psi3_short]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

theorem coeff_psi3_coeff_eq_zero (a b : ℚ[X]) (ha : a.natDegree ≤ 20) (hb : b.natDegree ≤ 30)
    (k j : ℕ) (hkj : 10 * (4 - k) < j) :
    (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff k).coeff j = 0 := by
  rw [coeff_psi3_short]
  split_ifs with h4 h2 h1 h0
  ·
    subst h4
    have hj : j ≠ 0 := by omega
    rw [show (3 : ℚ[X]) = C 3 from rfl, coeff_C, if_neg hj]
  ·
    subst h2
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (show 20 < j by omega))
    rw [show (6 : ℚ[X]) = C 6 from rfl]
    exact (natDegree_C_mul_le _ _).trans ha
  ·
    subst h1
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (show 30 < j by omega))
    rw [show (12 : ℚ[X]) = C 12 from rfl]
    exact (natDegree_C_mul_le _ _).trans hb
  ·
    subst h0
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (show 40 < j by omega))
    rw [natDegree_neg]
    exact natDegree_pow_le.trans (by omega)
  · exact coeff_zero j

theorem coeff_psi3_four (a b : ℚ[X]) :
    (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 4).coeff 0 = 3 := by
  rw [coeff_psi3_short, if_pos rfl, show (3 : ℚ[X]) = C 3 from rfl, coeff_C_zero]

set_option maxHeartbeats 4000000 in
theorem topForm_psi3 (a b : ℚ[X]) (ha : a.natDegree ≤ 20) :
    (∑ k ∈ Finset.range (4 + 1),
        C ((((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff k).coeff (10 * (4 - k))) * X ^ k
      : ℚ[X]) = (⟨0, 0, 0, a.coeff 20, b.coeff 30⟩ : WeierstrassCurve ℚ).Ψ₃ := by

  have c0 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 0).coeff 40 = -a.coeff 20 ^ 2 := by
    rw [coeff_psi3_short]
    simp only [show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide,
      if_false, if_true, coeff_neg]
    rw [show (40 : ℕ) = 2 * 20 by norm_num, coeff_pow_of_natDegree_le ha]
  have c1 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 1).coeff 30 = 12 * b.coeff 30 := by
    rw [coeff_psi3_short]
    simp only [show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 2 by decide, if_false, if_true]
    rw [show (12 : ℚ[X]) = C 12 from rfl, coeff_C_mul]
  have c2 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 2).coeff 20 = 6 * a.coeff 20 := by
    rw [coeff_psi3_short]
    simp only [show (2 : ℕ) ≠ 4 by decide, if_false, if_true]
    rw [show (6 : ℚ[X]) = C 6 from rfl, coeff_C_mul]
  have c3 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 3).coeff 10 = 0 := by
    rw [coeff_psi3_short]
    simp only [show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, if_false, coeff_zero]
  have c4 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 4).coeff 0 = 3 :=
    coeff_psi3_four a b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num only [Nat.sub_self, Nat.mul_zero]
  rw [c0, c1, c2, c3, c4, psi3_short]
  simp only [map_ofNat, map_neg, map_mul, map_pow, map_zero]
  ring

theorem map_psi3_eval (a b : ℚ[X]) (t₀ : ℚ) :
    ((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).map (evalRingHom t₀) =
      (⟨0, 0, 0, a.eval t₀, b.eval t₀⟩ : WeierstrassCurve ℚ).Ψ₃ := by
  rw [← WeierstrassCurve.map_Ψ₃]
  congr 1
  simp [WeierstrassCurve.map]

theorem exists_forall_not_isRoot_psi3_specialization (a b : ℚ[X]) (ha : a.natDegree ≤ 20)
    (hb : b.natDegree ≤ 30) (hinf : 4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0)
    (hroot : ∀ g : ℚ[X], (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃.eval g ≠ 0)
    (M : ℕ) (hM : M ≠ 0) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ ∀ x : ℚ,
      ¬ (⟨0, 0, 0, a.eval ((M : ℚ) * m), b.eval ((M : ℚ) * m)⟩ : WeierstrassCurve ℚ).Ψ₃.IsRoot x := by
  have hsep : (∑ k ∈ Finset.range (4 + 1),
      C ((((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff k).coeff (10 * (4 - k))) * X ^ k :
        ℚ[X]).Separable := by
    rw [topForm_psi3 a b ha]
    exact separable_psi3_short _ _ hinf
  obtain ⟨m, hm, hnone⟩ := exists_forall_not_isRoot_of_weighted 4 10
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃ (WeierstrassCurve.natDegree_Ψ₃_le _)
    (coeff_psi3_coeff_eq_zero a b ha hb) (by rw [coeff_psi3_four]; norm_num) hsep hroot M hM m₀
  exact ⟨m, hm, fun x hx => hnone x (by rwa [map_psi3_eval])⟩

end

end HasseWeilSpecialisation

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 :=
  HasseWeilSpecialisation.exists_forall_not_isRoot_psi3_specialization
