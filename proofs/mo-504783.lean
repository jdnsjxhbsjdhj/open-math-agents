import OMAStatements.S_mo_504783
import Mathlib

namespace OMA.P_mo_504783

open OMA.S_mo_504783

private lemma hj_props (a : List ℕ) (ha : ∀ x ∈ a, 2 ≤ x) (hne : a ≠ []) :
    0 < (hjPair a).2 ∧ (hjPair a).2 < (hjPair a).1 ∧ Int.gcd (hjPair a).1 (hjPair a).2 = 1 ∧
    ((hjPair a).1 : ℚ) / ((hjPair a).2 : ℚ) = hjFrac a ∧
    (hjMat a).det = 1 ∧ hjMat a 0 0 = (hjPair a).1 ∧ hjMat a 1 0 = (hjPair a).2 := by
  induction a with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hx : 2 ≤ x := ha x (by simp)
    have hxs : ∀ y ∈ xs, 2 ≤ y := fun y hy => ha y (by simp [hy])
    cases xs with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, (Matrix.det_fin_two _).trans ?_, ?_, ?_⟩ <;>
        simp [hjPair, hjFrac, hjMat] <;> omega
    | cons y ys =>
      obtain ⟨hqpos, hqp, hgcd, hfrac, hdet, h00, h10⟩ := ih hxs (by simp)
      set p := (hjPair (y :: ys)).1
      set q := (hjPair (y :: ys)).2
      have hpair : hjPair (x :: y :: ys) = ((x : ℤ) * p - q, p) := rfl
      rw [hpair]
      have hqp_pos : 0 < p := lt_trans hqpos hqp
      have hlt : p < (x : ℤ) * p - q := by
        have hx2 : (2 : ℤ) ≤ x := by exact_mod_cast hx
        nlinarith
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hqp_pos.ne'
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
      refine ⟨hqp_pos, hlt, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : Int.gcd ((x : ℤ) * p - q) p = Int.gcd (-q) p := by
          have : (x : ℤ) * p - q = -q + p * (x : ℤ) := by ring
          rw [this, Int.gcd_add_mul_left_left]
        rw [h1, Int.gcd_comm, Int.gcd_neg, hgcd]
      · change (((x : ℤ) * p - q : ℤ) : ℚ) / (p : ℚ) = (x : ℚ) - (hjFrac (y :: ys))⁻¹
        rw [← hfrac, inv_div]
        push_cast
        field_simp [hp0, hq0]
      · rw [hjMat, Matrix.det_mul, hdet, mul_one]
        exact (Matrix.det_fin_two _).trans (by simp)
      all_goals
        rw [hjMat, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
        simp <;> ring

private lemma hj_exists (p q : ℕ) (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    ∃ a : List ℕ, a ≠ [] ∧ (∀ x ∈ a, 2 ≤ x) ∧ hjPair a = ((p : ℤ), (q : ℤ)) := by
  induction q using Nat.strong_induction_on generalizing p with
  | _ q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      exact ⟨[p], by simp, by simp; omega, by simp [hjPair]⟩
    · let x := (p + q - 1) / q
      have hx2 : 2 ≤ x := by
        dsimp only [x]
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
      have hdm := Nat.div_add_mod (p + q - 1) q
      have hmod := Nat.mod_lt (p + q - 1) hq
      have hmul : x * q = q * ((p + q - 1) / q) := mul_comm _ _
      let r := x * q - p
      have hcop_qr : Nat.Coprime q r := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd : Nat.gcd q r ∣ p := by
          rw [show p = x * q - r by omega]
          exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left q r) x) (Nat.gcd_dvd_right q r)
        have hd2 : Nat.gcd q r ∣ Nat.gcd p q := Nat.dvd_gcd hd (Nat.gcd_dvd_left q r)
        rw [hcop.gcd_eq_one] at hd2
        exact Nat.eq_one_of_dvd_one hd2
      have hr_pos : 0 < r :=
        Nat.pos_of_ne_zero fun h0 => hq1 (by rwa [h0, Nat.coprime_zero_right] at hcop_qr)
      obtain ⟨xs, _, hxs, hpair⟩ := ih r (by omega) q hr_pos (by omega) hcop_qr
      refine ⟨x :: xs, by simp, List.forall_mem_cons.2 ⟨hx2, hxs⟩, ?_⟩
      change ((x : ℤ) * (hjPair xs).1 - (hjPair xs).2, (hjPair xs).1) = ((p : ℤ), (q : ℤ))
      rw [hpair]
      exact Prod.ext (by dsimp; omega) rfl

private lemma hj_unique (a b : List ℕ) (ha : ∀ x ∈ a, 2 ≤ x) (hb : ∀ x ∈ b, 2 ≤ x)
    (heq : hjPair a = hjPair b) : a = b := by
  have key : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 0 ≤ (hjPair l).2 ∧ (hjPair l).2 < (hjPair l).1 := by
    rintro (_ | ⟨x, l⟩) h
    · simp [hjPair]
    · exact ⟨(hj_props _ h (by simp)).1.le, (hj_props _ h (by simp)).2.1⟩
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have := (hj_props _ hb (by simp)).1
      rw [← heq] at this
      simp [hjPair] at this
  | cons x xs ih =>
    cases b with
    | nil =>
      have := (hj_props _ ha (by simp)).1
      rw [heq] at this
      simp [hjPair] at this
    | cons y ys =>
      obtain ⟨-, hxs⟩ := List.forall_mem_cons.1 ha
      obtain ⟨-, hys⟩ := List.forall_mem_cons.1 hb
      obtain ⟨h3, h4⟩ := key xs hxs
      obtain ⟨h5, h6⟩ := key ys hys
      simp only [hjPair, Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      rw [h2] at h1 h4
      have : (x : ℤ) = y := le_antisymm (by nlinarith) (by nlinarith)
      obtain rfl : x = y := by exact_mod_cast this
      exact congrArg _ (ih ys hxs hys (Prod.ext h2 (by linarith)))

private lemma pm_succ (y : ℕ) (l : List ℕ) (i j : Fin l.length) :
    plumbMat (y :: l) i.succ j.succ = plumbMat l i j := by
  simp only [plumbMat, Fin.succ_inj, Fin.val_succ, List.get_eq_getElem]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg h]; split_ifs <;> omega

private lemma pm00 (y : ℕ) (l : List ℕ) : plumbMat (y :: l) 0 0 = -y := by simp [plumbMat]

private lemma pm01 (y z : ℕ) (l : List ℕ) :
    plumbMat (y :: z :: l) 0 1 = 1 ∧ plumbMat (y :: z :: l) 1 0 = 1 := by
  have hlt : 1 < l.length + 2 := by omega
  constructor <;> dsimp only [plumbMat] <;>
    rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt hlt] at this; omega)]
  exacts [if_pos (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt hlt])), if_pos (Or.inr (by dsimp; rw [Nat.mod_eq_of_lt hlt]))]

private lemma pm0 (y z : ℕ) (l : List ℕ) (k : Fin l.length) :
    plumbMat (y :: z :: l) 0 k.succ.succ = 0 ∧ plumbMat (y :: z :: l) k.succ.succ 0 = 0 := by
  constructor <;> dsimp only [plumbMat] <;>
    rw [if_neg (by intro e; have := congrArg Fin.val e; simp at this), if_neg (by simp)]

private lemma det_prepend_tridiag {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (h01 : M 0 1 = 1) (h0r : ∀ k : Fin n, M 0 k.succ.succ = 0)
    (h10 : M 1 0 = 1) (hr0 : ∀ k : Fin n, M k.succ.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ x : Fin n, (-1 : ℤ) ^ x.succ.succ.val * M 0 x.succ.succ *
      (M.submatrix Fin.succ x.succ.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [h0r x]; ring
  rw [htail, add_zero]
  have h0 : (-1 : ℤ) ^ (0 : Fin (n + 2)).val * M 0 0 *
      (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
    simp [Fin.succAbove_zero]
  have h1 : (-1 : ℤ) ^ (1 : Fin (n + 2)).val * M 0 1 *
      (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det =
      -(M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    have hval1 : (1 : Fin (n + 2)).val = 1 := Fin.val_one' (n + 2)
    rw [hval1, pow_one, h01, mul_one, neg_one_mul]
    congr 1
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz : (1 : Fin (n + 2)).succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp)
    have htail2 : ∑ i : Fin n, (-1 : ℤ) ^ i.succ.val *
        (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove) i.succ 0 *
        ((M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [Matrix.submatrix_apply, hz, hr0 i]; ring
    rw [htail2, add_zero]
    have hsucc_sa : ∀ j : Fin n, (1 : Fin (n + 2)).succAbove j.succ = j.succ.succ := fun j =>
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      hz, h10, Fin.succAbove_zero]
    exact congrArg Matrix.det (by ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, hsucc_sa])
  rw [Fin.succ_zero_eq_one, h0, h1]; ring

private lemma plumbMat_det (a : List ℕ) :
    (plumbMat a).det = (-1 : ℤ) ^ a.length * (hjPair a).1 := by
  induction a using List.twoStepInduction with
  | nil => simp [Matrix.det_fin_zero, hjPair]
  | singleton x => rw [Matrix.det_fin_one]; simp [plumbMat, hjPair]
  | cons_cons x y ys ih1 ih2 =>
    have hs1 : (plumbMat (x :: y :: ys)).submatrix Fin.succ Fin.succ = plumbMat (y :: ys) :=
      Matrix.ext fun i j => pm_succ x _ i j
    have hs2 : (plumbMat (x :: y :: ys)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) = plumbMat ys :=
      Matrix.ext fun i j => (pm_succ x (y :: ys) i.succ j.succ).trans (pm_succ y ys i j)
    rw [det_prepend_tridiag (plumbMat (x :: y :: ys)) (pm01 x y ys).1 (fun k => (pm0 x y ys k).1)
      (pm01 x y ys).2 (fun k => (pm0 x y ys k).2), hs1, hs2, ih2, ih1, pm00]
    simp only [List.length_cons, hjPair, pow_succ]
    ring

private lemma hbound (y : ℕ) (l : List ℕ) (hb : ∀ x ∈ y :: l, 2 ≤ x) (w : Fin (y :: l).length → ℝ) :
    ∑ i, ∑ j, w i * ((plumbMat (y :: l) i j : ℤ) : ℝ) * w j ≤
      -w 0 ^ 2 - ∑ k : Fin l.length, (w k.castSucc - w k.succ) ^ 2 := by
  have hy : (2 : ℝ) ≤ y := by exact_mod_cast hb y (by simp)
  induction l generalizing y with
  | nil =>
    simp [plumbMat]
    nlinarith [sq_nonneg (w 0)]
  | cons z zs ih =>
    have h := ih z (List.forall_mem_cons.1 hb).2 (fun i : Fin (zs.length + 1) => w i.succ)
      (by exact_mod_cast hb z (by simp))
    replace h : ∑ i : Fin (zs.length + 1), ∑ j : Fin (zs.length + 1), _ ≤ _ := h
    show ∑ i : Fin (zs.length + 2), ∑ j : Fin (zs.length + 2), _ ≤ _ - ∑ k : Fin (zs.length + 1), _
    simp only [Fin.sum_univ_succ (n := zs.length + 1), Finset.sum_add_distrib, pm_succ]
    simp [Fin.sum_univ_succ, pm00, pm01, pm0] at h ⊢
    nlinarith [sq_nonneg (w 0)]

private lemma plumb_qf_neg (a : List ℕ) (ha : ∀ x ∈ a, 2 ≤ x) (v : Fin a.length → ℝ) (hv : v ≠ 0) :
    ∑ i : Fin a.length, ∑ j : Fin a.length, v i * ((plumbMat a i j : ℤ) : ℝ) * v j < 0 := by
  obtain _ | ⟨x, l⟩ := a
  · exact absurd (funext fun i => Fin.elim0 i) hv
  refine (hbound x l ha v).trans_lt ?_
  have hS : 0 ≤ ∑ k : Fin l.length, (v k.castSucc - v k.succ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra! hge
  have h0 : v 0 = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg (v 0)])
  have hS0 := le_antisymm (by linarith [sq_nonneg (v 0)]) hS
  apply hv
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ k ih =>
    exact (sub_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      sq_nonneg _).1 hS0 k (Finset.mem_univ _)))).symm.trans ih

end OMA.P_mo_504783

open OMA.P_mo_504783 OMA.S_mo_504783 in
theorem OMA.solution : type_of% @OMA.S_mo_504783.main := by
  refine ⟨hj_props, fun p q hq hqp hcop => ?_, fun a _ => plumbMat_det a, plumb_qf_neg, fun e₁ e₂ => ?_⟩
  · obtain ⟨a, hane, ha, hpair⟩ := hj_exists p q hq hqp hcop
    exact ⟨a, ⟨hane, ha, hpair⟩, fun b ⟨_, hb, hbpair⟩ => hj_unique b a hb ha (hbpair.trans hpair.symm)⟩
  · have hcomp : ∀ a b (p : Circle × ℂ), clutch a (clutch b p) = clutch (a + b) p := by
      intro a b ⟨ζ, μ⟩
      ext
      · rfl
      · simp only [clutch, ← mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero ζ)]
    refine ⟨hcomp e₁ e₂, ⟨fun p q h => ?_, fun p => ⟨clutch (-e₁) p, ?_⟩⟩, fun ⟨ζ, μ⟩ => ?_⟩
    · have h1 := congrArg (clutch (-e₁)) h
      rw [hcomp, hcomp, neg_add_cancel] at h1
      simpa [clutch] using h1
    · rw [hcomp, add_neg_cancel]
      simp [clutch]
    · simp only [clutch, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
