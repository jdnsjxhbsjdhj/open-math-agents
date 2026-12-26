import OMAStatements.S_mo_164863
import Mathlib

namespace OMA_Helpers
open Finset OMA.S_mo_164863

def N (q : ℚ) (m k : ℕ) : ℚ := ∏ i ∈ range k, (q ^ m - q ^ i)

lemma N_succ (q : ℚ) (m k : ℕ) : N q m (k+1) = N q m k * (q ^ m - q ^ k) := by
  simp [N, prod_range_succ]

lemma N_succ' (q : ℚ) (m k : ℕ) : N q (m+1) (k+1) = (q ^ (m+1) - 1) * q ^ k * N q m k := by
  have h : ∏ i ∈ range k, (q ^ (m+1) - q ^ (i+1)) = q ^ k * ∏ i ∈ range k, (q ^ m - q ^ i) := by
    rw [← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  simp only [N, prod_range_succ', h]; ring

lemma N_ne (q : ℚ) (hq : 1 < q) (k : ℕ) : N q k k ≠ 0 := by
  refine prod_ne_zero_iff.2 fun i hi => ?_
  have := pow_lt_pow_right₀ hq (mem_range.1 hi)
  linarith

lemma N_zero (q : ℚ) {m k : ℕ} (h : m < k) : N q m k = 0 :=
  prod_eq_zero (mem_range.2 h) (sub_self _)

lemma N_split (q : ℚ) (a r : ℕ) : N q (a+r) (a+r) = N q (a+r) r * q ^ (r*a) * N q a a := by
  have h : ∏ i ∈ range a, (q ^ (a+r) - q ^ (r+i)) = q ^ (r*a) * ∏ i ∈ range a, (q ^ a - q ^ i) := by
    rw [pow_mul, ← card_range a, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  have : N q (a+r) (a+r) = N q (a+r) (r+a) := by rw [add_comm r a]
  rw [this]
  simp only [N, prod_range_add, h]; ring

/-- Gaussian binomials -/
noncomputable def G : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _+1 => 0
  | m+1, k+1 => G m k + Polynomial.X ^ (k+1) * G m (k+1)

lemma G_one (m k : ℕ) : (G m k).eval 1 = m.choose k := by
  induction m generalizing k with
  | zero => cases k <;> simp [G]
  | succ m ih => cases k <;> simp [G, ih, Nat.choose_succ_succ]

lemma N_eq (z : ℤ) (m k : ℕ) : N z m k = ((G m k).eval z : ℤ) * N z k k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [G, N]
    | succ k => simp [G, N_zero]
  | succ m ih =>
    cases k with
    | zero => simp [G, N]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k+1)
      rw [N_succ, N_succ'] at h2
      rw [N_succ', N_succ']
      simp only [G, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast
      linear_combination ((z:ℚ)^(k+1) - 1) * (z:ℚ)^k * h1 + (z:ℚ)^(k+1) * h2

noncomputable def S (q : ℚ) (m k : ℕ) : ℚ := N q m k / N q k k

lemma S_zero (q : ℚ) (m : ℕ) : S q m 0 = 1 := by simp [S, N]

lemma q1 {q : ℚ} (hq : 1 < q) (k : ℕ) : q ^ (k+1) - 1 ≠ 0 :=
  sub_ne_zero.2 (one_lt_pow₀ hq (Nat.succ_ne_zero k)).ne'

lemma S_rec (q : ℚ) (hq : 1 < q) (m k : ℕ) :
    S q (m+1) (k+1) = S q m k + q ^ (k+1) * S q m (k+1) := by
  have h1 := N_ne q hq k
  have h2 := q1 hq k
  have h3 : q ^ k ≠ 0 := by positivity
  simp only [S, N_succ', N_succ q m k]
  field_simp
  ring

lemma S_rec' (q : ℚ) (hq : 1 < q) (m k : ℕ) :
    q ^ k * S q (m+1) (k+1) = q ^ k * S q m (k+1) + q ^ m * S q m k := by
  have h1 := N_ne q hq k
  have h2 := q1 hq k
  have h3 : q ^ k ≠ 0 := by positivity
  simp only [S, N_succ', N_succ q m k]
  field_simp
  ring

lemma cauchy (q : ℚ) (hq : 1 < q) (m n : ℕ) :
    ∑ r ∈ range (n+1), S q n r * N q m r = q ^ (m*n) := by
  induction n with
  | zero => simp [S, N]
  | succ n ih =>
    have e : ∑ r ∈ range (n+1), S q n (r+1) * q ^ (r+1) * N q m (r+1) + 1
        = ∑ r ∈ range (n+1), S q n r * q ^ r * N q m r := by
      have h := sum_range_succ' (fun r => S q n r * q ^ r * N q m r) (n+1)
      rw [sum_range_succ] at h
      have h0 : S q n (n+1) = 0 := by simp [S, N_zero]
      have h1 : N q m 0 = 1 := by simp [N]
      simp only [h0, S_zero, h1] at h
      linarith
    rw [sum_range_succ', Nat.mul_succ, pow_add, ← ih, sum_mul]
    have : ∀ r ∈ range (n+1), S q n r * N q m r * q ^ m
        = S q n r * N q m (r+1) + S q n r * q ^ r * N q m r := by
      intro r _; rw [N_succ]; ring
    rw [sum_congr rfl this, sum_add_distrib, ← e, ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [S_rec q hq]; ring
    · simp [S, N]

variable (F : Type) [Field F] [Fintype F]

lemma q_gt : 1 < q F := by
  unfold q; exact_mod_cast Fintype.one_lt_card

lemma li_card (m k : ℕ) :
    (Nat.card {s : Fin k → (Fin m → F) // LinearIndependent F s} : ℚ) = N (q F) m k := by
  rcases le_or_gt k m with h | h
  · have := card_linearIndependent (K := F) (V := Fin m → F) (k := k) (by simpa using h)
    rw [this, N, ← Fin.prod_univ_eq_prod_range (fun i => q F ^ m - q F ^ i)]
    push_cast
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub]
    · simp [q]
    · simpa using Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · rw [N_zero _ h]
    have : IsEmpty {s : Fin k → (Fin m → F) // LinearIndependent F s} := by
      refine ⟨fun s => ?_⟩
      have := s.2.fintype_card_le_finrank
      simp at this; omega
    simp

lemma gl_eq (n : ℕ) : gl F n = N (q F) n n := by
  rw [gl, Matrix.card_GL_field, N, ← Fin.prod_univ_eq_prod_range (fun i => q F ^ n - q F ^ i)]
  push_cast
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub]
  · simp [q]
  · exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

lemma span_iff (m k : ℕ) (v : Fin m → (Fin k → F)) :
    Submodule.span F (Set.range v) = ⊤ ↔ LinearIndependent F (fun i j => v j i) := by
  have h1 := Matrix.rank_eq_finrank_span_row (Matrix.of v)
  have h2 := Matrix.rank_eq_finrank_span_row (Matrix.of v).transpose
  rw [Matrix.rank_transpose] at h2
  rw [linearIndependent_iff_card_eq_finrank_span]
  change _ = Module.finrank F (Submodule.span F (Set.range v)) at h1
  change _ = Module.finrank F (Submodule.span F (Set.range (fun i j => v j i))) at h2
  rw [Set.finrank, ← h2, h1, Fintype.card_fin]
  constructor
  · intro h; rw [h, finrank_top]; simp
  · intro h
    exact Submodule.eq_top_of_finrank_eq (by rw [← h]; simp)

lemma stable_eq (m k : ℕ) : stable F m k = S (q F) m k := by
  rw [stable, S, gl_eq, ← li_card F m k]
  congr 2
  exact Nat.card_congr ((Equiv.piComm _).subtypeEquiv fun v => span_iff F m k v)

lemma framed_succ (m : ℕ) :
    framed F (m+1) = framed F m * (1 + PowerSeries.C (q F ^ m) * PowerSeries.X) := by
  ext k
  rw [mul_add, mul_one, ← mul_assoc]
  cases k with
  | zero => simp [framed, stable_eq, S_zero]
  | succ k =>
    rw [map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
    simp only [framed, PowerSeries.coeff_mk, stable_eq, Nat.choose_succ_succ' k 1, Nat.choose_one_right, pow_add]
    linear_combination q F ^ (k.choose 2) * S_rec' (q F) (q_gt F) m k

lemma framed_zero : framed F 0 = 1 := by
  ext k
  cases k with
  | zero => simp [framed, stable_eq, S_zero]
  | succ k => simp [framed, stable_eq, S, N_zero, PowerSeries.coeff_one]

lemma framed_prod (m : ℕ) :
    framed F m = ∏ j ∈ range m, (1 + PowerSeries.C (q F ^ j) * PowerSeries.X) := by
  induction m with
  | zero => simp [framed_zero]
  | succ m ih => rw [framed_succ, ih, prod_range_succ]

lemma unframed_one :
    PowerSeries.rescale (q F) (unframed F) = (1 + PowerSeries.X) * unframed F := by
  ext k
  rw [add_mul, one_mul, PowerSeries.coeff_rescale]
  cases k with
  | zero => simp [unframed]
  | succ k =>
    rw [map_add, PowerSeries.coeff_succ_X_mul]
    simp only [unframed, PowerSeries.coeff_mk, gl_eq, Nat.choose_succ_succ' k 1, Nat.choose_one_right, pow_add _ k (k.choose 2), N_succ']
    have hq := q_gt F
    have h1 := N_ne _ hq k
    have h2 := q1 hq k
    have h3 : q F ^ k ≠ 0 := by positivity
    field_simp
    ring

lemma unframed_m (m : ℕ) :
    PowerSeries.rescale (q F ^ m) (unframed F) = framed F m * unframed F := by
  induction m with
  | zero => simp [framed_zero]
  | succ m ih =>
    rw [pow_succ', ← PowerSeries.rescale_rescale, unframed_one, map_mul, ih, framed_succ,
      map_add, map_one, PowerSeries.rescale_X]
    ring

lemma all_eq (m n : ℕ) : all F (m, n) = q F ^ (m*n) / (N (q F) m m * N (q F) n n) := by
  simp only [all, gl_eq]
  congr 1
  simp [Matrix, Nat.card_eq_fintype_card, q, pow_mul]

lemma tw1 : tw F (S2 F) (S1 F) = all F := by
  funext ⟨m, n⟩
  rw [all_eq, tw]
  rw [sum_eq_single (0, m), sum_eq_single (n, 0)]
  · simp only [S1, S2, euler, gl_eq, if_true]
    have : (-(((m:ℕ):ℤ) * ((0:ℕ):ℤ) + ((0:ℕ):ℤ) * (n:ℤ) - (m:ℤ) * (n:ℤ))) = ((m*n : ℕ):ℤ) := by
      push_cast; ring
    rw [this, zpow_natCast]
    ring
  · rintro ⟨a, b⟩ h hne
    have : b ≠ 0 := by rintro rfl; simp at h hne; omega
    simp [S1, this]
  · simp
  · rintro ⟨a, b⟩ h hne
    have : a ≠ 0 := by rintro rfl; simp at h hne; omega
    simp [S2, this]
  · simp

lemma tw_inner (m r : ℕ) : tw F (S1 F) (S12 F) (m, r) = N (q F) m r / (N (q F) m m * N (q F) r r) := by
  have hq := q_gt F
  rw [tw]
  rw [sum_comm, sum_eq_single (0, r)]
  · rcases le_or_gt r m with h | h
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [sum_eq_single (a, r)]
      · simp only [S1, S12, euler, gl_eq, if_true]
        have : (-(((r:ℕ):ℤ) * (a:ℤ) + (r:ℤ) * ((0:ℕ):ℤ) - (r:ℤ) * ((0:ℕ):ℤ))) = -((r*a : ℕ):ℤ) := by
          push_cast; ring
        rw [this, zpow_neg, zpow_natCast, N_split]
        have h1 := N_ne _ hq a
        have h2 := N_ne _ hq r
        have h4 : N (q F) (a+r) r ≠ 0 := by
          intro h0
          have := N_split (q F) a r
          rw [h0] at this
          exact N_ne _ hq (a+r) (by simpa using this)
        have h3 : q F ^ (r*a) ≠ 0 := by positivity
        field_simp
      · rintro ⟨x, y⟩ h hne
        have : y ≠ r := by rintro rfl; simp at h hne; omega
        simp [S12, this]
      · simp
    · rw [N_zero _ h, zero_div]
      refine sum_eq_zero ?_
      rintro ⟨x, y⟩ h
      have : y ≠ r := by simp at h; omega
      simp [S12, this]
  · rintro ⟨x, y⟩ h hne
    have : x ≠ 0 := by rintro rfl; simp at h hne; omega
    simp [S1, this]
  · simp

lemma tw2 : tw F (tw F (S1 F) (S12 F)) (S2 F) = all F := by
  have hq := q_gt F
  funext ⟨m, n⟩
  rw [all_eq, tw, sum_eq_single (m, 0)]
  · rw [← cauchy _ hq m n, sum_div, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (mem_range.1 hr))
    simp only [tw_inner, S2, euler, gl_eq, if_true, Nat.add_sub_cancel]
    have : (-(((0:ℕ):ℤ) * (m:ℤ) + (a:ℤ) * (r:ℤ) - ((0:ℕ):ℤ) * (r:ℤ))) = -((r*a : ℕ):ℤ) := by
      push_cast; ring
    rw [this, zpow_neg, zpow_natCast, N_split, S]
    have h1 := N_ne _ hq a
    have h2 := N_ne _ hq r
    have h5 := N_ne _ hq m
    have h4 : N (q F) (a+r) r ≠ 0 := by
      intro h0
      have := N_split (q F) a r
      rw [h0] at this
      exact N_ne _ hq (a+r) (by simpa using this)
    have h3 : q F ^ (r*a) ≠ 0 := by positivity
    field_simp
  · rintro ⟨x, y⟩ h hne
    have : y ≠ 0 := by rintro rfl; simp at h hne; omega
    simp [S2, this]
  · simp

lemma stable_poly (m k : ℕ) :
    stable F m k = ((G m k).eval (Fintype.card F : ℤ) : ℤ) := by
  have h := N_eq (Fintype.card F : ℤ) m k
  have e : (((Fintype.card F : ℕ) : ℤ) : ℚ) = q F := by simp [q]
  rw [e] at h
  rw [stable_eq, S, h, mul_div_assoc, div_self (N_ne _ (q_gt F) k), mul_one]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_164863.main := by
  refine ⟨fun F _ _ => ⟨OMA_Helpers.framed_prod F, OMA_Helpers.unframed_m F,
    OMA_Helpers.tw1 F, OMA_Helpers.tw2 F⟩, fun m => ⟨OMA_Helpers.G m, ?_, OMA_Helpers.G_one m⟩⟩
  intro F _ _ k
  exact OMA_Helpers.stable_poly F m k
