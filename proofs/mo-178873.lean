import OMAStatements.S_mo_178873
import Mathlib

open OMA.S_mo_178873
open scoped ENNReal NNReal

namespace OMA_Helpers

lemma w_add (a b : ℝ) : w (a + b) = w a * w b :=
  ENNReal.rpow_add _ _ (by norm_num) (by simp)

lemma w_rpow (a b : ℝ) : (w a) ^ b = w (a * b) := (ENNReal.rpow_mul _ _ _).symm

lemma w_zero : w 0 = 1 := ENNReal.rpow_zero

lemma w_cancel (a : ℝ) : w (-a) * w a = 1 := by
  rw [← w_add, neg_add_cancel, w_zero]

noncomputable def G (a : ℝ) : ℝ≥0∞ := ∑' j : ℕ, w (-(j * a))

lemma G_lt {a : ℝ} (ha : 0 < a) : G a < ∞ := by
  have h (j : ℕ) : w (-(j * a)) = (w (-a)) ^ j := by
    rw [← ENNReal.rpow_natCast, w_rpow]
    congr 1
    ring
  unfold G
  simp_rw [h]
  rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top, tsub_pos_iff_lt]
  exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma geo (a : ℝ) (m : ℕ) : ∑ n ∈ Finset.range m, w (-(((m : ℝ) - n) * a)) ≤ G a := by
  have h := Finset.sum_range_reflect (fun j : ℕ => w (-(((j + 1 : ℕ) : ℝ) * a))) m
  have e : ∑ n ∈ Finset.range m, w (-(((m : ℝ) - n) * a)) =
      ∑ j ∈ Finset.range m, w (-(((j + 1 : ℕ) : ℝ) * a)) := by
    rw [← h]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.mp hn
    have : m - 1 - n + 1 = m - n := by omega
    rw [this, Nat.cast_sub hn'.le]
  rw [e]
  refine (ENNReal.sum_le_tsum _).trans ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
    (fun j : ℕ => w (-((j : ℝ) * a)))

lemma shift (n : ℕ) (F : ℕ → ℝ≥0∞) (h : ∀ i < n, F i = 0) :
    ∑' m, F m = ∑' j, F (j + n) := by
  have h1 := Summable.sum_add_tsum_nat_add' (f := F) (k := n) ENNReal.summable
  rw [Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi), zero_add] at h1
  exact h1.symm

lemma swap (a : ℝ) (c : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑ n ∈ Finset.range m, w (-(((m : ℝ) - n) * a)) * c n ≤ G a * ∑' n, c n := by
  have e (m : ℕ) : ∑ n ∈ Finset.range m, w (-(((m : ℝ) - n) * a)) * c n =
      ∑' n : ℕ, if n < m then w (-(((m : ℝ) - n) * a)) * c n else 0 := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · exact Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_range.mp hn)]
    · intro n hn
      rw [if_neg (by simpa using hn)]
  simp_rw [e]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  refine (shift n _ fun i hi => if_neg (by omega)).trans_le ?_
  unfold G
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun j => ?_
  split_ifs
  · push_cast
    rw [add_sub_cancel_right]
  · exact zero_le

lemma holder {u : ℝ} (hu : 0 < u) (S : Finset ℕ) (x y : ℕ → ℝ≥0∞) :
    (∑ n ∈ S, x n * y n) ^ u ≤ (∑ n ∈ S, x n) ^ u * ∑ n ∈ S, y n ^ u := by
  have h : ∑ n ∈ S, x n * y n ≤ (∑ n ∈ S, x n) * (∑ n ∈ S, y n ^ u) ^ u⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => mul_le_mul_right ?_ _
    rw [ENNReal.le_rpow_inv_iff hu]
    exact Finset.single_le_sum (f := fun n => y n ^ u) (fun _ _ => zero_le) hn
  refine (ENNReal.rpow_le_rpow h hu.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hu.le, ENNReal.rpow_inv_rpow hu.ne']

lemma quasi {q : ℝ} (hq : 0 < q) (a b : ℝ≥0∞) : (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have h : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (ENNReal.rpow_le_rpow h hq.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  refine mul_le_mul_right ?_ _
  rcases max_choice a b with h | h <;> rw [h]
  · exact le_self_add
  · exact le_add_self

noncomputable def C1 (s q : ℝ) : ℝ≥0∞ := 2 * 2 ^ (1 / q) * (1 + G (s * q) ^ (1 / q))

lemma C1_lt {s q : ℝ} (hs : 0 < s) (hq : 0 < q) : C1 s q < ∞ := by
  unfold C1
  have h1 : (0 : ℝ) ≤ 1 / q := by positivity
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
    (ENNReal.rpow_lt_top_of_nonneg h1 (by simp)))
    (ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.rpow_lt_top_of_nonneg h1 (G_lt (by positivity)).ne⟩)

lemma C1_pos {s q : ℝ} : C1 s q ≠ 0 := by
  unfold C1
  have : (2 : ℝ≥0∞) ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by simp)).ne'
  exact mul_ne_zero (mul_ne_zero (by simp) this) (by simp)

lemma head_le {s q : ℝ} (hq : 0 < q) (x y : ℕ → ℝ≥0∞) (d : ℝ≥0∞)
    (h : ∀ n, x n ≤ d + y n) (m : ℕ) :
    (∑ n ∈ Finset.range m, (w (n * s) * x n) ^ q) ^ (1 / q) ≤
      C1 s q * (w (m * s) * d + (∑ n ∈ Finset.range m, (w (n * s) * y n) ^ q) ^ (1 / q)) := by
  have hq' : 0 < 1 / q := by positivity
  set Y := ∑ n ∈ Finset.range m, (w (n * s) * y n) ^ q
  have h1 : ∑ n ∈ Finset.range m, (w (n * s) * x n) ^ q ≤
      2 ^ q * ((w (m * s) * d) ^ q * G (s * q) + Y) := by
    calc _ ≤ ∑ n ∈ Finset.range m, 2 ^ q * ((w (n * s) * d) ^ q + (w (n * s) * y n) ^ q) := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine le_trans (ENNReal.rpow_le_rpow (mul_le_mul_right (h n) _) hq.le) ?_
          rw [mul_add]
          exact quasi hq _ _
      _ = 2 ^ q * ((w (m * s) * d) ^ q *
            (∑ n ∈ Finset.range m, w (-(((m : ℝ) - n) * (s * q)))) + Y) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
            w_rpow, w_rpow, mul_right_comm (w _) (d ^ q), ← w_add]
          congr 2
          ring
      _ ≤ _ := by gcongr; exact geo _ _
  refine (ENNReal.rpow_le_rpow h1 hq'.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
    ENNReal.rpow_one]
  refine (mul_le_mul_right (quasi hq' _ _) _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
    ENNReal.rpow_one, C1, ← mul_assoc, mul_assoc (2 * 2 ^ (1 / q))]
  refine mul_le_mul_right ?_ _
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_comm]
    exact mul_le_mul_left le_add_self _
  · exact le_mul_of_one_le_left zero_le le_self_add

section
variable {X : Type} [PseudoEMetricSpace X]

lemma E_tri (V : ℕ → Set X) (n : ℕ) (f g : X) : E V n f ≤ edist f g + E V n g := by
  unfold E
  simp_rw [ENNReal.add_iInf]
  refine le_iInf₂ fun v hv => (iInf₂_le v hv).trans (edist_triangle _ _ _)

lemma term_le {s q : ℝ} (hq : 0 < q) (V : ℕ → Set X) (g : X) (m : ℕ) :
    w (m * s) * E V m g ≤ N V s q g := by
  unfold N
  rw [one_div, ENNReal.le_rpow_inv_iff hq]
  exact ENNReal.le_tsum (f := fun n : ℕ => (w (n * s) * E V n g) ^ q) m

lemma head_le_N {s q : ℝ} (hq : 0 < q) (V : ℕ → Set X) (g : X) (m : ℕ) :
    head V s q g m ≤ N V s q g :=
  ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum _) (by positivity)

lemma N_eq {s q : ℝ} (hq : 0 < q) (V : ℕ → Set X) (hV : Monotone V) (g : X) (m : ℕ)
    (hg : g ∈ V m) : N V s q g = head V s q g m := by
  unfold N head
  rw [tsum_eq_sum]
  intro n hn
  have hn' : m ≤ n := by simpa using hn
  have : E V n g = 0 := by
    refine le_antisymm ?_ zero_le
    exact (iInf₂_le g (hV hn' hg)).trans_eq (edist_self g)
  rw [this, mul_zero, ENNReal.zero_rpow_of_pos hq]

lemma first {s q : ℝ} (hq : 0 < q) (V : ℕ → Set X) (f : X) (m : ℕ) :
    E V m f ≤ K V s q f m := by
  refine le_iInf fun g => (E_tri V m f g).trans (add_le_add le_rfl ?_)
  calc E V m g = w (-(m * s)) * (w (m * s) * E V m g) := by
        rw [← mul_assoc, w_cancel, one_mul]
    _ ≤ _ := mul_le_mul_right (term_le hq V g m) _

lemma scaled {s q : ℝ} (hq : 0 < q) (V : ℕ → Set X) (f g : X) (m : ℕ) :
    w (-(m * s)) * head V s q f m ≤
      C1 s q * (edist f g + w (-(m * s)) * head V s q g m) := by
  refine (mul_le_mul_right (head_le hq (fun n => E V n f) (fun n => E V n g) (edist f g)
    (fun n => E_tri V n f g) m) _).trans_eq ?_
  rw [mul_left_comm, mul_add, ← mul_assoc (w _) (w _), w_cancel, one_mul]
  rfl

lemma second {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (V : ℕ → Set X) (f : X) (m : ℕ) :
    w (-(m * s)) * head V s q f m ≤ C1 s q * K V s q f m := by
  unfold K
  rw [ENNReal.mul_iInf_of_ne C1_pos (C1_lt hs hq).ne]
  refine le_iInf fun g => (scaled hq V f g m).trans ?_
  gcongr
  exact head_le_N hq V g m

lemma third {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (V : ℕ → Set X) (hV : Monotone V)
    (f : X) (m : ℕ) (hne : (V m).Nonempty) :
    K V s q f m ≤ (1 + C1 s q) * (E V m f + w (-(m * s)) * head V s q f m) := by
  have : Nonempty (V m) := hne.to_subtype
  have h0 : 1 + C1 s q ≠ 0 := by simp
  have h1 : 1 + C1 s q ≠ ∞ := (ENNReal.add_lt_top.mpr ⟨by simp, C1_lt hs hq⟩).ne
  unfold E
  rw [iInf_subtype', ENNReal.iInf_add, ENNReal.mul_iInf_of_ne h0 h1]
  refine le_iInf fun ⟨g, hg⟩ => (iInf_le _ g).trans ?_
  rw [N_eq hq V hV g m hg, add_mul, one_mul]
  refine add_le_add le_self_add ?_
  simpa only [edist_comm g f] using scaled hq V g f m

end

lemma hardy {s q θ r : ℝ} (hq : 0 < q) (hr : 0 < r) (x : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, (w (m * (θ * s)) * (w (-(m * s)) *
      (∑ n ∈ Finset.range m, (w (n * s) * x n) ^ q) ^ (1 / q))) ^ r ≤
    (G ((1 - θ) * s * q / 2) ^ (r / q) * G ((1 - θ) * s * r / 2)) *
      ∑' n : ℕ, (w (n * (θ * s)) * x n) ^ r := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (swap _ _) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  have hu : 0 < r / q := by positivity
  have e : (w (m * (θ * s)) * (w (-(m * s)) *
      (∑ n ∈ Finset.range m, (w (n * s) * x n) ^ q) ^ (1 / q))) ^ r =
      (∑ n ∈ Finset.range m, w (-(((m : ℝ) - n) * ((1 - θ) * s * q / 2))) *
        (w (-(((m : ℝ) - n) * ((1 - θ) * s / 2))) * (w (n * (θ * s)) * x n)) ^ q) ^ (r / q) := by
    rw [← mul_assoc, ← w_add, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
      show 1 / q * r = r / q by ring, w_rpow,
      show ((m : ℝ) * (θ * s) + -(m * s)) * r = ((m * (θ * s) + -(m * s)) * q) * (r / q) by
        field_simp, ← w_rpow, ← ENNReal.mul_rpow_of_nonneg _ _ hu.le, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le, w_rpow]
    simp only [← mul_assoc, ← w_add]
    congr 2
    ring
  rw [e]
  refine (holder hu _ _ _).trans ?_
  refine mul_le_mul' (ENNReal.rpow_le_rpow (geo _ _) hu.le) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne', ENNReal.mul_rpow_of_nonneg _ _ hr.le, w_rpow]
  congr 2
  ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_178873.main := by
  intro s q θ r hs hq hθ hθ' hr
  have h1 : 0 < 1 - θ := by linarith
  set A : ℝ≥0∞ := 1 + C1 s q
  set D : ℝ≥0∞ := G ((1 - θ) * s * q / 2) ^ (r / q) * G ((1 - θ) * s * r / 2)
  set B : ℝ≥0∞ := A ^ r * 2 ^ r * (1 + D)
  have hA : A < ∞ := ENNReal.add_lt_top.mpr ⟨by simp, C1_lt hs hq⟩
  have hD : D < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (G_lt (by positivity)).ne)
    (G_lt (by positivity))
  have hB : B < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hr.le hA.ne) (ENNReal.rpow_lt_top_of_nonneg hr.le (by simp)))
    (ENNReal.add_lt_top.mpr ⟨by simp, hD⟩)
  refine ⟨(A + B).toNNReal, fun X _ V hV hne f => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_lt_top.mpr ⟨hA, hB⟩).ne]
  refine ⟨fun m => ⟨first hq V f m, (second hs hq V f m).trans ?_,
    (third hs hq V hV f m (hne m)).trans ?_⟩, ?_, ?_⟩
  · exact mul_le_mul_left ((le_add_self : C1 s q ≤ 1 + C1 s q).trans le_self_add) _
  · exact mul_le_mul_left le_self_add _
  · exact ENNReal.tsum_le_tsum fun m =>
      ENNReal.rpow_le_rpow (mul_le_mul_right (first hq V f m) _) hr.le
  · refine le_trans ?_ (mul_le_mul_left (le_add_self : B ≤ A + B) _)
    have hh := hardy (s := s) (θ := θ) hq hr (fun n => E V n f)
    calc _ ≤ ∑' m : ℕ, A ^ r * 2 ^ r * ((w (m * (θ * s)) * E V m f) ^ r +
          (w (m * (θ * s)) * (w (-(m * s)) * head V s q f m)) ^ r) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          refine (ENNReal.rpow_le_rpow (mul_le_mul_right
            (third hs hq V hV f m (hne m)) _) hr.le).trans ?_
          rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_add, mul_assoc]
          exact mul_le_mul_right (quasi hr _ _) _
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, mul_assoc (A ^ r * 2 ^ r), add_mul, one_mul]
          exact mul_le_mul_right (add_le_add le_rfl hh) _
