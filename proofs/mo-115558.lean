import OMAStatements.S_mo_115558

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact

open OMA.S_mo_115558

private lemma length_filter_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: t => by
    have ih := length_filter_add_not p t
    cases h : p a <;> simp [h] <;> omega

private lemma exists_three_same_fiber :
    ∀ (k : ℕ) (S : List ℕ) (f : ℕ → Fin k),
      S.Nodup → 2 * k < S.length →
      ∃ x y z, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ f x = f y ∧ f y = f z
  | 0, S, f, _, hlen => by
      cases S with
      | nil => simp at hlen
      | cons a _ => exact (f a).elim0
  | k + 1, S, f, hnodup, hlen => by
      let S_last := S.filter (fun n => decide (f n = Fin.last k))
      let S_rest := S.filter (fun n => !decide (f n = Fin.last k))
      have hpart : S_last.length + S_rest.length = S.length :=
        length_filter_add_not (fun n => decide (f n = Fin.last k)) S
      by_cases h3 : 3 ≤ S_last.length
      · match hS : S_last with
        | [] => simp at h3
        | [_] => simp at h3
        | [_, _] => simp at h3
        | x :: y :: z :: rest =>
          have hnd : S_last.Nodup := hnodup.filter _
          rw [hS] at hnd
          rw [List.nodup_cons] at hnd
          rcases hnd with ⟨hx_not, hnd2⟩
          rw [List.nodup_cons] at hnd2
          rcases hnd2 with ⟨hy_not, _⟩
          have hx_mem : x ∈ S_last := by rw [hS]; simp
          have hy_mem : y ∈ S_last := by rw [hS]; simp
          have hz_mem : z ∈ S_last := by rw [hS]; simp
          have hxS : x ∈ S := (List.mem_filter.mp hx_mem).1
          have hyS : y ∈ S := (List.mem_filter.mp hy_mem).1
          have hzS : z ∈ S := (List.mem_filter.mp hz_mem).1
          have hfx : f x = Fin.last k := by simpa using (List.mem_filter.mp hx_mem).2
          have hfy : f y = Fin.last k := by simpa using (List.mem_filter.mp hy_mem).2
          have hfz : f z = Fin.last k := by simpa using (List.mem_filter.mp hz_mem).2
          have hxy : x ≠ y := fun h => hx_not (by simp [h])
          have hxz : x ≠ z := fun h => hx_not (by simp [h])
          have hyz : y ≠ z := fun h => hy_not (by simp [h])
          exact ⟨x, y, z, hxS, hyS, hzS, hxy, hyz, hxz, hfx.trans hfy.symm, hfy.trans hfz.symm⟩
      · have hrest_len : 2 * k < S_rest.length := by omega
        have hk_pos : 0 < k := by
          cases hR : S_rest with
          | nil => simp [hR] at hrest_len
          | cons a _ =>
            have ha_mem : a ∈ S_rest := by rw [hR]; simp
            have hne : f a ≠ Fin.last k := by simpa using (List.mem_filter.mp ha_mem).2
            have hlt : (f a).val < k := by
              have h1 := (f a).isLt
              have h2 : (f a).val ≠ k := fun h => hne (Fin.ext h)
              omega
            omega
        let f' : ℕ → Fin k := fun n =>
          if h : (f n).val < k then ⟨(f n).val, h⟩ else ⟨0, hk_pos⟩
        have hrest_nd : S_rest.Nodup := hnodup.filter _
        rcases exists_three_same_fiber k S_rest f' hrest_nd hrest_len with
          ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, hfxy, hfyz⟩
        have hlt_of_mem : ∀ n ∈ S_rest, (f n).val < k := by
          intro n hn
          have hne : f n ≠ Fin.last k := by simpa using (List.mem_filter.mp hn).2
          have h1 := (f n).isLt
          have h2 : (f n).val ≠ k := fun h => hne (Fin.ext h)
          omega
        have hx_lt := hlt_of_mem x hx
        have hy_lt := hlt_of_mem y hy
        have hz_lt := hlt_of_mem z hz
        have hfx_eq_fy : f x = f y := by
          apply Fin.ext
          have := congrArg Fin.val hfxy
          simpa [f', hx_lt, hy_lt] using this
        have hfy_eq_fz : f y = f z := by
          apply Fin.ext
          have := congrArg Fin.val hfyz
          simpa [f', hy_lt, hz_lt] using this
        exact ⟨x, y, z, (List.mem_filter.mp hx).1, (List.mem_filter.mp hy).1,
          (List.mem_filter.mp hz).1, hxy, hyz, hxz, hfx_eq_fy, hfy_eq_fz⟩

private lemma slope_eq_of_two_points {c m q u v : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≠ v)
    (hequ : c / (c + u) = m * u + q)
    (heqv : c / (c + v) = m * v + q) :
    m = (-c) / ((c + u) * (c + v)) := by
  have hcu : 0 < c + u := add_pos_of_pos_of_nonneg hc hu
  have hcv : 0 < c + v := add_pos_of_pos_of_nonneg hc hv
  have hsub : m * (u - v) = c / (c + u) - c / (c + v) := by
    rw [hequ, heqv, add_sub_add_right_eq_sub, ← mul_sub]
  rw [div_sub_div _ _ (ne_of_gt hcu) (ne_of_gt hcv)] at hsub
  have hnum : c * (c + v) - (c + u) * c = (-c) * (u - v) := by
    rw [mul_comm (c + u) c, ← mul_sub, add_sub_add_left_eq_sub, ← neg_sub u v, mul_neg, neg_mul]
  rw [hnum, mul_div_right_comm] at hsub
  exact mul_right_cancel₀ (sub_ne_zero.mpr huv) hsub

private lemma affine_eq_ratio_at_most_two {c m q y₁ y₂ y₃ : ℝ}
    (hc : 0 < c) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hy₃ : 0 ≤ y₃)
    (h12 : y₁ ≠ y₂) (h23 : y₂ ≠ y₃) (h13 : y₁ ≠ y₃)
    (heq1 : c / (c + y₁) = m * y₁ + q)
    (heq2 : c / (c + y₂) = m * y₂ + q)
    (heq3 : c / (c + y₃) = m * y₃ + q) : False := by
  have hc1 : 0 < c + y₁ := add_pos_of_pos_of_nonneg hc hy₁
  have hc2 : 0 < c + y₂ := add_pos_of_pos_of_nonneg hc hy₂
  have hc3 : 0 < c + y₃ := add_pos_of_pos_of_nonneg hc hy₃
  have hm12 := slope_eq_of_two_points hc hy₁ hy₂ h12 heq1 heq2
  have hm23 := slope_eq_of_two_points hc hy₂ hy₃ h23 heq2 heq3
  have heq : (-c) / ((c + y₁) * (c + y₂)) = (-c) / ((c + y₂) * (c + y₃)) :=
    hm12.symm.trans hm23
  have hd12 : (c + y₁) * (c + y₂) ≠ 0 := mul_ne_zero (ne_of_gt hc1) (ne_of_gt hc2)
  have hd23 : (c + y₂) * (c + y₃) ≠ 0 := mul_ne_zero (ne_of_gt hc2) (ne_of_gt hc3)
  have hcross : (-c) * ((c + y₂) * (c + y₃)) = (-c) * ((c + y₁) * (c + y₂)) :=
    (div_eq_div_iff hd12 hd23).mp heq
  have hnc : (-c) ≠ 0 := neg_ne_zero.mpr (ne_of_gt hc)
  have hmul : (c + y₂) * (c + y₃) = (c + y₁) * (c + y₂) := mul_left_cancel₀ hnc hcross
  rw [mul_comm (c + y₁) (c + y₂)] at hmul
  have hadd : c + y₃ = c + y₁ := mul_left_cancel₀ (ne_of_gt hc2) hmul
  exact h13 (add_left_cancel hadd).symm

private lemma part1 (c : ℝ) (hc : 0 < c) :
    IsLeastMajorant c 1 (fun z => z.1 / c) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => 1 / c, fun _ => 0, fun _ => 0, fun z => ⟨?_, ?_⟩⟩
    · intro _
      have hval : 1 / c * z.1 + 0 * z.2 + 0 = z.1 / c := by
        rw [zero_mul, add_zero, add_zero, div_mul_eq_mul_div, one_mul]
      exact le_of_eq hval
    · refine ⟨0, ?_⟩
      rw [zero_mul, add_zero, add_zero, div_mul_eq_mul_div, one_mul]
  · intro z hz
    rcases hz with ⟨hx0, _, hy0⟩
    unfold ratio
    exact div_le_div_of_nonneg_left hx0 hc (le_add_of_nonneg_right hy0)
  · intro h hmax hmaj z hz
    rcases hmax with ⟨a, b, d, haff⟩
    have hformula : ∀ w : ℝ × ℝ, h w = a 0 * w.1 + b 0 * w.2 + d 0 := by
      intro w
      rcases (haff w).2 with ⟨i, hi⟩
      have hi0 : i = 0 := Subsingleton.elim i 0
      simpa [hi0] using hi
    have hD : 0 ≤ d 0 := by
      have h00 : InDomain c (0, 0) := ⟨le_rfl, le_of_lt hc, le_rfl⟩
      have hle := hmaj (0, 0) h00
      rw [hformula (0, 0)] at hle
      unfold ratio at hle
      simpa only [zero_div, mul_zero, zero_add] using hle
    have hAcD : 1 ≤ a 0 * c + d 0 := by
      have hc0 : InDomain c (c, 0) := ⟨le_of_lt hc, le_rfl, le_rfl⟩
      have hle := hmaj (c, 0) hc0
      rw [hformula (c, 0)] at hle
      unfold ratio at hle
      simpa only [add_zero, mul_zero, div_self (ne_of_gt hc)] using hle
    have hB : 0 ≤ b 0 := by
      by_contra hBneg
      have hBlt : b 0 < 0 := lt_of_not_ge hBneg
      have hnegB : 0 < -b 0 := neg_pos.mpr hBlt
      let y := (d 0 + 1) / (-b 0)
      have hy0 : 0 ≤ y := div_nonneg (add_nonneg hD zero_le_one) (le_of_lt hnegB)
      have h0y : InDomain c (0, y) := ⟨le_rfl, le_of_lt hc, hy0⟩
      have hle := hmaj (0, y) h0y
      rw [hformula (0, y)] at hle
      unfold ratio at hle
      simp only [zero_div, mul_zero, zero_add] at hle
      have hcalc : b 0 * y + d 0 = -1 := by
        have h1 : b 0 * y = -(d 0 + 1) := by
          have h2 : (-b 0) * y = d 0 + 1 := mul_div_cancel₀ (d 0 + 1) (ne_of_gt hnegB)
          rw [neg_mul] at h2
          exact neg_eq_iff_eq_neg.mp h2
        rw [h1, neg_add, add_comm (-d 0) (-1), add_assoc, neg_add_cancel, add_zero]
      rw [hcalc] at hle
      exact not_le.mpr (neg_lt_zero.mpr zero_lt_one) hle
    rcases hz with ⟨hx0, hxc, hy0⟩
    rw [hformula z]
    let t := z.1 / c
    have ht0 : 0 ≤ t := div_nonneg hx0 (le_of_lt hc)
    have ht1 : t ≤ 1 := (div_le_one hc).mpr hxc
    have h1 : 0 ≤ t * (a 0 * c + d 0 - 1) := mul_nonneg ht0 (sub_nonneg.mpr hAcD)
    have h2 : 0 ≤ (1 - t) * d 0 := mul_nonneg (sub_nonneg.mpr ht1) hD
    have h3 : 0 ≤ b 0 * z.2 := mul_nonneg hB hy0
    have hsum : 0 ≤ t * (a 0 * c + d 0 - 1) + (1 - t) * d 0 + b 0 * z.2 :=
      add_nonneg (add_nonneg h1 h2) h3
    have htc : t * (a 0 * c) = a 0 * z.1 := by
      dsimp [t]
      rw [mul_comm (a 0) c, ← mul_assoc, div_mul_cancel₀ z.1 (ne_of_gt hc), mul_comm]
    have hident : t * (a 0 * c + d 0 - 1) + (1 - t) * d 0 + b 0 * z.2 =
        a 0 * z.1 + b 0 * z.2 + d 0 - t := by
      rw [mul_sub, mul_add, htc, mul_one, sub_mul, one_mul,
        sub_add_sub_comm, add_right_comm (a 0 * z.1) (t * d 0) (d 0),
        add_sub_add_right_eq_sub, sub_add_eq_add_sub, add_right_comm (a 0 * z.1) (d 0) (b 0 * z.2)]
    rw [hident] at hsum
    exact sub_nonneg.mp hsum

private lemma part2 (c : ℝ) (hc : 0 < c) (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ g : ℝ × ℝ → ℝ, IsLeastMajorant c k g := by
  rintro ⟨g, hg_max, hg_maj, hg_least⟩
  have hg_ray : ∀ y₀ : ℝ, 0 ≤ y₀ → g (c, y₀) = c / (c + y₀) := by
    intro y₀ hy₀
    have hcy₀ : 0 < c + y₀ := add_pos_of_pos_of_nonneg hc hy₀
    have hcy₀_ne : c + y₀ ≠ 0 := ne_of_gt hcy₀
    let h : ℝ × ℝ → ℝ := fun z => max (1 - z.2 / (c + y₀)) (z.1 / (c + y₀))
    have hh_max : MaxOfAffine k h := by
      let a' : Fin k → ℝ := fun i => if i.val = 0 then 0 else 1 / (c + y₀)
      let b' : Fin k → ℝ := fun i => if i.val = 0 then -(1 / (c + y₀)) else 0
      let d' : Fin k → ℝ := fun i => if i.val = 0 then 1 else 0
      refine ⟨a', b', d', fun z => ⟨?_, ?_⟩⟩
      · intro i
        by_cases hi : i.val = 0
        · simp only [a', b', d', hi, ↓reduceIte, h]
          have hval : 0 * z.1 + -(1 / (c + y₀)) * z.2 + 1 = 1 - z.2 / (c + y₀) := by
            rw [zero_mul, zero_add, neg_mul, div_mul_eq_mul_div, one_mul, add_comm,
              ← sub_eq_add_neg]
          rw [hval]
          exact le_max_left _ _
        · simp only [a', b', d', hi, ↓reduceIte, h]
          have hval : 1 / (c + y₀) * z.1 + 0 * z.2 + 0 = z.1 / (c + y₀) := by
            rw [zero_mul, add_zero, add_zero, div_mul_eq_mul_div, one_mul]
          rw [hval]
          exact le_max_right _ _
      · rcases le_total (1 - z.2 / (c + y₀)) (z.1 / (c + y₀)) with hle | hle
        · refine ⟨⟨1, by omega⟩, ?_⟩
          simp only [a', b', d', h, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, max_eq_right hle]
          rw [zero_mul, add_zero, add_zero, div_mul_eq_mul_div, one_mul]
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [a', b', d', h, ↓reduceIte, max_eq_left hle]
          rw [zero_mul, zero_add, neg_mul, div_mul_eq_mul_div, one_mul,
            add_comm (-(z.2 / (c + y₀))) 1, ← sub_eq_add_neg]
    have hh_maj : ∀ z, InDomain c z → ratio c z ≤ h z := by
      intro z hz
      rcases hz with ⟨hx0, hxc, hy0⟩
      unfold ratio
      by_cases hle : z.2 ≤ y₀
      · have hcy : 0 < c + z.2 := add_pos_of_pos_of_nonneg hc hy0
        have hstep1 : z.1 / (c + z.2) ≤ c / (c + z.2) :=
          div_le_div_of_nonneg_right hxc (le_of_lt hcy)
        have hstep2 : c / (c + z.2) ≤ 1 - z.2 / (c + y₀) := by
          have hrhs : 1 - z.2 / (c + y₀) = (c + y₀ - z.2) / (c + y₀) := by
            rw [← div_self hcy₀_ne, ← sub_div]
          rw [hrhs, div_le_div_iff₀ hcy hcy₀]
          have hexp : (c + y₀ - z.2) * (c + z.2) = c * (c + y₀) + (y₀ - z.2) * z.2 := by
            rw [add_sub_assoc, add_mul, mul_add, mul_add, mul_comm (y₀ - z.2) c,
              ← add_assoc, add_assoc (c * c), ← mul_add, add_sub_cancel, ← mul_add]
          rw [hexp]
          exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) hy0)
        exact le_trans (le_trans hstep1 hstep2) (le_max_left _ _)
      · have hlt : y₀ < z.2 := lt_of_not_ge hle
        have hstep : z.1 / (c + z.2) ≤ z.1 / (c + y₀) :=
          div_le_div_of_nonneg_left hx0 hcy₀ (add_le_add le_rfl (le_of_lt hlt))
        exact le_trans hstep (le_max_right _ _)
    have hdom : InDomain c (c, y₀) := ⟨le_of_lt hc, le_rfl, hy₀⟩
    have hle1 : c / (c + y₀) ≤ g (c, y₀) := hg_maj (c, y₀) hdom
    have hle2 : g (c, y₀) ≤ h (c, y₀) := hg_least h hh_max hh_maj (c, y₀) hdom
    have hh_val : h (c, y₀) = c / (c + y₀) := by
      dsimp [h]
      have h1 : 1 - y₀ / (c + y₀) = c / (c + y₀) := by
        rw [← div_self hcy₀_ne, ← sub_div, add_sub_cancel_right]
      rw [h1, max_self]
    exact le_antisymm (hle2.trans (le_of_eq hh_val)) hle1
  rcases hg_max with ⟨a, b, d, haff⟩
  let idx : ℕ → Fin k := fun n => Classical.choose (haff (c, (n : ℝ))).2
  have hidx : ∀ n : ℕ, g (c, (n : ℝ)) = a (idx n) * c + b (idx n) * (n : ℝ) + d (idx n) :=
    fun n => Classical.choose_spec (haff (c, (n : ℝ))).2
  have hS_nd : (List.range (2 * k + 1)).Nodup := List.nodup_range
  have hS_len : 2 * k < (List.range (2 * k + 1)).length := by simp
  rcases exists_three_same_fiber k (List.range (2 * k + 1)) idx hS_nd hS_len with
    ⟨n₁, n₂, n₃, _, _, _, h12, h23, h13, hf12, hf23⟩
  let i := idx n₁
  have heq_of : ∀ n : ℕ, idx n = i →
      c / (c + (n : ℝ)) = b i * (n : ℝ) + (a i * c + d i) := by
    intro n hn
    have hr := hg_ray (n : ℝ) (Nat.cast_nonneg n)
    have hi := hidx n
    rw [hn] at hi
    rw [← hr, hi, add_right_comm, add_comm (a i * c + d i)]
  exact affine_eq_ratio_at_most_two hc
    (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂) (Nat.cast_nonneg n₃)
    (fun h => h12 (Nat.cast_injective h))
    (fun h => h23 (Nat.cast_injective h))
    (fun h => h13 (Nat.cast_injective h))
    (heq_of n₁ rfl) (heq_of n₂ hf12.symm) (heq_of n₃ (hf23.symm.trans hf12.symm))

theorem OMA.solution : type_of% @OMA.S_mo_115558.main := by
  intro c hc
  exact ⟨part1 c hc, part2 c hc⟩

open OMA.S_mo_115558.UniformMajorant

namespace UniformMajorant
noncomputable section

def best (c x y : ℝ) : ℝ :=
  max (1/4) (1/4 + (3*x-y)/(4*c))

lemma attains (c : ℝ) (hc : 0 < c) : Bound c (1/4) (best c) := by
  intro x y hx hxc hy
  have hp : 0 < c+y := by positivity
  unfold best
  constructor
  · by_cases h : 3*x ≤ y
    · apply le_trans _ (le_max_left _ _)
      field_simp
      linarith
    · apply le_trans _ (le_max_right _ _)
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hxc) hc.le,
        mul_nonneg hy (sub_nonneg.mpr (le_of_not_ge h))]
  · apply max_le
    · linarith [div_nonneg hx hp.le]
    · field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hxc) (sq_nonneg y),
        mul_nonneg hx (sq_nonneg (c-y)),
        mul_nonneg (sub_nonneg.mpr hxc) (mul_nonneg hc.le hy)]

lemma pieces (c : ℝ) (hc : 0 < c) :
    ∃ g h, Plane g ∧ Plane h ∧ ∀ x y, best c x y = max (g x y) (h x y) := by
  refine ⟨fun _ _ => 1/4, fun x y => 1/4 + (3*x-y)/(4*c),
    ⟨0,0,1/4,by intros; ring⟩, ⟨3/(4*c),-1/(4*c),1/4,?_⟩,fun _ _ => rfl⟩
  intro x y
  field_simp
  ring

/-- A single plane cannot cover both endpoints of the three-point test. -/
lemma slope_test {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ → ℝ} (hg : Plane g)
    (ends : 1 ≤ g c 0 ∨ 1/4 ≤ g c (3*c))
    {t : ℝ} (ht : 3*c < t) (far : g c t < 1/4) :
    ∃ b d : ℝ, b < 0 ∧ ∀ v, g c v = b*v+d := by
  obtain ⟨a,b,d,h⟩ := hg
  refine ⟨b,a*c+d,?_,fun v => by rw [h]; ring⟩
  by_contra! hb
  simp only [h] at ends far
  rcases ends with e|e <;> nlinarith

lemma eventuallyNeg {c : ℝ} {g : ℝ → ℝ → ℝ}
    (h : ∃ b d : ℝ, b < 0 ∧ ∀ v, g c v = b*v+d) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ y, s ≤ y → g c y < 0 := by
  obtain ⟨b,d,hb,e⟩ := h
  refine ⟨max 0 ((d+1)/(-b)),le_max_left _ _,?_⟩
  intro y hy
  rw [e]
  have := (div_le_iff₀ (neg_pos.mpr hb)).mp ((le_max_right _ _).trans hy)
  linarith

lemma lower {c E : ℝ} (hc : 0 < c) {g h : ℝ → ℝ → ℝ}
    (hg : Plane g) (hh : Plane h)
    (ok : Bound c E (fun x y => max (g x y) (h x y))) : 1/4 ≤ E := by
  by_contra! small
  let t := 3*c + c/(1/4-E)
  have gap : 0 < 1/4-E := by linarith
  have ht : 3*c < t := by unfold t; linarith [div_pos hc gap]
  have far : max (g c t) (h c t) < 1/4 := by
    apply lt_of_le_of_lt (ok c t hc.le le_rfl (by linarith)).2
    have r : c/(1/4-E) < c+t := by unfold t; linarith
    have u := (div_lt_iff₀ gap).mp r
    apply lt_sub_iff_add_lt.mp
    apply (div_lt_iff₀ (by linarith : 0 < c+t)).mpr
    nlinarith
  have at0 : 1 ≤ max (g c 0) (h c 0) := by
    simpa [div_self hc.ne'] using (ok c 0 hc.le le_rfl le_rfl).1
  have at3 : 1/4 ≤ max (g c (3*c)) (h c (3*c)) := by
    have r := (ok c (3*c) hc.le le_rfl (by linarith)).1
    rwa [show c/(c+3*c)=1/4 by field_simp; ring] at r
  have mid : max (g c c) (h c c) < 3/4 := by
    have r := (ok c c hc.le le_rfl hc.le).2
    rw [show c/(c+c)=1/2 by field_simp; ring] at r
    linarith
  have separate : ∀ f, Plane f → f c c < 3/4 → 1 ≤ f c 0 → 1/4 ≤ f c (3*c) → False := by
    rintro f ⟨a,b,d,e⟩ u v w
    simp only [e] at u v w
    linarith
  obtain ⟨mg,mh⟩ := max_lt_iff.mp mid
  have eg : 1 ≤ g c 0 ∨ 1/4 ≤ g c (3*c) := by
    by_contra! bad
    exact separate h hh mh ((le_max_iff.mp at0).resolve_left (not_le.mpr bad.1))
      ((le_max_iff.mp at3).resolve_left (not_le.mpr bad.2))
  have eh : 1 ≤ h c 0 ∨ 1/4 ≤ h c (3*c) := by
    by_contra! bad
    exact separate g hg mg ((le_max_iff.mp at0).resolve_right (not_le.mpr bad.1))
      ((le_max_iff.mp at3).resolve_right (not_le.mpr bad.2))
  obtain ⟨s,hs,gs⟩ := eventuallyNeg (slope_test hc hg eg ht (max_lt_iff.mp far).1)
  obtain ⟨r,_,hr⟩ := eventuallyNeg (slope_test hc hh eh ht (max_lt_iff.mp far).2)
  have hy : 0 ≤ max s r := le_trans hs (le_max_left _ _)
  have neg := max_lt_iff.mpr ⟨gs _ (le_max_left s r),hr _ (le_max_right s r)⟩
  exact (not_lt_of_ge ((div_nonneg hc.le (by linarith : 0 ≤ c+max s r)).trans
    (ok c _ hc.le le_rfl hy).1)) neg

end
end UniformMajorant

namespace UniformMajorant

theorem onePiece (c : ℝ) (hc : 0 < c) :
    (Plane (fun x _ => x/c) ∧ Bound c 1 (fun x _ => x/c)) ∧
    ∀ E g, Plane g → Bound c E g → 1 ≤ E := by
  constructor
  · refine ⟨⟨1/c,0,0,?_⟩,?_⟩
    · intros; ring
    intro x y hx hxc hy
    have hp : 0 < c+y := by positivity
    constructor
    · field_simp
      nlinarith
    · linarith [(div_le_iff₀ hc).mpr (show x ≤ 1*c by linarith),
        div_nonneg hx hp.le]
  rintro E g ⟨a,b,d,h⟩ ok
  by_contra! small
  let t := c/(1-E)
  have gap : 0 < 1-E := by linarith
  have ht : 0 < t := div_pos hc gap
  have base := (ok c 0 hc.le le_rfl le_rfl).1
  rw [add_zero, div_self hc.ne'] at base
  have far : g c t < 1 := by
    apply lt_of_le_of_lt (ok c t hc.le le_rfl ht.le).2
    apply lt_sub_iff_add_lt.mp
    apply (div_lt_iff₀ (by linarith : 0 < c+t)).mpr
    have := (div_lt_iff₀ gap).mp (show c/(1-E) < c+t from by change t < _; linarith)
    nlinarith
  rw [h] at far base
  have hb : b < 0 := by
    by_contra! hn
    nlinarith
  let s := max 0 ((a*c+d+1)/(-b))
  have hs : 0 ≤ s := le_max_left _ _
  have hneg := (div_le_iff₀ (neg_pos.mpr hb)).mp
    (show (a*c+d+1)/(-b) ≤ s from le_max_right _ _)
  have pos := (div_nonneg hc.le (by linarith : 0 ≤ c+s)).trans (ok c s hc.le le_rfl hs).1
  rw [h] at pos
  linarith

theorem twoPieces (c : ℝ) (hc : 0 < c) :
    (∃ g h, Plane g ∧ Plane h ∧ Bound c (1/4) (fun x y => max (g x y) (h x y))) ∧
    ∀ E g h, Plane g → Plane h → Bound c E (fun x y => max (g x y) (h x y)) → 1/4 ≤ E := by
  obtain ⟨g,h,hg,hh,e⟩ := pieces c hc
  refine ⟨⟨g,h,hg,hh,?_⟩,fun _ _ _ => lower hc⟩
  rw [← show best c = fun x y => max (g x y) (h x y) from funext fun x => funext (e x)]
  exact attains c hc

end UniformMajorant

/-
MO 115558. Optimal uniform error for every positive number of planes.
The first section includes the reduction from issue #183846.
In MO115558.All, err n uses n+1 planes and base is the unrestricted optimum.

The final section proves exactCoefficient. The index n counts planes.
For z near zero use knot(z) = p(1-z)^2/(1+2pz+z^2). At the limiting
error, factor and pzero show that z goes to qz on each inward step.
The left orbit starts at index one, the right orbit at index zero.
Their explicit formulas and boundaryLimit determine the leading constant.

Read original and shooting for the exact recurrence. Equal takes one
step at a time, starting from 0, with the terminal constraint (1-a)^2 = e.
uniqueNext certifies that no choice of a branch remains when e > base.
decreasing and above give the two strict inequalities.
asymptotic gives a positive leading coefficient. ratio and value give
the exact limiting quotient.

Proof outline for the rate:
* X i n and Y i n are knots indexed from opposite ends. As n increases,
  they have limits A i and B i on opposite sides of p. Both approach p
  as i grows, by the sharp ray bound J.
* Write d for the excess above base, m for a midpoint, g for a half-gap.
  localError bounds the difference of g² from K(m-p)²+d.
* The coordinate phi d x is log(sqrt(x²+c d)+x). The exact chord
  identity turns that quadratic estimate into a bound for a single
  increment of phi. The bound is proportional to the length of the gap.
* Summing over the middle block costs at most 2400 times its width.
  The outer coordinates have limits at each fixed cut. Thus the sequence
  log(delta n)-n log q is Cauchy. Exponentiating proves the asymptotic.
-/

noncomputable section
namespace MO115558
def P (s u v : ℝ) := (2*s-s^2)*u-s^2*v
def D (u v : ℝ) := 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v
def Cover {n : ℕ} (s : Fin n → ℝ) (e : ℝ) :=
  ∀ u v, D u v → ∃ i, u/(1+v) ≤ P (s i) u v + e

lemma minor (s u v : ℝ) (h : D u v) : P s u v ≤ u/(1+v) := by
  obtain ⟨hu,h1,hv⟩ := h
  rw [le_div_iff₀ (by positivity : 0 < 1+v)]
  unfold P
  linarith only [mul_nonneg hu (sq_nonneg (1-s*(1+v))),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg s)) (mul_nonneg hv (by linarith : 0 ≤ 1+v))]

def Feasible (n : ℕ) (e : ℝ) :=
  ∃ a b d : Fin n → ℝ, ∀ u v, D u v →
    (∀ i, a i*u+b i*v+d i ≤ u/(1+v)+e) ∧
    ∃ i, u/(1+v) ≤ a i*u+b i*v+d i

lemma domination (a b d : ℝ)
    (H : ∀ u v, D u v → a*u+b*v+d ≤ u/(1+v)) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, ∀ u v, D u v → a*u+b*v+d ≤ P s u v := by
  have hd : d ≤ 0 := by simpa using H 0 0 ⟨le_rfl,zero_le_one,le_rfl⟩
  have hb : b ≤ 0 := by
    by_contra! h
    have z := H 0 ((1-d)/b) ⟨le_rfl,zero_le_one,div_nonneg (by linarith) h.le⟩
    rw [mul_div_cancel₀ _ h.ne'] at z
    simp at z
    linarith
  let s := Real.sqrt (-b)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have sq : s^2 = -b := Real.sq_sqrt (by linarith)
  have aux (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (h1 : a+d ≤ 2*t-t^2) (h2 : b ≤ -t^2) :
      ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ u v, D u v → a*u+b*v+d ≤ P r u v := by
    refine ⟨t,ht,?_⟩
    rintro u v ⟨hu,hu',hv⟩
    unfold P
    nlinarith [mul_le_mul_of_nonneg_right h1 hu, mul_le_mul_of_nonneg_right h2 hv]
  rcases le_or_gt s 1 with h|h
  · apply aux s ⟨hs,h⟩ _ (by linarith)
    rcases hs.eq_or_lt with z|z
    · have bz : b = 0 := by nlinarith
      rw [← z]
      by_contra! hn
      have hp : 0 < a+d := by linarith
      have hv : 0 ≤ 1/(a+d) := by positivity
      have k := H 1 _ ⟨zero_le_one,le_rfl,hv⟩
      rw [bz,le_div_iff₀ (by positivity : 0 < 1+1/(a+d))] at k
      nlinarith [mul_div_cancel₀ (1:ℝ) hp.ne']
    · have hv : 0 ≤ (1-s)/s := div_nonneg (by linarith) z.le
      have k := H 1 _ ⟨zero_le_one,le_rfl,hv⟩
      rw [show b = -s^2 by linarith, show 1 / (1+(1-s)/s) = s by
        rw [div_eq_iff (by positivity : 1+(1-s)/s ≠ 0)]
        field_simp
        ring] at k
      field_simp at k
      apply le_of_mul_le_mul_right _ z
      nlinarith
  · apply aux 1 ⟨zero_le_one,le_rfl⟩ _ (by nlinarith)
    have k := H 1 0 ⟨zero_le_one,le_rfl,le_rfl⟩
    norm_num at k ⊢
    linarith

variable {n : ℕ} {e : ℝ}
theorem reduce : Feasible n e ↔ ∃ s : Fin n → ℝ, s ∈ Set.Icc 0 1 ∧ Cover s e := by
  constructor
  · rintro ⟨a,b,d,H⟩
    have k (i : Fin n) := domination (a i) (b i) (d i-e) (by
      intro u v h
      linarith [(H u v h).1 i])
    choose s hs hp using k
    refine ⟨s,⟨fun i => (hs i).1,fun i => (hs i).2⟩,?_⟩
    intro u v h
    obtain ⟨i,hi⟩ := (H u v h).2
    exact ⟨i,by linarith [hp i u v h]⟩
  · rintro ⟨s,_,H⟩
    refine ⟨fun i => 2*s i-s i^2,fun i => -(s i)^2,fun _ => e,?_⟩
    intro u v h
    constructor
    · intro i
      simpa [P,sub_eq_add_neg] using add_le_add_left (minor (s i) u v h) e
    · obtain ⟨i,hi⟩ := H u v h
      exact ⟨i, by simpa [P,sub_eq_add_neg] using hi⟩

theorem attained (hn : 0 < n) : ∃ e, IsLeast {x | Feasible n x} e := by
  let K : Set ((Fin n → ℝ) × ℝ) :=
    (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ {z | Cover z.1 z.2}
  have cl : IsClosed {z : (Fin n → ℝ) × ℝ | Cover z.1 z.2} := by
    simp only [Cover, Set.ofPred_forall, Set.ofPred_exists]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_iUnion_of_finite fun i => isClosed_le continuous_const ?_
    unfold P
    fun_prop
  have ck : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right cl
  have ne : K.Nonempty := by
    refine ⟨(0,1),⟨⟨le_rfl,fun _ => zero_le_one⟩,zero_le_one,le_rfl⟩,?_⟩
    rintro u v ⟨hu,h1,hv⟩
    refine ⟨⟨0,hn⟩,?_⟩
    simp [P]
    rw [div_le_iff₀ (by positivity : 0 < 1+v)]
    linarith
  obtain ⟨⟨s,x⟩,hx,hm⟩ := ck.exists_isMinOn ne continuous_snd.continuousOn
  refine ⟨x,reduce.mpr ⟨s,hx.1.1,hx.2⟩,?_⟩
  intro y hy
  obtain ⟨t,ht,hc⟩ := reduce.mp hy
  rcases le_total y 1 with h|h
  · obtain ⟨i,hi⟩ := hc 0 0 ⟨le_rfl,zero_le_one,le_rfl⟩
    simp [P] at hi
    exact hm (a := (t,y)) ⟨⟨ht,hi,h⟩,hc⟩
  · exact hx.1.2.2.trans h

def Adj (s : Fin n → ℝ) (a b : ℝ) :=
  (∃ i, s i = a) ∧ (∃ j, s j = b) ∧ a < b ∧ ∀ i, s i ≤ a ∨ b ≤ s i

def Tests (s : Fin n → ℝ) (e : ℝ) :=
  (∃ i, s i = 0) ∧ (∃ i, (1-s i)^2 ≤ e) ∧
  ∀ a b, Adj s a b → ∀ u w, D u w → (a+b)*(u+w) = 2*u →
    u/(1+w) ≤ P a u w + e

lemma cross {a b u w : ℝ} (h : (a+b)*(u+w) = 2*u) (t : ℝ) :
    P t u w = P a u w - (t-a)*(t-b)*(u+w) := by
  unfold P
  linarith only [congrArg (fun x : ℝ => (-(t-a))*x) h]

lemma necessary {s : Fin n → ℝ} (hs : s ∈ Set.Icc 0 1) (H : Cover s e) : Tests s e := by
  obtain ⟨j,hj⟩ := H 1 0 ⟨zero_le_one,le_rfl,le_rfl⟩
  norm_num [P] at hj
  refine ⟨?_,⟨j,by nlinarith⟩,?_⟩
  · by_contra! h
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ s ⟨j,Finset.mem_univ _⟩
    have hp : 0 < s i := lt_of_le_of_ne (hs.1 i) (Ne.symm (h i))
    have he : 0 ≤ e := by nlinarith [sq_nonneg (1-s j)]
    let v := (e+1)/(s i)^2
    have hv : 0 ≤ v := by unfold v; positivity
    obtain ⟨k,hk⟩ := H 0 v ⟨le_rfl,zero_le_one,hv⟩
    simp [P] at hk
    have hh : s i ^ 2 * v = e+1 := mul_div_cancel₀ _ (by positivity)
    have hi' := hi k (Finset.mem_univ _)
    nlinarith [mul_le_mul_of_nonneg_right (show s i^2 ≤ s k^2 by nlinarith) hv]
  · rintro a b ⟨_,_,hab,gap⟩ u w h hw
    obtain ⟨i,hi⟩ := H u w h
    rw [cross hw] at hi
    have hz : 0 ≤ (s i-a)*(s i-b) := by
      rcases gap i with g|g
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    linarith [mul_nonneg hz (add_nonneg h.1 h.2.2)]

lemma transfer {s u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (h : u/(1+w) ≤ P s u w + e)
    (k : 0 ≤ (w-v)*(s^2*(1+v)^2-u)) : u/(1+v) ≤ P s u v + e := by
  have aux : u/(1+v) - P s u v ≤ u/(1+w) - P s u w := by
    unfold P
    field_simp
    apply le_of_mul_le_mul_right _ (show 0 < 1+v by positivity)
    linarith only [mul_nonneg (by linarith : 0 ≤ 1+w) k,
      mul_nonneg hu (sq_nonneg (w-v))]
  linarith

theorem finiteTest {s : Fin n → ℝ} (hs : s ∈ Set.Icc 0 1) : Cover s e ↔ Tests s e := by
  refine ⟨necessary hs,?_⟩
  rintro ⟨⟨z,hz⟩,⟨l,hl⟩,sw⟩ u v h
  obtain ⟨hu,h1,hv⟩ := h
  let A := Finset.univ.filter (fun i => s i^2*(1+v)^2 ≤ u)
  have hz' : z ∈ A := by simp [A,hz,hu]
  obtain ⟨i,hi,imax⟩ := Finset.exists_max_image A s ⟨z,hz'⟩
  have hi' := (Finset.mem_filter.mp hi).2
  let B := Finset.univ.filter (fun j => s i < s j)
  by_cases hb : B.Nonempty
  · obtain ⟨j,hj,jmin⟩ := Finset.exists_min_image B s hb
    have hij := (Finset.mem_filter.mp hj).2
    have hj' : u ≤ s j^2*(1+v)^2 := by
      by_contra! hh
      exact hij.not_ge (imax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.le⟩))
    have ad : Adj s (s i) (s j) := by
      refine ⟨⟨i,rfl⟩,⟨j,rfl⟩,hij,fun k => ?_⟩
      exact or_iff_not_imp_left.mpr fun h => jmin k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩)
    have h0 : 0 ≤ s i := hs.1 i
    have h2 : s j ≤ 1 := hs.2 j
    have hp : 0 < s i+s j := by linarith
    let w := (2-(s i+s j))*u/(s i+s j)
    have hw : 0 ≤ w := div_nonneg (mul_nonneg (by linarith) hu) hp.le
    have eq : (s i+s j)*(u+w) = 2*u := by
      unfold w
      field_simp
      ring
    have g := sw _ _ ad u w ⟨hu,h1,hw⟩ eq
    rcases le_total w v with h|h
    · exact ⟨i,transfer hv hw hu g (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr h) (sub_nonpos.mpr hi'))⟩
    · rw [show P (s i) u w = P (s j) u w by simp [cross eq (s j)]] at g
      exact ⟨j,transfer hv hw hu g (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hj'))⟩
  · have hli : s l ≤ s i := le_of_not_gt fun ht =>
      hb ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
    have h2 : s i ≤ 1 := hs.2 i
    have he : (1-s i)^2 ≤ e := by nlinarith
    refine ⟨i,transfer hv le_rfl hu ?_ (mul_nonneg_of_nonpos_of_nonpos
      (by linarith) (sub_nonpos.mpr hi'))⟩
    simp [P]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (1-s i))]

def C (d h : ℝ) : ℝ :=
  if h*(1+d)^2 ≤ 1 then 1/(1+d)-h else (1-Real.sqrt h)^2/d

lemma sharp {d h : ℝ} (hd : 0 < d) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    C d h ≤ e ↔ ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u/(1+d*u)-h*u ≤ e := by
  unfold C
  split
  next k =>
    constructor
    · intro he u hu hu1
      apply le_trans _ he
      field_simp
      have m : h*(1+d)*(1+d*u) ≤ 1 := by
        apply le_trans _ k
        nlinarith [mul_nonneg (mul_nonneg hh (by linarith : 0 ≤ 1+d))
          (mul_nonneg hd.le (sub_nonneg.mpr hu1))]
      linarith only [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr m)]
    · intro H
      simpa using H 1 zero_le_one le_rfl
  next k =>
    let r := Real.sqrt h
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have sq : r^2 = h := Real.sq_sqrt hh
    have hr1 : r ≤ 1 := by nlinarith
    have m : 1 < r*(1+d) := by
      have q : 1 < (r*(1+d))^2 := by rw [mul_pow,sq]; exact lt_of_not_ge k
      nlinarith [mul_nonneg hr hd.le]
    have hp : 0 < r := by nlinarith
    change (1-r)^2/d ≤ e ↔ _
    constructor
    · intro he u hu _
      apply le_trans _ he
      rw [← sq]
      field_simp
      linarith only [sq_nonneg (1-r*(1+d*u))]
    · intro H
      have t := H ((1-r)/(r*d)) (div_nonneg (by linarith) (by positivity))
        ((div_le_iff₀ (by positivity : 0 < r*d)).mpr (by linarith))
      apply le_trans _ t
      rw [← sq]
      have eq : 1+d*((1-r)/(r*d)) = 1/r := by field_simp; ring
      rw [eq]
      field_simp
      nlinarith

def cost (a b : ℝ) := C ((2-(a+b))/(a+b)) (2*a*b/(a+b))
def Rule (s : Fin n → ℝ) (e : ℝ) :=
  (∃ i, s i = 0) ∧ (∃ i, (1-s i)^2 ≤ e) ∧
    ∀ a b, Adj s a b → cost a b ≤ e

lemma pair {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    cost a b ≤ e ↔ ∀ u w, D u w → (a+b)*(u+w) = 2*u →
      u/(1+w) ≤ P a u w + e := by
  have hp : 0 < a+b := by linarith
  let d := (2-(a+b))/(a+b)
  let h := 2*a*b/(a+b)
  have hd : 0 < d := div_pos (by linarith) hp
  have hh : 0 ≤ h := by have : 0 ≤ b := by linarith
                        unfold h
                        positivity
  have hh1 : h ≤ 1 := (div_le_iff₀ hp).mpr (by nlinarith)
  have eq (u : ℝ) : P a u (d*u) = h*u := by
    unfold P d h
    field_simp
    ring
  change C d h ≤ e ↔ _
  rw [sharp hd hh hh1]
  constructor
  · rintro H u w ⟨hu,h1,_⟩ hw
    have ew : w = d*u := by
      unfold d
      field_simp
      linarith
    rw [ew,eq]
    linarith [H u hu h1]
  · intro H u hu h1
    have hw : (a+b)*(u+d*u) = 2*u := by unfold d; field_simp; ring
    have k := H u _ ⟨hu,h1,mul_nonneg hd.le hu⟩ hw
    rw [eq] at k
    linarith

theorem formula : Feasible n e ↔ ∃ s : Fin n → ℝ, s ∈ Set.Icc 0 1 ∧ Rule s e := by
  rw [reduce]
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  rw [finiteTest hs]
  unfold Tests Rule
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun ad => ?_
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,h,_⟩ := ad
  exact (pair (hs.1 i) h (hs.2 j)).symm

def three : Fin 3 → ℝ := fun i => if i.val = 0 then 0 else if i.val = 1 then 1/4 else 5/8

theorem example3 : Cover three (9/64) ∧ ∀ e, Cover three e → 9/64 ≤ e := by
  have hs : three ∈ Set.Icc 0 1 := by
    constructor <;> intro i <;> fin_cases i <;> norm_num [three]
  have h01 : cost 0 (1/4) ≤ 9/64 := by norm_num [cost,C]
  have h12 : cost (1/4) (5/8) ≤ 9/64 := by
    unfold cost
    rw [show (2-((1:ℝ)/4+5/8))/(1/4+5/8) = 9/7 by norm_num,
      show 2*((1:ℝ)/4)*(5/8)/(1/4+5/8) = 5/14 by norm_num]
    unfold C
    rw [if_neg (by norm_num)]
    have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5/14 by norm_num)
    have hp := Real.sqrt_nonneg ((5:ℝ)/14)
    have lo : 7/12 ≤ Real.sqrt (5/14) := by nlinarith
    nlinarith
  constructor
  · apply (finiteTest hs).mpr
    refine ⟨⟨0,by norm_num [three]⟩,⟨2,by norm_num [three]⟩,?_⟩
    rintro a b ⟨⟨i,rfl⟩,⟨j,rfl⟩,h,g⟩
    apply (pair (hs.1 i) h (hs.2 j)).mp
    specialize g 1
    fin_cases i <;> fin_cases j <;> norm_num [three] at h <;> norm_num [three] at g <;> norm_num [three] <;> assumption
  · intro e H
    obtain ⟨i,hi⟩ := (necessary hs H).2.1
    fin_cases i <;> norm_num [three] at hi <;> linarith

/- Convexity restricted to the normalized strip. -/
def Conv (g : ℝ → ℝ → ℝ) :=
  ∀ u v x y t : ℝ, D u v → D x y → 0 ≤ t → t ≤ 1 →
    g (t*u+(1-t)*x) (t*v+(1-t)*y) ≤ t*g u v+(1-t)*g x y

def Free (e : ℝ) :=
  ∃ g, Conv g ∧ ∀ u v, D u v → u/(1+v) ≤ g u v ∧ g u v ≤ u/(1+v)+e

def F (u v : ℝ) := u^2/(u+v)

lemma support (u v s : ℝ) (h : D u v) : P s u v ≤ F u v := by
  obtain ⟨hu,hu1,hv⟩ := h
  unfold F P
  rcases (add_nonneg hu hv).eq_or_lt with k|k
  · simp [show u = 0 by linarith,show v = 0 by linarith]
  · rw [le_div_iff₀ k]
    linarith only [sq_nonneg (u-s*(u+v))]

lemma contact (u v : ℝ) : F u v = P (u/(u+v)) u v := by
  unfold F P
  by_cases h : u+v = 0
  · simp [h]
  · field_simp
    ring

def r := (Real.sqrt 5 - 1)/2
lemma gold : 1/2 < r ∧ r < 1 ∧ r^2+r = 1 := by
  unfold r
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

lemma peak (t : ℝ) (ht : 0 ≤ t) : t^2*(1-t)/(1+t) ≤ r^5 := by
  obtain ⟨hr,_,eq⟩ := gold
  rw [div_le_iff₀ (by positivity : 0 < 1+t)]
  have p : r^5 = 5*r-3 := by linarith only [congrArg (fun x : ℝ => ((r^3-r^2+2*r-3))*x) eq]
  rw [p]
  have m := mul_nonneg (sq_nonneg (t-r)) (show 0 ≤ t+2*r-1 by linarith)
  have z : (t-r)^2*(t+2*r-1) = (5*r-3)*(1+t)-t^2*(1-t) := by
    linarith only [congrArg (fun x : ℝ => ((2*r-3-3*t))*x) eq]
  linarith

lemma freeUpper : Free (r^5) := by
  refine ⟨fun u v => F u v+r^5,?_,?_⟩
  · intro u v x y t h k ht ht'
    dsimp
    rw [contact (t*u+(1-t)*x)]
    generalize (t*u+(1-t)*x)/(t*u+(1-t)*x+(t*v+(1-t)*y)) = a
    have m := mul_le_mul_of_nonneg_left (support u v a h) ht
    have l := mul_le_mul_of_nonneg_left (support x y a k) (sub_nonneg.mpr ht')
    unfold P at *
    linarith
  · intro u v h
    refine ⟨?_,add_le_add_left (by rw [contact]; exact minor _ _ _ h) _⟩
    obtain ⟨hu,hu1,hv⟩ := h
    let t := Real.sqrt u
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have sq : t^2 = u := Real.sq_sqrt hu
    rw [← sq]
    apply le_trans _ (add_le_add_right (peak t ht) (F (t^2) v))
    unfold F
    rcases ht.eq_or_lt with z|z
    · simp [← z]
    · field_simp
      linarith only [mul_nonneg (show 0 ≤ 1-t by nlinarith) (sq_nonneg (v-t))]

theorem unrestricted : IsLeast {x | Free x} (r^5) := by
  refine ⟨freeUpper,?_⟩
  rintro e ⟨g,c,h⟩
  obtain ⟨hr,hr1,eq⟩ := gold
  have hp : 0 < r := by linarith
  have h0 : D 0 0 := ⟨le_rfl,zero_le_one,le_rfl⟩
  have h1 : D 1 (1/r) := ⟨zero_le_one,le_rfl,by positivity⟩
  have ht : r^2 ≤ 1 := by linarith
  have k := c _ _ _ _ (r^2) h1 h0 (sq_nonneg _) ht
  rw [show r^2*1+(1-r^2)*0 = r^2 by ring,
      show r^2*(1/r)+(1-r^2)*0 = r by field_simp; ring] at k
  have a := (h _ _ ⟨sq_nonneg r,ht,hp.le⟩).1
  have b := mul_le_mul_of_nonneg_left (h _ _ h1).2 (sq_nonneg r)
  have d := mul_le_mul_of_nonneg_left (h _ _ h0).2 (sub_nonneg.mpr ht)
  have p : 1/(1+1/r) = r^2 := by
    rw [div_eq_iff (by positivity : 1+1/r ≠ 0)]
    field_simp
    nlinarith
  have q : r^2/(1+r) = r^3 := by
    rw [div_eq_iff (by positivity : 1+r ≠ 0)]
    linarith only [congrArg (fun x : ℝ => (-r^2)*x) eq]
  rw [p] at b
  rw [q] at a
  norm_num at d
  have f : r^3-r^4 = r^5 := by linarith only [congrArg (fun x : ℝ => (-r^3)*x) eq]
  linarith


/-- Original strip with arbitrary positive c. The two clauses express
the upper and lower inequalities for the maximum of n affine functions. -/
def Original (c : ℝ) (n : ℕ) (e : ℝ) :=
  ∃ a b d : Fin n → ℝ, ∀ x y : ℝ, 0 ≤ x → x ≤ c → 0 ≤ y →
    (∀ i, a i*x+b i*y+d i ≤ x/(c+y)+e) ∧
    ∃ i, x/(c+y) ≤ a i*x+b i*y+d i

lemma scale {c : ℝ} (hc : 0 < c) : Original c n e ↔ Feasible n e := by
  constructor
  · rintro ⟨a,b,d,H⟩
    refine ⟨fun i => a i*c,fun i => b i*c,d,?_⟩
    rintro u v ⟨hu,h1,hv⟩
    have k := H (c*u) (c*v) (mul_nonneg hc.le hu) (by nlinarith) (mul_nonneg hc.le hv)
    rw [show c*u/(c+c*v) = u/(1+v) by
      rw [show c+c*v = c*(1+v) by ring,mul_div_mul_left _ _ hc.ne']] at k
    simpa only [mul_assoc] using k
  · rintro ⟨a,b,d,H⟩
    refine ⟨fun i => a i/c,fun i => b i/c,d,?_⟩
    intro x y hx h1 hy
    have k := H (x/c) (y/c) ⟨div_nonneg hx hc.le,(div_le_iff₀ hc).mpr (by linarith),
      div_nonneg hy hc.le⟩
    rw [show x/c/(1+y/c) = x/(c+y) by field_simp] at k
    simpa only [div_mul_eq_mul_div,← mul_div_assoc] using k

theorem optimum {c : ℝ} (hc : 0 < c) (hn : 0 < n) :
    ∃ e, IsLeast {x | Original c n x} e ∧
      ∃ s : Fin n → ℝ, s ∈ Set.Icc 0 1 ∧ Rule s e := by
  obtain ⟨e,h⟩ := attained hn
  exact ⟨e,by simpa only [scale hc] using h,formula.mp h.1⟩
end MO115558
end

open Filter Topology
noncomputable section
namespace MO115558.All
variable {n : ℕ} {a b e : ℝ}

/-- Remaining budget counts additional knots after a. -/
inductive Reach (e : ℝ) : ℕ → ℝ → Prop
| stop (n : ℕ) {a : ℝ} (endpt : (1-a)^2 ≤ e) : Reach e n a
| step {n : ℕ} {a b : ℝ} (lt : a < b) (le : b ≤ 1) (fee : cost a b ≤ e)
    (tail : Reach e n b) : Reach e (n+1) a

lemma weaken (h : Reach e n a) {d : ℝ} (hd : e ≤ d) : Reach d n a := by
  induction h with
  | stop k h => exact .stop k (h.trans hd)
  | step l u f _ ih => exact .step l u (f.trans hd) ih

lemma extract {s : Fin n → ℝ} (hs : s ∈ Set.Icc 0 1) (R : Rule s e)
    (i : Fin n) (k : ℕ)
    (size : (Finset.univ.filter (fun j => s i < s j)).card ≤ k) : Reach e k (s i) := by
  induction k generalizing i with
  | _ =>
    let B := Finset.univ.filter (fun j => s i < s j)
    by_cases h : B.Nonempty
    · obtain ⟨j,hj,minj⟩ := Finset.exists_min_image B s h
      have ij := (Finset.mem_filter.mp hj).2
      have adj : Adj s (s i) (s j) := by
        refine ⟨⟨i,rfl⟩,⟨j,rfl⟩,ij,fun l => ?_⟩
        exact or_iff_not_imp_left.mpr fun g => minj l
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge g⟩)
      have lt : (Finset.univ.filter (fun l => s j < s l)).card < B.card := by
        apply Finset.card_lt_card
        refine ⟨fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij.trans
          (Finset.mem_filter.mp hl).2⟩,fun g => ?_⟩
        exact (lt_irrefl (s j)) (Finset.mem_filter.mp (g hj)).2
      have t := lt.trans_le size
      first | exact False.elim (Nat.not_lt_zero _ t) |
        exact .step ij (hs.2 j) (R.2.2 _ _ adj) (by apply_assumption; exact Nat.le_of_lt_succ t)
    · obtain ⟨l,hl⟩ := R.2.1
      have hi : s l ≤ s i := le_of_not_gt fun ht =>
        h ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
      have hu : s i ≤ 1 := hs.2 i
      exact .stop _ (by nlinarith)

lemma build (h : Reach e n a) (ha : 0 ≤ a) (ua : a ≤ 1) :
    ∃ s : Fin (n+1) → ℝ, (∀ i, a ≤ s i ∧ s i ≤ 1) ∧ (∃ i, s i = a) ∧
    (∃ i, (1-s i)^2 ≤ e) ∧ ∀ x y, Adj s x y → cost x y ≤ e := by
  induction h with
  | @stop k x h =>
    refine ⟨fun _ => x,fun _ => ⟨le_rfl,ua⟩,⟨0,rfl⟩,⟨0,h⟩,?_⟩
    rintro u v ⟨⟨i,rfl⟩,⟨j,rfl⟩,lt,_⟩
    exact False.elim (lt_irrefl _ lt)
  | @step k x y lt le fee _ ih =>
    obtain ⟨s,hs,⟨i,hi⟩,⟨j,hj⟩,g⟩ := ih (ha.trans lt.le) le
    let t : Fin (k+2) → ℝ := Fin.cons x s
    have ts (l : Fin (k+1)) : t l.succ = s l := by simp [t]
    have casesT (z : ℝ) (hz : ∃ l, t l = z) : z = x ∨ ∃ l, s l = z := by
      obtain ⟨l,rfl⟩ := hz
      refine Fin.cases (Or.inl rfl) (fun m => Or.inr ⟨m,(ts m).symm⟩) l
    refine ⟨t,?_,⟨0,rfl⟩,⟨j.succ,by rwa [ts]⟩,?_⟩
    · intro l
      refine Fin.cases ⟨le_rfl,ua⟩ (fun m => ?_) l
      rw [ts]
      exact ⟨lt.le.trans (hs m).1,(hs m).2⟩
    · rintro u v ⟨hu,hv,uv,gap⟩
      rcases casesT v hv with rfl|⟨m,rfl⟩
      · rcases casesT u hu with rfl|⟨l,rfl⟩
        · exact False.elim (lt_irrefl _ uv)
        · exact False.elim (uv.not_ge (lt.le.trans (hs l).1))
      rcases casesT u hu with rfl|hu'
      · have q := gap i.succ
        rw [ts,hi] at q
        rwa [le_antisymm (q.resolve_left lt.not_ge) (hs m).1]
      · exact g _ _ ⟨hu',⟨m,rfl⟩,uv,fun l => by simpa only [ts] using gap l.succ⟩

theorem recurrence : Feasible (n+1) e ↔ Reach e n 0 := by
  rw [formula]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨i,hi⟩ := h.1
    rw [← hi]
    apply extract hs h
    apply Nat.le_of_lt_succ
    have lt : (Finset.univ.filter (fun j => s i < s j)).card < (Finset.univ : Finset (Fin (n+1))).card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _,fun g =>
        lt_irrefl _ (Finset.mem_filter.mp (g (Finset.mem_univ i))).2⟩
    simpa using lt
  · intro h
    obtain ⟨s,hs,g⟩ := build h le_rfl zero_le_one
    exact ⟨s,⟨fun i => (hs i).1,fun i => (hs i).2⟩,g⟩

lemma strictFloor (H : Feasible n e) : r^5 < e := by
  obtain ⟨s,_,h⟩ := reduce.mp H
  obtain ⟨hr,hr1,eq⟩ := gold
  have hp : 0 < r := by linarith
  have ident (v : ℝ) :
      r^2-(P (r^2) (r^2) v+r^5)*(1+v) = r^4*(v-r)^2 := by
    unfold P
    linarith only [congrArg (fun x : ℝ => (r^4*v-r^3-r^2)*x) eq]
  have ev : ∀ᶠ v in 𝓝[>] r, ∀ i, (P (s i) (r^2) v+r^5)*(1+v) < r^2 := by
    apply eventually_all.mpr
    intro i
    by_cases k : s i = r^2
    · filter_upwards [self_mem_nhdsWithin] with v hv
      change r < v at hv
      rw [k]
      linarith only [ident v,mul_pos (by positivity : 0 < r^4) (sq_pos_of_pos (sub_pos.mpr hv))]
    · have gap : P (s i) (r^2) r < P (r^2) (r^2) r := by
        unfold P
        linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr k),
          congrArg (fun x : ℝ => ((s i)^2-r^4)*x) eq]
      have g : Continuous (fun v => (P (s i) (r^2) v+r^5)*(1+v)) := by unfold P; fun_prop
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply g.continuousAt.eventually_lt continuousAt_const
      have z := ident r
      rw [sub_self] at z
      linarith [mul_lt_mul_of_pos_right gap (by positivity : 0 < 1+r)]
  obtain ⟨v,hv,h'⟩ := (Filter.Eventually.and (show ∀ᶠ v in 𝓝[>] r, r < v from self_mem_nhdsWithin) ev).exists
  have hv0 := hp.trans hv
  obtain ⟨i,hi⟩ := h (r^2) v ⟨sq_nonneg _,by nlinarith,hv0.le⟩
  rw [div_le_iff₀ (by positivity : 0 < 1+v)] at hi
  exact lt_of_mul_lt_mul_right (by linarith only [hi,h' i] : r^5*(1+v) < e*(1+v)) (by positivity)

lemma envelope (u v : ℝ) (h : D u v) : u/(1+v) ≤ F u v + r^5 := by
    obtain ⟨hu,hu1,hv⟩ := h
    let t := Real.sqrt u
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have sq : t^2 = u := Real.sq_sqrt hu
    rw [← sq]
    apply le_trans _ (add_le_add_right (peak t ht) (F (t^2) v))
    unfold F
    rcases ht.eq_or_lt with z|z
    · simp [← z]
    · field_simp
      linarith only [mul_nonneg (show 0 ≤ 1-t by nlinarith) (sq_nonneg (v-t))]

lemma strictTransfer {s u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : 0 < u)
    (ne : w ≠ v) (h : u/(1+w) ≤ P s u w + e)
    (k : 0 ≤ (w-v)*(s^2*(1+v)^2-u)) : u/(1+v) < P s u v + e := by
  have aux : u/(1+v) - P s u v < u/(1+w) - P s u w := by
    unfold P
    field_simp
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+v by positivity)
    linarith only [mul_nonneg (by linarith : 0 ≤ 1+w) k,
      mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  linarith

lemma inner {x u v : ℝ} (ha : 0 ≤ a) (ax : a < x) (xb : x < b) (hb : b ≤ 1)
    (he : r^5 ≤ e) (fee : cost a b ≤ e) (h : D u v) (eq : (x+b)*(u+v) = 2*u) :
    u/(1+v) < P x u v + e := by
  obtain ⟨hu,h1,hv⟩ := h
  have pb : 0 < b := by linarith
  have px : 0 < x := by linarith
  have rp : 0 < r := by linarith [gold.1]
  have ep : 0 < e := lt_of_lt_of_le (by positivity) he
  rw [show P x u v = P b u v by simp [cross eq b]]
  rcases hu.eq_or_lt with z|hu'
  · have vz : v = 0 := by nlinarith
    simpa [← z,vz,P] using ep
  rcases le_total u (b^2*(1+v)^2) with d|d
  · let w := (2-(a+b))*u/(a+b)
    have hw : (a+b)*(u+w) = 2*u := by unfold w; field_simp; ring
    have vw : v < w := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ a+b by positivity)
      linarith only [hw,eq,mul_pos (sub_pos.mpr ax) (show 0 < u+v by positivity)]
    have g := (pair ha (ax.trans xb) hb).mp fee u w ⟨hu,h1,hv.trans vw.le⟩ hw
    rw [show P a u w = P b u w by simp [cross hw b]] at g
    exact strictTransfer hv (hv.trans vw.le) hu' vw.ne' g
      (mul_nonneg (sub_nonneg.mpr vw.le) (sub_nonneg.mpr d))
  · let w := (1-b)*u/b
    have hw : 0 ≤ w := div_nonneg (mul_nonneg (sub_nonneg.mpr hb) hu) pb.le
    have bw : b*(u+w) = u := by unfold w; field_simp; ring
    have wv : w < v := by
      apply lt_of_mul_lt_mul_left _ pb.le
      linarith only [eq,bw,mul_pos (sub_pos.mpr xb) (show 0 < u+v by positivity)]
    have g := envelope u w ⟨hu,h1,hw⟩
    rw [contact,show u/(u+w) = b from (div_eq_iff (by positivity : u+w ≠ 0)).mpr bw.symm] at g
    exact strictTransfer hv hw hu' wv.ne (by linarith)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr wv.le) (sub_nonpos.mpr d))

def Margin (x b e u : ℝ) :=
  (2*x*b*u+e*(x+b))*(x+b+(2-(x+b))*u)-u*(x+b)^2

lemma margin {x u v : ℝ} (hx : 0 ≤ x) (xb : x < b) (h : D u v)
    (eq : (x+b)*(u+v) = 2*u) :
    0 < Margin x b e u ↔ u/(1+v) < P x u v + e := by
  have hv := h.2.2
  have hp : 0 < x+b := by linarith
  rw [div_lt_iff₀ (by positivity : 0 < 1+v)]
  have l : (x+b)*(1+v) = x+b+(2-(x+b))*u := by linarith
  have p : (x+b)*P x u v = 2*x*b*u := by
    unfold P
    linarith only [congrArg (fun z : ℝ => x^2*z) eq]
  unfold Margin
  rw [← l,show 2*x*b*u = (x+b)*P x u v from p.symm]
  constructor
  · intro k
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (x+b))
    linarith only [k]
  · intro k
    linarith only [mul_lt_mul_of_pos_left k (show 0 < (x+b)^2 by positivity)]

lemma nearby {x : ℝ} (hx : 0 ≤ x) (xb : x < b) (hb : b ≤ 1)
    (good : ∀ u v, D u v → (x+b)*(u+v) = 2*u → u/(1+v) < P x u v + e) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,b), 0 ≤ p.1 → p.1 < p.2 → p.2 ≤ 1 → cost p.1 p.2 < e := by
  let S : Set (((ℝ × ℝ) × ℝ) × ℝ) := {p | 0 < Margin p.1.1.1 p.1.1.2 p.1.2 p.2}
  have op : IsOpen S := by
    apply isOpen_lt continuous_const
    unfold Margin
    fun_prop
  have ss : ({((x,b),e)} : Set ((ℝ × ℝ) × ℝ)) ×ˢ Set.Icc (0:ℝ) 1 ⊆ S := by
    rintro ⟨⟨⟨l,y⟩,d⟩,u⟩ ⟨h,hu,h1⟩
    change ((l,y),d) = ((x,b),e) at h
    obtain ⟨k,rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    let v := (2-(l+y))*u/(l+y)
    have hp : 0 < l+y := by linarith
    have hv : 0 ≤ v := div_nonneg (mul_nonneg (by linarith) hu) hp.le
    have eq : (l+y)*(u+v) = 2*u := by unfold v; field_simp; ring
    exact (margin hx xb ⟨hu,h1,hv⟩ eq).mpr (good _ _ ⟨hu,h1,hv⟩ eq)
  obtain ⟨U,V,ou,_,su,sv,g⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op ss
  have ub : ((x,b),e) ∈ U := su (Set.mem_singleton _)
  have c : Continuous (fun d : ℝ => ((x,b),d)) := by fun_prop
  have ev : ∀ᶠ d in 𝓝[<] e, ((x,b),d) ∈ U :=
    mem_nhdsWithin_of_mem_nhds ((ou.preimage c).mem_nhds ub)
  obtain ⟨d,hd,du⟩ := ((show ∀ᶠ d in 𝓝[<] e, d < e from self_mem_nhdsWithin).and ev).exists
  have cy : Continuous (fun y : ℝ × ℝ => (y,d)) := by fun_prop
  filter_upwards [(ou.preimage cy).mem_nhds du] with y hy
  intro hy0 xy h1
  apply lt_of_le_of_lt _ hd
  apply (pair hy0 xy h1).mpr
  intro u w h eq
  exact ((margin hy0 xy h eq).mp (g (show ((y,d),u) ∈ U ×ˢ V from ⟨hy,sv ⟨h.1,h.2.1⟩⟩))).le

lemma slack {x : ℝ} (ha : 0 ≤ a) (ax : a < x) (xb : x < b) (hb : b ≤ 1)
    (he : r^5 ≤ e) (fee : cost a b ≤ e) :
    ∀ᶠ y in 𝓝 b, y ≤ 1 → cost x y < e := by
  have hx := ha.trans ax.le
  have t := nearby hx xb hb (fun _ _ => inner ha ax xb hb he fee)
  have c : Continuous (fun y : ℝ => (x,y)) := by fun_prop
  filter_upwards [(c.tendsto b).eventually t,Ioi_mem_nhds xb] with y h hy
  exact h hx hy

lemma shift (he : r^5 < e) (h : Reach e n a) (ha : 0 ≤ a) :
    ∀ᶠ x in 𝓝[>] a, x ≤ 1 → ∃ d < e, Reach d n x := by
  induction h with
  | @stop k a last =>
    filter_upwards [self_mem_nhdsWithin] with x ax hx
    change a < x at ax
    exact ⟨(1-x)^2,by nlinarith [mul_pos (sub_pos.mpr ax) (show 0 < 2-x-a by linarith)],
      .stop k le_rfl⟩
  | @step k a b ab hb fee tail ih =>
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ab)] with x ax xb _
    change a < x at ax
    change x < b at xb
    have ev := slack ha ax xb hb he.le fee
    rcases hb.eq_or_lt with z|z
    · have ep : 0 < e := lt_trans (by have : 0 < r := by linarith [gold.1]
                                      positivity) he
      exact ⟨max (cost x b) 0,max_lt_iff.mpr ⟨ev.self_of_nhds hb,ep⟩,
        .step xb hb (le_max_left _ _) (.stop k (by simp [z]))⟩
    · have ev' : ∀ᶠ y in 𝓝[>] b, x < y ∧ y < 1 ∧ (y ≤ 1 → cost x y < e) :=
        ((show ∀ᶠ y in 𝓝 b, x < y from Ioi_mem_nhds xb).and
          ((show ∀ᶠ y in 𝓝 b, y < 1 from Iio_mem_nhds z).and ev)).filter_mono nhdsWithin_le_nhds
      obtain ⟨y,⟨xy,y1,f⟩,t⟩ := (ev'.and (ih (ha.trans ab.le))).exists
      obtain ⟨d,hd,rd⟩ := t y1.le
      exact ⟨max (cost x y) d,max_lt_iff.mpr ⟨f y1.le,hd⟩,
        .step xy y1.le (le_max_left _ _) (weaken rd (le_max_right _ _))⟩

lemma improve (h : Feasible (n+1) e) : ∃ d < e, Feasible (n+2) d := by
  have he := strictFloor h
  have rp : 0 < r := by linarith [gold.1]
  have ep : 0 < e := lt_trans (by positivity) he
  have ev := shift he (recurrence.mp h) le_rfl
  have t : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < 1 ∧ x < e :=
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      (((show ∀ᶠ x in 𝓝 (0:ℝ), x < 1 from Iio_mem_nhds zero_lt_one).and
        (show ∀ᶠ x in 𝓝 (0:ℝ), x < e from Iio_mem_nhds ep)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,⟨hx,h1,xe⟩,f⟩ := (t.and ev).exists
  obtain ⟨d,hd,rd⟩ := f h1.le
  have c : cost 0 x = x/2 := by
    unfold cost C
    rw [if_pos (by simp)]
    simp
    field_simp
    ring
  exact ⟨max (x/2) d,max_lt_iff.mpr ⟨by linarith,hd⟩,
    recurrence.mpr (.step hx h1.le (c.le.trans (le_max_left _ _)) (weaken rd (le_max_right _ _)))⟩

/-- err k is E_(k+1). -/
def err (k : ℕ) := Classical.choose (attained (Nat.succ_pos k))
theorem least (k : ℕ) : IsLeast {e | Feasible (k+1) e} (err k) :=
  Classical.choose_spec (attained (Nat.succ_pos k))

theorem original {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IsLeast {e | Original c (k+1) e} (err k) := by
  simpa only [scale hc] using least k

theorem decision : err n ≤ e ↔ Reach e n 0 := by
  refine ⟨fun h => weaken (recurrence.mp (least n).1) h,fun h => ?_⟩
  exact (least n).2 (recurrence.mpr h)

theorem rec_zero : Reach e 0 a ↔ (1-a)^2 ≤ e := by
  constructor
  · intro h; cases h with | stop _ k => exact k
  · exact Reach.stop _

theorem rec_succ : Reach e (n+1) a ↔ (1-a)^2 ≤ e ∨
    ∃ b, a < b ∧ b ≤ 1 ∧ cost a b ≤ e ∧ Reach e n b := by
  constructor
  · intro h
    cases h with
    | stop _ k => exact Or.inl k
    | step l u f t => exact Or.inr ⟨_,l,u,f,t⟩
  · rintro (h|⟨_,l,u,f,t⟩)
    · exact .stop _ h
    · exact .step l u f t

theorem above (k : ℕ) : r^5 < err k := strictFloor (least k).1

theorem decreasing : StrictAnti err := by
  apply strictAnti_nat_of_succ_lt
  intro k
  obtain ⟨d,hd,f⟩ := improve (least k).1
  exact lt_of_le_of_lt ((least (k+1)).2 f) hd

lemma meshCost (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) :
    cost a b ≤ r^5 + (b-a)/2 := by
  apply (pair ha ab hb).mpr
  intro u v h eq
  have g := envelope u v h
  have hp : 0 < a+b := by linarith
  obtain ⟨hu,h1,hv⟩ := h
  rcases (add_nonneg hu hv).eq_or_lt with z|z
  · have uz : u = 0 := by linarith
    have vz : v = 0 := by linarith
    simp [uz,vz,F,P] at g ⊢
    linarith
  rw [contact,show u/(u+v) = (a+b)/2 from (div_eq_iff z.ne').mpr (by linarith),cross eq] at g
  have w : (b-a)*(u+v) ≤ 2 := by nlinarith
  linarith only [g,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ab.le)]

lemma grid {d : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (ua : a ≤ 1) (h : 1-a ≤ n*d) :
    Reach (r^5+d/2) n a := by
  have rp : 0 < r := by linarith [gold.1]
  induction n generalizing a with
  | zero =>
    simp at h
    exact .stop _ (by rw [show a = 1 by linarith]; simp; positivity)
  | succ n ih =>
    rw [Nat.cast_succ] at h
    rcases ua.eq_or_lt with z|lt
    · exact .stop _ (by rw [z]; simp; positivity)
    let b := min 1 (a+d)
    have ab : a < b := lt_min lt (by linarith)
    have ub : b ≤ 1 := min_le_left _ _
    refine .step ab ub (le_trans (meshCost ha ab ub) ?_) (ih (ha.trans ab.le) ub ?_)
    · have : b ≤ a+d := min_le_right _ _
      linarith
    · unfold b
      rcases le_total 1 (a+d) with l|l
      · rw [min_eq_left l]; simp; positivity
      rw [min_eq_right l]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le]

theorem upper (k : ℕ) : err (k+1) ≤ r^5 + (1/((k:ℝ)+1))/2 := by
  apply decision.mpr
  apply grid (by positivity) le_rfl zero_le_one
  rw [Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]
  simp

theorem convergence : Tendsto err atTop (𝓝 (r^5)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun k => hx.trans (above k)
  · intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(x-r^5))
    rw [div_lt_iff₀ (sub_pos.mpr hx)] at hn
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    apply lt_of_le_of_lt (decreasing.antitone hk)
    apply lt_of_le_of_lt (upper n)
    have h : 1/((n:ℝ)+1) < x-r^5 := by
      rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
      linarith
    linarith

lemma cutRight {x : ℝ} (ha : 0 ≤ a) (ax : a < x) (xb : x < b) (hb : b ≤ 1)
    (he : r^5 ≤ e) (fee : cost a b ≤ e) : cost a x < e := by
  suffices h : ∀ u v, D u v → (a+x)*(u+v) = 2*u → u/(1+v) < P a u v + e from
    (nearby ha ax (xb.le.trans hb) h).self_of_nhds ha ax (xb.le.trans hb)
  rintro u v ⟨hu,h1,hv⟩ eq
  have pb : 0 < b := by linarith
  have rp : 0 < r := by linarith [gold.1]
  have ep : 0 < e := lt_of_lt_of_le (by positivity) he
  rcases hu.eq_or_lt with z|hu'
  · have vz : v = 0 := by nlinarith
    simpa [← z,vz,P] using ep
  rcases le_total (a^2*(1+v)^2) u with d|d
  · let w := (2-(a+b))*u/(a+b)
    have hw : (a+b)*(u+w) = 2*u := by unfold w; field_simp; ring
    have hw0 : 0 ≤ w := div_nonneg (mul_nonneg (by linarith) hu) (by positivity)
    have wv : w < v := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ a+b by positivity)
      linarith only [hw,eq,mul_pos (sub_pos.mpr xb) (show 0 < u+v by positivity)]
    have g := (pair ha (ax.trans xb) hb).mp fee u w ⟨hu,h1,hw0⟩ hw
    exact strictTransfer hv hw0 hu' wv.ne g
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr wv.le) (sub_nonpos.mpr d))
  · have pa : 0 < a := by
      rcases ha.eq_or_lt with z|z
      · rw [← z] at d; simp at d; linarith
      · exact z
    let w := (1-a)*u/a
    have hw : 0 ≤ w := div_nonneg (mul_nonneg (by linarith) hu) ha
    have aw : a*(u+w) = u := by unfold w; field_simp; ring
    have vw : v < w := by
      apply lt_of_mul_lt_mul_left _ ha
      linarith only [eq,aw,mul_pos (sub_pos.mpr ax) (show 0 < u+v by positivity)]
    have g := envelope u w ⟨hu,h1,hw⟩
    rw [contact,show u/(u+w) = a from (div_eq_iff (by positivity : u+w ≠ 0)).mpr aw.symm] at g
    exact strictTransfer hv hw hu' vw.ne' (by linarith)
      (mul_nonneg (sub_nonneg.mpr vw.le) (sub_nonneg.mpr d))

lemma openFee (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (f : cost a b < e) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), 0 ≤ p.1 → p.1 < p.2 → p.2 ≤ 1 → cost p.1 p.2 < e := by
  apply nearby ha ab hb
  intro u v h eq
  exact lt_of_le_of_lt ((pair ha ab hb).mp le_rfl u v h eq) (by linarith)

def Best (e : ℝ) (n : ℕ) (a : ℝ) := IsLeast {d | Reach d n a} e

lemma bestStep (he : r^5 < e) (h : Best e (n+1) a) (ha : 0 ≤ a) (ua : a ≤ 1) :
    ∃ b, a < b ∧ b ≤ 1 ∧ cost a b = e ∧ Best e n b := by
  have rp : 0 < r := by linarith [gold.1]
  have ep : 0 < e := lt_trans (by positivity) he
  have fail {d : ℝ} (hd : d < e) (r : Reach d (n+1) a) : False := hd.not_ge (h.2 r)
  have last : e < (1-a)^2 := by
    by_contra! g
    rcases ua.eq_or_lt with z|z
    · exact fail ep (.stop _ (by simp [z]))
    have ev := shift he (Reach.stop n g) ha
    have l : ∀ᶠ x in 𝓝[>] a, a < x ∧ x < 1 ∧ x < a+(e-r^5) :=
      (show ∀ᶠ x in 𝓝[>] a, a < x from self_mem_nhdsWithin).and
        (((show ∀ᶠ x in 𝓝 a, x < 1 from Iio_mem_nhds z).and
          (show ∀ᶠ x in 𝓝 a, x < a+(e-r^5) from Iio_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds)
    obtain ⟨x,⟨ax,hx,xt⟩,w⟩ := (l.and ev).exists
    obtain ⟨d,hd,rd⟩ := w hx.le
    have fee := meshCost ha ax hx.le
    exact fail (max_lt_iff.mpr ⟨show cost a x < e by linarith,hd⟩)
      (.step ax hx.le (le_max_left _ _) (weaken rd (le_max_right _ _)))
  obtain ⟨b,ab,hb,f,t⟩ := (rec_succ.mp h.1).resolve_left last.not_ge
  have eq : cost a b = e := by
    refine f.eq_or_lt.resolve_right fun lt => ?_
    rcases hb.eq_or_lt with z|z
    · exact fail (max_lt_iff.mpr ⟨lt,ep⟩)
        (.step ab hb (le_max_left _ _) (.stop _ (by simp [z])))
    have ev := openFee ha ab hb lt
    have c : Continuous (fun y : ℝ => (a,y)) := by fun_prop
    have k := ((c.tendsto b).eventually ev).and ((show ∀ᶠ y in 𝓝 b, y < 1 from Iio_mem_nhds z).and
      (show ∀ᶠ y in 𝓝 b, a < y from Ioi_mem_nhds ab))
    obtain ⟨y,⟨l,y1,ay⟩,w⟩ := ((k.filter_mono nhdsWithin_le_nhds).and (shift he t (ha.trans ab.le))).exists
    obtain ⟨d,hd,rd⟩ := w y1.le
    exact fail (max_lt_iff.mpr ⟨l ha ay y1.le,hd⟩)
      (.step ay y1.le (le_max_left _ _) (weaken rd (le_max_right _ _)))
  refine ⟨b,ab,hb,eq,t,?_⟩
  intro d rd
  by_contra! de
  have ev : ∀ᶠ y in 𝓝 b, a < y → y < b → ∃ z < e, Reach z n y := by
    cases n with
    | zero =>
      have k := rec_zero.mp rd
      have c : Continuous (fun y : ℝ => (1-y)^2) := by fun_prop
      filter_upwards [(isOpen_lt c (continuous_const (y := e))).mem_nhds (k.trans_lt de)] with y l _ _
      exact ⟨_,l,.stop _ le_rfl⟩
    | succ m =>
      rcases rec_succ.mp rd with k|⟨x,bx,hx,g,w⟩
      · have c : Continuous (fun y : ℝ => (1-y)^2) := by fun_prop
        filter_upwards [(isOpen_lt c (continuous_const (y := e))).mem_nhds (k.trans_lt de)] with y l _ _
        exact ⟨_,l,.stop _ le_rfl⟩
      · have c : Continuous (fun y : ℝ => (y,x)) := by fun_prop
        filter_upwards [(c.tendsto b).eventually (openFee (ha.trans ab.le) bx hx (g.trans_lt de))] with y l ay yb
        have yx := yb.trans bx
        exact ⟨max (cost y x) d,max_lt_iff.mpr ⟨l (ha.trans ay.le) yx hx,de⟩,
          .step yx hx (le_max_left _ _) (weaken w (le_max_right _ _))⟩
  obtain ⟨y,⟨g,ay⟩,yb⟩ := (((ev.and (show ∀ᶠ y in 𝓝 b, a < y from Ioi_mem_nhds ab)).filter_mono
    nhdsWithin_le_nhds).and (show ∀ᶠ y in 𝓝[<] b, y < b from self_mem_nhdsWithin)).exists
  obtain ⟨z,hz,rh⟩ := g ay yb
  exact fail (max_lt_iff.mpr ⟨cutRight ha ay yb hb he.le f,hz⟩)
    (.step ay (yb.le.trans hb) (le_max_left _ _) (weaken rh (le_max_right _ _)))

lemma extend (h : Reach e n a) : Reach e (n+1) a := by
  induction h with
  | stop _ g => exact .stop _ g
  | step l u f _ ih => exact .step l u f ih

lemma advance {x : ℝ} (h : Reach e n a) (he : r^5 ≤ e)
    (ha : 0 ≤ a) (ax : a ≤ x) (hx : x ≤ 1) : Reach e n x := by
  induction h with
  | stop _ g => exact .stop _ (by nlinarith)
  | @step k a b ab hb f t ih =>
    rcases ax.eq_or_lt with z|lt
    · rw [← z]; exact .step ab hb f t
    rcases lt_or_ge x b with xb|bx
    · exact .step xb hb ((slack ha lt xb hb he f).self_of_nhds hb).le t
    · exact extend (ih (ha.trans ab.le) bx)

/-- Equal switch errors, with no optimization over any free knot. -/
def Equal (e : ℝ) : ℕ → ℝ → Prop
  | 0, a => (1-a)^2 = e
  | k+1, a => ∃ b, a < b ∧ b ≤ 1 ∧ cost a b = e ∧ Equal e k b

lemma equalBest (he : r^5 < e) (ha : 0 ≤ a) (ua : a ≤ 1) :
    Best e n a ↔ Equal e n a := by
  induction n generalizing a with
  | zero =>
    rw [Equal]
    constructor
    · intro h; exact le_antisymm (rec_zero.mp h.1) (h.2 (Reach.stop _ le_rfl))
    · intro h; exact ⟨.stop _ h.le,fun _ g => h.ge.trans (rec_zero.mp g)⟩
  | succ k ih =>
    rw [Equal]
    constructor
    · intro h
      obtain ⟨b,l,u,f,t⟩ := bestStep he h ha ua
      exact ⟨b,l,u,f,(ih (ha.trans l.le) u).mp t⟩
    · rintro ⟨b,l,u,f,t⟩
      have m := (ih (ha.trans l.le) u).mpr t
      refine ⟨Reach.step l u f.le m.1,?_⟩
      intro d g
      by_contra! de
      let w := max d (r^5)
      have we : w < e := max_lt_iff.mpr ⟨de,he⟩
      apply we.not_ge
      apply m.2
      rcases rec_succ.mp (weaken g (show d ≤ w from le_max_left _ _)) with h|⟨c,ac,hc,fc,tc⟩
      · exact Reach.stop k (by nlinarith)
      · rcases lt_trichotomy c b with cb|z|bc
        · exact advance tc (le_max_right _ _) (ha.trans ac.le) cb.le u
        · rw [z,f] at fc; exact False.elim (we.not_ge fc)
        · exact False.elim ((cutRight ha l bc hc he.le (fc.trans we.le)).ne f)

theorem shooting : err n = e ↔ r^5 < e ∧ Equal e n 0 := by
  constructor
  · rintro rfl
    exact ⟨above n,(equalBest (above n) le_rfl zero_le_one).mp
      ⟨decision.mp le_rfl,fun _ g => decision.mpr g⟩⟩
  · rintro ⟨he,h⟩
    have z := (equalBest he le_rfl zero_le_one).mpr h
    exact le_antisymm (decision.mpr z.1) (z.2 (decision.mp le_rfl))

theorem uniqueNext {x y : ℝ} (he : r^5 ≤ e) (ha : 0 ≤ a)
    (hx : a < x) (ux : x ≤ 1) (fx : cost a x = e)
    (hy : a < y) (uy : y ≤ 1) (fy : cost a y = e) : x = y := by
  rcases lt_trichotomy x y with l|l|l
  · exact False.elim ((cutRight ha hx l uy he fy.le).ne fx)
  · exact l
  · exact False.elim ((cutRight ha hy l ux he fx.le).ne fy)
def p := r^2
def base := r^5
def delta (n : ℕ) := err n - base
lemma posR : 0 < r := by linarith [gold.1]
lemma boundsR : 61/100 < r ∧ r < 62/100 := by
  obtain ⟨l,u,q⟩ := gold
  constructor <;> nlinarith
lemma boundsP : 38/100 < p ∧ p < 39/100 := by
  unfold p
  constructor <;> linarith [gold.2.2,boundsR.1,boundsR.2]
lemma posP : 0 < p := by linarith [boundsP.1]
lemma posD (n : ℕ) : 0 < delta n := sub_pos.mpr (above n)
lemma limD : Tendsto delta atTop (𝓝 0) := by
  have h := convergence.sub (tendsto_const_nhds (x := r^5))
  rw [sub_self] at h
  exact h
def J (x : ℝ) := x*(1-Real.sqrt x)/(1+Real.sqrt x)
lemma contJ : Continuous J := by
  unfold J
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

lemma onlyPeak {x : ℝ} (hx : 0 ≤ x) (g : base ≤ J x) : x = p := by
  let t := Real.sqrt x
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have sq : t^2 = x := Real.sq_sqrt hx
  obtain ⟨hr,_,eq⟩ := gold
  change r^5 ≤ x*(1-t)/(1+t) at g
  rw [le_div_iff₀ (by positivity : 0 < 1+t),← sq] at g
  have id : r^5 = 5*r-3 := by linarith only [congrArg (fun y : ℝ => (r^3-r^2+2*r-3)*y) eq]
  rw [id] at g
  have z : (t-r)^2*(t+2*r-1) = (5*r-3)*(1+t)-t^2*(1-t) := by
    linarith only [congrArg (fun y : ℝ => (2*r-3-3*t)*y) eq]
  by_cases k : t = r
  · rw [← sq,k]; rfl
  linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr k)) (show 0 < t+2*r-1 by linarith)]

lemma peakCost {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) :
    cost a b ≤ J ((a+b)/2)+(b-a)/2 := by
  apply (pair ha ab hb).mpr
  rintro u v ⟨hu,h1,hv⟩ eq
  let m := (a+b)/2
  have mp : 0 < m := by unfold m; linarith
  have w : m*(u+v) = u := by unfold m; linarith
  let t := Real.sqrt m
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have sq : t^2 = m := Real.sq_sqrt mp.le
  have h : u/(1+v) ≤ m*u + J m := by
    change u/(1+v) ≤ m*u + m*(1-t)/(1+t)
    field_simp
    have hq : (1-m)*u = m*v := by linarith
    have mt : m < 1 := by unfold m; linarith
    have pt : 0 < 1-t := by nlinarith
    apply le_of_mul_le_mul_left _ pt
    rw [← sq] at hq ⊢
    linarith only [congrArg (fun y : ℝ => (t^2*(1+v)-1)*y) hq,
      mul_nonneg (sq_nonneg t) (sq_nonneg (1-t-t*v))]
  have k : P m u v = m*u := by
    unfold P
    linarith only [congrArg (fun y : ℝ => m*y) w]
  unfold m at k h
  rw [cross eq] at k
  have g : (b-a)*(u+v) ≤ 2 := by nlinarith
  linarith only [k,h,mul_le_mul_of_nonneg_left g (sub_nonneg.mpr ab.le)]

structure Path (n : ℕ) (e a : ℝ) where
  f : ℕ → ℝ
  start : f 0 = a
  inc : Monotone f
  top : ∀ i, f i ≤ 1
  edge : ∀ i, i < n → f i < f (i+1) ∧ cost (f i) (f (i+1)) = e
  last : (1-f n)^2 = e

lemma pathExists {n : ℕ} {a e : ℝ} (h : Equal e n a) (ha : a ≤ 1) : Nonempty (Path n e a) := by
  induction n generalizing a with
  | zero =>
    rw [Equal] at h
    exact ⟨⟨fun _ => a,rfl,monotone_const,fun _ => ha,fun _ l => by omega,h⟩⟩
  | succ n ih =>
    rw [Equal] at h
    obtain ⟨b,l,u,f,g⟩ := h
    obtain ⟨w⟩ := ih g u
    let t : ℕ → ℝ := fun i => Nat.casesOn i a w.f
    refine ⟨⟨t,rfl,monotone_nat_of_le_succ ?_,?_,?_,w.last⟩⟩
    · rintro (_|i)
      · change a ≤ w.f 0; rw [w.start]; exact l.le
      · exact w.inc (Nat.le_succ i)
    · rintro (_|i)
      · exact ha
      · exact w.top i
    · rintro (_|i) hi
      · change a < w.f 0 ∧ cost a (w.f 0) = e
        rw [w.start]; exact ⟨l,f⟩
      · exact w.edge i (by omega)

def path (n : ℕ) : Path n (err n) 0 := Classical.choice (pathExists (shooting.mp rfl).2 zero_le_one)
def X (i n : ℕ) := (path n).f i
def Y (i n : ℕ) := X (n-i) n
lemma x0 (n : ℕ) : X 0 n = 0 := (path n).start
lemma xlo (i n : ℕ) : 0 ≤ X i n := by rw [← x0 n]; exact (path n).inc (Nat.zero_le _)
lemma xhi (i n : ℕ) : X i n ≤ 1 := (path n).top i
lemma xe {i n : ℕ} (h : i < n) :
    X i n < X (i+1) n ∧ cost (X i n) (X (i+1) n) = err n := (path n).edge i h
lemma ye {i n : ℕ} (h : i < n) :
    Y (i+1) n < Y i n ∧ cost (Y (i+1) n) (Y i n) = err n := by
  unfold Y
  convert xe (show n-(i+1) < n by omega) using 2 <;> congr 2 <;> omega

lemma compEdge {a b x y e d : ℝ} (ha : 0 ≤ a) (_ab : a < b) (hb : b ≤ 1)
    (xy : x < y) (hy : y ≤ 1) (ax : a ≤ x)
    (f : cost a b = e) (g : cost x y = d) (he : base < e) (ed : e < d) : b < y := by
  by_contra! yb
  have h : cost a y ≤ e := by
    rcases yb.eq_or_lt with z|z
    · rw [z,f]
    · exact (cutRight ha (ax.trans_lt xy) z hb he.le f.le).le
  rcases ax.eq_or_lt with z|z
  · rw [z,g] at h; exact ed.not_ge h
  · exact ed.not_ge (g.ge.trans ((slack ha z xy hy he.le h).self_of_nhds hy).le)

lemma antiX (i n m : ℕ) (l : i ≤ n) (h : n ≤ m) : X i m ≤ X i n := by
  rcases h.eq_or_lt with z|z
  · rw [z]
  induction i with
  | zero => rw [x0,x0]
  | succ i ih =>
    obtain ⟨a,f⟩ := xe (show i < m by omega)
    obtain ⟨b,g⟩ := xe (show i < n by omega)
    exact (compEdge (xlo i m) a (xhi _ _) b (xhi _ _) (ih (by omega)) f g
      (above m) (decreasing z)).le

lemma monoY (i n m : ℕ) (l : i ≤ n) (h : n ≤ m) : Y i n ≤ Y i m := by
  rcases h.eq_or_lt with z|z
  · rw [z]
  induction i with
  | zero =>
    have a : (1-Y 0 n)^2 = err n := (path n).last
    have b : (1-Y 0 m)^2 = err m := (path m).last
    have c : Y 0 m ≤ 1 := xhi _ _
    have d : Y 0 n ≤ 1 := xhi _ _
    by_contra! g
    nlinarith [decreasing z]
  | succ i ih =>
    obtain ⟨a,f⟩ := ye (show i < m by omega)
    obtain ⟨b,g⟩ := ye (show i < n by omega)
    by_contra! k
    exact (ih (by omega)).not_gt (compEdge (xlo _ _) a (xhi _ _) b (xhi _ _) k.le f g
      (above m) (decreasing z))

def A (i : ℕ) := ⨅ n : ℕ, X i (n+i)
def B (i : ℕ) := ⨆ n : ℕ, Y i (n+i)
lemma limX (i : ℕ) : Tendsto (X i) atTop (𝓝 (A i)) := by
  apply (tendsto_add_atTop_iff_nat i).mp
  apply tendsto_atTop_ciInf
  · exact fun n m h => antiX i _ _ (by omega) (by omega)
  · exact ⟨0,by rintro _ ⟨n,rfl⟩; exact xlo _ _⟩
lemma limY (i : ℕ) : Tendsto (Y i) atTop (𝓝 (B i)) := by
  apply (tendsto_add_atTop_iff_nat i).mp
  apply tendsto_atTop_ciSup
  · exact fun n m h => monoY i _ _ (by omega) (by omega)
  · exact ⟨1,by rintro _ ⟨n,rfl⟩; exact xhi _ _⟩

lemma floorBlock {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1)
    (h : cost a b ≤ base) (l : a ≤ p) (u : p ≤ b) : False := by
  have avoid (x y : ℝ) (hx : 0 ≤ x) (xy : x < y) (hy : y ≤ 1)
      (f : cost x y ≤ base) (k : x = p ∨ y = p) : False := by
    let v := (2-(x+y))*p/(x+y)
    have hp := posP
    have hxy : 0 < x+y := by linarith
    have hv : 0 ≤ v := div_nonneg (mul_nonneg (by linarith) hp.le) hxy.le
    have eq : (x+y)*(p+v) = 2*p := by unfold v; field_simp; ring
    have k1 : v ≠ r := by
      intro z
      rw [z,show p+r=1 from gold.2.2,mul_one] at eq
      rcases k with k|k <;> linarith
    have g := (pair hx xy hy).mp f p v ⟨hp.le,by linarith [boundsP.2],hv⟩ eq
    have same : P x p v = P p p v := by
      rcases k with k|k
      · rw [k]
      · rw [cross eq p]; simp [k]
    rw [same,div_le_iff₀ (by positivity : 0 < 1+v)] at g
    unfold p base P at g
    have ident : r^2-(P (r^2) (r^2) v+r^5)*(1+v) = r^4*(v-r)^2 := by
      unfold P
      linarith only [congrArg (fun z : ℝ => (r^4*v-r^3-r^2)*z) gold.2.2]
    unfold P at ident
    linarith only [g,ident,mul_pos (show 0 < r^4 by have := posR; positivity)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr k1))]
  rcases l.eq_or_lt with l|l
  · exact avoid a b ha ab hb h (.inl l)
  rcases u.eq_or_lt with u|u
  · exact avoid a b ha ab hb h (.inr u.symm)
  exact avoid a p ha l (u.le.trans hb) (cutRight ha l u hb le_rfl h).le (.inr rfl)

def Link (a b : ℝ) :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ base ≤ J ((a+b)/2)+(b-a)/2 ∧
  (a < b → cost a b ≤ base)

lemma limLink {x y : ℕ → ℝ} {a b : ℝ}
    (tx : Tendsto x atTop (𝓝 a)) (ty : Tendsto y atTop (𝓝 b))
    (H : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < y n ∧ y n ≤ 1 ∧ cost (x n) (y n) = err n) :
    Link a b := by
  have hu := ge_of_tendsto tx (H.mono fun _ h => h.1)
  have hv := le_of_tendsto ty (H.mono fun _ h => h.2.2.1)
  refine ⟨hu,le_of_tendsto_of_tendsto tx ty (H.mono fun _ h => h.2.1.le),hv,?_,?_⟩
  · apply le_of_tendsto_of_tendsto convergence
      (((contJ.tendsto _).comp ((tx.add ty).div_const 2)).add ((ty.sub tx).div_const 2))
    filter_upwards [H] with n h
    exact h.2.2.2.ge.trans (peakCost h.1 h.2.1 h.2.2.1)
  · intro ab
    apply (pair hu ab hv).mpr
    intro u v h eq
    have hp : 0 < a+b := by linarith
    let w := fun n => (2-(x n+y n))*u/(x n+y n)
    have tw : Tendsto w atTop (𝓝 v) := by
      have ev : (2-(a+b))*u/(a+b) = v := (div_eq_iff hp.ne').mpr (by linarith)
      rw [← ev]
      exact ((tendsto_const_nhds.sub (tx.add ty)).mul_const u).div (tx.add ty) hp.ne'
    have hv0 := h.2.2
    apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.div (tendsto_const_nhds.add tw) (by positivity : 1+v ≠ 0))
      ((((tendsto_const_nhds.mul tx).sub (tx.pow 2)).mul_const u |>.sub ((tx.pow 2).mul tw)).add convergence)
    filter_upwards [H] with n hn
    obtain ⟨hx,hxy,hy,hc⟩ := hn
    have pp : 0 < x n+y n := by linarith
    have hw : 0 ≤ w n := div_nonneg (mul_nonneg (by linarith) h.1) pp.le
    exact (pair hx hxy hy).mp hc.le u (w n) ⟨h.1,h.2.1,hw⟩ (by unfold w; field_simp; ring)

lemma linkA (i : ℕ) : Link (A i) (A (i+1)) := by
  apply limLink (limX i) (limX (i+1))
  filter_upwards [eventually_gt_atTop i] with n h
  exact ⟨xlo _ _,(xe h).1,xhi _ _,(xe h).2⟩
lemma linkB (i : ℕ) : Link (B (i+1)) (B i) := by
  apply limLink (limY (i+1)) (limY i)
  filter_upwards [eventually_gt_atTop i] with n h
  exact ⟨xlo _ _,(ye h).1,xhi _ _,(ye h).2⟩

lemma belowA (i : ℕ) : A i < p := by
  induction i with
  | zero =>
    have h : A 0 = 0 := tendsto_nhds_unique (limX 0)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (x0 n).symm))
    rw [h]; exact posP
  | succ i ih =>
    by_contra! h
    obtain ⟨u,_,v,_,f⟩ := linkA i
    exact floorBlock u (ih.trans_le h) v (f (ih.trans_le h)) ih.le h

lemma aboveB (i : ℕ) : p < B i := by
  induction i with
  | zero =>
    have h : (1-B 0)^2 = base := tendsto_nhds_unique
      ((tendsto_const_nhds.sub (limY 0)).pow 2) (convergence.congr'
        (Eventually.of_forall fun n => (path n).last.symm))
    have h1 : base < 1/4 := by
      unfold base
      have k := pow_lt_pow_left₀ boundsR.2 posR.le (by decide : 5 ≠ 0)
      linarith
    by_contra! z
    nlinarith [boundsP.2]
  | succ i ih =>
    by_contra! h
    obtain ⟨u,_,v,_,f⟩ := linkB i
    exact floorBlock u (h.trans_lt ih) v (f (h.trans_lt ih)) h ih.le

lemma collapse {x y : ℕ → ℝ} {l : ℝ} (hx : Tendsto x atTop (𝓝 l))
    (hy : Tendsto y atTop (𝓝 l)) (h : ∀ i, Link (x i) (y i)) : l = p := by
  have hl := ge_of_tendsto hx (Eventually.of_forall fun i => (h i).1)
  apply onlyPeak hl
  have g : base ≤ J ((l+l)/2)+(l-l)/2 :=
    ge_of_tendsto (((contJ.tendsto _).comp ((hx.add hy).div_const 2)).add
      ((hy.sub hx).div_const 2)) (Eventually.of_forall fun i => (h i).2.2.2.1)
  rwa [show (l+l)/2=l by ring,sub_self,zero_div,add_zero] at g

theorem limA : Tendsto A atTop (𝓝 p) := by
  have h := tendsto_atTop_ciSup (monotone_nat_of_le_succ (f := A) fun i => (linkA i).2.1)
    (show BddAbove (Set.range A) from ⟨p,by rintro _ ⟨i,rfl⟩; exact (belowA i).le⟩)
  rwa [← collapse h (h.comp (tendsto_add_atTop_nat 1)) linkA]

theorem limB : Tendsto B atTop (𝓝 p) := by
  have h := tendsto_atTop_ciInf (antitone_nat_of_succ_le (f := B) fun i => (linkB i).2.1)
    (show BddBelow (Set.range B) from ⟨p,by rintro _ ⟨i,rfl⟩; exact (aboveB i).le⟩)
  rwa [← collapse (h.comp (tendsto_add_atTop_nat 1)) h linkB]
set_option maxHeartbeats 1500000
def K := (2-r)/4
def k := Real.sqrt K
def c := (1-K)/K
def q := (1-k)/(1+k)
def T (m : ℝ) := m+m^2-(1-m)*base
def H (m : ℝ) := -m^2+(6-8*r)*m+8*r-5
def f0 := 8-12*r
def t0 := 4*r-2
def U (m g d : ℝ) := 2*T m-g^2-(1-m)*d
def V (m g d : ℝ) := 4*m-U m g d
def W (m g d : ℝ) := (1-m)*U m g d
lemma Kb : 1/3 < K ∧ K < 36/100 := by unfold K; constructor <;> linarith [boundsR.1,boundsR.2]
lemma Kpos : 0 < K := by linarith [Kb.1]
lemma ksq : k^2 = K := Real.sq_sqrt Kpos.le
lemma kb : 1/2 < k ∧ k < 6/10 := by
  have hp : 0 ≤ k := Real.sqrt_nonneg _
  constructor <;> nlinarith [ksq,Kb.1,Kb.2]
lemma cp : 0 < c := div_pos (by linarith [Kb.2]) Kpos
lemma qp : 0 < q := div_pos (by linarith [kb.2]) (by linarith [kb.1])
lemma baseEq : base = 5*r-3 := by
  unfold base
  linarith only [congrArg (fun y : ℝ => (r^3-r^2+2*r-3)*y) gold.2.2]
lemma pEq : p = 1-r := by unfold p; linarith [gold.2.2]
lemma hId (m : ℝ) : 4*m^3-(T m)^2 = H m*(m-p)^2 := by
  unfold T H
  rw [pEq,baseEq]
  linarith only [congrArg (fun z : ℝ => (-8*m^2+4*m+r*(8*m-8)+4)*z) gold.2.2]
lemma atP : T p = t0 ∧ H p = K*f0 ∧ 4*p-2*t0 = f0 ∧ (1-p)*2*t0 = f0 := by
  unfold T H t0 K f0
  rw [pEq,baseEq]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [gold.2.2]

lemma middleEq {m g d : ℝ} (ml : 37/100 < m) (mu : m < 40/100)
    (gp : 0 < g) (gu : g < 1/100) (fee : cost (m-g) (m+g) = base+d) :
    V m g d*g^2 = H m*(m-p)^2 + W m g d*d := by
  have mp : 0 < m := by linarith
  have diag : m^3 < m^2-g^2 := by
    have h := pow_lt_pow_left₀ mu mp.le (by decide : 3 ≠ 0)
    nlinarith
  let h := (m^2-g^2)/m
  have hh : 0 < h := div_pos (by nlinarith) mp
  have hd : 0 < (1-m)/m := div_pos (by linarith) mp
  have br : 1 < h*(1+(1-m)/m)^2 := by
    unfold h
    field_simp
    linarith only [diag]
  unfold cost at fee
  rw [show (2-(m-g+(m+g)))/(m-g+(m+g))=(1-m)/m by rw [show m-g+(m+g) = 2*m by ring]; field_simp,
    show 2*(m-g)*(m+g)/(m-g+(m+g))=h by unfold h; rw [show m-g+(m+g) = 2*m by ring]; field_simp; ring] at fee
  unfold C at fee
  rw [if_neg br.not_ge,div_eq_iff hd.ne'] at fee
  have sq : m*(Real.sqrt h)^2 = m^2-g^2 := by
    rw [Real.sq_sqrt hh.le]
    exact mul_div_cancel₀ _ mp.ne'
  have l : T m-g^2-(1-m)*d = 2*m*Real.sqrt h := by
    unfold T
    field_simp at fee
    linarith only [fee,sq]
  have z : (T m-g^2-(1-m)*d)^2 = 4*m*(m^2-g^2) := by
    rw [l]
    linarith only [congrArg (fun x : ℝ => m*x) sq]
  unfold V W U
  linarith only [z,hId m]

lemma sizeBounds {m g d s : ℝ} (ml : 37/100 < m) (mu : m < 40/100)
    (gp : 0 < g) (gu : g < 1) (dp : 0 < d) (sp : 0 < s)
    (xm : |m-p| ≤ s) (gs : g ≤ s) (ds : d ≤ s) :
    |H m-K*f0| ≤ 4*s ∧ |V m g d-f0| ≤ 12*s ∧ |W m g d-f0| ≤ 10*s := by
  obtain ⟨t,h,v,w⟩ := atP
  have l : 0 < m := by linarith
  have b := boundsP
  have r1 := boundsR
  have t' : |T m-t0| ≤ 3*s := by
    rw [← t,show T m - T p = (m-p)*(1+m+p+base) by unfold T; ring,abs_mul]
    rw [mul_comm (3:ℝ)]
    apply mul_le_mul xm _ (abs_nonneg _) sp.le
    · rw [baseEq,abs_le]; constructor <;> linarith [b.1,b.2,r1.1,r1.2]
  have u : |U m g d-2*t0| ≤ 8*s := by
    unfold U
    rw [abs_le]
    obtain ⟨x,y⟩ := abs_le.mp t'
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ 1-m by linarith) dp.le]
  have um := abs_le.mp u
  have xx := abs_le.mp xm
  refine ⟨?_,?_,?_⟩
  · rw [← h,show H m-H p = (m-p)*(6-8*r-m-p) by unfold H; ring,abs_mul,mul_comm (4:ℝ)]
    apply mul_le_mul xm _ (abs_nonneg _) sp.le
    rw [abs_le]; constructor <;> linarith [b.1,b.2,r1.1,r1.2]
  · unfold V
    rw [abs_le]; constructor <;> linarith [xx.1,xx.2,um.1,um.2]
  · have z : |(m-p)*(2*t0)| ≤ s*2 := by
      rw [abs_mul]
      apply mul_le_mul xm _ (abs_nonneg _) sp.le
      unfold t0
      rw [abs_le]; constructor <;> linarith [r1.1,r1.2]
    have z1 := abs_le.mp z
    have z2 : |(1-m)*(U m g d-2*t0)| ≤ 1*(8*s) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) u (abs_nonneg _) zero_le_one
    have z3 := abs_le.mp z2
    unfold W
    rw [abs_le]; constructor <;> linarith [z1.1,z1.2,z3.1,z3.2]

lemma localError {m g d : ℝ} (gp : 0 < g) (gu : g < 1/100000)
    (dp : 0 < d) (du : d < 1/100000) (xm : |m-p| ≤ 1/100000)
    (fee : cost (m-g) (m+g) = base+d) :
    |g^2-K*(m-p)^2-d| ≤ 300*g*((m-p)^2+d) := by
  have ml : 37/100 < m := by linarith [(abs_le.mp xm).1,boundsP.1]
  have mu : m < 40/100 := by linarith [(abs_le.mp xm).2,boundsP.2]
  have gg : g < 1 := by linarith
  have eq := middleEq ml mu gp (by linarith) fee
  obtain ⟨u,v,w⟩ := sizeBounds ml mu gp gg dp (by norm_num) xm gu.le du.le
  have fl : 1/2 < f0 := by unfold f0; linarith [boundsR.2]
  have fu : f0 < 7/10 := by unfold f0; linarith [boundsR.1]
  have hl : 1/10 < H m := by
    linarith [(abs_le.mp u).1,mul_lt_mul_of_pos_left fl Kpos,Kb.1]
  have vl : 4/10 < V m g d := by linarith [(abs_le.mp v).1]
  have vu : V m g d < 1 := by linarith [(abs_le.mp v).2]
  have wl : 4/10 < W m g d := by linarith [(abs_le.mp w).1]
  have sm : (m-p)^2+d ≤ 10*g^2 := by
    linarith only [eq,mul_le_mul_of_nonneg_right hl.le (sq_nonneg (m-p)),
      mul_le_mul_of_nonneg_right vu.le (sq_nonneg g),mul_le_mul_of_nonneg_right wl.le dp.le,dp]
  have sx : |m-p| ≤ 4*g := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 4*g)).mp
    rw [sq_abs]
    linarith [sq_nonneg g]
  have sd : d ≤ 4*g := by nlinarith [sq_nonneg (m-p)]
  obtain ⟨u',v',w'⟩ := sizeBounds ml mu gp gg dp (by positivity) sx (by linarith) sd
  have s1 : |H m - K * V m g d| ≤ 100*g := by
    obtain ⟨l,h⟩ := abs_le.mp v'
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp u').1,(abs_le.mp u').2,
      mul_le_mul_of_nonneg_left l Kpos.le,mul_le_mul_of_nonneg_left h Kpos.le,
      mul_le_mul_of_nonneg_right Kb.2.le gp.le,gp]
  have s2 : |W m g d - V m g d| ≤ 100*g := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp w').1,(abs_le.mp w').2,(abs_le.mp v').1,(abs_le.mp v').2]
  have z : |V m g d * (g^2-K*(m-p)^2-d)| ≤ 100*g*((m-p)^2+d) := by
    rw [abs_le]
    obtain ⟨l,h⟩ := abs_le.mp s1
    obtain ⟨l',h'⟩ := abs_le.mp s2
    constructor <;> linarith only [eq,mul_le_mul_of_nonneg_right l (sq_nonneg (m-p)),
      mul_le_mul_of_nonneg_right h (sq_nonneg (m-p)),mul_le_mul_of_nonneg_right l' dp.le,
      mul_le_mul_of_nonneg_right h' dp.le]
  rw [abs_mul,abs_of_pos (show 0 < V m g d by linarith)] at z
  have vp := mul_le_mul_of_nonneg_right vl.le (abs_nonneg (g^2-K*(m-p)^2-d))
  linarith only [z,vp,mul_pos gp (show 0 < (m-p)^2+d by positivity)]

def rad (d x : ℝ) := Real.sqrt (x^2+c*d)
def Z (d x : ℝ) := rad d x+x
def phi (d x : ℝ) := Real.log (Z d x)
lemma radSq {d : ℝ} (hd : 0 < d) (x : ℝ) : rad d x ^2 = x^2+c*d :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_pos cp hd).le)
lemma radGt {d : ℝ} (hd : 0 < d) (x : ℝ) : |x| < rad d x := by
  apply (sq_lt_sq₀ (abs_nonneg _) (show 0 ≤ rad d x from Real.sqrt_nonneg _)).mp
  rw [sq_abs,radSq hd]
  linarith [mul_pos cp hd]
lemma Zpos {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 < Z d x := by
  unfold Z
  linarith [radGt hd x,neg_le_abs x]

lemma chord {x g d : ℝ} (gp : 0 < g) (dp : 0 < d) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      (1-w^2)*(g^2-w^2*x^2) = w^2*c*d ∧
      Z d (x+g)/Z d (x-g) = (1+w)/(1-w) := by
  let a := rad d (x-g)
  let b := rad d (x+g)
  have aa : a^2 = (x-g)^2+c*d := radSq dp _
  have bb : b^2 = (x+g)^2+c*d := radSq dp _
  have h : 2*g < b+a := by
    unfold a b
    linarith [radGt dp (x-g),radGt dp (x+g),le_abs_self (x+g),neg_le_abs (x-g)]
  have hp : 0 < b+a := by linarith
  let w := 2*g/(b+a)
  have wp : 0 < w := by unfold w; positivity
  have wu : w < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have k1 : w*(b+a) = 2*g := div_mul_cancel₀ _ hp.ne'
  have k2 : b-a = 2*w*x := by
    apply mul_right_cancel₀ hp.ne'
    linarith only [aa,bb,congrArg (fun z : ℝ => x*z) k1]
  refine ⟨w,wp,wu,?_,?_⟩
  · have id : (b+a)^2 = 4*(x^2+g^2+c*d-w^2*x^2) := by
      linarith only [aa,bb,congrArg (fun z : ℝ => z^2) k2]
    linarith only [congrArg (fun z : ℝ => w^2*z) id,congrArg (fun z : ℝ => z^2) k1]
  · rw [div_eq_div_iff (Zpos dp _).ne' (by linarith : 1-w ≠ 0)]
    change (b+(x+g))*(1-w) = (1+w)*(a+(x-g))
    linarith only [k1,k2]

lemma closeW {x w g d : ℝ} (wp : 0 < w) (wu : w < 1) (_gp : 0 < g) (dp : 0 < d)
    (eq : (1-w^2)*(g^2-w^2*x^2) = w^2*c*d)
    (est : |g^2-K*x^2-d| ≤ 300*g*(x^2+d)) : |w-k| ≤ 600*g := by
  have p1 : 0 < 1-w^2 := by nlinarith
  have id : (1-w^2)*(g^2-K*x^2-d) = (w^2-K)*((1-w^2)*x^2+d/K) := by
    have hp := Kpos
    unfold c at eq
    field_simp at eq ⊢
    linarith only [eq]
  have h : |w^2-K| ≤ 300*g := by
    have l : (1-w^2)*(x^2+d) ≤ (1-w^2)*x^2+d/K := by
      have hh : d ≤ d/K := (le_div_iff₀ Kpos).mpr (by nlinarith [Kb.2])
      linarith [mul_nonneg (sq_nonneg w) dp.le]
    have hh := congrArg abs id
    rw [abs_mul,abs_of_pos p1,abs_mul,abs_of_pos (show 0 < (1-w^2)*x^2+d/K by
      have := Kpos; positivity)] at hh
    apply le_of_mul_le_mul_right _ (show 0 < (1-w^2)*(x^2+d) by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left l (abs_nonneg (w^2-K)),
      mul_le_mul_of_nonneg_left est p1.le]
  rw [← ksq,show w^2-k^2 = (w-k)*(w+k) by ring,abs_mul,
    abs_of_pos (show 0 < w+k by linarith [kb.1])] at h
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ w+k by linarith [kb.1]) (abs_nonneg (w-k))]

lemma logBound {a b : ℝ} (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) :
    |Real.log a-Real.log b| ≤ 4*|a-b| := by
  have upper (x y : ℝ) (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) :
      Real.log x - Real.log y ≤ 4*|x-y| := by
    have px : 0 < x := by linarith
    have py : 0 < y := by linarith
    rw [← Real.log_div px.ne' py.ne']
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos px py))
    rw [sub_le_iff_le_add,div_le_iff₀ py]
    linarith [mul_le_mul_of_nonneg_left hy (abs_nonneg (x-y)),le_abs_self (x-y)]
  have h := upper b a hb ha
  rw [abs_sub_comm b a] at h
  exact abs_le.mpr ⟨by linarith,upper a b ha hb⟩

lemma localStep {a b d : ℝ} (lo : p-1/100000 < a) (ab : a < b) (hi : b < p+1/100000)
    (dp : 0 < d) (du : d < 1/100000) (fee : cost a b = base+d) :
    |phi d (b-p)-phi d (a-p)+Real.log q| ≤ 2400*(b-a) := by
  let m := (a+b)/2
  let g := (b-a)/2
  have gp : 0 < g := by unfold g; linarith
  have gu : g < 1/100000 := by unfold g; linarith
  have xm : |m-p| ≤ 1/100000 := by unfold m; rw [abs_le]; constructor <;> linarith
  have h := localError gp gu dp du xm (by
    rw [show m-g=a by unfold m g; ring,show m+g=b by unfold m g; ring]; exact fee)
  obtain ⟨w,wp,wu,we,wz⟩ := chord (x := m-p) gp dp
  have c1 := closeW wp wu gp dp we h
  have c2 := (abs_le.mp c1).2
  have wm : 1/4 ≤ 1-w := by linarith [kb.2]
  have km : 1/4 ≤ 1-k := by linarith [kb.2]
  have u := logBound (show 1/4 ≤ 1+w by linarith) (show 1/4 ≤ 1+k by linarith [kb.1])
  have v := logBound wm km
  rw [show 1+w-(1+k) = w-k by ring] at u
  rw [show 1-w-(1-k) = -(w-k) by ring,abs_neg] at v
  rw [show m-p+g=b-p by unfold m g; ring,show m-p-g=a-p by unfold m g; ring] at wz
  unfold phi q
  rw [← Real.log_div (Zpos dp _).ne' (Zpos dp _).ne',wz,
    Real.log_div (by linarith : 1+w ≠ 0) (by linarith : 1-w ≠ 0),
    Real.log_div (by linarith : 1-k ≠ 0) (by linarith [kb.1] : 1+k ≠ 0),abs_le]
  have gg : 2*g=b-a := by unfold g; ring
  constructor <;> linarith only [gg,c1,(abs_le.mp u).1,(abs_le.mp u).2,(abs_le.mp v).1,(abs_le.mp v).2]
set_option maxHeartbeats 1000000

lemma block {n i j : ℕ} (ij : i ≤ j) (jn : j ≤ n)
    (lo : p-1/100000 < X i n) (hi : X j n < p+1/100000) (du : delta n < 1/100000) :
    |phi (delta n) (X j n-p)-phi (delta n) (X i n-p)+
      ((j:ℝ)-i)*Real.log q| ≤ 2400*(X j n-X i n) := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    obtain ⟨ab,h⟩ := xe (show j < n by omega)
    have prev := ih (by omega) (ab.trans hi)
    have al := lo.trans_le (show X i n ≤ X j n from (path n).inc hj)
    have cur := localStep al ab hi (posD n) du (by rw [h]; unfold delta; ring)
    rw [Nat.cast_succ,abs_le]
    constructor <;> linarith only [(abs_le.mp prev).1,(abs_le.mp prev).2,(abs_le.mp cur).1,(abs_le.mp cur).2]

lemma reflectPhi {d : ℝ} (dp : 0 < d) (x : ℝ) :
    phi d x + phi d (-x) = Real.log c + Real.log d := by
  unfold phi
  rw [← Real.log_mul (Zpos dp _).ne' (Zpos dp _).ne',← Real.log_mul cp.ne' dp.ne']
  congr 1
  unfold Z
  rw [show rad d (-x) = rad d x by simp [rad]]
  linarith only [radSq dp x]

def loss (n : ℕ) := Real.log (delta n) - n*Real.log q
def outside (i n : ℕ) := phi (delta n) (Y i n-p) + phi (delta n) (-(X i n-p)) -
  Real.log c - 2*i*Real.log q

lemma approximation {i n : ℕ} (h : i+i ≤ n)
    (lo : p-1/100000 < X i n) (hi : Y i n < p+1/100000) (du : delta n < 1/100000) :
    |loss n-outside i n| ≤ 2400*(Y i n-X i n) := by
  have b := block (n := n) (i := i) (j := n-i) (by omega) (by omega) lo hi du
  rw [Nat.cast_sub (by omega : i ≤ n)] at b
  unfold loss outside Y
  rw [abs_sub_comm]
  rw [show phi (delta n) (-(X i n-p)) =
      Real.log c + Real.log (delta n) - phi (delta n) (X i n-p) by
        linarith only [reflectPhi (posD n) (X i n-p)]]
  convert b using 2
  ring

lemma phi_lim {x : ℕ → ℝ} {a : ℝ} (h : Tendsto x atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n => phi (delta n) (x n)) atTop (𝓝 (phi 0 a)) := by
  have z : 0 < Z 0 a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ha
  exact (((h.pow 2).add (limD.const_mul c)).sqrt.add h).log z.ne'

lemma outsideLim (i : ℕ) : ∃ z, Tendsto (outside i) atTop (𝓝 z) := by
  have a := phi_lim ((limY i).sub (tendsto_const_nhds (x := p))) (sub_pos.mpr (aboveB i))
  have b := phi_lim ((limX i).sub (tendsto_const_nhds (x := p))).neg
    (neg_pos.mpr (sub_neg.mpr (belowA i)))
  exact ⟨_,((a.add b).sub_const (Real.log c)).sub_const (2*i*Real.log q)⟩

lemma lossCauchy : CauchySeq loss := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hA := (tendsto_order.mp limA).1 (p-1/100000) (by linarith)
  have hB := (tendsto_order.mp limB).2 (p+1/100000) (by linarith)
  have hW := (tendsto_order.mp (limB.sub limA)).2 (ε/10000) (by linarith)
  obtain ⟨i,ai,bi,wi⟩ := (hA.and (hB.and hW)).exists
  obtain ⟨z,hz⟩ := outsideLim i
  have ev : ∀ᶠ n in atTop, |loss n-z| < ε/2 := by
    filter_upwards [eventually_ge_atTop (i+i),(tendsto_order.mp (limX i)).1 _ ai,
      (tendsto_order.mp (limY i)).2 _ bi,
      (tendsto_order.mp limD).2 (1/100000) (by norm_num),
      (tendsto_order.mp ((limY i).sub (limX i))).2 _ wi,
      (Metric.tendsto_nhds.mp hz) (ε/4) (by linarith)] with n hn l u d w t
    rw [Real.dist_eq] at t
    have k := approximation hn l u d
    rw [abs_lt]
    constructor <;> linarith only [(abs_lt.mp t).1,(abs_lt.mp t).2,(abs_le.mp k).1,(abs_le.mp k).2,w,hε]
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [Real.dist_eq,abs_lt]
  have u := abs_lt.mp (hN m hm)
  have v := abs_lt.mp (hN n hn)
  constructor <;> linarith

theorem asymptotic : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun n : ℕ => delta n / q^n) atTop (𝓝 C) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete lossCauchy
  refine ⟨Real.exp z, Real.exp_pos _, ((Real.continuous_exp.tendsto z).comp hz).congr' ?_⟩
  apply Eventually.of_forall
  intro n
  change Real.exp (loss n) = _
  unfold loss
  rw [← Real.log_pow, ← Real.log_div (posD n).ne' (pow_pos qp n).ne',
    Real.exp_log (div_pos (posD n) (pow_pos qp n))]

theorem ratio : Tendsto (fun n : ℕ => (err (n+1)-r^5)/(err n-r^5)) atTop (𝓝 q) := by
  obtain ⟨C,hC,h⟩ := asymptotic
  have t := ((h.comp (tendsto_add_atTop_nat 1)).div h hC.ne').mul_const q
  rw [div_self hC.ne',one_mul] at t
  apply t.congr'
  apply Eventually.of_forall
  intro n
  change (delta (n+1)/q^(n+1))/(delta n/q^n)*q = delta (n+1)/delta n
  have hq := qp
  have hd := posD n
  rw [pow_succ]
  field_simp

theorem value : q = (2-Real.sqrt ((5-Real.sqrt 5)/2))/(2+Real.sqrt ((5-Real.sqrt 5)/2)) := by
  have eq : Real.sqrt ((5-Real.sqrt 5)/2) = 2*k := by
    have h : (5-Real.sqrt 5)/2 = 4*K := by unfold K r; ring
    rw [h,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
    rfl
  rw [eq]
  unfold q
  have h : 0 < k := by linarith [kb.1]
  field_simp

/-- One-based notation for the final statements. E 0 is unused. -/
def E (n : ℕ) := err (n-1)
theorem allCounts {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    IsLeast {e | Original b n e} (E n) ∧
    (∀ e : ℝ, E n = e ↔ r^5 < e ∧ Equal e (n-1) 0) ∧
    r^5 < E n ∧ E (n+1) < E n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨original hb i, fun _ => shooting,above i,decreasing (Nat.lt_succ_self i)⟩

theorem leading : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun n : ℕ => (E n-r^5)/q^n) atTop (𝓝 C) := by
  obtain ⟨C,hC,h⟩ := asymptotic
  refine ⟨C/q,div_pos hC qp,?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (h.div_const q).congr'
  apply Eventually.of_forall
  intro n
  change delta n / q^n / q = delta n / q^(n+1)
  have := qp
  rw [pow_succ]
  field_simp

theorem limitingRatio : Tendsto (fun n : ℕ => (E (n+1)-r^5)/(E n-r^5)) atTop
    (𝓝 ((2-Real.sqrt ((5-Real.sqrt 5)/2))/(2+Real.sqrt ((5-Real.sqrt 5)/2)))) := by
  rw [← value]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact ratio

end MO115558.All
end
open Filter Topology
noncomputable section
namespace MO115558.All
set_option maxHeartbeats 6000000
def den (z : ℝ) := 1+2*p*z+z^2
def num (z : ℝ) := p*(1-z)^2
def knot (z : ℝ) := num z / den z
def M := 2*p*(1+p)
def ell := 14-16*r
def poly (a b : ℝ) := (a+b+2*a*b-(2-(a+b))*base)^2-8*a*b*(a+b)
lemma denpos (z : ℝ) : 0 < den z := by
  unfold den
  nlinarith [boundsP.1,boundsP.2,sq_nonneg (z+p)]
lemma qlt : q < 1 := by
  unfold q
  rw [div_lt_iff₀ (by linarith [kb.1] : 0 < 1+k)]
  linarith [kb.1]
lemma qpoly : q^2-ell*q+1=0 := by
  unfold q ell
  have hp : 0 < k := by linarith [kb.1]
  field_simp
  have h := ksq
  unfold K at h
  linarith only [h,gold.2.2,congrArg (fun y : ℝ => r*y) h]

def cleared (z w : ℝ) :=
  let a := num z * den w
  let b := num w * den z
  let ab := num z * num w
  let d := den z * den w
  (a+b+2*ab-(2*d-a-b)*base)^2-8*ab*(a+b)
lemma factor (z w : ℝ) :
    cleared z w = (260-420*r)*(w^2-ell*w*z+z^2)*(w^2*z^2-ell*w*z+1) := by
  simp only [cleared,num,den,ell,pEq,baseEq]
  linarith only [congrArg (fun x : ℝ => (r^4*(100*w^4*z^2 + 200*w^3*z^3 - 1600*w^3*z^2 + 200*w^3*z +
      100*w^2*z^4 - 1600*w^2*z^3 + 6800*w^2*z^2 - 1600*w^2*z + 100*w^2 + 200*w*z^3 - 1600*w*z^2 +
      200*w*z + 100*z^2) + r^3*(-160*w^4*z^3 - 60*w^4*z^2 - 160*w^4*z - 160*w^3*z^4 + 1160*w^3*z^3 +
      5120*w^3*z^2 + 1160*w^3*z - 160*w^3 - 60*w^2*z^4 + 5120*w^2*z^3 - 39920*w^2*z^2 + 5120*w^2*z -
      60*w^2 - 160*w*z^4 + 1160*w*z^3 + 5120*w*z^2 + 1160*w*z - 160*w - 160*z^3 - 60*z^2 - 160*z) +
      r^2*(64*w^4*z^4 + 112*w^4*z^3 - 76*w^4*z^2 + 112*w^4*z + 64*w^4 + 112*w^3*z^4 - 4952*w^3*z^3 -
      6496*w^3*z^2 - 4952*w^3*z + 112*w^3 - 76*w^2*z^4 - 6496*w^2*z^3 + 117200*w^2*z^2 - 6496*w^2*z
      - 76*w^2 + 112*w*z^4 - 4952*w*z^3 - 6496*w*z^2 - 4952*w*z + 112*w + 64*z^4 + 112*z^3 - 76*z^2
      + 112*z + 64) + r*(-48*w^4*z^4 + 144*w^4*z^3 + 32*w^4*z^2 + 144*w^4*z - 48*w^4 + 144*w^3*z^4 +
      8064*w^3*z^3 + 3808*w^3*z^2 + 8064*w^3*z + 144*w^3 + 32*w^2*z^4 + 3808*w^2*z^3 -
      131520*w^2*z^2 + 3808*w^2*z + 32*w^2 + 144*w*z^4 + 8064*w*z^3 + 3808*w*z^2 + 8064*w*z + 144*w
      - 48*z^4 + 144*z^3 + 32*z^2 + 144*z - 48) - 96*w^4*z^3 + 196*w^4*z^2 - 96*w^4*z - 96*w^3*z^4 -
      4152*w^3*z^3 - 832*w^3*z^2 - 4152*w^3*z - 96*w^3 + 196*w^2*z^4 - 832*w^2*z^3 + 48144*w^2*z^2 -
      832*w^2*z + 196*w^2 - 96*w*z^4 - 4152*w*z^3 - 832*w*z^2 - 4152*w*z - 96*w - 96*z^3 + 196*z^2 -
      96*z)*x) gold.2.2]
lemma pzero (z : ℝ) : poly (knot z) (knot (q*z)) = 0 := by
  have h := factor z (q*z)
  rw [show (q*z)^2-ell*(q*z)*z+z^2=0 by
    linarith only [congrArg (fun x : ℝ => z^2*x) qpoly],mul_zero,zero_mul] at h
  have h1 := denpos z
  have h2 := denpos (q*z)
  unfold poly knot
  field_simp
  simp only [cleared] at h
  linarith only [h]

lemma knotDiff (z : ℝ) : p-knot z = M*z/den z := by
  unfold knot M num
  have := denpos z
  field_simp
  unfold den
  ring
lemma falling {z w : ℝ} (hz : -1 < z) (hw : w < 1) (h : z < w) : knot w < knot z := by
  unfold knot
  rw [div_lt_div_iff₀ (denpos _) (denpos _)]
  unfold num den
  have h1 : 0 < 1-w*z := by
    nlinarith [mul_pos (sub_pos.mpr hw) (show 0 < 1+z by linarith),sq_nonneg (w-z)]
  linarith only [mul_pos (mul_pos (mul_pos posP (show 0 < 1+p by linarith [posP])) h1) (sub_pos.mpr h)]

def leftZ := 2*r-1
def target := 1-Real.sqrt base
def rightZ :=
  (p-target)/(p*(1+target)+Real.sqrt ((p*(1+target))^2-(p-target)^2))

lemma precision : 61803/100000 < r ∧ r < 61804/100000 := by
  obtain ⟨h,_,e⟩ := gold
  constructor <;> nlinarith
lemma targetB : 69/100 < target ∧ target < 71/100 := by
  have h : 9/100 < base ∧ base < 91/1000 := by
    rw [baseEq]; constructor <;> linarith [precision.1,precision.2]
  have sq := Real.sq_sqrt (show 0 ≤ base by linarith [h.1])
  unfold target
  constructor <;> nlinarith [h.1,h.2,Real.sqrt_nonneg base]
lemma initialL : knot leftZ = 2*base := by
  unfold knot
  rw [div_eq_iff (denpos _).ne']
  unfold num den leftZ
  rw [baseEq,pEq]
  linarith only [gold.2.2,congrArg (fun x : ℝ => r*x) gold.2.2]
lemma initialR : -1 < rightZ ∧ rightZ < 0 ∧ knot rightZ = target := by
  let u := p*(1+target)
  let v := p-target
  let w := Real.sqrt (u^2-v^2)
  have hp := posP
  have ht := targetB
  have h : 0 < u+v := by unfold u v; nlinarith [ht.1,ht.2,boundsP.1]
  have hv : v < 0 := by unfold v; linarith [ht.1,boundsP.2]
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hd : 0 < u+w := by linarith
  have sq : w^2 = u^2-v^2 := Real.sq_sqrt (by nlinarith)
  change -1 < v/(u+w) ∧ v/(u+w) < 0 ∧ knot (v/(u+w)) = target
  refine ⟨(lt_div_iff₀ hd).mpr (by linarith),div_neg_of_neg_of_pos hv hd,?_⟩
  have eq : v*(1+(v/(u+w))^2) = 2*u*(v/(u+w)) := by
    field_simp
    linarith only [congrArg (fun x : ℝ => v*x) sq]
  unfold knot
  rw [div_eq_iff (denpos _).ne']
  unfold num den
  change (p-target)*(1+(v/(u+w))^2) = 2*(p*(1+target))*(v/(u+w)) at eq
  linarith only [eq]

lemma costEq {a b : ℝ} (ha : 17/100 ≤ a) (ab : a < b)
    (hb : b ≤ 71/100) (ba : b ≤ 5/2*a) (f : poly a b = 0) :
    cost a b = base := by
  let m := a+b
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have mp : 0 < m := by unfold m; positivity
  have mu : m ≤ 142/100 := by unfold m; linarith
  have ml : 34/100 ≤ m := by unfold m; linarith
  have l : m^2 ≤ 5*a*b := by
    unfold m
    nlinarith [mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr ba),mul_pos ap bp]
  have cut : m^3 < 8*a*b := by
    linarith only [mul_le_mul_of_nonneg_right mu (sq_nonneg m),l,mul_pos ap bp]
  let h := 2*a*b/m
  let d := (2-m)/m
  have hh : 0 < h := by unfold h; positivity
  have hd : 0 < d := div_pos (by linarith) mp
  have hd' : d < 5 := (div_lt_iff₀ mp).mpr (by linarith)
  have br : 1 < h*(1+d)^2 := by
    unfold h d
    field_simp
    linarith only [cut]
  have id : (1+h-d*base)^2 = 4*h := by
    change (m+2*a*b-(2-m)*base)^2 - 8*a*b*m = 0 at f
    unfold h d
    field_simp
    linarith only [f]
  have ub : base < 1/10 := by rw [baseEq]; linarith [precision.2]
  have pos : 0 < 1+h-d*base := by nlinarith
  have sq := Real.sq_sqrt hh.le
  have hp := Real.sqrt_nonneg h
  have heq : 1+h-d*base = 2*Real.sqrt h := by
    have z : (1+h-d*base)^2 = (2*Real.sqrt h)^2 := by linarith only [id,sq]
    exact (sq_eq_sq₀ pos.le (by positivity)).mp z
  change C d h = _
  unfold C
  rw [if_neg br.not_ge,div_eq_iff hd.ne']
  linarith only [heq,sq]

lemma tightLimit {x y : ℕ → ℝ} {a b : ℝ} (ne : a ≠ p)
    (tx : Tendsto x atTop (𝓝 a)) (ty : Tendsto y atTop (𝓝 b))
    (H : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < y n ∧ y n ≤ 1 ∧ cost (x n) (y n) = err n) :
    a < b ∧ cost a b = base := by
  obtain ⟨u,l,v,w,g⟩ := limLink tx ty H
  have ab : a < b := by
    rcases l.eq_or_lt with z|z
    · rw [← z,sub_self,zero_div,add_zero,show (a+a)/2 = a by ring] at w
      exact False.elim (ne (onlyPeak u w))
    · exact z
  refine ⟨ab,le_antisymm (g ab) (le_of_not_gt fun bad => ?_)⟩
  obtain ⟨n,⟨hx,hxy,hy,eq⟩,t⟩ := (H.and ((tx.prodMk_nhds ty).eventually
    (openFee u ab v bad))).exists
  exact (above n).not_ge (eq.ge.trans (t hx hxy hy).le)

lemma leftStep (i : ℕ) : A i < A (i+1) ∧ cost (A i) (A (i+1)) = base := by
  apply tightLimit (belowA i).ne (limX i) (limX (i+1))
  filter_upwards [eventually_gt_atTop i] with n h
  exact ⟨xlo _ _,(xe h).1,xhi _ _,(xe h).2⟩
lemma rightStep (i : ℕ) : B (i+1) < B i ∧ cost (B (i+1)) (B i) = base := by
  apply tightLimit (aboveB (i+1)).ne' (limY (i+1)) (limY i)
  filter_upwards [eventually_gt_atTop i] with n h
  exact ⟨xlo _ _,(ye h).1,xhi _ _,(ye h).2⟩

lemma startA : A 1 = 2*base := by
  have a0 : A 0 = 0 := tendsto_nhds_unique (limX 0)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (x0 n).symm))
  obtain ⟨l,f⟩ := leftStep 0
  rw [a0] at l f
  have k : cost 0 (A 1) = A 1/2 := by
    unfold cost C
    rw [if_pos (by simp)]
    simp
    field_simp
    ring
  linarith

lemma startB : B 0 = target := by
  have h : (1-B 0)^2 = base := tendsto_nhds_unique
    ((tendsto_const_nhds.sub (limY 0)).pow 2) (convergence.congr'
      (Eventually.of_forall fun n => (path n).last.symm))
  unfold target
  rw [← h,Real.sqrt_sq (sub_nonneg.mpr (linkB 0).2.2.1)]
  ring

lemma leftOrbit (i : ℕ) : A (i+1) = knot (q^i*leftZ) := by
  induction i with
  | zero => simp [startA,initialL]
  | succ i ih =>
    let z := q^i*leftZ
    have lp : 0 < leftZ := by unfold leftZ; linarith [boundsR.1]
    have l1 : leftZ < 1 := by unfold leftZ; linarith [boundsR.2]
    have zp : 0 < z := mul_pos (pow_pos qp _) lp
    have z1 : z < 1 := lt_of_le_of_lt (mul_le_of_le_one_left lp.le
      (pow_le_one₀ qp.le qlt.le)) l1
    have l : knot z < knot (q*z) :=
      falling (by have := qp; nlinarith) z1 (mul_lt_of_lt_one_left zp qlt)
    have u : knot (q*z) < p := by
      have m : 0 < M := by unfold M; have := posP; positivity
      apply sub_pos.mp; rw [knotDiff]; exact div_pos (mul_pos m (mul_pos qp zp)) (denpos _)
    have lo : 17/100 ≤ knot z := by
      rw [show knot z = A (i+1) from ih.symm]
      have h := monotone_nat_of_le_succ (f := A) fun j => (leftStep j).1.le
      have w := h (show 1 ≤ i+1 by omega)
      rw [startA,baseEq] at w
      linarith [precision.1]
    have g := costEq lo l (by linarith [boundsP.2]) (by linarith [boundsP.2]) (pzero z)
    obtain ⟨a,b⟩ := leftStep (i+1)
    rw [ih] at a b
    rw [pow_succ',mul_assoc]
    exact uniqueNext (e := base) le_rfl (by linarith : 0 ≤ knot z) a
      (linkA (i+1)).2.2.1 b l (by linarith [boundsP.2]) g

lemma rightOrbit (i : ℕ) : B i = knot (q^i*rightZ) := by
  induction i with
  | zero => simp [startB,initialR.2.2]
  | succ i ih =>
    let z := q^i*rightZ
    obtain ⟨l0,u0,_⟩ := initialR
    have zn : z < 0 := mul_neg_of_pos_of_neg (pow_pos qp _) u0
    have z1 : -1 < z := lt_of_lt_of_le l0 (by
      unfold z; nlinarith [pow_le_one₀ (n := i) qp.le qlt.le])
    have zq := mul_neg_of_pos_of_neg qp zn
    have l : knot (q*z) < knot z := falling z1 (by linarith) (by nlinarith [qlt])
    have u : p < knot (q*z) := by
      have m : 0 < M := by unfold M; have := posP; positivity
      apply sub_neg.mp
      rw [knotDiff]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg m zq) (denpos _)
    have hi : knot z ≤ 71/100 := by
      rw [show knot z = B i from ih.symm]
      have h := antitone_nat_of_succ_le (f := B) fun j => (rightStep j).1.le
      have w := h (Nat.zero_le i)
      rw [startB] at w
      linarith [targetB.2]
    have g := costEq (by linarith [boundsP.1]) l hi (by linarith [boundsP.1])
      (by rw [show poly (knot (q*z)) (knot z) = poly (knot z) (knot (q*z)) by unfold poly; ring]; exact pzero z)
    obtain ⟨a,b⟩ := rightStep i
    rw [ih] at a b
    rw [pow_succ',mul_assoc]
    have hb : knot z ≤ 1 := by linarith
    rcases lt_trichotomy (B (i+1)) (knot (q*z)) with w|w|w
    · exact False.elim (((slack (linkB i).1 w l hb (e:=base) le_rfl b.le).self_of_nhds hb).ne g)
    · exact w
    · exact False.elim (((slack (posP.trans u).le w a hb (e:=base) le_rfl g.le).self_of_nhds hb).ne b)
set_option maxHeartbeats 1500000

def boundary (i : ℕ) :=
  phi 0 (B i-p) + phi 0 (-(A i-p)) - Real.log c - 2*i*Real.log q

lemma boundaryLimit {z : ℝ} (hz : Tendsto loss atTop (𝓝 z)) :
    Tendsto boundary atTop (𝓝 z) := by
  have h : ∀ᶠ i in atTop, |z-boundary i| ≤ 2400*(B i-A i) := by
    filter_upwards [(tendsto_order.mp limA).1 (p-1/100000) (by linarith),
      (tendsto_order.mp limB).2 (p+1/100000) (by linarith)] with i ai bi
    have a := phi_lim ((limY i).sub (tendsto_const_nhds (x := p))) (sub_pos.mpr (aboveB i))
    have b := phi_lim ((limX i).sub (tendsto_const_nhds (x := p))).neg
      (neg_pos.mpr (sub_neg.mpr (belowA i)))
    have t : Tendsto (outside i) atTop (𝓝 (boundary i)) :=
      ((a.add b).sub_const (Real.log c)).sub_const (2*i*Real.log q)
    apply le_of_tendsto_of_tendsto (hz.sub t).abs (((limY i).sub (limX i)).const_mul 2400)
    filter_upwards [eventually_ge_atTop (i+i),(tendsto_order.mp (limX i)).1 _ ai,
      (tendsto_order.mp (limY i)).2 _ bi,
      (tendsto_order.mp limD).2 (1/100000) (by norm_num)] with n hn l u d
    exact approximation hn l u d
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h,(tendsto_order.mp ((limB.sub limA).const_mul 2400)).2 ε
    (by linarith)] with i u v
  rw [Real.dist_eq,abs_sub_comm]
  exact u.trans_lt v

lemma expPhi {x : ℝ} (hx : 0 < x) : Real.exp (phi 0 x) = 2*x := by
  unfold phi Z rad
  rw [mul_zero,add_zero,Real.sqrt_sq hx.le,Real.exp_log (by positivity : 0 < x+x)]
  ring

def coefficient := 4*M^2*leftZ*(-rightZ)/(c*q^2)

lemma expBoundary (i : ℕ) :
    Real.exp (boundary (i+1)) =
    coefficient*q/(den (q^i*leftZ)*den (q^(i+1)*rightZ)) := by
  have hp : Real.exp (2*((i+1:ℕ):ℝ)*Real.log q) = (q^(i+1))^2 := by
    rw [← Real.exp_log (pow_pos (pow_pos qp (i+1)) 2),Real.log_pow,Real.log_pow]
    push_cast
    ring_nf
  unfold boundary
  rw [Real.exp_sub,Real.exp_sub,Real.exp_add,expPhi (sub_pos.mpr (aboveB (i+1))),
    expPhi (neg_pos.mpr (sub_neg.mpr (belowA (i+1)))),Real.exp_log cp,
    hp]
  rw [leftOrbit,rightOrbit,neg_sub,knotDiff,
    show knot (q^(i+1)*rightZ)-p = -(p-knot (q^(i+1)*rightZ)) by ring,knotDiff]
  unfold coefficient
  have h := qp
  have hc := cp
  have u := denpos (q^i*leftZ)
  have v := denpos (q^(i+1)*rightZ)
  rw [pow_succ] at v ⊢
  field_simp
  ring

lemma denLimit (x : ℝ) : Tendsto (fun n : ℕ => den (q^n*x)) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le qlt).mul_const x
  have g : Continuous den := by unfold den; fun_prop
  simpa [Function.comp_def,den] using (g.tendsto _).comp h

lemma identify {z : ℝ} (hz : Tendsto loss atTop (𝓝 z)) :
    Real.exp z = coefficient*q := by
  have a := ((Real.continuous_exp.tendsto z).comp (boundaryLimit hz)).comp (tendsto_add_atTop_nat 1)
  have b := (denLimit leftZ).mul ((denLimit rightZ).comp (tendsto_add_atTop_nat 1))
  have v := (tendsto_const_nhds (x := coefficient*q)).div b (by norm_num : (1:ℝ)*1 ≠ 0)
  rw [one_mul,div_one] at v
  exact tendsto_nhds_unique a (v.congr' (Eventually.of_forall fun i => (expBoundary i).symm))

theorem exactCoefficient : 0 < coefficient ∧
    Tendsto (fun n : ℕ => (E n-r^5)/q^n) atTop (𝓝 coefficient) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete lossCauchy
  have id := identify hz
  have t : Tendsto (fun n : ℕ => delta n / q^n) atTop (𝓝 (Real.exp z)) := by
    apply ((Real.continuous_exp.tendsto z).comp hz).congr'
    apply Eventually.of_forall
    intro n
    change Real.exp (loss n) = _
    unfold loss
    rw [← Real.log_pow, ← Real.log_div (posD n).ne' (pow_pos qp n).ne',
      Real.exp_log (div_pos (posD n) (pow_pos qp n))]
  rw [id] at t
  have hq := qp
  constructor
  · exact pos_of_mul_pos_left (id ▸ Real.exp_pos z : 0 < coefficient*q) hq.le
  · apply (tendsto_add_atTop_iff_nat 1).mp
    have h := t.div_const q
    rw [mul_div_cancel_right₀ _ hq.ne'] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    change delta n / q^n / q = delta n / q^(n+1)
    rw [pow_succ]
    field_simp

end MO115558.All
end

namespace UniformMajorant

/-- The coefficient-wise inequalities are exactly a uniform bound on
a maximum of affine functions, in the notation of the original PR. -/
theorem affineBound {n : ℕ} (hn : 0 < n) (c e : ℝ) :
    MO115558.Original c n e ↔
      ∃ g, MaxOfAffine n g ∧ Bound c e (fun x y => g (x,y)) := by
  constructor
  · rintro ⟨a,b,d,h⟩
    let val (z : ℝ × ℝ) (i : Fin n) := a i*z.1 + b i*z.2 + d i
    have mx (z : ℝ × ℝ) : ∃ i, ∀ j, val z j ≤ val z i := by
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (val z)
        ⟨⟨0,hn⟩,Finset.mem_univ _⟩
      exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
    choose k hk using mx
    refine ⟨fun z => val z (k z),⟨a,b,d,fun z => ⟨hk z, k z,rfl⟩⟩,?_⟩
    intro x y hx hxc hy
    obtain ⟨u,⟨i,v⟩⟩ := h x y hx hxc hy
    exact ⟨v.trans (hk (x,y) i),u _⟩
  · rintro ⟨g,⟨a,b,d,h⟩,hg⟩
    refine ⟨a,b,d,?_⟩
    intro x y hx hxc hy
    obtain ⟨l,u⟩ := hg x y hx hxc hy
    obtain ⟨m,⟨i,hi⟩⟩ := h (x,y)
    exact ⟨fun j => (m j).trans u, i, l.trans hi.le⟩

theorem allPieces {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    IsLeast {e | ∃ g, MaxOfAffine n g ∧ Bound c e (fun x y => g (x,y))}
      (MO115558.All.E n) := by
  simpa only [affineBound hn] using (MO115558.All.allCounts hn hc).1

end UniformMajorant
