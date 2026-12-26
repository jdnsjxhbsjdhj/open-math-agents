import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H2 (Abstract L^2 Energy Increment).

For any finite key map key : N -> alpha on S, define the conditional expectation
condExp S f key x = (sum_{y in S, key y = key x} f y) / |{y in S : key y = key x}|
for x in S and 0 outside S.

Key properties:
1. 0 <= condExp <= 1 and fiber-wise mass conservation for all V : Set R.
2. Orthogonality: sum_{x in S} (f x - condExp x) * h x = 0 whenever h is key-measurable.
3. Energy increment: if key' refines both key and part e, then
   sum_{x in S} (g' x)^2 - sum_{x in S} (g x)^2 = sum_{x in S} (g' x - g x)^2
   >= (sum_{x in S} (f x - g x) * val e x)^2 / |S| >= eta^2 * |S|.
Since sum_{x in S} g(x)^2 <= |S|, iterating from m = 0 terminates at some m with
m * eta^2 <= 1 and Good g.
-/

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H2

open Finset
open scoped Classical

private noncomputable def fiber {α : Type*} (S : Finset ℕ) (key : ℕ → α) (c : α) : Finset ℕ :=
  S.filter (fun y => key y = c)

private noncomputable def condExp {α : Type*} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α) (x : ℕ) : ℝ :=
  if x ∈ S then (∑ y ∈ fiber S key (key x), f y) / ((fiber S key (key x)).card : ℝ) else 0

private lemma fiber_nonempty {α : Type*} {S : Finset ℕ} {key : ℕ → α} {x : ℕ} (hx : x ∈ S) :
    (fiber S key (key x)).Nonempty :=
  ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩

private lemma condExp_bounds {α : Type*} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) (x : ℕ) :
    0 ≤ condExp S f key x ∧ condExp S f key x ≤ 1 := by
  unfold condExp
  split_ifs with hx
  · have hne : (fiber S key (key x)).Nonempty := fiber_nonempty hx
    have hcard_pos : (0 : ℝ) < ((fiber S key (key x)).card : ℝ) := by
      exact_mod_cast card_pos.mpr hne
    have hsum0 : 0 ≤ ∑ y ∈ fiber S key (key x), f y :=
      sum_nonneg fun y hy => (hf y (mem_filter.mp hy).1).1
    have hsum1 : ∑ y ∈ fiber S key (key x), f y ≤ ((fiber S key (key x)).card : ℝ) := by
      calc ∑ y ∈ fiber S key (key x), f y
          ≤ ∑ _y ∈ fiber S key (key x), (1 : ℝ) :=
            sum_le_sum fun y hy => (hf y (mem_filter.mp hy).1).2
        _ = _ := by simp
    exact ⟨div_nonneg hsum0 hcard_pos.le, (div_le_one hcard_pos).mpr hsum1⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma condExp_zero_of_notMem {α : Type*} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α)
    {x : ℕ} (hx : x ∉ S) : condExp S f key x = 0 := by
  simp [condExp, hx]

private lemma condExp_eq_of_key_eq {α : Type*} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : key x = key y) :
    condExp S f key x = condExp S f key y := by
  simp [condExp, hx, hy, hxy]

private lemma sum_condExp_fiber {α : Type*} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α) (c : α) :
    ∑ x ∈ fiber S key c, condExp S f key x = ∑ x ∈ fiber S key c, f x := by
  by_cases hne : (fiber S key c).Nonempty
  · have hcard_ne : ((fiber S key c).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr hne).ne'
    have hconst : ∀ x ∈ fiber S key c,
        condExp S f key x = (∑ y ∈ fiber S key c, f y) / ((fiber S key c).card : ℝ) := by
      intro x hx
      obtain ⟨hxS, hkx⟩ := mem_filter.mp hx
      simp [condExp, hxS, hkx]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, sum_empty]

private lemma sum_condExp_mul {α : Type*} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α) (h : ℕ → ℝ)
    (hh : ∀ x ∈ S, ∀ y ∈ S, key x = key y → h x = h y) :
    ∑ x ∈ S, condExp S f key x * h x = ∑ x ∈ S, f x * h x := by
  have hpart : ∀ u : ℕ → ℝ, ∑ x ∈ S, u x = ∑ c ∈ S.image key, ∑ x ∈ fiber S key c, u x := by
    intro u
    exact (Finset.sum_fiberwise_of_maps_to (g := key) (t := S.image key)
      (fun x hx => mem_image_of_mem key hx) u).symm
  rw [hpart (fun x => condExp S f key x * h x), hpart (fun x => f x * h x)]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨x0, hx0S, hx0c⟩ := mem_image.mp hc
  have hconst : ∀ x ∈ fiber S key c, h x = h x0 := by
    intro x hx
    obtain ⟨hxS, hkx⟩ := mem_filter.mp hx
    exact hh x hxS x0 hx0S (hkx.trans hx0c.symm)
  calc ∑ x ∈ fiber S key c, condExp S f key x * h x
      = ∑ x ∈ fiber S key c, condExp S f key x * h x0 :=
        sum_congr rfl fun x hx => by rw [hconst x hx]
    _ = (∑ x ∈ fiber S key c, condExp S f key x) * h x0 := (sum_mul ..).symm
    _ = (∑ x ∈ fiber S key c, f x) * h x0 := by rw [sum_condExp_fiber]
    _ = ∑ x ∈ fiber S key c, f x * h x0 := sum_mul ..
    _ = ∑ x ∈ fiber S key c, f x * h x :=
        sum_congr rfl fun x hx => by rw [hconst x hx]

private lemma condExp_mass {α : Type*} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α) (V : Set ℝ) :
    ∑ x ∈ S.filter (fun x => condExp S f key x ∈ V), f x =
      ∑ x ∈ S.filter (fun x => condExp S f key x ∈ V), condExp S f key x := by
  let h (x : ℕ) : ℝ := if condExp S f key x ∈ V then 1 else 0
  have hh : ∀ x ∈ S, ∀ y ∈ S, key x = key y → h x = h y := by
    intro x hx y hy hxy
    simp [h, condExp_eq_of_key_eq S f key hx hy hxy]
  have heq := sum_condExp_mul S f key h hh
  have hL : ∑ x ∈ S, condExp S f key x * h x =
      ∑ x ∈ S.filter (fun x => condExp S f key x ∈ V), condExp S f key x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    dsimp [h]; split_ifs <;> ring
  have hR : ∑ x ∈ S, f x * h x =
      ∑ x ∈ S.filter (fun x => condExp S f key x ∈ V), f x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    dsimp [h]; split_ifs <;> ring
  linarith

private lemma energy_increment_step {α β : Type*} (S : Finset ℕ) (hS : S.Nonempty)
    (f : ℕ → ℝ) (key : ℕ → α) (key' : ℕ → β) (h : ℕ → ℝ) (η : ℝ)
    (hη : 0 ≤ η)
    (href : ∀ x ∈ S, ∀ y ∈ S, key' x = key' y → key x = key y)
    (hh_meas : ∀ x ∈ S, ∀ y ∈ S, key' x = key' y → h x = h y)
    (hh_bd : ∀ x ∈ S, |h x| ≤ 1)
    (hcorr : η * (S.card : ℝ) ≤ |∑ x ∈ S, (f x - condExp S f key x) * h x|) :
    η ^ 2 * (S.card : ℝ) ≤
      (∑ x ∈ S, (condExp S f key' x) ^ 2) - (∑ x ∈ S, (condExp S f key x) ^ 2) := by
  let g := condExp S f key
  let g' := condExp S f key'
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hg_meas : ∀ x ∈ S, ∀ y ∈ S, key' x = key' y → g x = g y := fun x hx y hy hxy =>
    condExp_eq_of_key_eq S f key hx hy (href x hx y hy hxy)
  have hcorr_eq : ∑ x ∈ S, (g' x - g x) * h x = ∑ x ∈ S, (f x - g x) * h x := by
    have h1 := sum_condExp_mul S f key' h hh_meas
    simp only [sub_mul, sum_sub_distrib]
    change (∑ x ∈ S, g' x * h x) - ∑ x ∈ S, g x * h x = (∑ x ∈ S, f x * h x) - ∑ x ∈ S, g x * h x
    rw [h1]
  have horth : ∑ x ∈ S, g' x * g x = ∑ x ∈ S, (g x) ^ 2 := by
    have h1 := sum_condExp_mul S f key' g hg_meas
    have h2 := sum_condExp_mul S f key g (fun x hx y hy hxy => condExp_eq_of_key_eq S f key hx hy hxy)
    calc ∑ x ∈ S, g' x * g x
        = ∑ x ∈ S, f x * g x := h1
      _ = ∑ x ∈ S, g x * g x := h2.symm
      _ = ∑ x ∈ S, (g x) ^ 2 := sum_congr rfl fun x _ => (sq (g x)).symm
  have hpyth : ∑ x ∈ S, (g' x - g x) ^ 2 =
      (∑ x ∈ S, (g' x) ^ 2) - ∑ x ∈ S, (g x) ^ 2 := by
    have hexp : ∑ x ∈ S, (g' x - g x) ^ 2 =
        (∑ x ∈ S, (g' x) ^ 2) - 2 * (∑ x ∈ S, g' x * g x) + ∑ x ∈ S, (g x) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => by ring
    linarith
  have hh_sq : ∑ x ∈ S, (h x) ^ 2 ≤ (S.card : ℝ) := by
    calc ∑ x ∈ S, (h x) ^ 2
        ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum fun x hx => by
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hh_bd x hx) 2
      _ = (S.card : ℝ) := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => g' x - g x) h
  have hdiff_nonneg : 0 ≤ ∑ x ∈ S, (g' x - g x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsq_corr : (η * (S.card : ℝ)) ^ 2 ≤ (∑ x ∈ S, (g' x - g x) * h x) ^ 2 := by
    rw [hcorr_eq]
    simpa only [sq_abs] using pow_le_pow_left₀ (mul_nonneg hη hSpos.le) hcorr 2
  have hchain : (η * (S.card : ℝ)) ^ 2 ≤ (∑ x ∈ S, (g' x - g x) ^ 2) * (S.card : ℝ) :=
    hsq_corr.trans (hcs.trans (mul_le_mul_of_nonneg_left hh_sq hdiff_nonneg))
  rw [hpyth] at hchain
  nlinarith

private lemma energy_le_card {α : Type*} (S : Finset ℕ) (f : ℕ → ℝ) (key : ℕ → α)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) :
    ∑ x ∈ S, (condExp S f key x) ^ 2 ≤ (S.card : ℝ) := by
  calc ∑ x ∈ S, (condExp S f key x) ^ 2
      ≤ ∑ _x ∈ S, (1 : ℝ) := sum_le_sum fun x _ => by
        have hb := condExp_bounds S f key hf x
        nlinarith
    _ = (S.card : ℝ) := by simp

private lemma energy_induction (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1)
    (part : ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (Good : (ℕ → ℝ) → Prop)
    (hval_bd : ∀ e, ∀ x ∈ S, |val e x| ≤ 1)
    (hval_const : ∀ e, ∀ x ∈ S, ∀ y ∈ S, part e x = part e y → val e x = val e y)
    (hstep : ∀ g : ℕ → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → (∀ x ∉ S, g x = 0) →
      (∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =
        ∑ x ∈ S.filter (fun x => g x ∈ V), g x) →
      Good g ∨ ∃ e : ℕ, η * (S.card : ℝ) ≤ |∑ x ∈ S, (f x - g x) * val e x|) :
    ∀ k m : ℕ, ∀ es : Fin m → ℕ,
      let key (x : ℕ) : Fin m → ℕ := fun j => part (es j) x
      (m : ℝ) * η ^ 2 * (S.card : ℝ) ≤ ∑ x ∈ S, (condExp S f key x) ^ 2 →
      (S.card : ℝ) < ((m + k : ℕ) : ℝ) * η ^ 2 * (S.card : ℝ) →
      ∃ (m' : ℕ) (es' : Fin m' → ℕ) (g : ℕ → ℝ),
        (m' : ℝ) * η ^ 2 ≤ 1 ∧
        (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∉ S, g x = 0) ∧
        (∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =
          ∑ x ∈ S.filter (fun x => g x ∈ V), g x) ∧
        (∀ x ∈ S, ∀ y ∈ S, (∀ j : Fin m', part (es' j) x = part (es' j) y) → g x = g y) ∧
        Good g := by
  intro k
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  induction k with
  | zero =>
    intro m es key hE hlt
    simp only [Nat.add_zero] at hlt
    have hle := energy_le_card S f key hf
    linarith
  | succ k ih =>
    intro m es key hE hlt
    let g := condExp S f key
    have hg_bd := condExp_bounds S f key hf
    have hg_zero : ∀ x ∉ S, g x = 0 := fun x hx => condExp_zero_of_notMem S f key hx
    have hg_mass := condExp_mass S f key
    rcases hstep g hg_bd hg_zero hg_mass with hgood | ⟨e, hcorr⟩
    · have hle := energy_le_card S f key hf
      have hm_le : (m : ℝ) * η ^ 2 ≤ 1 := by
        have h1 : (m : ℝ) * η ^ 2 * (S.card : ℝ) ≤ 1 * (S.card : ℝ) := by linarith
        exact le_of_mul_le_mul_right h1 hSpos
      refine ⟨m, es, g, hm_le, hg_bd, hg_zero, hg_mass, ?_, hgood⟩
      intro x hx y hy hxy
      exact condExp_eq_of_key_eq S f key hx hy (funext hxy)
    · let es' : Fin (m + 1) → ℕ := Fin.snoc es e
      let key' (x : ℕ) : Fin (m + 1) → ℕ := fun j => part (es' j) x
      have href : ∀ x ∈ S, ∀ y ∈ S, key' x = key' y → key x = key y := by
        intro x _ y _ hxy
        funext j
        have hj := congrFun hxy j.castSucc
        simpa only [key', key, es', Fin.snoc_castSucc] using hj
      have hh_meas : ∀ x ∈ S, ∀ y ∈ S, key' x = key' y → val e x = val e y := by
        intro x hx y hy hxy
        have hlast := congrFun hxy (Fin.last m)
        simp only [key', es', Fin.snoc_last] at hlast
        exact hval_const e x hx y hy hlast
      have hinc := energy_increment_step S hS f key key' (val e) η hη.le
        href hh_meas (hval_bd e) hcorr
      have hE' : ((m + 1 : ℕ) : ℝ) * η ^ 2 * (S.card : ℝ) ≤
          ∑ x ∈ S, (condExp S f key' x) ^ 2 := by
        push_cast
        linarith
      have hlt' : (S.card : ℝ) < (((m + 1) + k : ℕ) : ℝ) * η ^ 2 * (S.card : ℝ) := by
        have heq : (m + 1) + k = m + (k + 1) := by omega
        rw [heq]
        exact hlt
      exact ih (m + 1) es' hE' hlt'

theorem main : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1.H2 := by
  intro S f part val η Good hS hf hη hval_bd hval_const hstep
  let k : ℕ := ⌊1 / η ^ 2⌋₊ + 1
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hk_gt : 1 < (k : ℝ) * η ^ 2 := by
    have hfl : 1 / η ^ 2 < (k : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one (1 / η ^ 2)
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    exact (div_lt_iff₀ hη2).mp hfl
  have hlt : (S.card : ℝ) < ((0 + k : ℕ) : ℝ) * η ^ 2 * (S.card : ℝ) := by
    simp only [Nat.zero_add]
    nlinarith
  have hE0 : ((0 : ℕ) : ℝ) * η ^ 2 * (S.card : ℝ) ≤
      ∑ x ∈ S, (condExp S f (fun x (j : Fin 0) => part (Fin.elim0 j) x) x) ^ 2 := by
    simp only [Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ => sq_nonneg _
  exact energy_induction S hS f hf part val η hη Good hval_bd hval_const hstep
    k 0 Fin.elim0 hE0 hlt

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H2.main
