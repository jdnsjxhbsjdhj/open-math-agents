import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H1

open Finset
open scoped BigOperators

private def weight {ι : Type*} (E S : Finset ι) (p : ℝ) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

-- The exponential moment factors over the independent Bernoulli choices.
private theorem tail {ι : Type*} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ)
    (B : Finset (Finset ι)) (hB : B ⊆ E.powerset) (n D δ : ℝ)
    (hn : 0 < n) (hD : 0 < D) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 10000)
    (hp : δ / D ≤ 1) (hscale : 64 * n ≤ δ ^ 6 * D ^ 2)
    (ha : ∀ e ∈ E, 0 ≤ a e ∧ a e ≤ 4)
    (hmean : (δ / D) * (∑ e ∈ E, a e) ≤ 4 * δ * D)
    (hbad : ∀ S ∈ B, (δ / D) * (∑ e ∈ E, a e) + 1000 * δ ^ 2 * D ≤ ∑ e ∈ S, a e) :
    ∑ S ∈ B, weight E S (δ / D) ≤ 1 / (32 * n) := by
  classical
  let p := δ / D
  let μ := p * ∑ e ∈ E, a e
  let T := μ + 1000 * δ ^ 2 * D
  let x := δ ^ 3 * D
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hw (S : Finset ι) : 0 ≤ weight E S p := by unfold weight; positivity
  have hprod :
      (∑ S ∈ E.powerset, weight E S p * Real.exp (δ * ∑ e ∈ S, a e)) =
      ∏ e ∈ E, (p * Real.exp (δ * a e) + (1 - p)) := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), ← Real.exp_sum, ← Finset.mul_sum]
    unfold weight
    ring
  have hfactor (e : ι) (he : e ∈ E) :
      p * Real.exp (δ * a e) + (1 - p) ≤ Real.exp (p * (δ + 4 * δ ^ 2) * a e) := by
    obtain ⟨h0, h4⟩ := ha e he
    have hz : 0 ≤ δ * a e := by positivity
    have hz1 : δ * a e ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h4 hδ.le]
    have habs : |δ * a e| ≤ 1 := by simpa only [abs_of_nonneg hz] using hz1
    have hex := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    have hsq : (δ * a e) ^ 2 ≤ 4 * δ ^ 2 * a e := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ δ ^ 2 * a e from by positivity)
        (sub_nonpos.mpr h4)]
    have hb : Real.exp (δ * a e) ≤ 1 + (δ + 4 * δ ^ 2) * a e := by nlinarith only [hex, hsq]
    calc
      _ ≤ 1 + p * (δ + 4 * δ ^ 2) * a e := by
        nlinarith only [mul_le_mul_of_nonneg_left hb hp0]
      _ ≤ _ := by linarith only [Real.add_one_le_exp (p * (δ + 4 * δ ^ 2) * a e)]
  have hmgf :
      (∑ S ∈ E.powerset, weight E S p * Real.exp (δ * ∑ e ∈ S, a e)) ≤
      Real.exp ((δ + 4 * δ ^ 2) * μ) := by
    rw [hprod]
    have heq : (δ + 4 * δ ^ 2) * μ = ∑ e ∈ E, p * (δ + 4 * δ ^ 2) * a e := by
      unfold μ
      rw [← mul_assoc, mul_comm (δ + 4 * δ ^ 2) p, Finset.mul_sum]
    rw [heq, Real.exp_sum]
    exact Finset.prod_le_prod (fun e _ ↦ add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) hq0) hfactor
  have hgap : (δ + 4 * δ ^ 2) * μ ≤ δ * T - x := by
    have h := mul_le_mul_of_nonneg_left (show μ ≤ 4 * δ * D from hmean)
      (show 0 ≤ 4 * δ ^ 2 from by positivity)
    dsimp [T, x]
    nlinarith only [h, show 0 ≤ δ ^ 3 * D from by positivity]
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxt : 32 * n ≤ Real.exp x := by
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hxeq : x ^ 2 = δ ^ 6 * D ^ 2 := by dsimp [x]; ring
    rw [← hxeq] at hscale
    linarith only [hq, hscale, hx]
  calc
    (∑ S ∈ B, weight E S p) =
        Real.exp (-(δ * T)) * ∑ S ∈ B, (weight E S p * Real.exp (δ * T)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [← mul_assoc, mul_comm (Real.exp (-(δ * T))), mul_assoc,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (-(δ * T)) *
        ∑ S ∈ E.powerset, (weight E S p * Real.exp (δ * ∑ e ∈ S, a e)) := by
      refine mul_le_mul_of_nonneg_left (?_ : _ ≤ _) (Real.exp_pos _).le
      calc
        _ ≤ ∑ S ∈ B, weight E S p * Real.exp (δ * ∑ e ∈ S, a e) :=
          Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbad S hS) hδ.le)) (hw S)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB
          (fun S _ _ ↦ mul_nonneg (hw S) (Real.exp_pos _).le)
    _ ≤ Real.exp (-(δ * T)) * Real.exp ((δ + 4 * δ ^ 2) * μ) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ ≤ Real.exp (-x) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hgap])
    _ ≤ _ := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hxt


private def star {ι α : Type*} [DecidableEq α] (edge : ι → Finset α)
    (E : Finset ι) (v : α) : Finset ι :=
  E.filter fun e ↦ v ∈ edge e

private def touches {ι α : Type*} [DecidableEq α] (edge : ι → Finset α)
    (T : Finset ι) (e : ι) : Finset ι :=
  T.filter fun f ↦ ¬ Disjoint (edge f) (edge e)

private def loadWeight {ι α : Type*} [DecidableEq α] (edge : ι → Finset α)
    (E : Finset ι) (v : α) (e : ι) : ℕ :=
  if v ∈ edge e then 0 else (touches edge (star edge E v) e).card

private theorem touches_card_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (edge : ι → Finset α) (T : Finset ι) (e : ι) :
    (touches edge T e).card ≤ ∑ u ∈ edge e, (star edge T u).card := by
  refine le_trans (Finset.card_le_card
    (show touches edge T e ⊆ (edge e).biUnion (star edge T) from ?_)) Finset.card_biUnion_le
  intro f hf
  obtain ⟨hfT, hfd⟩ := Finset.mem_filter.mp hf
  rw [Finset.not_disjoint_iff] at hfd
  obtain ⟨u, huf, hue⟩ := hfd
  exact Finset.mem_biUnion.mpr ⟨u, hue, Finset.mem_filter.mpr ⟨hfT, huf⟩⟩

private theorem loadWeight_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (edge : ι → Finset α) (E : Finset ι) (v : α) (e : ι)
    (hfour : (edge e).card = 4)
    (hlinear : ∀ f g : ι, ∀ u w : α, u ≠ w →
      u ∈ edge f → w ∈ edge f → u ∈ edge g → w ∈ edge g → f = g) :
    loadWeight edge E v e ≤ 4 := by
  unfold loadWeight
  split_ifs with hv
  · norm_num
  · refine (touches_card_le edge (star edge E v) e).trans ?_
    calc
      _ ≤ ∑ _u ∈ edge e, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro u hu
        refine Finset.card_le_one.mpr fun f hf g hg ↦ ?_
        obtain ⟨hf', hfu⟩ := Finset.mem_filter.mp hf
        obtain ⟨hg', hgu⟩ := Finset.mem_filter.mp hg
        exact hlinear f g v u (by rintro rfl; exact hv hu)
          (Finset.mem_filter.mp hf').2 hfu (Finset.mem_filter.mp hg').2 hgu
      _ = 4 := by simpa

private theorem sum_loadWeight {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (edge : ι → Finset α) (E : Finset ι) (v : α) (U : ℝ)
    (hfour : ∀ f ∈ E, (edge f).card = 4)
    (hdeg : ∀ f ∈ E, ∀ u ∈ edge f, ((star edge E u).card : ℝ) ≤ U) :
    ∑ e ∈ E, (loadWeight edge E v e : ℝ) ≤ 3 * (star edge E v).card * U := by
  classical
  let T := star edge E v
  let F := E.filter fun e ↦ v ∉ edge e
  have hswap : ∑ e ∈ F, ((touches edge T e).card : ℝ) =
      ∑ f ∈ T, ((touches edge F f).card : ℝ) := by
    simp only [touches, Finset.natCast_card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro e _
    by_cases hd : Disjoint (edge f) (edge e)
    · simp [hd, disjoint_comm.mp hd]
    · have hd' : ¬ Disjoint (edge e) (edge f) := fun h ↦ hd (disjoint_comm.mp h)
      simp [hd, hd']
  have hcover (f : ι) (hf : f ∈ T) :
      ((touches edge F f).card : ℝ) ≤ 3 * U := by
    have hvf := (Finset.mem_filter.mp hf).2
    have hfE := (Finset.mem_filter.mp hf).1
    have hsub : touches edge F f ⊆ ((edge f).erase v).biUnion (star edge E) := by
      intro e he
      obtain ⟨heF, hd⟩ := Finset.mem_filter.mp he
      obtain ⟨heE, hev⟩ := Finset.mem_filter.mp heF
      obtain ⟨u, hue, huf⟩ := Finset.not_disjoint_iff.mp hd
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr
        ⟨by rintro rfl; exact hev hue, huf⟩, Finset.mem_filter.mpr ⟨heE, hue⟩⟩
    have hcount : ((edge f).erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hvf, hfour f hfE]
    calc
      _ ≤ ∑ u ∈ (edge f).erase v, ((star edge E u).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (edge f).erase v, U :=
        Finset.sum_le_sum fun u hu ↦ hdeg f hfE u (Finset.mem_erase.mp hu).2
      _ = _ := by simp [hcount]
  calc
    _ = ∑ e ∈ F, ((touches edge T e).card : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : v ∈ edge e <;> simp [loadWeight, he, T]
    _ = _ := hswap
    _ ≤ ∑ _f ∈ T, 3 * U := Finset.sum_le_sum hcover
    _ = _ := by simp [T]; ring

-- A surviving vertex loses incident edges only to marked edges that avoid it.
private theorem loss_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (edge : ι → Finset α) (E S I : Finset ι) (hIS : I ⊆ S) (v : α)
    (hv : v ∉ I.biUnion edge) :
    (star edge E v).card ≤
      (star edge (E.filter fun e ↦ Disjoint (edge e) (I.biUnion edge)) v).card +
        ∑ e ∈ S, loadWeight edge E v e := by
  let T := star edge E v
  let T' := star edge (E.filter fun e ↦ Disjoint (edge e) (I.biUnion edge)) v
  have hsub : T' ⊆ T := fun f hf ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
      (Finset.mem_filter.mp hf).2⟩
  have hcov : T \ T' ⊆ (S.filter fun e ↦ v ∉ edge e).biUnion (touches edge T) := by
    intro f hf
    obtain ⟨hfT, hfT'⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨hfE, hfv⟩ := Finset.mem_filter.mp hfT
    have hd : ¬ Disjoint (edge f) (I.biUnion edge) := fun h ↦
      hfT' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfE, h⟩, hfv⟩)
    obtain ⟨u, huf, huI⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨e, heI, hue⟩ := Finset.mem_biUnion.mp huI
    have hev : v ∉ edge e := fun h ↦ hv (Finset.mem_biUnion.mpr ⟨e, heI, h⟩)
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨hIS heI, hev⟩,
      Finset.mem_filter.mpr ⟨hfT, Finset.not_disjoint_iff.mpr ⟨u, huf, hue⟩⟩⟩
  have hcard := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  rw [Finset.card_sdiff_of_subset hsub, Finset.sum_filter] at hcard
  have heq : ∑ e ∈ S, (if v ∉ edge e then (touches edge T e).card else 0) =
      ∑ e ∈ S, loadWeight edge E v e := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : v ∈ edge e <;> simp [loadWeight, he, T]
  rw [heq] at hcard
  change T.card ≤ T'.card + ∑ e ∈ S, loadWeight edge E v e
  omega

private theorem lowerDegree {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]
    (edge : ι → Finset α) (E : Finset ι) (A : Finset α)
    (I : Finset ι → Finset ι) (hI : ∀ S, I S ⊆ S)
    (n : ℕ) (D Δ δ : ℝ) (hn : 0 < n) (hV : Fintype.card α = 4 * n)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 10000) (hΔ : 0 ≤ Δ) (hDΔ : 10 * Δ ≤ D)
    (hscale : (10 : ℝ) ^ 12 * n ≤ δ ^ 6 * D ^ 2)
    (hfour : ∀ e, (edge e).card = 4) (hE : ∀ e ∈ E, edge e ⊆ A)
    (hlinear : ∀ f g : ι, ∀ u w : α, u ≠ w →
      u ∈ edge f → w ∈ edge f → u ∈ edge g → w ∈ edge g → f = g)
    (hdeg : ∀ v ∈ A, D - Δ ≤ ((star edge E v).card : ℝ) ∧
      ((star edge E v).card : ℝ) ≤ D + Δ)
    (B : Finset (Finset ι)) (hB : B ⊆ E.powerset)
    (hbad : ∀ S ∈ B, ∃ v ∈ A, v ∉ (I S).biUnion edge ∧
      ((star edge (E.filter fun e ↦ Disjoint (edge e) ((I S).biUnion edge)) v).card : ℝ) <
        D * (1 - 3 * δ) - (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D)) :
    ∑ S ∈ B, weight E S (δ / D) ≤ 1 / 8 := by
  classical
  let p := δ / D
  let L := D * (1 - 3 * δ) - (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD0 : 0 ≤ D := by linarith only [hDΔ, hΔ]
  have hD1 : 1 ≤ D := by
    by_contra! hlt
    have hd : D ^ 2 ≤ 1 := pow_le_one₀ hD0 hlt.le
    have hδ' : δ ^ 6 ≤ 1 := pow_le_one₀ hδ.le (by linarith only [hδmax])
    have h := mul_le_mul hδ' hd (sq_nonneg D) (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [hscale, hn1, h]
  have hD : 0 < D := by linarith only [hD1]
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp : p ≤ 1 := (div_le_one hD).mpr (by linarith only [hD1, hδmax])
  have hscale' : 64 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 := by
    linarith only [hscale, hn']
  have hpD : p * D = δ := div_mul_cancel₀ δ hD.ne'
  have hpU : p * (D + Δ) ≤ (11 / 10 : ℝ) * δ := by
    have h := mul_le_mul_of_nonneg_left (show D + Δ ≤ (11 / 10 : ℝ) * D from by
      linarith only [hDΔ]) hp0
    calc
      _ ≤ p * ((11 / 10 : ℝ) * D) := h
      _ = _ := by rw [mul_left_comm, hpD]
  have hfactor : 0 ≤ 1 - 3 * p * (D + Δ) := by
    linarith only [show 3 * p * (D + Δ) = 3 * (p * (D + Δ)) from by ring, hpU, hδmax]
  let F (v : α) := B.filter fun S ↦ v ∈ A ∧ v ∉ (I S).biUnion edge ∧
    ((star edge (E.filter fun e ↦ Disjoint (edge e) ((I S).biUnion edge)) v).card : ℝ) < L
  have hbound (v : α) : ∑ S ∈ F v, weight E S p ≤ 1 / (32 * (n : ℝ)) := by
    by_cases hv : v ∈ A
    · let a := fun e ↦ (loadWeight edge E v e : ℝ)
      let d : ℝ := (star edge E v).card
      let μ := p * ∑ e ∈ E, a e
      have hμ : μ ≤ 3 * d * (p * (D + Δ)) := by
        have hsum := sum_loadWeight edge E v (D + Δ) (fun e _ ↦ hfour e)
          (fun e he u hu ↦ (hdeg u (hE e he hu)).2)
        calc
          _ ≤ p * (3 * d * (D + Δ)) := mul_le_mul_of_nonneg_left hsum hp0
          _ = _ := by ring
      have hmean : μ ≤ 4 * δ * D := by
        have hd0 : 0 ≤ d := by dsimp [d]; positivity
        have hd : d ≤ (11 / 10 : ℝ) * D := by linarith only [(hdeg v hv).2, hDΔ]
        have h := mul_le_mul hd hpU (mul_nonneg hp0 (by linarith only [hD0, hΔ]))
          (show 0 ≤ (11 / 10 : ℝ) * D from by positivity)
        nlinarith only [hμ, h, show 0 ≤ δ * D from by positivity,
          show (11 / 10 : ℝ) * D * (11 / 10 * δ) = 121 / 100 * (δ * D) from by ring]
      have hmargin : L + μ + 1000 * δ ^ 2 * D ≤ d := by
        have h := mul_le_mul_of_nonneg_right (hdeg v hv).1 hfactor
        have hid : (D - Δ) * (1 - 3 * p * (D + Δ)) =
            D * (1 - 3 * δ) - Δ + 3 * δ * Δ * (Δ / D) := by
          dsimp [p]
          field_simp
          <;> ring
        rw [hid] at h
        dsimp [L]
        nlinarith only [h, hμ, show 0 ≤ δ * Δ * (Δ / D) from by positivity,
          show 0 ≤ δ ^ 2 * D from by positivity]
      refine tail E a (F v) ((Finset.filter_subset _ _).trans hB) n D δ hn' hD hδ hδmax
        hp hscale' (fun e _ ↦ ⟨by dsimp [a]; positivity, ?_⟩) hmean ?_
      · dsimp only [a]
        exact_mod_cast loadWeight_le edge E v e (hfour e) hlinear
      · intro S hS
        have hs := (Finset.mem_filter.mp hS).2
        have hl := loss_le edge E S (I S) (hI S) v hs.2.1
        have hl' : d ≤ ((star edge (E.filter fun e ↦ Disjoint (edge e)
            ((I S).biUnion edge)) v).card : ℝ) + ∑ e ∈ S, a e := by
          dsimp only [d, a]
          exact_mod_cast hl
        linarith only [hl', hs.2.2, hmargin]
    · simp [F, hv]
  have hnonneg (S : Finset ι) : 0 ≤ weight E S p := by
    unfold weight
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp) _)
  calc
    _ ≤ ∑ S ∈ B, ∑ v : α, if S ∈ F v then weight E S p else 0 := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨v, hv, hI', hL⟩ := hbad S hS
      have hvF : S ∈ F v := Finset.mem_filter.mpr ⟨hS, hv, hI', hL⟩
      simpa only [if_pos hvF] using
        (Finset.single_le_sum (f := fun v ↦ if S ∈ F v then weight E S p else 0)
          (fun u _ ↦ by split_ifs <;> first | exact hnonneg S | exact le_rfl)
          (Finset.mem_univ v))
    _ = ∑ v : α, ∑ S ∈ F v, weight E S p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      simp only [F, Finset.mem_filter, hS, true_and]
    _ ≤ ∑ _v : α, 1 / (32 * (n : ℝ)) := Finset.sum_le_sum fun v _ ↦ hbound v
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hV, Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul]
      field_simp
      <;> ring
private def castFin {n : ℕ} (r : Fin n) : ZMod n := (r.val : ZMod n)

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n := castFin p.2 - castFin p.1

private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n := castFin p.2 + castFin p.1

private theorem castFin_inj {n : ℕ} {r s : Fin n} : castFin r = castFin s ↔ r = s := by
  refine ⟨?_, fun h ↦ congrArg castFin h⟩
  intro h
  apply Fin.ext
  simpa only [castFin, ZMod.val_natCast_of_lt r.isLt, ZMod.val_natCast_of_lt s.isLt]
    using congrArg ZMod.val h

private def coord {n : ℕ} (p : Fin n × Fin n) : Fin 4 → ZMod n :=
  ![castFin p.1, castFin p.2, dm p, dp p]

private def boardEdge {n : ℕ} (p : Fin n × Fin n) : Finset (Fin 4 × ZMod n) :=
  univ.image fun i ↦ (i, coord p i)

private theorem boardEdge_mem {n : ℕ} (p : Fin n × Fin n) (i : Fin 4) (x : ZMod n) :
    (i, x) ∈ boardEdge p ↔ coord p i = x := by
  simp [boardEdge, Prod.mk.injEq]

private theorem boardEdge_card {n : ℕ} (p : Fin n × Fin n) : (boardEdge p).card = 4 := by
  unfold boardEdge
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
  simp

private theorem boardEdge_linear {n : ℕ} (hn : Odd n) (f g : Fin n × Fin n)
    (u w : Fin 4 × ZMod n) (huw : u ≠ w)
    (huf : u ∈ boardEdge f) (hwf : w ∈ boardEdge f)
    (hug : u ∈ boardEdge g) (hwg : w ∈ boardEdge g) : f = g := by
  obtain ⟨i, x⟩ := u
  obtain ⟨j, y⟩ := w
  rw [boardEdge_mem] at huf hwf hug hwg
  have hij : i ≠ j := by
    rintro rfl
    exact huw (Prod.ext rfl (huf.symm.trans hwf))
  have hi := huf.trans hug.symm
  have hj := hwf.trans hwg.symm
  have htwice (a b : ZMod n) (h : a + a = b + b) : a = b := by
    have hab : (a - b) + (a - b) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hn).mp hab)
  have hcast :
      castFin f.1 = castFin g.1 ∧ castFin f.2 = castFin g.2 := by
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      simp [coord, dm, dp] at hi hj <;>
      constructor <;>
      first
      | assumption
      | linear_combination hi + hj
      | linear_combination hi - hj
      | linear_combination hj - hi
      | linear_combination -hi + hj
      | apply htwice <;> first
        | linear_combination hi + hj
        | linear_combination hi - hj
        | linear_combination hj - hi
  exact Prod.ext (castFin_inj.mp hcast.1) (castFin_inj.mp hcast.2)

private def reserves {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Fin 4 → Finset (ZMod n) :=
  ![R.image castFin, C.image castFin, M, P]

private def active {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Finset (Fin 4 × ZMod n) :=
  univ.filter fun v ↦ v.2 ∉ reserves R C M P v.1

private def av {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (p : Fin n × Fin n) : Prop :=
  p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P

private instance {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (p : Fin n × Fin n) : Decidable (av R C M P p) := inferInstanceAs
  (Decidable (p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P))

private def board {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Finset (Fin n × Fin n) :=
  univ.filter (av R C M P)

private theorem mem_cast_image {n : ℕ} (R : Finset (Fin n)) (r : Fin n) :
    castFin r ∈ R.image castFin ↔ r ∈ R := by
  simp [castFin_inj]

private theorem mem_active {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (i : Fin 4) (x : ZMod n) :
    (i, x) ∈ active R C M P ↔ x ∉ reserves R C M P i := by
  simp [active]

private theorem mem_board {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (p : Fin n × Fin n) : p ∈ board R C M P ↔ boardEdge p ⊆ active R C M P := by
  simp only [board, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp v hv
    obtain ⟨i, x⟩ := v
    rw [boardEdge_mem] at hv
    subst x
    rw [mem_active]
    fin_cases i
    · change castFin p.1 ∉ R.image castFin
      exact (not_congr (mem_cast_image R p.1)).mpr hp.1
    · change castFin p.2 ∉ C.image castFin
      exact (not_congr (mem_cast_image C p.2)).mpr hp.2.1
    · simpa [coord, reserves] using hp.2.2.1
    · simpa [coord, reserves] using hp.2.2.2
  · intro h
    have hh (i : Fin 4) : coord p i ∉ reserves R C M P i :=
      (mem_active R C M P i (coord p i)).mp (h ((boardEdge_mem p i _).mpr rfl))
    exact ⟨(not_congr (mem_cast_image R p.1)).mp (hh 0),
      (not_congr (mem_cast_image C p.2)).mp (hh 1),
      by simpa [coord, reserves] using hh 2, by simpa [coord, reserves] using hh 3⟩

private theorem active_after {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (I : Finset (Fin n × Fin n)) (v : Fin 4 × ZMod n) :
    v ∈ active (R ∪ I.image Prod.fst) (C ∪ I.image Prod.snd)
        (M ∪ I.image dm) (P ∪ I.image dp) ↔
      v ∈ active R C M P ∧ v ∉ I.biUnion boardEdge := by
  obtain ⟨i, x⟩ := v
  simp only [mem_active, Finset.mem_biUnion, boardEdge_mem]
  have heq : reserves (R ∪ I.image Prod.fst) (C ∪ I.image Prod.snd)
      (M ∪ I.image dm) (P ∪ I.image dp) i =
      reserves R C M P i ∪ I.image (fun p ↦ coord p i) := by
    fin_cases i <;> simp [reserves, coord, Finset.image_union, Finset.image_image, Function.comp_def]
  rw [heq, Finset.mem_union, Finset.mem_image]
  exact not_or

private theorem board_after {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (I : Finset (Fin n × Fin n)) :
    board (R ∪ I.image Prod.fst) (C ∪ I.image Prod.snd) (M ∪ I.image dm) (P ∪ I.image dp) =
      (board R C M P).filter fun e ↦ Disjoint (boardEdge e) (I.biUnion boardEdge) := by
  ext e
  simp only [Finset.mem_filter, mem_board, Finset.subset_iff, active_after, Finset.disjoint_left]
  constructor
  · intro h
    exact ⟨fun v hv ↦ (h hv).1, fun v hv ↦ (h hv).2⟩
  · rintro ⟨h, hd⟩ v hv
    exact ⟨h hv, hd hv⟩

private theorem star_row {n : ℕ} (E : Finset (Fin n × Fin n)) (r : Fin n) :
    (star boardEdge E (0, castFin r)).card = (univ.filter fun c ↦ (r, c) ∈ E).card := by
  have hi : Function.Injective (fun c : Fin n ↦ (r, c)) := fun _ _ h ↦ congrArg Prod.snd h
  rw [← Finset.card_image_of_injective _ hi]
  congr 1
  ext p
  rcases p with ⟨r', c⟩
  simp [star, boardEdge_mem, coord, castFin_inj, Prod.mk.injEq]
  aesop

private theorem star_col {n : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n) :
    (star boardEdge E (1, castFin c)).card = (univ.filter fun r ↦ (r, c) ∈ E).card := by
  have hi : Function.Injective (fun r : Fin n ↦ (r, c)) := fun _ _ h ↦ congrArg Prod.fst h
  rw [← Finset.card_image_of_injective _ hi]
  congr 1
  ext p
  rcases p with ⟨r, c'⟩
  simp [star, boardEdge_mem, coord, castFin_inj, Prod.mk.injEq]
  aesop

private theorem star_diag_minus {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (x : ZMod n) :
    star boardEdge (board R C M P) (2, x) =
      univ.filter fun p ↦ av R C M P p ∧ dm p = x := by
  ext p
  simp [star, board, boardEdge_mem, coord]

private theorem star_diag_plus {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (x : ZMod n) :
    star boardEdge (board R C M P) (3, x) =
      univ.filter fun p ↦ av R C M P p ∧ dp p = x := by
  ext p
  simp [star, board, boardEdge_mem, coord]

private def asFin {n : ℕ} [NeZero n] (x : ZMod n) : Fin n := ⟨x.val, ZMod.val_lt x⟩

private theorem cast_asFin {n : ℕ} [NeZero n] (x : ZMod n) : castFin (asFin x) = x :=
  ZMod.natCast_zmod_val x

private theorem star_le_n {n : ℕ} [NeZero n] (hodd : Odd n) (E : Finset (Fin n × Fin n))
    (v : Fin 4 × ZMod n) : (star boardEdge E v).card ≤ n := by
  obtain ⟨i, x⟩ := v
  obtain ⟨r, rfl⟩ : ∃ r, castFin r = x := ⟨asFin x, cast_asFin x⟩
  suffices (star boardEdge E (i, castFin r)).card ≤ (univ : Finset (Fin n)).card by
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  fin_cases i
  · change (star boardEdge E (0, castFin r)).card ≤ _
    rw [star_row]
    exact Finset.card_filter_le _ _
  · change (star boardEdge E (1, castFin r)).card ≤ _
    rw [star_col]
    exact Finset.card_filter_le _ _
  · refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
    intro f hf g hg hfg
    exact boardEdge_linear hodd f g (0, castFin f.1) (2, castFin r)
      (fun h ↦ (by decide +kernel : (0 : Fin 4) ≠ 2) (congrArg Prod.fst h))
      ((boardEdge_mem _ _ _).mpr rfl) (Finset.mem_filter.mp hf).2
      ((boardEdge_mem _ _ _).mpr (congrArg castFin hfg.symm)) (Finset.mem_filter.mp hg).2
  · refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
    intro f hf g hg hfg
    exact boardEdge_linear hodd f g (0, castFin f.1) (3, castFin r)
      (fun h ↦ (by decide +kernel : (0 : Fin 4) ≠ 3) (congrArg Prod.fst h))
      ((boardEdge_mem _ _ _).mpr rfl) (Finset.mem_filter.mp hf).2
      ((boardEdge_mem _ _ _).mpr (congrArg castFin hfg.symm)) (Finset.mem_filter.mp hg).2

private def degreeBounds {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (lo hi : ℝ) : Prop :=
  (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ x ∉ M, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dm p = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ u ∉ P, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dp p = u).card : ℝ); lo ≤ d ∧ d ≤ hi)

private theorem degreeBounds_iff {n : ℕ} [NeZero n] (R C : Finset (Fin n))
    (M P : Finset (ZMod n)) (lo hi : ℝ) :
    degreeBounds R C M P lo hi ↔ ∀ v ∈ active R C M P,
      lo ≤ ((star boardEdge (board R C M P) v).card : ℝ) ∧
        ((star boardEdge (board R C M P) v).card : ℝ) ≤ hi := by
  have hr (r : Fin n) : (0, castFin r) ∈ active R C M P ↔ r ∉ R := by
    rw [mem_active]
    exact not_congr (mem_cast_image R r)
  have hc (c : Fin n) : (1, castFin c) ∈ active R C M P ↔ c ∉ C := by
    rw [mem_active]
    exact not_congr (mem_cast_image C c)
  have hm (x : ZMod n) : (2, x) ∈ active R C M P ↔ x ∉ M := by simp [mem_active, reserves]
  have hp (x : ZMod n) : (3, x) ∈ active R C M P ↔ x ∉ P := by simp [mem_active, reserves]
  have hrow (r : Fin n) :
      (star boardEdge (board R C M P) (0, castFin r)).card =
      (univ.filter fun c ↦ av R C M P (r, c)).card := by
    simp [star_row, board]
  have hcol (c : Fin n) :
      (star boardEdge (board R C M P) (1, castFin c)).card =
      (univ.filter fun r ↦ av R C M P (r, c)).card := by
    simp [star_col, board]
  constructor
  · rintro ⟨hR, hC, hM, hP⟩ ⟨i, x⟩ hv
    fin_cases i
    · rw [← cast_asFin x] at hv ⊢
      change lo ≤ ((star boardEdge (board R C M P) (0, castFin (asFin x))).card : ℝ) ∧
        ((star boardEdge (board R C M P) (0, castFin (asFin x))).card : ℝ) ≤ hi
      rw [hrow]
      exact hR _ ((hr _).mp hv)
    · rw [← cast_asFin x] at hv ⊢
      change lo ≤ ((star boardEdge (board R C M P) (1, castFin (asFin x))).card : ℝ) ∧
        ((star boardEdge (board R C M P) (1, castFin (asFin x))).card : ℝ) ≤ hi
      rw [hcol]
      exact hC _ ((hc _).mp hv)
    · change lo ≤ ((star boardEdge (board R C M P) (2, x)).card : ℝ) ∧
        ((star boardEdge (board R C M P) (2, x)).card : ℝ) ≤ hi
      rw [star_diag_minus]
      exact hM _ ((hm _).mp hv)
    · change lo ≤ ((star boardEdge (board R C M P) (3, x)).card : ℝ) ∧
        ((star boardEdge (board R C M P) (3, x)).card : ℝ) ≤ hi
      rw [star_diag_plus]
      exact hP _ ((hp _).mp hv)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hv
      simpa only [hrow] using h (0, castFin r) ((hr r).mpr hv)
    · intro c hv
      simpa only [hcol] using h (1, castFin c) ((hc c).mpr hv)
    · intro x hv
      simpa only [star_diag_minus] using h (2, x) ((hm x).mpr hv)
    · intro x hv
      simpa only [star_diag_plus] using h (3, x) ((hp x).mpr hv)
end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H1

open Finset
open OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1.H1
  intro n m AR AC AM AP D Δ δ
  dsimp only
  intro hodd _ _ _ _ _ hδ hδmax hΔ hDΔ _ hscale hdeg B hB hbad
  have hn : 0 < n := hodd.pos
  have : NeZero n := ⟨hn.ne'⟩
  let I (S : Finset (Fin n × Fin n)) := S.filter fun p ↦
    ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
  have hI (S : Finset (Fin n × Fin n)) : I S ⊆ S := Finset.filter_subset _ _
  let E := board AR AC AM AP
  let A := active AR AC AM AP
  have hV : Fintype.card (Fin 4 × ZMod n) = 4 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hdeg' : degreeBounds AR AC AM AP (D - Δ) (D + Δ) := hdeg
  change B ⊆ E.powerset at hB
  change ∑ S ∈ B, weight E S (δ / D) ≤ 1 / 8
  refine lowerDegree boardEdge E A I hI n D Δ δ hn hV hδ hδmax hΔ hDΔ hscale
    boardEdge_card (fun e he ↦ (mem_board AR AC AM AP e).mp he) (boardEdge_linear hodd)
    ((degreeBounds_iff AR AC AM AP _ _).mp hdeg') B hB ?_
  intro S hS
  by_contra! hgood
  apply hbad S hS
  change degreeBounds (AR ∪ (I S).image Prod.fst) (AC ∪ (I S).image Prod.snd)
    (AM ∪ (I S).image dm) (AP ∪ (I S).image dp) _ _
  rw [degreeBounds_iff]
  intro v hv
  obtain ⟨hvA, hvI⟩ := (active_after AR AC AM AP (I S) v).mp hv
  rw [board_after]
  exact ⟨hgood v hvA hvI, by exact_mod_cast star_le_n hodd _ v⟩
