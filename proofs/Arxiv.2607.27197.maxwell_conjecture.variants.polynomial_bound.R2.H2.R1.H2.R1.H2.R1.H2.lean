import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Prove H2: any finite nonempty set S disjoint from n charge sites has a
site-free open ball centered at a point of S that captures at least a 1/(K*n)
fraction of S, via a finite angular cover of the unit sphere in R^3.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H2

open scoped BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma exists_sphere_cover :
    ∃ (K : ℕ) (u : Fin K → E), 0 < K ∧
      ∀ v : E, ‖v‖ = 1 → ∃ i, dist v (u i) < (1 : ℝ) / 3 := by
  classical
  have hCompact : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall (0 : E) 1
  obtain ⟨T, _, hTfin, hcov⟩ := hCompact.finite_cover_balls (show 0 < (1 : ℝ) / 3 by norm_num)
  letI : Fintype T := hTfin.fintype
  let e := Fintype.equivFin T
  have hmem (v : E) (hv : v ∈ Metric.closedBall (0 : E) 1) :
      ∃ t : T, dist v (t : E) < (1 : ℝ) / 3 := by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcov hv)
    obtain ⟨htT, hball⟩ := Set.mem_iUnion.mp ht
    exact ⟨⟨t, htT⟩, hball⟩
  obtain ⟨t0, _⟩ := hmem 0 (by simp)
  letI : Nonempty T := ⟨t0⟩
  refine ⟨Fintype.card T, fun i => (e.symm i : E), Fintype.card_pos, ?_⟩
  intro v hv
  obtain ⟨t, ht⟩ := hmem v (by simp [Metric.mem_closedBall, hv])
  exact ⟨e t, by simpa using ht⟩

private noncomputable def unitDir (p x : E) : E :=
  ‖x - p‖⁻¹ • (x - p)

private lemma norm_unitDir {p x : E} (h : 0 < dist x p) : ‖unitDir p x‖ = 1 := by
  have hn : 0 < ‖x - p‖ := by simpa [dist_eq_norm] using h
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private lemma dist_lt_of_same_cone {p x y : E}
    (hx : 0 < dist x p) (hy : 0 < dist y p) (hle : dist y p ≤ dist x p)
    (hang : dist (unitDir p x) (unitDir p y) < 1) :
    dist y x < dist x p := by
  let r := ‖x - p‖
  let s := ‖y - p‖
  let u := unitDir p x
  let v := unitDir p y
  have hr : 0 < r := by simpa [r, dist_eq_norm] using hx
  have hs : 0 < s := by simpa [s, dist_eq_norm] using hy
  have hsr : s ≤ r := by simpa [r, s, dist_eq_norm] using hle
  have hu : ‖u‖ = 1 := norm_unitDir hx
  have huv : ‖v - u‖ < 1 := by simpa [dist_eq_norm, u, v, norm_sub_rev] using hang
  have hxu : r • u = x - p := by
    dsimp [u, r, unitDir]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hyv : s • v = y - p := by
    dsimp [v, s, unitDir]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsplit : y - x = (s - r) • u + s • (v - u) := by
    rw [sub_smul, smul_sub, hxu, hyv]
    abel
  rw [dist_eq_norm, hsplit]
  change ‖(s - r) • u + s • (v - u)‖ < r
  calc
    ‖(s - r) • u + s • (v - u)‖ ≤ ‖(s - r) • u‖ + ‖s • (v - u)‖ := norm_add_le _ _
    _ = (r - s) + s * ‖v - u‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
        abs_of_nonpos (sub_nonpos.mpr hsr), hu, mul_one, neg_sub]
    _ < r := by nlinarith [mul_lt_mul_of_pos_left huv hs]

private lemma ball_from_partition {K n : ℕ} (T : Finset E) (hT : T.Nonempty)
    (a : Fin n → E) (label : E → Fin K) (nearest : E → Fin n)
    (hpair : ∀ x ∈ T, ∀ y ∈ T, label x = label y → nearest x = nearest y →
      dist y (a (nearest y)) ≤ dist x (a (nearest x)) → dist y x < dist x (a (nearest x))) :
    ∃ x ∈ T, ∃ ρ : ℝ, 0 < ρ ∧ ρ < dist x (a (nearest x)) ∧
      T.card ≤ (K * n) * (T.filter (fun y => dist y x < ρ)).card := by
  classical
  let key (x : E) : Fin K × Fin n := (label x, nearest x)
  let bins : Finset (Fin K × Fin n) := Finset.univ
  let fiber (b : Fin K × Fin n) := T.filter (fun y => key y = b)
  have hTpos : 0 < T.card := Finset.card_pos.mpr hT
  obtain ⟨x0, _⟩ := hT
  have hbins : bins.Nonempty := ⟨key x0, Finset.mem_univ _⟩
  obtain ⟨b, _, hbmax⟩ := Finset.exists_max_image bins (fun b => (fiber b).card) hbins
  have hcard : T.card ≤ (K * n) * (fiber b).card := by
    calc
      T.card = ∑ i ∈ bins, (fiber i).card :=
        Finset.card_eq_sum_card_fiberwise (f := key) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _i ∈ bins, (fiber b).card := Finset.sum_le_sum hbmax
      _ = (K * n) * (fiber b).card := by simp [bins]
  have hfb : (fiber b).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, mul_zero] at hcard
    exact (not_le_of_gt hTpos) hcard
  let rad (z : E) := dist z (a (nearest z))
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image (fiber b) rad hfb
  have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
  have hdist (y : E) (hy : y ∈ fiber b) : dist y x < rad x := by
    have hy' := Finset.mem_filter.mp hy
    have hx' := Finset.mem_filter.mp hx
    have he : key x = key y := hx'.2.trans hy'.2.symm
    exact hpair x hxT y hy'.1 (congrArg Prod.fst he) (congrArg Prod.snd he) (hxmax y hy)
  obtain ⟨y0, hy0, hymax⟩ := Finset.exists_max_image (fiber b) (fun y => dist y x) hfb
  have hlt := hdist y0 hy0
  obtain ⟨ρ, hρ, hρr⟩ := exists_between hlt
  refine ⟨x, hxT, ρ, lt_of_le_of_lt dist_nonneg hρ, hρr, hcard.trans ?_⟩
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (hymax y hy).trans_lt hρ⟩

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H2

open OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  obtain ⟨K, u, hK, hu⟩ := exists_sphere_cover
  refine ⟨K, hK, ?_⟩
  intro n hn2 a S hfin hne hS
  have hn : 0 < n := by omega
  have hN : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hMin (x : E) : ∃ i : Fin n, ∀ j : Fin n, dist x (a i) ≤ dist x (a j) := by
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => dist x (a j)) hN
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose nearest hnearest using hMin
  have hpos (x : E) (hx : x ∈ S) : 0 < dist x (a (nearest x)) := by
    apply dist_pos.mpr
    intro he
    exact hS hx ⟨nearest x, he.symm⟩
  let label (x : E) : Fin K :=
    if hx : x ∈ S then (hu _ (norm_unitDir (hpos x hx))).choose else ⟨0, hK⟩
  have hcov (x : E) (hx : x ∈ S) : dist (unitDir (a (nearest x)) x) (u (label x)) < 1 / 3 := by
    simpa only [label, dif_pos hx] using (hu _ (norm_unitDir (hpos x hx))).choose_spec
  let T := hfin.toFinset
  have hT (x : E) : x ∈ T ↔ x ∈ S := hfin.mem_toFinset
  have hneT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (hT x).mpr hx⟩
  obtain ⟨c, hcT, r, hr, hclear, hcard⟩ := ball_from_partition T hneT a label nearest (by
    intro x hx y hy hl hp hrad
    have hxS := (hT x).mp hx
    have hyS := (hT y).mp hy
    have h1 := hcov x hxS
    have h2 := hcov y hyS
    rw [← hp, ← hl] at h2
    rw [← hp] at hrad
    have htri := dist_triangle (unitDir (a (nearest x)) x) (u (label x))
      (unitDir (a (nearest x)) y)
    rw [dist_comm (u (label x))] at htri
    have hypos := hpos y hyS
    rw [← hp] at hypos
    exact dist_lt_of_same_cone (hpos x hxS) hypos hrad (by linarith))
  refine ⟨c, r, (hT c).mp hcT, hr, fun j => hclear.trans_le (hnearest c j), ?_⟩
  have hcoe : (↑(T.filter (fun y => dist y c < r)) : Set E) = S ∩ Metric.ball c r := by
    ext y
    simp [T, Metric.mem_ball]
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, hfin.encard_eq_coe_toFinset_card]
  exact_mod_cast hcard
