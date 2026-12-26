import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H1

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

private abbrev simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    Set (GeomReal m T) :=
  {x | ∀ v, x.1 v ≠ 0 → v ∈ t}

private abbrev IsInteriorVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

private abbrev IsBoundaryVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 2 ≤ d) (pth : Fin d → Fin m),
    Function.Injective pth ∧ (∀ k, pth k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ (k : ℕ) (hk : k + 1 < d),
        t = {v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩})

private abbrev IsSurfaceComplex (m : ℕ) (T : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ T, t.card = 3) ∧
  ∀ v : Fin m, IsInteriorVertex T v ∨ IsBoundaryVertex T v

private abbrev IsBoundaryEdge {m : ℕ} (T : Finset (Finset (Fin m))) (e : Finset (Fin m)) : Prop :=
  e.card = 2 ∧ (T.filter (fun t => e ⊆ t)).card = 1

private abbrev IsTriangulatedSubsurface (M : Type) [TopologicalSpace M]
    (m : ℕ) (T : Finset (Finset (Fin m))) (f : GeomReal m T → M) : Prop :=
  IsSurfaceComplex m T ∧
  Topology.IsEmbedding f ∧
  ∀ (e : Finset (Fin m)), IsBoundaryEdge T e →
    ∀ x : GeomReal m T, (∀ v, x.1 v ≠ 0 → v ∈ e) → f x ∉ interior (Set.range f)

private lemma isCompact_geomReal (m : ℕ) (T : Finset (Finset (Fin m))) :
    CompactSpace (GeomReal m T) := by
  let S : Set (Fin m → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}
  have hS_sub : S ⊆ stdSimplex ℝ (Fin m) := fun x hx => ⟨hx.1, hx.2.1⟩
  have hS_closed : IsClosed S := by
    have h1 : S = stdSimplex ℝ (Fin m) ∩
        ⋃ t ∈ (T : Set (Finset (Fin m))), ⋂ (v : Fin m) (_ : v ∉ t), {x : Fin m → ℝ | x v = 0} := by
      ext x
      simp only [S, stdSimplex, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_coe]
      constructor
      · rintro ⟨h0, h1, t, ht, hsupp⟩
        refine ⟨⟨h0, h1⟩, t, ht, fun v hv => ?_⟩
        by_contra hne
        exact hv (hsupp v hne)
      · rintro ⟨⟨h0, h1⟩, t, ht, hzero⟩
        refine ⟨h0, h1, t, ht, fun v hne => ?_⟩
        by_contra hv
        exact hne (hzero v hv)
    rw [h1]
    refine (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin m)).inter ?_
    exact T.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  exact isCompact_iff_compactSpace.mp
    ((isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin m)).of_isClosed_subset hS_closed hS_sub)

private lemma triple_perm_yzx {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {y, z, x} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triple_perm_zyx {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {z, y, x} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma card_three_eq {α : Type*} [DecidableEq α] {t : Finset α} (ht : t.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  obtain ⟨a, s₁, ha, rfl, hs₁⟩ := Finset.card_eq_succ.mp ht
  obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hs₁
  have hab : a ≠ b := fun h => ha (by simp [h])
  have hac : a ≠ c := fun h => ha (by simp [h])
  exact ⟨a, b, c, hab, hac, hbc, rfl⟩

private lemma edge_triangles_one_or_two {m : ℕ} {T : Finset (Finset (Fin m))}
    (hS : IsSurfaceComplex m T) {e : Finset (Fin m)}
    (he2 : e.card = 2) (hex : ∃ t ∈ T, e ⊆ t) :
    (T.filter (fun t => e ⊆ t)).card = 1 ∨ (T.filter (fun t => e ⊆ t)).card = 2 := by
  classical
  obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp he2
  obtain ⟨t₀, ht₀T, ht₀sub⟩ := hex
  have hu₀ : u ∈ t₀ := ht₀sub (by simp)
  have hw₀ : w ∈ t₀ := ht₀sub (by simp)
  rcases hS.2 u with ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ | ⟨d, hd, pth, hpth_inj, hpth_ne, hlink⟩
  · right
    obtain ⟨k₀, hk₀⟩ := (hlink t₀).mp ⟨ht₀T, hu₀⟩
    have hw_in : w = cyc k₀ ∨ w = cyc ⟨(k₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
      have : w ∈ ({u, cyc k₀, cyc ⟨(k₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m)) :=
        hk₀ ▸ hw₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h2 | h3
      · exact absurd h1.symm huw
      · exact Or.inl h2
      · exact Or.inr h3
    obtain ⟨j, hj⟩ : ∃ j : Fin d, cyc j = w := by
      rcases hw_in with h | h
      · exact ⟨k₀, h.symm⟩
      · exact ⟨⟨(k₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩, h.symm⟩
    let j_next : Fin d := ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    let j_prev : Fin d := ⟨(j.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
    have hj_prev_next : (j_prev.val + 1) % d = j.val := by
      dsimp only [j_prev]
      have hjlt : j.val < d := j.isLt
      by_cases h0 : j.val = 0
      · rw [h0]; simp only [zero_add]
        rw [Nat.mod_eq_of_lt (by omega : d - 1 < d), Nat.sub_add_cancel (by omega : 1 ≤ d),
          Nat.mod_self]
      · rw [show j.val + d - 1 = d + (j.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : j.val - 1 < d), Nat.sub_add_cancel (by omega : 1 ≤ j.val),
          Nat.mod_eq_of_lt hjlt]
    have hj_ne : j_next ≠ j_prev := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [j_next, j_prev] at hv
      have hjlt := j.isLt
      by_cases h0 : j.val = 0
      · rw [h0] at hv; simp only [zero_add] at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt (by omega : d - 1 < d)] at hv
        omega
      · by_cases h1 : j.val + 1 = d
        · rw [h1, Nat.mod_self, show j.val + d - 1 = d + (j.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.val - 1 < d)] at hv
          omega
        · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < d),
            show j.val + d - 1 = d + (j.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.val - 1 < d)] at hv
          omega
    let t₁ : Finset (Fin m) := {u, cyc j, cyc j_next}
    let t₂ : Finset (Fin m) := {u, cyc j_prev, cyc j}
    have ht₁₂_ne : t₁ ≠ t₂ := by
      intro heq
      have hmem : cyc j_next ∈ t₂ := by rw [← heq]; simp [t₁]
      simp only [t₂, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hcyc_ne j_next h1
      · exact hj_ne (hcyc_inj h2)
      · have hv := congrArg Fin.val (hcyc_inj h3)
        dsimp only [j_next] at hv
        have hjlt := j.isLt
        by_cases h1 : j.val + 1 = d
        · rw [h1, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < d)] at hv; omega
    have hfilt : T.filter (fun t => ({u, w} : Finset (Fin m)) ⊆ t) = {t₁, t₂} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨htT, hsub⟩
        have hut : u ∈ t := hsub (by simp)
        have hwt : w ∈ t := hsub (by simp)
        obtain ⟨k, rfl⟩ := (hlink t).mp ⟨htT, hut⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
        rcases hwt with h1 | h2 | h3
        · exact absurd h1.symm huw
        · have hkj : k = j := hcyc_inj (h2.symm.trans hj.symm)
          subst hkj
          exact Or.inl rfl
        · have hk1 : (⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = j :=
            hcyc_inj (h3.symm.trans hj.symm)
          have hkv : (k.val + 1) % d = j.val := congrArg Fin.val hk1
          have hkp : k = j_prev := by
            apply Fin.ext
            dsimp only [j_prev]
            have hklt := k.isLt
            by_cases hk1d : k.val + 1 = d
            · rw [hk1d, Nat.mod_self] at hkv
              rw [← hkv, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
              omega
            · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < d)] at hkv
              rw [← hkv, show k.val + 1 + d - 1 = d + k.val by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt hklt]
          subst hkp
          right
          simp only [t₂, hj_prev_next]
      · rintro (rfl | rfl)
        · have h1 := (hlink t₁).mpr ⟨j, rfl⟩
          refine ⟨h1.1, fun a ha => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> simp [t₁, ← hj]
        · have h2 : t₂ ∈ T ∧ u ∈ t₂ := (hlink t₂).mpr ⟨j_prev, by simp [t₂, hj_prev_next]⟩
          refine ⟨h2.1, fun a ha => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> simp [t₂, ← hj]
    rw [hfilt, Finset.card_pair ht₁₂_ne]
  · obtain ⟨k₀, hk₀, hk₀eq⟩ := (hlink t₀).mp ⟨ht₀T, hu₀⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin d, pth j = w := by
      have : w ∈ ({u, pth ⟨k₀, by omega⟩, pth ⟨k₀ + 1, hk₀⟩} : Finset (Fin m)) := hk₀eq ▸ hw₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h2 | h3
      · exact absurd h1.symm huw
      · exact ⟨⟨k₀, by omega⟩, h2.symm⟩
      · exact ⟨⟨k₀ + 1, hk₀⟩, h3.symm⟩
    by_cases hj0 : j.val = 0
    · left
      let t₁ : Finset (Fin m) := {u, pth ⟨0, by omega⟩, pth ⟨1, by omega⟩}
      have hfilt : T.filter (fun t => ({u, w} : Finset (Fin m)) ⊆ t) = {t₁} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨htT, hsub⟩
          obtain ⟨k, hk, rfl⟩ := (hlink t).mp ⟨htT, hsub (by simp)⟩
          have hwt : w ∈ ({u, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩} : Finset (Fin m)) := hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
          rcases hwt with h1 | h2 | h3
          · exact absurd h1.symm huw
          · have hv := congrArg Fin.val (hpth_inj (h2.symm.trans hj.symm))
            dsimp only at hv
            have hk0 : k = 0 := by omega
            subst hk0; rfl
          · have hv := congrArg Fin.val (hpth_inj (h3.symm.trans hj.symm))
            dsimp only at hv; omega
        · rintro rfl
          have h1 := (hlink t₁).mpr ⟨0, by omega, rfl⟩
          refine ⟨h1.1, fun a ha => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
          rcases ha with rfl | rfl <;> simp [t₁, ← hj, hj']
      rw [hfilt, Finset.card_singleton]
    · by_cases hjd : j.val + 1 = d
      · left
        let t₁ : Finset (Fin m) := {u, pth ⟨d - 2, by omega⟩, pth ⟨d - 1, by omega⟩}
        have hfilt : T.filter (fun t => ({u, w} : Finset (Fin m)) ⊆ t) = {t₁} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨htT, hsub⟩
            obtain ⟨k, hk, rfl⟩ := (hlink t).mp ⟨htT, hsub (by simp)⟩
            have hwt : w ∈ ({u, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩} : Finset (Fin m)) := hsub (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
            rcases hwt with h1 | h2 | h3
            · exact absurd h1.symm huw
            · have hv := congrArg Fin.val (hpth_inj (h2.symm.trans hj.symm))
              dsimp only at hv; omega
            · have hv := congrArg Fin.val (hpth_inj (h3.symm.trans hj.symm))
              dsimp only at hv
              have hkd : k = d - 2 := by omega
              subst hkd
              simp only [t₁, show d - 2 + 1 = d - 1 by omega]
          · rintro rfl
            have h1 : t₁ ∈ T ∧ u ∈ t₁ :=
              (hlink t₁).mpr ⟨d - 2, by omega, by simp [t₁, show d - 2 + 1 = d - 1 by omega]⟩
            refine ⟨h1.1, fun a ha => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            have hj' : j = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rcases ha with rfl | rfl <;> simp [t₁, ← hj, hj']
        rw [hfilt, Finset.card_singleton]
      · right
        have hjlt : j.val + 1 < d := by omega
        have hjpos : 1 ≤ j.val := by omega
        let t₁ : Finset (Fin m) := {u, pth ⟨j.val - 1, by omega⟩, pth j}
        let t₂ : Finset (Fin m) := {u, pth j, pth ⟨j.val + 1, hjlt⟩}
        have ht₁₂_ne : t₁ ≠ t₂ := by
          intro heq
          have hmem : pth ⟨j.val - 1, by omega⟩ ∈ t₂ := by rw [← heq]; simp [t₁]
          simp only [t₂, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact hpth_ne _ h1
          · have hv := congrArg Fin.val (hpth_inj h2); dsimp only at hv; omega
          · have hv := congrArg Fin.val (hpth_inj h3); dsimp only at hv; omega
        have hfilt : T.filter (fun t => ({u, w} : Finset (Fin m)) ⊆ t) = {t₁, t₂} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨htT, hsub⟩
            obtain ⟨k, hk, rfl⟩ := (hlink t).mp ⟨htT, hsub (by simp)⟩
            have hwt : w ∈ ({u, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩} : Finset (Fin m)) := hsub (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
            rcases hwt with h1 | h2 | h3
            · exact absurd h1.symm huw
            · have hk_eq : k = j.val := by
                have hv := congrArg Fin.val (hpth_inj (h2.symm.trans hj.symm))
                dsimp only at hv; exact hv
              subst hk_eq
              exact Or.inr rfl
            · have hk_eq : k = j.val - 1 := by
                have hv := congrArg Fin.val (hpth_inj (h3.symm.trans hj.symm))
                dsimp only at hv; omega
              subst hk_eq
              left
              simp only [t₁, Nat.sub_add_cancel hjpos, Fin.eta]
          · rintro (rfl | rfl)
            · have h1 : t₁ ∈ T ∧ u ∈ t₁ :=
                (hlink t₁).mpr ⟨j.val - 1, by omega, by simp [t₁, Nat.sub_add_cancel hjpos]⟩
              refine ⟨h1.1, fun a ha => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> simp [t₁, ← hj]
            · have h2 : t₂ ∈ T ∧ u ∈ t₂ := (hlink t₂).mpr ⟨j.val, hjlt, rfl⟩
              refine ⟨h2.1, fun a ha => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> simp [t₂, ← hj]
        rw [hfilt, Finset.card_pair ht₁₂_ne]

private lemma bary_step_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E} {D : ℝ} (hD : 0 ≤ D)
    (hab : ‖a - b‖ ≤ D) (hac : ‖a - c‖ ≤ D) (hbc : ‖b - c‖ ≤ D) :
    let m := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    let g := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    ‖a - m‖ ≤ (2 / 3 : ℝ) * D ∧
    ‖a - g‖ ≤ (2 / 3 : ℝ) * D ∧
    ‖m - g‖ ≤ (2 / 3 : ℝ) * D := by
  intro m g
  refine ⟨?_, ?_, ?_⟩
  · have h1 : a - m = (1 / 2 : ℝ) • (a - b) := by dsimp only [m]; module
    rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith
  · have h1 : a - g = (1 / 3 : ℝ) • (a - b) + (1 / 3 : ℝ) • (a - c) := by dsimp only [g]; module
    rw [h1]
    calc ‖(1 / 3 : ℝ) • (a - b) + (1 / 3 : ℝ) • (a - c)‖
        ≤ ‖(1 / 3 : ℝ) • (a - b)‖ + ‖(1 / 3 : ℝ) • (a - c)‖ := norm_add_le _ _
      _ = (1 / 3 : ℝ) * ‖a - b‖ + (1 / 3 : ℝ) * ‖a - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 3 : ℝ) * D + (1 / 3 : ℝ) * D := by nlinarith
      _ = (2 / 3 : ℝ) * D := by ring
  · have h1 : m - g = (1 / 6 : ℝ) • (a - c) + (1 / 6 : ℝ) • (b - c) := by dsimp only [m, g]; module
    rw [h1]
    calc ‖(1 / 6 : ℝ) • (a - c) + (1 / 6 : ℝ) • (b - c)‖
        ≤ ‖(1 / 6 : ℝ) • (a - c)‖ + ‖(1 / 6 : ℝ) • (b - c)‖ := norm_add_le _ _
      _ = (1 / 6 : ℝ) * ‖a - c‖ + (1 / 6 : ℝ) * ‖b - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 6 : ℝ) * D + (1 / 6 : ℝ) * D := by nlinarith
      _ ≤ (2 / 3 : ℝ) * D := by nlinarith

/-! ### Barycentric subdivision definitions -/

section BarySubdiv

variable {m : ℕ} (T : Finset (Finset (Fin m)))

private def edgeSet : Finset (Finset (Fin m)) :=
  T.biUnion (fun t => t.powersetCard 2)

private lemma mem_edgeSet (e : Finset (Fin m)) :
    e ∈ edgeSet T ↔ e.card = 2 ∧ ∃ t ∈ T, e ⊆ t := by
  simp only [edgeSet, Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨t, ht, hsub, h2⟩; exact ⟨h2, t, ht, hsub⟩
  · rintro ⟨h2, t, ht, hsub⟩; exact ⟨t, ht, hsub, h2⟩

private noncomputable def sdCount : ℕ :=
  m + ((edgeSet T).card + T.card)

private noncomputable def sdEquiv :
    Fin m ⊕ (Fin (edgeSet T).card ⊕ Fin T.card) ≃ Fin (sdCount T) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

private noncomputable def sdV (v : Fin m) : Fin (sdCount T) :=
  sdEquiv T (Sum.inl v)

private noncomputable def sdE (e : ↥(edgeSet T)) : Fin (sdCount T) :=
  sdEquiv T (Sum.inr (Sum.inl ((edgeSet T).equivFin e)))

private noncomputable def sdT (t : ↥T) : Fin (sdCount T) :=
  sdEquiv T (Sum.inr (Sum.inr (T.equivFin t)))

private lemma sdV_inj : Function.Injective (sdV T) :=
  (sdEquiv T).injective.comp Sum.inl_injective

private lemma sdE_inj : Function.Injective (sdE T) :=
  (sdEquiv T).injective.comp (Sum.inr_injective.comp (Sum.inl_injective.comp (edgeSet T).equivFin.injective))

private lemma sdT_inj : Function.Injective (sdT T) :=
  (sdEquiv T).injective.comp (Sum.inr_injective.comp (Sum.inr_injective.comp T.equivFin.injective))

private lemma sdV_ne_sdE (v : Fin m) (e : ↥(edgeSet T)) : sdV T v ≠ sdE T e := fun h =>
  Sum.inl_ne_inr ((sdEquiv T).injective h)

private lemma sdV_ne_sdT (v : Fin m) (t : ↥T) : sdV T v ≠ sdT T t := fun h =>
  Sum.inl_ne_inr ((sdEquiv T).injective h)

private lemma sdE_ne_sdT (e : ↥(edgeSet T)) (t : ↥T) : sdE T e ≠ sdT T t := fun h =>
  Sum.inl_ne_inr (Sum.inr_injective ((sdEquiv T).injective h))

private noncomputable def sdTris : Finset (Finset (Fin (sdCount T))) := by
  classical
  exact ((Finset.univ : Finset (Fin m × ↥(edgeSet T) × ↥T)).filter
      (fun x => x.1 ∈ x.2.1.1 ∧ x.2.1.1 ⊆ x.2.2.1)).image
      (fun x => {sdV T x.1, sdE T x.2.1, sdT T x.2.2})

private lemma mem_sdTris (t' : Finset (Fin (sdCount T))) :
    t' ∈ sdTris T ↔ ∃ (v : Fin m) (e : ↥(edgeSet T)) (t : ↥T),
      v ∈ e.1 ∧ e.1 ⊆ t.1 ∧ t' = {sdV T v, sdE T e, sdT T t} := by
  classical
  simp only [sdTris, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨v, e, t, ⟨hve, het⟩, rfl⟩; exact ⟨v, e, t, hve, het, rfl⟩
  · rintro ⟨v, e, t, hve, het, rfl⟩; exact ⟨v, e, t, ⟨hve, het⟩, rfl⟩

private lemma sdTriple_eq {v₁ v₂ : Fin m} {e₁ e₂ : ↥(edgeSet T)} {t₁ t₂ : ↥T}
    (heq : ({sdV T v₁, sdE T e₁, sdT T t₁} : Finset (Fin (sdCount T))) =
      {sdV T v₂, sdE T e₂, sdT T t₂}) :
    v₁ = v₂ ∧ e₁ = e₂ ∧ t₁ = t₂ := by
  have hv : sdV T v₁ ∈ ({sdV T v₂, sdE T e₂, sdT T t₂} : Finset (Fin (sdCount T))) := by rw [← heq]; simp
  have he : sdE T e₁ ∈ ({sdV T v₂, sdE T e₂, sdT T t₂} : Finset (Fin (sdCount T))) := by rw [← heq]; simp
  have ht : sdT T t₁ ∈ ({sdV T v₂, sdE T e₂, sdT T t₂} : Finset (Fin (sdCount T))) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv he ht
  refine ⟨?_, ?_, ?_⟩
  · rcases hv with h | h | h
    · exact sdV_inj T h
    · exact absurd h (sdV_ne_sdE T _ _)
    · exact absurd h (sdV_ne_sdT T _ _)
  · rcases he with h | h | h
    · exact absurd h.symm (sdV_ne_sdE T _ _)
    · exact sdE_inj T h
    · exact absurd h (sdE_ne_sdT T _ _)
  · rcases ht with h | h | h
    · exact absurd h.symm (sdV_ne_sdT T _ _)
    · exact absurd h.symm (sdE_ne_sdT T _ _)
    · exact sdT_inj T h

private lemma sdTris_card (t' : Finset (Fin (sdCount T))) (ht' : t' ∈ sdTris T) : t'.card = 3 := by
  obtain ⟨v, e, t, _, _, rfl⟩ := (mem_sdTris T t').mp ht'
  rw [Finset.card_insert_of_notMem (by simp [sdV_ne_sdE, sdV_ne_sdT]),
    Finset.card_insert_of_notMem (by simp [sdE_ne_sdT]), Finset.card_singleton]

private lemma sd_old_vertex_interior (v : Fin m) (hv : IsInteriorVertex T v) :
    IsInteriorVertex (sdTris T) (sdV T v) := by
  classical
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ := hv
  have htri_mem : ∀ k : Fin d,
      ({v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m)) ∈ T :=
    fun k => ((hlink _).mpr ⟨k, rfl⟩).1
  have hedge_mem : ∀ k : Fin d, ({v, cyc k} : Finset (Fin m)) ∈ edgeSet T := fun k =>
    (mem_edgeSet T _).mpr ⟨Finset.card_pair (hcyc_ne k).symm,
      _, htri_mem k, fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl <;> tauto⟩
  let cyc₁ : Fin (2 * d) → Fin (sdCount T) := fun i =>
    if h : i.val % 2 = 0 then
      sdE T ⟨{v, cyc ⟨i.val / 2, by omega⟩}, hedge_mem ⟨i.val / 2, by omega⟩⟩
    else
      sdT T ⟨{v, cyc ⟨i.val / 2, by omega⟩, cyc ⟨(i.val / 2 + 1) % d, Nat.mod_lt _ (by omega)⟩},
        htri_mem ⟨i.val / 2, by omega⟩⟩
  have hcyc₁_inj : Function.Injective cyc₁ := by
    intro i j hij
    dsimp only [cyc₁] at hij
    split_ifs at hij with hi hj hj
    · have h1 : ({v, cyc ⟨i.val / 2, by omega⟩} : Finset (Fin m)) = {v, cyc ⟨j.val / 2, by omega⟩} :=
        congrArg Subtype.val (sdE_inj T hij)
      have hmem : cyc ⟨i.val / 2, by omega⟩ ∈ ({v, cyc ⟨j.val / 2, by omega⟩} : Finset (Fin m)) := by
        rw [← h1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact absurd h (hcyc_ne _)
      · have hv := congrArg Fin.val (hcyc_inj h); dsimp only at hv; apply Fin.ext; omega
    · exact absurd hij (sdE_ne_sdT T _ _)
    · exact absurd hij.symm (sdE_ne_sdT T _ _)
    · have ht_eq : ({v, cyc ⟨i.val / 2, by omega⟩,
          cyc ⟨(i.val / 2 + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m)) =
          {v, cyc ⟨j.val / 2, by omega⟩,
          cyc ⟨(j.val / 2 + 1) % d, Nat.mod_lt _ (by omega)⟩} :=
        congrArg Subtype.val (sdT_inj T hij)
      let a : Fin d := ⟨i.val / 2, by omega⟩
      let b : Fin d := ⟨j.val / 2, by omega⟩
      have hab : a = b := by
        have hma : cyc a ∈ ({v, cyc b, cyc ⟨(b.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m)) := by
          rw [← ht_eq]; simp [a]
        have hma1 : cyc ⟨(a.val + 1) % d, Nat.mod_lt _ (by omega)⟩ ∈
            ({v, cyc b, cyc ⟨(b.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m)) := by
          rw [← ht_eq]; simp [a]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hma hma1
        rcases hma with h | h | h
        · exact absurd h (hcyc_ne a)
        · exact hcyc_inj h
        · exfalso
          have hv1 : a.val = (b.val + 1) % d := congrArg Fin.val (hcyc_inj h)
          rcases hma1 with h' | h' | h'
          · exact hcyc_ne _ h'
          · have hv2 : (a.val + 1) % d = b.val := congrArg Fin.val (hcyc_inj h')
            have hblt := b.isLt
            have hsum : (b.val + 2) % d = b.val := by
              calc (b.val + 2) % d = ((b.val + 1) + 1) % d := by rw [show b.val + 2 = (b.val + 1) + 1 by omega]
                _ = ((b.val + 1) % d + 1) % d := by
                    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
                _ = (a.val + 1) % d := by rw [← hv1]
                _ = b.val := hv2
            by_cases h2 : b.val + 2 < d
            · rw [Nat.mod_eq_of_lt h2] at hsum; omega
            · rw [show b.val + 2 = d + (b.val + 2 - d) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega : b.val + 2 - d < d)] at hsum
              omega
          · have hv2 : (a.val + 1) % d = (b.val + 1) % d := congrArg Fin.val (hcyc_inj h')
            have halt := a.isLt
            rw [← hv1] at hv2
            by_cases h2 : a.val + 1 < d
            · rw [Nat.mod_eq_of_lt h2] at hv2; omega
            · rw [show a.val + 1 = d by omega, Nat.mod_self] at hv2; omega
      have hval := congrArg Fin.val hab; dsimp only [a, b] at hval; apply Fin.ext; omega
  refine ⟨2 * d, by omega, cyc₁, hcyc₁_inj, fun i => by
    dsimp only [cyc₁]; split_ifs
    · exact (sdV_ne_sdE T _ _).symm
    · exact (sdV_ne_sdT T _ _).symm, fun t' => ?_⟩
  constructor
  · rintro ⟨ht'T₁, hvmem⟩
    obtain ⟨v', e, t, hv'e, het, rfl⟩ := (mem_sdTris T t').mp ht'T₁
    have hv' : v' = v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
      rcases hvmem with h | h | h
      · exact (sdV_inj T h).symm
      · exact absurd h (sdV_ne_sdE T _ _)
      · exact absurd h (sdV_ne_sdT T _ _)
    subst v'
    obtain ⟨k, hkt⟩ := (hlink t.1).mp ⟨t.2, het hv'e⟩
    have he2 : e.1.card = 2 := ((mem_edgeSet T e.1).mp e.2).1
    obtain ⟨w, hw_ne, he_eq⟩ : ∃ w : Fin m, w ≠ v ∧ e.1 = {v, w} := by
      obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp he2
      rw [heab] at hv'e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'e
      rcases hv'e with rfl | rfl
      · exact ⟨b, hab.symm, heab⟩
      · exact ⟨a, hab, by rw [heab, Finset.pair_comm]⟩
    have hwt : w ∈ ({v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin m)) := by
      rw [← hkt]; exact het (by rw [he_eq]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
    rcases hwt with h1 | h2 | h3
    · exact absurd h1 hw_ne
    · refine ⟨⟨2 * k.val, by omega⟩, ?_⟩
      have he_sub : e = ⟨{v, cyc k}, hedge_mem k⟩ := Subtype.ext (by rw [he_eq, h2])
      have ht_sub : t = ⟨{v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}, htri_mem k⟩ :=
        Subtype.ext hkt
      rw [he_sub, ht_sub]
      have hmod : (2 * k.val + 1) % (2 * d) = 2 * k.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [cyc₁, hmod, Nat.mul_mod_right, ↓reduceDIte,
        show (2 * k.val) / 2 = k.val by omega,
        show (2 * k.val + 1) % 2 = 1 by omega, one_ne_zero,
        show (2 * k.val + 1) / 2 = k.val by omega, Fin.eta]
    · refine ⟨⟨2 * k.val + 1, by omega⟩, ?_⟩
      let k1 : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      have he_sub : e = ⟨{v, cyc k1}, hedge_mem k1⟩ := Subtype.ext (by rw [he_eq, h3])
      have ht_sub : t = ⟨{v, cyc k, cyc k1}, htri_mem k⟩ := Subtype.ext hkt
      rw [he_sub, ht_sub]
      have hmod_ev : ((2 * k.val + 1 + 1) % (2 * d)) % 2 = 0 := by
        by_cases hlast : k.val + 1 = d
        · rw [show 2 * k.val + 1 + 1 = 2 * d by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * k.val + 1 + 1 < 2 * d)]; omega
      have hdiv : ((2 * k.val + 1 + 1) % (2 * d)) / 2 = (k.val + 1) % d := by
        by_cases hlast : k.val + 1 = d
        · rw [show 2 * k.val + 1 + 1 = 2 * d by omega, Nat.mod_self, hlast, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * k.val + 1 + 1 < 2 * d),
            Nat.mod_eq_of_lt (by omega : k.val + 1 < d)]
          omega
      have hc1 : cyc₁ ⟨2 * k.val + 1, by omega⟩ = sdT T ⟨{v, cyc k, cyc k1}, htri_mem k⟩ := by
        simp only [cyc₁, show (2 * k.val + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceDIte,
          show (2 * k.val + 1) / 2 = k.val by omega, Fin.eta, k1]
      have hc2 : cyc₁ ⟨(2 * k.val + 1 + 1) % (2 * d), Nat.mod_lt _ (by omega)⟩ =
          sdE T ⟨{v, cyc k1}, hedge_mem k1⟩ := by
        simp only [cyc₁, hmod_ev, ↓reduceDIte, hdiv, k1]
      rw [hc1, hc2]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rintro ⟨i, rfl⟩
    by_cases hev : i.val % 2 = 0
    · let k : Fin d := ⟨i.val / 2, by omega⟩
      have hi_eq : i.val = 2 * k.val := by dsimp [k]; omega
      have hmod : (i.val + 1) % (2 * d) = 2 * k.val + 1 := by
        rw [hi_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hc1 : cyc₁ i = sdE T ⟨{v, cyc k}, hedge_mem k⟩ := by
        simp [cyc₁, hev, k]
      have hc2 : cyc₁ ⟨(i.val + 1) % (2 * d), Nat.mod_lt _ (by omega)⟩ =
          sdT T ⟨{v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}, htri_mem k⟩ := by
        simp only [cyc₁, hmod, show (2 * k.val + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceDIte,
          show (2 * k.val + 1) / 2 = k.val by omega, Fin.eta]
      rw [hc1, hc2]
      refine ⟨(mem_sdTris T _).mpr ⟨v, ⟨{v, cyc k}, hedge_mem k⟩,
        ⟨{v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩}, htri_mem k⟩,
        by simp, fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto,
        rfl⟩, by simp⟩
    · let k : Fin d := ⟨i.val / 2, by omega⟩
      let k1 : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      have hi_eq : i.val = 2 * k.val + 1 := by dsimp [k]; omega
      have hc1 : cyc₁ i = sdT T ⟨{v, cyc k, cyc k1}, htri_mem k⟩ := by
        simp [cyc₁, hev, k, k1]
      have hmod_ev : ((i.val + 1) % (2 * d)) % 2 = 0 := by
        rw [hi_eq]
        by_cases hlast : k.val + 1 = d
        · rw [show 2 * k.val + 1 + 1 = 2 * d by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * k.val + 1 + 1 < 2 * d)]; omega
      have hdiv : ((i.val + 1) % (2 * d)) / 2 = (k.val + 1) % d := by
        rw [hi_eq]
        by_cases hlast : k.val + 1 = d
        · rw [show 2 * k.val + 1 + 1 = 2 * d by omega, Nat.mod_self, hlast, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * k.val + 1 + 1 < 2 * d),
            Nat.mod_eq_of_lt (by omega : k.val + 1 < d)]
          omega
      have hc2 : cyc₁ ⟨(i.val + 1) % (2 * d), Nat.mod_lt _ (by omega)⟩ =
          sdE T ⟨{v, cyc k1}, hedge_mem k1⟩ := by
        simp [cyc₁, hmod_ev, hdiv, k1]
      rw [hc1, hc2]
      refine ⟨(mem_sdTris T _).mpr ⟨v, ⟨{v, cyc k1}, hedge_mem k1⟩,
        ⟨{v, cyc k, cyc k1}, htri_mem k⟩, by simp,
        fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto,
        by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩, by simp⟩

private lemma sd_old_vertex_boundary (v : Fin m) (hv : IsBoundaryVertex T v) :
    IsBoundaryVertex (sdTris T) (sdV T v) := by
  classical
  obtain ⟨d, hd, pth, hpth_inj, hpth_ne, hlink⟩ := hv
  have htri_mem : ∀ (k : ℕ) (hk : k + 1 < d),
      ({v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩} : Finset (Fin m)) ∈ T :=
    fun k hk => ((hlink _).mpr ⟨k, hk, rfl⟩).1
  have hedge_mem : ∀ k : Fin d, ({v, pth k} : Finset (Fin m)) ∈ edgeSet T := fun k => by
    apply (mem_edgeSet T _).mpr
    refine ⟨Finset.card_pair (hpth_ne k).symm, ?_⟩
    by_cases hk : k.val + 1 < d
    · exact ⟨_, htri_mem k.val hk, fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl <;> tauto⟩
    · have hpos : 0 < k.val := by omega
      refine ⟨_, htri_mem (k.val - 1) (by omega), fun a ha => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · right; right; simp [Nat.sub_add_cancel hpos]
  let pth₁ : Fin (2 * d - 1) → Fin (sdCount T) := fun i =>
    if h : i.val % 2 = 0 then
      sdE T ⟨{v, pth ⟨i.val / 2, by omega⟩}, hedge_mem ⟨i.val / 2, by omega⟩⟩
    else
      sdT T ⟨{v, pth ⟨i.val / 2, by omega⟩, pth ⟨i.val / 2 + 1, by omega⟩},
        htri_mem (i.val / 2) (by omega)⟩
  have hpth₁_inj : Function.Injective pth₁ := by
    intro i j hij
    dsimp only [pth₁] at hij
    split_ifs at hij with hi hj hj
    · have h1 : ({v, pth ⟨i.val / 2, by omega⟩} : Finset (Fin m)) = {v, pth ⟨j.val / 2, by omega⟩} :=
        congrArg Subtype.val (sdE_inj T hij)
      have hmem : pth ⟨i.val / 2, by omega⟩ ∈ ({v, pth ⟨j.val / 2, by omega⟩} : Finset (Fin m)) := by
        rw [← h1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact absurd h (hpth_ne _)
      · have hv := congrArg Fin.val (hpth_inj h); dsimp only at hv; apply Fin.ext; omega
    · exact absurd hij (sdE_ne_sdT T _ _)
    · exact absurd hij.symm (sdE_ne_sdT T _ _)
    · have h1 : ({v, pth ⟨i.val / 2, by omega⟩, pth ⟨i.val / 2 + 1, by omega⟩} : Finset (Fin m)) =
          {v, pth ⟨j.val / 2, by omega⟩, pth ⟨j.val / 2 + 1, by omega⟩} :=
        congrArg Subtype.val (sdT_inj T hij)
      have hma : pth ⟨i.val / 2, by omega⟩ ∈
          ({v, pth ⟨j.val / 2, by omega⟩, pth ⟨j.val / 2 + 1, by omega⟩} : Finset (Fin m)) := by
        rw [← h1]; simp
      have hma1 : pth ⟨i.val / 2 + 1, by omega⟩ ∈
          ({v, pth ⟨j.val / 2, by omega⟩, pth ⟨j.val / 2 + 1, by omega⟩} : Finset (Fin m)) := by
        rw [← h1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hma hma1
      rcases hma with h | h | h
      · exact absurd h (hpth_ne _)
      · have hv := congrArg Fin.val (hpth_inj h); dsimp only at hv; apply Fin.ext; omega
      · exfalso
        have hv1 := congrArg Fin.val (hpth_inj h); dsimp only at hv1
        rcases hma1 with h' | h' | h'
        · exact hpth_ne _ h'
        · have hv2 := congrArg Fin.val (hpth_inj h'); dsimp only at hv2; omega
        · have hv2 := congrArg Fin.val (hpth_inj h'); dsimp only at hv2; omega
  refine ⟨2 * d - 1, by omega, pth₁, hpth₁_inj, fun i => by
    dsimp only [pth₁]; split_ifs
    · exact (sdV_ne_sdE T _ _).symm
    · exact (sdV_ne_sdT T _ _).symm, fun t' => ?_⟩
  constructor
  · rintro ⟨ht'T₁, hvmem⟩
    obtain ⟨v', e, t, hv'e, het, rfl⟩ := (mem_sdTris T t').mp ht'T₁
    have hv' : v' = v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
      rcases hvmem with h | h | h
      · exact (sdV_inj T h).symm
      · exact absurd h (sdV_ne_sdE T _ _)
      · exact absurd h (sdV_ne_sdT T _ _)
    subst v'
    obtain ⟨k, hk, hkt⟩ := (hlink t.1).mp ⟨t.2, het hv'e⟩
    have he2 : e.1.card = 2 := ((mem_edgeSet T e.1).mp e.2).1
    obtain ⟨w, hw_ne, he_eq⟩ : ∃ w : Fin m, w ≠ v ∧ e.1 = {v, w} := by
      obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp he2
      rw [heab] at hv'e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'e
      rcases hv'e with rfl | rfl
      · exact ⟨b, hab.symm, heab⟩
      · exact ⟨a, hab, by rw [heab, Finset.pair_comm]⟩
    have hwt : w ∈ ({v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩} : Finset (Fin m)) := by
      rw [← hkt]; exact het (by rw [he_eq]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
    rcases hwt with h1 | h2 | h3
    · exact absurd h1 hw_ne
    · refine ⟨2 * k, by omega, ?_⟩
      have he_sub : e = ⟨{v, pth ⟨k, by omega⟩}, hedge_mem ⟨k, by omega⟩⟩ := Subtype.ext (by rw [he_eq, h2])
      have ht_sub : t = ⟨{v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩}, htri_mem k hk⟩ := Subtype.ext hkt
      rw [he_sub, ht_sub]
      simp only [pth₁, Nat.mul_mod_right, ↓reduceDIte, show (2 * k) / 2 = k by omega,
        show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, show (2 * k + 1) / 2 = k by omega]
    · refine ⟨2 * k + 1, by omega, ?_⟩
      have he_sub : e = ⟨{v, pth ⟨k + 1, hk⟩}, hedge_mem ⟨k + 1, hk⟩⟩ := Subtype.ext (by rw [he_eq, h3])
      have ht_sub : t = ⟨{v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩}, htri_mem k hk⟩ := Subtype.ext hkt
      rw [he_sub, ht_sub]
      have hp1 : pth₁ ⟨2 * k + 1, by omega⟩ =
          sdT T ⟨{v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩}, htri_mem k hk⟩ := by
        simp only [pth₁, show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceDIte,
          show (2 * k + 1) / 2 = k by omega]
      have hp2 : pth₁ ⟨2 * k + 1 + 1, by omega⟩ =
          sdE T ⟨{v, pth ⟨k + 1, hk⟩}, hedge_mem ⟨k + 1, hk⟩⟩ := by
        simp only [pth₁, show (2 * k + 1 + 1) % 2 = 0 by omega, ↓reduceDIte,
          show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      rw [hp1, hp2]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rintro ⟨i, hi, rfl⟩
    by_cases hev : i % 2 = 0
    · let k : ℕ := i / 2
      have hi_eq : i = 2 * k := by dsimp [k]; omega
      have hk : k + 1 < d := by omega
      have hc1 : pth₁ ⟨i, by omega⟩ = sdE T ⟨{v, pth ⟨k, by omega⟩}, hedge_mem ⟨k, by omega⟩⟩ := by
        simp [pth₁, hev, k]
      have hc2 : pth₁ ⟨i + 1, hi⟩ = sdT T ⟨{v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩}, htri_mem k hk⟩ := by
        simp [pth₁, hi_eq, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
      rw [hc1, hc2]
      refine ⟨(mem_sdTris T _).mpr ⟨v, ⟨{v, pth ⟨k, by omega⟩}, hedge_mem ⟨k, by omega⟩⟩,
        ⟨{v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩}, htri_mem k hk⟩,
        by simp, fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto,
        rfl⟩, by simp⟩
    · let k : ℕ := i / 2
      have hi_eq : i = 2 * k + 1 := by dsimp [k]; omega
      have hk : k + 1 < d := by omega
      have hc1 : pth₁ ⟨i, by omega⟩ = sdT T ⟨{v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩}, htri_mem k hk⟩ := by
        simp [pth₁, hev, k]
      have hc2 : pth₁ ⟨i + 1, hi⟩ = sdE T ⟨{v, pth ⟨k + 1, hk⟩}, hedge_mem ⟨k + 1, hk⟩⟩ := by
        simp [pth₁, hi_eq, show (2 * k + 1 + 1) % 2 = 0 by omega,
          show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      rw [hc1, hc2]
      refine ⟨(mem_sdTris T _).mpr ⟨v, ⟨{v, pth ⟨k + 1, hk⟩}, hedge_mem ⟨k + 1, hk⟩⟩,
        ⟨{v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩}, htri_mem k hk⟩,
        by simp, fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto,
        by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩, by simp⟩

private lemma sd_edge_vertex_link (hS : IsSurfaceComplex m T) (e : ↥(edgeSet T)) :
    IsInteriorVertex (sdTris T) (sdE T e) ∨ IsBoundaryVertex (sdTris T) (sdE T e) := by
  classical
  obtain ⟨he2, hex⟩ := (mem_edgeSet T e.1).mp e.2
  obtain ⟨u, w, huw, heuw⟩ := Finset.card_eq_two.mp he2
  rcases edge_triangles_one_or_two hS he2 hex with hcard1 | hcard2
  · right
    obtain ⟨t₁, ht₁_eq⟩ := Finset.card_eq_one.mp hcard1
    have ht₁_mem : t₁ ∈ T ∧ e.1 ⊆ t₁ :=
      Finset.mem_filter.mp (by rw [ht₁_eq]; exact Finset.mem_singleton_self _)
    let pth₁ : Fin 3 → Fin (sdCount T) := fun k =>
      match k.val with
      | 0 => sdV T u
      | 1 => sdT T ⟨t₁, ht₁_mem.1⟩
      | _ => sdV T w
    have hpth₁_inj : Function.Injective pth₁ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [pth₁] at hij
      · rfl
      · exact absurd hij (sdV_ne_sdT T _ _)
      · exact absurd (sdV_inj T hij) huw
      · exact absurd hij.symm (sdV_ne_sdT T _ _)
      · rfl
      · exact absurd hij.symm (sdV_ne_sdT T _ _)
      · exact absurd (sdV_inj T hij).symm huw
      · exact absurd hij (sdV_ne_sdT T _ _)
      · rfl
    refine ⟨3, by omega, pth₁, hpth₁_inj, fun k => by
      fin_cases k <;> dsimp only [pth₁]
      · exact sdV_ne_sdE T _ _
      · exact (sdE_ne_sdT T _ _).symm
      · exact sdV_ne_sdE T _ _, fun t' => ?_⟩
    constructor
    · rintro ⟨ht'T₁, hem⟩
      obtain ⟨v, e', t, hve', he't, rfl⟩ := (mem_sdTris T t').mp ht'T₁
      have hee' : e' = e := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hem
        rcases hem with h | h | h
        · exact absurd h.symm (sdV_ne_sdE T _ _)
        · exact (sdE_inj T h).symm
        · exact absurd h (sdE_ne_sdT T _ _)
      subst e'
      have htt₁ : t = ⟨t₁, ht₁_mem.1⟩ := by
        apply Subtype.ext
        have : t.1 ∈ T.filter (fun s => e.1 ⊆ s) := Finset.mem_filter.mpr ⟨t.2, he't⟩
        rw [ht₁_eq, Finset.mem_singleton] at this
        exact this
      subst t
      rw [heuw] at hve'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve'
      rcases hve' with rfl | rfl
      · refine ⟨0, by omega, ?_⟩
        ext z; dsimp only [pth₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨1, by omega, ?_⟩
        ext z; dsimp only [pth₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rintro ⟨k, hk, rfl⟩
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · refine ⟨(mem_sdTris T _).mpr ⟨u, e, ⟨t₁, ht₁_mem.1⟩, by rw [heuw]; simp, ht₁_mem.2, ?_⟩, by simp⟩
        ext z; dsimp only [pth₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨(mem_sdTris T _).mpr ⟨w, e, ⟨t₁, ht₁_mem.1⟩, by rw [heuw]; simp, ht₁_mem.2, ?_⟩, by simp⟩
        ext z; dsimp only [pth₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · left
    obtain ⟨t₁, t₂, ht₁₂_ne, ht₁₂_eq⟩ := Finset.card_eq_two.mp hcard2
    have ht₁_mem : t₁ ∈ T ∧ e.1 ⊆ t₁ := Finset.mem_filter.mp (by rw [ht₁₂_eq]; simp)
    have ht₂_mem : t₂ ∈ T ∧ e.1 ⊆ t₂ := Finset.mem_filter.mp (by rw [ht₁₂_eq]; simp)
    let cyc₁ : Fin 4 → Fin (sdCount T) := fun k =>
      match k.val with
      | 0 => sdV T u
      | 1 => sdT T ⟨t₁, ht₁_mem.1⟩
      | 2 => sdV T w
      | _ => sdT T ⟨t₂, ht₂_mem.1⟩
    have hcyc₁_inj : Function.Injective cyc₁ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [cyc₁] at hij
      all_goals first
        | rfl
        | exact absurd hij (sdV_ne_sdT T _ _)
        | exact absurd hij.symm (sdV_ne_sdT T _ _)
        | exact absurd (sdV_inj T hij) huw
        | exact absurd (sdV_inj T hij).symm huw
        | exact absurd (congrArg Subtype.val (sdT_inj T hij)) ht₁₂_ne
        | exact absurd (congrArg Subtype.val (sdT_inj T hij)).symm ht₁₂_ne
    refine ⟨4, by omega, cyc₁, hcyc₁_inj, fun k => by
      fin_cases k <;> dsimp only [cyc₁]
      · exact sdV_ne_sdE T _ _
      · exact (sdE_ne_sdT T _ _).symm
      · exact sdV_ne_sdE T _ _
      · exact (sdE_ne_sdT T _ _).symm, fun t' => ?_⟩
    constructor
    · rintro ⟨ht'T₁, hem⟩
      obtain ⟨v, e', t, hve', he't, rfl⟩ := (mem_sdTris T t').mp ht'T₁
      have hee' : e' = e := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hem
        rcases hem with h | h | h
        · exact absurd h.symm (sdV_ne_sdE T _ _)
        · exact (sdE_inj T h).symm
        · exact absurd h (sdE_ne_sdT T _ _)
      subst e'
      have ht_cases : t = ⟨t₁, ht₁_mem.1⟩ ∨ t = ⟨t₂, ht₂_mem.1⟩ := by
        have : t.1 ∈ T.filter (fun s => e.1 ⊆ s) := Finset.mem_filter.mpr ⟨t.2, he't⟩
        rw [ht₁₂_eq, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      rw [heuw] at hve'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve'
      rcases ht_cases with rfl | rfl <;> rcases hve' with rfl | rfl
      · refine ⟨0, ?_⟩
        ext z; dsimp only [cyc₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨1, ?_⟩
        ext z; dsimp only [cyc₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨3, ?_⟩
        ext z; dsimp only [cyc₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨2, ?_⟩
        ext z; dsimp only [cyc₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rintro ⟨k, rfl⟩
      fin_cases k
      · refine ⟨(mem_sdTris T _).mpr ⟨u, e, ⟨t₁, ht₁_mem.1⟩, by rw [heuw]; simp, ht₁_mem.2, ?_⟩, by simp⟩
        ext z; dsimp only [cyc₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨(mem_sdTris T _).mpr ⟨w, e, ⟨t₁, ht₁_mem.1⟩, by rw [heuw]; simp, ht₁_mem.2, ?_⟩, by simp⟩
        ext z; dsimp only [cyc₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨(mem_sdTris T _).mpr ⟨w, e, ⟨t₂, ht₂_mem.1⟩, by rw [heuw]; simp, ht₂_mem.2, ?_⟩, by simp⟩
        ext z; dsimp only [cyc₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨(mem_sdTris T _).mpr ⟨u, e, ⟨t₂, ht₂_mem.1⟩, by rw [heuw]; simp, ht₂_mem.2, ?_⟩, by simp⟩
        ext z; dsimp only [cyc₁]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma sd_tri_vertex_link (hS : IsSurfaceComplex m T) (t : ↥T) :
    IsInteriorVertex (sdTris T) (sdT T t) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, htabc⟩ := card_three_eq (hS.1 t.1 t.2)
  have he_ab : ({a, b} : Finset (Fin m)) ∈ edgeSet T :=
    (mem_edgeSet T _).mpr ⟨Finset.card_pair hab, t.1, t.2, fun z hz => by
      rw [htabc]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
  have he_bc : ({b, c} : Finset (Fin m)) ∈ edgeSet T :=
    (mem_edgeSet T _).mpr ⟨Finset.card_pair hbc, t.1, t.2, fun z hz => by
      rw [htabc]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
  have he_ca : ({c, a} : Finset (Fin m)) ∈ edgeSet T :=
    (mem_edgeSet T _).mpr ⟨Finset.card_pair hac.symm, t.1, t.2, fun z hz => by
      rw [htabc]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
  let eab : ↥(edgeSet T) := ⟨{a, b}, he_ab⟩
  let ebc : ↥(edgeSet T) := ⟨{b, c}, he_bc⟩
  let eca : ↥(edgeSet T) := ⟨{c, a}, he_ca⟩
  have he_ne1 : eab ≠ ebc := fun h => by
    have h0 : ({a, b} : Finset (Fin m)) = {b, c} := congrArg Subtype.val h
    have h1 : a ∈ ({b, c} : Finset (Fin m)) := by rw [← h0]; simp
    simp [hab, hac] at h1
  have he_ne2 : eab ≠ eca := fun h => by
    have h0 : ({a, b} : Finset (Fin m)) = {c, a} := congrArg Subtype.val h
    have h1 : b ∈ ({c, a} : Finset (Fin m)) := by rw [← h0]; simp
    simp [hab.symm, hbc] at h1
  have he_ne3 : ebc ≠ eca := fun h => by
    have h0 : ({b, c} : Finset (Fin m)) = {c, a} := congrArg Subtype.val h
    have h1 : b ∈ ({c, a} : Finset (Fin m)) := by rw [← h0]; simp
    simp [hab.symm, hbc] at h1
  let cyc₁ : Fin 6 → Fin (sdCount T) := fun k =>
    match k.val with
    | 0 => sdV T a
    | 1 => sdE T eab
    | 2 => sdV T b
    | 3 => sdE T ebc
    | 4 => sdV T c
    | _ => sdE T eca
  have hcyc₁_inj : Function.Injective cyc₁ := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply Fin.ext
    dsimp only [cyc₁] at hij ⊢
    interval_cases i <;> interval_cases j
    all_goals first
      | rfl
      | exact absurd hij (sdV_ne_sdE T _ _)
      | exact absurd hij.symm (sdV_ne_sdE T _ _)
      | exact absurd (sdV_inj T hij) hab
      | exact absurd (sdV_inj T hij) hac
      | exact absurd (sdV_inj T hij) hbc
      | exact absurd (sdV_inj T hij).symm hab
      | exact absurd (sdV_inj T hij).symm hac
      | exact absurd (sdV_inj T hij).symm hbc
      | exact absurd (sdE_inj T hij) he_ne1
      | exact absurd (sdE_inj T hij) he_ne2
      | exact absurd (sdE_inj T hij) he_ne3
      | exact absurd (sdE_inj T hij).symm he_ne1
      | exact absurd (sdE_inj T hij).symm he_ne2
      | exact absurd (sdE_inj T hij).symm he_ne3
  have hsub_ab : eab.1 ⊆ t.1 := fun z hz => by
    rw [htabc]; simp only [eab, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hsub_bc : ebc.1 ⊆ t.1 := fun z hz => by
    rw [htabc]; simp only [ebc, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hsub_ca : eca.1 ⊆ t.1 := fun z hz => by
    rw [htabc]; simp only [eca, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  refine ⟨6, by omega, cyc₁, hcyc₁_inj, fun ⟨k, hk⟩ => by
    dsimp only [cyc₁]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sdV_ne_sdT T _ _
    · exact sdE_ne_sdT T _ _
    · exact sdV_ne_sdT T _ _
    · exact sdE_ne_sdT T _ _
    · exact sdV_ne_sdT T _ _
    · exact sdE_ne_sdT T _ _, fun t' => ?_⟩
  constructor
  · rintro ⟨ht'T₁, htm⟩
    obtain ⟨v, e, t₂, hve, het₂, rfl⟩ := (mem_sdTris T t').mp ht'T₁
    have htt₂ : t₂ = t := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at htm
      rcases htm with h | h | h
      · exact absurd h.symm (sdV_ne_sdT T _ _)
      · exact absurd h.symm (sdE_ne_sdT T _ _)
      · exact (sdT_inj T h).symm
    subst t₂
    have he_cases : e = eab ∨ e = ebc ∨ e = eca := by
      obtain ⟨x, y, hxy, hexy⟩ := Finset.card_eq_two.mp ((mem_edgeSet T e.1).mp e.2).1
      have hx : x ∈ ({a, b, c} : Finset (Fin m)) := htabc ▸ het₂ (by rw [hexy]; simp)
      have hy : y ∈ ({a, b, c} : Finset (Fin m)) := htabc ▸ het₂ (by rw [hexy]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl (Subtype.ext hexy)
      · exact Or.inr (Or.inr (Subtype.ext (by rw [hexy, Finset.pair_comm])))
      · exact Or.inl (Subtype.ext (by rw [hexy, Finset.pair_comm]))
      · exact absurd rfl hxy
      · exact Or.inr (Or.inl (Subtype.ext hexy))
      · exact Or.inr (Or.inr (Subtype.ext hexy))
      · exact Or.inr (Or.inl (Subtype.ext (by rw [hexy, Finset.pair_comm])))
      · exact absurd rfl hxy
    rcases he_cases with rfl | rfl | rfl
    · simp only [eab, Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with hv | hv <;> rw [hv]
      · exact ⟨0, (triple_perm_yzx (sdT T t) (sdV T a) (sdE T eab)).symm⟩
      · exact ⟨1, (triple_perm_zyx (sdT T t) (sdE T eab) (sdV T b)).symm⟩
    · simp only [ebc, Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with hv | hv <;> rw [hv]
      · exact ⟨2, (triple_perm_yzx (sdT T t) (sdV T b) (sdE T ebc)).symm⟩
      · exact ⟨3, (triple_perm_zyx (sdT T t) (sdE T ebc) (sdV T c)).symm⟩
    · simp only [eca, Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with hv | hv <;> rw [hv]
      · exact ⟨4, (triple_perm_yzx (sdT T t) (sdV T c) (sdE T eca)).symm⟩
      · exact ⟨5, (triple_perm_zyx (sdT T t) (sdE T eca) (sdV T a)).symm⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(mem_sdTris T _).mpr ⟨a, eab, t, by simp [eab], hsub_ab, triple_perm_yzx _ _ _⟩, by simp⟩
    · exact ⟨(mem_sdTris T _).mpr ⟨b, eab, t, by simp [eab], hsub_ab, triple_perm_zyx _ _ _⟩, by simp⟩
    · exact ⟨(mem_sdTris T _).mpr ⟨b, ebc, t, by simp [ebc], hsub_bc, triple_perm_yzx _ _ _⟩, by simp⟩
    · exact ⟨(mem_sdTris T _).mpr ⟨c, ebc, t, by simp [ebc], hsub_bc, triple_perm_zyx _ _ _⟩, by simp⟩
    · exact ⟨(mem_sdTris T _).mpr ⟨c, eca, t, by simp [eca], hsub_ca, triple_perm_yzx _ _ _⟩, by simp⟩
    · exact ⟨(mem_sdTris T _).mpr ⟨a, eca, t, by simp [eca], hsub_ca,
        by dsimp only [cyc₁]; exact triple_perm_zyx _ _ _⟩, by simp⟩

private lemma sd_isSurfaceComplex (hS : IsSurfaceComplex m T) :
    IsSurfaceComplex (sdCount T) (sdTris T) := by
  refine ⟨sdTris_card T, fun b => ?_⟩
  obtain ⟨s, rfl⟩ := (sdEquiv T).surjective b
  rcases s with v | (ie | it)
  · rcases hS.2 v with hi | hb
    · exact Or.inl (sd_old_vertex_interior T v hi)
    · exact Or.inr (sd_old_vertex_boundary T v hb)
  · have hEq : sdEquiv T (Sum.inr (Sum.inl ie)) = sdE T ((edgeSet T).equivFin.symm ie) := by
      simp [sdE]
    rw [hEq]
    exact sd_edge_vertex_link T hS ((edgeSet T).equivFin.symm ie)
  · have hEq : sdEquiv T (Sum.inr (Sum.inr it)) = sdT T (T.equivFin.symm it) := by
      simp [sdT]
    rw [hEq]
    exact Or.inl (sd_tri_vertex_link T hS (T.equivFin.symm it))

private noncomputable def sdBary (b : Fin (sdCount T)) (u : Fin m) : ℝ := by
  classical
  exact match (sdEquiv T).symm b with
    | Sum.inl v => if u = v then 1 else 0
    | Sum.inr (Sum.inl ie) => if u ∈ ((edgeSet T).equivFin.symm ie).1 then 1 / 2 else 0
    | Sum.inr (Sum.inr it) => if u ∈ (T.equivFin.symm it).1 then 1 / 3 else 0

private lemma sdBary_V (v u : Fin m) : sdBary T (sdV T v) u = if u = v then 1 else 0 := by
  classical simp [sdBary, sdV]

private lemma sdBary_E (e : ↥(edgeSet T)) (u : Fin m) :
    sdBary T (sdE T e) u = if u ∈ e.1 then 1 / 2 else 0 := by
  classical simp [sdBary, sdE]

private lemma sdBary_T (t : ↥T) (u : Fin m) :
    sdBary T (sdT T t) u = if u ∈ t.1 then 1 / 3 else 0 := by
  classical simp [sdBary, sdT]

private lemma sdBary_nonneg (b : Fin (sdCount T)) (u : Fin m) : 0 ≤ sdBary T b u := by
  classical
  dsimp only [sdBary]
  cases (sdEquiv T).symm b with
  | inl v => dsimp only; split_ifs <;> norm_num
  | inr s => cases s with
    | inl ie => dsimp only; split_ifs <;> norm_num
    | inr it => dsimp only; split_ifs <;> norm_num

private lemma sdBary_sum (hS : IsSurfaceComplex m T) (b : Fin (sdCount T)) :
    ∑ u : Fin m, sdBary T b u = 1 := by
  classical
  obtain ⟨s, rfl⟩ := (sdEquiv T).surjective b
  rcases s with v | (ie | it)
  · change ∑ u : Fin m, sdBary T (sdV T v) u = 1
    simp [sdBary_V]
  · have hEq : sdEquiv T (Sum.inr (Sum.inl ie)) = sdE T ((edgeSet T).equivFin.symm ie) := by simp [sdE]
    rw [hEq]
    have h2 : ((edgeSet T).equivFin.symm ie).1.card = 2 := ((mem_edgeSet T _).mp ((edgeSet T).equivFin.symm ie).2).1
    simp only [sdBary_E, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : Finset.univ.filter (fun u : Fin m => u ∈ ((edgeSet T).equivFin.symm ie).1) =
        ((edgeSet T).equivFin.symm ie).1 := by ext u; simp
    rw [hf, h2]; norm_num
  · have hEq : sdEquiv T (Sum.inr (Sum.inr it)) = sdT T (T.equivFin.symm it) := by simp [sdT]
    rw [hEq]
    have h3 : (T.equivFin.symm it).1.card = 3 := hS.1 _ (T.equivFin.symm it).2
    simp only [sdBary_T, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : Finset.univ.filter (fun u : Fin m => u ∈ (T.equivFin.symm it).1) =
        (T.equivFin.symm it).1 := by ext u; simp
    rw [hf, h3]; norm_num

private noncomputable def sdFun (hS : IsSurfaceComplex m T)
    (y : GeomReal (sdCount T) (sdTris T)) : GeomReal m T := by
  classical
  refine ⟨fun u => ∑ b : Fin (sdCount T), y.1 b * sdBary T b u,
    fun u => Finset.sum_nonneg fun b _ => mul_nonneg (y.2.1 b) (sdBary_nonneg T b u), ?_, ?_⟩
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sdBary_sum T hS, mul_one]
    exact y.2.2.1
  · obtain ⟨t', ht', hsupp⟩ := y.2.2.2
    obtain ⟨v, e, t, hve, het, rfl⟩ := (mem_sdTris T t').mp ht'
    refine ⟨t.1, t.2, fun u hu => ?_⟩
    by_contra hut
    apply hu
    apply Finset.sum_eq_zero
    intro b _
    by_cases hby : y.1 b = 0
    · simp [hby]
    · have hbmem := hsupp b hby
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
      rcases hbmem with rfl | rfl | rfl
      · have : u ≠ v := fun h => hut (h ▸ het hve)
        simp [sdBary_V, this]
      · have : u ∉ e.1 := fun h => hut (het h)
        simp [sdBary_E, this]
      · simp [sdBary_T, hut]

private lemma sdFun_continuous (hS : IsSurfaceComplex m T) : Continuous (sdFun T hS) := by
  refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
  exact continuous_finsetSum Finset.univ fun b _ =>
    ((continuous_apply b).comp continuous_subtype_val).mul continuous_const

private lemma sdFun_on_tri (hS : IsSurfaceComplex m T)
    (y : GeomReal (sdCount T) (sdTris T)) (v : Fin m) (e : ↥(edgeSet T)) (t : ↥T)
    (hsupp : ∀ b, y.1 b ≠ 0 → b ∈ ({sdV T v, sdE T e, sdT T t} : Finset (Fin (sdCount T))))
    (u : Fin m) :
    (sdFun T hS y).1 u =
      y.1 (sdV T v) * (if u = v then 1 else 0) +
      y.1 (sdE T e) * (if u ∈ e.1 then 1 / 2 else 0) +
      y.1 (sdT T t) * (if u ∈ t.1 then 1 / 3 else 0) := by
  classical
  dsimp only [sdFun]
  have hsub : ∑ b : Fin (sdCount T), y.1 b * sdBary T b u =
      ∑ b ∈ ({sdV T v, sdE T e, sdT T t} : Finset (Fin (sdCount T))), y.1 b * sdBary T b u := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have : y.1 b = 0 := by by_contra hne; exact hb (hsupp b hne)
    simp [this]
  rw [hsub, Finset.sum_insert (by simp [sdV_ne_sdE, sdV_ne_sdT]),
    Finset.sum_insert (by simp [sdE_ne_sdT]), Finset.sum_singleton,
    sdBary_V, sdBary_E, sdBary_T]
  ring

private lemma sdFun_injective (hS : IsSurfaceComplex m T) : Function.Injective (sdFun T hS) := by
  classical
  have hyT_det : ∀ (y : GeomReal (sdCount T) (sdTris T)) (t : ↥T),
      y.1 (sdT T t) = if Finset.univ.filter (fun u : Fin m => (sdFun T hS y).1 u ≠ 0) = t.1
        then 3 * (t.1.inf' (Finset.card_pos.mp (by rw [hS.1 t.1 t.2]; omega)) (sdFun T hS y).1)
        else 0 := by
    intro y t
    obtain ⟨t', ht', hsupp⟩ := y.2.2.2
    obtain ⟨v, e, t₀, hve, het₀, rfl⟩ := (mem_sdTris T t').mp ht'
    have hform := sdFun_on_tri T hS y v e t₀ hsupp
    by_cases hpos : 0 < y.1 (sdT T t₀)
    · have hsupp_eq : Finset.univ.filter (fun u : Fin m => (sdFun T hS y).1 u ≠ 0) = t₀.1 := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hform u]
        constructor
        · intro hne
          by_contra hut
          have huv : u ≠ v := fun h => hut (h ▸ het₀ hve)
          have hue : u ∉ e.1 := fun h => hut (het₀ h)
          simp [huv, hue, hut] at hne
        · intro hut
          have h1 : 0 ≤ y.1 (sdV T v) * (if u = v then 1 else 0) :=
            mul_nonneg (y.2.1 _) (by split_ifs <;> norm_num)
          have h2 : 0 ≤ y.1 (sdE T e) * (if u ∈ e.1 then 1 / 2 else 0) :=
            mul_nonneg (y.2.1 _) (by split_ifs <;> norm_num)
          have h3 : 0 < y.1 (sdT T t₀) * (if u ∈ t₀.1 then 1 / 3 else 0) := by
            rw [if_pos hut]; positivity
          linarith
      by_cases htt : t = t₀
      · subst t
        rw [if_pos hsupp_eq]
        have hdiff : (t₀.1 \ e.1).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr het₀, hS.1 t₀.1 t₀.2,
            ((mem_edgeSet T e.1).mp e.2).1]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff
        have hw_mem : w ∈ t₀.1 \ e.1 := by rw [hw_eq]; simp
        have hwt : w ∈ t₀.1 := (Finset.mem_sdiff.mp hw_mem).1
        have hwe : w ∉ e.1 := (Finset.mem_sdiff.mp hw_mem).2
        have hwv : w ≠ v := fun h => hwe (h ▸ hve)
        have hinf : t₀.1.inf' (Finset.card_pos.mp (by rw [hS.1 t₀.1 t₀.2]; omega)) (sdFun T hS y).1 =
            y.1 (sdT T t₀) * (1 / 3) := by
          apply le_antisymm
          · calc t₀.1.inf' _ (sdFun T hS y).1 ≤ (sdFun T hS y).1 w := Finset.inf'_le _ hwt
              _ = y.1 (sdT T t₀) * (1 / 3) := by rw [hform w]; simp [hwv, hwe, hwt]
          · apply Finset.le_inf'
            intro u hut
            rw [hform u, if_pos hut]
            have h1 : 0 ≤ y.1 (sdV T v) * (if u = v then 1 else 0) :=
              mul_nonneg (y.2.1 _) (by split_ifs <;> norm_num)
            have h2 : 0 ≤ y.1 (sdE T e) * (if u ∈ e.1 then 1 / 2 else 0) :=
              mul_nonneg (y.2.1 _) (by split_ifs <;> norm_num)
            linarith
        rw [hinf]; ring
      · have hne : t₀.1 ≠ t.1 := fun h => htt (Subtype.ext h.symm)
        rw [hsupp_eq, if_neg hne]
        by_contra hnz
        have hmem := hsupp (sdT T t) hnz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact sdV_ne_sdT T _ _ h.symm
        · exact sdE_ne_sdT T _ _ h.symm
        · exact htt (sdT_inj T h)
    · have hy0 : y.1 (sdT T t₀) = 0 := le_antisymm (not_lt.mp hpos) (y.2.1 _)
      have hsub : Finset.univ.filter (fun u : Fin m => (sdFun T hS y).1 u ≠ 0) ⊆ e.1 := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hform u, hy0, zero_mul, add_zero] at hu
        by_contra hue
        have huv : u ≠ v := fun h => hue (h ▸ hve)
        simp [huv, hue] at hu
      have hne : Finset.univ.filter (fun u : Fin m => (sdFun T hS y).1 u ≠ 0) ≠ t.1 := by
        intro heq
        have hcard := Finset.card_le_card hsub
        rw [heq, hS.1 t.1 t.2, ((mem_edgeSet T e.1).mp e.2).1] at hcard
        omega
      rw [if_neg hne]
      by_cases htt : t = t₀
      · exact htt ▸ hy0
      · by_contra hnz
        have hmem := hsupp (sdT T t) hnz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact sdV_ne_sdT T _ _ h.symm
        · exact sdE_ne_sdT T _ _ h.symm
        · exact htt (sdT_inj T h)
  let remE : GeomReal (sdCount T) (sdTris T) → Fin m → ℝ := fun y u =>
    (sdFun T hS y).1 u - ∑ t : ↥T, y.1 (sdT T t) * (if u ∈ t.1 then 1 / 3 else 0)
  have hremE_form : ∀ (y : GeomReal (sdCount T) (sdTris T)) (v : Fin m) (e : ↥(edgeSet T)) (t₀ : ↥T),
      (∀ b, y.1 b ≠ 0 → b ∈ ({sdV T v, sdE T e, sdT T t₀} : Finset (Fin (sdCount T)))) →
      ∀ u : Fin m, remE y u =
        y.1 (sdV T v) * (if u = v then 1 else 0) +
        y.1 (sdE T e) * (if u ∈ e.1 then 1 / 2 else 0) := by
    intro y v e t₀ hsupp u
    dsimp only [remE]
    rw [sdFun_on_tri T hS y v e t₀ hsupp u]
    have hsum : ∑ t : ↥T, y.1 (sdT T t) * (if u ∈ t.1 then 1 / 3 else 0) =
        y.1 (sdT T t₀) * (if u ∈ t₀.1 then 1 / 3 else 0) := by
      rw [Finset.sum_eq_single t₀]
      · intro t _ htt
        have h0 : y.1 (sdT T t) = 0 := by
          by_contra hnz
          have hmem := hsupp (sdT T t) hnz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact sdV_ne_sdT T _ _ h.symm
          · exact sdE_ne_sdT T _ _ h.symm
          · exact htt (sdT_inj T h)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    rw [hsum]; ring
  have hyE_det : ∀ (y : GeomReal (sdCount T) (sdTris T)) (e : ↥(edgeSet T)),
      y.1 (sdE T e) = if Finset.univ.filter (fun u : Fin m => remE y u ≠ 0) = e.1
        then 2 * (e.1.inf' (Finset.card_pos.mp (by rw [((mem_edgeSet T e.1).mp e.2).1]; omega)) (remE y))
        else 0 := by
    intro y e
    obtain ⟨t', ht', hsupp⟩ := y.2.2.2
    obtain ⟨v, e₀, t₀, hve₀, _, rfl⟩ := (mem_sdTris T t').mp ht'
    have hform := hremE_form y v e₀ t₀ hsupp
    by_cases hpos : 0 < y.1 (sdE T e₀)
    · have hsupp_eq : Finset.univ.filter (fun u : Fin m => remE y u ≠ 0) = e₀.1 := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hform u]
        constructor
        · intro hne
          by_contra hue
          have huv : u ≠ v := fun h => hue (h ▸ hve₀)
          simp [huv, hue] at hne
        · intro hue
          have h1 : 0 ≤ y.1 (sdV T v) * (if u = v then 1 else 0) :=
            mul_nonneg (y.2.1 _) (by split_ifs <;> norm_num)
          have h2 : 0 < y.1 (sdE T e₀) * (if u ∈ e₀.1 then 1 / 2 else 0) := by
            rw [if_pos hue]; positivity
          linarith
      by_cases hee : e = e₀
      · subst e
        rw [if_pos hsupp_eq]
        obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp ((mem_edgeSet T e₀.1).mp e₀.2).1
        obtain ⟨w, hwe, hwv⟩ : ∃ w ∈ e₀.1, w ≠ v := by
          by_cases h1 : a = v
          · exact ⟨b, by rw [heab]; simp, h1 ▸ hab.symm⟩
          · exact ⟨a, by rw [heab]; simp, h1⟩
        have hinf : e₀.1.inf' (Finset.card_pos.mp (by rw [((mem_edgeSet T e₀.1).mp e₀.2).1]; omega)) (remE y) =
            y.1 (sdE T e₀) * (1 / 2) := by
          apply le_antisymm
          · calc e₀.1.inf' _ (remE y) ≤ remE y w := Finset.inf'_le _ hwe
              _ = y.1 (sdE T e₀) * (1 / 2) := by rw [hform w]; simp [hwv, hwe]
          · apply Finset.le_inf'
            intro u hue
            rw [hform u, if_pos hue]
            have h1 : 0 ≤ y.1 (sdV T v) * (if u = v then 1 else 0) :=
              mul_nonneg (y.2.1 _) (by split_ifs <;> norm_num)
            linarith
        rw [hinf]; ring
      · have hne : e₀.1 ≠ e.1 := fun h => hee (Subtype.ext h.symm)
        rw [hsupp_eq, if_neg hne]
        by_contra hnz
        have hmem := hsupp (sdE T e) hnz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact sdV_ne_sdE T _ _ h.symm
        · exact hee (sdE_inj T h)
        · exact sdE_ne_sdT T _ _ h
    · have hy0 : y.1 (sdE T e₀) = 0 := le_antisymm (not_lt.mp hpos) (y.2.1 _)
      have hsub : Finset.univ.filter (fun u : Fin m => remE y u ≠ 0) ⊆ {v} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hform u, hy0, zero_mul, add_zero] at hu
        by_contra huv
        simp only [Finset.mem_singleton] at huv
        simp [huv] at hu
      have hne : Finset.univ.filter (fun u : Fin m => remE y u ≠ 0) ≠ e.1 := by
        intro heq
        have hcard := Finset.card_le_card hsub
        rw [heq, ((mem_edgeSet T e.1).mp e.2).1, Finset.card_singleton] at hcard
        omega
      rw [if_neg hne]
      by_cases hee : e = e₀
      · exact hee ▸ hy0
      · by_contra hnz
        have hmem := hsupp (sdE T e) hnz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact sdV_ne_sdE T _ _ h.symm
        · exact hee (sdE_inj T h)
        · exact sdE_ne_sdT T _ _ h
  let remV : GeomReal (sdCount T) (sdTris T) → Fin m → ℝ := fun y u =>
    remE y u - ∑ e : ↥(edgeSet T), y.1 (sdE T e) * (if u ∈ e.1 then 1 / 2 else 0)
  have hyV_det : ∀ (y : GeomReal (sdCount T) (sdTris T)) (u : Fin m), y.1 (sdV T u) = remV y u := by
    intro y u
    obtain ⟨t', ht', hsupp⟩ := y.2.2.2
    obtain ⟨v, e₀, t₀, _, _, rfl⟩ := (mem_sdTris T t').mp ht'
    dsimp only [remV]
    rw [hremE_form y v e₀ t₀ hsupp u]
    have hsum : ∑ e : ↥(edgeSet T), y.1 (sdE T e) * (if u ∈ e.1 then 1 / 2 else 0) =
        y.1 (sdE T e₀) * (if u ∈ e₀.1 then 1 / 2 else 0) := by
      rw [Finset.sum_eq_single e₀]
      · intro e _ hee
        have h0 : y.1 (sdE T e) = 0 := by
          by_contra hnz
          have hmem := hsupp (sdE T e) hnz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact sdV_ne_sdE T _ _ h.symm
          · exact hee (sdE_inj T h)
          · exact sdE_ne_sdT T _ _ h
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    rw [hsum]
    by_cases huv : u = v
    · subst huv; simp
    · have h0 : y.1 (sdV T u) = 0 := by
        by_contra hnz
        have hmem := hsupp (sdV T u) hnz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact huv (sdV_inj T h)
        · exact sdV_ne_sdE T _ _ h
        · exact sdV_ne_sdT T _ _ h
      simp [huv, h0]
  intro y₁ y₂ hEq
  have hT_eq : ∀ t : ↥T, y₁.1 (sdT T t) = y₂.1 (sdT T t) := fun t => by
    rw [hyT_det y₁ t, hyT_det y₂ t, hEq]
  have hremE_eq : remE y₁ = remE y₂ := by
    ext u; dsimp only [remE]; rw [hEq]
    congr 1; exact Finset.sum_congr rfl fun t _ => by rw [hT_eq t]
  have hE_eq : ∀ e : ↥(edgeSet T), y₁.1 (sdE T e) = y₂.1 (sdE T e) := fun e => by
    rw [hyE_det y₁ e, hyE_det y₂ e, hremE_eq]
  have hV_eq : ∀ u : Fin m, y₁.1 (sdV T u) = y₂.1 (sdV T u) := fun u => by
    rw [hyV_det y₁ u, hyV_det y₂ u]; dsimp only [remV]; rw [hremE_eq]
    congr 1; exact Finset.sum_congr rfl fun e _ => by rw [hE_eq e]
  apply Subtype.ext
  ext b
  obtain ⟨s, rfl⟩ := (sdEquiv T).surjective b
  rcases s with u | (ie | it)
  · exact hV_eq u
  · have hEq' : sdEquiv T (Sum.inr (Sum.inl ie)) = sdE T ((edgeSet T).equivFin.symm ie) := by simp [sdE]
    rw [hEq']; exact hE_eq _
  · have hEq' : sdEquiv T (Sum.inr (Sum.inr it)) = sdT T (T.equivFin.symm it) := by simp [sdT]
    rw [hEq']; exact hT_eq _

private lemma sdFun_surjective (hS : IsSurfaceComplex m T) : Function.Surjective (sdFun T hS) := by
  classical
  intro x
  obtain ⟨t, htT, hsupp⟩ := x.2.2.2
  obtain ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, ht₀⟩ := card_three_eq (hS.1 t htT)
  have hsort : ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} ∧
      x.1 c ≤ x.1 b ∧ x.1 b ≤ x.1 a := by
    rcases le_total (x.1 a₀) (x.1 b₀) with h1 | h1
    · rcases le_total (x.1 b₀) (x.1 c₀) with h2 | h2
      · exact ⟨c₀, b₀, a₀, hbc₀.symm, hac₀.symm, hab₀.symm,
          by rw [ht₀]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h1, h2⟩
      · rcases le_total (x.1 a₀) (x.1 c₀) with h3 | h3
        · exact ⟨b₀, c₀, a₀, hbc₀, hab₀.symm, hac₀.symm,
            by rw [ht₀]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h2⟩
        · exact ⟨b₀, a₀, c₀, hab₀.symm, hbc₀, hac₀,
            by rw [ht₀]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h1⟩
    · rcases le_total (x.1 a₀) (x.1 c₀) with h2 | h2
      · exact ⟨c₀, a₀, b₀, hac₀.symm, hbc₀.symm, hab₀,
          by rw [ht₀]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h1, h2⟩
      · rcases le_total (x.1 b₀) (x.1 c₀) with h3 | h3
        · exact ⟨a₀, c₀, b₀, hac₀, hab₀, hbc₀.symm,
            by rw [ht₀]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h2⟩
        · exact ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, ht₀, h3, h1⟩
  obtain ⟨a, b, c, hab, hac, hbc, htabc, hcb, hba⟩ := hsort
  have heab_mem : ({a, b} : Finset (Fin m)) ∈ edgeSet T :=
    (mem_edgeSet T _).mpr ⟨Finset.card_pair hab, t, htT, fun z hz => by
      rw [htabc]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
  let eab : ↥(edgeSet T) := ⟨{a, b}, heab_mem⟩
  let tSub : ↥T := ⟨t, htT⟩
  have hx_sum : x.1 a + x.1 b + x.1 c = 1 := by
    have h1 : ∑ u : Fin m, x.1 u = ∑ u ∈ t, x.1 u := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      by_contra hne; exact hu (hsupp u hne)
    have h2 : ∑ u ∈ t, x.1 u = x.1 a + x.1 b + x.1 c := by
      rw [htabc, Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
      ring
    linarith [x.2.2.1, h1, h2]
  let y : GeomReal (sdCount T) (sdTris T) :=
    ⟨fun z => if z = sdV T a then x.1 a - x.1 b
      else if z = sdE T eab then 2 * (x.1 b - x.1 c)
      else if z = sdT T tSub then 3 * x.1 c
      else 0,
      fun z => by dsimp only; split_ifs <;> linarith [x.2.1 c],
      by
        have hsub : ∑ z : Fin (sdCount T), (if z = sdV T a then x.1 a - x.1 b
            else if z = sdE T eab then 2 * (x.1 b - x.1 c)
            else if z = sdT T tSub then 3 * x.1 c else 0) =
            ∑ z ∈ ({sdV T a, sdE T eab, sdT T tSub} : Finset (Fin (sdCount T))),
              (if z = sdV T a then x.1 a - x.1 b
              else if z = sdE T eab then 2 * (x.1 b - x.1 c)
              else if z = sdT T tSub then 3 * x.1 c else 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          simp [hz.1, hz.2.1, hz.2.2]
        dsimp only
        rw [hsub, Finset.sum_insert (by simp [sdV_ne_sdE, sdV_ne_sdT]),
          Finset.sum_insert (by simp [sdE_ne_sdT]), Finset.sum_singleton]
        simp only [↓reduceIte, (sdV_ne_sdE T a eab).symm, (sdV_ne_sdT T a tSub).symm,
          (sdE_ne_sdT T eab tSub).symm]
        linarith,
      ⟨{sdV T a, sdE T eab, sdT T tSub}, (mem_sdTris T _).mpr ⟨a, eab, tSub, by simp [eab], fun z hz => by
        change z ∈ t; rw [htabc]; simp only [eab, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto, rfl⟩,
        fun z hz => by
          dsimp only at hz
          by_cases h1 : z = sdV T a
          · simp [h1]
          · by_cases h2 : z = sdE T eab
            · simp [h2]
            · by_cases h3 : z = sdT T tSub
              · simp [h3]
              · simp [h1, h2, h3] at hz⟩⟩
  refine ⟨y, ?_⟩
  apply Subtype.ext
  ext u
  have hform := sdFun_on_tri T hS y a eab tSub (fun z hz => by
    dsimp only [y] at hz
    by_cases h1 : z = sdV T a
    · simp [h1]
    · by_cases h2 : z = sdE T eab
      · simp [h2]
      · by_cases h3 : z = sdT T tSub
        · simp [h3]
        · simp [h1, h2, h3] at hz) u
  rw [hform]
  have hyV : y.1 (sdV T a) = x.1 a - x.1 b := by simp [y]
  have hyE : y.1 (sdE T eab) = 2 * (x.1 b - x.1 c) := by simp [y, (sdV_ne_sdE T a eab).symm]
  have hyT : y.1 (sdT T tSub) = 3 * x.1 c := by
    simp [y, (sdV_ne_sdT T a tSub).symm, (sdE_ne_sdT T eab tSub).symm]
  rw [hyV, hyE, hyT]
  by_cases hua : u = a
  · subst u
    have h1 : a ∈ eab.1 := by simp [eab]
    have h2 : a ∈ tSub.1 := by simp [tSub, htabc]
    simp only [↓reduceIte, h1, h2]; ring
  · by_cases hub : u = b
    · subst u
      have h1 : b ∈ eab.1 := by simp [eab]
      have h2 : b ∈ tSub.1 := by simp [tSub, htabc]
      simp only [hua, ↓reduceIte, h1, h2]; ring
    · by_cases huc : u = c
      · subst u
        have h1 : c ∉ eab.1 := by simp [eab, hac.symm, hbc.symm]
        have h2 : c ∈ tSub.1 := by simp [tSub, htabc]
        simp only [hua, h1, h2, ↓reduceIte]; ring
      · have h1 : u ∉ eab.1 := by simp [eab, hua, hub]
        have h2 : u ∉ tSub.1 := by simp [tSub, htabc, hua, hub, huc]
        have hx0 : x.1 u = 0 := by
          by_contra hne
          have := hsupp u hne
          rw [htabc] at this
          simp [hua, hub, huc] at this
        simp only [hua, h1, h2, ↓reduceIte, hx0]; ring

private lemma sd_bdry_edge (hS : IsSurfaceComplex m T)
    (e' : Finset (Fin (sdCount T))) (he' : IsBoundaryEdge (sdTris T) e') :
    ∃ e : Finset (Fin m), IsBoundaryEdge T e ∧
      ∀ y : GeomReal (sdCount T) (sdTris T),
        (∀ b, y.1 b ≠ 0 → b ∈ e') → ∀ a, (sdFun T hS y).1 a ≠ 0 → a ∈ e := by
  classical
  obtain ⟨he'2, he'1⟩ := he'
  obtain ⟨t', ht'_eq⟩ := Finset.card_eq_one.mp he'1
  have ht'_mem : t' ∈ sdTris T ∧ e' ⊆ t' :=
    Finset.mem_filter.mp (by rw [ht'_eq]; exact Finset.mem_singleton_self _)
  obtain ⟨v, e, t, hve, het, rfl⟩ := (mem_sdTris T t').mp ht'_mem.1
  have hsub_cases : e' = {sdV T v, sdE T e} ∨ e' = {sdV T v, sdT T t} ∨ e' = {sdE T e, sdT T t} := by
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he'2
    have hp := ht'_mem.2 (by simp : p ∈ ({p, q} : Finset (Fin (sdCount T))))
    have hq := ht'_mem.2 (by simp : q ∈ ({p, q} : Finset (Fin (sdCount T))))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hpq
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl hpq
  rcases hsub_cases with rfl | rfl | rfl
  · refine ⟨e.1, ⟨((mem_edgeSet T e.1).mp e.2).1, ?_⟩, ?_⟩
    · have hfilt : T.filter (fun s => e.1 ⊆ s) = {t.1} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hsT, hes⟩
          have hmem : ({sdV T v, sdE T e, sdT T ⟨s, hsT⟩} : Finset (Fin (sdCount T))) ∈
              (sdTris T).filter (fun q => ({sdV T v, sdE T e} : Finset (Fin (sdCount T))) ⊆ q) := by
            refine Finset.mem_filter.mpr ⟨(mem_sdTris T _).mpr ⟨v, e, ⟨s, hsT⟩, hve, hes, rfl⟩, ?_⟩
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
          rw [ht'_eq, Finset.mem_singleton] at hmem
          exact congrArg Subtype.val (sdTriple_eq T hmem).2.2
        · rintro rfl; exact ⟨t.2, het⟩
      rw [hfilt, Finset.card_singleton]
    · intro y hy a ha
      change (∑ b : Fin (sdCount T), y.1 b * sdBary T b a) ≠ 0 at ha
      by_contra hae
      apply ha
      apply Finset.sum_eq_zero
      intro b _
      by_cases hby : y.1 b = 0
      · simp [hby]
      · have hb := hy b hby
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · have : a ≠ v := fun h => hae (h ▸ hve)
          simp [sdBary_V, this]
        · simp [sdBary_E, hae]
  · exfalso
    have hdiff : (t.1 \ e.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr het, hS.1 t.1 t.2, ((mem_edgeSet T e.1).mp e.2).1]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff
    have hz_mem : z ∈ t.1 \ e.1 := by rw [hz_eq]; simp
    have hzt : z ∈ t.1 := (Finset.mem_sdiff.mp hz_mem).1
    have hze : z ∉ e.1 := (Finset.mem_sdiff.mp hz_mem).2
    have hvz : v ≠ z := fun h => hze (h ▸ hve)
    have he₂_mem : ({v, z} : Finset (Fin m)) ∈ edgeSet T :=
      (mem_edgeSet T _).mpr ⟨Finset.card_pair hvz, t.1, t.2, fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact het hve
        · exact hzt⟩
    let e₂ : ↥(edgeSet T) := ⟨{v, z}, he₂_mem⟩
    have he₂_ne : e₂ ≠ e := fun h => hze (by rw [← congrArg Subtype.val h]; simp [e₂])
    have hmem : ({sdV T v, sdE T e₂, sdT T t} : Finset (Fin (sdCount T))) ∈
        (sdTris T).filter (fun q => ({sdV T v, sdT T t} : Finset (Fin (sdCount T))) ⊆ q) := by
      refine Finset.mem_filter.mpr ⟨(mem_sdTris T _).mpr ⟨v, e₂, t, by simp [e₂], fun q hq => by
        simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact het hve
        · exact hzt, rfl⟩, ?_⟩
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
    rw [ht'_eq, Finset.mem_singleton] at hmem
    exact he₂_ne (sdTriple_eq T hmem).2.1
  · exfalso
    obtain ⟨u, w, huw, heuw⟩ := Finset.card_eq_two.mp ((mem_edgeSet T e.1).mp e.2).1
    obtain ⟨v₂, hv₂e, hv₂_ne⟩ : ∃ v₂ ∈ e.1, v₂ ≠ v := by
      by_cases h1 : u = v
      · exact ⟨w, by rw [heuw]; simp, h1 ▸ huw.symm⟩
      · exact ⟨u, by rw [heuw]; simp, h1⟩
    have hmem : ({sdV T v₂, sdE T e, sdT T t} : Finset (Fin (sdCount T))) ∈
        (sdTris T).filter (fun q => ({sdE T e, sdT T t} : Finset (Fin (sdCount T))) ⊆ q) := by
      refine Finset.mem_filter.mpr ⟨(mem_sdTris T _).mpr ⟨v₂, e, t, hv₂e, het, rfl⟩, ?_⟩
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
    rw [ht'_eq, Finset.mem_singleton] at hmem
    exact hv₂_ne (sdTriple_eq T hmem).1

private lemma sd_mesh_shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : IsSurfaceComplex m T) (P : Fin m → E) (D : ℝ) (hD : 0 ≤ D)
    (hmesh : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, ‖P a - P b‖ ≤ D) :
    let P₁ : Fin (sdCount T) → E := fun b => ∑ u : Fin m, sdBary T b u • P u
    ∀ t' ∈ sdTris T, ∀ x ∈ t', ∀ y ∈ t', ‖P₁ x - P₁ y‖ ≤ (2 / 3 : ℝ) * D := by
  classical
  intro P₁ t' ht' x hx y hy
  obtain ⟨v, e, t, hve, het, rfl⟩ := (mem_sdTris T t').mp ht'
  obtain ⟨u, w, huw, heuw⟩ := Finset.card_eq_two.mp ((mem_edgeSet T e.1).mp e.2).1
  have hdiff : (t.1 \ e.1).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr het, hS.1 t.1 t.2, ((mem_edgeSet T e.1).mp e.2).1]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff
  have hz_mem : z ∈ t.1 \ e.1 := by rw [hz_eq]; simp
  have hzt : z ∈ t.1 := (Finset.mem_sdiff.mp hz_mem).1
  have hze : z ∉ e.1 := (Finset.mem_sdiff.mp hz_mem).2
  have hzu : z ≠ u := fun h => hze (by rw [heuw, h]; simp)
  have hzw : z ≠ w := fun h => hze (by rw [heuw, h]; simp)
  have ht_triple : t.1 = {u, w, z} := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      by_cases h1 : q = u
      · exact Or.inl h1
      · by_cases h2 : q = w
        · exact Or.inr (Or.inl h2)
        · have : q ∈ t.1 \ e.1 := Finset.mem_sdiff.mpr ⟨hq, by rw [heuw]; simp [h1, h2]⟩
          rw [hz_eq, Finset.mem_singleton] at this
          exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl)
      · exact het (by rw [heuw]; simp)
      · exact het (by rw [heuw]; simp)
      · exact hzt
  obtain ⟨b, hab, he_vb, ht_vbz, hbz, hvz⟩ :
      ∃ b : Fin m, v ≠ b ∧ e.1 = {v, b} ∧ t.1 = {v, b, z} ∧ b ≠ z ∧ v ≠ z := by
    rw [heuw] at hve
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact ⟨w, huw, heuw, ht_triple, hzw.symm, hzu.symm⟩
    · exact ⟨u, huw.symm, by rw [heuw, Finset.pair_comm],
        by rw [ht_triple]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
        hzu.symm, hzw.symm⟩
  have hPv : P₁ (sdV T v) = P v := by
    dsimp only [P₁]; simp [sdBary_V]
  have hPe : P₁ (sdE T e) = (1 / 2 : ℝ) • P v + (1 / 2 : ℝ) • P b := by
    dsimp only [P₁]
    have h1 : ∑ q : Fin m, sdBary T (sdE T e) q • P q = ∑ q ∈ e.1, sdBary T (sdE T e) q • P q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq; simp [sdBary_E, hq]
    rw [h1, he_vb, Finset.sum_pair hab, sdBary_E, sdBary_E]
    simp [he_vb]
  have hPt : P₁ (sdT T t) = (1 / 3 : ℝ) • P v + (1 / 3 : ℝ) • P b + (1 / 3 : ℝ) • P z := by
    dsimp only [P₁]
    have h1 : ∑ q : Fin m, sdBary T (sdT T t) q • P q = ∑ q ∈ t.1, sdBary T (sdT T t) q • P q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq; simp [sdBary_T, hq]
    rw [h1, ht_vbz, Finset.sum_insert (by simp [hab, hvz]),
      Finset.sum_insert (by simp [hbz]), Finset.sum_singleton, sdBary_T, sdBary_T, sdBary_T]
    simp [ht_vbz, add_assoc]
  have h12 := bary_step_norm hD
    (hmesh t.1 t.2 v (by rw [ht_vbz]; simp) b (by rw [ht_vbz]; simp))
    (hmesh t.1 t.2 v (by rw [ht_vbz]; simp) z (by rw [ht_vbz]; simp))
    (hmesh t.1 t.2 b (by rw [ht_vbz]; simp) z (by rw [ht_vbz]; simp))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · rw [sub_self, norm_zero]; positivity
  · rw [hPv, hPe]; exact h12.1
  · rw [hPv, hPt]; exact h12.2.1
  · rw [norm_sub_rev, hPv, hPe]; exact h12.1
  · rw [sub_self, norm_zero]; positivity
  · rw [hPe, hPt]; exact h12.2.2
  · rw [norm_sub_rev, hPv, hPt]; exact h12.2.1
  · rw [norm_sub_rev, hPe, hPt]; exact h12.2.2
  · rw [sub_self, norm_zero]; positivity

end BarySubdiv

private lemma one_barycentric_subdivision
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (T : Finset (Finset (Fin m))) (hS : IsSurfaceComplex m T)
    (P : Fin m → E) (D : ℝ) (hD : 0 ≤ D)
    (hmesh : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, ‖P a - P b‖ ≤ D) :
    ∃ (m₁ : ℕ) (T₁ : Finset (Finset (Fin m₁)))
      (sd : GeomReal m₁ T₁ ≃ₜ GeomReal m T) (P₁ : Fin m₁ → E),
      IsSurfaceComplex m₁ T₁ ∧
      (∀ y : GeomReal m₁ T₁, ∑ a : Fin m, (sd y).1 a • P a = ∑ b : Fin m₁, y.1 b • P₁ b) ∧
      (∀ t' ∈ T₁, ∀ a ∈ t', ∀ b ∈ t', ‖P₁ a - P₁ b‖ ≤ (2 / 3 : ℝ) * D) ∧
      (∀ e' : Finset (Fin m₁), IsBoundaryEdge T₁ e' →
        ∃ e : Finset (Fin m), IsBoundaryEdge T e ∧
          ∀ y : GeomReal m₁ T₁, (∀ b, y.1 b ≠ 0 → b ∈ e') → ∀ a, (sd y).1 a ≠ 0 → a ∈ e) := by
  have : CompactSpace (GeomReal (sdCount T) (sdTris T)) := isCompact_geomReal (sdCount T) (sdTris T)
  let sd : GeomReal (sdCount T) (sdTris T) ≃ₜ GeomReal m T :=
    (sdFun_continuous T hS).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (sdFun T hS) ⟨sdFun_injective T hS, sdFun_surjective T hS⟩)
  let P₁ : Fin (sdCount T) → E := fun b => ∑ u : Fin m, sdBary T b u • P u
  refine ⟨sdCount T, sdTris T, sd, P₁, sd_isSurfaceComplex T hS, ?_,
    sd_mesh_shrink T hS P D hD hmesh, sd_bdry_edge T hS⟩
  intro y
  change ∑ a : Fin m, (∑ b : Fin (sdCount T), y.1 b * sdBary T b a) • P a =
    ∑ b : Fin (sdCount T), y.1 b • (∑ a : Fin m, sdBary T b a • P a)
  simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

private lemma iterated_barycentric_subdivision
    (m : ℕ) (T : Finset (Finset (Fin m))) (hS : IsSurfaceComplex m T) (n : ℕ) :
    ∃ (m' : ℕ) (T' : Finset (Finset (Fin m')))
      (sd : GeomReal m' T' ≃ₜ GeomReal m T) (P : Fin m' → (Fin m → ℝ)),
      IsSurfaceComplex m' T' ∧
      (∀ y : GeomReal m' T', (sd y).1 = ∑ b : Fin m', y.1 b • P b) ∧
      (∀ t ∈ T', ∀ a ∈ t, ∀ b ∈ t, ‖P a - P b‖ ≤ (2 / 3 : ℝ) ^ n) ∧
      (∀ e' : Finset (Fin m'), IsBoundaryEdge T' e' →
        ∃ e : Finset (Fin m), IsBoundaryEdge T e ∧
          ∀ y : GeomReal m' T', (∀ b, y.1 b ≠ 0 → b ∈ e') → ∀ a, (sd y).1 a ≠ 0 → a ∈ e) := by
  classical
  induction n with
  | zero =>
    let P₀ : Fin m → (Fin m → ℝ) := fun v u => if u = v then 1 else 0
    refine ⟨m, T, Homeomorph.refl _, P₀, hS, ?_, ?_, ?_⟩
    · intro y
      ext u
      change y.1 u = (∑ b : Fin m, y.1 b • P₀ b) u
      rw [Finset.sum_apply]
      simp [P₀]
    · intro t _ a _ b _
      rw [pow_zero]
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro u
      change ‖P₀ a u - P₀ b u‖ ≤ 1
      dsimp only [P₀]
      split_ifs <;> norm_num
    · intro e' he'
      exact ⟨e', he', fun y hy a ha => hy a ha⟩
  | succ n ih =>
    obtain ⟨m_n, T_n, sd_n, P_n, hS_n, hlin_n, hmesh_n, hbdry_n⟩ := ih
    obtain ⟨m₁, T₁, sd₁, P₁, hS₁, hlin₁, hmesh₁, hbdry₁⟩ :=
      one_barycentric_subdivision m_n T_n hS_n P_n ((2 / 3 : ℝ) ^ n) (by positivity) hmesh_n
    refine ⟨m₁, T₁, sd₁.trans sd_n, P₁, hS₁, ?_, ?_, ?_⟩
    · intro y
      change (sd_n (sd₁ y)).1 = ∑ b : Fin m₁, y.1 b • P₁ b
      rw [hlin_n (sd₁ y), hlin₁ y]
    · intro t ht a ha b hb
      rw [pow_succ, mul_comm]
      exact hmesh₁ t ht a ha b hb
    · intro e' he'
      obtain ⟨e_n, he_n, hmap₁⟩ := hbdry₁ e' he'
      obtain ⟨e, he, hmap_n⟩ := hbdry_n e_n he_n
      exact ⟨e, he, fun y hy a ha => hmap_n (sd₁ y) (hmap₁ y hy) a ha⟩

private lemma prove_H1 : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro M _ _ m T f hsub k U hU_open hU_cover
  have hcomp : IsCompact (Set.univ : Set (GeomReal m T)) :=
    (isCompact_geomReal m T).isCompact_univ
  have hopen_pre : ∀ i : Fin k, IsOpen (f ⁻¹' U i) := fun i =>
    (hU_open i).preimage hsub.2.1.continuous
  have hcover_pre : (Set.univ : Set (GeomReal m T)) ⊆ ⋃ i : Fin k, f ⁻¹' U i := by
    intro x _
    have hfx : f x ∈ ⋃ i : Fin k, U i := by rw [hU_cover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hfx
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hcomp hopen_pre hcover_pre
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (2 / 3 : ℝ) < 1)
  obtain ⟨m', T', sd, P, hS', hlin, hmesh, hbdry⟩ :=
    iterated_barycentric_subdivision m T hsub.1 n
  let f' : GeomReal m' T' → M := f ∘ sd
  have hrange : Set.range f' = Set.range f := by
    ext y
    simp only [f', mem_range, Function.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨sd x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨sd.symm x, by simp⟩
  have hf'_sub : IsTriangulatedSubsurface M m' T' f' := by
    refine ⟨hS', hsub.2.1.comp sd.isEmbedding, ?_⟩
    intro e' he' y hy
    obtain ⟨e, he, hmap⟩ := hbdry e' he'
    rw [hrange]
    exact hsub.2.2 e he (sd y) (hmap y hy)
  refine ⟨m', T', f', hf'_sub, hrange, ?_⟩
  intro t ht
  have ht_pos : 0 < t.card := by rw [hS'.1 t ht]; omega
  obtain ⟨v₀, hv₀t⟩ := Finset.card_pos.mp ht_pos
  let y₀ : GeomReal m' T' :=
    ⟨fun b => if b = v₀ then 1 else 0,
      fun b => by dsimp only; split_ifs <;> norm_num,
      by simp,
      ⟨t, ht, fun b hb => by
        by_cases h : b = v₀
        · exact h ▸ hv₀t
        · simp [h] at hb⟩⟩
  have hsd_y₀ : (sd y₀).1 = P v₀ := by
    rw [hlin y₀]
    simp [y₀]
  obtain ⟨i, hi⟩ := hleb (sd y₀) (mem_univ _)
  refine ⟨i, ?_⟩
  rintro _ ⟨y, hy_supp, rfl⟩
  apply hi
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hlin y, hsd_y₀]
  have hsum_eq : ∑ b : Fin m', y.1 b • P b - P v₀ = ∑ b ∈ t, y.1 b • (P b - P v₀) := by
    have h1 : ∑ b : Fin m', y.1 b • P b = ∑ b ∈ t, y.1 b • P b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have : y.1 b = 0 := by by_contra hne; exact hb (hy_supp b hne)
      simp [this]
    have h2 : ∑ b ∈ t, y.1 b = 1 := by
      have hsub_y : ∑ b : Fin m', y.1 b = ∑ b ∈ t, y.1 b := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        by_contra hne; exact hb (hy_supp b hne)
      rw [← hsub_y]
      exact y.2.2.1
    rw [h1]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h2, one_smul]
  rw [hsum_eq]
  calc ‖∑ b ∈ t, y.1 b • (P b - P v₀)‖
      ≤ ∑ b ∈ t, ‖y.1 b • (P b - P v₀)‖ := norm_sum_le _ _
    _ = ∑ b ∈ t, y.1 b * ‖P b - P v₀‖ := Finset.sum_congr rfl fun b _ => by
        rw [norm_smul, Real.norm_of_nonneg (y.2.1 b)]
    _ ≤ ∑ b ∈ t, y.1 b * (2 / 3 : ℝ) ^ n := Finset.sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (hmesh t ht b hb v₀ hv₀t) (y.2.1 b)
    _ = (∑ b ∈ t, y.1 b) * (2 / 3 : ℝ) ^ n := (Finset.sum_mul _ _ _).symm
    _ = (2 / 3 : ℝ) ^ n := by
        have hsub_y : ∑ b : Fin m', y.1 b = ∑ b ∈ t, y.1 b := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro b _ hb
          by_contra hne; exact hb (hy_supp b hne)
        rw [← hsub_y, y.2.2.1, one_mul]
    _ < δ := hn

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H1.prove_H1
