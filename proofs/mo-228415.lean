import OMAStatements.S_mo_228415

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint
open scoped MatrixGroups
open OMA.S_mo_228415

namespace PrimeCusps

variable {p : ℕ} [Fact p.Prime]

-- 对分母在模 p 下非零的列，选取一个平移使第二列的末项被 p 整除。
private lemma from_zero (g : SL(2, ℤ)) (hc : (g 1 0 : ZMod p) ≠ 0) :
    ∃ a ∈ (Gamma0 p : Subgroup (GL (Fin 2) ℝ)), a • ((0 : ℝ) : OnePoint ℝ) = mapGL ℝ g • ∞ := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (-(g 1 1 : ZMod p) / (g 1 0 : ZMod p))
  let a := g * ModularGroup.T ^ k * ModularGroup.S
  have ha : a ∈ Gamma0 p := by
    simp [a, coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow, hk]
    field_simp
    ring
  refine ⟨mapGL ℝ a, ⟨a, ha, rfl⟩, ?_⟩
  have hs : mapGL ℝ ModularGroup.S • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
    simp [smul_some_eq_ite]
  have ht : mapGL ℝ (ModularGroup.T ^ k) • ∞ = (∞ : OnePoint ℝ) := by
    apply smul_infty_eq_self_iff.mpr
    change ((ModularGroup.T ^ k).1 1 0 : ℝ) = 0
    simp [ModularGroup.coe_T_zpow]
  rw [show a = g * ModularGroup.T ^ k * ModularGroup.S from rfl, map_mul, map_mul,
    mul_smul, hs, mul_smul, ht]

private lemma separated {a : GL (Fin 2) ℝ}
    (ha : a ∈ (Gamma0 p : Subgroup (GL (Fin 2) ℝ))) :
    a • (∞ : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) := by
  obtain ⟨g, hg, rfl⟩ := ha
  have hd := g.2
  rw [det_fin_two] at hd
  have hd' := congrArg (fun z : ℤ => (z : ZMod p)) hd
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hg,
    mul_zero, sub_zero] at hd'
  have h00 : g 0 0 ≠ 0 := by
    intro h
    simp [h] at hd'
  rw [smul_infty_eq_ite]
  split
  · exact infty_ne_coe _
  · rename_i hn
    exact fun h => (div_ne_zero (by simpa using h00) hn) (coe_eq_coe.mp h)

private lemma periods (g : SL(2, ℤ)) (n : ℤ) :
    g * ModularGroup.T ^ n * g⁻¹ ∈ Gamma0 p ↔
      (p : ℤ) ∣ g 1 0 ∨ (p : ℤ) ∣ n := by
  have h : (g * ModularGroup.T ^ n * g⁻¹).1 1 0 = -(g 1 0 * g 1 0 * n) := by
    rw [coe_mul, (Matrix.two_mul_expl _ _).2.2.1, coe_mul,
      (Matrix.two_mul_expl _ _).2.2.1, (Matrix.two_mul_expl _ _).2.2.2,
      ModularGroup.coe_T_zpow, SL2_inv_expl]
    simp
    ring
  rw [Gamma0_mem, h, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [mul_eq_zero]

private lemma orbit_criterion (g : SL(2, ℤ)) :
    mapGL ℝ g • ∞ ∈ MulAction.orbit (Gamma0 p : Subgroup (GL (Fin 2) ℝ)) (∞ : OnePoint ℝ) ↔
      (p : ℤ) ∣ g 1 0 := by
  rw [MulAction.mem_orbit_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨a, ha⟩, he⟩
    change a • (∞ : OnePoint ℝ) = mapGL ℝ g • ∞ at he
    by_contra hc
    obtain ⟨b, hb, he'⟩ := from_zero g hc
    apply separated ((Gamma0 p : Subgroup (GL (Fin 2) ℝ)).mul_mem
      ((Gamma0 p : Subgroup (GL (Fin 2) ℝ)).inv_mem hb) ha)
    rw [mul_smul, he, ← he', inv_smul_smul]
  · intro hc
    exact ⟨⟨mapGL ℝ g, g, Gamma0_mem.mpr hc, rfl⟩, rfl⟩

private lemma representatives {x : OnePoint ℝ}
    (hx : IsCusp x (Gamma0 p : Subgroup (GL (Fin 2) ℝ))) :
    (∃ a ∈ (Gamma0 p : Subgroup (GL (Fin 2) ℝ)), a • ((0 : ℝ) : OnePoint ℝ) = x) ∨
    (∃ a ∈ (Gamma0 p : Subgroup (GL (Fin 2) ℝ)), a • (∞ : OnePoint ℝ) = x) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hx
  obtain ⟨g, rfl⟩ := hx
  by_cases h : (g 1 0 : ZMod p) = 0
  · exact Or.inr ⟨_, ⟨g, Gamma0_mem.mpr h, rfl⟩, rfl⟩
  · exact Or.inl (from_zero g h)

private lemma cusp_eq {G : Subgroup (GL (Fin 2) ℝ)} (x y : cuspsSubMulAction G) :
    (⟦x⟧ : CuspOrbits G) = ⟦y⟧ ↔ ∃ a ∈ G, a • y.val = x.val := by
  constructor
  · intro h
    obtain ⟨⟨a, ha⟩, he⟩ := Quotient.exact h
    exact ⟨a, ha, congrArg Subtype.val he⟩
  · rintro ⟨a, ha, he⟩
    exact Quotient.sound ⟨⟨a, ha⟩, Subtype.ext he⟩

private lemma infty_cusp : IsCusp ∞ (Gamma0 p : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
  exact ⟨1, by simp⟩

private lemma two_cusps : Nat.card (CuspOrbits (Gamma0 p : Subgroup (GL (Fin 2) ℝ))) = 2 := by
  have hz : IsCusp ((0 : ℝ) : OnePoint ℝ) (Gamma0 p : Subgroup (GL (Fin 2) ℝ)) := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
    exact ⟨ModularGroup.S, by simp [smul_infty_eq_ite]⟩
  let z : cuspsSubMulAction (Gamma0 p : Subgroup (GL (Fin 2) ℝ)) := ⟨((0 : ℝ) : OnePoint ℝ), hz⟩
  let i : cuspsSubMulAction (Gamma0 p : Subgroup (GL (Fin 2) ℝ)) := ⟨∞, infty_cusp⟩
  refine Nat.card_eq_two_iff.mpr ⟨⟦z⟧, ⟦i⟧, ?_, Set.eq_univ_iff_forall.mpr ?_⟩
  · intro h
    obtain ⟨a, ha, he⟩ := (cusp_eq z i).mp h
    exact separated ha he
  · intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, cusp_eq, cusp_eq]
      exact representatives x.property

-- 若 wGw ⊆ G 且 w 不在 G 中，则闭包中的每个元素都落在两个陪集之一。
private lemma extension_index {A : Type} [Group A] (G : Subgroup A) (w : A)
    (hout : w ∉ G) (hw : ∀ x ∈ G, w * x * w ∈ G) :
    G.relIndex (Subgroup.closure (insert w (G : Set A))) = 2 := by
  have hww : w * w ∈ G := by simpa using hw 1 G.one_mem
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨w, Subgroup.subset_closure (Set.mem_insert w _), hout, ?_⟩
  intro b hb
  induction hb using Subgroup.closure_induction_left with
  | one => exact Or.inr G.one_mem
  | mul_left x hx y _ ih =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rcases ih with hy | hy
      · right
        apply (G.mul_mem_cancel_right hww).mp
        simpa only [mul_assoc] using hw _ hy
      · exact Or.inl (hw _ hy)
    · rcases ih with hy | hy
      · exact Or.inl (by rw [mul_assoc]; exact G.mul_mem hx hy)
      · exact Or.inr (G.mul_mem hx hy)
  | inv_mul_cancel x hx y _ ih =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rcases ih with hy | hy
      · right
        have hh := hw _ (G.inv_mem hy)
        rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] at hh
        simpa only [_root_.mul_inv_rev, inv_inv] using G.inv_mem hh
      · left
        apply (G.mul_mem_cancel_left hww).mp
        simpa only [mul_assoc, mul_inv_cancel_left] using hw _ hy
    · rcases ih with hy | hy
      · exact Or.inl (by rw [mul_assoc]; exact G.mul_mem (G.inv_mem hx) hy)
      · exact Or.inr (G.mul_mem (G.inv_mem hx) hy)

omit [Fact p.Prime] in
private lemma fricke_infty (hp : p.Prime) :
    fricke p hp • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h10 : fricke p hp 1 0 = Real.sqrt p := rfl
  have h00 : fricke p hp 0 0 = 0 := rfl
  rw [smul_infty_eq_ite, h10, h00, if_neg (Real.sqrt_pos.2 h).ne', zero_div]

-- 写 c = pk，则 W [a,b;c,d] W = [-d,k;pb,-a]。
omit [Fact p.Prime] in
private lemma fricke_mul (hp : p.Prime) (a : GL (Fin 2) ℝ)
    (ha : a ∈ (Gamma0 p : Subgroup (GL (Fin 2) ℝ))) :
    fricke p hp * a * fricke p hp ∈ (Gamma0 p : Subgroup (GL (Fin 2) ℝ)) := by
  obtain ⟨g, hg, rfl⟩ := ha
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ g.1 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  have hd := g.2
  rw [det_fin_two, hk] at hd
  let b : SL(2, ℤ) := ⟨!![-g.1 1 1, k; (p : ℤ) * g.1 0 1, -g.1 0 0], by
    rw [det_fin_two_of]
    linear_combination hd⟩
  refine ⟨b, ?_, ?_⟩
  · apply Gamma0_mem.mpr
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨g.1 0 1, rfl⟩
  · have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hs := (Real.sqrt_pos.2 h).ne'
    have hs2 := Real.sq_sqrt h.le
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, -(Real.sqrt p)⁻¹; Real.sqrt p, 0]
    apply Units.ext
    change b.1.map (fun z : ℤ => (z : ℝ)) = W * g.1.map (fun z : ℤ => (z : ℝ)) * W
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.map_apply]
    fin_cases i <;> fin_cases j <;> simp [W, b, hk] <;> field_simp <;> ring_nf
    all_goals grind

-- 有限指数保证扩张不会引入新的抛物不动点，W 则将 ∞ 映到 0。
private lemma one_cusp (H : Subgroup (GL (Fin 2) ℝ))
    (hH : (Gamma0 p : Subgroup (GL (Fin 2) ℝ)) ≤ H)
    (hind : (Gamma0 p : Subgroup (GL (Fin 2) ℝ)).relIndex H = 2)
    {w : GL (Fin 2) ℝ} (hw : w ∈ H) (hw0 : w • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) :
    Nat.card (CuspOrbits H) = 1 := by
  let i : cuspsSubMulAction H := ⟨∞, infty_cusp.mono hH⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟦i⟧, ?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    apply (cusp_eq x i).mpr
    have hc : IsCusp x.val (Gamma0 p : Subgroup (GL (Fin 2) ℝ)) :=
      (isCusp_iff_of_relIndex_ne_zero hH (by rw [hind]; decide) _).mpr x.property
    rcases representatives hc with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
    · refine ⟨a * w, H.mul_mem (hH ha) hw, ?_⟩
      change (a * w) • (∞ : OnePoint ℝ) = x.val
      rw [mul_smul, hw0, he]
    · exact ⟨a, hH ha, he⟩

end PrimeCusps

open PrimeCusps

theorem OMA.solution : type_of% @OMA.S_mo_228415.main := by
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  let G : Subgroup (GL (Fin 2) ℝ) := Gamma0 p
  let w := fricke p hp
  let H := Subgroup.closure (insert w (G : Set (GL (Fin 2) ℝ)))
  have h0 : w • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := fricke_infty hp
  have hi : G.relIndex H = 2 :=
    extension_index G w (fun h => separated h h0) (fricke_mul hp)
  have hle : G ≤ H := fun _ hx => Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
  have hw : w ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  exact ⟨two_cusps, hi, one_cusp H hle hi hw h0, fun g => ⟨orbit_criterion g, periods g⟩⟩
