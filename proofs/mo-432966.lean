import OMAStatements.S_mo_432966

namespace OMA.P_mo_432966

open OMA.S_mo_432966

variable {G X : Type} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

omit [IsIsometricSMul G X] in
lemma inf_order (g : G) (x : X) (hp : OrbitProper g x) (n : ℤ) (hn : n ≠ 0) : g ^ n ≠ 1 := by
  intro h
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => n * k) (mul_right_injective₀ hn) (fun k => ?_) (hp 0)
  show dist x (g ^ (n * k) • x) ≤ 0
  rw [zpow_mul, h, one_zpow, one_smul, dist_self]

lemma dist_inv_smul (a b : G) (x y : X) : dist x ((a⁻¹ * b) • y) = dist (a • x) (b • y) := by
  rw [← dist_smul a x, ← mul_smul, mul_inv_cancel_left]

lemma forward (H : Subgroup G) (g : G) (x : X) (hg : g ∈ H) (hp : OrbitProper g x) (hw : WPD g x)
    (hax : PreservesAxis H g x) : (Subgroup.zpowers g).relIndex H ≠ 0 := by
  obtain ⟨D, hD⟩ := hax
  obtain ⟨N, hN⟩ := hw (2 * D)
  let J : Set ℤ := {j | dist x (g ^ j • x) ≤ dist x (g ^ N • x) + 2 * D}
  have hJ : J.Finite := hp _
  let E : ℤ → Set G := fun j => {a | dist x (a • x) ≤ D ∧ dist (a • g ^ N • x) (g ^ j • x) ≤ D}
  have hE : ∀ j, (E j).Finite := by
    intro j
    rcases (E j).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h]; exact Set.finite_empty
    · refine (hN.image fun b => a * b).subset fun b hb => ⟨a⁻¹ * b, ⟨?_, ?_⟩, mul_inv_cancel_left a b⟩
      · rw [dist_inv_smul]
        have h1 := dist_triangle_left (a • x) (b • x) x
        have h2 := ha.1
        have h3 := hb.1
        linarith
      · rw [dist_inv_smul]
        have h1 := dist_triangle_right (a • g ^ N • x) (b • g ^ N • x) (g ^ j • x)
        have h2 := ha.2
        have h3 := hb.2
        linarith
  have hU : (⋃ j ∈ J, E j).Finite := hJ.biUnion fun j _ => hE j
  have key : ∀ h ∈ H, ∃ (m : ℤ), g ^ (-m) * h ∈ ⋃ j ∈ J, E j := by
    intro h hh
    obtain ⟨m0, h0⟩ := hD h hh 0
    obtain ⟨m1, h1⟩ := hD h hh N
    rw [zpow_zero, one_smul] at h0
    rw [zpow_natCast] at h1
    have e0 : dist x ((g ^ (-m0) * h) • x) ≤ D := by
      rw [zpow_neg, dist_inv_smul, dist_comm]
      exact h0
    have e1 : dist ((g ^ (-m0) * h) • g ^ N • x) (g ^ (m1 - m0) • x) ≤ D := by
      rw [dist_comm, zpow_neg, dist_inv_smul, ← mul_smul, ← zpow_add, add_sub_cancel, dist_comm]
      exact h1
    refine ⟨m0, Set.mem_iUnion₂.2 ⟨m1 - m0, ?_, e0, e1⟩⟩
    show dist x (g ^ (m1 - m0) • x) ≤ _
    have e2 : dist ((g ^ (-m0) * h) • x) ((g ^ (-m0) * h) • g ^ N • x) = dist x (g ^ N • x) := dist_smul _ _ _
    have e3 := dist_triangle4 x ((g ^ (-m0) * h) • x) ((g ^ (-m0) * h) • g ^ N • x) (g ^ (m1 - m0) • x)
    linarith
  haveI := hU.to_subtype
  have hgz : ∀ m : ℤ, g ^ m ∈ H := fun m => H.zpow_mem hg m
  have hsurj : ∀ y : H ⧸ (Subgroup.zpowers g).subgroupOf H, ∃ a : (⋃ j ∈ J, E j : Set G), ∃ ha : (a : G) ∈ H,
      y = QuotientGroup.mk (⟨a, ha⟩⁻¹ : H) := by
    intro y
    induction y using QuotientGroup.induction_on with
    | H z =>
      obtain ⟨m, hm⟩ := key (z⁻¹ : H) (z⁻¹ : H).2
      refine ⟨⟨_, hm⟩, H.mul_mem (hgz _) (z⁻¹ : H).2, ?_⟩
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
      show g ^ m = (z : G)⁻¹ * (g ^ (-m) * (z : G)⁻¹)⁻¹
      group
  haveI : Finite (H ⧸ (Subgroup.zpowers g).subgroupOf H) := by
    choose a ha hy using hsurj
    refine Finite.of_injective a fun y y' h => ?_
    rw [hy y, hy y']
    congr 3
    exact congrArg Subtype.val h
  exact Subgroup.index_ne_zero_iff_finite.2 this

lemma backward (H : Subgroup G) (g : G) (x : X) (hg : g ∈ H) (hi : (Subgroup.zpowers g).relIndex H ≠ 0) :
    PreservesAxis H g x := by
  haveI : Finite (H ⧸ (Subgroup.zpowers g).subgroupOf H) := Subgroup.index_ne_zero_iff_finite.1 hi
  obtain ⟨D, hD⟩ := (Set.finite_range fun y : H ⧸ (Subgroup.zpowers g).subgroupOf H =>
    dist (((y.out : H) : G) • x) (x)).bddAbove
  obtain ⟨D', hD'⟩ := (Set.finite_range fun y : H ⧸ (Subgroup.zpowers g).subgroupOf H =>
    dist ((((y.out : H) : G)⁻¹) • x) (x)).bddAbove
  refine ⟨D', fun h hh n => ?_⟩
  let z : H := (⟨h, hh⟩ * ⟨g ^ n, H.zpow_mem hg n⟩)⁻¹
  let y : H ⧸ (Subgroup.zpowers g).subgroupOf H := QuotientGroup.mk z
  have h1 : (QuotientGroup.mk (y.out) : H ⧸ (Subgroup.zpowers g).subgroupOf H) = QuotientGroup.mk z := Quotient.out_eq y
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h1
  have hm' : g ^ m = ((y.out : H) : G)⁻¹ * (h * g ^ n)⁻¹ := hm
  refine ⟨-m, ?_⟩
  have h2 : h * g ^ n = g ^ (-m) * ((y.out : H) : G)⁻¹ := by
    rw [zpow_neg, hm']
    group
  rw [← mul_smul, h2, mul_smul, dist_smul]
  exact hD' ⟨y, rfl⟩

lemma stab (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (M.val.mulVec ![1, 0] = ![1, 0] ∨ M.val.mulVec ![1, 0] = -![1, 0]) ↔
      ∃ n : ℤ, M = ModularGroup.T ^ n ∨ M = -ModularGroup.T ^ n := by
  have hd := M.det_coe
  rw [Matrix.det_fin_two] at hd
  constructor
  · rintro (h | h)
    · have h0 : M.val 0 0 = 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun h 0
      have h1 : M.val 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun h 1
      rw [h0, h1] at hd
      refine ⟨M.val 0 1, Or.inl (Subtype.ext ?_)⟩
      rw [ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j
      · exact h0
      · rfl
      · exact h1
      · show M.val 1 1 = 1
        linarith
    · have h0 : M.val 0 0 = -1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun h 0
      have h1 : M.val 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun h 1
      rw [h0, h1] at hd
      refine ⟨-M.val 0 1, Or.inr (Subtype.ext ?_)⟩
      rw [Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j
      · exact h0
      · show M.val 0 1 = -(-M.val 0 1)
        rw [neg_neg]
      · show M.val 1 0 = -0
        rw [h1, neg_zero]
      · show M.val 1 1 = -1
        linarith
  · rintro ⟨n, rfl | rfl⟩
    · left
      rw [ModularGroup.coe_T_zpow]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · right
      rw [Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma T_inf (n : ℤ) (hn : n ≠ 0) : ModularGroup.T ^ n ≠ 1 := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [ModularGroup.coe_T_zpow] at h1
  have h2 := congrFun (congrFun h1 0) 1
  apply hn
  simpa using h2

end OMA.P_mo_432966

open OMA.S_mo_432966 OMA.P_mo_432966 in
theorem OMA.solution : type_of% @OMA.S_mo_432966.main := by
  refine ⟨fun G X _ _ _ _ H g x hg hp hw => ⟨inf_order g x hp, forward H g x hg hp hw, backward H g x hg⟩, stab, T_inf⟩
