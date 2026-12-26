import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1

private lemma mono_of_lt {G : Type} [Group G] {H : ℕ → Subgroup G}
    (hlt : ∀ n, H n < H (n + 1)) : Monotone H := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hlt _).le

private noncomputable def augHom (G : Type) [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : G →* ℤ) (fun _ _ => Commute.all _ _)

private lemma augHom_single {G : Type} [Group G] (g : G) (c : ℤ) :
    augHom G (MonoidAlgebra.single g c) = c := by
  simp [augHom]

private lemma augHom_mem_augIdeal {G : Type} [Group G] {x : MonoidAlgebra ℤ G}
    (hx : x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}) :
    augHom G x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro z ⟨g, rfl⟩
    simp [augHom_single]
  · simp
  · intro a b _ _ ha hb
    simp [ha, hb]
  · intro r a _ ha
    change augHom G (r * a) = 0
    simp [ha]

private lemma subgroupAugIdeal_saturated {G : Type} [Group G] (K : Subgroup G)
    (m : ℕ) (hm : m ≠ 0) (x : MonoidAlgebra ℤ G)
    (hx : (m : ℤ) • x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1}) :
    x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1} := by
  classical
  let L : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1}
  let π : MonoidAlgebra ℤ G →ₗ[ℤ] (G ⧸ K →₀ ℤ) :=
    { toFun := fun y => Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) y.coeff
      map_add' := fun a b => by simp [Finsupp.mapDomain_add]
      map_smul' := fun c a => by
        change Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (c • a).coeff = _
        rw [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul]
        rfl }
  have hπ_single : ∀ g c, π (MonoidAlgebra.single g c) = Finsupp.single (QuotientGroup.mk g : G ⧸ K) c := by
    intro g c
    change Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (MonoidAlgebra.single g c).coeff = _
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
  have hπ_mul_single : ∀ (g : G) (y : MonoidAlgebra ℤ G),
      π (MonoidAlgebra.single g (1 : ℤ) * y) =
        Finsupp.mapDomain (fun q : G ⧸ K => g • q) (π y) := by
    intro g y
    refine MonoidAlgebra.induction_linear y ?_ ?_ ?_
    · simp
    · intro a b ha hb
      rw [mul_add, map_add, map_add, Finsupp.mapDomain_add, ha, hb]
    · intro g' c
      rw [MonoidAlgebra.single_mul_single, one_mul, hπ_single, hπ_single, Finsupp.mapDomain_single]
      rfl
  have hπ_L : ∀ y ∈ L, π y = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨h, hh, rfl⟩
      rw [map_sub, hπ_single, show (1 : MonoidAlgebra ℤ G) = MonoidAlgebra.single 1 1 from rfl, hπ_single]
      have hmk : (QuotientGroup.mk h : G ⧸ K) = QuotientGroup.mk (1 : G) := by
        rw [QuotientGroup.eq]
        simpa using hh
      rw [hmk, sub_self]
    · simp
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro r a _ ha
      change π (r * a) = 0
      refine MonoidAlgebra.induction_linear r ?_ ?_ ?_
      · simp
      · intro r1 r2 hr1 hr2
        rw [add_mul, map_add, hr1, hr2, add_zero]
      · intro g c
        have hsc : MonoidAlgebra.single g c = (c : ℤ) • MonoidAlgebra.single g (1 : ℤ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsc, smul_mul_assoc, map_smul, hπ_mul_single, ha, Finsupp.mapDomain_zero, smul_zero]
  have hπ_mx : π ((m : ℤ) • x) = 0 := hπ_L _ hx
  have hπ_x : π x = 0 := by
    rw [map_smul] at hπ_mx
    ext q
    have hq := congrArg (fun f : G ⧸ K →₀ ℤ => f q) hπ_mx
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hq
    have hm' : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
    exact (mul_eq_zero.mp hq).resolve_left hm'
  have hsum : x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
    apply MonoidAlgebra.coeff_injective
    rw [MonoidAlgebra.coeff_sum]
    have h1 : ∑ g ∈ x.coeff.support, (MonoidAlgebra.single g (x.coeff g)).coeff =
        ∑ g ∈ x.coeff.support, Finsupp.single g (x.coeff g) := by
      refine Finset.sum_congr rfl ?_
      intro g _
      exact MonoidAlgebra.coeff_single g (x.coeff g)
    rw [h1]
    exact (Finsupp.sum_single x.coeff).symm
  let sec : G → G := fun g => (QuotientGroup.mk g : G ⧸ K).out
  have hsec_mem : ∀ g : G, (sec g)⁻¹ * g ∈ K := by
    intro g
    have hq : (QuotientGroup.mk (sec g) : G ⧸ K) = QuotientGroup.mk g := QuotientGroup.out_eq' _
    exact QuotientGroup.eq.mp hq
  have hmap_out : Finsupp.mapDomain (fun q : G ⧸ K => q.out) (π x) =
      (∑ g ∈ x.coeff.support, MonoidAlgebra.single (sec g) (x.coeff g)).coeff := by
    have hπ_sum : π x = ∑ g ∈ x.coeff.support, Finsupp.single (QuotientGroup.mk g : G ⧸ K) (x.coeff g) := by
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro g _
      exact hπ_single g (x.coeff g)
    rw [hπ_sum, Finsupp.mapDomain_finsetSum, MonoidAlgebra.coeff_sum]
    refine Finset.sum_congr rfl ?_
    intro g _
    rw [Finsupp.mapDomain_single, MonoidAlgebra.coeff_single]
  have hsec_sum_zero : ∑ g ∈ x.coeff.support, MonoidAlgebra.single (sec g) (x.coeff g) = 0 := by
    apply MonoidAlgebra.coeff_injective
    rw [← hmap_out, hπ_x, Finsupp.mapDomain_zero, MonoidAlgebra.coeff_zero]
  have hx_eq : x = ∑ g ∈ x.coeff.support,
      (MonoidAlgebra.single g (x.coeff g) - MonoidAlgebra.single (sec g) (x.coeff g)) := by
    rw [Finset.sum_sub_distrib, hsec_sum_zero, sub_zero, ← hsum]
  rw [hx_eq]
  refine Submodule.sum_mem L ?_
  intro g _
  have hfactor : MonoidAlgebra.single g (x.coeff g) - MonoidAlgebra.single (sec g) (x.coeff g) =
      MonoidAlgebra.single (sec g) (x.coeff g) * (MonoidAlgebra.single ((sec g)⁻¹ * g) (1 : ℤ) - 1) := by
    rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one, mul_inv_cancel_left]
  rw [hfactor]
  exact Ideal.mul_mem_left L _ (Ideal.subset_span ⟨(sec g)⁻¹ * g, hsec_mem g, rfl⟩)

private lemma not_le_of_normal_step {G : Type} [Group G] (N : Subgroup G) (g₀ : G)
    (hnorm : ∀ h : G, g₀ * h * g₀⁻¹ ∈ N ↔ h ∈ N) (hg₀ : g₀ ∉ N) :
    let K : Subgroup G := Subgroup.closure ((N : Set G) ∪ {g₀})
    ¬ (Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1} ≤
        Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ N, z = MonoidAlgebra.single h (1 : ℤ) - 1} ⊔
          (Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} *
            Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1})) := by
  classical
  intro K hle
  have hN_le_K : N ≤ K := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hg₀_K : g₀ ∈ K := Subgroup.subset_closure (Or.inr rfl)
  let N' : Subgroup K := N.subgroupOf K
  have hK_norm : ∀ x ∈ K, ∀ h : G, x * h * x⁻¹ ∈ N ↔ h ∈ N := by
    intro x hx
    have hnorm_sub : K ≤ Subgroup.normalizer N := by
      rw [Subgroup.closure_le]
      rintro y (hy | rfl)
      · exact Subgroup.le_normalizer hy
      · intro h
        exact (hnorm h).symm
    intro h
    exact (hnorm_sub hx h).symm
  have hN'_normal : N'.Normal := by
    constructor
    intro a ha b
    change (b.1 * a.1 * b.1⁻¹) ∈ N
    exact (hK_norm b.1 b.2 a.1).mpr ha
  let Q := K ⧸ N'
  let π : K →* Q := QuotientGroup.mk' N'
  have hQ_comm : ∀ a b : Q, a * b = b * a := by
    let q₀ : Q := π ⟨g₀, hg₀_K⟩
    have hmem_zpow : ∀ x : K, ∃ n : ℤ, π x = q₀ ^ n := by
      rintro ⟨x, hx⟩
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with hyN | rfl
        · refine ⟨0, ?_⟩
          rw [zpow_zero]
          exact (QuotientGroup.eq_one_iff _).mpr hyN
        · exact ⟨1, by simp [q₀]⟩
      | one =>
        exact ⟨0, by change π 1 = q₀ ^ (0 : ℤ); simp⟩
      | mul a b ha hb iha ihb =>
        rcases iha with ⟨m, hm⟩
        rcases ihb with ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        change π (⟨a, ha⟩ * ⟨b, hb⟩) = q₀ ^ (m + n)
        rw [map_mul, hm, hn, zpow_add]
      | inv a ha iha =>
        rcases iha with ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        change π (⟨a, ha⟩⁻¹) = q₀ ^ (-m)
        rw [map_inv, hm, zpow_neg]
    intro a b
    rcases QuotientGroup.mk'_surjective N' a with ⟨x, rfl⟩
    rcases QuotientGroup.mk'_surjective N' b with ⟨y, rfl⟩
    rcases hmem_zpow x with ⟨m, hm⟩
    rcases hmem_zpow y with ⟨n, hn⟩
    rw [hm, hn, ← zpow_add, ← zpow_add, add_comm]
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
  let u : G → K := fun x =>
    ⟨(QuotientGroup.mk x : G ⧸ K).out⁻¹ * x, by
      have hq : (QuotientGroup.mk (QuotientGroup.mk x : G ⧸ K).out : G ⧸ K) = QuotientGroup.mk x :=
        QuotientGroup.out_eq' _
      exact QuotientGroup.eq.mp hq⟩
  have hu_mul : ∀ (x : G) (k : K), u (x * k.1) = u x * k := by
    intro x k
    apply Subtype.ext
    have hmk : (QuotientGroup.mk (x * k.1) : G ⧸ K) = QuotientGroup.mk x := by
      rw [QuotientGroup.eq]
      simp [k.2]
    change (QuotientGroup.mk (x * k.1) : G ⧸ K).out⁻¹ * (x * k.1) =
      (QuotientGroup.mk x : G ⧸ K).out⁻¹ * x * k.1
    rw [hmk, mul_assoc]
  let liftF : (G →₀ ℤ) →+ Additive Q :=
    Finsupp.liftAddHom (fun x : G =>
      { toFun := fun c : ℤ => c • Additive.ofMul (π (u x))
        map_zero' := zero_smul ℤ _
        map_add' := fun a b => add_smul a b _ })
  let Ψ : MonoidAlgebra ℤ G →+ Additive Q :=
    { toFun := fun y => liftF y.coeff
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hΨ_single : ∀ (x : G) (c : ℤ), Ψ (MonoidAlgebra.single x c) = c • Additive.ofMul (π (u x)) := by
    intro x c
    change liftF (MonoidAlgebra.single x c).coeff = _
    rw [MonoidAlgebra.coeff_single]
    simp [liftF]
  have hΨ_mul_gen : ∀ (r : MonoidAlgebra ℤ G) (k : K),
      Ψ (r * (MonoidAlgebra.single k.1 (1 : ℤ) - 1)) = (augHom G r) • Additive.ofMul (π k) := by
    intro r k
    refine MonoidAlgebra.induction_linear r ?_ ?_ ?_
    · simp
    · intro r1 r2 hr1 hr2
      rw [add_mul, map_add, map_add, add_smul, hr1, hr2]
    · intro x c
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one, map_sub,
        hΨ_single, hΨ_single, augHom_single, hu_mul, map_mul, ofMul_mul, smul_add, add_sub_cancel_left]
  let T : Ideal (MonoidAlgebra ℤ G) := {
    carrier := {y : MonoidAlgebra ℤ G | ∀ r : MonoidAlgebra ℤ G, Ψ (r * y) = 0}
    add_mem' := by
      intro a b ha hb r
      rw [mul_add, map_add, ha r, hb r, add_zero]
    zero_mem' := by
      intro r
      simp
    smul_mem' := by
      intro s a ha r
      change Ψ (r * (s * a)) = 0
      rw [← mul_assoc]
      exact ha (r * s)
  }
  let LN : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ N, z = MonoidAlgebra.single h (1 : ℤ) - 1}
  let LK : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ K, z = MonoidAlgebra.single h (1 : ℤ) - 1}
  let IG : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
  have hLN_le_T : LN ≤ T := by
    rw [Ideal.span_le]
    rintro _ ⟨h, hh, rfl⟩ r
    rw [hΨ_mul_gen r ⟨h, hN_le_K hh⟩]
    have hπh : π ⟨h, hN_le_K hh⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hh
    simp [hπh]
  have hΨ_aug_LK : ∀ y ∈ LK, ∀ s : MonoidAlgebra ℤ G, augHom G s = 0 → Ψ (s * y) = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨h, hh, rfl⟩ s hs
      rw [hΨ_mul_gen s ⟨h, hh⟩, hs, zero_smul]
    · intro s _
      simp
    · intro a b _ _ ha hb s hs
      rw [mul_add, map_add, ha s hs, hb s hs, add_zero]
    · intro r a _ ha s hs
      change Ψ (s * (r * a)) = 0
      rw [← mul_assoc]
      exact ha (s * r) (by simp [hs])
  have hIGLK_le_T : IG * LK ≤ T := by
    rw [Ideal.mul_le]
    intro a ha b hb r
    rw [← mul_assoc]
    have hra : augHom G (r * a) = 0 := by
      simp [augHom_mem_augIdeal ha]
    exact hΨ_aug_LK b hb (r * a) hra
  have hsup_le_T : LN ⊔ (IG * LK) ≤ T := sup_le hLN_le_T hIGLK_le_T
  have hg₀_mem_T : MonoidAlgebra.single g₀ (1 : ℤ) - 1 ∈ T :=
    hsup_le_T (hle (Ideal.subset_span ⟨g₀, hg₀_K, rfl⟩))
  have hzero : Ψ (1 * (MonoidAlgebra.single g₀ (1 : ℤ) - 1)) = 0 := hg₀_mem_T 1
  rw [hΨ_mul_gen 1 ⟨g₀, hg₀_K⟩, map_one, one_smul] at hzero
  have hπ1 : π ⟨g₀, hg₀_K⟩ = 1 := by
    exact Additive.ofMul.injective hzero
  have hg₀_N' : (⟨g₀, hg₀_K⟩ : K) ∈ N' := (QuotientGroup.eq_one_iff (N := N') ⟨g₀, hg₀_K⟩).mp hπ1
  exact hg₀ hg₀_N'

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro G _ H hlt hsup hsat
  classical
  by_contra hnot
  push Not at hnot
  have hmono : Monotone H := OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1.mono_of_lt hlt
  have hmem_H : ∀ g : G, ∃ m : ℕ, g ∈ H m := by
    intro g
    have hg : g ∈ ⨆ m, H m := by rw [hsup]; trivial
    exact (Subgroup.mem_iSup_of_directed hmono.directed_le).mp hg
  have hbase : ∃ n : ℕ, ∃ g : G, (∀ h : G, g * h * g⁻¹ ∈ H n ↔ h ∈ H n) ∧ g ∉ H n := by
    rcases hnot 0 with ⟨n, _, g, hnorm, hg⟩
    exact ⟨n, g, hnorm, hg⟩
  let n₀ : ℕ := Classical.choose hbase
  let g₀ : G := Classical.choose (Classical.choose_spec hbase)
  let step : ℕ × G → ℕ × G := fun p =>
    let m := Classical.choose (hmem_H p.2)
    let bound := max (p.1 + 1) m
    let n' := Classical.choose (hnot bound)
    let g' := Classical.choose (Classical.choose_spec (hnot bound)).2
    (n', g')
  let P : ℕ → ℕ × G := fun k => Nat.rec (n₀, g₀) (fun _ p => step p) k
  let idx : ℕ → ℕ := fun k => (P k).1
  let elt : ℕ → G := fun k => (P k).2
  have hP_prop : ∀ k, (∀ h : G, elt k * h * (elt k)⁻¹ ∈ H (idx k) ↔ h ∈ H (idx k)) ∧ elt k ∉ H (idx k) := by
    intro k
    cases k with
    | zero =>
      exact Classical.choose_spec (Classical.choose_spec hbase)
    | succ k =>
      let p := P k
      let m := Classical.choose (hmem_H p.2)
      let bound := max (p.1 + 1) m
      exact Classical.choose_spec (Classical.choose_spec (hnot bound)).2
  have hidx_lt : ∀ k, idx k < idx (k + 1) := by
    intro k
    let p := P k
    let m := Classical.choose (hmem_H p.2)
    let bound := max (p.1 + 1) m
    have hge : Classical.choose (hnot bound) ≥ bound := (Classical.choose_spec (hnot bound)).1
    change p.1 < Classical.choose (hnot bound)
    exact lt_of_lt_of_le (Nat.lt_succ_self p.1) (le_trans (le_max_left _ _) hge)
  have helt_next : ∀ k, elt k ∈ H (idx (k + 1)) := by
    intro k
    let p := P k
    let m := Classical.choose (hmem_H p.2)
    have hm : p.2 ∈ H m := Classical.choose_spec (hmem_H p.2)
    let bound := max (p.1 + 1) m
    have hge : Classical.choose (hnot bound) ≥ bound := (Classical.choose_spec (hnot bound)).1
    have hle : m ≤ idx (k + 1) := le_trans (le_max_right _ _) hge
    exact hmono hle hm
  let S : ℕ → Subgroup G := fun m =>
    if m % 2 = 0 then H (idx (m / 2))
    else Subgroup.closure ((H (idx (m / 2)) : Set G) ∪ {elt (m / 2)})
  have hS_even : ∀ k, S (2 * k) = H (idx k) := by
    intro k
    simp [S]
  have hS_odd : ∀ k, S (2 * k + 1) = Subgroup.closure ((H (idx k) : Set G) ∪ {elt k}) := by
    intro k
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [S, hdiv]
  have hS_mono : ∀ m, S m ≤ S (m + 1) := by
    intro m
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, hS_even, hS_odd]
      intro x hx
      exact Subgroup.subset_closure (Or.inl hx)
    · rw [hS_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hS_even]
      rw [Subgroup.closure_le]
      rintro x (hx | rfl)
      · exact hmono (le_of_lt (hidx_lt k)) hx
      · exact helt_next k
  let J : ℕ → Ideal (MonoidAlgebra ℤ G) := fun m =>
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ S m, z = MonoidAlgebra.single h (1 : ℤ) - 1}
  have hJ_mono : ∀ m, J m ≤ J (m + 1) := by
    intro m
    apply Ideal.span_mono
    rintro z ⟨h, hh, rfl⟩
    exact ⟨h, hS_mono m hh, rfl⟩
  have hJ_sat : ∀ n (m : ℕ), m ≠ 0 → ∀ x : MonoidAlgebra ℤ G, (m : ℤ) • x ∈ J n → x ∈ J n :=
    fun n m hm x hx =>
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1.subgroupAugIdeal_saturated (S n) m hm x hx
  rcases hsat J hJ_mono hJ_sat with ⟨N, hN⟩
  have hstep := hN (2 * N) (by omega)
  have hstep' :
      Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ Subgroup.closure ((H (idx N) : Set G) ∪ {elt N}),
        z = MonoidAlgebra.single h (1 : ℤ) - 1} ≤
        Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ H (idx N), z = MonoidAlgebra.single h (1 : ℤ) - 1} ⊔
          (Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} *
            Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ Subgroup.closure ((H (idx N) : Set G) ∪ {elt N}),
              z = MonoidAlgebra.single h (1 : ℤ) - 1}) := by
    simpa [J, hS_even, hS_odd] using hstep
  exact OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H1.not_le_of_normal_step
    (H (idx N)) (elt N) (hP_prop N).1 (hP_prop N).2 hstep'
