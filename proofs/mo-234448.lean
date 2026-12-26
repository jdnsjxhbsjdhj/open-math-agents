import OMAStatements.S_mo_234448
import Mathlib

open OMA.S_mo_234448

namespace OMAMo234448Proof

/-! ### 1. Exact CE-complex ↔ Lie algebra bijection -/

private lemma altBracketSkew {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) (hb : IsAltBracket b)
    (x y : Fin n → k) : b x y = -b y x := by
  have h := hb (x + y)
  simp only [map_add, LinearMap.add_apply, hb x, hb y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma ce_d2_d1_iff_jacobi {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) (hb : IsAltBracket b) :
    (ceDiff2 b hb).comp (ceDiff1 b hb) = 0 ↔ SatisfiesJacobi b := by
  have heval (α : (Fin n → k) →ₗ[k] k) (v : Fin 3 → Fin n → k) :
      ((ceDiff2 b hb).comp (ceDiff1 b hb) α) v =
        -α (b (v 2) (b (v 0) (v 1)) + b (v 1) (b (v 2) (v 0)) + b (v 0) (b (v 1) (v 2))) := by
    change -(-(α (b (b (v 0) (v 1)) (v 2)))) + (-(α (b (b (v 0) (v 2)) (v 1)))) -
      (-(α (b (b (v 1) (v 2)) (v 0)))) = _
    have h0 : b (b (v 0) (v 1)) (v 2) = -b (v 2) (b (v 0) (v 1)) := altBracketSkew b hb _ _
    have h1 : b (b (v 0) (v 2)) (v 1) = b (v 1) (b (v 2) (v 0)) := by
      rw [altBracketSkew b hb (b (v 0) (v 2)) (v 1), altBracketSkew b hb (v 0) (v 2),
        map_neg, neg_neg]
    have h2 : b (b (v 1) (v 2)) (v 0) = -b (v 0) (b (v 1) (v 2)) := altBracketSkew b hb _ _
    rw [h0, h1, h2]
    simp only [map_add, map_neg]
    ring
  constructor
  · intro h0 x y z
    ext i
    have := congr_arg (fun f : CEForm k n 3 => f ![x, y, z]) (LinearMap.congr_fun h0 (LinearMap.proj i))
    rw [heval] at this
    change -(b z (b x y) i + b y (b z x) i + b x (b y z) i) = 0 at this
    have h0' := neg_eq_zero.mp this
    change b x (b y z) i + b y (b z x) i + b z (b x y) i = 0
    rw [← h0']; abel
  · intro hj
    ext α v
    rw [heval]
    have := hj (v 0) (v 1) (v 2)
    have hr : b (v 2) (b (v 0) (v 1)) + b (v 1) (b (v 2) (v 0)) + b (v 0) (b (v 1) (v 2)) = 0 := by
      rw [← this]; abel
    rw [hr, map_zero, neg_zero]; rfl

private lemma ce_diff1_injective {k : Type} [Field k] {n : ℕ}
    (b₁ b₂ : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
    (h₁ : IsAltBracket b₁) (h₂ : IsAltBracket b₂)
    (heq : ceDiff1 b₁ h₁ = ceDiff1 b₂ h₂) : b₁ = b₂ := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; funext i
  have := congr_arg (fun ω : CEForm k n 2 => ω ![x, y]) (LinearMap.congr_fun heq (LinearMap.proj i))
  change -(b₁ x y i) = -(b₂ x y i) at this
  exact neg_injective this

/-! ### 2. Complete 2-step nilpotent reconstruction from `(H¹(L), H²(L), ∪)` -/

private lemma two_step_reconstruction {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) (hb : IsAltBracket b)
    (hnil : IsTwoStepNilpotent b) :
    (∀ α : (Fin n → k) →ₗ[k] k, α ∈ LinearMap.ker (ceDiff1 b hb) ↔ ∀ z ∈ commSub b, α z = 0) ∧
    LinearMap.range (ceDiff1 b hb) ≤ LinearMap.ker (ceDiff2 b hb) ∧
    (∀ α : (Fin n → k) →ₗ[k] k, ∀ x y : Fin n → k, x ∈ commSub b → ceDiff1 b hb α ![x, y] = 0) ∧
    (∃ Φ : (LinearMap.range (ceDiff1 b hb) →ₗ[k] k) ≃ₗ[k] commSub b,
      ∀ (x y : Fin n → k),
        (Φ ⟨⟨fun ω => -ω.val ![x, y], fun ω₁ ω₂ => by
          show -(ω₁.val ![x, y] + ω₂.val ![x, y]) = -ω₁.val ![x, y] + -ω₂.val ![x, y]; ring⟩,
          fun c ω => by show -(c * ω.val ![x, y]) = c * -(ω.val ![x, y]); ring⟩).val = b x y) := by
  have hjac : SatisfiesJacobi b := fun x y z => by
    rw [hnil x y z, hnil y z x, hnil z x y, add_zero, add_zero]
  have hd2d1 : (ceDiff2 b hb).comp (ceDiff1 b hb) = 0 := (ce_d2_d1_iff_jacobi b hb).mpr hjac
  have hcomm_ann (α : (Fin n → k) →ₗ[k] k) :
      α ∈ LinearMap.ker (ceDiff1 b hb) ↔ ∀ z ∈ commSub b, α z = 0 := by
    constructor
    · intro hα z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by simp [hu, hv])
        (fun c u _ hu => by simp [hu]) hz
      rintro _ ⟨x, y, rfl⟩
      have := congr_arg (fun ω : CEForm k n 2 => ω ![x, y]) hα
      change -(α (b x y)) = 0 at this
      exact neg_eq_zero.mp this
    · intro h0
      ext v
      change -(α (b (v 0) (v 1))) = 0
      rw [h0 _ (Submodule.subset_span ⟨v 0, v 1, rfl⟩), neg_zero]
  have hrange_ker : LinearMap.range (ceDiff1 b hb) ≤ LinearMap.ker (ceDiff2 b hb) := by
    rintro _ ⟨α, rfl⟩
    exact LinearMap.congr_fun hd2d1 α
  have hleft_zero (α : (Fin n → k) →ₗ[k] k) (x y : Fin n → k) (hx : x ∈ commSub b) :
      ceDiff1 b hb α ![x, y] = 0 := by
    have hbx : b x y = 0 := by
      rw [altBracketSkew b hb x y, neg_eq_zero]
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by simp [hu, hv])
        (fun c u _ hu => by simp [hu]) hx
      rintro _ ⟨p, q, rfl⟩
      exact hnil y p q
    change -(α (b x y)) = 0
    rw [hbx, map_zero, neg_zero]
  -- Explicit duality Φ : (range d¹)* ≃ₗ[k] [L, L]
  -- Forward map uses finite-dimensional double duality on k^n!
  let ev (z : commSub b) : LinearMap.range (ceDiff1 b hb) →ₗ[k] k :=
    { toFun := fun ω =>
        let α := ω.prop.choose
        α z.val
      map_add' := fun ω₁ ω₂ => by
        have hwell : ∀ (α₁ α₂ : (Fin n → k) →ₗ[k] k),
            ceDiff1 b hb α₁ = ceDiff1 b hb α₂ → α₁ z.val = α₂ z.val := fun α₁ α₂ heq => by
          have hker : α₁ - α₂ ∈ LinearMap.ker (ceDiff1 b hb) := by
            change ceDiff1 b hb (α₁ - α₂) = 0; rw [map_sub, heq, sub_self]
          exact sub_eq_zero.mp ((hcomm_ann (α₁ - α₂)).mp hker z.val z.prop)
        have h1 : ceDiff1 b hb ω₁.prop.choose = ω₁.val := ω₁.prop.choose_spec
        have h2 : ceDiff1 b hb ω₂.prop.choose = ω₂.val := ω₂.prop.choose_spec
        have h12 : ceDiff1 b hb (ω₁ + ω₂).prop.choose = (ω₁ + ω₂).val := (ω₁ + ω₂).prop.choose_spec
        exact hwell _ (ω₁.prop.choose + ω₂.prop.choose) (by rw [h12, map_add, h1, h2]; rfl)
      map_smul' := fun c ω => by
        have hwell : ∀ (α₁ α₂ : (Fin n → k) →ₗ[k] k),
            ceDiff1 b hb α₁ = ceDiff1 b hb α₂ → α₁ z.val = α₂ z.val := fun α₁ α₂ heq => by
          have hker : α₁ - α₂ ∈ LinearMap.ker (ceDiff1 b hb) := by
            change ceDiff1 b hb (α₁ - α₂) = 0; rw [map_sub, heq, sub_self]
          exact sub_eq_zero.mp ((hcomm_ann (α₁ - α₂)).mp hker z.val z.prop)
        have h1 : ceDiff1 b hb ω.prop.choose = ω.val := ω.prop.choose_spec
        have hc1 : ceDiff1 b hb (c • ω).prop.choose = (c • ω).val := (c • ω).prop.choose_spec
        exact hwell _ (c • ω.prop.choose) (by rw [hc1, map_smul, h1]; rfl) }
  have hev_apply (z : commSub b) (α : (Fin n → k) →ₗ[k] k) :
      ev z ⟨ceDiff1 b hb α, ⟨α, rfl⟩⟩ = α z.val := by
    have hspec : ceDiff1 b hb (⟨ceDiff1 b hb α, ⟨α, rfl⟩⟩ : LinearMap.range (ceDiff1 b hb)).prop.choose =
        ceDiff1 b hb α :=
      (⟨ceDiff1 b hb α, ⟨α, rfl⟩⟩ : LinearMap.range (ceDiff1 b hb)).prop.choose_spec
    have hker : (⟨ceDiff1 b hb α, ⟨α, rfl⟩⟩ : LinearMap.range (ceDiff1 b hb)).prop.choose - α ∈
        LinearMap.ker (ceDiff1 b hb) := by
      change ceDiff1 b hb (_ - α) = 0; rw [map_sub, hspec, sub_self]
    exact sub_eq_zero.mp ((hcomm_ann _).mp hker z.val z.prop)
  let ψ : commSub b →ₗ[k] (LinearMap.range (ceDiff1 b hb) →ₗ[k] k) :=
    { toFun := ev
      map_add' := fun z₁ z₂ => by
        ext ⟨ω, α, hα⟩; subst hα
        simp only [LinearMap.add_apply, hev_apply, Submodule.coe_add, map_add]
      map_smul' := fun c z => by
        ext ⟨ω, α, hα⟩; subst hα
        simp only [LinearMap.smul_apply, RingHom.id_apply, hev_apply, SetLike.val_smul, map_smul] }
  have hψ_inj : Function.Injective ψ := by
    intro z₁ z₂ heq
    apply Subtype.ext; ext i
    have := LinearMap.congr_fun heq ⟨ceDiff1 b hb (LinearMap.proj i), ⟨LinearMap.proj i, rfl⟩⟩
    simpa [ψ, hev_apply] using this
  have hψ_surj : Function.Surjective ψ := by
    intro φ
    let l : ((Fin n → k) →ₗ[k] k) →ₗ[k] k :=
      φ.comp (ceDiff1 b hb).rangeRestrict
    let z : Fin n → k := fun i => l (LinearMap.proj i)
    have hl_eq (α : (Fin n → k) →ₗ[k] k) : l α = α z := by
      have hα : α = ∑ i : Fin n, α (Pi.single i 1) • LinearMap.proj i := by
        apply LinearMap.ext; intro v
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : k) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        simp [map_sum, map_smul, mul_comm]
      conv_lhs => rw [hα]
      simp only [map_sum, map_smul, smul_eq_mul, z]
      change ∑ i : Fin n, α (Pi.single i 1) * l (LinearMap.proj i) = α (fun i => l (LinearMap.proj i))
      have hz : (fun i : Fin n => l (LinearMap.proj i)) = ∑ i : Fin n, l (LinearMap.proj i) • Pi.single i (1 : k) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hz]
      simp [map_sum, map_smul, mul_comm]
    have hz_mem : z ∈ commSub b := by
      by_contra hnot
      obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl (commSub b)
      let π : (Fin n → k) →ₗ[k] U := Submodule.projectionOnto U (commSub b) hcompl.symm
      have hπz : π z ≠ 0 := by
        intro h0
        have hker : z ∈ LinearMap.ker (Submodule.projectionOnto U (commSub b) hcompl.symm) := h0
        rw [Submodule.ker_projectionOnto] at hker
        exact hnot hker
      obtain ⟨i, hi⟩ : ∃ i : Fin n, (π z).val i ≠ 0 := by
        by_contra hall; push Not at hall; exact hπz (Subtype.ext (funext hall))
      let α : (Fin n → k) →ₗ[k] k := (LinearMap.proj i).comp (U.subtype.comp π)
      have hα_ker : α ∈ LinearMap.ker (ceDiff1 b hb) := (hcomm_ann α).mpr fun w hw => by
        change (π w).val i = 0
        have : π w = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
        simp [this]
      have hl0 : l α = 0 := by
        change φ ((ceDiff1 b hb).rangeRestrict α) = 0
        have : (ceDiff1 b hb).rangeRestrict α = 0 := Subtype.ext hα_ker
        rw [this, map_zero]
      rw [hl_eq] at hl0
      exact hi hl0
    refine ⟨⟨z, hz_mem⟩, ?_⟩
    ext ⟨ω, α, hα⟩; subst hα
    change ev ⟨z, hz_mem⟩ ⟨ceDiff1 b hb α, ⟨α, rfl⟩⟩ = φ ⟨ceDiff1 b hb α, ⟨α, rfl⟩⟩
    rw [hev_apply, ← hl_eq]
    rfl
  let Ψ : commSub b ≃ₗ[k] (LinearMap.range (ceDiff1 b hb) →ₗ[k] k) :=
    LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  refine ⟨hcomm_ann, hrange_ker, hleft_zero, Ψ.symm, fun x y => ?_⟩
  have hmem : b x y ∈ commSub b := Submodule.subset_span ⟨x, y, rfl⟩
  have heq : Ψ ⟨b x y, hmem⟩ = ⟨⟨fun ω => -ω.val ![x, y], fun ω₁ ω₂ => by simp; ring⟩, fun c ω => by simp⟩ := by
    ext ⟨ω, α, hα⟩; subst hα
    change ev ⟨b x y, hmem⟩ ⟨ceDiff1 b hb α, ⟨α, rfl⟩⟩ = -(ceDiff1 b hb α ![x, y])
    rw [hev_apply]; change α (b x y) = -(-(α (b x y))); ring
  exact congr_arg Subtype.val (Ψ.symm_apply_eq.mpr heq.symm)

/-! ### 3. Heisenberg `h_3` CE cohomology, SDR, Kadeishvili `m_3`, and Stasheff `A_∞` identity -/

set_option maxHeartbeats 600000 in
private lemma heis_all {k : Type} [Field k] :
    (heisDiff (k := k)).comp heisDiff = 0 ∧
    (∀ a b : HeisCE k, heisDiff (heisWedge a b) = heisWedge (heisDiff a) b + heisWedge (heisSign a) (heisDiff b)) ∧
    Nonempty ((LinearMap.ker (heisDiff : HeisCE k →ₗ[k] HeisCE k) ⧸
      Submodule.comap (LinearMap.ker (heisDiff : HeisCE k →ₗ[k] HeisCE k)).subtype
        (LinearMap.range (heisDiff : HeisCE k →ₗ[k] HeisCE k))) ≃ₗ[k] HeisCohom k) ∧
    (heisPi : HeisCE k →ₗ[k] HeisCohom k).comp heisI = LinearMap.id ∧
    (heisDiff : HeisCE k →ₗ[k] HeisCE k).comp heisS + heisS.comp heisDiff =
      LinearMap.id - heisI.comp heisPi ∧
    (heisS (k := k)).comp heisI = 0 ∧ (heisPi (k := k)).comp heisS = 0 ∧ (heisS (k := k)).comp heisS = 0 ∧
    (∀ a b c : HeisCohom k,
      heisPi (heisWedge (heisS (heisWedge (heisI a) (heisI b))) (heisI c)) -
      heisPi (heisWedge (heisI a) (heisS (heisWedge (heisI b) (heisI c)))) = heisM3 a b c) ∧
    heisM3 (Pi.single 1 (1 : k)) (Pi.single 1 1) (Pi.single 2 1) = Pi.single 3 1 ∧
    heisM3 (Pi.single 1 (1 : k)) (Pi.single 2 1) (Pi.single 2 1) = Pi.single 4 1 ∧
    heisM3 (Pi.single 2 (1 : k)) (Pi.single 1 1) (Pi.single 1 1) = -Pi.single 3 1 ∧
    heisM3 (Pi.single 2 (1 : k)) (Pi.single 2 1) (Pi.single 1 1) = -Pi.single 4 1 ∧
    (∀ a b c d : HeisCohom k,
      heisCup (heisM3 a b c) d + heisCup a (heisM3 b c d) -
      heisM3 (heisCup a b) c d + heisM3 a (heisCup b c) d -
      heisM3 a b (heisCup c d) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v i; fin_cases i <;> simp [heisDiff]
  · intro a b; ext i; fin_cases i <;> simp [heisDiff, heisWedge, heisSign] <;> ring
  · let kerD := LinearMap.ker (heisDiff : HeisCE k →ₗ[k] HeisCE k)
    let imD := Submodule.comap kerD.subtype (LinearMap.range (heisDiff : HeisCE k →ₗ[k] HeisCE k))
    let qMap : kerD →ₗ[k] HeisCohom k := heisPi.comp kerD.subtype
    have hq_surj : Function.Surjective qMap := fun c =>
      ⟨⟨heisI c, by ext i; fin_cases i <;> simp [heisDiff, heisI]⟩,
       by ext i; fin_cases i <;> simp [qMap, heisPi, heisI]⟩
    have hq_ker : LinearMap.ker qMap = imD := by
      ext ⟨v, hv⟩
      have hv3 : v 3 = 0 := by
        have := congr_fun hv 4; simpa [heisDiff] using this
      constructor
      · intro h0
        have hpi (i : Fin 6) : heisPi v i = 0 := congr_fun h0 i
        refine ⟨![0, 0, 0, -v 4, 0, 0, 0, 0], ?_⟩
        ext i; fin_cases i
        · simpa [heisDiff, heisPi] using (hpi 0).symm
        · simpa [heisDiff, heisPi] using (hpi 1).symm
        · simpa [heisDiff, heisPi] using (hpi 2).symm
        · simpa [heisDiff] using hv3.symm
        · simp [heisDiff]
        · simpa [heisDiff, heisPi] using (hpi 3).symm
        · simpa [heisDiff, heisPi] using (hpi 4).symm
        · simpa [heisDiff, heisPi] using (hpi 5).symm
      · rintro ⟨u, hu⟩
        ext i; fin_cases i
        · have := congr_fun hu 0; simpa [qMap, heisPi, heisDiff] using this.symm
        · have := congr_fun hu 1; simpa [qMap, heisPi, heisDiff] using this.symm
        · have := congr_fun hu 2; simpa [qMap, heisPi, heisDiff] using this.symm
        · have := congr_fun hu 5; simpa [qMap, heisPi, heisDiff] using this.symm
        · have := congr_fun hu 6; simpa [qMap, heisPi, heisDiff] using this.symm
        · have := congr_fun hu 7; simpa [qMap, heisPi, heisDiff] using this.symm
    exact ⟨(Submodule.quotEquivOfEq _ _ hq_ker.symm).trans
      (qMap.quotKerEquivOfSurjective hq_surj)⟩
  · ext c i; fin_cases i <;> simp [heisPi, heisI]
  · ext v i; fin_cases i <;> simp [heisDiff, heisS, heisI, heisPi]
  · ext c i; fin_cases i <;> simp [heisS, heisI]
  · ext v i; fin_cases i <;> simp [heisPi, heisS]
  · ext v i; fin_cases i <;> simp [heisS]
  · intro a b c
    have hw : ∀ (u v : HeisCE k),
        heisWedge u v 0 = u 0 * v 0 ∧
        heisWedge u v 1 = u 0 * v 1 + u 1 * v 0 ∧
        heisWedge u v 2 = u 0 * v 2 + u 2 * v 0 ∧
        heisWedge u v 3 = u 0 * v 3 + u 3 * v 0 ∧
        heisWedge u v 4 = u 0 * v 4 + u 4 * v 0 + u 1 * v 2 - u 2 * v 1 ∧
        heisWedge u v 5 = u 0 * v 5 + u 5 * v 0 + u 1 * v 3 - u 3 * v 1 ∧
        heisWedge u v 6 = u 0 * v 6 + u 6 * v 0 + u 2 * v 3 - u 3 * v 2 ∧
        heisWedge u v 7 = u 0 * v 7 + u 7 * v 0 + u 1 * v 6 + u 6 * v 1 - u 2 * v 5 - u 5 * v 2 + u 3 * v 4 + u 4 * v 3 :=
      fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hi0 : ∀ u : HeisCohom k,
        heisI u 0 = u 0 ∧ heisI u 1 = u 1 ∧ heisI u 2 = u 2 ∧ heisI u 3 = 0 ∧
        heisI u 4 = 0 ∧ heisI u 5 = u 3 ∧ heisI u 6 = u 4 ∧ heisI u 7 = u 5 :=
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc : ∀ (x y : HeisCE k),
        heisPi (heisWedge (heisS (heisWedge (heisI a) (heisI b))) (heisI c)) =
          ![0, 0, 0, c 1 * (a 1 * b 2 - a 2 * b 1), c 2 * (a 1 * b 2 - a 2 * b 1), 0] := by
      intro _ _
      ext i
      have h1 := hw (heisI a) (heisI b)
      have h2 := hw (heisS (heisWedge (heisI a) (heisI b))) (heisI c)
      fin_cases i
      · change (heisWedge _ (heisI c)) 0 = 0
        rw [h2.1]; change (0 : k) * c 0 = 0; ring
      · change (heisWedge _ (heisI c)) 1 = 0
        rw [h2.2.1]; change (0 : k) * c 1 + 0 * c 0 = 0; ring
      · change (heisWedge _ (heisI c)) 2 = 0
        rw [h2.2.2.1]; change (0 : k) * c 2 + 0 * c 0 = 0; ring
      · change (heisWedge _ (heisI c)) 5 = c 1 * (a 1 * b 2 - a 2 * b 1)
        rw [h2.2.2.2.2.2.1]
        have hs0 : heisS (heisWedge (heisI a) (heisI b)) 0 = 0 := rfl
        have hs1 : heisS (heisWedge (heisI a) (heisI b)) 1 = 0 := rfl
        have hs3 : heisS (heisWedge (heisI a) (heisI b)) 3 = -(heisWedge (heisI a) (heisI b) 4) := rfl
        have hs5 : heisS (heisWedge (heisI a) (heisI b)) 5 = 0 := rfl
        rw [hs0, hs1, hs3, hs5, h1.2.2.2.2.1,
          (hi0 a).1, (hi0 a).2.1, (hi0 a).2.2.1, (hi0 a).2.2.2.2.1,
          (hi0 b).1, (hi0 b).2.1, (hi0 b).2.2.1, (hi0 b).2.2.2.2.1,
          (hi0 c).1, (hi0 c).2.1, (hi0 c).2.2.2.1, (hi0 c).2.2.2.2.2.1]; ring
      · change (heisWedge _ (heisI c)) 6 = c 2 * (a 1 * b 2 - a 2 * b 1)
        rw [h2.2.2.2.2.2.2.1]
        have hs0 : heisS (heisWedge (heisI a) (heisI b)) 0 = 0 := rfl
        have hs2 : heisS (heisWedge (heisI a) (heisI b)) 2 = 0 := rfl
        have hs3 : heisS (heisWedge (heisI a) (heisI b)) 3 = -(heisWedge (heisI a) (heisI b) 4) := rfl
        have hs6 : heisS (heisWedge (heisI a) (heisI b)) 6 = 0 := rfl
        rw [hs0, hs2, hs3, hs6, h1.2.2.2.2.1,
          (hi0 a).1, (hi0 a).2.1, (hi0 a).2.2.1, (hi0 a).2.2.2.2.1,
          (hi0 b).1, (hi0 b).2.1, (hi0 b).2.2.1, (hi0 b).2.2.2.2.1,
          (hi0 c).1, (hi0 c).2.2.1, (hi0 c).2.2.2.1, (hi0 c).2.2.2.2.2.2.1]; ring
      · change (heisWedge _ (heisI c)) 7 = 0
        rw [h2.2.2.2.2.2.2.2]
        change (0 : k) * c 5 + 0 * c 0 + 0 * c 4 + 0 * c 1 - 0 * c 3 - 0 * c 2 + -(heisWedge (heisI a) (heisI b) 4) * 0 + 0 * 0 = 0
        ring
    have hr : heisPi (heisWedge (heisI a) (heisS (heisWedge (heisI b) (heisI c)))) =
          ![0, 0, 0, -(a 1 * (b 1 * c 2 - b 2 * c 1)), -(a 2 * (b 1 * c 2 - b 2 * c 1)), 0] := by
      ext i
      have h1 := hw (heisI b) (heisI c)
      have h2 := hw (heisI a) (heisS (heisWedge (heisI b) (heisI c)))
      fin_cases i
      · change (heisWedge (heisI a) _) 0 = 0
        rw [h2.1]; change a 0 * 0 = 0; ring
      · change (heisWedge (heisI a) _) 1 = 0
        rw [h2.2.1]; change a 0 * 0 + a 1 * 0 = 0; ring
      · change (heisWedge (heisI a) _) 2 = 0
        rw [h2.2.2.1]; change a 0 * 0 + a 2 * 0 = 0; ring
      · change (heisWedge (heisI a) _) 5 = -(a 1 * (b 1 * c 2 - b 2 * c 1))
        rw [h2.2.2.2.2.2.1]
        have hs0 : heisS (heisWedge (heisI b) (heisI c)) 0 = 0 := rfl
        have hs1 : heisS (heisWedge (heisI b) (heisI c)) 1 = 0 := rfl
        have hs3 : heisS (heisWedge (heisI b) (heisI c)) 3 = -(heisWedge (heisI b) (heisI c) 4) := rfl
        have hs5 : heisS (heisWedge (heisI b) (heisI c)) 5 = 0 := rfl
        rw [hs0, hs1, hs3, hs5, h1.2.2.2.2.1]
        change a 0 * 0 + a 3 * 0 + a 1 * -(b 0 * 0 + 0 * c 0 + b 1 * c 2 - b 2 * c 1) - 0 * 0 = _; ring
      · change (heisWedge (heisI a) _) 6 = -(a 2 * (b 1 * c 2 - b 2 * c 1))
        rw [h2.2.2.2.2.2.2.1]
        have hs0 : heisS (heisWedge (heisI b) (heisI c)) 0 = 0 := rfl
        have hs2 : heisS (heisWedge (heisI b) (heisI c)) 2 = 0 := rfl
        have hs3 : heisS (heisWedge (heisI b) (heisI c)) 3 = -(heisWedge (heisI b) (heisI c) 4) := rfl
        have hs6 : heisS (heisWedge (heisI b) (heisI c)) 6 = 0 := rfl
        rw [hs0, hs2, hs3, hs6, h1.2.2.2.2.1]
        change a 0 * 0 + a 4 * 0 + a 2 * -(b 0 * 0 + 0 * c 0 + b 1 * c 2 - b 2 * c 1) - 0 * 0 = _; ring
      · change (heisWedge (heisI a) _) 7 = 0
        rw [h2.2.2.2.2.2.2.2]
        change a 0 * 0 + a 5 * 0 + a 1 * 0 + a 4 * 0 - a 2 * 0 - a 3 * 0 + 0 * 0 + 0 * -(heisWedge (heisI b) (heisI c) 4) = 0
        ring
    rw [hc 0 0, hr]; ext i; fin_cases i
    · change (0 : k) - 0 = 0; ring
    · change (0 : k) - 0 = 0; ring
    · change (0 : k) - 0 = 0; ring
    · change c 1 * (a 1 * b 2 - a 2 * b 1) - -(a 1 * (b 1 * c 2 - b 2 * c 1)) = b 1 * (a 1 * c 2 - a 2 * c 1); ring
    · change c 2 * (a 1 * b 2 - a 2 * b 1) - -(a 2 * (b 1 * c 2 - b 2 * c 1)) = b 2 * (a 1 * c 2 - a 2 * c 1); ring
    · change (0 : k) - 0 = 0; ring
  · ext i; fin_cases i <;> simp [heisM3]
  · ext i; fin_cases i <;> simp [heisM3]
  · ext i; fin_cases i <;> simp [heisM3]
  · ext i; fin_cases i <;> simp [heisM3]
  · intro a b c d
    have hcup : ∀ (u v : HeisCohom k),
        heisCup u v 0 = u 0 * v 0 ∧
        heisCup u v 1 = u 0 * v 1 + u 1 * v 0 ∧
        heisCup u v 2 = u 0 * v 2 + u 2 * v 0 ∧
        heisCup u v 3 = u 0 * v 3 + u 3 * v 0 ∧
        heisCup u v 4 = u 0 * v 4 + u 4 * v 0 ∧
        heisCup u v 5 = u 0 * v 5 + u 5 * v 0 + u 1 * v 4 + u 4 * v 1 - u 2 * v 3 - u 3 * v 2 :=
      fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hm3 : ∀ (x y z : HeisCohom k),
        heisM3 x y z 0 = 0 ∧ heisM3 x y z 1 = 0 ∧ heisM3 x y z 2 = 0 ∧
        heisM3 x y z 3 = y 1 * (x 1 * z 2 - x 2 * z 1) ∧
        heisM3 x y z 4 = y 2 * (x 1 * z 2 - x 2 * z 1) ∧
        heisM3 x y z 5 = 0 := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ext i; fin_cases i
    · change heisCup (heisM3 a b c) d 0 + heisCup a (heisM3 b c d) 0 -
        heisM3 (heisCup a b) c d 0 + heisM3 a (heisCup b c) d 0 - heisM3 a b (heisCup c d) 0 = 0
      rw [(hcup _ _).1, (hcup _ _).1, (hm3 _ _ _).1, (hm3 _ _ _).1, (hm3 _ _ _).1, (hm3 _ _ _).1, (hm3 _ _ _).1]; ring
    · change heisCup (heisM3 a b c) d 1 + heisCup a (heisM3 b c d) 1 -
        heisM3 (heisCup a b) c d 1 + heisM3 a (heisCup b c) d 1 - heisM3 a b (heisCup c d) 1 = 0
      rw [(hcup _ _).2.1, (hcup _ _).2.1, (hm3 _ _ _).1, (hm3 _ _ _).2.1, (hm3 _ _ _).1, (hm3 _ _ _).2.1,
        (hm3 _ _ _).2.1, (hm3 _ _ _).2.1, (hm3 _ _ _).2.1]; ring
    · change heisCup (heisM3 a b c) d 2 + heisCup a (heisM3 b c d) 2 -
        heisM3 (heisCup a b) c d 2 + heisM3 a (heisCup b c) d 2 - heisM3 a b (heisCup c d) 2 = 0
      rw [(hcup _ _).2.2.1, (hcup _ _).2.2.1, (hm3 _ _ _).1, (hm3 _ _ _).2.2.1, (hm3 _ _ _).1, (hm3 _ _ _).2.2.1,
        (hm3 _ _ _).2.2.1, (hm3 _ _ _).2.2.1, (hm3 _ _ _).2.2.1]; ring
    · change heisCup (heisM3 a b c) d 3 + heisCup a (heisM3 b c d) 3 -
        heisM3 (heisCup a b) c d 3 + heisM3 a (heisCup b c) d 3 - heisM3 a b (heisCup c d) 3 = 0
      rw [(hcup (heisM3 a b c) d).2.2.2.1, (hcup a (heisM3 b c d)).2.2.2.1,
        (hm3 a b c).1, (hm3 a b c).2.2.2.1,
        (hm3 b c d).1, (hm3 b c d).2.2.2.1,
        (hm3 (heisCup a b) c d).2.2.2.1, (hm3 a (heisCup b c) d).2.2.2.1,
        (hm3 a b (heisCup c d)).2.2.2.1,
        (hcup a b).2.1, (hcup b c).2.1, (hcup c d).2.2.1,
        (hcup a b).2.2.1, (hcup c d).2.1]
      ring
    · change heisCup (heisM3 a b c) d 4 + heisCup a (heisM3 b c d) 4 -
        heisM3 (heisCup a b) c d 4 + heisM3 a (heisCup b c) d 4 - heisM3 a b (heisCup c d) 4 = 0
      rw [(hcup (heisM3 a b c) d).2.2.2.2.1, (hcup a (heisM3 b c d)).2.2.2.2.1,
        (hm3 a b c).1, (hm3 a b c).2.2.2.2.1,
        (hm3 b c d).1, (hm3 b c d).2.2.2.2.1,
        (hm3 (heisCup a b) c d).2.2.2.2.1, (hm3 a (heisCup b c) d).2.2.2.2.1,
        (hm3 a b (heisCup c d)).2.2.2.2.1,
        (hcup a b).2.1, (hcup b c).2.2.1, (hcup c d).2.2.1,
        (hcup a b).2.2.1, (hcup c d).2.1]
      ring
    · change heisCup (heisM3 a b c) d 5 + heisCup a (heisM3 b c d) 5 -
        heisM3 (heisCup a b) c d 5 + heisM3 a (heisCup b c) d 5 - heisM3 a b (heisCup c d) 5 = 0
      rw [(hcup (heisM3 a b c) d).2.2.2.2.2, (hcup a (heisM3 b c d)).2.2.2.2.2,
        (hm3 a b c).2.2.2.2.2, (hm3 b c d).2.2.2.2.2,
        (hm3 (heisCup a b) c d).2.2.2.2.2, (hm3 a (heisCup b c) d).2.2.2.2.2,
        (hm3 a b (heisCup c d)).2.2.2.2.2,
        (hm3 a b c).1, (hm3 a b c).2.1, (hm3 a b c).2.2.1, (hm3 a b c).2.2.2.1, (hm3 a b c).2.2.2.2.1,
        (hm3 b c d).1, (hm3 b c d).2.1, (hm3 b c d).2.2.1, (hm3 b c d).2.2.2.1, (hm3 b c d).2.2.2.2.1]
      ring

end OMAMo234448Proof

theorem OMA.solution : type_of% @OMA.S_mo_234448.main :=
  ⟨fun _ _ _ b hb => OMAMo234448Proof.ce_d2_d1_iff_jacobi b hb,
   fun _ _ _ b₁ b₂ h₁ h₂ heq => OMAMo234448Proof.ce_diff1_injective b₁ b₂ h₁ h₂ heq,
   fun _ _ _ b hb hnil => OMAMo234448Proof.two_step_reconstruction b hb hnil,
   fun _ _ => OMAMo234448Proof.heis_all⟩
