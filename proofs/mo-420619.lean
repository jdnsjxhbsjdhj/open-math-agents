import OMAStatements.S_mo_420619
import Mathlib

namespace OMA.P_mo_420619

open OMA.S_mo_420619

private lemma part_central_ext (G H K : Type u) [Group G] [Group H] [Group K]
    (ι : G →* H) (π : H →* K) (hce : IsCentralExt ι π) :
    (∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁) ∧
    (∀ (s : K → H), s 1 = 1 → (∀ k, π (s k) = k) →
      ∃! c : K → K → G,
        (∀ k₁ k₂, ι (c k₁ k₂) = s k₁ * s k₂ * (s (k₁ * k₂))⁻¹) ∧
        IsNorm2Cocycle c ∧
        (∀ (t : K → G), t 1 = 1 → ∀ (c' : K → K → G),
          (∀ k₁ k₂, ι (c' k₁ k₂) =
            (ι (t k₁) * s k₁) * (ι (t k₂) * s k₂) * (ι (t (k₁ * k₂)) * s (k₁ * k₂))⁻¹) →
          ∀ k₁ k₂, c' k₁ k₂ = t k₁ * t k₂ * (t (k₁ * k₂))⁻¹ * c k₁ k₂) ∧
        ((∃ σ : K →* H, ∀ k, π (σ k) = k) ↔
          ∃ t : K → G, t 1 = 1 ∧ ∀ k₁ k₂, c k₁ k₂ = t k₁ * t k₂ * (t (k₁ * k₂))⁻¹)) := by
  obtain ⟨hinj, _, hexact, hcent⟩ := hce
  have hcomm : ∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ =>
    hinj (by rw [map_mul, map_mul, hcent g₁ (ι g₂)])
  refine ⟨hcomm, fun s hs1 hπs => ?_⟩
  have hmem : ∀ k₁ k₂ : K, s k₁ * s k₂ * (s (k₁ * k₂))⁻¹ ∈ ι.range := fun k₁ k₂ => by
    rw [hexact, MonoidHom.mem_ker, map_mul, map_mul, map_inv, hπs, hπs, hπs, mul_inv_cancel]
  let c : K → K → G := fun k₁ k₂ => (hmem k₁ k₂).choose
  have hc_eq : ∀ k₁ k₂, ι (c k₁ k₂) = s k₁ * s k₂ * (s (k₁ * k₂))⁻¹ :=
    fun k₁ k₂ => (hmem k₁ k₂).choose_spec
  have hcoc : IsNorm2Cocycle c := by
    refine ⟨fun k => hinj ?_, fun k => hinj ?_, fun k₁ k₂ k₃ => hinj ?_⟩
    · rw [hc_eq, hs1, one_mul, one_mul, mul_inv_cancel, map_one]
    · rw [hc_eq, hs1, mul_one, mul_one, mul_inv_cancel, map_one]
    · have hl : ι (c k₁ k₂ * c (k₁ * k₂) k₃) =
          s k₁ * s k₂ * s k₃ * (s (k₁ * k₂ * k₃))⁻¹ := by
        rw [map_mul, hc_eq, hc_eq]
        group
      have hr : ι (c k₂ k₃ * c k₁ (k₂ * k₃)) =
          s k₁ * s k₂ * s k₃ * (s (k₁ * (k₂ * k₃)))⁻¹ := by
        rw [map_mul, hc_eq, hc_eq]
        have h1 : s k₁ * (ι (c k₂ k₃)) = ι (c k₂ k₃) * s k₁ := (hcent (c k₂ k₃) (s k₁)).symm
        calc (s k₂ * s k₃ * (s (k₂ * k₃))⁻¹) * (s k₁ * s (k₂ * k₃) * (s (k₁ * (k₂ * k₃)))⁻¹)
            = ι (c k₂ k₃) * s k₁ * s (k₂ * k₃) * (s (k₁ * (k₂ * k₃)))⁻¹ := by rw [hc_eq]; group
          _ = s k₁ * ι (c k₂ k₃) * s (k₂ * k₃) * (s (k₁ * (k₂ * k₃)))⁻¹ := by rw [h1]
          _ = s k₁ * (s k₂ * s k₃ * (s (k₂ * k₃))⁻¹) * s (k₂ * k₃) * (s (k₁ * (k₂ * k₃)))⁻¹ := by
                rw [hc_eq]
          _ = s k₁ * s k₂ * s k₃ * (s (k₁ * (k₂ * k₃)))⁻¹ := by group
      rw [hl, hr, mul_assoc]
      group
  have hc_shift : ∀ (t : K → G), t 1 = 1 → ∀ (c' : K → K → G),
      (∀ k₁ k₂, ι (c' k₁ k₂) =
        (ι (t k₁) * s k₁) * (ι (t k₂) * s k₂) * (ι (t (k₁ * k₂)) * s (k₁ * k₂))⁻¹) →
      ∀ k₁ k₂, c' k₁ k₂ = t k₁ * t k₂ * (t (k₁ * k₂))⁻¹ * c k₁ k₂ := by
    intro t _ c' hc' k₁ k₂
    apply hinj
    rw [hc', map_mul, map_mul, map_mul, map_inv, hc_eq]
    calc (ι (t k₁) * s k₁) * (ι (t k₂) * s k₂) * (ι (t (k₁ * k₂)) * s (k₁ * k₂))⁻¹
        = ι (t k₁) * (s k₁ * ι (t k₂)) * s k₂ * (s (k₁ * k₂))⁻¹ * (ι (t (k₁ * k₂)))⁻¹ := by group
      _ = ι (t k₁) * (ι (t k₂) * s k₁) * s k₂ * (s (k₁ * k₂))⁻¹ * (ι (t (k₁ * k₂)))⁻¹ := by
            rw [← hcent (t k₂) (s k₁)]
      _ = ι (t k₁) * ι (t k₂) * (ι (c k₁ k₂) * (ι (t (k₁ * k₂)))⁻¹) := by
            rw [hc_eq]; group
      _ = ι (t k₁) * ι (t k₂) * ((ι (t (k₁ * k₂)))⁻¹ * ι (c k₁ k₂)) := by
            rw [← map_inv, ← hcent (t (k₁ * k₂))⁻¹ (ι (c k₁ k₂)), map_inv]
      _ = ι (t k₁) * ι (t k₂) * (ι (t (k₁ * k₂)))⁻¹ * (s k₁ * s k₂ * (s (k₁ * k₂))⁻¹) := by
            rw [hc_eq]; group
  have hsplit : (∃ σ : K →* H, ∀ k, π (σ k) = k) ↔
      ∃ t : K → G, t 1 = 1 ∧ ∀ k₁ k₂, c k₁ k₂ = t k₁ * t k₂ * (t (k₁ * k₂))⁻¹ := by
    constructor
    · rintro ⟨σ, hσ⟩
      have hdiff : ∀ k, s k * (σ k)⁻¹ ∈ ι.range := fun k => by
        rw [hexact, MonoidHom.mem_ker, map_mul, map_inv, hπs, hσ, mul_inv_cancel]
      let t : K → G := fun k => (hdiff k).choose
      have ht_eq : ∀ k, ι (t k) = s k * (σ k)⁻¹ := fun k => (hdiff k).choose_spec
      refine ⟨t, hinj ?_, fun k₁ k₂ => hinj ?_⟩
      · rw [ht_eq, hs1, map_one, inv_one, mul_one, map_one]
      · have hs_eq : ∀ k, s k = ι (t k) * σ k := fun k => by rw [ht_eq]; group
        rw [hc_eq, hs_eq k₁, hs_eq k₂, hs_eq (k₁ * k₂), map_mul, map_mul, map_mul, map_inv]
        calc (ι (t k₁) * σ k₁) * (ι (t k₂) * σ k₂) * (ι (t (k₁ * k₂)) * (σ k₁ * σ k₂))⁻¹
            = ι (t k₁) * (σ k₁ * ι (t k₂)) * σ k₂ * (σ k₁ * σ k₂)⁻¹ * (ι (t (k₁ * k₂)))⁻¹ := by group
          _ = ι (t k₁) * (ι (t k₂) * σ k₁) * σ k₂ * (σ k₁ * σ k₂)⁻¹ * (ι (t (k₁ * k₂)))⁻¹ := by
                rw [← hcent (t k₂) (σ k₁)]
          _ = ι (t k₁) * ι (t k₂) * (ι (t (k₁ * k₂)))⁻¹ := by group
    · rintro ⟨t, _, hct⟩
      let σf : K → H := fun k => (ι (t k))⁻¹ * s k
      have hmul : ∀ k₁ k₂, σf (k₁ * k₂) = σf k₁ * σf k₂ := fun k₁ k₂ => by
        dsimp only [σf]
        have heq := congrArg ι (hct k₁ k₂)
        rw [hc_eq, map_mul, map_mul, map_inv] at heq
        have hswap : s k₁ * (ι (t k₂))⁻¹ = (ι (t k₂))⁻¹ * s k₁ := by
          rw [← map_inv]; exact (hcent (t k₂)⁻¹ (s k₁)).symm
        calc (ι (t (k₁ * k₂)))⁻¹ * s (k₁ * k₂)
            = (ι (t (k₁ * k₂)))⁻¹ * (ι (t (k₁ * k₂)) * (ι (t k₂))⁻¹ * (ι (t k₁))⁻¹) *
                (s k₁ * s k₂) := by
                have hinv : s k₁ * s k₂ * (s (k₁ * k₂))⁻¹ =
                    ι (t k₁) * ι (t k₂) * (ι (t (k₁ * k₂)))⁻¹ := heq
                have hs12 : s (k₁ * k₂) =
                    ι (t (k₁ * k₂)) * (ι (t k₂))⁻¹ * (ι (t k₁))⁻¹ * (s k₁ * s k₂) := by
                  calc s (k₁ * k₂)
                      = (s k₁ * s k₂ * (s (k₁ * k₂))⁻¹)⁻¹ * (s k₁ * s k₂) := by group
                    _ = (ι (t k₁) * ι (t k₂) * (ι (t (k₁ * k₂)))⁻¹)⁻¹ * (s k₁ * s k₂) := by
                          rw [hinv]
                    _ = ι (t (k₁ * k₂)) * (ι (t k₂))⁻¹ * (ι (t k₁))⁻¹ * (s k₁ * s k₂) := by group
                rw [hs12]; group
          _ = (ι (t k₂))⁻¹ * (ι (t k₁))⁻¹ * s k₁ * s k₂ := by group
          _ = (ι (t k₁))⁻¹ * (ι (t k₂))⁻¹ * s k₁ * s k₂ := by
                rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, hcomm (t k₂)⁻¹ (t k₁)⁻¹]
          _ = (ι (t k₁))⁻¹ * (s k₁ * (ι (t k₂))⁻¹) * s k₂ := by rw [hswap]; group
          _ = (ι (t k₁))⁻¹ * s k₁ * ((ι (t k₂))⁻¹ * s k₂) := by group
      let σ : K →* H := MonoidHom.mk' σf hmul
      refine ⟨σ, fun k => ?_⟩
      change π ((ι (t k))⁻¹ * s k) = k
      have hk : π (ι (t k)) = 1 := by
        rw [← MonoidHom.mem_ker, ← hexact]; exact ⟨t k, rfl⟩
      rw [map_mul, map_inv, hk, inv_one, one_mul, hπs]
  refine ⟨c, ⟨hc_eq, hcoc, hc_shift, hsplit⟩, fun c' hc' => ?_⟩
  funext k₁ k₂
  exact hinj ((hc'.1 k₁ k₂).trans (hc_eq k₁ k₂).symm)

private lemma part_gl_pgl (F : Type u) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ι : Fˣ →* Matrix.GeneralLinearGroup (Fin n) F),
      IsCentralExt ι (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F))) := by
  let ι : Fˣ →* Matrix.GeneralLinearGroup (Fin n) F :=
    { toFun := fun u =>
        { val := Matrix.scalar (Fin n) (u : F)
          inv := Matrix.scalar (Fin n) ((u⁻¹ : Fˣ) : F)
          val_inv := by rw [← map_mul]; simp
          inv_val := by rw [← map_mul]; simp }
      map_one' := by
        apply Units.ext
        ext i j
        simp [Matrix.scalar_apply]
      map_mul' := fun u v => by
        apply Units.ext
        ext i j
        change Matrix.diagonal (fun _ : Fin n => ((u * v : Fˣ) : F)) i j =
          (Matrix.diagonal (fun _ : Fin n => (u : F)) *
            Matrix.diagonal (fun _ : Fin n => (v : F))) i j
        rw [Matrix.diagonal_mul_diagonal]
        by_cases h : i = j <;> simp [h] }
  let i0 : Fin n := ⟨0, by omega⟩
  have hinj : Function.Injective ι := fun u v h => by
    apply Units.ext
    have := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) F => M.1 i0 i0) h
    simpa [ι, Matrix.scalar_apply] using this
  have hcent : ∀ (u : Fˣ) (M : Matrix.GeneralLinearGroup (Fin n) F), ι u * M = M * ι u := by
    intro u M
    apply Units.ext
    change Matrix.diagonal (fun _ : Fin n => (u : F)) * M.1 =
      M.1 * Matrix.diagonal (fun _ : Fin n => (u : F))
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hsingle_sq : ∀ a b : Fin n, a ≠ b →
      Matrix.single a b (1 : F) * Matrix.single a b (1 : F) = 0 := by
    intro a b hab
    ext x y
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h2.1.trans h1.2.symm) hab
    · simp
    · simp
    · simp
  let elemGL : ∀ (a b : Fin n), a ≠ b → Matrix.GeneralLinearGroup (Fin n) F := fun a b hab =>
    { val := 1 + Matrix.single a b (1 : F)
      inv := 1 - Matrix.single a b (1 : F)
      val_inv := by
        rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, hsingle_sq a b hab]
        simp [one_mul]
      inv_val := by
        rw [sub_mul, mul_add, mul_add, one_mul, mul_one, hsingle_sq a b hab]
        simp [one_mul] }
  have hrange : ι.range = Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F) := by
    ext M
    constructor
    · rintro ⟨u, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro N
      exact (hcent u N).symm
    · intro hM
      rw [Subgroup.mem_center_iff] at hM
      have hoff : ∀ i j : Fin n, i ≠ j → M.1 i j = 0 := by
        intro i j hij
        have hcomm' := congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) F => X.1 i i)
          (hM (elemGL j i hij.symm))
        change (((1 : Matrix (Fin n) (Fin n) F) + Matrix.single j i (1 : F)) * M.1) i i =
          (M.1 * ((1 : Matrix (Fin n) (Fin n) F) + Matrix.single j i (1 : F))) i i at hcomm'
        rw [add_mul, mul_add, one_mul, mul_one, Matrix.add_apply, Matrix.add_apply] at hcomm'
        have hl : (Matrix.single j i (1 : F) * M.1) i i = 0 := by
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero; intro k _
          simp [hij.symm]
        have hr : (M.1 * Matrix.single j i (1 : F)) i i = M.1 i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hl, hr, add_zero] at hcomm'
        have := add_left_cancel (show M.1 i i + 0 = M.1 i i + M.1 i j by simpa using hcomm')
        exact this.symm
      have hdiag : ∀ i : Fin n, M.1 i i = M.1 i0 i0 := by
        intro i
        by_cases hi : i = i0
        · rw [hi]
        · have hc := congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) F => X.1 i0 i)
            (hM (elemGL i0 i (Ne.symm hi)))
          change (((1 : Matrix (Fin n) (Fin n) F) + Matrix.single i0 i (1 : F)) * M.1) i0 i =
            (M.1 * ((1 : Matrix (Fin n) (Fin n) F) + Matrix.single i0 i (1 : F))) i0 i at hc
          rw [add_mul, mul_add, one_mul, mul_one, Matrix.add_apply, Matrix.add_apply] at hc
          have hl : (Matrix.single i0 i (1 : F) * M.1) i0 i = M.1 i i := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [hk.symm]
            · intro hi'; exact absurd (Finset.mem_univ i) hi'
          have hr : (M.1 * Matrix.single i0 i (1 : F)) i0 i = M.1 i0 i0 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i0]
            · simp
            · intro k _ hk; simp [hk.symm]
            · intro hi0; exact absurd (Finset.mem_univ i0) hi0
          rw [hl, hr] at hc
          exact add_left_cancel hc
      have hne0 : M.1 i0 i0 ≠ 0 := by
        intro h0
        have h1 := congrArg (fun X : Matrix (Fin n) (Fin n) F => X i0 i0) M.mul_inv
        change (M.1 * M.inv) i0 i0 = (1 : Matrix (Fin n) (Fin n) F) i0 i0 at h1
        rw [Matrix.mul_apply] at h1
        have hsum : ∑ k : Fin n, M.1 i0 k * M.inv k i0 = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k = i0
          · rw [hk, h0, zero_mul]
          · rw [hoff i0 k (Ne.symm hk), zero_mul]
        rw [hsum] at h1
        simp at h1
      refine ⟨Units.mk0 (M.1 i0 i0) hne0, ?_⟩
      apply Units.ext
      ext i j
      by_cases hij : i = j
      · subst hij; simp [ι, Matrix.scalar_apply, hdiag i]
      · simp [ι, Matrix.scalar_apply, hij, hoff i j hij]
  refine ⟨ι, hinj, QuotientGroup.mk'_surjective _, ?_, hcent⟩
  rw [hrange, QuotientGroup.ker_mk']

private lemma part_q8_nonsplit :
    ∃ (ι : Multiplicative (ZMod 2) →* QuaternionGroup 2)
      (π : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2)),
      IsCentralExt ι π ∧
      ¬ ∃ σ : Multiplicative (ZMod 2 × ZMod 2) →* QuaternionGroup 2, ∀ k, π (σ k) = k := by
  let ι : Multiplicative (ZMod 2) →* QuaternionGroup 2 :=
    { toFun := fun z =>
        if (Multiplicative.toAdd z : ZMod 2) = 0 then QuaternionGroup.a 0
        else QuaternionGroup.a 2
      map_one' := by decide
      map_mul' := by decide }
  let π : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun q =>
        match q with
        | QuaternionGroup.a i => Multiplicative.ofAdd ((i.val : ZMod 2), (0 : ZMod 2))
        | QuaternionGroup.xa i => Multiplicative.ofAdd ((i.val : ZMod 2), (1 : ZMod 2))
      map_one' := by decide
      map_mul' := by decide }
  refine ⟨ι, π, ⟨by decide, by decide, ?_, by decide⟩, ?_⟩
  · ext q
    constructor
    · rintro ⟨z, rfl⟩; revert z; decide
    · intro hq
      have h : q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 2 := by
        revert q hq; decide
      rcases h with rfl | rfl
      · exact ⟨Multiplicative.ofAdd 0, by decide⟩
      · exact ⟨Multiplicative.ofAdd 1, by decide⟩
  · rintro ⟨σ, hσ⟩
    have h1 : σ (Multiplicative.ofAdd (1, 0)) ^ 2 = 1 := by
      rw [← map_pow]
      have : (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) ^ 2 = 1 := by decide
      rw [this, map_one]
    have h2 : σ (Multiplicative.ofAdd (0, 1)) ^ 2 = 1 := by
      rw [← map_pow]
      have : (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) ^ 2 = 1 := by decide
      rw [this, map_one]
    have huniq : ∀ q : QuaternionGroup 2, q ^ 2 = 1 →
        q = QuaternionGroup.a 0 ∨ q = QuaternionGroup.a 2 := by decide
    have hσ1 := hσ (Multiplicative.ofAdd (1, 0))
    rcases huniq _ h1 with e | e <;> rw [e] at hσ1 <;> exact absurd hσ1 (by decide)

end OMA.P_mo_420619

theorem OMA.solution : type_of% @OMA.S_mo_420619.main :=
  ⟨OMA.P_mo_420619.part_central_ext,
   OMA.P_mo_420619.part_gl_pgl,
   OMA.P_mo_420619.part_q8_nonsplit⟩
