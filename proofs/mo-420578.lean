import OMAStatements.S_mo_420578
import Mathlib

open OMA.S_mo_420578

theorem OMA.solution : type_of% @OMA.S_mo_420578.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ V _ _ W _ _ U ρ
    refine ⟨{
      toFun := fun g => ⟨g.comp (coinvSub ρ).mkQ, fun u v => by
        have hmem : ρ u v ∈ coinvSub ρ := Submodule.subset_span ⟨u, v, rfl⟩
        have h0 : (coinvSub ρ).mkQ (ρ u v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
        simp [h0]⟩
      invFun := fun ⟨f, hf⟩ => (coinvSub ρ).liftQ f (by
        rw [coinvSub, Submodule.span_le]
        rintro _ ⟨u, v, rfl⟩
        exact hf u v)
      left_inv := fun g => by
        apply LinearMap.ext; intro q
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (coinvSub ρ) q
        rfl
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        apply LinearMap.ext; intro v
        rfl }⟩
  · intro K _ M _ _ V _ _ W _ _ d
    refine ⟨{
      toFun := fun g => ⟨g.comp (LinearMap.range d).mkQ, fun m => by
        have hmem : d m ∈ LinearMap.range d := ⟨m, rfl⟩
        have h0 : (LinearMap.range d).mkQ (d m) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
        simp [h0]⟩
      invFun := fun ⟨f, hf⟩ => (LinearMap.range d).liftQ f (by
        rintro _ ⟨m, rfl⟩
        exact hf m)
      left_inv := fun g => by
        apply LinearMap.ext; intro q
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range d) q
        rfl
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        apply LinearMap.ext; intro v
        rfl }⟩
  · intro K _ E _ _ d hpage h1
    have hconc : ∀ r p q, 1 ≤ r → q ≠ 0 → Subsingleton (E r p q) := by
      intro r
      induction r with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro p q _ hq
        cases m with
        | zero => exact h1 p q hq
        | succ k =>
          haveI : Subsingleton (E (k + 1) p q) := ih p q (by omega) hq
          obtain ⟨e⟩ := hpage (k + 1) p q (by omega)
          exact e.toEquiv.subsingleton
    have hd0 : ∀ (r : ℕ) p q p' q' (hp : p' = p + (r : ℤ)) (hq : q' = q - (r : ℤ) + 1), 2 ≤ r →
        d r p q p' q' hp hq = 0 := by
      intro r p q p' q' hp hq hr
      by_cases hqz : q = 0
      · have hq' : q' ≠ 0 := by omega
        haveI : Subsingleton (E r p' q') := hconc r p' q' (by omega) hq'
        apply LinearMap.ext; intro x
        exact Subsingleton.elim _ _
      · haveI : Subsingleton (E r p q) := hconc r p q (by omega) hqz
        apply LinearMap.ext; intro x
        rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    have hstep : ∀ r p, 2 ≤ r → Nonempty (E (r + 1) p 0 ≃ₗ[K] E r p 0) := by
      intro r p hr
      obtain ⟨e⟩ := hpage r p 0 (by omega)
      have hout : d r p 0 (p + r) (0 - r + 1) rfl rfl = 0 := hd0 r p 0 _ _ rfl rfl hr
      have hin : d r (p - r) (0 + r - 1) p 0 (by omega) (by omega) = 0 :=
        hd0 r (p - r) (0 + r - 1) p 0 (by omega) (by omega) hr
      have hker : LinearMap.ker (d r p 0 (p + r) (0 - r + 1) rfl rfl) = ⊤ := by
        rw [hout]; exact LinearMap.ker_zero
      have hrange : LinearMap.range (d r (p - r) (0 + r - 1) p 0 (by omega) (by omega)) = ⊥ := by
        rw [hin]; exact LinearMap.range_zero
      let eSub : (LinearMap.ker (d r p 0 (p + r) (0 - r + 1) rfl rfl)) ≃ₗ[K] E r p 0 :=
        (LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv
      let hbot : (LinearMap.range (d r (p - r) (0 + r - 1) p 0 (by omega) (by omega))).comap
          (LinearMap.ker (d r p 0 (p + r) (0 - r + 1) rfl rfl)).subtype = ⊥ := by
        rw [hrange]; ext x; simp
      let eQ : ((LinearMap.ker (d r p 0 (p + r) (0 - r + 1) rfl rfl)) ⧸
          ((LinearMap.range (d r (p - r) (0 + r - 1) p 0 (by omega) (by omega))).comap
            (LinearMap.ker (d r p 0 (p + r) (0 - r + 1) rfl rfl)).subtype)) ≃ₗ[K]
          LinearMap.ker (d r p 0 (p + r) (0 - r + 1) rfl rfl) :=
        (Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot _ rfl)
      exact ⟨(e.trans eQ).trans eSub⟩
    have hstab : ∀ r p, 2 ≤ r → Nonempty (E r p 0 ≃ₗ[K] E 2 p 0) := by
      intro r p hr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
      induction k with
      | zero => exact ⟨LinearEquiv.refl K (E 2 p 0)⟩
      | succ m ih =>
        obtain ⟨e1⟩ := hstep (2 + m) p (by omega)
        obtain ⟨e2⟩ := ih (by omega)
        exact ⟨e1.trans e2⟩
    exact ⟨hconc, hd0, hstab⟩
