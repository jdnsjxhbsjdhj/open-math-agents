import OMAStatements.S_mo_56620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_56620.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K H V W₁ W₂ _ _ _ _ _ _ _ _ ρV ρ₁ ρ₂
    dsimp only
    let eqv' {W : Type} [AddCommGroup W] [Module K W] (ρW : H →* (W →ₗ[K] W)) : Submodule K (V →ₗ[K] W) :=
      { carrier := {f | ∀ h v, f (ρV h v) = ρW h (f v)}
        add_mem' := fun ha hb h v ↦ by simp [ha h v, hb h v]
        zero_mem' := fun _ _ ↦ by simp
        smul_mem' := fun c _ ha h v ↦ by simp [ha h v] }
    let ρ12' : H →* ((W₁ × W₂) →ₗ[K] (W₁ × W₂)) :=
      { toFun := fun h ↦ LinearMap.prodMap (ρ₁ h) (ρ₂ h)
        map_one' := LinearMap.ext fun p ↦ Prod.ext (by simp [map_one]) (by simp [map_one])
        map_mul' := fun g h ↦ LinearMap.ext fun p ↦ Prod.ext (by simp [map_mul]) (by simp [map_mul]) }
    let e : eqv' ρ12' ≃ₗ[K] eqv' ρ₁ × eqv' ρ₂ :=
      { toFun := fun f ↦
          (⟨(LinearMap.fst K W₁ W₂).comp f.1, fun h v ↦ congrArg Prod.fst (f.2 h v)⟩,
           ⟨(LinearMap.snd K W₁ W₂).comp f.1, fun h v ↦ congrArg Prod.snd (f.2 h v)⟩)
        invFun := fun ⟨f₁, f₂⟩ ↦
          ⟨f₁.1.prod f₂.1, fun h v ↦ Prod.ext (f₁.2 h v) (f₂.2 h v)⟩
        left_inv := fun ⟨f, hf⟩ ↦ by apply Subtype.ext; ext v <;> rfl
        right_inv := fun ⟨⟨f₁, _⟩, ⟨f₂, _⟩⟩ ↦ by
          apply Prod.ext <;> (apply Subtype.ext; ext v; rfl)
        map_add' := fun _ _ ↦ by
          apply Prod.ext <;> (apply Subtype.ext; ext v; rfl)
        map_smul' := fun _ _ ↦ by
          apply Prod.ext <;> (apply Subtype.ext; ext v; rfl) }
    exact ⟨e⟩
  · intro K H V W _ _ _ _ _ _ ρV ρW f hne hf
    have hinj : (∀ S : Submodule K V, (∀ h, ∀ v ∈ S, ρV h v ∈ S) → S = ⊥ ∨ S = ⊤) →
        Function.Injective f := by
      intro hirr
      have hker_inv : ∀ h, ∀ v ∈ LinearMap.ker f, ρV h v ∈ LinearMap.ker f := by
        intro h v hv
        change f (ρV h v) = 0
        rw [hf h v, hv, map_zero]
      rcases hirr (LinearMap.ker f) hker_inv with hbot | htop
      · exact LinearMap.ker_eq_bot.mp hbot
      · exfalso; apply hne; ext v
        have hv : v ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
        exact hv
    refine ⟨hinj, fun hirrV hirrW ↦ ⟨hinj hirrV, ?_⟩⟩
    have hrng_inv : ∀ h, ∀ w ∈ LinearMap.range f, ρW h w ∈ LinearMap.range f := by
      rintro h _ ⟨v, rfl⟩
      exact ⟨ρV h v, hf h v⟩
    rcases hirrW (LinearMap.range f) hrng_inv with hbot | htop
    · exfalso; apply hne; ext v
      have hv : f v ∈ LinearMap.range f := ⟨v, rfl⟩
      rw [hbot] at hv; exact hv
    · exact LinearMap.range_eq_top.mp htop
  · intro k
    have h1 : (∑ j : Fin (k + 1), (j.val : ℤ)) * 2 = (k : ℤ) * (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℤ))]
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        push_cast; ring
    have hsum : (∑ j : Fin (k + 1), ((k : ℤ) - 2 * (j.val : ℤ))) =
        ((k + 1 : ℕ) : ℤ) * (k : ℤ) - (∑ j : Fin (k + 1), (j.val : ℤ)) * 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, mul_comm 2]
    rw [hsum, h1]
    push_cast; ring
