import OMAStatements.S_mo_510950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ _ K' K hle
    have hmul : (K'.subgroupOf K).index * K.index = K'.index :=
      Subgroup.relIndex_mul_index hle
    refine ⟨hmul, fun M hM hne ↦ ?_⟩
    have hrel_ne : (K'.subgroupOf K).index ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmul; exact hne hmul.symm
    have hrel_pos : 1 ≤ (K'.subgroupOf K).index := Nat.pos_of_ne_zero hrel_ne
    calc M ≤ K.index := hM
      _ = 1 * K.index := (one_mul _).symm
      _ ≤ (K'.subgroupOf K).index * K.index := Nat.mul_le_mul_right _ hrel_pos
      _ = K'.index := hmul
  · intro X Y x₀ y₀ π 𝒞 hrig hX A hA f a
    exact hrig A hA f (fun a' ↦ hX A hA (fun x ↦ π (f x)) a') a
  · intro A Y X _ _ _ π hinj f h1
    ext a
    apply hinj
    have := congrArg (fun φ : A →* X ↦ φ a) h1
    simpa using this
