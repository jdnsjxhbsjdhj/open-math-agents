import OMAStatements.S_mo_397987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397987.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β p
    constructor
    · intro hinj b x y hx hy; exact hinj (hx.trans hy.symm)
    · intro h x y hxy; exact h (p y) x y hxy rfl
  · intro K V W _ _ _ _ _ L b ⟨x₀, hx₀⟩
    refine ⟨{
      toFun := fun ⟨v, hv⟩ ↦ ⟨x₀ + v, by rw [map_add, hx₀, hv, add_zero]⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by change L (x - x₀) = 0; rw [map_sub, hx, hx₀, sub_self]⟩
      left_inv := fun ⟨v, _⟩ ↦ by apply Subtype.ext; simp
      right_inv := fun ⟨x, _⟩ ↦ by apply Subtype.ext; simp }⟩
  · dsimp only
    let e0 : ℂ ≃ {p : ℂ × ℂ // (p.1, p.1 * p.2) = (0, 0)} :=
      { toFun := fun y ↦ ⟨(0, y), by simp⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
          apply Subtype.ext
          have hx : x = 0 := congrArg Prod.fst h
          subst hx; rfl }
    have hinf : Infinite {p : ℂ × ℂ // (p.1, p.1 * p.2) = (0, 0)} :=
      Infinite.of_injective e0 e0.injective
    let e1 : Unit ≃ {p : ℂ × ℂ // (p.1, p.1 * p.2) = (1, 0)} :=
      { toFun := fun _ ↦ ⟨(1, 0), by simp⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
          apply Subtype.ext
          have hx : x = 1 := congrArg Prod.fst h
          have hy : x * y = 0 := congrArg Prod.snd h
          subst hx; simp only [one_mul] at hy; subst hy; rfl }
    have hset_inf : ({p : ℂ × ℂ | (p.1, p.1 * p.2) = (0, 0)} : Set (ℂ × ℂ)).Infinite :=
      Set.infinite_coe_iff.mp hinf
    exact ⟨⟨e0⟩, hset_inf, by rw [← Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_unit]⟩
