import OMAStatements.S_mo_287758
import Mathlib

namespace OMA.P_mo_287758

open OMA.S_mo_287758

lemma shift_pow (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (m : ℕ) (v : Fin ℓ → ℂ) (i : Fin ℓ) :
    ((cyclicShift ℓ hℓ) ^ m) v i = v ⟨(i.val + m) % ℓ, Nat.mod_lt _ hℓ⟩ := by
  induction m generalizing v with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ r ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    change v ⟨((i.val + r) % ℓ + 1) % ℓ, _⟩ = v ⟨(i.val + (r + 1)) % ℓ, _⟩
    congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

lemma shift_eq_smul_iff (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ζ : ℂ) (hζ : ζ ^ ℓ = 1) (w : Fin ℓ → ℂ) :
    cyclicShift ℓ hℓ w = ζ • w ↔ ∃ c : ℂ, w = c • charVec ℓ ζ := by
  constructor
  · intro hw
    have hstep : ∀ m : ℕ, w ⟨m % ℓ, Nat.mod_lt _ hℓ⟩ = ζ ^ m * w ⟨0, hℓ⟩ := fun m => by
      induction m with
      | zero => simp [Nat.mod_eq_of_lt hℓ]
      | succ r ih =>
        have hi := congrFun hw ⟨r % ℓ, Nat.mod_lt _ hℓ⟩
        change w ⟨(r % ℓ + 1) % ℓ, _⟩ = ζ * w ⟨r % ℓ, _⟩ at hi
        have hidx : w ⟨(r % ℓ + 1) % ℓ, Nat.mod_lt _ hℓ⟩ = w ⟨(r + 1) % ℓ, Nat.mod_lt _ hℓ⟩ :=
          congrArg w (Fin.ext (by dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]))
        rw [← hidx, hi, ih, pow_succ']; ring
    refine ⟨w ⟨0, hℓ⟩, ?_⟩
    funext i
    have h1 := hstep i.val
    have hidx : w ⟨i.val % ℓ, Nat.mod_lt _ hℓ⟩ = w i :=
      congrArg w (Fin.ext (Nat.mod_eq_of_lt i.2))
    rw [hidx] at h1
    simp [charVec, mul_comm, h1]
  · rintro ⟨c, rfl⟩
    funext i
    change c * ζ ^ ((i.val + 1) % ℓ) = ζ * (c * ζ ^ i.val)
    by_cases hlast : i.val + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlast, pow_succ']; ring
    · have heq : i.val + 1 = ℓ := by omega
      rw [heq, Nat.mod_self, pow_zero, mul_one]
      have : ζ * ζ ^ i.val = ζ ^ ℓ := by rw [← pow_succ', heq]
      rw [mul_left_comm, this, hζ, mul_one]

end OMA.P_mo_287758

open OMA.P_mo_287758 OMA.S_mo_287758 in
theorem OMA.solution : type_of% @OMA.S_mo_287758.main := by
  intro ℓ hℓ ζ v
  have hw4 : ∀ w : Fin ℓ → ℂ, w ∈ weight4Sub ℓ hℓ ↔ ∃ c : ℂ, w = fun _ => c := fun w => by
    change cyclicShift ℓ hℓ w - w = 0 ↔ _
    rw [sub_eq_zero]
    have h := shift_eq_smul_iff ℓ hℓ 1 (one_pow ℓ) w
    simp only [one_smul] at h
    rw [h]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, by funext j; simp [charVec]⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, by funext j; simp [charVec]⟩
  have hfin4 : Module.finrank ℂ (weight4Sub ℓ hℓ) = 1 := by
    let e : ℂ ≃ₗ[ℂ] weight4Sub ℓ hℓ :=
      { toFun := fun c => ⟨fun _ => c, (hw4 _).mpr ⟨c, rfl⟩⟩
        invFun := fun w => w.1 ⟨0, hℓ⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun w => by
          rcases (hw4 w.1).mp w.2 with ⟨c, hc⟩
          apply Subtype.ext; funext i; simp [hc] }
    rw [← e.finrank_eq, Module.finrank_self]
  have hinv2 : ∀ w ∈ weight2Sub ℓ, cyclicShift ℓ hℓ w ∈ weight2Sub ℓ := fun w hw => by
    let sh : Fin ℓ ≃ Fin ℓ :=
      { toFun := fun i => ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
        invFun := fun i => ⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ hℓ⟩
        left_inv := fun i => Fin.ext (by
          dsimp
          by_cases h : i.val + 1 < ℓ
          · rw [Nat.mod_eq_of_lt h]
            have : i.val + 1 + ℓ - 1 = i.val + ℓ := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have he : i.val + 1 = ℓ := by omega
            rw [he, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]; omega)
        right_inv := fun i => Fin.ext (by
          dsimp
          by_cases h : i.val = 0
          · simp only [h, zero_add]
            rw [Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ),
              show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
          · have : i.val + ℓ - 1 = (i.val - 1) + ℓ := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < ℓ),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.2]) }
    change ∑ i : Fin ℓ, w (sh i) = 0
    rw [Fintype.sum_equiv sh _ w fun _ => rfl]
    exact hw
  have hcompl : IsCompl (weight4Sub ℓ hℓ) (weight2Sub ℓ) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff_inf_le]
      intro w ⟨h4, h2⟩
      rcases (hw4 w).mp h4 with ⟨c, rfl⟩
      have hsum : ∑ _i : Fin ℓ, c = 0 := h2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
      have hc0 : c = 0 := (mul_eq_zero.mp hsum).resolve_left hℓc
      subst hc0; rfl
    · rw [codisjoint_iff_le_sup]
      intro w _
      let avg : ℂ := (∑ i : Fin ℓ, w i) / (ℓ : ℂ)
      have h4 : (fun _ : Fin ℓ => avg) ∈ weight4Sub ℓ hℓ := (hw4 _).mpr ⟨avg, rfl⟩
      have h2 : (w - fun _ : Fin ℓ => avg) ∈ weight2Sub ℓ := by
        change ∑ i : Fin ℓ, (w i - avg) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
        dsimp only [avg]; field_simp [hℓc]; ring
      have heq : w = (fun _ : Fin ℓ => avg) + (w - fun _ : Fin ℓ => avg) := by abel
      rw [heq]; exact Submodule.add_mem_sup h4 h2
  have hfin2 : Module.finrank ℂ (weight2Sub ℓ) = ℓ - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (weight4Sub ℓ hℓ) (weight2Sub ℓ)
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfin4,
      Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  refine ⟨⟨by ring, by ring⟩, ?_, hw4 v, hfin4, hinv2, hfin2, hcompl, ?_⟩
  · apply LinearMap.ext; intro w; funext i
    rw [shift_pow ℓ hℓ ℓ w i]
    change w ⟨(i.val + ℓ) % ℓ, _⟩ = w i
    congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · intro hζ
    refine ⟨(shift_eq_smul_iff ℓ hℓ ζ hζ (charVec ℓ ζ)).mpr ⟨1, by simp⟩, ?_, ?_,
      shift_eq_smul_iff ℓ hℓ ζ hζ⟩
    · intro h0
      have := congrFun h0 ⟨0, hℓ⟩
      simp [charVec] at this
    · intro hne1
      change ∑ j : Fin ℓ, ζ ^ j.val = 0
      rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ t), geom_sum_eq hne1 ℓ, hζ, sub_self, zero_div]
