import OMAStatements.S_mo_141591

open OMA.S_mo_141591

private theorem bd {G A : Type} [Group G] [CommGroup A] (η : G → G → A) :
    SatisfiesPentagon (coboundary3 η) := by
  intro a b c d
  apply Additive.ofMul.injective
  simp only [coboundary3, mul_assoc, ofMul_mul, ofMul_inv]
  abel

private abbrev Z := Multiplicative (ZMod 2)
private def g : Z := Multiplicative.ofAdd 1
private theorem zcases (a : Z) : a = 1 ∨ a = g := by decide +revert
private theorem gg : g * g = 1 := by decide
private theorem gne : g ≠ 1 := by decide

private theorem zclass (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    (∀ ω : Z → Z → Z → kˣ, (SatisfiesPentagon ω ∧ IsNormalized3 ω) ↔
      (ω = fun _ _ _ => 1) ∨ ω = z2Anom k) ∧
      (¬ ∃ η : Z → Z → kˣ, z2Anom k = coboundary3 η) := by
  have z1g : (1 : Z).toAdd ≠ 1 := by decide
  have zgg : g.toAdd = 1 := rfl
  have hn : IsNormalized3 (z2Anom k) := by
    refine ⟨fun b c => ?_, fun a c => ?_, fun a b => ?_⟩ <;>
      simp [z2Anom, z1g]
  constructor
  · intro ω
    constructor
    · rintro ⟨hp, h⟩
      have hh := hp g g g g
      rw [gg, h.2.1, h.1, h.2.2, mul_one] at hh
      have hh' := congrArg (fun x : kˣ => (x : k)) hh
      simp only [Units.val_mul, Units.val_one] at hh'
      have hf : ((ω g g g : kˣ) : k) = 1 ∨ ((ω g g g : kˣ) : k) = -1 := by
        have hz : ((ω g g g : kˣ) - 1 : k) * (((ω g g g : kˣ) : k) + 1) = 0 := by
          linear_combination hh'
        rcases mul_eq_zero.mp hz with hz | hz
        · exact Or.inl (sub_eq_zero.mp hz)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hz)
      rcases hf with hf | hf
      · left
        have he : ω g g g = 1 := Units.ext hf
        funext a b c
        rcases zcases a with rfl | rfl <;> rcases zcases b with rfl | rfl <;>
          rcases zcases c with rfl | rfl <;> simp [h.1, h.2.1, h.2.2, he]
      · right
        have he : ω g g g = -1 := Units.ext hf
        funext a b c
        rcases zcases a with rfl | rfl <;> rcases zcases b with rfl | rfl <;>
          rcases zcases c with rfl | rfl <;> simp [h.1, h.2.1, h.2.2, he, z2Anom, z1g, zgg]
    · rintro (rfl | rfl)
      · exact ⟨fun _ _ _ _ => by simp, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
      · refine ⟨?_, hn⟩
        intro a b c d
        rcases zcases a with rfl | rfl <;> rcases zcases b with rfl | rfl <;>
          rcases zcases c with rfl | rfl <;> rcases zcases d with rfl | rfl <;>
          simp [gg, z2Anom, z1g, zgg]
  · rintro ⟨η, he⟩
    have h₁ := congrFun (congrFun (congrFun he 1) g) g
    have h₂ := congrFun (congrFun (congrFun he g) g) 1
    have h₃ := congrFun (congrFun (congrFun he g) g) g
    simp [coboundary3, z2Anom, z1g, zgg, gg, mul_assoc] at h₁ h₂ h₃
    have he₁ : η 1 g = η 1 1 := (mul_inv_eq_one.mp h₁.symm).symm
    have he₂ : η g 1 = η 1 1 := mul_inv_eq_one.mp h₂.symm
    rw [he₁, he₂] at h₃
    have h₄ : (-1 : kˣ) = 1 := by simpa using h₃
    have hv := congrArg (fun x : kˣ => (x : k)) h₄
    simp at hv
    apply h2
    linear_combination -hv

private theorem pick {k G : Type} [Field k] [Fintype G] [DecidableEq G]
    (a : G) (P : G → Prop) [DecidablePred P] :
    (∑ x, if P x then (if a = x then (1 : k) else 0) else 0) =
      if P a then 1 else 0 := by
  calc
    _ = ∑ x, if a = x then (if P x then (1 : k) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : a = x <;> simp [h]
    _ = _ := by simp

private theorem hopfs (k G : Type) [Field k] [Group G] [Fintype G] [DecidableEq G] :
    IsHopfData (groupHopf k G) ∧ IsHopfData (dualGroupHopf k G) := by
  constructor
  · unfold IsHopfData
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> simp [groupHopf, ite_and, ite_mul, mul_ite, Finset.sum_ite_irrel, pick, mul_assoc]
    · simp_rw [show ∀ x : G, x = 1 ↔ 1 = x from fun _ => eq_comm, pick]
      simp
    · simp_rw [show ∀ x : G, x = 1 ↔ 1 = x from fun _ => eq_comm, pick]
      simp
    · split_ifs <;> grind
    · rename_i a b c d
      have hh (w x y z : G) :
          x * z = d ∧ w * y = c ∧ b = y ∧ b = z ∧ a = w ∧ a = x ↔
            b = z ∧ b = y ∧ a = x ∧ a = w ∧ a * b = c ∧ a * b = d := by grind
      simp only [← ite_and]
      simp [hh, ite_and, Finset.sum_ite_irrel]
      split_ifs <;> grind
    · split_ifs <;> grind
    · rename_i a d
      have hh (x y z : G) :
          z * y = d ∧ x⁻¹ = z ∧ a = x ∧ a = y ↔
            x⁻¹ = z ∧ a = y ∧ a = x ∧ (1 : G) = d := by
        constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> subst_vars <;> simp_all
      simp only [← ite_and, hh]
      simp [ite_and, Finset.sum_ite_irrel, eq_comm]
    · rename_i a d
      have hh (x y z : G) :
          x * z = d ∧ y⁻¹ = z ∧ a = x ∧ a = y ↔
            y⁻¹ = z ∧ a = y ∧ a = x ∧ (1 : G) = d := by
        constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> subst_vars <;> simp_all
      simp only [← ite_and, hh]
      simp [ite_and, Finset.sum_ite_irrel, eq_comm]
  · unfold IsHopfData
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> simp [dualGroupHopf, ite_and, ite_mul, mul_ite, Finset.sum_ite_irrel,
        mul_assoc, inv_eq_iff_eq_inv] <;> split_ifs <;> grind

theorem OMA.solution : type_of% @OMA.S_mo_141591.main := by
  refine ⟨?_, ?_, zclass, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G A _ _ η
    refine ⟨bd η, ?_⟩
    rintro ⟨h₁, h₂⟩
    exact ⟨fun b c => by simp [coboundary3, h₁], fun a c => by simp [coboundary3, h₁, h₂],
      fun a b => by simp [coboundary3, h₂]⟩
  · intro G A _ _ ω η h a b c d
    have he := congrArg₂ (· * ·) (h a b c d) (bd η a b c d)
    simpa only [mul_mul_mul_comm] using he
  · intro k _ G _ _ _
    obtain ⟨h₁, h₂⟩ := hopfs k G
    refine ⟨h₁, h₂, ?_, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    · intro a b c
      simp [dualGroupHopf, groupHopf, eq_comm]
    · intro a b
      have h : a⁻¹ = b ↔ b⁻¹ = a := by constructor <;> rintro rfl <;> simp
      simp [dualGroupHopf, groupHopf, h]
  · intros
    simp
  · decide
  · decide
  · decide
  · rw [Fintype.card_perm]
    decide
  · intro h
    have hn : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by decide
    exact hn (h _ _)
