import OMAStatements.S_mo_243693

open OMA.S_mo_243693
open FirstOrder FirstOrder.Language

namespace OMA.P243693

theorem mem_of_def {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] (j : M ↪ₑ[L] M)
    {α : Type} {s : Set (α → M)} (hs : (∅ : Set M).Definable L s) (x : α → M) :
    (⇑j ∘ x) ∈ s ↔ x ∈ s := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.1 hs
  exact j.map_formula φ x

theorem fixed_of_least {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] (j : M ↪ₑ[L] M)
    (D : Set M) (R : Set (M × M))
    (hD : (∅ : Set M).Definable₁ L D) (hR : (∅ : Set M).Definable₂ L R)
    (htri : ∀ x ∈ D, ∀ y ∈ D, (x, y) ∈ R ∨ x = y ∨ (y, x) ∈ R)
    (a : M) (ha : a ∈ D) (hmin : ∀ y ∈ D, (y, a) ∉ R) : j a = a := by
  have hD' : (∅ : Set M).Definable L {x : Fin 1 → M | x 0 ∈ D} := hD
  have hR' : (∅ : Set M).Definable L {x : Fin 2 → M | (x 0, x 1) ∈ R} := hR
  have hB : (∅ : Set M).Definable L {v : Fin 2 → M | v 0 ∈ D ∧ (v 0, v 1) ∈ R} := by
    have h1 := (hD'.preimage_comp (fun _ : Fin 1 => (0 : Fin 2))).inter hR'
    have e : {v : Fin 2 → M | v 0 ∈ D ∧ (v 0, v 1) ∈ R} =
        ((fun g : Fin 2 → M => g ∘ fun _ : Fin 1 => (0 : Fin 2)) ⁻¹' {x : Fin 1 → M | x 0 ∈ D}) ∩
          {x : Fin 2 → M | (x 0, x 1) ∈ R} := by
      ext v
      exact Iff.rfl
    rw [e]
    exact h1
  have hP : (∅ : Set M).Definable L {x : Fin 1 → M | ∃ y ∈ D, (y, x 0) ∈ R} := by
    have h1 := hB.image_comp (fun _ : Fin 1 => (1 : Fin 2))
    have e : {x : Fin 1 → M | ∃ y ∈ D, (y, x 0) ∈ R} =
        (fun g : Fin 2 → M => g ∘ fun _ : Fin 1 => (1 : Fin 2)) ''
          {v : Fin 2 → M | v 0 ∈ D ∧ (v 0, v 1) ∈ R} := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        refine ⟨![y, x 0], ?_, ?_⟩
        · show (![y, x 0] : Fin 2 → M) 0 ∈ D ∧
            ((![y, x 0] : Fin 2 → M) 0, (![y, x 0] : Fin 2 → M) 1) ∈ R
          exact ⟨by simpa using hy, by simpa using hyx⟩
        · funext i
          rw [Subsingleton.elim i 0]
          simp
      · rintro ⟨v, hv, rfl⟩
        have hv' : v 0 ∈ D ∧ (v 0, v 1) ∈ R := hv
        exact ⟨v 0, hv'.1, hv'.2⟩
    rw [e]
    exact h1
  have hS : (∅ : Set M).Definable L {x : Fin 1 → M | x 0 ∈ D ∧ ¬ ∃ y ∈ D, (y, x 0) ∈ R} := by
    have h1 := hD'.inter hP.compl
    have e : {x : Fin 1 → M | x 0 ∈ D ∧ ¬ ∃ y ∈ D, (y, x 0) ∈ R} =
        {x : Fin 1 → M | x 0 ∈ D} ∩ {x : Fin 1 → M | ∃ y ∈ D, (y, x 0) ∈ R}ᶜ := by
      ext x
      exact Iff.rfl
    rw [e]
    exact h1
  have h0 : (fun _ : Fin 1 => a) ∈ {x : Fin 1 → M | x 0 ∈ D ∧ ¬ ∃ y ∈ D, (y, x 0) ∈ R} := by
    show a ∈ D ∧ ¬ ∃ y ∈ D, (y, a) ∈ R
    exact ⟨ha, fun ⟨y, hy, hya⟩ => hmin y hy hya⟩
  have h1 := (mem_of_def j hS (fun _ : Fin 1 => a)).2 h0
  have h2 : j a ∈ D ∧ ¬ ∃ y ∈ D, (y, j a) ∈ R := h1
  rcases htri a ha (j a) h2.1 with h | h | h
  · exact absurd ⟨a, ha, h⟩ h2.2
  · exact h.symm
  · exact absurd h (hmin _ h2.1)

theorem no_least_moved {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] (j : M ↪ₑ[L] M)
    (D : Set M) (R : Set (M × M))
    (hD : (∅ : Set M).Definable₁ L D) (hR : (∅ : Set M).Definable₂ L R)
    (hj : (∅ : Set M).Definable₂ L {p : M × M | j p.1 = p.2})
    (htri : ∀ x ∈ D, ∀ y ∈ D, (x, y) ∈ R ∨ x = y ∨ (y, x) ∈ R) :
    ¬ ∃ a ∈ D, j a ≠ a ∧ ∀ y ∈ D, j y ≠ y → (y, a) ∉ R := by
  rintro ⟨a, ha, hja, hmin⟩
  have hD' : (∅ : Set M).Definable L {x : Fin 1 → M | x 0 ∈ D} := hD
  have hj' : (∅ : Set M).Definable L {x : Fin 2 → M | (x 0, x 1) ∈ {p : M × M | j p.1 = p.2}} := hj
  have hE : (∅ : Set M).Definable₁ L {x : M | x ∈ D ∧ j x ≠ x} := by
    show (∅ : Set M).Definable L {x : Fin 1 → M | x 0 ∈ {x : M | x ∈ D ∧ j x ≠ x}}
    have h1 := hD'.inter (hj'.preimage_comp (fun _ : Fin 2 => (0 : Fin 1))).compl
    have e : {x : Fin 1 → M | x 0 ∈ {x : M | x ∈ D ∧ j x ≠ x}} =
        {x : Fin 1 → M | x 0 ∈ D} ∩
          ((fun g : Fin 1 → M => g ∘ fun _ : Fin 2 => (0 : Fin 1)) ⁻¹'
            {x : Fin 2 → M | (x 0, x 1) ∈ {p : M × M | j p.1 = p.2}})ᶜ := by
      ext x
      exact Iff.rfl
    rw [e]
    exact h1
  exact hja (fixed_of_least j {x : M | x ∈ D ∧ j x ≠ x} R hE hR
    (fun x hx y hy => htri x hx.1 y hy.1) a ⟨ha, hja⟩ (fun y hy => hmin y hy.1 hy.2))

end OMA.P243693

theorem OMA.solution : type_of% @OMA.S_mo_243693.main := by
  refine ⟨?_, ?_⟩
  · intro L M _ j D R hD hR htri a ha hmin
    exact OMA.P243693.fixed_of_least j D R hD hR htri a ha hmin
  · intro L M _ j D R hD hR hj htri
    exact OMA.P243693.no_least_moved j D R hD hR hj htri
