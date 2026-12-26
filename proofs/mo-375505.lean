import OMAStatements.S_mo_375505
import Mathlib

open CategoryTheory Simplicial OMA.S_mo_375505

namespace OMA_Helpers

theorem transport {G A : Type} [Group G] [Group A] {E : SSet.{0}} [∀ n, MulAction G (E.obj n)]
    (hd : ∀ (i : Fin 2) (g : G) (x : E _⦋1⦌), E.δ i (g • x) = g • E.δ i x)
    (h1 : ∀ x y : E _⦋0⦌, ∃ e : E _⦋1⦌, E.δ 1 e = x ∧ E.δ 0 e = y)
    (h2 : ∀ p q r : E _⦋1⦌, E.δ 1 p = E.δ 1 r → E.δ 0 p = E.δ 1 q → E.δ 0 q = E.δ 0 r →
        ∃ t : E _⦋2⦌, E.δ 2 t = p ∧ E.δ 0 t = q ∧ E.δ 1 t = r)
    (c : MulAction.orbitRel.Quotient G (E _⦋1⦌) → A) (hc : Cocycle G A E c) :
    ∃ C : E _⦋0⦌ → E _⦋0⦌ → A,
      (∀ e : E _⦋1⦌, c (Quotient.mk _ e) = C (E.δ 1 e) (E.δ 0 e)) ∧
      (∀ x y z, C x z = C x y * C y z) ∧ (∀ (g : G) x y, C (g • x) (g • y) = C x y) := by
  have tri : ∀ p q r : E _⦋1⦌, E.δ 1 p = E.δ 1 r → E.δ 0 p = E.δ 1 q → E.δ 0 q = E.δ 0 r →
      c (Quotient.mk _ r) = c (Quotient.mk _ p) * c (Quotient.mk _ q) := by
    intro p q r a b d
    obtain ⟨t, rfl, rfl, rfl⟩ := h2 p q r a b d
    exact hc t
  have loop : ∀ l : E _⦋1⦌, E.δ 1 l = E.δ 0 l → c (Quotient.mk _ l) = 1 := by
    intro l hl
    have := tri l l l rfl hl.symm rfl
    exact left_eq_mul.mp this
  have uniq : ∀ e e' : E _⦋1⦌, E.δ 1 e = E.δ 1 e' → E.δ 0 e = E.δ 0 e' →
      c (Quotient.mk _ e) = c (Quotient.mk _ e') := by
    intro e e' a b
    obtain ⟨l, hl1, hl0⟩ := h1 (E.δ 0 e) (E.δ 0 e)
    have := tri e l e' a hl1.symm (hl0.trans b)
    rw [this, loop l (hl1.trans hl0.symm), mul_one]
  choose p p1 p0 using h1
  refine ⟨fun x y => c (Quotient.mk _ (p x y)), ?_, ?_, ?_⟩
  · intro e
    exact uniq _ _ (p1 _ _).symm (p0 _ _).symm
  · intro x y z
    exact tri _ _ _ (by rw [p1, p1]) (by rw [p1, p0]) (by rw [p0, p0])
  · intro g x y
    have h : (Quotient.mk _ (g • p x y) : MulAction.orbitRel.Quotient G (E _⦋1⦌)) =
        Quotient.mk _ (p x y) := Quotient.sound ⟨g, rfl⟩
    show c _ = c _
    rw [← h]
    exact uniq _ _ (by rw [hd, p1, p1]) (by rw [hd, p0, p0])

theorem frame {G X : Type} [Group G] [MulAction G X] (hf : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ∃ γ : X → G, ∀ (g : G) x, γ (g • x) = g * γ x := by
  have h : ∀ x : X, ∃ g : G, g • (Quotient.mk (MulAction.orbitRel G X) x).out = x := by
    intro x
    have := Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) x))
    exact (MulAction.orbitRel G X).symm this
  choose γ hγ using h
  refine ⟨γ, fun g x => ?_⟩
  have h : (Quotient.mk (MulAction.orbitRel G X) (g • x)) = Quotient.mk _ x :=
    Quotient.sound ⟨g, rfl⟩
  have a := hγ (g • x)
  rw [h] at a
  have b := hγ x
  have : ((g * γ x)⁻¹ * γ (g • x)) • (Quotient.mk (MulAction.orbitRel G X) x).out =
      (Quotient.mk (MulAction.orbitRel G X) x).out := by
    rw [mul_smul, a, inv_smul_eq_iff, mul_smul, b]
  exact (inv_mul_eq_one.mp (hf _ _ this)).symm

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_375505.main := by
  intro G A _ _ E _ heq hfree h1 h2 x₀
  have hd : ∀ (i : Fin 2) (g : G) (x : E _⦋1⦌), E.δ i (g • x) = g • E.δ i x :=
    fun i g x => heq _ g x
  choose C hC hm hi using fun c : {c // Cocycle G A E c} => transport hd h1 h2 c.1 c.2
  refine ⟨fun c => MonoidHom.mk' (fun g => C c x₀ (g • x₀)) ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [hm c x₀ (g • x₀), mul_smul, hi]
  · intro c g e a b
    show C c x₀ (g • x₀) = _
    rw [hC, a, b]
  · intro φ
    obtain ⟨γ, hγ⟩ := frame (G := G) (X := E _⦋0⦌) hfree
    let f : E _⦋1⦌ → A := fun e =>
      φ (γ x₀ * (γ (E.δ 1 e))⁻¹ * γ (E.δ 0 e) * (γ x₀)⁻¹)
    have hf : ∀ a b : E _⦋1⦌, (MulAction.orbitRel G (E _⦋1⦌)) a b → f a = f b := by
      rintro a b ⟨g, rfl⟩
      simp only [f, hd, hγ]
      congr 1
      group
    let c : {c // Cocycle G A E c} := ⟨Quotient.lift f hf, by
      intro t
      show f _ = f _ * f _
      have e1 : E.δ 1 (E.δ 1 t) = E.δ 1 (E.δ 2 t) :=
        (ConcreteCategory.congr_hom (E.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) t).symm
      have e2 : E.δ 0 (E.δ 2 t) = E.δ 1 (E.δ 0 t) :=
        ConcreteCategory.congr_hom (E.δ_comp_δ (n := 0) (i := 0) (j := 1) (by simp)) t
      have e3 : E.δ 0 (E.δ 1 t) = E.δ 0 (E.δ 0 t) :=
        ConcreteCategory.congr_hom (E.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) t
      simp only [f, e1, e2, e3, ← map_mul]
      congr 1
      group⟩
    refine ⟨c, ?_⟩
    ext g
    show C c x₀ (g • x₀) = φ g
    obtain ⟨e, a, b⟩ := h1 x₀ (g • x₀)
    have key := hC c e
    rw [a, b] at key
    rw [← key]
    show φ _ = φ g
    rw [a, b, hγ]
    congr 1
    group
  · intro c c'
    show _ ↔ ∃ a : A, ∀ g : G, C c' x₀ (g • x₀) = a⁻¹ * C c x₀ (g • x₀) * a
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h (Quotient.mk _ x₀), fun g => ?_⟩
      obtain ⟨e, a, b⟩ := h1 x₀ (g • x₀)
      have := hh e
      have q : (Quotient.mk _ (g • x₀) : MulAction.orbitRel.Quotient G (E _⦋0⦌)) =
        Quotient.mk _ x₀ := Quotient.sound ⟨g, rfl⟩
      rw [hC, hC, a, b, q] at this
      exact this
    · rintro ⟨a, ha⟩
      refine ⟨Quotient.lift (fun x => (C c x₀ x)⁻¹ * a * C c' x₀ x) ?_, ?_⟩
      · rintro _ x ⟨g, rfl⟩
        show (C c x₀ (g • x))⁻¹ * a * C c' x₀ (g • x) = _
        rw [hm c x₀ (g • x₀), hm c' x₀ (g • x₀), hi, hi, ha]
        group
      · intro e
        show _ = ((C c x₀ (E.δ 1 e))⁻¹ * a * C c' x₀ (E.δ 1 e))⁻¹ * _ *
          ((C c x₀ (E.δ 0 e))⁻¹ * a * C c' x₀ (E.δ 0 e))
        rw [hC, hC, hm c x₀ (E.δ 1 e) (E.δ 0 e), hm c' x₀ (E.δ 1 e) (E.δ 0 e)]
        group
