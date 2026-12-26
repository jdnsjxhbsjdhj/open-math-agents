import Mathlib

/-!
# How equations give obstruction theories, and why a functor does not determine its obstruction theory

Source: https://mathoverflow.net/questions/347169
Credit: @Kay0k1

The post asks how a deformation and obstruction theory in the sense of Artin is used to extend a functor from commutative rings to
derived rings, as needed for the theorem of Lurie.  main treats the local model of this passage, a zero locus of equations.

Let P be a formally smooth algebra over Λ, for example a polynomial ring, and let f_i be a family of elements of P.  The functor F maps
a Λ-algebra B to the set of homomorphisms P → B which map each f_i to 0.  It is represented by P/(f).  The family f also defines the
derived zero locus, which is an extension of F to derived rings.  Its cotangent complex is the complex of the f_i, in degree 1,
and the differentials of P.  For a square-zero ideal J of a Λ-algebra A and a point φ of F(A/J), the tangent cohomology of the
derived zero locus in degree 1 is the group Obs of families (v_i) in J modulo the families (D f_i) for derivations D from P to J.
1. There is a unique class o in Obs which is given by the values ψ(f_i) for each lift ψ : P → A of φ.  Such lifts exist.  The class
   vanishes if and only if φ lifts to a point of F(A).  So f defines an obstruction theory for F.
2. The lifts of φ in F(A) are permuted simply transitively by the derivations D from P to J along φ with D f_i = 0.
3. If zeros are added to the family f, the functor F is the same, but the group Obs changes to the product of Obs and a power of J.
   So the obstruction theory is not determined by F.  It is the additional datum of a derived extension of F.
-/

namespace OMA.S_mo_347169

variable {Λ P A ι : Type} [CommRing Λ] [CommRing P] [Algebra Λ P] [CommRing A] [Algebra Λ A]

/-- D is a derivation from P to the ideal J, where P acts on J through φ : P → A/J. -/
def IsDer (J : Ideal A) (φ : P →ₐ[Λ] A ⧸ J) (D : P →ₗ[Λ] A) : Prop :=
  (∀ p, D p ∈ J) ∧ ∀ (p q : P) (a b : A), Ideal.Quotient.mk J a = φ p → Ideal.Quotient.mk J b = φ q →
    D (p * q) = a * D q + b * D p

/-- The values of derivations on the equations. -/
def boundary (f : ι → P) (J : Ideal A) (φ : P →ₐ[Λ] A ⧸ J) : AddSubgroup (ι → J) where
  carrier := {v | ∃ D : P →ₗ[Λ] A, IsDer J φ D ∧ ∀ i, (v i : A) = D (f i)}
  zero_mem' := ⟨0, ⟨fun _ => J.zero_mem, fun _ _ _ _ _ _ => by simp⟩, fun _ => rfl⟩
  add_mem' := by
    rintro v w ⟨D, hD, hv⟩ ⟨E, hE, hw⟩
    refine ⟨D + E, ⟨fun p => J.add_mem (hD.1 p) (hE.1 p), fun p q a b ha hb => ?_⟩, fun i => ?_⟩
    · rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hD.2 p q a b ha hb, hE.2 p q a b ha hb]
      ring
    · rw [LinearMap.add_apply, ← hv, ← hw]
      rfl
  neg_mem' := by
    rintro v ⟨D, hD, hv⟩
    refine ⟨-D, ⟨fun p => J.neg_mem (hD.1 p), fun p q a b ha hb => ?_⟩, fun i => ?_⟩
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, hD.2 p q a b ha hb]
      ring
    · rw [LinearMap.neg_apply, ← hv]
      rfl

/-- The obstruction group of the family of equations f at the point φ. -/
abbrev Obs (f : ι → P) (J : Ideal A) (φ : P →ₐ[Λ] A ⧸ J) : Type := (ι → J) ⧸ boundary f J φ

/-- The points of the zero locus of f. -/
def Points (f : ι → P) (B : Type) [CommRing B] [Algebra Λ B] : Set (P →ₐ[Λ] B) := {ψ | ∀ i, ψ (f i) = 0}

/-- ψ is a lift of φ. -/
def Lifts (J : Ideal A) (φ : P →ₐ[Λ] A ⧸ J) (ψ : P →ₐ[Λ] A) : Prop := ∀ p, Ideal.Quotient.mk J (ψ p) = φ p

theorem main :
    ∀ (Λ P A ι : Type) [CommRing Λ] [CommRing P] [Algebra Λ P] [Algebra.FormallySmooth Λ P] [CommRing A] [Algebra Λ A]
      (f : ι → P) (J : Ideal A), J ^ 2 = ⊥ → ∀ φ ∈ Points f (A ⧸ J),
      ((∃ ψ, Lifts J φ ψ) ∧ ∃! o : Obs f J φ,
        (∀ ψ, Lifts J φ ψ → ∀ v : ι → J, (∀ i, (v i : A) = ψ (f i)) → o = QuotientAddGroup.mk v) ∧
        (o = 0 ↔ ∃ ψ ∈ Points f A, Lifts J φ ψ)) ∧
      (∀ ψ ∈ Points f A, Lifts J φ ψ → ∀ g : P → A,
        (∃ ψ' ∈ Points f A, Lifts J φ ψ' ∧ ∀ p, ψ' p = ψ p + g p) ↔
          ∃ D : P →ₗ[Λ] A, IsDer J φ D ∧ (∀ i, D (f i) = 0) ∧ ∀ p, g p = D p) ∧
      (∀ κ : Type, (∀ (B : Type) [CommRing B] [Algebra Λ B],
          Points (Λ := Λ) (Sum.elim f (fun _ : κ => 0)) B = Points f B) ∧
        ∃ e : Obs (Sum.elim f (fun _ : κ => 0)) J φ ≃+ Obs f J φ × (κ → J),
          ∀ (v : ι → J) (w : κ → J), e (QuotientAddGroup.mk (Sum.elim v w)) = (QuotientAddGroup.mk v, w)) := by
  sorry

end OMA.S_mo_347169
