import OMAStatements.S_mo_403116

-- Reduction mo-403116.R3 of Is there a finite group with nontrivial $H^2$ but vanishing $H^4$, $H^5$, and $H^6$?
-- Credit: @Ethant35
-- Author: Ethan

namespace OMA.R_mo_403116_R3

open CategoryTheory CategoryTheory.Limits

/-
A finite projective-resolution search for MathOverflow 403116.

Let A be the trivial one-dimensional module over F₂. A candidate consists
of just the seven terms C₀ through C₆, their boundary maps and an
augmentation. The remaining entries of C may be zero. Projectivity is
witnessed by retractions from finite free modules. The exactness tests
only ask for solutions to systems of linear equations over F₂.

There are no equivariant maps to A from terms 1, 4, 5 or 6 except zero.
A nonzero functional on term 2 killing the incoming boundary is therefore
a nonzero class. For the three higher vanishings, the whole cochain space
in that degree is already zero. In particular nothing has to be computed
in degree 7. The hypotheses separate the finite search and the general
extension of a partial projective resolution.
-/

/-- Finite data in the representation category, without cohomology groups. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    let A := Rep.trivial (ZMod 2) G (ZMod 2)
    ∃ (C : ChainComplex (Rep.{0} (ZMod 2) G) ℕ) (a : C.X 0 ⟶ A),
      (∀ i ≤ 6, ∃ r : ℕ, Nonempty (Retract (C.X i) (Rep.free (ZMod 2) G (Fin r)))) ∧
      Function.Surjective a.hom ∧ C.d 1 0 ≫ a = 0 ∧
      (∀ x : C.X 0, a.hom x = 0 → ∃ y, (C.d 1 0).hom y = x) ∧
      (∀ i < 5, ∀ x : C.X (i+1), (C.d (i+1) i).hom x = 0 →
        ∃ y, (C.d (i+2) (i+1)).hom y = x) ∧
      (∀ i : ℕ, i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6 → ∀ f : C.X i ⟶ A, f = 0) ∧
      ∃ f : C.X 2 ⟶ A, f ≠ 0 ∧ C.d 3 2 ≫ f = 0

/-- Extend a partial projective resolution by resolving the kernel at the
top. This is independent of the search for a particular finite group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    let A := Rep.trivial (ZMod 2) G (ZMod 2)
    ∀ (C : ChainComplex (Rep.{0} (ZMod 2) G) ℕ) (a : C.X 0 ⟶ A)
      (h : C.d 1 0 ≫ a = 0), Epi a → (ShortComplex.mk (C.d 1 0) a h).Exact →
      (∀ i ≤ 6, Projective (C.X i)) → (∀ i < 5, C.ExactAt (i+1)) →
      ∃ (P : ProjectiveResolution A) (e : ∀ i, P.complex.X i ⟶ C.X i),
        (∀ i ≤ 6, IsIso (e i)) ∧
        ∀ i < 6, P.complex.d (i+1) i ≫ e i = e (i+1) ≫ C.d (i+1) i

section Criteria

variable {G : Type} [Group G]

theorem exact_module {X Y Z : Rep.{0} (ZMod 2) G}
    (u : X ⟶ Y) (v : Y ⟶ Z) (h : u ≫ v = 0)
    (hfill : ∀ y : Y, v.hom y = 0 → ∃ x, u.hom x = y) :
    (ShortComplex.mk u v h).Exact := by
  let F := forget₂ (Rep.{0} (ZMod 2) G) (ModuleCat (ZMod 2))
  apply (ShortComplex.exact_map_iff_of_faithful _ F).mp
  rw [ShortComplex.moduleCat_exact_iff]
  exact hfill

theorem missing_quotient
    (P : ProjectiveResolution (Rep.trivial (ZMod 2) G (ZMod 2))) (i : ℕ)
    (h : ∀ f : P.complex.X i ⟶ Rep.trivial (ZMod 2) G (ZMod 2), f = 0) :
    Subsingleton (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) i) := by
  let A := Rep.trivial (ZMod 2) G (ZMod 2)
  let D := P.complex.linearYonedaObj (ZMod 2) A
  have hx : IsZero (D.X i) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun x y => (h x).trans (h y).symm⟩
  have hex : D.ExactAt i := HomologicalComplex.ExactAt.of_isZero hx
  exact ModuleCat.isZero_iff_subsingleton.mp
    (hex.isZero_homology.of_iso (groupCohomologyIso A i P))

theorem second_nonzero
    (P : ProjectiveResolution (Rep.trivial (ZMod 2) G (ZMod 2)))
    (h : ∀ f : P.complex.X 1 ⟶ Rep.trivial (ZMod 2) G (ZMod 2), f = 0)
    (f : P.complex.X 2 ⟶ Rep.trivial (ZMod 2) G (ZMod 2))
    (hne : f ≠ 0) (hker : P.complex.d 3 2 ≫ f = 0) :
    Nontrivial (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 2) := by
  let A := Rep.trivial (ZMod 2) G (ZMod 2)
  let D := P.complex.linearYonedaObj (ZMod 2) A
  rcases subsingleton_or_nontrivial (groupCohomology A 2) with hsub | hnon
  · have hz : IsZero (D.homology 2) :=
      (ModuleCat.isZero_iff_subsingleton.mpr hsub).of_iso (groupCohomologyIso A 2 P).symm
    have hEx := (D.exactAt_iff_isZero_homology 2).mpr hz
    rw [D.exactAt_iff' 1 2 3 (by simp) (by simp), ShortComplex.moduleCat_exact_iff] at hEx
    change ∀ x : P.complex.X 2 ⟶ A, P.complex.d 3 2 ≫ x = 0 →
      ∃ y : P.complex.X 1 ⟶ A, P.complex.d 2 1 ≫ y = x at hEx
    obtain ⟨y, hy⟩ := hEx f hker
    exact (hne (by rw [← hy, h y, comp_zero])).elim
  · exact hnon

end Criteria

theorem main : H1 → H2 → type_of% @OMA.S_mo_403116.main := by
  rintro ⟨G, g, fin, C, a, hret, onto, ha, h0, hex, missing, f, hf, hker⟩ extend
  let A := Rep.trivial (ZMod 2) G (ZMod 2)
  have hproj (i : ℕ) (hi : i ≤ 6) : Projective (C.X i) := by
    obtain ⟨r, ⟨e⟩⟩ := hret i hi
    exact e.projective
  have hC (i : ℕ) (hi : i < 5) : C.ExactAt (i+1) := by
    rw [C.exactAt_iff' (i+2) (i+1) i (by simp) (by simp)]
    exact exact_module _ _ (C.d_comp_d _ _ _) (hex i hi)
  obtain ⟨P, e, he, comm⟩ := extend G C a ha ((Rep.epi_iff_surjective a).mpr onto)
    (exact_module _ _ ha h0) hproj hC
  have no_map (i : ℕ) (hi : i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6)
      (u : P.complex.X i ⟶ A) : u = 0 := by
    have : IsIso (e i) := he i (by omega)
    have hu := missing i hi (inv (e i) ≫ u)
    simpa using congrArg (fun w => e i ≫ w) hu
  have hiso : IsIso (e 2) := he 2 (by decide)
  have hne : e 2 ≫ f ≠ 0 := by
    intro hz
    apply hf
    apply (cancel_epi (e 2)).mp
    rw [hz, comp_zero]
  have hc : P.complex.d 3 2 ≫ e 2 ≫ f = 0 := by
    rw [← Category.assoc, comm 2 (by decide), Category.assoc, hker, comp_zero]
  exact ⟨G, g, fin, second_nonzero P (no_map 1 (by decide)) (e 2 ≫ f) hne hc,
    missing_quotient P 4 (no_map 4 (by decide)),
    missing_quotient P 5 (no_map 5 (by decide)),
    missing_quotient P 6 (no_map 6 (by decide))⟩

end OMA.R_mo_403116_R3
