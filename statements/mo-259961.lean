import Mathlib

/-!
# The limit over all covers of the moduli of rank two bundles

Source: https://mathoverflow.net/questions/259961

Let Omega be an algebraic closure of k(t). A bundle in the direct limit of the M_C over all finite covers C is a bundle on
some curve C with function field inside Omega, two of them being identified when their pullbacks to a common
cover agree. Equivalently it is a vector bundle on the limit of the curves C, the Zariski--Riemann space of
places of Omega over k. Such a bundle, trivialised at the generic point, is a family of cosets
g_P GL_r(O_P), one for each place P, which is locally constant, up to the left action of GL_r(Omega).
This is the definition used below; no stability condition is imposed, and closed points are considered, not the
geometry of the moduli problem.

What is proved, for every rank r > 0 (the post has r = 2):

* the group Pic of line bundles in the limit is uniquely divisible, i.e. a rational vector space;
* every rank r bundle in the limit is, in a unique way, the twist of a bundle with trivial determinant by a line bundle.
  So the limit of the GL_r-moduli is the product of the limit of the SL_r-moduli and of Pic.

Both fail on each single curve, where the determinant need not be an r-th power and r-torsion line bundles
give different twists.
-/

namespace OMA.S_mo_259961

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]

/-- Places of Omega over k: valuation subrings containing the image of k. -/
structure Place where
  /-- the local ring of the place -/
  ring : ValuationSubring Ω
  /-- it contains the constants -/
  contains : ∀ c : k, algebraMap k Ω c ∈ ring

/-- The Zariski topology on places: the sets where a given function is regular generate it. -/
instance : TopologicalSpace (Place k Ω) :=
  TopologicalSpace.generateFrom {U | ∃ f : Ω, U = {P | f ∈ P.ring}}

/-- A family of elements indexed by places is locally given by one element of X. -/
def LocallyGiven {X : Type} {Y : Place k Ω → Type} (q : ∀ P, X → Y P) (E : ∀ P, Y P) : Prop :=
  ∀ P₀, ∃ U : Set (Place k Ω), IsOpen U ∧ P₀ ∈ U ∧ ∃ x : X, ∀ P ∈ U, E P = q P x

/-- The group of units of Omega modulo the units of O_P: the possible local equations at P. -/
def LocalClass (P : Place k Ω) : Type := Ωˣ ⧸ P.ring.unitGroup

noncomputable instance (P : Place k Ω) : CommGroup (LocalClass k Ω P) :=
  inferInstanceAs (CommGroup (Ωˣ ⧸ P.ring.unitGroup))

/-- The class of f at the place P. -/
noncomputable def LocalClass.of (P : Place k Ω) : Ωˣ →* LocalClass k Ω P :=
  QuotientGroup.mk' P.ring.unitGroup

/-- Cartier divisors on the limit curve: locally constant families of local equations. -/
noncomputable def Cartier : Subgroup (∀ P : Place k Ω, LocalClass k Ω P) where
  carrier := {D | LocallyGiven k Ω (fun P f => LocalClass.of k Ω P f) D}
  one_mem' := fun _ => ⟨Set.univ, isOpen_univ, trivial, 1, fun _ _ => (map_one _).symm⟩
  mul_mem' := by
    intro a b ha hb P₀
    obtain ⟨U, hU, h1, f, hf⟩ := ha P₀
    obtain ⟨V, hV, h2, g, hg⟩ := hb P₀
    exact ⟨U ∩ V, hU.inter hV, ⟨h1, h2⟩, f * g, fun P hP => by
      rw [Pi.mul_apply, hf P hP.1, hg P hP.2]; exact (map_mul _ _ _).symm⟩
  inv_mem' := by
    intro a ha P₀
    obtain ⟨U, hU, h1, f, hf⟩ := ha P₀
    exact ⟨U, hU, h1, f⁻¹, fun P hP => by rw [Pi.inv_apply, hf P hP]; exact (map_inv _ _).symm⟩

/-- The divisor of a rational function. -/
noncomputable def principal : Ωˣ →* Cartier k Ω where
  toFun f := ⟨fun P => LocalClass.of k Ω P f, fun _ => ⟨Set.univ, isOpen_univ, trivial, f, fun _ _ => rfl⟩⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

/-- The group of isomorphism classes of line bundles in the limit. -/
def Pic : Type := Cartier k Ω ⧸ (principal k Ω).range

noncomputable instance : CommGroup (Pic k Ω) :=
  inferInstanceAs (CommGroup (Cartier k Ω ⧸ (principal k Ω).range))

/-- The isomorphism class of the line bundle of a Cartier divisor. -/
noncomputable def Pic.of : Cartier k Ω →* Pic k Ω := QuotientGroup.mk' (principal k Ω).range

/-- The matrices of GL_r(Omega) which come from GL_r(O_P). -/
def integralGL (r : ℕ) (P : Place k Ω) : Subgroup (GL (Fin r) Ω) :=
  (Matrix.GeneralLinearGroup.map (n := Fin r) P.ring.subtype).range

/-- Rank r bundles in the limit, with a trivialisation at the generic point. -/
def FramedBundle (r : ℕ) : Type :=
  {E : ∀ P : Place k Ω, GL (Fin r) Ω ⧸ integralGL k Ω r P //
    LocallyGiven k Ω (fun P (g : GL (Fin r) Ω) => (g : GL (Fin r) Ω ⧸ integralGL k Ω r P)) E}

/-- Two framed bundles are isomorphic when they differ by a change of generic trivialisation. -/
def bundleSetoid (r : ℕ) : Setoid (FramedBundle k Ω r) where
  r E E' := ∃ γ : GL (Fin r) Ω, ∀ P, E'.1 P = γ • E.1 P
  iseqv := ⟨fun E => ⟨1, fun P => (one_smul _ _).symm⟩,
    fun ⟨γ, h⟩ => ⟨γ⁻¹, fun P => by rw [h P, inv_smul_smul]⟩,
    fun ⟨γ, h⟩ ⟨δ, h'⟩ => ⟨δ * γ, fun P => by rw [h' P, h P, mul_smul]⟩⟩

/-- Isomorphism classes of rank r bundles in the limit. -/
def Moduli (r : ℕ) : Type := Quotient (bundleSetoid k Ω r)

/-- L is the class of the determinant of E: E is locally given by matrices g with L locally given by det g. -/
def IsDet {r : ℕ} (E : Moduli k Ω r) (L : Pic k Ω) : Prop :=
  ∃ (E' : FramedBundle k Ω r) (D : Cartier k Ω), Quotient.mk (bundleSetoid k Ω r) E' = E ∧
    Pic.of k Ω D = L ∧ ∀ P, ∃ g : GL (Fin r) Ω, E'.1 P = g ∧ D.1 P = LocalClass.of k Ω P (Matrix.GeneralLinearGroup.det g)

/-- E is the twist of E0 by L: locally E0 is given by g, L by f, and E by the matrix f g. -/
def IsTwist {r : ℕ} (E₀ : Moduli k Ω r) (L : Pic k Ω) (E : Moduli k Ω r) : Prop :=
  ∃ (E₀' : FramedBundle k Ω r) (D : Cartier k Ω) (E' : FramedBundle k Ω r),
    Quotient.mk (bundleSetoid k Ω r) E₀' = E₀ ∧ Pic.of k Ω D = L ∧
    Quotient.mk (bundleSetoid k Ω r) E' = E ∧
    ∀ P, ∃ (g : GL (Fin r) Ω) (f : Ωˣ), E₀'.1 P = g ∧ D.1 P = LocalClass.of k Ω P f ∧
      E'.1 P = (Matrix.GeneralLinearGroup.scalar (Fin r) f * g : GL (Fin r) Ω)

theorem main :
    ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (r : ℕ) (_ : 0 < r),
      (∀ n : ℕ, n ≠ 0 → Function.Bijective fun L : Pic k Ω => L ^ n) ∧
      (∀ E : Moduli k Ω r, ∃! L : Pic k Ω, IsDet k Ω E L) ∧
      (∀ (E₀ : Moduli k Ω r) (L : Pic k Ω), ∃! E, IsTwist k Ω E₀ L E) ∧
      (∀ (E₀ E : Moduli k Ω r) (L M : Pic k Ω), IsDet k Ω E₀ M → IsTwist k Ω E₀ L E →
        IsDet k Ω E (L ^ r * M)) ∧
      (∀ E : Moduli k Ω r, ∃! p : Moduli k Ω r × Pic k Ω, IsDet k Ω p.1 1 ∧ IsTwist k Ω p.1 p.2 E) := by
  sorry

end OMA.S_mo_259961
