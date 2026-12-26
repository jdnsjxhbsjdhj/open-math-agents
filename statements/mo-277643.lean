import Mathlib

/-!
# The Serre spectral sequence for a cohomology theory on spaces over the total space

Source: https://mathoverflow.net/questions/277643

The question: given a generalized cohomology theory `h` which is only defined on the category of spaces
equipped with a map to a fixed space (such as cohomology with coefficients in a local system on `E`), and a
fibration `F → E → B`, is there a spectral sequence `H^p(B; h^q(F)) ⇒ h^{p+q}(E)`?

`main` answers yes, for a Hurewicz fibration `π : E → |K|` over the realization of a finite simplicial
complex `K` and every cohomology theory on pairs of spaces over `E`. The theory satisfies the
Eilenberg-Steenrod axioms except the dimension axiom: functoriality, long exact sequences, excision and
homotopy invariance. The conclusions are:

1. the groups `h^q(E_σ)`, where `E_σ` is the part of `E` over the simplex `σ`, form a local coefficient
   system on `K`: all restrictions `h^q(E_σ) → h^q(E_τ)` are isomorphisms, and so are the restrictions
   `h^q(E_σ) → h^q(F_b)` to the fibres over the points `b` of `σ`;
2. there is a cohomological spectral sequence whose first page is the group of simplicial cochains with
   values in this system, whose second page is the simplicial cohomology `H^p(K; h^q(F))` with these
   local coefficients, and whose pages `E_r^{p,q}` for `r > |V|` are the graded pieces of the filtration of
   `h^{p+q}(E)` by the kernels of the restrictions to the parts of `E` over the skeleta; this filtration
   is finite and exhaustive.
-/

namespace OMA.S_mo_277643

open CategoryTheory

/-! ### Cohomology theories on spaces over `E` -/

section Theory

variable (E : Type) [TopologicalSpace E]

/-- A pair `(X, A)` of spaces over `E`. -/
structure PairOver where
  X : Type
  [top : TopologicalSpace X]
  A : Set X
  map : X → E
  cont : Continuous map

variable {E}

instance (P : PairOver E) : TopologicalSpace P.X := P.top

/-- A map of pairs over `E`. -/
structure PairOver.Hom (P Q : PairOver E) where
  toFun : P.X → Q.X
  cont : Continuous toFun
  mapsTo : ∀ x ∈ P.A, toFun x ∈ Q.A
  compat : ∀ x, Q.map (toFun x) = P.map x

/-- The identity of a pair. -/
def PairOver.Hom.id (P : PairOver E) : P.Hom P := ⟨fun x => x, continuous_id, fun _ h => h, fun _ => rfl⟩

/-- The composition of maps of pairs. -/
def PairOver.Hom.comp {P Q R : PairOver E} (g : Q.Hom R) (f : P.Hom Q) : P.Hom R :=
  ⟨fun x => g.toFun (f.toFun x), g.cont.comp f.cont, fun x h => g.mapsTo _ (f.mapsTo x h),
    fun x => (g.compat _).trans (f.compat x)⟩

/-- For a pair `(X, A)` and `B ⊆ X`, the pair `(A, A ∩ B)`. -/
def PairOver.sub (P : PairOver E) (B : Set P.X) : PairOver E where
  X := P.A
  A := {x | x.1 ∈ B}
  map x := P.map x.1
  cont := P.cont.comp continuous_subtype_val

/-- For a pair `(X, A)` and `B ⊆ X`, the pair `(X, B)`. -/
def PairOver.withSub (P : PairOver E) (B : Set P.X) : PairOver E where
  X := P.X
  A := B
  map := P.map
  cont := P.cont

/-- For `B ⊆ A`, the inclusion of `(X, B)` in `(X, A)`. -/
def PairOver.toPair (P : PairOver E) (B : Set P.X) (h : B ⊆ P.A) : (P.withSub B).Hom P :=
  ⟨fun x => x, continuous_id, fun _ hx => h hx, fun _ => rfl⟩

/-- The inclusion of `(A, A ∩ B)` in `(X, B)`. -/
def PairOver.ofSub (P : PairOver E) (B : Set P.X) : (P.sub B).Hom (P.withSub B) :=
  ⟨fun x => x.1, continuous_subtype_val, fun _ hx => hx, fun _ => rfl⟩

/-- A map of pairs `(X, A) → (Y, A')` which sends `B` to `B'` restricts to `(A, A ∩ B) → (A', A' ∩ B')`. -/
def PairOver.Hom.sub {P Q : PairOver E} (f : P.Hom Q) (B : Set P.X) (B' : Set Q.X)
    (h : ∀ x ∈ B, f.toFun x ∈ B') : (P.sub B).Hom (Q.sub B') where
  toFun x := ⟨f.toFun x.1, f.mapsTo x.1 x.2⟩
  cont := (f.cont.comp continuous_subtype_val).subtype_mk _
  mapsTo x hx := h x.1 hx
  compat x := f.compat x.1

/-- The pair `(X ∖ Z, A ∖ Z)`. -/
def PairOver.remove (P : PairOver E) (Z : Set P.X) : PairOver E where
  X := {x : P.X // x ∉ Z}
  A := {x | x.1 ∈ P.A}
  map x := P.map x.1
  cont := P.cont.comp continuous_subtype_val

/-- The inclusion of `(X ∖ Z, A ∖ Z)` in `(X, A)`. -/
def PairOver.ofRemove (P : PairOver E) (Z : Set P.X) : (P.remove Z).Hom P :=
  ⟨fun x => x.1, continuous_subtype_val, fun _ hx => hx, fun _ => rfl⟩

/-- The pair `(X, A)` with another map to `E`. -/
def PairOver.withMap (P : PairOver E) (f : P.X → E) (hf : Continuous f) : PairOver E where
  X := P.X
  A := P.A
  map := f
  cont := hf

/-- The cylinder `(X × [0,1], A × [0,1])` with a map to `E`, that is, a homotopy between maps to `E`. -/
def PairOver.cylinder (P : PairOver E) (F : P.X × unitInterval → E) (hF : Continuous F) : PairOver E where
  X := P.X × unitInterval
  A := {z | z.1 ∈ P.A}
  map := F
  cont := hF

/-- The inclusion of `(X, A)` in the cylinder at time `t`. -/
def PairOver.atTime (P : PairOver E) (F : P.X × unitInterval → E) (hF : Continuous F) (t : unitInterval) :
    (P.withMap (fun x => F (x, t)) (hF.comp (by fun_prop))).Hom (P.cylinder F hF) :=
  ⟨fun x => (x, t), (by fun_prop : Continuous fun x : P.X => (x, t)), fun _ hx => hx, fun _ => rfl⟩

variable (E) in
/-- A generalized cohomology theory on the category of pairs of spaces over `E`. The long exact
sequences are those of the triples `B ⊆ A ⊆ X`; for `B = ∅` they are those of the pairs. -/
structure CohomologyTheory where
  H : ℤ → PairOver E → Type
  [grp : ∀ n P, AddCommGroup (H n P)]
  pull : ∀ (n : ℤ) {P Q : PairOver E}, P.Hom Q → H n Q →+ H n P
  pull_id : ∀ n (P : PairOver E) (x : H n P), pull n (PairOver.Hom.id P) x = x
  pull_comp : ∀ n {P Q R : PairOver E} (g : Q.Hom R) (f : P.Hom Q) (x : H n R),
    pull n (g.comp f) x = pull n f (pull n g x)
  /-- the connecting homomorphism `h^m(A, B) → h^{m+1}(X, A)` -/
  δ : ∀ {m n : ℤ}, m + 1 = n → ∀ (P : PairOver E) (B : Set P.X), B ⊆ P.A → H m (P.sub B) →+ H n P
  δ_natural : ∀ {m n : ℤ} (h : m + 1 = n) {P Q : PairOver E} (f : P.Hom Q) (B : Set P.X) (B' : Set Q.X)
    (hB : B ⊆ P.A) (hB' : B' ⊆ Q.A) (hf : ∀ x ∈ B, f.toFun x ∈ B') (x : H m (Q.sub B')),
    pull n f (δ h Q B' hB' x) = δ h P B hB (pull m (f.sub B B' hf) x)
  exact₁ : ∀ {m n : ℤ} (h : m + 1 = n) (P : PairOver E) (B : Set P.X) (hB : B ⊆ P.A) (x : H n P),
    pull n (P.toPair B hB) x = 0 ↔ ∃ y, δ h P B hB y = x
  exact₂ : ∀ (n : ℤ) (P : PairOver E) (B : Set P.X) (hB : B ⊆ P.A) (x : H n (P.withSub B)),
    pull n (P.ofSub B) x = 0 ↔ ∃ y, pull n (P.toPair B hB) y = x
  exact₃ : ∀ {m n : ℤ} (h : m + 1 = n) (P : PairOver E) (B : Set P.X) (hB : B ⊆ P.A) (x : H m (P.sub B)),
    δ h P B hB x = 0 ↔ ∃ y, pull m (P.ofSub B) y = x
  excision : ∀ (n : ℤ) (P : PairOver E) (Z : Set P.X), closure Z ⊆ interior P.A →
    Function.Bijective (pull n (P.ofRemove Z))
  homotopy : ∀ (n : ℤ) (P : PairOver E) (F : P.X × unitInterval → E) (hF : Continuous F) (t : unitInterval),
    Function.Bijective (pull n (P.atTime F hF t))

instance (𝓣 : CohomologyTheory E) (n : ℤ) (P : PairOver E) : AddCommGroup (𝓣.H n P) := 𝓣.grp n P

/-- For subsets `S` and `T` of `E`, the pair `(S, S ∩ T)` over `E`. -/
def pairOf (S T : Set E) : PairOver E where
  X := S
  A := {x | x.1 ∈ T}
  map := Subtype.val
  cont := continuous_subtype_val

/-- The inclusion of pairs of subsets. -/
def pairOf.incl {S T S' T' : Set E} (hS : S ⊆ S') (hT : T ⊆ T') : (pairOf S T).Hom (pairOf S' T') :=
  ⟨fun x => ⟨x.1, hS x.2⟩, continuous_subtype_val.subtype_mk _, fun _ hx => hT hx, fun _ => rfl⟩

/-- The absolute cohomology `h^n(S)` of a subset of `E`. -/
abbrev CohomologyTheory.on (𝓣 : CohomologyTheory E) (n : ℤ) (S : Set E) : Type := 𝓣.H n (pairOf S ∅)

/-- The restriction `h^n(S') → h^n(S)` for `S ⊆ S'`. -/
def CohomologyTheory.restr (𝓣 : CohomologyTheory E) (n : ℤ) {S S' : Set E} (h : S ⊆ S') :
    𝓣.on n S' →+ 𝓣.on n S := 𝓣.pull n (pairOf.incl h subset_rfl)

end Theory

/-! ### Simplicial complexes and fibrations over their realizations -/

/-- A finite simplicial complex with ordered set of vertices `V`. -/
structure SimplicialCx (V : Type) where
  faces : Set (Finset V)
  nonempty : ∀ σ ∈ faces, σ.Nonempty
  down : ∀ σ ∈ faces, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ faces

section Fibration

variable {V : Type} [Fintype V] [LinearOrder V]

/-- The support of a point. -/
noncomputable def supp (x : V → ℝ) : Finset V := by classical exact Finset.univ.filter fun i => x i ≠ 0

/-- The realization of a finite simplicial complex, in barycentric coordinates. -/
def SimplicialCx.Space (K : SimplicialCx V) : Type :=
  {x : V → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ supp x ∈ K.faces}

instance (K : SimplicialCx V) : TopologicalSpace K.Space :=
  inferInstanceAs (TopologicalSpace {x : V → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ supp x ∈ K.faces})

/-- The homotopy lifting property for all spaces (Hurewicz fibrations). -/
def IsFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : E → B) : Prop :=
  Continuous π ∧ ∀ (Y : Type) [TopologicalSpace Y] (f : Y → E) (R : Y × unitInterval → B),
    Continuous f → Continuous R → (∀ y, R (y, 0) = π (f y)) →
    ∃ G : Y × unitInterval → E, Continuous G ∧ (∀ y, G (y, 0) = f y) ∧ ∀ z, π (G z) = R z

variable {K : SimplicialCx V} {E : Type}

/-- The part of the total space over the closed simplex `σ`. -/
def overSimplex (π : E → K.Space) (σ : Finset V) : Set E := {e | supp (π e).1 ⊆ σ}

/-- The part of the total space over the `p`-skeleton. -/
def overSkeleton (π : E → K.Space) (p : ℤ) : Set E := {e | ((supp (π e).1).card : ℤ) ≤ p + 1}

variable [TopologicalSpace E]

variable (K) in
/-- The simplices of dimension `p`. -/
def Simplex (p : ℤ) : Type := {σ : Finset V // σ ∈ K.faces ∧ (σ.card : ℤ) = p + 1}

noncomputable instance (p : ℤ) : Fintype (Simplex K p) := by
  classical exact inferInstanceAs (Fintype {σ : Finset V // σ ∈ K.faces ∧ (σ.card : ℤ) = p + 1})

/-- The simplicial cochains of degree `p` with values in the system `σ ↦ h^q(E_σ)`. -/
abbrev Cochains (𝓣 : CohomologyTheory E) (π : E → K.Space) (q p : ℤ) : Type :=
  ∀ σ : Simplex K p, 𝓣.on q (overSimplex π σ.1)

/-- The restriction `h^q(E_σ) → h^q(E_τ)` for `τ ⊆ σ`. -/
def restrFace (𝓣 : CohomologyTheory E) (π : E → K.Space) (q : ℤ) {σ τ : Finset V} (h : τ ⊆ σ) :
    𝓣.on q (overSimplex π σ) →+ 𝓣.on q (overSimplex π τ) :=
  𝓣.restr q fun _ he => Finset.Subset.trans he h

open scoped Classical in
/-- The transport `h^q(E_τ) → h^q(E_σ)` of the local system for `τ ⊆ σ`: the inverse of the restriction. -/
noncomputable def transport (𝓣 : CohomologyTheory E) (π : E → K.Space) (q : ℤ) {σ τ : Finset V}
    (h : τ ⊆ σ) : 𝓣.on q (overSimplex π τ) →+ 𝓣.on q (overSimplex π σ) :=
  if hb : Function.Bijective (restrFace 𝓣 π q h) then
    (AddEquiv.ofBijective _ hb).symm.toAddMonoidHom else 0

/-- The incidence number of a face `τ` of codimension one in `σ`: the sign `(-1)^i` if `τ` is obtained
by removing the `i`-th vertex of `σ`, with vertices numbered from `0`. -/
def incidence (τ σ : Finset V) : ℤ :=
  ∏ v ∈ σ \ τ, (-1) ^ (σ.filter fun w => w < v).card

open scoped Classical in
/-- The simplicial coboundary with local coefficients. -/
noncomputable def coboundary (𝓣 : CohomologyTheory E) (π : E → K.Space) (q p : ℤ) :
    Cochains 𝓣 π q p →+ Cochains 𝓣 π q (p + 1) where
  toFun c σ := ∑ τ : Simplex K p,
    if h : τ.1 ⊆ σ.1 then incidence τ.1 σ.1 • transport 𝓣 π q h (c τ) else 0
  map_zero' := by funext σ; simp
  map_add' c c' := by
    funext σ
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp

/-- The coboundary into degree `p`. -/
noncomputable def coboundaryTo (𝓣 : CohomologyTheory E) (π : E → K.Space) (q p : ℤ) :
    AddSubgroup (Cochains 𝓣 π q p) :=
  AddSubgroup.closure {c | ∃ (p' : ℤ) (h : p' + 1 = p) (b : Cochains 𝓣 π q p'),
    c = h ▸ coboundary 𝓣 π q p' b}

/-- The simplicial cohomology `H^p(K; h^q(F))` with local coefficients. -/
abbrev LocalCohomology (𝓣 : CohomologyTheory E) (π : E → K.Space) (q p : ℤ) : Type :=
  (coboundary 𝓣 π q p).ker ⧸ (coboundaryTo 𝓣 π q p).addSubgroupOf (coboundary 𝓣 π q p).ker

/-- The filtration of `h^n(E)`: the classes whose restriction to the part over the `(p-1)`-skeleton is `0`. -/
def Fil (𝓣 : CohomologyTheory E) (π : E → K.Space) (n p : ℤ) : AddSubgroup (𝓣.on n Set.univ) :=
  (𝓣.restr n (Set.subset_univ (overSkeleton π (p - 1)))).ker

end Fibration

theorem main : ∀ (V : Type) [Fintype V] [LinearOrder V] (K : SimplicialCx V) (E : Type) [TopologicalSpace E]
    (π : E → K.Space), IsFibration π → ∀ 𝓣 : CohomologyTheory E,
    (∀ (q : ℤ) (σ τ : Finset V) (h : τ ⊆ σ), σ ∈ K.faces → τ ∈ K.faces →
      Function.Bijective (restrFace 𝓣 π q h)) ∧
    (∀ (q : ℤ) (σ : Finset V) (b : K.Space) (h : π ⁻¹' {b} ⊆ overSimplex π σ), σ ∈ K.faces → supp b.1 ⊆ σ →
      Function.Bijective (𝓣.restr q h)) ∧
    (∀ (q p : ℤ) (c : Cochains 𝓣 π q p), coboundary 𝓣 π q (p + 1) (coboundary 𝓣 π q p c) = 0) ∧
    (∀ n p : ℤ, Fil 𝓣 π n (p + 1) ≤ Fil 𝓣 π n p) ∧
    (∀ n p : ℤ, p ≤ 0 → Fil 𝓣 π n p = ⊤) ∧
    (∀ n p : ℤ, Fintype.card V ≤ p → Fil 𝓣 π n p = ⊥) ∧
    ∃ S : CohomologicalSpectralSequence AddCommGrpCat.{0} 1,
      (∀ p q : ℤ, Nonempty (((S.page 1).X (p, q) : AddCommGrpCat.{0}) ≃+ Cochains 𝓣 π q p)) ∧
      (∀ p q : ℤ, Nonempty (((S.page 2).X (p, q) : AddCommGrpCat.{0}) ≃+ LocalCohomology 𝓣 π q p)) ∧
      (∀ (r : ℤ) (hr : 1 ≤ r) (p q : ℤ), Fintype.card V < r →
        Nonempty (((S.page r hr).X (p, q) : AddCommGrpCat.{0}) ≃+
          Fil 𝓣 π (p + q) p ⧸ (Fil 𝓣 π (p + q) (p + 1)).addSubgroupOf (Fil 𝓣 π (p + q) p))) := by
  sorry

end OMA.S_mo_277643
