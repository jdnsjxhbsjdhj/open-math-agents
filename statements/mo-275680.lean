import Mathlib

/-!
# Segal–Freed–Hopkins–Teleman and Atiyah–Hirzebruch / Leray–Serre Spectral Sequences for Groupoids and Filtered Complexes

Source: https://mathoverflow.net/questions/275680
- Question: Compares the Segal–Freed–Hopkins–Teleman spectral sequence
  `E_2^{p,q} = H^p(X_0/X_1, 𝒦^q) ⇒ K^{p+q}(X)` for a proper/local-quotient groupoid
  `X = (X_1 ⇉ X_0)` with an Atiyah–Hirzebruch / Leray–Serre spectral sequence for the stratified
  gerbe `X → R ≃ X_0/X_1`, where `R = im((s,t) : X_1 → X_0 × X_0)` is the orbit equivalence
  relation and the stalk of `𝒦^q` at `[x]` is `K^q(* // G_x)` for the isotropy group `G_x = Aut_X(x)`.

Conventions & Scope:
- Part 1 (Groupoid → Orbit Equivalence Relation → Orbit Space Factorization, Gerbe Isotropy
  Conjugation, and Action Groupoid Specialization):
  1. For any `SmallGroupoid X`, `orbitRel X x y := Nonempty (X.Hom x y)` is an equivalence
     relation on `X.Obj`, and any morphism `f : X.Hom x y` induces a group isomorphism
     `Aut_X(x) ≃* Aut_X(y)` via conjugation.
  2. Any isomorphism-invariant group invariant `K` (such as `K^q(* // G)`) descends uniquely along
     `X → R → X_0 / X_1` to a well-defined stalk function on `OrbitSpace X` with value `K(Aut_X(x))`
     at `[x]`.
  3. For Segal's action groupoid `actionGroupoid G M` of a group `G` acting on `M`, `orbitRel`
     is the `G`-orbit relation and `Aut(x)` is canonically group-isomorphic to
     `MulAction.stabilizer G x`.
- Part 2 (Exact Algebraic Spectral Sequence of a Filtered Cochain Complex):
  For any `FilteredComplex` `(M, d, deg, F)` (decreasing filtration `F` on a `ℤ`-graded cochain
  complex `(M, d)` with `d² = 0`, `d(deg n) ⊆ deg (n+1)`, `d(F^p) ⊆ F^p`):
  1. For every page `r : ℕ` and bidegree `(p, q) : ℤ × ℤ`, `B_r^{p,q} ≤ Z_r^{p,q}`, the induced
     differential `d_r : E_r^{p,q} →+ E_r^{p+r, q-r+1}` is well-defined and satisfies `d_r ∘ d_r = 0`.
  2. Exact page-to-page homology isomorphism:
     `E_{r+1}^{p,q} ≃+ ker(d_r^{p,q}) ⧸ im(d_r^{p-r, q+r-1})`.
  3. Bounded convergence (Atiyah–Hirzebruch / Leray–Serre / Segal–FHT abutment): if `deg n ≤ F^a`
     for all `n` and `F^b = ⊥`, then for every `r ≥ 1` with `b ≤ p + r` and `p - r + 1 ≤ a`,
     `E_r^{p,q} ≃+ F^p H^{p+q}(C) ⧸ F^{p+1} H^{p+q}(C)`.
- Part 3 (Parity Collapse & `ℤ/2`-Graded `K`-Theoretic Euler Characteristic Invariance):
  1. Parity `E_2`-collapse: if `E_2^{p,q}` is trivial (`Subsingleton`) whenever `p + q` is odd,
     then for all `r ≥ 2` and all `(p, q)`, `d_r^{p,q} = 0` and `E_2^{p,q} ≃+ E_r^{p,q}` (and in
     the bounded case `E_2^{p,q} ≃+ gr^p H^{p+q}(C)`).
  2. `ℤ/2`-graded Euler characteristic invariance: for any finite-box `ℚ`-vector-space spectral
     page `(V, d)` with `d² = 0` of bidegree `(r, 1 - r)`, the `ℤ/2`-graded Euler characteristic
     `∑_{(p,q)} (-1)^{p+q} dim_ℚ E_r^{p,q}` is strictly preserved on passing to homology
     `E_{r+1}^{p,q} = ker(d^{p,q}) / im(d^{p-r, q+r-1})`.
- Not formalized: Topological sheafification of `π_* K^q`, topological `K`-theory of compact
  Lie groups, and Freed–Hopkins–Teleman twisted equivariant `K`-theory for loop groups.
-/

namespace OMA.S_mo_275680

/-- A small groupoid `X = (X₁ ⇉ X₀)`. -/
structure SmallGroupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id y

/-- The orbit equivalence relation `R = im((s,t) : X₁ → X₀ × X₀)` on `X₀`. -/
def orbitRel (X : SmallGroupoid) (x y : X.Obj) : Prop :=
  Nonempty (X.Hom x y)

/-- The orbit setoid on `X₀`. -/
def orbitSetoid (X : SmallGroupoid) : Setoid X.Obj where
  r := orbitRel X
  iseqv :=
    { refl := fun x => ⟨X.id x⟩
      symm := fun ⟨f⟩ => ⟨X.inv f⟩
      trans := fun ⟨f⟩ ⟨g⟩ => ⟨X.comp g f⟩ }

/-- The orbit space `X₀ / X₁`. -/
def OrbitSpace (X : SmallGroupoid) : Type :=
  Quotient (orbitSetoid X)

/-- Group structure on the isotropy (automorphism) group `G_x = Aut_X(x) = Hom_X(x, x)`. -/
def autGroup (X : SmallGroupoid) (x : X.Obj) : Group (X.Hom x x) where
  mul := X.comp
  one := X.id x
  inv := X.inv
  mul_assoc := fun a b c => (X.comp_assoc a b c).symm
  one_mul := X.id_comp
  mul_one := X.comp_id
  inv_mul_cancel := X.inv_comp

/-- Action groupoid `G ⋉ M` of a group `G` acting on a set `M`. -/
def actionGroupoid (G M : Type) [Group G] [MulAction G M] : SmallGroupoid where
  Obj := M
  Hom x y := {g : G // g • x = y}
  id x := ⟨1, one_smul G x⟩
  comp g f := ⟨g.1 * f.1, by rw [mul_smul, f.2, g.2]⟩
  inv f := ⟨f.1⁻¹, by
    rcases f with ⟨g, hg⟩
    dsimp only
    rw [← hg, inv_smul_smul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  comp_assoc h g f := Subtype.ext (mul_assoc h.1 g.1 f.1).symm
  inv_comp f := Subtype.ext (inv_mul_cancel f.1)
  comp_inv f := Subtype.ext (mul_inv_cancel f.1)

/-- A `ℤ`-graded cochain complex with a decreasing filtration `F^p`. -/
structure FilteredComplex where
  M : Type
  [addCommGroup : AddCommGroup M]
  d : M →+ M
  d_sq : ∀ x, d (d x) = 0
  deg : ℤ → AddSubgroup M
  d_deg : ∀ n x, x ∈ deg n → d x ∈ deg (n + 1)
  F : ℤ → AddSubgroup M
  F_anti : ∀ p, F (p + 1) ≤ F p
  d_F : ∀ p x, x ∈ F p → d x ∈ F p

/-- `r`-cycles `Z_r^{p,q} = deg(p+q) ∩ F^p ∩ d⁻¹(F^{p+r})`. -/
def ssZ (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup C.M := C.addCommGroup
    AddSubgroup C.M :=
  letI : AddCommGroup C.M := C.addCommGroup
  (C.deg (p + q) ⊓ C.F p) ⊓ (C.F (p + r)).comap C.d

/-- Boundary component of `B_r^{p,q}`: `d(deg(p+q-1) ∩ F^{p-r+1}) ∩ F^p` for `r ≥ 1`, `⊥` for `r = 0`. -/
def ssBim (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup C.M := C.addCommGroup
    AddSubgroup C.M :=
  letI : AddCommGroup C.M := C.addCommGroup
  if r = 0 then ⊥
  else ((C.deg (p + q - 1) ⊓ C.F (p - r + 1)).map C.d) ⊓ C.F p

/-- Previous-filtration component of `B_r^{p,q}`: `deg(p+q) ∩ F^{p+1}` for `r = 0`, `Z_{r-1}^{p+1, q-1}` for `r ≥ 1`. -/
def ssZprev (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup C.M := C.addCommGroup
    AddSubgroup C.M :=
  letI : AddCommGroup C.M := C.addCommGroup
  if r = 0 then C.deg (p + q) ⊓ C.F (p + 1)
  else ssZ C (r - 1) (p + 1) (q - 1)

/-- `r`-boundaries `B_r^{p,q} = B_im + Z_prev`. -/
def ssB (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    letI : AddCommGroup C.M := C.addCommGroup
    AddSubgroup C.M :=
  letI : AddCommGroup C.M := C.addCommGroup
  ssBim C r p q ⊔ ssZprev C r p q

/-- The `r`-th spectral sequence page `E_r^{p,q} = Z_r^{p,q} / B_r^{p,q}`. -/
def ssE (C : FilteredComplex) (r : ℕ) (p q : ℤ) : Type :=
  letI : AddCommGroup C.M := C.addCommGroup
  ↥(ssZ C r p q) ⧸ (ssB C r p q).addSubgroupOf (ssZ C r p q)

/-- `AddCommGroup` structure on `E_r^{p,q}`. -/
def ssEAddCommGroup (C : FilteredComplex) (r : ℕ) (p q : ℤ) :
    AddCommGroup (ssE C r p q) :=
  letI : AddCommGroup C.M := C.addCommGroup
  QuotientAddGroup.Quotient.addCommGroup ((ssB C r p q).addSubgroupOf (ssZ C r p q))

/-- Total degree-`n` cohomology `H^n(C) = (deg n ∩ ker d) / (d(deg(n-1)))`. -/
def totalH (C : FilteredComplex) (n : ℤ) : Type :=
  letI : AddCommGroup C.M := C.addCommGroup
  ↥(C.deg n ⊓ C.d.ker) ⧸ ((C.deg (n - 1)).map C.d).addSubgroupOf (C.deg n ⊓ C.d.ker)

/-- `AddCommGroup` structure on `H^n(C)`. -/
def totalHAddCommGroup (C : FilteredComplex) (n : ℤ) : AddCommGroup (totalH C n) :=
  letI : AddCommGroup C.M := C.addCommGroup
  QuotientAddGroup.Quotient.addCommGroup
    (((C.deg (n - 1)).map C.d).addSubgroupOf (C.deg n ⊓ C.d.ker))

/-- Induced abutment filtration `F^p H^n(C) ≤ H^n(C)`. -/
def filtH (C : FilteredComplex) (p n : ℤ) :
    letI : AddCommGroup (totalH C n) := totalHAddCommGroup C n
    AddSubgroup (totalH C n) :=
  letI : AddCommGroup C.M := C.addCommGroup
  letI : AddCommGroup (totalH C n) := totalHAddCommGroup C n
  ((C.F p).addSubgroupOf (C.deg n ⊓ C.d.ker)).map
    (QuotientAddGroup.mk' (((C.deg (n - 1)).map C.d).addSubgroupOf (C.deg n ⊓ C.d.ker)))

/-- Sign `(-1)^n ∈ {-1, 1}` for the `ℤ/2`-graded `K`-theoretic Euler characteristic. -/
def paritySign (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

theorem main :
    -- Part 1: Groupoid → Orbit space gerbe conjugation, stalk descent, and action groupoid
    ((∀ (X : SmallGroupoid) (x y : X.Obj) (f : X.Hom x y),
        letI : Group (X.Hom x x) := autGroup X x
        letI : Group (X.Hom y y) := autGroup X y
        Nonempty (X.Hom x x ≃* X.Hom y y)) ∧
     (∀ (X : SmallGroupoid) (α : Type)
        (K : ∀ (G : Type) [Group G], α),
        (∀ (G H : Type) [Group G] [Group H], Nonempty (G ≃* H) → K G = K H) →
        ∃! stalkK : OrbitSpace X → α,
          ∀ x : X.Obj,
            letI : Group (X.Hom x x) := autGroup X x
            stalkK (Quotient.mk (orbitSetoid X) x) = K (X.Hom x x)) ∧
     (∀ (G M : Type) [Group G] [MulAction G M],
        (∀ x y : M, orbitRel (actionGroupoid G M) x y ↔ ∃ g : G, g • x = y) ∧
        (∀ x : M,
          letI : Group ((actionGroupoid G M).Hom x x) := autGroup (actionGroupoid G M) x
          Nonempty ((actionGroupoid G M).Hom x x ≃* MulAction.stabilizer G x)))) ∧
    -- Part 2: Exact Leray–Serre / Atiyah–Hirzebruch spectral sequence & bounded convergence
    (∀ (C : FilteredComplex),
      letI : AddCommGroup C.M := C.addCommGroup
      (∀ (r : ℕ) (p q : ℤ), ssB C r p q ≤ ssZ C r p q) ∧
      (∃ dr : ∀ (r : ℕ) (p q : ℤ),
          letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
          letI : AddCommGroup (ssE C r (p + r) (q - r + 1)) :=
            ssEAddCommGroup C r (p + r) (q - r + 1)
          ssE C r p q →+ ssE C r (p + r) (q - r + 1),
        -- d_r ∘ d_r = 0
        (∀ (r : ℕ) (p q : ℤ) (x : ssE C r p q),
          dr r (p + r) (q - r + 1) (dr r p q x) =
            (by
              letI : AddCommGroup (ssE C r (p + r + r) (q - r + 1 - r + 1)) :=
                ssEAddCommGroup C r (p + r + r) (q - r + 1 - r + 1)
              exact 0)) ∧
        -- Exact page-to-page homology isomorphism E_{r+1}^{p+r, q-r+1} ≃+ ker(d_r) / im(d_r)
        (∀ (r : ℕ) (p q : ℤ),
          letI : AddCommGroup (ssE C (r + 1) (p + r) (q - r + 1)) :=
            ssEAddCommGroup C (r + 1) (p + r) (q - r + 1)
          letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
          letI : AddCommGroup (ssE C r (p + r) (q - r + 1)) :=
            ssEAddCommGroup C r (p + r) (q - r + 1)
          letI : AddCommGroup (ssE C r (p + r + r) (q - r + 1 - r + 1)) :=
            ssEAddCommGroup C r (p + r + r) (q - r + 1 - r + 1)
          Nonempty (ssE C (r + 1) (p + r) (q - r + 1) ≃+
            ↥(dr r (p + r) (q - r + 1)).ker ⧸
              (dr r p q).range.addSubgroupOf (dr r (p + r) (q - r + 1)).ker))) ∧
      -- Bounded convergence: E_r^{p,q} ≃+ F^p H^{p+q}(C) / F^{p+1} H^{p+q}(C)
      (∀ (a b : ℤ), (∀ n : ℤ, C.deg n ≤ C.F a) → C.F b = ⊥ →
        ∀ (r : ℕ) (p q : ℤ), 1 ≤ r → b ≤ p + r → p - r + 1 ≤ a →
          letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
          letI : AddCommGroup (totalH C (p + q)) := totalHAddCommGroup C (p + q)
          Nonempty (ssE C r p q ≃+
            ↥(filtH C p (p + q)) ⧸ (filtH C (p + 1) (p + q)).addSubgroupOf (filtH C p (p + q))))) ∧
    -- Part 3: Parity E_2-collapse and ℤ/2-graded K-theoretic Euler characteristic invariance
    ((∀ (C : FilteredComplex),
        (∀ p q : ℤ, (p + q) % 2 ≠ 0 → Subsingleton (ssE C 2 p q)) →
        ∀ (r : ℕ), 2 ≤ r → ∀ (p q : ℤ),
          letI : AddCommGroup (ssE C 2 p q) := ssEAddCommGroup C 2 p q
          letI : AddCommGroup (ssE C r p q) := ssEAddCommGroup C r p q
          Nonempty (ssE C 2 p q ≃+ ssE C r p q)) ∧
     (∀ (r : ℕ) (V : ℤ → ℤ → Type)
        [∀ p q, AddCommGroup (V p q)]
        [∀ p q, Module ℚ (V p q)]
        [∀ p q, FiniteDimensional ℚ (V p q)]
        (d : ∀ p q, V p q →ₗ[ℚ] V (p + r) (q - r + 1))
        (S : Finset (ℤ × ℤ)),
        (∀ p q, (p, q) ∉ S → Subsingleton (V p q)) →
        (∀ p q (x : V p q), d (p + r) (q - r + 1) (d p q x) = 0) →
        ∑ pq ∈ S, paritySign (pq.1 + pq.2) *
          ((Module.finrank ℚ (LinearMap.ker (d pq.1 pq.2)) : ℤ) -
           (Module.finrank ℚ (LinearMap.range (d (pq.1 - r) (pq.2 + r - 1))) : ℤ)) =
        ∑ pq ∈ S, paritySign (pq.1 + pq.2) * (Module.finrank ℚ (V pq.1 pq.2) : ℤ))) := by
  sorry

end OMA.S_mo_275680
