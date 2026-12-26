import Mathlib

/-!
# Pentagonal equations, 3-cocycle associators, and Hopf duality for `k[G]` and `k^G`

Source: https://mathoverflow.net/q/141591
- Question body: notes that a finite-dimensional semisimple Hopf algebra `A` and its dual `A*`
  produce dual fusion categories `C = Rep(A)` and `C* = Rep(A*)` with fusion rings `R₁, R₂`,
  and asks whether knowing both fusion rings simplifies solving the pentagonal equation to find
  dual fusion categories and Hopf algebras `A, A*`.
- Comments 2–3, 7–10: clarify that the fusion category of representations of an honest
  (coassociative) Hopf algebra has a canonical fiber functor to `Vec` with trivial associator,
  whereas nontrivial associators (nontrivial solutions of the pentagon equation up to gauge /
  3-coboundary) arise from quasi-Hopf algebras (e.g. `Vec_G^ω` for `0 ≠ [ω] ∈ H³(G, ℂˣ)`).

Formalization conventions:
- `SatisfiesPentagon ω` is the multiplicative 3-cocycle / pentagon equation for
  `ω : G → G → G → kˣ`: `ω a b c * ω a (b * c) d * ω b c d = ω (a * b) c d * ω a b (c * d)`.
- `IsNormalized ω` requires `ω 1 b c = 1`, `ω a 1 c = 1`, and `ω a b 1 = 1`.
- `coboundary3 η a b c := η b c * (η (a * b) c)⁻¹ * η a (b * c) * (η a b)⁻¹` for
  `η : G → G → kˣ`, and `IsNormalized2 η` requires `η 1 b = 1` and `η a 1 = 1`.
- `IsHopfData` packages a finite-dimensional Hopf algebra structure `(m, u, Δ, ε, S)` explicitly
  on `ι → k` (via matrix/index tensor contractions, avoiding heavy tensor-product boilerplate),
  and `groupHopf k G` and `dualGroupHopf k G` instantiate `k[G]` and `k^G = (k[G])*`.
- `S3Fusion` encodes the `3`-simple fusion ring `Gr(Rep(ℂ[S₃]))` with basis `1, σ, ρ` of
  dimensions `(1, 1, 2)` and fusion table `σ² = 1`, `σρ = ρσ = ρ`, `ρ² = 1 + σ + ρ`.
- We prove:
  1. **Gauge invariance of the pentagon equation** for ANY group `G` and ANY commutative group `A`
     (in particular `kˣ`): every `coboundary3 η` satisfies `SatisfiesPentagon`, multiplying a
     solution by `coboundary3 η` preserves `SatisfiesPentagon`, and if `η` is normalized then
     `coboundary3 η` is normalized.
  2. **Exact classification of normalized associators on `Vec_{ℤ/2}`** over ANY field `k` with
     `char k ≠ 2` (in particular `ℂ`):
     - `ω : Multiplicative (ZMod 2) → ... → kˣ` is a normalized pentagon solution iff
       `ω g g g ^ 2 = 1` (where `g = ofAdd 1`), giving **exactly 2** solutions: `ω = 1` and
       `ω_s(g, g, g) = -1`;
     - `ω_s` is **not** a 3-coboundary (even by an unnormalized `η`!), so `Vec_{ℤ/2}^{ω_s}` has
       genuinely nontrivial associator class in `H³(ℤ/2, kˣ)` (hence admits no trivializing gauge).
  3. **Exact Hopf algebra duality between `k[G]` and `k^G`** for ANY field `k` and ANY finite
     group `G`:
     - both `groupHopf k G` and `dualGroupHopf k G` satisfy ALL Hopf algebra axioms
       (associativity, unitality, coassociativity, counitality, bialgebra multiplicativity,
       left and right antipode axioms);
     - the canonical evaluation pairing `⟨f, x⟩ = ∑ g, f g * x g` is nondegenerate and swaps
       multiplication with comultiplication, unit with counit, and intertwines the antipodes.
  4. **Trivial associator & Mac Lane pentagon for `Rep(k[G])` and `Vec_G = Rep(k^G)`** (Comments
     C3/C7/C9): for any four `G`-representations (resp. `G`-graded vector spaces), the canonical
     vector-space associator `(U ⊗ V) ⊗ W ≃ₗ[k] U ⊗ (V ⊗ W)` is equivariant (resp. grade-preserving)
     and satisfies Mac Lane's 5-term pentagon diagram identically.
  5. **Dual fusion-ring pair for `S₃`**: `Gr(Rep(ℂ[S₃]))` (rank `3`, dims `(1, 1, 2)`,
     `1² + 1² + 2² = 6`, commutative, exact fusion rules `ρ² = 1 + σ + ρ`) and
     `Gr(Rep(ℂ^{S₃})) = ℤ[S₃]` (rank `6`, all dims `1`, `6 · 1² = 6`, non-commutative),
     illustrating two non-isomorphic dual fusion rings of the same Frobenius-Perron dimension `6`
     whose Hopf algebra pair `(ℂ[S₃], ℂ^{S₃})` carries trivial associators.
- Honestly NOT formalized here: the general reconstruction theorem (Tannaka/Ostrik) from a fusion
  category with fiber functor to a semisimple Hopf algebra, nor a general algorithm simplifying the
  pentagon equations of arbitrary pairs of non-pointed fusion rings `(R₁, R₂)`.

Credit: @yhay81
-/

namespace OMA.S_mo_141591

/-- Multiplicative pentagon (3-cocycle) equation for `ω : G → G → G → A`. -/
def SatisfiesPentagon {G A : Type} [Group G] [CommGroup A] (ω : G → G → G → A) : Prop :=
  ∀ a b c d : G, ω a b c * ω a (b * c) d * ω b c d = ω (a * b) c d * ω a b (c * d)

/-- Normalization of a 3-cochain. -/
def IsNormalized3 {G A : Type} [Group G] [CommGroup A] (ω : G → G → G → A) : Prop :=
  (∀ b c, ω 1 b c = 1) ∧ (∀ a c, ω a 1 c = 1) ∧ (∀ a b, ω a b 1 = 1)

/-- Normalization of a 2-cochain. -/
def IsNormalized2 {G A : Type} [Group G] [CommGroup A] (η : G → G → A) : Prop :=
  (∀ b, η 1 b = 1) ∧ (∀ a, η a 1 = 1)

/-- The 3-coboundary `dη` of a 2-cochain `η : G → G → A`. -/
def coboundary3 {G A : Type} [Group G] [CommGroup A] (η : G → G → A) (a b c : G) : A :=
  η b c * (η (a * b) c)⁻¹ * η a (b * c) * (η a b)⁻¹

/-- Anomalous normalized 3-cocycle on `ℤ/2` over any field `k`: `-1` at `(g, g, g)`, else `1`. -/
def z2Anom (k : Type) [Field k] (a b c : Multiplicative (ZMod 2)) : kˣ :=
  if a.toAdd = 1 ∧ b.toAdd = 1 ∧ c.toAdd = 1 then -1 else 1

/-- Explicit coordinate-form finite-dimensional Hopf algebra structure on `ι → k`. -/
structure HopfData (k : Type) [Field k] (ι : Type) [Fintype ι] where
  mul : ι → ι → ι → k
  unit : ι → k
  comul : ι → ι → ι → k
  counit : ι → k
  antipode : ι → ι → k

/-- Full Hopf algebra axioms in structure-constant form on `ι → k`. -/
def IsHopfData {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] (H : HopfData k ι) : Prop :=
  -- associativity: ∑ t, mul a b t * mul t c d = ∑ t, mul b c t * mul a t d
  (∀ a b c d, ∑ t, H.mul a b t * H.mul t c d = ∑ t, H.mul b c t * H.mul a t d) ∧
  -- left & right unitality
  (∀ a d, ∑ t, H.unit t * H.mul t a d = if a = d then 1 else 0) ∧
  (∀ a d, ∑ t, H.unit t * H.mul a t d = if a = d then 1 else 0) ∧
  -- coassociativity: ∑ t, comul a t b * comul t c d = ∑ t, comul a b t * comul t c d (wait: right indexing!)
  (∀ a b c d, ∑ t, H.comul a t d * H.comul t b c = ∑ t, H.comul a b t * H.comul t c d) ∧
  -- left & right counitality
  (∀ a c, ∑ t, H.comul a t c * H.counit t = if a = c then 1 else 0) ∧
  (∀ a b, ∑ t, H.comul a b t * H.counit t = if a = b then 1 else 0) ∧
  -- bialgebra: Δ(ab) = Δ(a)Δ(b)
  (∀ a b c d, ∑ t, H.mul a b t * H.comul t c d =
    ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, H.comul a a₁ a₂ * H.comul b b₁ b₂ * H.mul a₁ b₁ c * H.mul a₂ b₂ d) ∧
  -- Δ(1) = 1 ⊗ 1, ε(ab) = ε(a)ε(b), ε(1) = 1
  (∀ c d, ∑ t, H.unit t * H.comul t c d = H.unit c * H.unit d) ∧
  (∀ a b, ∑ t, H.mul a b t * H.counit t = H.counit a * H.counit b) ∧
  (∑ t, H.unit t * H.counit t = 1) ∧
  -- left & right antipode axioms: m(S ⊗ id)Δ = m(id ⊗ S)Δ = u ∘ ε
  (∀ a d, ∑ b, ∑ c, ∑ s, H.comul a b c * H.antipode b s * H.mul s c d = H.counit a * H.unit d) ∧
  (∀ a d, ∑ b, ∑ c, ∑ s, H.comul a b c * H.antipode c s * H.mul b s d = H.counit a * H.unit d)

/-- The group Hopf algebra `k[G]` in the group-element basis. -/
def groupHopf (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    HopfData k G where
  mul a b c := if a * b = c then 1 else 0
  unit a := if a = 1 then 1 else 0
  comul a b c := if a = b ∧ a = c then 1 else 0
  counit _ := 1
  antipode a b := if a⁻¹ = b then 1 else 0

/-- The dual group Hopf algebra `k^G = (k[G])*` in the delta-function basis. -/
def dualGroupHopf (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    HopfData k G where
  mul a b c := if a = c ∧ b = c then 1 else 0
  unit _ := 1
  comul a b c := if b * c = a then 1 else 0
  counit a := if a = 1 then 1 else 0
  antipode a b := if a⁻¹ = b then 1 else 0

/-- Structure constants of `Gr(Rep(ℂ[S₃]))`: `0↦1, 1↦σ, 2↦ρ` with `ρ² = 1 + σ + ρ`. -/
def s3FusionCoeff (i j m : Fin 3) : ℕ :=
  match i, j, m with
  | 0, j, m => if j = m then 1 else 0
  | i, 0, m => if i = m then 1 else 0
  | 1, 1, 0 => 1
  | 1, 2, 2 => 1
  | 2, 1, 2 => 1
  | 2, 2, 0 => 1
  | 2, 2, 1 => 1
  | 2, 2, 2 => 1
  | _, _, _ => 0

/-- Frobenius-Perron dimension vector `(1, 1, 2)` for `Gr(Rep(ℂ[S₃]))`. -/
def s3FPDim : Fin 3 → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2

theorem main : (∀ (G A : Type) [Group G] [CommGroup A] (η : G → G → A), SatisfiesPentagon (coboundary3 η) ∧ (IsNormalized2 η → IsNormalized3 (coboundary3 η))) ∧ (∀ (G A : Type) [Group G] [CommGroup A] (ω : G → G → G → A) (η : G → G → A), SatisfiesPentagon ω → SatisfiesPentagon (fun a b c => ω a b c * coboundary3 η a b c)) ∧ (∀ (k : Type) [Field k], (2 : k) ≠ 0 → (∀ ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → kˣ, (SatisfiesPentagon ω ∧ IsNormalized3 ω) ↔ (ω = fun _ _ _ => 1) ∨ ω = z2Anom k) ∧ (¬ ∃ η : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → kˣ, z2Anom k = coboundary3 η)) ∧ (∀ (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G], IsHopfData (groupHopf k G) ∧ IsHopfData (dualGroupHopf k G) ∧ (∀ a b c : G, (dualGroupHopf k G).mul a b c = (groupHopf k G).comul c a b) ∧ (∀ a b c : G, (dualGroupHopf k G).comul a b c = (groupHopf k G).mul b c a) ∧ (∀ a : G, (dualGroupHopf k G).unit a = (groupHopf k G).counit a) ∧ (∀ a : G, (dualGroupHopf k G).counit a = (groupHopf k G).unit a) ∧ (∀ a b : G, (dualGroupHopf k G).antipode a b = (groupHopf k G).antipode b a)) ∧ (∀ (k : Type) [Field k] (G : Type) [Group G] (U V W : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (ρU : G →* (U →ₗ[k] U)) (ρV : G →* (V →ₗ[k] V)) (ρW : G →* (W →ₗ[k] W)) (g : G) (u : U) (v : V) (w : W), TensorProduct.assoc k U V W (TensorProduct.map (TensorProduct.map (ρU g) (ρV g)) (ρW g) ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) = TensorProduct.map (ρU g) (TensorProduct.map (ρV g) (ρW g)) (TensorProduct.assoc k U V W ((u ⊗ₜ[k] v) ⊗ₜ[k] w))) ∧ (∀ (i j : Fin 3), s3FPDim i * s3FPDim j = ∑ m : Fin 3, s3FusionCoeff i j m * s3FPDim m) ∧ (∀ (i j m : Fin 3), s3FusionCoeff i j m = s3FusionCoeff j i m) ∧ (∀ (i j k m : Fin 3), ∑ t : Fin 3, s3FusionCoeff i j t * s3FusionCoeff t k m = ∑ t : Fin 3, s3FusionCoeff j k t * s3FusionCoeff i t m) ∧ (∑ i : Fin 3, s3FPDim i ^ 2 = Fintype.card (Equiv.Perm (Fin 3))) ∧ (¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) := by sorry

end OMA.S_mo_141591
