import Mathlib

/-!
# Néron model of the dual abelian variety (MathOverflow 495194)

Source: https://mathoverflow.net/questions/495194

Let $A/K$ be an abelian variety over $K = \operatorname{Frac}(R)$ for a discrete valuation ring
$R$, with potential good reduction, so the identity component of the special fiber of its Néron
model $\mathcal{A}$ is an extension
$$1 \to \mathbb{G}_a^r \to \mathcal{A}_s^0 \to B \to 1$$
for an abelian variety $B$ over the residue field $k$. The question asks whether the identity
component of the special fiber of the Néron model $\mathcal{A}^t$ of the dual abelian variety
$A^t$ has the same description
$$1 \to \mathbb{G}_a^r \to (\mathcal{A}^t)_s^0 \to B^t \to 1.$$

The answer is **no**. For a tamely ramified quadratic extension $L/K$ of $K = \mathbb{C}((t))$
with Galois group $G = \langle \sigma \rangle \cong \mathbb{Z}/2\mathbb{Z}$, Edixhoven's theorem
identifies the abelian part of $\mathcal{A}_s^0$ with $(A_0^\sigma)^0$ (and the unipotent rank
with $\dim A_0 - \dim (A_0^\sigma)^0$), where $A_0 = V / \Lambda$ is the special fiber over $L$.
For the dual abelian variety $A^t$, the abelian part of $(\mathcal{A}^t)_s^0$ is
$((A_0^t)^{\sigma^*})^0$, where $A_0^t = V_{\mathbb{R}}^* / \Lambda^\vee$ is the dual complex
torus and $\sigma^*$ is the dual involution.

The abelian parts $(A_0^\sigma)^0$ and $((A_0^t)^{\sigma^*})^0$ are always isogenous (and the
unipotent ranks agree in characteristic $0$), but they need not be isomorphic.
This file formalizes the counterexample as a polarizable complex abelian surface
$A_0 = \mathbb{C}^2 / \Lambda$ with a $\mathbb{C}$-linear involution $\sigma$ preserving
$\Lambda$ such that both fixed subspaces are $1$-dimensional, the resulting elliptic curves
$B^t$ and $B'$ are isogenous, yet $B' \not\cong B^t$.
-/

namespace OMA.S_mo_495194

/-- The universal cover `ℂ²` of a 2-dimensional complex abelian variety (abelian surface). -/
abbrev V2 : Type := ℂ × ℂ

/-- The canonical nondegenerate `ℝ`-bilinear pairing identifying `Hom_ℝ(ℂ², ℝ)` with `ℂ²`
in a `ℂ`-linear way for the conjugate-dual complex structure `(c • ℓ)(z) = ℓ(conj c • z)`. -/
def pairing (w z : V2) : ℝ :=
  (w.1 * starRingEnd ℂ z.1).im + (w.2 * starRingEnd ℂ z.2).im

/-- The canonical nondegenerate `ℝ`-bilinear pairing on `ℂ` for dualizing 1-dimensional tori. -/
def pairing1 (w z : ℂ) : ℝ :=
  (w * starRingEnd ℂ z).im

/-- A lattice `Λ ⊆ ℂ²` is full (rank 4) if it is the `ℤ`-span of four `ℝ`-linearly independent
vectors. -/
def IsFullLattice (Λ : AddSubgroup V2) : Prop :=
  ∃ b : Module.Basis (Fin 4) ℝ V2,
    ∀ v : V2, v ∈ Λ ↔ ∃ c : Fin 4 → ℤ, v = ∑ i, (c i : ℝ) • b i

/-- A lattice `L ⊆ ℂ` is full (rank 2) if it is the `ℤ`-span of two `ℝ`-linearly independent
elements. -/
def IsFullLattice1 (L : AddSubgroup ℂ) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℝ ℂ,
    ∀ z : ℂ, z ∈ L ↔ ∃ c : Fin 2 → ℤ, z = ∑ i, (c i : ℝ) • b i

/-- Polarizability condition: some positive integer multiple of the standard Hermitian form's
imaginary part takes integer values on `Λ × Λ` (a Riemann form on `ℂ² / Λ`). -/
def HasStdRiemannForm (Λ : AddSubgroup V2) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ u ∈ Λ, ∀ v ∈ Λ, ∃ n : ℤ, (d : ℝ) * pairing u v = (n : ℝ)

/-- The dual lattice `Λ^∨ ⊆ ℂ²` under `pairing`, whose quotient `ℂ² / Λ^∨` is the dual complex
torus `A₀^t = Pic⁰(A₀)`. -/
def dualLattice (Λ : AddSubgroup V2) : AddSubgroup V2 where
  carrier := { w : V2 | ∀ z ∈ Λ, ∃ n : ℤ, pairing w z = (n : ℝ) }
  zero_mem' := fun z _ => ⟨0, by simp [pairing]⟩
  add_mem' := fun {a b} ha hb z hz => by
    obtain ⟨m, hm⟩ := ha z hz
    obtain ⟨n, hn⟩ := hb z hz
    refine ⟨m + n, ?_⟩
    simp only [pairing, Prod.fst_add, Prod.snd_add, add_mul, Complex.add_im, Int.cast_add]
    have h1 : (a.1 * starRingEnd ℂ z.1).im + (b.1 * starRingEnd ℂ z.1).im +
              ((a.2 * starRingEnd ℂ z.2).im + (b.2 * starRingEnd ℂ z.2).im) =
              pairing a z + pairing b z := by
      unfold pairing; ring
    linarith [h1, hm, hn]
  neg_mem' := fun {a} ha z hz => by
    obtain ⟨m, hm⟩ := ha z hz
    refine ⟨-m, ?_⟩
    simp only [pairing, Prod.fst_neg, Prod.snd_neg, neg_mul, Complex.neg_im, Int.cast_neg]
    unfold pairing at hm
    linarith [hm]

/-- The dual lattice `L^∨ ⊆ ℂ` under `pairing1`, whose quotient `ℂ / L^∨` is the dual elliptic
curve `(ℂ / L)^t`. -/
def dualLattice1 (L : AddSubgroup ℂ) : AddSubgroup ℂ where
  carrier := { w : ℂ | ∀ z ∈ L, ∃ n : ℤ, pairing1 w z = (n : ℝ) }
  zero_mem' := fun z _ => ⟨0, by simp [pairing1]⟩
  add_mem' := fun {a b} ha hb z hz => by
    obtain ⟨m, hm⟩ := ha z hz
    obtain ⟨n, hn⟩ := hb z hz
    refine ⟨m + n, ?_⟩
    simp only [pairing1, add_mul, Complex.add_im, Int.cast_add]
    unfold pairing1 at hm hn
    linarith [hm, hn]
  neg_mem' := fun {a} ha z hz => by
    obtain ⟨m, hm⟩ := ha z hz
    refine ⟨-m, ?_⟩
    simp only [pairing1, neg_mul, Complex.neg_im, Int.cast_neg]
    unfold pairing1 at hm
    linarith [hm]

/-- The lattice in `ℂ` obtained by pulling back `Λ ⊆ ℂ²` along a `ℂ`-linear parameterization
`ι : ℂ →ₗ[ℂ] ℂ²` of the fixed subspace of an involution. -/
def fixedLattice (Λ : AddSubgroup V2) (ι : ℂ →ₗ[ℂ] V2) : AddSubgroup ℂ :=
  Λ.comap ι.toAddMonoidHom

/-- Two 1-dimensional complex tori `ℂ / L₁` and `ℂ / L₂` are isogenous if some nonzero `α ∈ ℂ`
satisfies `α • L₁ ⊆ L₂`. -/
def Torus1Isogenous (L₁ L₂ : AddSubgroup ℂ) : Prop :=
  ∃ α : ℂ, α ≠ 0 ∧ ∀ u ∈ L₁, α * u ∈ L₂

/-- Two 1-dimensional complex tori `ℂ / L₁` and `ℂ / L₂` are isomorphic as complex Lie groups
(equivalently, as elliptic curves over `ℂ`) if some nonzero `α ∈ ℂ` maps `L₁` bijectively onto
`L₂`. -/
def Torus1Iso (L₁ L₂ : AddSubgroup ℂ) : Prop :=
  ∃ α : ℂ, α ≠ 0 ∧ ∀ z : ℂ, z ∈ L₂ ↔ ∃ u ∈ L₁, z = α * u

theorem main :
    ∃ (Λ : AddSubgroup V2)
      (σ σDual : V2 ≃ₗ[ℂ] V2)
      (ι ιDual : ℂ →ₗ[ℂ] V2),
      IsFullLattice Λ ∧
      HasStdRiemannForm Λ ∧
      σ.trans σ = LinearEquiv.refl ℂ V2 ∧
      (∀ w z : V2, pairing (σDual w) z = pairing w (σ z)) ∧
      (∀ v : V2, v ∈ Λ → σ v ∈ Λ) ∧
      Function.Injective ι ∧
      (∀ v : V2, σ v = v ↔ ∃ z : ℂ, v = ι z) ∧
      Function.Injective ιDual ∧
      (∀ w : V2, σDual w = w ↔ ∃ z : ℂ, w = ιDual z) ∧
      IsFullLattice1 (fixedLattice Λ ι) ∧
      IsFullLattice1 (fixedLattice (dualLattice Λ) ιDual) ∧
      Torus1Isogenous (dualLattice1 (fixedLattice Λ ι)) (fixedLattice (dualLattice Λ) ιDual) ∧
      ¬ Torus1Iso (dualLattice1 (fixedLattice Λ ι)) (fixedLattice (dualLattice Λ) ιDual) := by
  sorry

end OMA.S_mo_495194
