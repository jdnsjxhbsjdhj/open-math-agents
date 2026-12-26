import Mathlib

/-!
# Nontransitive Forcing, Rasiowa–Sikorski Joint Genericity, Definability Obstruction, and Cohen Forcing

Source: https://mathoverflow.net/questions/485520

Let $(\mathbb{P}, \le)$ be a forcing preorder and consider the semantic nontransitive forcing
relation $p \,\widehat{\Vdash}^{\mathscr{M}}_{\mathbb{P}}\, \varphi$ (truth in $\mathscr{M}\langle G\rangle$
for all filters $G \ni p$ that are $\mathbb{P}$-generic over $\mathscr{M}$), as well as the
modified forcing relation $p \,\widetilde{\Vdash}\, X$ on Cantor space from the source.

We formalize four structural theorems addressing the main question, sub-question 2, the
Cohen forcing non-end-extension remark, and the Baire-generic forcing dichotomy:
1. **Rasiowa–Sikorski Joint Genericity Theorem**: for any forcing preorder $P$, any two
   countable families $\mathcal{D}_1, \mathcal{D}_2$ of dense subsets of $P$, and any $p \in P$,
   there exists a filter $G \ni p$ simultaneously generic for both $\mathcal{D}_1$ and $\mathcal{D}_2$.
2. **Semantic Forcing Laws and Definability–Disagreement Obstruction**:
   for any forcing preorder $P$ and appropriate filter family, $\widehat{\Vdash}$ is monotone
   and consistent; moreover, for any first-order language $L$, ambient structure $U$, and
   elementary embeddings $M \hookrightarrow_e U$, $N \hookrightarrow_e U$ containing $P$,
   if $\widehat{\Vdash}$ is uniformly definable by a single $L$-formula in elementary
   substructures, then no disagreement $p \,\widehat{\Vdash}^M\, \varphi \land p \,\widehat{\Vdash}^N\, \neg\varphi$
   can occur (equivalently, any disagreement refutes uniform definability).
3. **Cohen Forcing $\mathrm{Add}(1, \omega)$ Non-End-Extension**:
   on finite binary strings ordered by extension, for any countable collection $\mathcal{R}$ of
   ground-model reals and any condition $p$, there exists a generic filter $G \ni p$ whose
   generic real $\dot{\gamma}[G] : \mathbb{N} \to \mathrm{Bool}$ extends $p$ and is not in $\mathcal{R}$.
4. **Baire-Generic Forcing Consistency and Open-Set Decidability**:
   for the modified forcing relation $p \,\widetilde{\Vdash}\, X$ on Cantor space $\mathbb{N} \to \mathrm{Bool}$,
   consistency $\neg(p \,\widetilde{\Vdash}\, X \land p \,\widetilde{\Vdash}\, X^c)$ holds for all $X$,
   and for every open set $U \subseteq (\mathbb{N} \to \mathrm{Bool})$ and every $p$, there exists an
   extension $q \le p$ deciding $U$ ($q \,\widetilde{\Vdash}\, U \lor q \,\widetilde{\Vdash}\, U^c$).
-/

namespace OMA.S_mo_485520

/-- A subset $D$ of a forcing preorder $P$ is dense if every condition has an extension in $D$. -/
def IsDense {P : Type*} [Preorder P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q : P, q ≤ p ∧ q ∈ D

/-- A filter $G$ in a forcing preorder $P$ is nonempty, upward-closed, and pairwise compatible. -/
def IsFilter {P : Type*} [Preorder P] (G : Set P) : Prop :=
  G.Nonempty ∧
  (∀ ⦃p q : P⦄, p ∈ G → p ≤ q → q ∈ G) ∧
  (∀ ⦃p q : P⦄, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q)

/-- A filter $G$ is generic for a countable family $\mathcal{D}$ of subsets of $P$. -/
def IsGeneric {P : Type*} [Preorder P] (D : ℕ → Set P) (G : Set P) : Prop :=
  IsFilter G ∧ ∀ n : ℕ, ∃ q ∈ G, q ∈ D n

/-- Semantic forcing relation $p \,\widehat{\Vdash}\, \varphi$ with respect to a family of filters
    and a truth predicate on filters. -/
def SemForces {P Φ : Type*} (Gen : Set (Set P)) (Sat : Set P → Φ → Prop) (p : P) (φ : Φ) : Prop :=
  ∀ G ∈ Gen, p ∈ G → Sat G φ

/-- Conditions of Cohen forcing $\mathrm{Add}(1, \omega)$: finite binary strings. -/
structure CohenCond where
  bits : List Bool
  deriving DecidableEq

/-- Extension ordering on Cohen forcing: $q \le p$ iff $p$ is a prefix of $q$. -/
instance : Preorder CohenCond where
  le q p := p.bits <+: q.bits
  le_refl p := List.prefix_refl p.bits
  le_trans _ _ _ h1 h2 := List.IsPrefix.trans h2 h1

/-- The canonical generic real $\dot{\gamma}[G] : \mathbb{N} \to \mathrm{Bool}$ read off a filter $G$. -/
noncomputable def cohenReal (G : Set CohenCond) (i : ℕ) : Bool := by
  classical
  exact if ∃ p ∈ G, ∃ hi : i < p.bits.length, p.bits[i]'hi = true then true else false

/-- Modified generic forcing relation $p \,\widetilde{\Vdash}\, X$ on Cantor space $\mathbb{N} \to \mathrm{Bool}$:
    there exists a countable dense family $\mathcal{D}$ such that every $\mathcal{D}$-generic filter
    $G \ni p$ yields $\dot{\gamma}[G] \in X$. -/
def TildeForces (p : CohenCond) (X : Set (ℕ → Bool)) : Prop :=
  ∃ D : ℕ → Set CohenCond, (∀ n, IsDense (D n)) ∧
    ∀ G : Set CohenCond, IsGeneric D G → p ∈ G → cohenReal G ∈ X

theorem main :
    -- Part 1: Rasiowa-Sikorski joint genericity for two countable dense families
    (∀ (P : Type) [Preorder P] (D₁ D₂ : ℕ → Set P),
      (∀ n, IsDense (D₁ n)) → (∀ n, IsDense (D₂ n)) →
      ∀ p : P, ∃ G : Set P, p ∈ G ∧ IsGeneric D₁ G ∧ IsGeneric D₂ G) ∧
    -- Part 2: Monotonicity, consistency, and definability-vs-disagreement obstruction
    (∀ (P Φ : Type) [Preorder P] (Gen : Set (Set P)) (Sat : Set P → Φ → Prop) (neg : Φ → Φ),
      (∀ G ∈ Gen, IsFilter G) →
      (∀ p : P, ∃ G ∈ Gen, p ∈ G) →
      (∀ G ∈ Gen, ∀ φ, Sat G (neg φ) ↔ ¬ Sat G φ) →
      (∀ p q : P, ∀ φ, q ≤ p → SemForces Gen Sat p φ → SemForces Gen Sat q φ) ∧
      (∀ p : P, ∀ φ, ¬ (SemForces Gen Sat p φ ∧ SemForces Gen Sat p (neg φ)))) ∧
    (∀ (L : FirstOrder.Language) (U M N : Type)
      [L.Structure U] [L.Structure M] [L.Structure N]
      (fM : L.ElementaryEmbedding M U) (fN : L.ElementaryEmbedding N U)
      (P Φ : Type) (ιM : P → M) (ιN : P → N),
      (∀ p : P, fM (ιM p) = fN (ιN p)) →
      ∀ (GenM GenN : Set (Set P)) (SatM SatN : Set P → Φ → Prop) (neg : Φ → Φ)
        (φ : Φ) (ψ : L.Formula (Fin 1)),
      (∀ p : P, ∃ G ∈ GenN, p ∈ G) →
      (∀ G ∈ GenN, SatN G (neg φ) ↔ ¬ SatN G φ) →
      (∀ p : P, SemForces GenM SatM p φ ↔ ψ.Realize ![ιM p]) →
      (∀ p : P, SemForces GenN SatN p φ ↔ ψ.Realize ![ιN p]) →
      ∀ p : P, ¬ (SemForces GenM SatM p φ ∧ SemForces GenN SatN p (neg φ))) ∧
    -- Part 3: Cohen forcing Add(1, ω) non-end-extension (generic real avoids any countable family)
    (∀ (R : ℕ → (ℕ → Bool)) (p : CohenCond),
      ∃ G : Set CohenCond, p ∈ G ∧ IsFilter G ∧
        (∀ (i : ℕ) (hi : i < p.bits.length), cohenReal G i = p.bits[i]'hi) ∧
        (∀ n : ℕ, cohenReal G ≠ R n)) ∧
    -- Part 4: Baire-generic forcing consistency and open-set decidability on Cantor space
    ((∀ (p : CohenCond) (X : Set (ℕ → Bool)),
        ¬ (TildeForces p X ∧ TildeForces p Xᶜ)) ∧
      (∀ (U : Set (ℕ → Bool)), IsOpen U → ∀ p : CohenCond,
        ∃ q : CohenCond, q ≤ p ∧ (TildeForces q U ∨ TildeForces q Uᶜ))) := by
  sorry

end OMA.S_mo_485520
