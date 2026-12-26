import Mathlib.Logic.Basic

/-!
# Problem mo-501427: Sufficient Condition for Destabilizing a Heegaard Diagram

Let `(Σ_g, α₁, ..., α_g, β₁, ..., β_g)` be a genus-`g` Heegaard diagram (`g ≥ 1`)
such that `α₁` and `β₁` intersect transversely in a single point. After a finite
sequence of handleslides leaving `α₁` and `β₁` unchanged so that neither intersects
any other `β`- or `α`-curve, it is always possible to destabilize the `(α₁, β₁)`
pair to obtain a valid genus-`(g - 1)` Heegaard diagram.

We formalize the four concrete components of this destabilization theorem:
1. **Ribbon-graph plumbing of `(α₁, β₁)`**: the 4-dart combinatorial map of a
   single transverse intersection has a single boundary cycle of length 4,
   so its regular neighborhood `N(α₁ ∪ β₁)` is a once-punctured torus
   (`χ = 1 - 2 = -1`) whose excision and 2-disk capping lowers genus by 1.
2. **Handleslide elimination on intersection matrices**: for any `g × g` integer
   intersection matrix `M` with `M 0 0 = ±1`, explicit `α`- and `β`-handleslides
   over `(α₁, β₁)` clear the rest of row 0 and column 0 while preserving `M 0 0`.
3. **Symplectic handleslide & orthogonal destabilization of `H₁(Σ_g; ℤ)`**:
   for isotropic families `α, β` with `ω(α₁, β₁) = ±1`, `H₁(Σ_g; ℤ)` splits
   uniquely as `span_ℤ(α₁, β₁) ⊕ span_ℤ(α₁, β₁)⊥`, and there exist handleslid
   families `α', β'` of `g - 1` curves lying in `span_ℤ(α₁, β₁)⊥` that remain
   pairwise isotropic and preserve `ℤ`-linear independence.
4. **Connectedness of destabilized curve complements**: excising the punctured
   torus complement and capping the separating boundary circle with a single
   2-disk preserves graph connectedness of the remaining complementary regions.
-/

namespace OMA.S_mo_501427

-- 1. Ribbon-graph plumbing of a single transverse intersection (4 half-edges)

/-- Cyclic vertex rotation `(0 → 1 → 2 → 3 → 0)` around a transverse crossing
    `(a_+, b_+, a_-, b_-)`. -/
def transverseRot (d : Fin 4) : Fin 4 :=
  ⟨(d.val + 1) % 4, Nat.mod_lt _ (by omega)⟩

/-- Edge-pairing involution `(0 ↔ 2, 1 ↔ 3)` joining `a_+ ↔ a_-` and `b_+ ↔ b_-`. -/
def transverseEdge (d : Fin 4) : Fin 4 :=
  ⟨(d.val + 2) % 4, Nat.mod_lt _ (by omega)⟩

/-- Boundary-walk permutation `ρ ∘ σ` of the regular neighborhood `N(α₁ ∪ β₁)`. -/
def boundaryPerm (d : Fin 4) : Fin 4 :=
  transverseRot (transverseEdge d)

/-- `k`-fold iteration of a permutation on `Fin 4`. -/
def iterPerm (f : Fin 4 → Fin 4) : Nat → Fin 4 → Fin 4
  | 0, x => x
  | k + 1, x => f (iterPerm f k x)

/-- Euler characteristic of a closed oriented surface of genus `g`. -/
def closedSurfaceEuler (g : Nat) : Int :=
  2 - 2 * (g : Int)

-- 2. Algebraic handleslides on `g × g` intersection matrices

/-- Simultaneous `α`-handleslides of `α_i` (`i ≠ 0`) over `α_0` with integer
    multiplicities `cs i`, leaving row `0` unchanged. -/
def applyRowSlides {g : Nat} (M : Fin g → Fin g → Int) (cs : Fin g → Int) :
    Fin g → Fin g → Int :=
  fun i j =>
    if i.val = 0 then M i j
    else M i j + cs i * M ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩ j

/-- Simultaneous `β`-handleslides of `β_j` (`j ≠ 0`) over `β_0` with integer
    multiplicities `ds j`, leaving column `0` unchanged. -/
def applyColSlides {g : Nat} (M : Fin g → Fin g → Int) (ds : Fin g → Int) :
    Fin g → Fin g → Int :=
  fun i j =>
    if j.val = 0 then M i j
    else M i j + ds j * M i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt⟩

-- 3. Symplectic lattice structure on `H₁(Σ_g; ℤ) ≅ ℤ^d`

/-- Zero vector in `ℤ^d`. -/
def zVecZero (d : Nat) : Fin d → Int :=
  fun _ => 0

/-- Vector addition in `ℤ^d`. -/
def zVecAdd {d : Nat} (u v : Fin d → Int) : Fin d → Int :=
  fun i => u i + v i

/-- Integer scalar multiplication in `ℤ^d`. -/
def zVecSmul {d : Nat} (c : Int) (v : Fin d → Int) : Fin d → Int :=
  fun i => c * v i

/-- Finite sum of `k` vectors in `ℤ^d`. -/
def zVecSum {d : Nat} : (k : Nat) → (Fin k → (Fin d → Int)) → (Fin d → Int)
  | 0, _ => zVecZero d
  | k + 1, f =>
      zVecAdd (zVecSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
              (f ⟨k, Nat.lt_succ_self k⟩)

/-- An alternating bilinear intersection form `ω` on `ℤ^d`. -/
structure SympLattice (d : Nat) where
  ω : (Fin d → Int) → (Fin d → Int) → Int
  ω_add_left : ∀ u v w, ω (zVecAdd u v) w = ω u w + ω v w
  ω_smul_left : ∀ c u w, ω (zVecSmul c u) w = c * ω u w
  ω_alt : ∀ u, ω u u = 0
  ω_skew : ∀ u v, ω u v = -ω v u

/-- `ℤ`-linear independence of a `k`-tuple of vectors in `ℤ^d`. -/
def ZLinIndep {d : Nat} (k : Nat) (vs : Fin k → (Fin d → Int)) : Prop :=
  ∀ c : Fin k → Int,
    zVecSum k (fun i => zVecSmul (c i) (vs i)) = zVecZero d →
    ∀ i : Fin k, c i = 0

-- 4. Connectedness of curve complements under disk capping

/-- An undirected graph on `Fin V` representing adjacency of complementary regions. -/
structure RegionGraph (V : Nat) where
  adj : Fin V → Fin V → Prop
  symm : ∀ u v, adj u v → adj v u

/-- Graph reachability (reflexive-transitive closure of an adjacency relation). -/
inductive Reachable {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Reachable R x x
  | step {x y z : α} : R x y → Reachable R y z → Reachable R x z

/-- Adjacency on the destabilized region graph `Option (Fin V)`, where `none`
    represents the capping 2-disk `D²` glued along the boundary regions `onBdry`
    of the remaining subsurface `inRest`. -/
def cappedAdj {V : Nat} (G : RegionGraph V) (inRest onBdry : Fin V → Bool) :
    Option (Fin V) → Option (Fin V) → Prop
  | some u, some v => inRest u = true ∧ inRest v = true ∧ G.adj u v
  | some u, none => inRest u = true ∧ onBdry u = true
  | none, some v => inRest v = true ∧ onBdry v = true
  | none, none => False

/-- Main theorem for `mo-501427`: destabilizing a singly-intersecting `(α₁, β₁)` pair
    in a Heegaard diagram is always possible. -/
theorem main :
    -- (1) Single-boundary punctured-torus plumbing and genus reduction
    ((∀ x y : Fin 4, ∃ k : Nat, k < 4 ∧ iterPerm boundaryPerm k x = y) ∧
     (∀ x : Fin 4, iterPerm boundaryPerm 4 x = x) ∧
     (∀ k : Nat, 0 < k → k < 4 → ∀ x : Fin 4, iterPerm boundaryPerm k x ≠ x) ∧
     (∀ g : Nat, g ≥ 1 → closedSurfaceEuler g - (1 - 2) + 1 = closedSurfaceEuler (g - 1))) ∧
    -- (2) Handleslide elimination of all other intersections with α₁ and β₁
    (∀ (g : Nat) (hg : g ≥ 1) (M : Fin g → Fin g → Int),
      (M ⟨0, hg⟩ ⟨0, hg⟩ = 1 ∨ M ⟨0, hg⟩ ⟨0, hg⟩ = -1) →
      ∃ (cs ds : Fin g → Int),
        let M' := applyColSlides (applyRowSlides M cs) ds
        M' ⟨0, hg⟩ ⟨0, hg⟩ = M ⟨0, hg⟩ ⟨0, hg⟩ ∧
        (∀ j : Fin g, j.val ≠ 0 → M' ⟨0, hg⟩ j = 0) ∧
        (∀ i : Fin g, i.val ≠ 0 → M' i ⟨0, hg⟩ = 0)) ∧
    -- (3) Symplectic orthogonal splitting & handleslid destabilized curves in H₁(Σ_g; ℤ)
    (∀ (d g : Nat) (hg : g ≥ 1) (L : SympLattice d) (α β : Fin g → (Fin d → Int)),
      (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = 1 ∨ L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = -1) →
      (∀ i j : Fin g, L.ω (α i) (α j) = 0) →
      (∀ i j : Fin g, L.ω (β i) (β j) = 0) →
      (∀ x : Fin d → Int,
        ∃ (a b : Int) (y : Fin d → Int),
          x = zVecAdd (zVecAdd (zVecSmul a (α ⟨0, hg⟩)) (zVecSmul b (β ⟨0, hg⟩))) y ∧
          L.ω y (α ⟨0, hg⟩) = 0 ∧ L.ω y (β ⟨0, hg⟩) = 0 ∧
          (∀ (a' b' : Int) (y' : Fin d → Int),
            x = zVecAdd (zVecAdd (zVecSmul a' (α ⟨0, hg⟩)) (zVecSmul b' (β ⟨0, hg⟩))) y' →
            L.ω y' (α ⟨0, hg⟩) = 0 → L.ω y' (β ⟨0, hg⟩) = 0 →
            a' = a ∧ b' = b ∧ y' = y)) ∧
      (∃ (α' β' : Fin (g - 1) → (Fin d → Int)),
        (∀ i : Fin (g - 1),
          L.ω (α' i) (α ⟨0, hg⟩) = 0 ∧ L.ω (α' i) (β ⟨0, hg⟩) = 0 ∧
          L.ω (β' i) (α ⟨0, hg⟩) = 0 ∧ L.ω (β' i) (β ⟨0, hg⟩) = 0) ∧
        (∀ i j : Fin (g - 1), L.ω (α' i) (α' j) = 0 ∧ L.ω (β' i) (β' j) = 0) ∧
        (ZLinIndep g α → ZLinIndep (g - 1) α') ∧
        (ZLinIndep g β → ZLinIndep (g - 1) β'))) ∧
    -- (4) Connectedness of destabilized curve complements after disk capping
    (∀ (V : Nat) (G : RegionGraph V) (inRest onBdry : Fin V → Bool),
      (∀ u v : Fin V, inRest u = true → inRest v = false → G.adj u v → onBdry u = true) →
      (∀ u v : Fin V, Reachable G.adj u v) →
      ∀ u v : Fin V, inRest u = true → inRest v = true →
        Reachable (cappedAdj G inRest onBdry) (some u) (some v)) := by
  sorry

end OMA.S_mo_501427
