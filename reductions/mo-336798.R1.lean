import OMAStatements.S_mo_336798
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of 3-WL initial stability to 3-isoregularity

A finite graph `G` satisfies `Stable3WL G` if and only if it is 3-isoregular:
regular of some degree `k`, strongly regular with parameters `(lam, mu)`,
and every triple of pairwise distinct vertices has a common-neighbor count
depending only on its induced edge count `(a0, a1, a2, a3)`.

We split the proof into three clean pieces:
- `H1`: Equal vertex-profile counts for triples of the same initial color imply `Stable3WL G`.
- `H2`: 3-isoregularity implies equal vertex-profile counts for triples of the same initial color
  (by inclusion-exclusion on the 3-vertex adjacency patterns).
- `H3`: Existence of a nontrivial finite asymmetric 3-isoregular graph (equivalent to the target).
-/

namespace OMA.R_mo_336798_R1

open OMA.S_mo_336798

/-- Profile-count invariance implies 3-WL initial stability. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    (∀ a b : Triple n, initialColor G a = initialColor G b →
      ∀ p : Fin 3 → Prop × Prop,
        {v : Fin n | (fun j => (v = a j, G.Adj v (a j))) = p}.ncard =
          {v : Fin n | (fun j => (v = b j, G.Adj v (b j))) = p}.ncard) →
    Stable3WL G

/-- 3-isoregularity implies profile-count invariance by inclusion-exclusion. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    ((∃ k : ℕ, ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) ∧
     (∃ lam mu : ℕ, ∀ x y : Fin n, x ≠ y →
       (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
       (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu)) ∧
     (∃ a0 a1 a2 a3 : ℕ, ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
       (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z →
         {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a0) ∧
       (((G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
         (¬ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
         (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z)) →
         {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a1) ∧
       (((G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
         (G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
         (¬ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
         {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a2) ∧
       (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z →
         {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a3))) →
    ∀ a b : Triple n, initialColor G a = initialColor G b →
      ∀ p : Fin 3 → Prop × Prop,
        {v : Fin n | (fun j => (v = a j, G.Adj v (a j))) = p}.ncard =
          {v : Fin n | (fun j => (v = b j, G.Adj v (b j))) = p}.ncard

/-- Existence of a nontrivial finite asymmetric 3-isoregular graph. -/
def H3 : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ n ∧ (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    (∃ k : ℕ, ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) ∧
    (∃ lam mu : ℕ, ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu)) ∧
    (∃ a0 a1 a2 a3 : ℕ, ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a0) ∧
      (((G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (¬ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z)) →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a1) ∧
      (((G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
        (¬ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a2) ∧
      (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a3))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_336798.main := by
  intro h1 h2 ⟨n, G, hn, hasym, hreg, hsrg, htri⟩
  exact ⟨n, G, hn, hasym, h1 G (h2 G ⟨hreg, hsrg, htri⟩)⟩

end OMA.R_mo_336798_R1
