import Mathlib

namespace OMA.S_mo_445481

/- A time discretised sensor evasion problem: a zigzag of finite sets
   V 0 -> E 0 <- V 1 -> E 1 <- ... <- V n of connected components of the uncovered region. -/
structure Zigzag (n : ℕ) where
  V : Fin (n + 1) → Type
  E : Fin n → Type
  f : ∀ i : Fin n, V i.castSucc → E i
  g : ∀ i : Fin n, V i.succ → E i

/- An evasion path: a compatible choice of components. -/
def Path {n : ℕ} (Z : Zigzag n) : Prop :=
  ∃ x : ∀ i, Z.V i, ∀ i : Fin n, Z.f i (x i.castSucc) = Z.g i (x i.succ)

/- A global section of the linearised cellular sheaf or cosheaf: chains on the components
   whose pushforwards agree on every edge. -/
def Section {n : ℕ} (Z : Zigzag n) [∀ i, Fintype (Z.V i)] [∀ i, DecidableEq (Z.E i)]
    {R : Type} [AddCommMonoid R] (w : ∀ i, Z.V i → R) : Prop :=
  ∀ (i : Fin n) (e : Z.E i),
    (∑ a ∈ Finset.univ.filter (fun a => Z.f i a = e), w i.castSucc a) =
      ∑ b ∈ Finset.univ.filter (fun b => Z.g i b = e), w i.succ b

def bad : Zigzag 1 where
  V _ := Bool
  E _ := Bool
  f _ a := false && a
  g _ _ := true

theorem main :
    (∀ (n : ℕ) (Z : Zigzag n) [∀ i, Fintype (Z.V i)] [∀ i, DecidableEq (Z.E i)],
      Path Z ↔ ∃ w : ∀ i, Z.V i → ℚ, (∀ i a, 0 ≤ w i a) ∧ (∃ i a, w i a ≠ 0) ∧ Section Z w) ∧
    (¬ Path bad ∧ ∀ (R : Type) [Ring R] [Nontrivial R],
      ∃ w : Fin 2 → Bool → R, (∃ i a, w i a ≠ 0) ∧
        (∀ e : Bool,
          (∑ a ∈ Finset.univ.filter (fun a : Bool => (false && a) = e), w 0 a) =
            ∑ b ∈ Finset.univ.filter (fun _ : Bool => true = e), w 1 b)) := by
  sorry

end OMA.S_mo_445481
