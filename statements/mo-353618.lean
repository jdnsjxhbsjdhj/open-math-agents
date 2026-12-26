import Mathlib

namespace OMA.S_mo_353618

/-!
# Quinn's 3-connectedness of TOP(4)/O(4) -> TOP/O and the long exact sequence

Source: https://mathoverflow.net/q/353618 (question body discusses Quinn's generalized annulus
conjecture for handles D^j x R^{4-j}, j = 0, 1, 2, and asks why it implies 3-connectedness of
TOP(4)/O(4) -> TOP/O).

Formalized here are the exact algebraic homotopy-group characterizations of k-connectedness:
(1) exact definition of k-connected map on homotopy groups (bijective in degrees < k, surjective
    in degree k):
    - identity is k-connected for every k;
    - composition of two k-connected maps is k-connected;
    - if f is k-connected and l <= k then f is l-connected;
(2) exact long-exact-sequence criterion for 3-connectedness of f : A -> B with homotopy fiber F:
    given exact abelian-group sequences F_{i} -> A_i -> B_i -> F_{i-1} (for i = 1, 2, 3, and
    F_0 -> A_0 -> B_0 -> 0 with A_0 -> B_0 injective when F_0 = 0):
    if F_0 = F_1 = F_2 = 0 (subsingleton), then f_0 is injective, f_1 and f_2 are bijective, and f_3
    is surjective (and f_0 is bijective whenever f_0 is surjective); conversely, if f_{i+1} is
    surjective and f_i is injective, then F_i is trivial (subsingleton)!
(3) exact handle / co-core dimension arithmetic for Quinn's annulus handles D^j x R^{4-j}:
    for j in {0, 1, 2}, j + (4 - j) = 4 and co-core dimension 4 - j >= 2 (whereas j = 3 gives
    co-core dimension 1).

Not formalized: Quinn's topological isotopy proof of the generalized annulus conjecture or the
h-principle smoothing of punctured 4-manifolds.

Credit: @yhay81
-/

universe u

def isKConn (k : ℕ) (πA πB : ℕ → Type u) (f : ∀ i, πA i → πB i) : Prop :=
  (∀ i < k, Function.Bijective (f i)) ∧ Function.Surjective (f k)

def ExactAt {G H K : Type u} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    (u : G →+ H) (v : H →+ K) : Prop :=
  ∀ h : H, v h = 0 ↔ ∃ g : G, u g = h

theorem main : (∀ (k : ℕ) (πA πB πC : ℕ → Type u) (f : ∀ i, πA i → πB i) (g : ∀ i, πB i → πC i), isKConn k πA πA (fun _ x => x) ∧ (isKConn k πA πB f → isKConn k πB πC g → isKConn k πA πC (fun i x => g i (f i x))) ∧ (∀ l ≤ k, isKConn k πA πB f → isKConn l πA πB f)) ∧ (∀ (F A B : ℕ → Type u) [∀ i, AddCommGroup (F i)] [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] (ι : ∀ i, F i →+ A i) (f : ∀ i, A i →+ B i) (δ : ∀ i, B (i + 1) →+ F i), (∀ i, ExactAt (ι i) (f i)) → (∀ i, ExactAt (f (i + 1)) (δ i)) → (∀ i, ExactAt (δ i) (ι i)) → ((∀ i ≤ 2, ∀ x : F i, x = 0) → Function.Injective (f 0) ∧ (∀ i, 1 ≤ i → i ≤ 2 → Function.Bijective (f i)) ∧ Function.Surjective (f 3)) ∧ (∀ i : ℕ, Function.Surjective (f (i + 1)) → Function.Injective (f i) → ∀ x : F i, x = 0)) ∧ (∀ j : ℕ, j ≤ 2 → j + (4 - j) = 4 ∧ 2 ≤ 4 - j) := by sorry

end OMA.S_mo_353618
