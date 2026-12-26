import Mathlib

/-!
Source: https://mathoverflow.net/questions/422449
Credit: @Kay0k1

A phantom map out of a sequential colimit is measured by lim^1 of a tower of groups of maps (Milnor sequence). First clause: for every tower of compact Hausdorff abelian groups with continuous transition maps, the map x to (x_n - f_n x_(n+1)) is surjective, so lim^1 vanishes. This covers towers of finite or profinite groups, the situation met for targets whose mapping groups are finite or profinite, as for many K(n)-local targets. Second clause: for the tower of integers with multiplication by p >= 2 this map is not surjective, so without compactness lim^1 is nonzero.

Caveats: the Milnor sequence and the topology of the relevant mapping groups are not formalized. This is a criterion for absence of phantom maps and does not decide whether the T(n)-local or K(n)-local category has any.
-/

namespace OMA.S_mo_422449

theorem main :
  (∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)] [∀ n, TopologicalSpace (A n)]
    [∀ n, IsTopologicalAddGroup (A n)] [∀ n, CompactSpace (A n)] [∀ n, T2Space (A n)]
    (f : ∀ n, A (n + 1) →+ A n), (∀ n, Continuous (f n)) →
    Function.Surjective (fun (x : ∀ n, A n) (n : ℕ) => x n - f n (x (n + 1)))) ∧
  (∀ p : ℤ, 2 ≤ p →
    ¬ Function.Surjective (fun (x : ℕ → ℤ) (n : ℕ) => x n - p * x (n + 1))) := by
  sorry

end OMA.S_mo_422449
