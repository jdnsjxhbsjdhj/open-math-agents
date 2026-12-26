import Mathlib

/-!
Source: https://mathoverflow.net/questions/54665
Credit: @Kay0k1

Character formulas for Speh modules: the inversion mechanism.
The Steinberg formula of the post and its analogues for the other constituents of the representation induced
from the trivial character of the Borel come from one mechanism. Standard parabolics correspond to subsets I
of the set D of simple roots, the constituents pi_J are indexed by subsets too, and in the Grothendieck group
Ind_I is the sum of the pi_J over J containing I. Inverting this unitriangular relation gives
pi_I = sum over J containing I of (-1)^|J minus I| Ind_J.
Proved: this inversion for arbitrary families in any abelian group, for any finite D; the Steinberg formula is
the case of the empty I.
Not proved: the decomposition of the induced representations that serves as hypothesis, and the Speh case
itself, where the inducing character is nontrivial and multiplicities are governed by Kazhdan-Lusztig data.
-/

namespace OMA.S_mo_54665

theorem main :
  ∀ (D A : Type) [Fintype D] [DecidableEq D] [AddCommGroup A] (irr ind : Finset D → A),
    (∀ I : Finset D, ind I = ∑ J ∈ Finset.univ.filter (fun J => I ⊆ J), irr J) →
    ∀ I : Finset D,
      irr I = ∑ J ∈ Finset.univ.filter (fun J => I ⊆ J), ((-1 : ℤ) ^ (J \ I).card) • ind J := by
  sorry

end OMA.S_mo_54665
