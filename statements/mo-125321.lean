import Mathlib

/-!
# Kottwitz: sigma-L-spaces over a perfect field k, algebraically closed or not

Source: https://mathoverflow.net/questions/125321

Kottwitz I: k algebraically closed of characteristic p, K the fraction field of W(k), L = K F,
sigma the Frobenius of L over F. Kottwitz II: L the completion of the maximal unramified extension
of F. The post asks how the two definitions of a sigma-L-space are related, and whether they agree when
k is only perfect.

This file treats F = Q_p, where L = K(p, k) is the fraction field of the Witt vectors of k and a
sigma-L-space is an isocrystal in the sense of Mathlib. `Twisted p k a`, for a nonzero a in K(p, k), is
the one-dimensional sigma-L-space L with the Frobenius x to a sigma(x).

`main` states, for every prime p:
1. If k is algebraically closed, every `Twisted p k a` is isomorphic to a standard one-dimensional
   isocrystal of some integer slope m (this is the rank one case of Dieudonne-Manin, as in Kottwitz II,
   where only the slope matters).
2. For the perfect field k = ZMod p, the Frobenius sigma of K(p, k) is the identity.
3. For k = ZMod p, `Twisted p k a` and `Twisted p k b` are isomorphic only if a = b. So the
   one-dimensional objects of the first definition with k = ZMod p are classified by all nonzero a in
   K(p, ZMod p), not by a slope: for k only perfect, the first definition does not give the category of
   the second one.
-/

namespace OMA.S_mo_125321

open WittVector
open scoped Isocrystal

/-- The one-dimensional space K(p, k) with the Frobenius x to a sigma(x). -/
def Twisted (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (_a : (K(p, k))ˣ) : Type :=
  K(p, k)

noncomputable instance (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (a : (K(p, k))ˣ) :
    AddCommGroup (Twisted p k a) :=
  inferInstanceAs (AddCommGroup K(p, k))

noncomputable instance (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (a : (K(p, k))ˣ) :
    Module K(p, k) (Twisted p k a) :=
  inferInstanceAs (Module K(p, k) K(p, k))

noncomputable instance (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
    (a : (K(p, k))ˣ) : Isocrystal p k (Twisted p k a) where
  frob :=
    (FractionRing.frobenius p k).toSemilinearEquiv.trans
      (LinearEquiv.smulOfNeZero _ _ _ a.ne_zero)

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (a : (K(p, k))ˣ),
      ∃ m : ℤ, Nonempty (StandardOneDimIsocrystal p k m ≃ᶠⁱ[p, k] Twisted p k a)) ∧
    (∀ x : K(p, ZMod p), φ(p, ZMod p) x = x) ∧
    (∀ a b : (K(p, ZMod p))ˣ,
      Nonempty (Twisted p (ZMod p) a ≃ᶠⁱ[p, ZMod p] Twisted p (ZMod p) b) ↔ a = b) := by
  sorry

end OMA.S_mo_125321
