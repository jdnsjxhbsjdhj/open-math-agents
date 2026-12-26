/-
Good truncation tau^{<= i}, Gysin shift commutation, and purity codimension additivity

Source: https://mathoverflow.net/questions/430411
Using Quillen-Lichtenbaum (identifying the weight-i mod-l motivic complex with
tau^{<= i} R alpha_* mu_l^{tensor i}) and motivic purity, a codimension-c
closed immersion f : Z hookrightarrow X of smooth schemes satisfies
  f^! tau^{<= i} R alpha_* mu_l^{tensor i} = tau^{<= i - c} R alpha_* mu_l^{tensor (i - c)}[-2c].
The question asks whether purity of these truncated Zariski sheaves can be
proved directly.

We formalize the exact cohomological-algebra core of good truncation, shift
commutation, and purity composition:
1. Canonical good truncation tau^{<= i} of a cochain complex segment
   V_{i-1} --dprev--> V_i --d_i--> V_{i+1} (with d_i . dprev = 0):
   replacing V_i by ker d_i and V_k by PUnit for k > i gives:
   - dprev lands inside ker d_i, yielding dprevbar : V_{i-1} ->ₗ[k] ker d_i;
   - H^i(tau^{<= i} V) = ker d_i / range dprevbar is canonically linearly
     equivalent to H^i(V) = ker d_i / (range dprev).comap (ker d_i).subtype;
   - every degree k > i is subsingleton (zero).
2. Shift-truncation commutation: for any cohomology family H : Z -> Type u
   and integers i, s : Z, define shift H s k = H (k + s) (so [-2c] corresponds
   to s = -2c) and truncLe H j k = if k <= j then H k else PUnit.
   Prove:
   - truncLe (shift H (-2 * c)) (i + c) k is equal to shift (truncLe H (i - c)) (-2 * c) k
     for ALL k : Z (since k <= i + c <-> k - 2 * c <= i - c!);
   - in particular, if H^m = 0 for m > i - c, then (shift H (-2 * c))^k = 0
     for all k > i + c.
3. Codimension additivity of purity shifts: composing two closed immersions
   of codimensions c1 and c2 sends (i, 0) |-> (i - c1, -2*c1) |->
   (i - (c1 + c2), -2 * (c1 + c2)).

Not formalized: direct Zariski/etale proof of purity for
tau^{<= i} R alpha_* mu_l^{tensor i} without Quillen-Lichtenbaum.

Conventions: Fields k and vector spaces live in universe u; degrees use Z.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_430411

/-- Degreewise cohomological shift (H[s])^k = H^{k + s}. -/
def cShift (H : ℤ → Type u) (s k : ℤ) : Type u := H (k + s)

/-- Degreewise truncation vanishing strictly above degree j. -/
def truncLe (H : ℤ → Type u) (j k : ℤ) : Type u :=
  if k ≤ j then H k else PUnit

theorem main : (∀ (k : Type u) [Field k] (Vm1 V0 V1 : Type u) [AddCommGroup Vm1] [Module k Vm1] [AddCommGroup V0] [Module k V0] [AddCommGroup V1] [Module k V1] (dprev : Vm1 →ₗ[k] V0) (di : V0 →ₗ[k] V1), di.comp dprev = 0 → ∃ (dbar : Vm1 →ₗ[k] LinearMap.ker di), (∀ x : Vm1, (dbar x).1 = dprev x) ∧ Nonempty ((LinearMap.ker di ⧸ LinearMap.range dbar) ≃ₗ[k] (LinearMap.ker di ⧸ (LinearMap.range dprev).comap (LinearMap.ker di).subtype))) ∧ (∀ (H : ℤ → Type u) (i c k : ℤ), truncLe (cShift H (-2 * c)) (i + c) k = cShift (truncLe H (i - c)) (-2 * c) k ∧ (i < k → Subsingleton (truncLe H i k)) ∧ ((∀ m : ℤ, i - c < m → Subsingleton (H m)) → ∀ m : ℤ, i + c < m → Subsingleton (cShift H (-2 * c) m))) ∧ (∀ (i c1 c2 : ℤ), (i - c1) - c2 = i - (c1 + c2) ∧ (-2 * c1) + (-2 * c2) = -2 * (c1 + c2)) := by sorry

end OMA.S_mo_430411
