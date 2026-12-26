import Mathlib

namespace OMA.S_mo_311910

/-!
# Group extensions and (Spin x G)/Z_2 structure groups

Source: https://mathoverflow.net/q/311910 (question body considers a short exact sequence
1 -> N -> G -> Q -> 1 and the modified spin structure groups (Spin x N)/Z_2, (Spin x G)/Z_2,
(Spin x Q)/Z_2 formed by quotienting out a shared central Z_2 subgroup, with Spin/Z_2 = SO).

Formalized here for any group S (modeling Spin) with central element zs of order dividing 2
and any group G with central element zg of order dividing 2:
(1) the diagonal subgroup K(zs, zg) = {1, (zs, zg)} of S x G is a normal subgroup of S x G,
    and when zs != 1 its cardinality is exactly 2 (a central Z_2 subgroup);
(2) exact short exact sequence 1 -> S -> (S x G)/K -> G/<zg> -> 1 (when zg != 1):
    the inclusion s |-> [(s, 1)] is injective, the projection [(s, g)] |-> [g] is surjective,
    and its kernel equals the exact image of S;
(3) untwisted splitting: when zg = 1, (S x G)/K(zs, 1) is isomorphic to (S / <zs>) x G
    (modeling Spin x G / Z_2 = SO x G);
Not formalized: computation of Omega_d^{(Spin x G)/Z_2} from the N and Q bordism groups, or
functoriality of the quotient along a general group extension 1 -> N -> G -> Q -> 1.

Credit: @yhay81
-/

universe u v

def diagZ2 {S : Type u} {G : Type v} [Group S] [Group G] (zs : S) (zg : G)
    (hzs_c : ∀ s : S, s * zs = zs * s) (hzg_c : ∀ g : G, g * zg = zg * g)
    (hzs_sq : zs * zs = 1) (hzg_sq : zg * zg = 1) : Subgroup (S × G) where
  carrier := { p : S × G | p = (1, 1) ∨ p = (zs, zg) }
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (Prod.ext hzs_sq hzg_sq)
  inv_mem' := by
    rintro _ (rfl | rfl)
    · exact Or.inl inv_one
    · refine Or.inr (Prod.ext ?_ ?_)
      · exact inv_eq_of_mul_eq_one_right hzs_sq
      · exact inv_eq_of_mul_eq_one_right hzg_sq

def z2Sub {G : Type v} [Group G] (z : G) (hz_c : ∀ g : G, g * z = z * g)
    (hz_sq : z * z = 1) : Subgroup G where
  carrier := { g : G | g = 1 ∨ g = z }
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl hz_sq
  inv_mem' := by
    rintro _ (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right hz_sq)

theorem main : ∀ (S : Type u) (G : Type v) [Group S] [Group G] (zs : S) (zg : G) (hzs_c : ∀ s : S, s * zs = zs * s) (hzg_c : ∀ g : G, g * zg = zg * g) (hzs_sq : zs * zs = 1) (hzg_sq : zg * zg = 1), let K := diagZ2 zs zg hzs_c hzg_c hzs_sq hzg_sq; let ZG := z2Sub zg hzg_c hzg_sq; let ZS := z2Sub zs hzs_c hzs_sq; K.Normal ∧ ZG.Normal ∧ ZS.Normal ∧ (zs ≠ 1 → Nat.card K = 2) ∧ (∀ [K.Normal] [ZG.Normal], zg ≠ 1 → ∃ (ι : S →* (S × G) ⧸ K) (π : (S × G) ⧸ K →* G ⧸ ZG), Function.Injective ι ∧ Function.Surjective π ∧ π.ker = ι.range) ∧ (∀ [K.Normal] [ZS.Normal], zg = 1 → Nonempty (((S × G) ⧸ K) ≃* (S ⧸ ZS) × G)) := by sorry

end OMA.S_mo_311910
