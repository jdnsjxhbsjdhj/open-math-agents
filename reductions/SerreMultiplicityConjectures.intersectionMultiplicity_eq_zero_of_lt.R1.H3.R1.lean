import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Adams-operation package from Serre vanishing for prime quotients

The step `H3` of `SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1`
asks for a rational K-theory with supports with a multiplicative Adams operation. Here an
explicit graded model is built: every group is `ℕ → ℚ`, the operation `ψ` scales degree `k`
by `2 ^ k`, the product is a degree-shift product, `len` reads degree `d = dim S`, and the
class of a prime `P` with `dim (S ⧸ P) = r` is the indicator of degrees `d - r, ..., d`.
All structural identities then hold by computation. The one non-formal input is that the
intersection multiplicity of two prime quotients vanishes when their dimensions sum to less
than `dim S` (Roberts, Gillet-Soule). That input is split into the three characteristic
cases of a complete regular local ring:

1. `H1`: equal characteristic.
2. `H2`: unramified mixed characteristic.
3. `H3`: ramified mixed characteristic.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1

open IsLocalRing
open scoped TensorProduct

/-- Vanishing for prime quotients, equal characteristic case. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) = 0 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Vanishing for prime quotients, unramified mixed characteristic case. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Vanishing for prime quotients, ramified mixed characteristic case. -/
def H3 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

lemma quotient_dimension_nat {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (I : Ideal S) (proper : I ≠ ⊤) : ∃ n : ℕ, ringKrullDim (S ⧸ I) = (n : WithBot ℕ∞) := by
  have bound := (ringKrullDim_quotient_le I).trans (ringKrullDim_le_spanFinrank_maximalIdeal S)
  let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr proper
  have nonneg := ringKrullDim_nonneg_of_nontrivial (R := S ⧸ I)
  cases h : ringKrullDim (S ⧸ I) with
  | bot => simp [h] at nonneg
  | coe e =>
    cases e with
    | top =>
      rw [h] at bound
      exact (ENat.natCast_ne_top _ (top_le_iff.mp (WithBot.coe_le_coe.mp bound))).elim
    | coe n => exact ⟨n, rfl⟩

lemma rk_eq {S : Type} [CommRing S] (I : Ideal S) (r : ℕ)
    (h : ringKrullDim (S ⧸ I) = (r : WithBot ℕ∞)) :
    (WithBot.unbotD 0 (ringKrullDim (S ⧸ I))).toNat = r := by
  rw [h]
  simp

lemma fold_apply (e : ℕ) (L : List ℕ) (f : ℕ → ℚ) (k : ℕ) :
    (L.foldr (fun t (T : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ)) =>
        T.comp ((LinearMap.pi (fun k : ℕ => (2 : ℚ) ^ k • (LinearMap.proj k : (ℕ → ℚ) →ₗ[ℚ] ℚ))) - (2 : ℚ) ^ (e + t) • LinearMap.id)) LinearMap.id) f k =
      (L.map (fun t => (2 : ℚ) ^ k - (2 : ℚ) ^ (e + t))).prod * f k := by
  induction L generalizing f with
  | nil => simp
  | cons t L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, List.map_cons, List.prod_cons]
    rw [ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    ring

theorem vanishing_of_cases (h1 : H1) (h2 : H2) (h3 : H3)
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hdim : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  by_cases h0 : (ringChar (ResidueField S) : S) = 0
  · exact h1 S h0 P Q hfin hdim
  · by_cases hm : (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2
    · exact h3 S ⟨h0, hm⟩ P Q hfin hdim
    · exact h2 S ⟨h0, hm⟩ P Q hfin hdim

theorem main : H1 → H2 → H3 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1.H3 := by
  intro h1 h2 h3 S _ _ _
  have hd : (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) = ringKrullDim S :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  refine ⟨fun _ => (ℕ → ℚ), fun _ => inferInstance, fun _ => inferInstance,
    fun I => fun k => if (maximalIdeal S).spanFinrank - (WithBot.unbotD 0 (ringKrullDim (S ⧸ I))).toNat ≤ k ∧
      k ≤ (maximalIdeal S).spanFinrank then (1 : ℚ) else 0,
    fun I J => (LinearMap.mk₂ ℚ (fun f g m => if (maximalIdeal S).spanFinrank - (WithBot.unbotD 0 (ringKrullDim (S ⧸ I))).toNat ≤ m then (Module.intersectionMultiplicity S (S ⧸ I) (S ⧸ J) : ℚ) * f ((maximalIdeal S).spanFinrank - (WithBot.unbotD 0 (ringKrullDim (S ⧸ I))).toNat) * g (m - ((maximalIdeal S).spanFinrank - (WithBot.unbotD 0 (ringKrullDim (S ⧸ I))).toNat)) else 0)
      (fun f₁ f₂ g => by funext m; simp only [Pi.add_apply]; split_ifs <;> ring)
      (fun c f g => by funext m; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
      (fun f g₁ g₂ => by funext m; simp only [Pi.add_apply]; split_ifs <;> ring)
      (fun c f g => by funext m; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)),
    fun _ => LinearMap.proj (maximalIdeal S).spanFinrank, fun _ => (LinearMap.pi (fun k : ℕ => (2 : ℚ) ^ k • (LinearMap.proj k : (ℕ → ℚ) →ₗ[ℚ] ℚ))), ?_, ?_, ?_⟩
  · intro I J x y
    funext m
    simp only [LinearMap.mk₂_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
    split_ifs with h
    · rw [show (2 : ℚ) ^ m = 2 ^ ((maximalIdeal S).spanFinrank - (WithBot.unbotD 0 (ringKrullDim (S ⧸ I))).toNat) *
          2 ^ (m - ((maximalIdeal S).spanFinrank - (WithBot.unbotD 0 (ringKrullDim (S ⧸ I))).toNat)) by
        rw [← pow_add, Nat.add_sub_cancel' h]]
      ring
    · simp
  · intro P Q _ _ hfin
    refine ⟨?_, fun z => by
      simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]⟩
    obtain ⟨rp, hrp⟩ := quotient_dimension_nat P ‹P.IsPrime›.ne_top
    obtain ⟨rq, hrq⟩ := quotient_dimension_nat Q ‹Q.IsPrime›.ne_top
    have hP := rk_eq P rp hrp
    have hQ := rk_eq Q rq hrq
    have hrpd : rp ≤ (maximalIdeal S).spanFinrank := by
      have := ringKrullDim_quotient_le P
      rw [hrp, ← hd] at this
      exact_mod_cast this
    simp only [LinearMap.mk₂_apply, LinearMap.proj_apply, hP, hQ]
    by_cases hsum : (maximalIdeal S).spanFinrank ≤ rp + rq
    · split_ifs with ha hb hc <;> first | omega | ring1 | simp
    · have hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S := by
        rw [hrp, hrq, ← hd]
        exact_mod_cast (show rp + rq < (maximalIdeal S).spanFinrank by omega)
      rw [vanishing_of_cases h1 h2 h3 S P Q hfin hlt]
      simp
  · intro P _ r hr
    funext k
    rw [fold_apply]
    dsimp only
    rw [rk_eq P r hr]
    simp only [Pi.zero_apply]
    by_cases hk : (maximalIdeal S).spanFinrank - r ≤ k ∧ k ≤ (maximalIdeal S).spanFinrank
    · rw [List.prod_eq_zero, zero_mul]
      refine List.mem_map.mpr ⟨k - ((maximalIdeal S).spanFinrank - r),
        List.mem_range.mpr (by omega), ?_⟩
      rw [show (maximalIdeal S).spanFinrank - r + (k - ((maximalIdeal S).spanFinrank - r)) = k by
        omega]
      ring
    · rw [if_neg hk, mul_zero]

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1
