import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the quadratic factor case.  Let `r ∈ K = ℚ(T)` be the root of
`g = X³ + A X + B`, so `g = (X - r) q` with `q = X² + r X + (r² + A)` irreducible and
`M = K[X]/(q)` a quadratic field.
H1 (structure): for a nontrivial idempotent `ε` with `ε L ≠ K ε`, the `K`-algebra map
`L → M` (`θ ↦ root q`) sends `ε` to `1`.  Proof idea: images of idempotents in the fields
`K` and `M` are `0` or `1`, and `L → K × M` is injective (CRT).
H2 (parity in `M`): a rational `q₁ = E W²` in `M` with `b E`, `b E⁻¹` integral over `ℤ[T]`
has even `p`-adic valuation for `p ∤ N₂`.  Proof idea: `r ∈ ℤ[T]`, disc `δ = -3 r² - 4 A`,
`N₂ = 2 · content(δ)`; trace and norm of `W` and `E`, then reduce modulo `p`.
The file proves the quadratic factor case from H1 and H2.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Structure: the map `L → M = K[X]/(q)` sends `ε` to `1`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∀ r : RatFunc ℚ, g.IsRoot r →
    let q : (RatFunc ℚ)[X] := X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄)
    ∀ ε : AdjoinRoot g, ε * ε = ε → ε ≠ 0 → ε ≠ 1 →
      ¬ (∀ x : AdjoinRoot g, ∃ a : RatFunc ℚ,
          x * ε = algebraMap (RatFunc ℚ) (AdjoinRoot g) a * ε) →
      ∃ ψ : AdjoinRoot g →+* AdjoinRoot q,
        (∀ a : RatFunc ℚ, ψ (AdjoinRoot.of g a) = AdjoinRoot.of q a) ∧ ψ ε = 1

/-- Parity in the quadratic field `M = K[X]/(q)`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∀ r : RatFunc ℚ, g.IsRoot r →
    let q : (RatFunc ℚ)[X] := X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄)
    let φ : ℤ[X] →+* AdjoinRoot q := (AdjoinRoot.of q).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∃ N₂ : ℕ, 0 < N₂ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N₂ →
        ∀ q₁ : ℚ, q₁ ≠ 0 →
          ∀ E E' W : AdjoinRoot q, ∀ b : ℤ[X],
            E * E' = 1 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
            φ.IsIntegralElem (φ b * E) → φ.IsIntegralElem (φ b * E') →
            algebraMap ℚ (AdjoinRoot q) q₁ = E * W ^ 2 →
            Even (padicValRat p q₁)

lemma int_map {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] (φ : R →+* A)
    (ψ : A →+* B) (x : A) (hx : φ.IsIntegralElem x) : (ψ.comp φ).IsIntegralElem (ψ x) := by
  obtain ⟨Q, hQm, hQ⟩ := hx
  exact ⟨Q, hQm, by rw [← Polynomial.hom_eval₂, hQ, map_zero]⟩

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 P hP g hcard φ
  obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp hcard
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero] at hr
    exact Multiset.zero_ne_singleton r hr
  have hroot : g.IsRoot r := by
    have hmem : r ∈ g.roots := by rw [hr]; exact Multiset.mem_singleton_self r
    exact (Polynomial.mem_roots hg0).mp hmem
  obtain ⟨N₂, hN, hpar⟩ := h2 P hP hcard r hroot
  refine ⟨N₂, hN, ?_⟩
  intro p hp hpN ε hε hε0 hε1 hk q₁ q₂ hq₁ hq₂ e e' v b hee hb hi hi' hc
  obtain ⟨ψ, hψ, hψε⟩ := h1 P hP hcard r hroot ε hε hε0 hε1 hk
  have hcomp : ψ.comp φ = (AdjoinRoot.of _).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) := by
    ext z
    · exact hψ _
    · exact hψ _
  have hψb : ψ (φ b) = (AdjoinRoot.of _).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) b := by
    rw [← hcomp]; rfl
  have hj := int_map φ ψ _ hi
  have hj' := int_map φ ψ _ hi'
  rw [hcomp, ψ.map_mul, hψb] at hj hj'
  refine hpar p hp hpN q₁ hq₁ (ψ e) (ψ e') (ψ v) b
    (by rw [← map_mul, hee, map_one]) hb hj hj' ?_
  have hc' := congrArg ψ hc
  rw [ψ.map_add, ψ.map_mul, ψ.map_mul, ψ.map_sub, ψ.map_one, hψε, ψ.map_mul, ψ.map_pow] at hc'
  have hrat : ∀ s : ℚ, ψ (algebraMap ℚ (AdjoinRoot g) s) = algebraMap ℚ _ s := fun s =>
    RingHom.congr_fun (RingHom.ext_rat (ψ.comp (algebraMap ℚ (AdjoinRoot g))) (algebraMap ℚ _)) s
  rw [hrat, hrat] at hc'
  rw [← hc']
  ring

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
