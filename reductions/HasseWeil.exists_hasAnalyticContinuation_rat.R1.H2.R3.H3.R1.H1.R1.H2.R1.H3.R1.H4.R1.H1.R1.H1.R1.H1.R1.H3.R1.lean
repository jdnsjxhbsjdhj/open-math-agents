import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_RubinSilverbergFamily.lean
-- The two Klein forms follow Fermat's Last Theorem in Lean 4, copyright
-- 2026 Anthropic, PBC. Apache-2.0.

/-!
# Comparing the representations on a rational pencil

Use polynomial sections on the smooth locus. Having a basis on every
smooth fibre means that each Galois element acts by one of finitely many
matrices. The entries are constant by interpolation of the coordinates of
linear combinations of the two sections.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

open Polynomial WeierstrassCurve
open scoped Classical

/-- Equivariance of the change from an integral to a short model. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a b : ℚ), a = -27 * (W.c₄ : ℚ) → b = -54 * (W.c₆ : ℚ) →
    let K := AlgebraicClosure ℚ
    let V : WeierstrassCurve ℚ := ⟨0,0,0,a,b⟩
    let T := AddSubgroup.torsionBy (W.baseChange K).toAffine.Point 5
    let U := AddSubgroup.torsionBy (V.baseChange K).toAffine.Point 5
    ∃ e : T ≃+ U, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T),
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val ↔
      Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val

/-- Independent polynomial sections from the Klein forms. -/
def H2 : Prop :=
  ∀ a b : ℚ[X],
    (let K := AlgebraicClosure ℚ
     ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
       let n := C α + C β * X
       let d := C γ + C δ * X
       let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20
       let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
         10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30
       a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T) →
    let K := AlgebraicClosure ℚ
    ∃ x y z w : K[X], ∀ t : ℚ, 4 * a.eval t ^ 3 + 27 * b.eval t ^ 2 ≠ 0 →
      let E : WeierstrassCurve ℚ := ⟨0,0,0,a.eval t,b.eval t⟩
      let V := (E.baseChange K).toAffine
      let u := algebraMap ℚ K t
      ∃ (h : V.Nonsingular (x.eval u) (y.eval u)) (k : V.Nonsingular (z.eval u) (w.eval u)),
        (5 : ℕ) • Affine.Point.some _ _ h = 0 ∧ (5 : ℕ) • Affine.Point.some _ _ k = 0 ∧
          ∀ n : ℕ, n • Affine.Point.some _ _ h ≠ Affine.Point.some _ _ k

/-- A pair of independent points generates the entire five-torsion. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (E : WeierstrassCurve K)
    (P Q : E.toAffine.Point), P ≠ 0 → (5 : ℕ) • P = 0 → (5 : ℕ) • Q = 0 →
      (∀ n : ℕ, n • P ≠ Q) →
      let T := AddSubgroup.torsionBy E.toAffine.Point 5
      ∃ e : (ZMod 5 × ZMod 5) ≃+ T, (e (1,0)).val = P ∧ (e (0,1)).val = Q

/-- Constancy of Galois matrices for a polynomial frame over a rational base. -/
def H4 : Prop :=
  ∀ a b : ℚ[X],
    let K := AlgebraicClosure ℚ
    ∀ (x y z w : K[X]) (S : Set ℚ), S.Infinite →
      let E := fun t : ℚ => (⟨0,0,0,a.eval t,b.eval t⟩ : WeierstrassCurve ℚ)
      let T := fun t : ℚ => AddSubgroup.torsionBy ((E t).baseChange K).toAffine.Point 5
      (∀ t ∈ S, let V := ((E t).baseChange K).toAffine
                let u := algebraMap ℚ K t
                ∃ (e : (ZMod 5 × ZMod 5) ≃+ T t)
                  (h : V.Nonsingular (x.eval u) (y.eval u)) (k : V.Nonsingular (z.eval u) (w.eval u)),
                  (e (1,0)).val = Affine.Point.some _ _ h ∧
                  (e (0,1)).val = Affine.Point.some _ _ k) →
      ∀ s ∈ S, ∀ t ∈ S, ∃ f : T s ≃+ T t, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T s),
        Affine.Point.map (W' := (E s).toAffine) σ.toAlgHom P.val = Q.val →
        Affine.Point.map (W' := (E t).toAffine) σ.toAlgHom (f P).val = (f Q).val

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro transfer sections basis rigid a b W V t hW hV ha hb ha' hb' pencil
  have haV : a.eval t = -27 * (V.c₄ : ℚ) := by
    rw [WeierstrassCurve.baseChange,map_c₄] at ha'
    exact ha'
  have hbV : b.eval t = -54 * (V.c₆ : ℚ) := by
    rw [WeierstrassCurve.baseChange,map_c₆] at hb'
    exact hb'
  let S : Set ℚ := {s | 4 * a.eval s ^ 3 + 27 * b.eval s ^ 2 ≠ 0}
  have smooth (U : WeierstrassCurve ℤ) (s : ℚ) (hU : U.Δ ≠ 0)
      (he : a.eval s = -27 * (U.c₄ : ℚ)) (hf : b.eval s = -54 * (U.c₆ : ℚ)) : s ∈ S := by
    have hr : 1728 * (U.Δ : ℚ) = (U.c₄ : ℚ) ^ 3 - (U.c₆ : ℚ) ^ 2 := by
      exact_mod_cast U.c_relation
    have e : 4 * a.eval s ^ 3 + 27 * b.eval s ^ 2 = -78732 * 1728 * (U.Δ : ℚ) := by
      rw [he,hf]
      linear_combination 78732 * hr
    change 4 * a.eval s ^ 3 + 27 * b.eval s ^ 2 ≠ 0
    rw [e]
    exact mul_ne_zero (by norm_num : (-78732 : ℚ) * 1728 ≠ 0) (Int.cast_ne_zero.mpr hU)
  have h0 := smooth W 0 hW ha hb
  have ht := smooth V t hV haV hbV
  have hinf : S.Infinite := by
    let d := 4 * a ^ 3 + 27 * b ^ 2
    have hd : d ≠ 0 := by
      intro e
      apply h0
      simpa only [d, eval_add, eval_mul, eval_pow, eval_ofNat, eval_zero]
        using congrArg (fun q : ℚ[X] => q.eval 0) e
    exact (finite_setOfPred_isRoot hd).infinite_compl.mono (by
      intro s hs
      change d.eval s ≠ 0 at hs
      simpa only [S, Set.mem_setOf_eq, d, eval_add, eval_mul, eval_pow, eval_ofNat] using hs)
  obtain ⟨x,y,z,w,hxy⟩ := sections a b pencil
  obtain ⟨g,hg⟩ := rigid a b x y z w S hinf (by
    intro s hs
    obtain ⟨h,k,hu,hv,hind⟩ := hxy s hs
    obtain ⟨e,he,he'⟩ := basis _ _ _ _ (Affine.Point.some_ne_zero h) hu hv hind
    exact ⟨e,h,k,he,he'⟩) 0 h0 t ht
  obtain ⟨f,hf⟩ := transfer W _ _ ha hb
  obtain ⟨e,he⟩ := transfer V _ _ haV hbV
  refine ⟨(f.trans g).trans e.symm, ?_⟩
  intro σ P Q h
  apply (he σ _ _).mpr
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact hg σ _ _ ((hf σ P Q).mp h)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
