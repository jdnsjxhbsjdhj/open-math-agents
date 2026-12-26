import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace ReduceEigen

/-- The reductions of the relations on a nonzero vector span a proper subspace.
Otherwise one could lift the rows of the identity to a singular matrix. -/
private lemma reduce_relations (n : ℕ) (x : Fin n → ℂ) (hx : x ≠ 0)
    (R : Subring ℂ) {K : Type} [Field K] (π : R →+* K) (hsurj : Function.Surjective π) :
    ∃ y : Fin n → K, y ≠ 0 ∧ ∀ r : Fin n → R,
      (∑ i, R.subtype (r i) * x i) = 0 → (∑ i, π (r i) * y i) = 0 := by
  let W : Submodule K (Fin n → K) :=
    { carrier := {y | ∃ r : Fin n → R, (∀ i, π (r i) = y i) ∧
          (∑ i, R.subtype (r i) * x i) = 0}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro y z ⟨r, hr, er⟩ ⟨s, hs, es⟩
        refine ⟨r + s, ?_, ?_⟩
        · intro i
          simp only [Pi.add_apply, map_add, hr, hs]
        · simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
            er, es, add_zero]
      smul_mem' := by
        rintro c y ⟨r, hr, er⟩
        obtain ⟨d, rfl⟩ := hsurj c
        refine ⟨fun i => d * r i, ?_, ?_⟩
        · intro i
          simp only [map_mul, hr, Pi.smul_apply, smul_eq_mul]
        · simp only [map_mul, mul_assoc, ← Finset.mul_sum, er, mul_zero] }
  have hW : W ≠ ⊤ := by
    intro ht
    have liftRow (i : Fin n) : ∃ r : Fin n → R,
        (∀ j, π (r j) = (1 : Matrix (Fin n) (Fin n) K) i j) ∧
        (∑ j, R.subtype (r j) * x j) = 0 := by
      change (fun j => (1 : Matrix (Fin n) (Fin n) K) i j) ∈ W
      rw [ht]
      exact Submodule.mem_top
    choose r hr using liftRow
    let B : Matrix (Fin n) (Fin n) R := Matrix.of r
    have hm : π.mapMatrix B = 1 := by
      ext i j
      exact (hr i).1 j
    have hc : (R.subtype.mapMatrix B).mulVec x = 0 := by
      funext i
      exact (hr i).2
    have hd : B.det = 0 := by
      by_contra hn
      apply hx
      refine Matrix.eq_zero_of_mulVec_eq_zero ?_ hc
      rw [← RingHom.map_det]
      exact (map_ne_zero_iff _ R.subtype_injective).mpr hn
    have h := π.map_det B
    rw [hd, map_zero, hm, Matrix.det_one] at h
    exact zero_ne_one h
  obtain ⟨φ, hφ, hk⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  let e := Pi.basisFun K (Fin n)
  let y : Fin n → K := fun i => φ (e i)
  have repr (v : Fin n → K) : (∑ i, v i * y i) = φ v := by
    simpa only [e, y, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul]
      using congrArg φ (e.sum_repr v)
  have hy : y ≠ 0 := by
    intro hz
    apply hφ
    apply LinearMap.ext
    intro v
    rw [← repr v, hz]
    simp
  refine ⟨y, hy, ?_⟩
  intro r hr
  have hmem : (fun i => π (r i)) ∈ W := ⟨r, fun _ => rfl, hr⟩
  exact (repr (fun i => π (r i))).trans (LinearMap.mem_ker.mp (hk hmem))

private def shifted {n : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) ℤ)
    (a : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (M i j : R) - if i = j then a else 0

private lemma shifted_iff {n : ℕ} {R K : Type} [CommRing R] [Field K] (π : R →+* K)
    (M : Matrix (Fin n) (Fin n) ℤ) (a : R) (v : Fin n → K) :
    ((shifted M a).map π).mulVec v = 0 ↔
      (M.map (Int.castRingHom K)).mulVec v = π a • v := by
  have h : (shifted M a).map π =
      M.map (Int.castRingHom K) - π a • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    by_cases he : i = j <;> simp [shifted, Matrix.one_apply, he]
  rw [h, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

theorem lift (n : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ) (b : ℕ → ℂ)
    (x : Fin n → ℂ) (hx : x ≠ 0)
    (he : ∀ p : ℕ, p.Prime →
      ((T p).map (Int.castRingHom ℂ)).mulVec x = b p • x) :
    (∀ p : ℕ, p.Prime → IsIntegral ℤ (b p)) ∧
    ∀ (R : Subring ℂ) (I : Ideal R) [I.IsMaximal] (hb : ∀ p : ℕ, p.Prime → b p ∈ R),
      ∃ y : Fin n → R ⧸ I, y ≠ 0 ∧ ∀ (p : ℕ) (hp : p.Prime),
        ((T p).map (Int.castRingHom (R ⧸ I))).mulVec y =
          (Ideal.Quotient.mk I ⟨b p, hb p hp⟩) • y := by
  constructor
  · intro p hp
    have hv : Module.End.HasEigenvalue ((T p).map (Int.castRingHom ℂ)).toLin' (b p) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, hx⟩
      rw [Matrix.toLin'_apply]
      exact he p hp
    have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hv
    rw [Matrix.charpoly_toLin', Matrix.charpoly_map] at hr
    refine ⟨(T p).charpoly, (T p).charpoly_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact hr
  · intro R I hI hb
    letI : Field (R ⧸ I) := Ideal.Quotient.field I
    obtain ⟨y, hy, hrel⟩ := reduce_relations n x hx R (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
    refine ⟨y, hy, ?_⟩
    intro p hp
    let a : R := ⟨b p, hb p hp⟩
    apply (shifted_iff (Ideal.Quotient.mk I) (T p) a y).mp
    have hrow := (shifted_iff R.subtype (T p) a x).mpr (he p hp)
    funext i
    exact hrel (fun j => shifted (T p) a i j) (congrFun hrow i)

end ReduceEigen

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 :=
  ReduceEigen.lift
