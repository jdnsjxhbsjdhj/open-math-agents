import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction R1 of
`EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2`.

Decomposes the Bhargava-Shankar / Fisher 5-Selmer orbit parametrization into three independent
pillars:
1. `H1`: Finiteness of the canonical 5-Selmer group `Sel_5(E)` (Weak Mordell-Weil).
2. `H2`: Heisenberg / Kostant 5-torsion stabilizer theorem for `v0(E.A, E.B)` in `G5Tilde(Qbar)`.
3. `H3`: Vanishing of the period-index / Brauer obstruction for 5-Selmer cocycles in
   `H^1(Q, G5Tilde / G_m)`.

Unconditionally proved inside this reduction:
- Exact equivalence between `M.rank <= 2` and vanishing of all five `4 x 4` Pfaffians for every
  `5 x 5` skew-symmetric matrix `M` over a characteristic-zero field, plus invariance of `rank <= 2`
  under field extensions.
- Exact identification of the rank-<=2 locus of the Kostant 5-covering `v0(E.A, E.B)` over any
  characteristic-zero field `K` with the image of `E(K)` under the degree-5 embedding
  `[1 : x : y : x^2 : x*y]` (and `[0 : 0 : 0 : 0 : 1]` at infinity).
- Uniqueness of the stabilizer lift up to the central scaling kernel `scaleG5`, proved by
  polynomial vanishing on `E(Qbar)` and explicit matrix elimination on `v0(A, B)`.
- Polynomial transfer of the translation action `isTrans` from `E(Qbar)` to `E(L)` for every
  characteristic-zero field extension `L / Qbar`.
- Hilbert Nullstellensatz descent of the `G5Tilde(C)`-orbit condition to `G5Tilde(Qbar)`.
- Explicit Galois descent for `G5Tilde(Qbar) / Qbar^*` to `G5Tilde(Q)` (no cohomology needed).
- Equivalence between local solubility `sol K v` and the local Kummer condition `loc K xi` at
  `K = R` and `K = Q_p`.
- Injective maps `orbs(E.A, E.B) -> Sel_5(E)` and `Sel_5(E) -> Option (orbs(E.A, E.B))`, assembling
  `H1`, `H2`, and `H3` to close the parent hypothesis.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine Matrix
open scoped BigOperators Classical

/- Part 1: Basic `G5Tilde` group action, central kernel `scaleG5`, and `v0` helpers -/

private abbrev Qbar := AlgebraicClosure ℚ
private abbrev GQ := Qbar ≃ₐ[ℚ] Qbar
private abbrev G5T (R : Type*) [CommRing R] := GL (Fin 5) R × GL (Fin 5) R

private def d1G5 {R : Type*} [CommRing R] (g : G5T R) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private def actV5 (R : Type*) [CommRing R] (g : G5T R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) : Fin 5 → Matrix (Fin 5) (Fin 5) R :=
  fun i => ∑ j : Fin 5, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

private def eSkew (p q : Fin 5) (c : ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0

private def v0Std (a b : ℤ) : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ :=
  ![eSkew 0 2 1 + eSkew 2 4 (-a) + eSkew 3 4 b,
    eSkew 0 3 1 + eSkew 1 2 1,
    eSkew 0 4 1 + eSkew 2 3 (-1),
    eSkew 1 3 1 + eSkew 2 4 (-1),
    eSkew 1 4 1]

private def mvK (K : Type*) [Field K] [CharZero K] (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) :
    Fin 5 → Matrix (Fin 5) (Fin 5) K :=
  fun i => (v i).map (Rat.castHom K)

private def relQ (u v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) : Prop :=
  ∃ g : G5T ℚ, d1G5 g ∧ actV5 ℚ g u = v

private def mapGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin 5) R) :
    GL (Fin 5) S :=
  Units.map (RingHom.mapMatrix f).toMonoidHom A

private def mapG5 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : G5T R) : G5T S :=
  (mapGL f g.1, mapGL f g.2)

private def mapV5 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) : Fin 5 → Matrix (Fin 5) (Fin 5) S :=
  fun i => (v i).map f

private def scaleG5 {R : Type*} [CommRing R] (μ : Rˣ) : G5T R :=
  (Units.map (Matrix.scalar (Fin 5)).toMonoidHom (μ⁻¹ ^ 2),
   Units.map (Matrix.scalar (Fin 5)).toMonoidHom μ)

private lemma mapGL_val {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin 5) R) :
    (mapGL f A : Matrix (Fin 5) (Fin 5) S) = (A : Matrix (Fin 5) (Fin 5) R).map f := rfl

private lemma mapGL_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : GL (Fin 5) R) :
    mapGL f (A * B) = mapGL f A * mapGL f B := by
  simp [mapGL]

private lemma mapGL_inv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin 5) R) :
    mapGL f A⁻¹ = (mapGL f A)⁻¹ := by
  simp [mapGL]

private lemma mapGL_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (A : GL (Fin 5) R) :
    mapGL (g.comp f) A = mapGL g (mapGL f A) := by
  ext i j
  simp [mapGL_val]

private lemma mapGL_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin 5) R) :
    ((mapGL f A).det : S) = f (A.det : R) := by
  change (mapGL f A : Matrix (Fin 5) (Fin 5) S).det = f (A : Matrix (Fin 5) (Fin 5) R).det
  rw [mapGL_val, RingHom.map_det]
  rfl

private lemma d1G5_one {R : Type*} [CommRing R] : d1G5 ((1, 1) : G5T R) := by
  simp [d1G5]

private lemma d1G5_mul {R : Type*} [CommRing R] {g h : G5T R} (hg : d1G5 g) (hh : d1G5 h) :
    d1G5 (g.1 * h.1, g.2 * h.2) := by
  simp only [d1G5, map_mul, mul_pow]
  rw [mul_mul_mul_comm, hg, hh, one_mul]

private lemma d1G5_inv {R : Type*} [CommRing R] {g : G5T R} (hg : d1G5 g) :
    d1G5 (g.1⁻¹, g.2⁻¹) := by
  simp only [d1G5, map_inv, inv_pow]
  have h1 : g.1.det⁻¹ * (g.2.det ^ 2)⁻¹ = (g.1.det * g.2.det ^ 2)⁻¹ := by
    rw [_root_.mul_inv_rev, mul_comm]
  rw [h1, hg, inv_one]

private lemma d1G5_mul_inv {R : Type*} [CommRing R] {g h : G5T R} (hg : d1G5 g) (hh : d1G5 h) :
    d1G5 (g.1 * h.1⁻¹, g.2 * h.2⁻¹) := by
  simp only [d1G5, map_mul, map_inv, mul_pow, inv_pow]
  rw [mul_mul_mul_comm, hg, one_mul, ← mul_inv, hh, inv_one]

private lemma d1G5_inv_mul {R : Type*} [CommRing R] {g h : G5T R} (hg : d1G5 g) (hh : d1G5 h) :
    d1G5 (g.1⁻¹ * h.1, g.2⁻¹ * h.2) := by
  simp only [d1G5, map_mul, map_inv, mul_pow, inv_pow]
  rw [mul_mul_mul_comm, ← mul_inv, hg, inv_one, one_mul, hh]

private lemma d1G5_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {g : G5T R} (hg : d1G5 g) : d1G5 (mapG5 f g) := by
  apply Units.ext
  change ((mapGL f g.1).det : S) * ((mapGL f g.2).det : S) ^ 2 = 1
  rw [mapGL_det, mapGL_det, ← map_pow, ← map_mul]
  have h1 : (g.1.det : R) * (g.2.det : R) ^ 2 = 1 := by
    simpa [d1G5] using congrArg Units.val hg
  rw [h1, map_one]

private lemma d1G5_coboundary {R : Type*} [CommRing R] (f : R →+* R) {g : G5T R} (hg : d1G5 g) :
    d1G5 (g.1⁻¹ * mapGL f g.1, g.2⁻¹ * mapGL f g.2) := by
  have hf : (mapGL f g.1).det * (mapGL f g.2).det ^ 2 = 1 := by
    apply Units.ext
    change ((mapGL f g.1).det : R) * ((mapGL f g.2).det : R) ^ 2 = 1
    rw [mapGL_det, mapGL_det, ← map_pow, ← map_mul]
    have h1 : (g.1.det : R) * (g.2.det : R) ^ 2 = 1 := by
      simpa [d1G5] using congrArg Units.val hg
    rw [h1, map_one]
  simp only [d1G5, map_mul, map_inv, mul_pow, inv_pow]
  rw [mul_mul_mul_comm, ← mul_inv, hg, inv_one, one_mul, hf]

private lemma scaleG5_val1 {R : Type*} [CommRing R] (μ : Rˣ) :
    ((scaleG5 μ).1 : Matrix (Fin 5) (Fin 5) R) = ((μ⁻¹ ^ 2 : Rˣ) : R) • (1 : Matrix (Fin 5) (Fin 5) R) := by
  ext i j
  change (Matrix.scalar (Fin 5) ((μ⁻¹ ^ 2 : Rˣ) : R)) i j =
    (((μ⁻¹ ^ 2 : Rˣ) : R) • (1 : Matrix (Fin 5) (Fin 5) R)) i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

private lemma scaleG5_val2 {R : Type*} [CommRing R] (μ : Rˣ) :
    ((scaleG5 μ).2 : Matrix (Fin 5) (Fin 5) R) = (μ : R) • (1 : Matrix (Fin 5) (Fin 5) R) := by
  ext i j
  change (Matrix.scalar (Fin 5) (μ : R)) i j = ((μ : R) • (1 : Matrix (Fin 5) (Fin 5) R)) i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

private lemma scaleG5_d1 {R : Type*} [CommRing R] (μ : Rˣ) : d1G5 (scaleG5 μ) := by
  apply Units.ext
  change (((scaleG5 μ).1 : Matrix (Fin 5) (Fin 5) R).det) *
    (((scaleG5 μ).2 : Matrix (Fin 5) (Fin 5) R).det) ^ 2 = 1
  rw [scaleG5_val1, scaleG5_val2, Matrix.det_smul, Matrix.det_smul, Matrix.det_one]
  simp only [Fintype.card_fin, mul_one, Units.val_pow_eq_pow_val]
  calc (((μ⁻¹ : Rˣ) : R) ^ 2) ^ 5 * ((μ : R) ^ 5) ^ 2
      = (((μ⁻¹ : Rˣ) : R) * (μ : R)) ^ 10 := by ring
    _ = 1 := by simp

private lemma actV5_one (R : Type*) [CommRing R] (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    actV5 R (1, 1) v = v := by
  funext i
  simp [actV5, Matrix.one_apply]

private lemma actV5_mul (R : Type*) [CommRing R] (g h : G5T R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    actV5 R (g.1 * h.1, g.2 * h.2) v = actV5 R g (actV5 R h v) := by
  funext i
  dsimp only [actV5]
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.transpose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.sum_smul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

private lemma actV5_scale {R : Type*} [CommRing R] (μ : Rˣ)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    actV5 R (scaleG5 μ) v = v := by
  funext i
  dsimp only [actV5]
  rw [scaleG5_val1, scaleG5_val2]
  have h1 : ((μ⁻¹ : Rˣ) : R) ^ 2 * ((μ : R) * (μ : R)) = 1 := by
    calc ((μ⁻¹ : Rˣ) : R) ^ 2 * ((μ : R) * (μ : R))
        = (((μ⁻¹ : Rˣ) : R) * (μ : R)) ^ 2 := by ring
      _ = 1 := by simp
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, Matrix.mul_one, smul_smul, Units.val_pow_eq_pow_val, ite_mul, zero_mul,
    h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma actV5_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : G5T R) (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) :
    mapV5 f (actV5 R g v) = actV5 S (mapG5 f g) (mapV5 f v) := by
  funext i
  ext r s
  dsimp only [mapV5, actV5, mapG5]
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul, mapGL_val]

private lemma actV5_preserves_skew (R : Type*) [CommRing R] (g : G5T R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) (hv : ∀ i : Fin 5, (v i)ᵀ = -(v i)) :
    ∀ i : Fin 5, (actV5 R g v i)ᵀ = -(actV5 R g v i) := by
  intro i
  dsimp only [actV5]
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hv j]
  simp [Matrix.mul_assoc]

private lemma actV5_linear_comb {R : Type*} [CommRing R] (g : G5T R)
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) R) (x : Fin 5 → R) :
    (∑ i : Fin 5, x i • actV5 R g v i) =
      g.2.1 * (∑ j : Fin 5, (g.1.1ᵀ *ᵥ x) j • v j) * g.2.1ᵀ := by
  dsimp only [actV5]
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_sum, Matrix.sum_mul,
    mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma relQ_equiv : Equivalence relQ := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact ⟨(1, 1), d1G5_one, actV5_one ℚ v⟩
  · rintro u v ⟨g, hg, rfl⟩
    exact ⟨(g.1⁻¹, g.2⁻¹), d1G5_inv hg, by rw [← actV5_mul]; simp [actV5_one]⟩
  · rintro u v w ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨(h.1 * g.1, h.2 * g.2), d1G5_mul hh hg, actV5_mul ℚ h g u⟩

private lemma eSkew_skew {p q : Fin 5} (hpq : p ≠ q) (c : ℚ) :
    (eSkew p q c)ᵀ = -(eSkew p q c) := by
  ext a b
  dsimp only [eSkew, Matrix.transpose_apply, Matrix.neg_apply]
  split_ifs <;> simp_all

private lemma v0Std_skew (a b : ℤ) (i : Fin 5) : (v0Std a b i)ᵀ = -(v0Std a b i) := by
  fin_cases i
  · change (eSkew 0 2 1 + eSkew 2 4 (-a) + eSkew 3 4 b)ᵀ =
      -(eSkew 0 2 1 + eSkew 2 4 (-a) + eSkew 3 4 b)
    rw [Matrix.transpose_add, Matrix.transpose_add, eSkew_skew (by decide),
      eSkew_skew (by decide), eSkew_skew (by decide), ← neg_add, ← neg_add]
  · change (eSkew 0 3 1 + eSkew 1 2 1)ᵀ = -(eSkew 0 3 1 + eSkew 1 2 1)
    rw [Matrix.transpose_add, eSkew_skew (by decide), eSkew_skew (by decide), ← neg_add]
  · change (eSkew 0 4 1 + eSkew 2 3 (-1))ᵀ = -(eSkew 0 4 1 + eSkew 2 3 (-1))
    rw [Matrix.transpose_add, eSkew_skew (by decide), eSkew_skew (by decide), ← neg_add]
  · change (eSkew 1 3 1 + eSkew 2 4 (-1))ᵀ = -(eSkew 1 3 1 + eSkew 2 4 (-1))
    rw [Matrix.transpose_add, eSkew_skew (by decide), eSkew_skew (by decide), ← neg_add]
  · change (eSkew 1 4 1)ᵀ = -(eSkew 1 4 1)
    exact eSkew_skew (by decide) _

/- Part 2: `5 x 5` skew-symmetric matrices, `4 x 4` Pfaffians, and rank <= 2 -/

private lemma det_4x4_skew_eq_sq_pf {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 4) (Fin 4) K) (hskew : Aᵀ = -A) :
    A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 := by
  have hdiag : ∀ i : Fin 4, A i i = 0 := by
    intro i
    have hi : A i i = -A i i := by
      have := congrFun (congrFun hskew i) i
      simpa using this
    have h2 : (2 : K) * A i i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hanti : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hskew i) j
    simpa using this
  have h10 : A 1 0 = -A 0 1 := hanti 0 1
  have h20 : A 2 0 = -A 0 2 := hanti 0 2
  have h30 : A 3 0 = -A 0 3 := hanti 0 3
  have h21 : A 2 1 = -A 1 2 := hanti 1 2
  have h31 : A 3 1 = -A 1 3 := hanti 1 3
  have h32 : A 3 2 = -A 2 3 := hanti 2 3
  have h00 : A 0 0 = 0 := hdiag 0
  have h11 : A 1 1 = 0 := hdiag 1
  have h22 : A 2 2 = 0 := hdiag 2
  have h33 : A 3 3 = 0 := hdiag 3
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.det_fin_three,
    Fin.succAbove, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

private def pf5 {K : Type*} [CommRing K] (M : Matrix (Fin 5) (Fin 5) K) (k : Fin 5) : K :=
  let idx : Fin 4 → Fin 5 := k.succAbove
  M (idx 0) (idx 1) * M (idx 2) (idx 3) -
    M (idx 0) (idx 2) * M (idx 1) (idx 3) +
    M (idx 0) (idx 3) * M (idx 1) (idx 2)

private lemma pf5_eq_zero_of_rank_le_two {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin 5) (Fin 5) K) (hskew : Mᵀ = -M) (hr : M.rank ≤ 2) (k : Fin 5) :
    pf5 M k = 0 := by
  let idx : Fin 4 → Fin 5 := k.succAbove
  let A : Matrix (Fin 4) (Fin 4) K := M.submatrix idx idx
  have hAskew : Aᵀ = -A := by
    ext i j
    have := congrFun (congrFun hskew (idx i)) (idx j)
    simpa [A, Matrix.submatrix_apply] using this
  have hArank : A.rank ≤ 2 := (Matrix.rank_submatrix_le M idx idx).trans hr
  have hAdet : A.det = 0 := by
    by_contra hne
    have h4 := Matrix.rank_of_det_ne_zero hne
    simp at h4
    omega
  have hsq := det_4x4_skew_eq_sq_pf A hAskew
  rw [hAdet] at hsq
  exact sq_eq_zero_iff.mp hsq.symm

private lemma rank_le_two_of_pf5_eq_zero {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin 5) (Fin 5) K) (hskew : Mᵀ = -M) (hpf : ∀ k : Fin 5, pf5 M k = 0) :
    M.rank ≤ 2 := by
  have hdiag : ∀ i : Fin 5, M i i = 0 := by
    intro i
    have hi : M i i = -M i i := by
      have := congrFun (congrFun hskew i) i
      simpa using this
    have h2 : (2 : K) * M i i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hanti : ∀ i j : Fin 5, M j i = -M i j := fun i j => by
    have := congrFun (congrFun hskew i) j
    simpa using this
  by_cases hM0 : M = 0
  · rw [hM0, Matrix.rank_zero]; omega
  · have hex : ∃ i₀ j₀ : Fin 5, M i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hM0 (Matrix.ext h)
    rcases hex with ⟨i₀, j₀, hne⟩
    let c : K := (M i₀ j₀)⁻¹
    let U : Matrix (Fin 5) (Fin 2) K :=
      fun r t => if t = 0 then c * M r j₀ else -(c * M r i₀)
    let V : Matrix (Fin 2) (Fin 5) K :=
      fun t s => if t = 0 then M i₀ s else M j₀ s
    have hM_eq : M = U * V := by
      ext r s
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [U, V, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat,
        neg_mul]
      have hquad : M i₀ j₀ * M r s = M r j₀ * M i₀ s - M r i₀ * M j₀ s := by
        let pf4 (a b c d : Fin 5) : K := M a b * M c d - M a c * M b d + M a d * M b c
        have hswap12 : ∀ a b c d, pf4 b a c d = -pf4 a b c d := fun a b c d => by
          dsimp only [pf4]; rw [hanti a b]; ring
        have hswap23 : ∀ a b c d, pf4 a c b d = -pf4 a b c d := fun a b c d => by
          dsimp only [pf4]; rw [hanti b c]; ring
        have hswap34 : ∀ a b c d, pf4 a b d c = -pf4 a b c d := fun a b c d => by
          dsimp only [pf4]; rw [hanti c d]; ring
        have heq12 : ∀ a c d, pf4 a a c d = 0 := fun a c d => by
          dsimp only [pf4]; rw [hdiag a]; ring
        have heq23 : ∀ a b d, pf4 a b b d = 0 := fun a b d => by
          dsimp only [pf4]; rw [hdiag b]; ring
        have heq34 : ∀ a b c, pf4 a b c c = 0 := fun a b c => by
          dsimp only [pf4]; rw [hdiag c]; ring
        have hsorted : ∀ a b c d : Fin 5, a < b → b < c → c < d → pf4 a b c d = 0 := by
          intro a b c d hab hbc hcd
          have hlt : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val := ⟨hab, hbc, hcd⟩
          have ha : a = 0 ∨ a = 1 := by omega
          rcases ha with rfl | rfl
          · have hb : b = 1 ∨ b = 2 := by omega
            rcases hb with rfl | rfl
            · have hc : c = 2 ∨ c = 3 := by omega
              rcases hc with rfl | rfl
              · have hd : d = 3 ∨ d = 4 := by omega
                rcases hd with rfl | rfl
                · simpa [pf4, pf5, Fin.succAbove] using hpf 4
                · simpa [pf4, pf5, Fin.succAbove] using hpf 3
              · have hd : d = 4 := by omega
                subst hd; simpa [pf4, pf5, Fin.succAbove] using hpf 2
            · have hc : c = 3 := by omega
              have hd : d = 4 := by omega
              subst hc; subst hd; simpa [pf4, pf5, Fin.succAbove] using hpf 1
          · have hb : b = 2 := by omega
            have hc : c = 3 := by omega
            have hd : d = 4 := by omega
            subst hb; subst hc; subst hd; simpa [pf4, pf5, Fin.succAbove] using hpf 0
        have hle3 : ∀ a b c d : Fin 5, a ≤ b → b ≤ c → c ≤ d → pf4 a b c d = 0 := by
          intro a b c d hab hbc hcd
          rcases eq_or_lt_of_le hab with rfl | hab'
          · exact heq12 _ _ _
          rcases eq_or_lt_of_le hbc with rfl | hbc'
          · exact heq23 _ _ _
          rcases eq_or_lt_of_le hcd with rfl | hcd'
          · exact heq34 _ _ _
          exact hsorted a b c d hab' hbc' hcd'
        have hle2 : ∀ a b c d : Fin 5, a ≤ b → b ≤ c → pf4 a b c d = 0 := by
          intro a b c d hab hbc
          by_cases hcd : c ≤ d
          · exact hle3 a b c d hab hbc hcd
          · rw [← neg_eq_zero, ← hswap34]
            by_cases hbd : b ≤ d
            · exact hle3 a b d c hab hbd (le_of_not_ge hcd)
            · rw [← neg_eq_zero, ← hswap23]
              by_cases had : a ≤ d
              · exact hle3 a d b c had (le_of_not_ge hbd) hbc
              · rw [← neg_eq_zero, ← hswap12]
                exact hle3 d a b c (le_of_not_ge had) hab hbc
        have hle1 : ∀ a b c d : Fin 5, a ≤ b → pf4 a b c d = 0 := by
          intro a b c d hab
          by_cases hbc : b ≤ c
          · exact hle2 a b c d hab hbc
          · rw [← neg_eq_zero, ← hswap23]
            by_cases hac : a ≤ c
            · exact hle2 a c b d hac (le_of_not_ge hbc)
            · rw [← neg_eq_zero, ← hswap12]
              exact hle2 c a b d (le_of_not_ge hac) hab
        have hall : ∀ a b c d : Fin 5, pf4 a b c d = 0 := by
          intro a b c d
          by_cases hab : a ≤ b
          · exact hle1 a b c d hab
          · rw [← neg_eq_zero, ← hswap12]
            exact hle1 b a c d (le_of_not_ge hab)
        have hz := hall i₀ j₀ r s
        dsimp only [pf4] at hz
        rw [hanti i₀ r, hanti j₀ r]
        linear_combination hz
      calc M r s = c * (M i₀ j₀ * M r s) := by
            dsimp only [c]; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = c * (M r j₀ * M i₀ s - M r i₀ * M j₀ s) := by rw [hquad]
        _ = c * M r j₀ * M i₀ s + -(c * M r i₀) * M j₀ s := by ring
    rw [hM_eq]
    calc (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ 2 := Matrix.rank_le_width U

private lemma rank_map_le_two_of_skew {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (M : Matrix (Fin 5) (Fin 5) K) (hskew : Mᵀ = -M)
    (hr : (M.map f).rank ≤ 2) : M.rank ≤ 2 := by
  refine rank_le_two_of_pf5_eq_zero M hskew fun k => ?_
  have hskewL : (M.map f)ᵀ = -(M.map f) := by
    ext i j
    have := congrFun (congrFun hskew i) j
    simpa [Matrix.map_apply, map_neg] using congrArg f this
  have hpfL := pf5_eq_zero_of_rank_le_two (M.map f) hskewL hr k
  have hmap_pf : pf5 (M.map f) k = f (pf5 M k) := by
    simp [pf5, Matrix.map_apply]
  rw [hmap_pf] at hpfL
  exact f.injective (by rwa [map_zero])

/- Part 3: Degree-5 embedding `embedE` of `E(K)` and exact identification of `C_{v0}(K)` -/

private def embedE {K : Type*} [Field K] [CharZero K] (E : RatEllipticCurve)
    (P : (E.toWeierstrass.baseChange K).Point) : Fin 5 → K :=
  Point.casesOn P ![0, 0, 0, 0, 1] (fun x y _ => ![1, x, y, x ^ 2, x * y])

private lemma embedE_ne_zero {K : Type*} [Field K] [CharZero K] (E : RatEllipticCurve)
    (P : (E.toWeierstrass.baseChange K).Point) : embedE E P ≠ 0 := by
  cases P with
  | zero =>
    intro h
    have := congrFun h 4
    simp [embedE] at this
  | some x y hns =>
    intro h
    have := congrFun h 0
    simp [embedE] at this

private lemma embedE_proj_inj {K : Type*} [Field K] [CharZero K] (E : RatEllipticCurve)
    {P₁ P₂ : (E.toWeierstrass.baseChange K).Point} {c : K} (hc : c ≠ 0)
    (h : embedE E P₁ = c • embedE E P₂) : P₁ = P₂ := by
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have h0 := congrFun h 0
      simp [embedE] at h0
      exact (hc h0.symm).elim
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      have h0 := congrFun h 0
      simp [embedE] at h0
    | some x₂ y₂ h₂ =>
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [embedE] at h0 h1 h2
      have hc1 : c = 1 := by linear_combination -h0
      subst hc1
      simp only [one_mul] at h1 h2
      subst h1; subst h2; rfl

private lemma embedE_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (E : RatEllipticCurve) (f : K →ₐ[ℚ] L) (P : (E.toWeierstrass.baseChange K).Point) :
    embedE E (Point.map (W' := E.toWeierstrass) f P) = fun i => f (embedE E P i) := by
  cases P with
  | zero =>
    funext i
    rw [← Point.zero_def, map_zero]
    fin_cases i <;> simp [embedE, Point.zero_def]
  | some x y hns =>
    funext i
    rw [Point.map_some]
    fin_cases i <;> simp [embedE, map_pow, map_mul]

private instance isElliptic_baseChange {K : Type*} [Field K] [CharZero K] (E : RatEllipticCurve) :
    (E.toWeierstrass.baseChange K).IsElliptic where
  isUnit := by
    change IsUnit (E.toWeierstrass.map (algebraMap ℚ K)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.toWeierstrass.isUnit_Δ.map _

private lemma equation_short_iff {K : Type*} [Field K] [CharZero K] (E : RatEllipticCurve)
    (x y : K) :
    (E.toWeierstrass.baseChange K).Equation x y ↔
      y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) := by
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, toWeierstrass, map_zero, map_intCast,
    zero_mul, add_zero]

private lemma v0_rank_le_two_of_embedE {K : Type*} [Field K] [CharZero K] (E : RatEllipticCurve)
    (P : (E.toWeierstrass.baseChange K).Point) :
    (∑ i : Fin 5, embedE E P i • mvK K (v0Std E.A E.B) i).rank ≤ 2 := by
  cases P with
  | zero =>
    let U : Matrix (Fin 5) (Fin 2) K :=
      fun i j => if j = 0 then (if i = 1 then 1 else 0) else (if i = 4 then -1 else 0)
    let V : Matrix (Fin 2) (Fin 5) K :=
      fun j k => if j = 0 then (if k = 4 then 1 else 0) else (if k = 1 then 1 else 0)
    have hM : (∑ i : Fin 5, embedE E (Point.zero : (E.toWeierstrass.baseChange K).Point) i •
        mvK K (v0Std E.A E.B) i) = U * V := by
      ext i k
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;>
        simp [U, V, embedE, mvK, v0Std, eSkew, Fin.sum_univ_five]
    rw [hM]
    calc (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ 2 := Matrix.rank_le_width U
  | some x y hns =>
    have heq : y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) :=
      (equation_short_iff E x y).mp hns.1
    let u : Fin 5 → K := ![1, x, 0, y, (E.A : K) + x ^ 2]
    let v : Fin 5 → K := ![0, 0, 1, x, y]
    let U : Matrix (Fin 5) (Fin 2) K := fun i j => if j = 0 then u i else -v i
    let V : Matrix (Fin 2) (Fin 5) K := fun j k => if j = 0 then v k else u k
    have hM : (∑ i : Fin 5, embedE E (.some x y hns) i • mvK K (v0Std E.A E.B) i) = U * V := by
      ext i k
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;>
        simp [U, V, u, v, embedE, mvK, v0Std, eSkew, Fin.sum_univ_five,
          Rat.coe_castHom, Rat.cast_intCast] <;>
        (first | linear_combination | linear_combination -heq | linear_combination heq)
    rw [hM]
    calc (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ 2 := Matrix.rank_le_width U

private lemma exists_embedE_of_v0_rank_le_two {K : Type*} [Field K] [CharZero K]
    (E : RatEllipticCurve) {z : Fin 5 → K} (hz : z ≠ 0)
    (hr : (∑ i : Fin 5, z i • mvK K (v0Std E.A E.B) i).rank ≤ 2) :
    ∃ (P : (E.toWeierstrass.baseChange K).Point) (c : K), c ≠ 0 ∧ z = c • embedE E P := by
  let M : Matrix (Fin 5) (Fin 5) K := ∑ i : Fin 5, z i • mvK K (v0Std E.A E.B) i
  have hskew : Mᵀ = -M := by
    dsimp only [M]
    rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_smul, ← smul_neg]
    congr 1
    ext r s
    have h1 := congrFun (congrFun (v0Std_skew E.A E.B i) r) s
    simpa [mvK, Matrix.map_apply, map_neg] using congrArg (Rat.castHom K) h1
  have h0 := pf5_eq_zero_of_rank_le_two M hskew hr 0
  have h1 := pf5_eq_zero_of_rank_le_two M hskew hr 1
  have h3 := pf5_eq_zero_of_rank_le_two M hskew hr 3
  have h4 := pf5_eq_zero_of_rank_le_two M hskew hr 4
  simp [pf5, Fin.succAbove, M, mvK, v0Std, eSkew, Fin.sum_univ_five, map_intCast, Rat.cast_intCast] at h0 h1 h3 h4
  by_cases hz0 : z 0 = 0
  · rw [hz0] at h0 h1 h4
    have hz1 : z 1 = 0 := by
      have : z 1 * z 1 = 0 := by linear_combination h4
      exact mul_self_eq_zero.mp this
    rw [hz1] at h1
    have hz2 : z 2 = 0 := by
      have : z 2 * z 2 = 0 := by linear_combination -h1
      exact mul_self_eq_zero.mp this
    rw [hz2] at h0
    have hz3 : z 3 = 0 := by
      have : z 3 * z 3 = 0 := by linear_combination h0
      exact mul_self_eq_zero.mp this
    have hz4 : z 4 ≠ 0 := by
      intro h40
      apply hz
      funext i
      fin_cases i <;> assumption
    refine ⟨.zero, z 4, hz4, ?_⟩
    funext i
    fin_cases i <;> simp [embedE, hz0, hz1, hz2, hz3]
  · let x : K := z 1 / z 0
    let y : K := z 2 / z 0
    have hz3 : z 3 = z 0 * x ^ 2 := by
      have h4' : z 0 * z 3 = z 1 * z 1 := by linear_combination -h4
      dsimp only [x]
      calc z 3 = (z 0)⁻¹ * (z 0 * z 3) := by rw [inv_mul_cancel_left₀ hz0]
        _ = (z 0)⁻¹ * (z 1 * z 1) := by rw [h4']
        _ = z 0 * (z 1 / z 0) ^ 2 := by field_simp [hz0]
    have hz4 : z 4 = z 0 * (x * y) := by
      have h3' : z 0 * z 4 = z 1 * z 2 := by linear_combination -h3
      dsimp only [x, y]
      calc z 4 = (z 0)⁻¹ * (z 0 * z 4) := by rw [inv_mul_cancel_left₀ hz0]
        _ = (z 0)⁻¹ * (z 1 * z 2) := by rw [h3']
        _ = z 0 * (z 1 / z 0 * (z 2 / z 0)) := by field_simp [hz0]
    have heq : y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) := by
      have h1' : z 2 ^ 2 = z 1 * z 3 + (E.A : K) * z 0 * z 1 + (E.B : K) * z 0 ^ 2 := by
        linear_combination -h1
      have hz02 : z 0 ^ 2 ≠ 0 := pow_ne_zero 2 hz0
      apply mul_left_cancel₀ hz02
      have h3x : z 0 ^ 2 * x ^ 3 = z 1 * z 3 := by
        rw [hz3]; dsimp only [x]; field_simp [hz0]; try ring
      have h1x : z 0 ^ 2 * x = z 0 * z 1 := by dsimp only [x]; field_simp [hz0]
      have h2y : z 0 ^ 2 * y ^ 2 = z 2 ^ 2 := by dsimp only [y]; field_simp [hz0]
      linear_combination h2y + h1' - h3x - (E.A : K) * h1x
    have hns : (E.toWeierstrass.baseChange K).Nonsingular x y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp ((equation_short_iff E x y).mpr heq)
    refine ⟨.some x y hns, z 0, hz0, ?_⟩
    funext i
    fin_cases i
    · simp [embedE]
    · simp [embedE, x, mul_div_cancel₀ _ hz0]
    · simp [embedE, y, mul_div_cancel₀ _ hz0]
    · simp [embedE, hz3]
    · simp [embedE, hz4]

/- Part 4: `QuadPoly`, scalar stabilizer uniqueness, and `E(Qbar) -> E(L)` transfer -/

private structure QuadPoly (A B : Qbar) where
  p : Polynomial Qbar
  q : Polynomial Qbar

private noncomputable def QuadPoly.evalL {A B : Qbar} {L : Type*} [Field L] (ι : Qbar →+* L)
    (x y : L) (f : QuadPoly A B) : L :=
  Polynomial.eval₂ ι x f.p + y * Polynomial.eval₂ ι x f.q

private noncomputable def QuadPoly.const {A B : Qbar} (c : Qbar) : QuadPoly A B :=
  ⟨Polynomial.C c, 0⟩

private noncomputable def QuadPoly.varX (A B : Qbar) : QuadPoly A B :=
  ⟨Polynomial.X, 0⟩

private noncomputable def QuadPoly.varY (A B : Qbar) : QuadPoly A B :=
  ⟨0, 1⟩

private noncomputable def QuadPoly.add {A B : Qbar} (f g : QuadPoly A B) : QuadPoly A B :=
  ⟨f.p + g.p, f.q + g.q⟩

private noncomputable def QuadPoly.sub {A B : Qbar} (f g : QuadPoly A B) : QuadPoly A B :=
  ⟨f.p - g.p, f.q - g.q⟩

private noncomputable def QuadPoly.mul {A B : Qbar} (f g : QuadPoly A B) : QuadPoly A B :=
  let cubic : Polynomial Qbar := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  ⟨f.p * g.p + f.q * g.q * cubic, f.p * g.q + f.q * g.p⟩

private lemma QuadPoly.evalL_const {A B : Qbar} {L : Type*} [Field L] (ι : Qbar →+* L)
    (x y : L) (c : Qbar) : (QuadPoly.const c : QuadPoly A B).evalL ι x y = ι c := by
  simp [QuadPoly.evalL, QuadPoly.const]

private lemma QuadPoly.evalL_varX {A B : Qbar} {L : Type*} [Field L] (ι : Qbar →+* L)
    (x y : L) : (QuadPoly.varX A B).evalL ι x y = x := by
  simp [QuadPoly.evalL, QuadPoly.varX]

private lemma QuadPoly.evalL_varY {A B : Qbar} {L : Type*} [Field L] (ι : Qbar →+* L)
    (x y : L) : (QuadPoly.varY A B).evalL ι x y = y := by
  simp [QuadPoly.evalL, QuadPoly.varY]

private lemma QuadPoly.evalL_add {A B : Qbar} {L : Type*} [Field L] (ι : Qbar →+* L)
    (x y : L) (f g : QuadPoly A B) :
    (f.add g).evalL ι x y = f.evalL ι x y + g.evalL ι x y := by
  simp only [QuadPoly.evalL, QuadPoly.add, Polynomial.eval₂_add]
  ring

private lemma QuadPoly.evalL_sub {A B : Qbar} {L : Type*} [Field L] (ι : Qbar →+* L)
    (x y : L) (f g : QuadPoly A B) :
    (f.sub g).evalL ι x y = f.evalL ι x y - g.evalL ι x y := by
  simp only [QuadPoly.evalL, QuadPoly.sub, Polynomial.eval₂_sub]
  ring

private lemma QuadPoly.evalL_mul {A B : Qbar} {L : Type*} [Field L] (ι : Qbar →+* L)
    {x y : L} (heq : y ^ 2 = x ^ 3 + ι A * x + ι B) (f g : QuadPoly A B) :
    (f.mul g).evalL ι x y = f.evalL ι x y * g.evalL ι x y := by
  simp only [QuadPoly.evalL, QuadPoly.mul, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  linear_combination -(Polynomial.eval₂ ι x f.q * Polynomial.eval₂ ι x g.q) * heq

private lemma quadPoly_eq_zero_of_vanish_on_curve {A B : Qbar} (f : QuadPoly A B)
    (S : Finset Qbar)
    (h : ∀ x y : Qbar, x ∉ S → y ^ 2 = x ^ 3 + A * x + B → f.evalL (RingHom.id Qbar) x y = 0) :
    f.p = 0 ∧ f.q = 0 := by
  let cubic : Polynomial Qbar := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  have hcubic_ne : cubic ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun r : Polynomial Qbar => r.coeff 3) h0
    simp [cubic] at hcoeff
  have hvan : ∀ x : Qbar, x ∉ S → cubic.eval x ≠ 0 → f.p.eval x = 0 ∧ f.q.eval x = 0 := by
    intro x hxS hcx
    have hroots : ∃ y : Qbar, y ^ 2 = x ^ 3 + A * x + B := by
      let poly : Polynomial Qbar := Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + A * x + B)
      have hdeg : poly.degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]
        decide
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_root poly hdeg
      refine ⟨y, ?_⟩
      simp only [Polynomial.IsRoot.def, poly, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy
      exact hy
    obtain ⟨y, hy⟩ := hroots
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hcx
      simp only [cubic, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [← hy, hy0, zero_pow (by decide)]
    have hplus := h x y hxS hy
    have hminus := h x (-y) hxS (by simpa [neg_sq] using hy)
    simp only [QuadPoly.evalL, Polynomial.eval₂_id] at hplus hminus
    have hp0 : f.p.eval x = 0 := by
      have h2 : (2 : Qbar) * f.p.eval x = 0 := by linear_combination hplus + hminus
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hq0 : f.q.eval x = 0 := by
      have h2y : (2 : Qbar) * y * f.q.eval x = 0 := by linear_combination hplus - hminus
      exact (mul_eq_zero.mp h2y).resolve_left (mul_ne_zero two_ne_zero hy_ne)
    exact ⟨hp0, hq0⟩
  have hpoly_zero : ∀ r : Polynomial Qbar, (∀ x : Qbar, x ∉ S → cubic.eval x ≠ 0 → r.eval x = 0) →
      r = 0 := by
    intro r hr
    by_contra hr_ne
    let bad : Finset Qbar := S ∪ cubic.roots.toFinset ∪ r.roots.toFinset
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset bad
    have hxS : x ∉ S := fun h1 => hx (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    have hxc : cubic.eval x ≠ 0 := by
      intro h0
      exact hx (Finset.mem_union_left _ (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hcubic_ne).mpr h0))))
    have hxr : r.eval x = 0 := hr x hxS hxc
    exact hx (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr hxr)))
  exact ⟨hpoly_zero f.p fun x hxS hcx => (hvan x hxS hcx).1,
         hpoly_zero f.q fun x hxS hcx => (hvan x hxS hcx).2⟩

private lemma scalar_g1_of_fix_embedE (E : RatEllipticCurve) (M : Matrix (Fin 5) (Fin 5) Qbar)
    (hfix : ∀ P : (E.toWeierstrass.baseChange Qbar).Point, ∃ c : Qbar, c ≠ 0 ∧ M *ᵥ embedE E P = c • embedE E P) :
    ∃ lam : Qbar, lam ≠ 0 ∧ M = lam • (1 : Matrix (Fin 5) (Fin 5) Qbar) := by
  have hcol4 : M 0 4 = 0 ∧ M 1 4 = 0 ∧ M 2 4 = 0 ∧ M 3 4 = 0 := by
    obtain ⟨c0, _, hc0⟩ := hfix .zero
    have h0 := congrFun hc0 0; have h1 := congrFun hc0 1
    have h2 := congrFun hc0 2; have h3 := congrFun hc0 3
    simp [embedE, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  have hcol04 := hcol4.1; have hcol14 := hcol4.2.1
  have hcol24 := hcol4.2.2.1; have hcol34 := hcol4.2.2.2
  have hvan_row : ∀ (r : Fin 5) (f : QuadPoly (E.A : Qbar) (E.B : Qbar)),
      (∀ x y : Qbar, y ^ 2 = x ^ 3 + (E.A : Qbar) * x + (E.B : Qbar) →
        f.evalL (RingHom.id Qbar) x y =
          (M *ᵥ ![1, x, y, x ^ 2, x * y]) r -
            (M *ᵥ ![1, x, y, x ^ 2, x * y]) 0 * (![1, x, y, x ^ 2, x * y] : Fin 5 → Qbar) r) →
      f.p = 0 ∧ f.q = 0 := by
    intro r f hf
    refine quadPoly_eq_zero_of_vanish_on_curve f ∅ fun x y _ heq => ?_
    rw [hf x y heq]
    have hns : (E.toWeierstrass.baseChange Qbar).Nonsingular x y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp ((equation_short_iff E x y).mpr heq)
    obtain ⟨c, _, hc⟩ := hfix (.some x y hns)
    have h0 := congrFun hc 0
    have hr := congrFun hc r
    simp only [embedE, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0 hr
    rw [hr, h0]
    ring
  have hcoeff3 : ∀ (a0 a1 a2 a3 : Qbar),
      Polynomial.C a0 + Polynomial.C a1 * Polynomial.X +
      Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a3 * Polynomial.X ^ 3 = 0 →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    intro a0 a1 a2 a3 h
    have c0 := congrArg (fun p : Polynomial Qbar => p.coeff 0) h
    have c1 := congrArg (fun p : Polynomial Qbar => p.coeff 1) h
    have c2 := congrArg (fun p : Polynomial Qbar => p.coeff 2) h
    have c3 := congrArg (fun p : Polynomial Qbar => p.coeff 3) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero, ↓reduceIte,
      show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
      show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
      add_zero, zero_add] at c0 c1 c2 c3
    exact ⟨c0, c1, c2, c3⟩
  have hcoeff1 : ∀ (a0 a1 : Qbar),
      Polynomial.C a0 + Polynomial.C a1 * Polynomial.X = 0 → a0 = 0 ∧ a1 = 0 := by
    intro a0 a1 h
    have h3 := hcoeff3 a0 a1 0 0 (by simpa using h)
    exact ⟨h3.1, h3.2.1⟩
  -- Row 1
  let f1 : QuadPoly (E.A : Qbar) (E.B : Qbar) :=
    ⟨Polynomial.C (M 1 0) + Polynomial.C (M 1 1 - M 0 0) * Polynomial.X +
        Polynomial.C (M 1 3 - M 0 1) * Polynomial.X ^ 2 + Polynomial.C (-M 0 3) * Polynomial.X ^ 3,
     Polynomial.C (M 1 2) + Polynomial.C (-M 0 2) * Polynomial.X⟩
  have hf1 : f1.p = 0 ∧ f1.q = 0 := by
    refine hvan_row 1 f1 fun x y _ => ?_
    simp [f1, QuadPoly.evalL, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hcol04, hcol14]
    ring
  have ⟨h10, h11', h13', h03'⟩ := hcoeff3 _ _ _ _ hf1.1
  have ⟨h12, h02'⟩ := hcoeff1 _ _ hf1.2
  have h11 : M 1 1 = M 0 0 := sub_eq_zero.mp h11'
  have h13 : M 1 3 = M 0 1 := sub_eq_zero.mp h13'
  have h03 : M 0 3 = 0 := neg_eq_zero.mp h03'
  have h02 : M 0 2 = 0 := neg_eq_zero.mp h02'
  -- Row 3
  let f3 : QuadPoly (E.A : Qbar) (E.B : Qbar) :=
    ⟨Polynomial.C (M 3 0) + Polynomial.C (M 3 1) * Polynomial.X +
        Polynomial.C (M 3 3 - M 0 0) * Polynomial.X ^ 2 + Polynomial.C (-M 0 1) * Polynomial.X ^ 3,
     Polynomial.C (M 3 2)⟩
  have hf3 : f3.p = 0 ∧ f3.q = 0 := by
    refine hvan_row 3 f3 fun x y _ => ?_
    simp [f3, QuadPoly.evalL, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hcol04, hcol34, h02, h03]
    ring
  have ⟨h30, h31, h33', h01'⟩ := hcoeff3 _ _ _ _ hf3.1
  have h33 : M 3 3 = M 0 0 := sub_eq_zero.mp h33'
  have h01 : M 0 1 = 0 := neg_eq_zero.mp h01'
  have h32 : M 3 2 = 0 := by simpa [f3] using congrArg (fun r => r.coeff 0) hf3.2
  rw [h01] at h13
  -- Row 2
  let f2 : QuadPoly (E.A : Qbar) (E.B : Qbar) :=
    ⟨Polynomial.C (M 2 0) + Polynomial.C (M 2 1) * Polynomial.X +
        Polynomial.C (M 2 3) * Polynomial.X ^ 2,
     Polynomial.C (M 2 2 - M 0 0)⟩
  have hf2 : f2.p = 0 ∧ f2.q = 0 := by
    refine hvan_row 2 f2 fun x y _ => ?_
    simp [f2, QuadPoly.evalL, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hcol04, hcol24, h01, h02, h03]
    ring
  have h2_all := hcoeff3 (M 2 0) (M 2 1) (M 2 3) 0 (by simpa [f2] using hf2.1)
  have h20 : M 2 0 = 0 := h2_all.1
  have h21 : M 2 1 = 0 := h2_all.2.1
  have h23 : M 2 3 = 0 := h2_all.2.2.1
  have h22 : M 2 2 = M 0 0 := by
    have := congrArg (fun r => r.coeff 0) hf2.2; simp [f2] at this; exact sub_eq_zero.mp this
  -- Row 4
  let f4 : QuadPoly (E.A : Qbar) (E.B : Qbar) :=
    ⟨Polynomial.C (M 4 0) + Polynomial.C (M 4 1) * Polynomial.X +
        Polynomial.C (M 4 3) * Polynomial.X ^ 2,
     Polynomial.C (M 4 2) + Polynomial.C (M 4 4 - M 0 0) * Polynomial.X⟩
  have hf4 : f4.p = 0 ∧ f4.q = 0 := by
    refine hvan_row 4 f4 fun x y _ => ?_
    simp [f4, QuadPoly.evalL, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hcol04, h01, h02, h03]
    ring
  have h4_all := hcoeff3 (M 4 0) (M 4 1) (M 4 3) 0 (by simpa [f4] using hf4.1)
  have h40 : M 4 0 = 0 := h4_all.1
  have h41 : M 4 1 = 0 := h4_all.2.1
  have h43 : M 4 3 = 0 := h4_all.2.2.1
  have ⟨h42, h44'⟩ := hcoeff1 (M 4 2) (M 4 4 - M 0 0) hf4.2
  have h44 : M 4 4 = M 0 0 := sub_eq_zero.mp h44'
  have hlam_ne : M 0 0 ≠ 0 := by
    obtain ⟨c0, hc0_ne, hc0⟩ := hfix .zero
    have h4v := congrFun hc0 4
    simp [embedE, Matrix.mulVec, dotProduct, Fin.sum_univ_five, h44] at h4v
    rw [h4v]; exact hc0_ne
  refine ⟨M 0 0, hlam_ne, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, h01, h02, h03, hcol04, h10, h11, h12, h13, hcol14,
      h20, h21, h22, h23, hcol24, h30, h31, h32, h33, hcol34, h40, h41, h42, h43, h44]

private lemma scalar_g2_step1 {K : Type*} [Field K] [CharZero K] (a b : ℤ)
    (g : Matrix (Fin 5) (Fin 5) K) {c : K} (hc : c ≠ 0)
    (hconj : ∀ i : Fin 5, g * mvK K (v0Std a b) i * gᵀ = c • mvK K (v0Std a b) i) :
    (g 1 1 * g 4 4 - g 1 4 * g 4 1 = c) ∧
    (g 0 1 = 0 ∧ g 0 4 = 0 ∧ g 2 1 = 0 ∧ g 2 4 = 0 ∧ g 3 1 = 0 ∧ g 3 4 = 0) ∧
    (g 0 2 = 0 ∧ g 0 3 = 0 ∧ g 2 2 = g 1 1 ∧ g 2 3 = -g 1 4 ∧ g 3 2 = -g 4 1 ∧ g 3 3 = g 4 4) := by
  have hentry : ∀ (i r s : Fin 5),
      (g * mvK K (v0Std a b) i * gᵀ) r s = c * (mvK K (v0Std a b) i) r s := fun i r s => by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun (hconj i) r) s
  have h4_14 : g 1 1 * g 4 4 - g 1 4 * g 4 1 = c := by
    have := hentry 4 1 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five] at this
    linear_combination this
  have hcol14_zero : ∀ r : Fin 5, r ≠ 1 → r ≠ 4 → g r 1 = 0 ∧ g r 4 = 0 := by
    intro r hr1 hr4
    have e1 := hentry 4 r 1
    have e4 := hentry 4 r 4
    have h1 : g r 1 * g 1 4 - g r 4 * g 1 1 = 0 := by
      fin_cases r <;> simp_all [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five] <;>
        linear_combination e1
    have h4 : g r 1 * g 4 4 - g r 4 * g 4 1 = 0 := by
      fin_cases r <;> simp_all [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five] <;>
        linear_combination e4
    have hc1 : c * g r 1 = 0 := by
      linear_combination -g 4 1 * h1 + g 1 1 * h4 - g r 1 * h4_14
    have hc4 : c * g r 4 = 0 := by
      linear_combination -g 4 4 * h1 + g 1 4 * h4 - g r 4 * h4_14
    exact ⟨(mul_eq_zero.mp hc1).resolve_left hc, (mul_eq_zero.mp hc4).resolve_left hc⟩
  have ⟨g01, g04⟩ := hcol14_zero 0 (by decide) (by decide)
  have ⟨g21, g24⟩ := hcol14_zero 2 (by decide) (by decide)
  have ⟨g31, g34⟩ := hcol14_zero 3 (by decide) (by decide)
  have h3_01 : g 0 2 * g 1 4 + g 0 3 * g 1 1 = 0 := by
    have := hentry 3 0 1
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g04] at this
    linear_combination -this
  have h3_04 : g 0 2 * g 4 4 + g 0 3 * g 4 1 = 0 := by
    have := hentry 3 0 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g04] at this
    linear_combination -this
  have g02 : g 0 2 = 0 := by
    have : c * g 0 2 = 0 := by linear_combination g 1 1 * h3_04 - g 4 1 * h3_01 - g 0 2 * h4_14
    exact (mul_eq_zero.mp this).resolve_left hc
  have g03 : g 0 3 = 0 := by
    have : c * g 0 3 = 0 := by linear_combination g 4 4 * h3_01 - g 1 4 * h3_04 - g 0 3 * h4_14
    exact (mul_eq_zero.mp this).resolve_left hc
  have h3_12 : g 1 1 * g 2 3 + g 1 4 * g 2 2 = 0 := by
    have := hentry 3 1 2
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g21, g24] at this
    linear_combination this
  have h3_24 : g 2 2 * g 4 4 + g 2 3 * g 4 1 = c := by
    have := hentry 3 2 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g21, g24] at this
    linear_combination -this
  have h3_13 : g 1 1 * g 3 3 + g 1 4 * g 3 2 = c := by
    have := hentry 3 1 3
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g31, g34] at this
    linear_combination this
  have h3_34 : g 3 2 * g 4 4 + g 3 3 * g 4 1 = 0 := by
    have := hentry 3 3 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g31, g34] at this
    linear_combination -this
  have g22 : g 2 2 = g 1 1 := by
    have : c * (g 2 2 - g 1 1) = 0 := by
      linear_combination g 1 1 * h3_24 - g 4 1 * h3_12 - g 2 2 * h4_14
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
  have g23 : g 2 3 = -g 1 4 := by
    have : c * (g 2 3 + g 1 4) = 0 := by
      linear_combination g 4 4 * h3_12 - g 1 4 * h3_24 - g 2 3 * h4_14
    linear_combination (mul_eq_zero.mp this).resolve_left hc
  have g32 : g 3 2 = -g 4 1 := by
    have : c * (g 3 2 + g 4 1) = 0 := by
      linear_combination g 1 1 * h3_34 - g 4 1 * h3_13 - g 3 2 * h4_14
    linear_combination (mul_eq_zero.mp this).resolve_left hc
  have g33 : g 3 3 = g 4 4 := by
    have : c * (g 3 3 - g 4 4) = 0 := by
      linear_combination g 4 4 * h3_13 - g 1 4 * h3_34 - g 3 3 * h4_14
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
  exact ⟨h4_14, ⟨g01, g04, g21, g24, g31, g34⟩, ⟨g02, g03, g22, g23, g32, g33⟩⟩

private lemma scalar_g2_of_v0_conj {K : Type*} [Field K] [CharZero K] (a b : ℤ)
    (g : Matrix (Fin 5) (Fin 5) K) {c : K} (hc : c ≠ 0)
    (hconj : ∀ i : Fin 5, g * mvK K (v0Std a b) i * gᵀ = c • mvK K (v0Std a b) i) :
    ∃ μ : K, μ ≠ 0 ∧ g = μ • (1 : Matrix (Fin 5) (Fin 5) K) ∧ μ ^ 2 = c := by
  obtain ⟨h4_14, ⟨g01, g04, g21, g24, g31, g34⟩, ⟨g02, g03, g22, g23, g32, g33⟩⟩ :=
    scalar_g2_step1 a b g hc hconj
  have hentry : ∀ (i r s : Fin 5),
      (g * mvK K (v0Std a b) i * gᵀ) r s = c * (mvK K (v0Std a b) i) r s := fun i r s => by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun (hconj i) r) s
  -- Step 3: i = 2 gives g00 * g44 = c, g14 = 0, g00 = g11
  have h2_04 : g 0 0 * g 4 4 = c := by
    have := hentry 2 0 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g02, g03, g04] at this
    linear_combination this
  have h2_01 : g 0 0 * g 1 4 = 0 := by
    have := hentry 2 0 1
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g02, g03, g04] at this
    rcases this with h0 | h0 <;> simp [h0]
  have g00_ne : g 0 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2_04; exact hc h2_04.symm
  have g44_ne : g 4 4 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2_04; exact hc h2_04.symm
  have g14 : g 1 4 = 0 := (mul_eq_zero.mp h2_01).resolve_left g00_ne
  rw [g14, neg_zero] at g23
  rw [g14] at h4_14
  have g00_eq : g 0 0 = g 1 1 := by
    have : (g 0 0 - g 1 1) * g 4 4 = 0 := by linear_combination h2_04 - h4_14
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right g44_ne)
  -- Step 4: i = 0 gives g00 * g22 = c => g44 = g11, and kills remaining entries
  have h0_02 : g 0 0 * g 2 2 = c := by
    have := hentry 0 0 2
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g02, g03, g04, g21, g24] at this
    linear_combination this
  have g44_eq : g 4 4 = g 1 1 := by
    rw [g22] at h0_02
    have : g 0 0 * (g 4 4 - g 1 1) = 0 := by linear_combination h2_04 - h0_02
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left g00_ne)
  rw [g44_eq] at g33
  have g11_ne : g 1 1 ≠ 0 := by rwa [← g00_eq]
  have hμsq : g 1 1 ^ 2 = c := by rw [g00_eq, g22] at h0_02; linear_combination h0_02
  have g32_0 : g 3 2 = 0 := by
    have := hentry 0 0 3
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g02, g03, g04, g31, g34] at this
    exact this.resolve_left g00_ne
  have g41 : g 4 1 = 0 := by linear_combination g32 - g32_0
  have g12 : g 1 2 = 0 := by
    have := hentry 0 0 1
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g02, g03, g04] at this
    exact this.resolve_left g00_ne
  have g13 : g 1 3 = 0 := by
    have := hentry 1 0 1
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g02, g03, g04] at this
    exact this.resolve_left g00_ne
  have g42 : g 4 2 = 0 := by
    have := hentry 0 0 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g01, g02, g03, g04] at this
    exact this.resolve_left g00_ne
  have g10 : g 1 0 = 0 := by
    have := hentry 2 1 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g12, g13, g14] at this
    exact this.resolve_right g44_ne
  have g20 : g 2 0 = 0 := by
    have := hentry 1 2 3
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g21, g23, g24, g31, g34, g33] at this
    exact this.resolve_right g11_ne
  have g43 : g 4 3 = 0 := by
    have := hentry 2 2 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g20, g21, g22, g23, g24] at this
    exact this.resolve_left g11_ne
  have g30 : g 3 0 = 0 := by
    have := hentry 2 3 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g31, g32_0, g34, g42, g43] at this
    exact this.resolve_right g44_ne
  have g40 : g 4 0 = 0 := by
    have := hentry 0 2 4
    simp [mvK, v0Std, eSkew, Matrix.mul_apply, Fin.sum_univ_five, g20, g21, g22, g23, g24,
      g44_eq, g42] at this
    have : g 1 1 * g 4 0 = 0 := by linear_combination -this - (a : K) * hμsq
    exact (mul_eq_zero.mp this).resolve_left g11_ne
  refine ⟨g 1 1, g11_ne, ?_, hμsq⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (first
      | (rw [if_pos rfl, mul_one]; first | rfl | assumption)
      | (rw [if_neg (by decide), mul_zero]; assumption))

private def isTrans (E : RatEllipticCurve) (g : G5T Qbar)
    (T : (E.toWeierstrass.baseChange Qbar).Point) : Prop :=
  actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) ∧
  ∀ P : (E.toWeierstrass.baseChange Qbar).Point,
    ∃ c : Qbar, c ≠ 0 ∧ g.1.1ᵀ *ᵥ embedE E P = c • embedE E (P + T)

private lemma isTrans_mul {E : RatEllipticCurve} {g₁ g₂ : G5T Qbar}
    {T₁ T₂ : (E.toWeierstrass.baseChange Qbar).Point}
    (h₁ : isTrans E g₁ T₁) (h₂ : isTrans E g₂ T₂) :
    isTrans E (g₁.1 * g₂.1, g₁.2 * g₂.2) (T₁ + T₂) := by
  refine ⟨?_, ?_⟩
  · rw [actV5_mul, h₂.1, h₁.1]
  · intro P
    obtain ⟨c₁, hc₁, hP₁⟩ := h₁.2 P
    obtain ⟨c₂, hc₂, hP₂⟩ := h₂.2 (P + T₁)
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    change (g₁.1.1 * g₂.1.1)ᵀ *ᵥ embedE E P = (c₁ * c₂) • embedE E (P + (T₁ + T₂))
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hP₁, Matrix.mulVec_smul, hP₂,
      smul_smul, add_assoc]

private lemma isTrans_inv {E : RatEllipticCurve} {g : G5T Qbar}
    {T : (E.toWeierstrass.baseChange Qbar).Point} (h : isTrans E g T) :
    isTrans E (g.1⁻¹, g.2⁻¹) (-T) := by
  refine ⟨?_, ?_⟩
  · calc actV5 Qbar (g.1⁻¹, g.2⁻¹) (mvK Qbar (v0Std E.A E.B))
        = actV5 Qbar (g.1⁻¹, g.2⁻¹) (actV5 Qbar g (mvK Qbar (v0Std E.A E.B))) := by rw [h.1]
      _ = actV5 Qbar (g.1⁻¹ * g.1, g.2⁻¹ * g.2) (mvK Qbar (v0Std E.A E.B)) := (actV5_mul ..).symm
      _ = mvK Qbar (v0Std E.A E.B) := by simp [actV5_one]
  · intro P
    obtain ⟨c, hc, hP⟩ := h.2 (P + -T)
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have hmul : (g.1⁻¹ : GL (Fin 5) Qbar).1ᵀ * g.1.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul]
      have : g.1.1 * (g.1⁻¹ : GL (Fin 5) Qbar).1 = 1 := by simp
      rw [this, Matrix.transpose_one]
    have hstep := congrArg (fun v => (g.1⁻¹ : GL (Fin 5) Qbar).1ᵀ *ᵥ v) hP
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_smul,
      neg_add_cancel_right] at hstep
    have hinv := congrArg (fun v => c⁻¹ • v) hstep.symm
    simpa [smul_smul, inv_mul_cancel₀ hc] using hinv

private lemma isTrans_gal {E : RatEllipticCurve} {g : G5T Qbar}
    {T : (E.toWeierstrass.baseChange Qbar).Point} (σ : GQ) (h : isTrans E g T) :
    isTrans E (mapG5 σ.toRingHom g) (Point.map (W' := E.toWeierstrass) σ.toAlgHom T) := by
  have hmv_fix : mapV5 σ.toRingHom (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) := by
    funext i; ext r s
    simp [mapV5, mvK, Matrix.map_apply]
  refine ⟨?_, ?_⟩
  · rw [← hmv_fix, ← actV5_map, h.1]
  · intro P
    let P₀ := Point.map (W' := E.toWeierstrass) σ.symm.toAlgHom P
    obtain ⟨c, hc, hP₀⟩ := h.2 P₀
    refine ⟨σ c, (map_ne_zero_iff σ σ.injective).mpr hc, ?_⟩
    have hσP₀ : Point.map (W' := E.toWeierstrass) σ.toAlgHom P₀ = P := by
      dsimp only [P₀]
      rw [Point.map_map]
      have : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id ℚ Qbar := by
        ext x; simp
      rw [this]
      cases P with
      | zero => rw [← Point.zero_def, map_zero]
      | some x y hns => rw [Point.map_some]; rfl
    have hvec : (mapGL σ.toRingHom g.1).1ᵀ *ᵥ embedE E P =
        fun i => σ ((g.1.1ᵀ *ᵥ embedE E P₀) i) := by
      funext i
      have hembP : embedE E P = fun j => σ (embedE E P₀ j) := by
        rw [← hσP₀, embedE_map]
        rfl
      rw [hembP]
      simp [Matrix.mulVec, dotProduct, mapGL_val, Matrix.map_apply, map_sum, map_mul]
    dsimp only [mapG5]
    rw [hvec, hP₀]
    funext i
    have hembAdd : embedE E (P + Point.map (W' := E.toWeierstrass) σ.toAlgHom T) =
        fun j => σ (embedE E (P₀ + T) j) := by
      rw [← hσP₀, ← map_add, embedE_map]
      rfl
    rw [hembAdd]
    simp [Pi.smul_apply, smul_eq_mul, map_mul]

private lemma isTrans_point_unique {E : RatEllipticCurve} {g : G5T Qbar}
    {T₁ T₂ : (E.toWeierstrass.baseChange Qbar).Point}
    (h₁ : isTrans E g T₁) (h₂ : isTrans E g T₂) : T₁ = T₂ := by
  obtain ⟨c₁, hc₁, heq₁⟩ := h₁.2 0
  obtain ⟨c₂, hc₂, heq₂⟩ := h₂.2 0
  rw [zero_add] at heq₁ heq₂
  have hcomb : embedE E T₁ = (c₁⁻¹ * c₂) • embedE E T₂ := by
    rw [← smul_smul, ← heq₂, heq₁, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
  exact embedE_proj_inj E (mul_ne_zero (inv_ne_zero hc₁) hc₂) hcomb

private lemma isTrans_zero_eq_scale {E : RatEllipticCurve} {g : G5T Qbar}
    (h : isTrans E g 0) : ∃ μ : Qbarˣ, g = scaleG5 μ := by
  have hfix : ∀ P : (E.toWeierstrass.baseChange Qbar).Point,
      ∃ c : Qbar, c ≠ 0 ∧ g.1.1ᵀ *ᵥ embedE E P = c • embedE E P := by
    intro P
    simpa [add_zero] using h.2 P
  obtain ⟨lam, hlam, hg1T⟩ := scalar_g1_of_fix_embedE E g.1.1ᵀ hfix
  have hg1 : g.1.1 = lam • (1 : Matrix (Fin 5) (Fin 5) Qbar) := by
    have := congrArg Matrix.transpose hg1T
    simpa [Matrix.transpose_smul, Matrix.transpose_one] using this
  have hconj : ∀ i : Fin 5, g.2.1 * mvK Qbar (v0Std E.A E.B) i * g.2.1ᵀ =
      lam⁻¹ • mvK Qbar (v0Std E.A E.B) i := by
    intro i
    have hi := congrFun h.1 i
    dsimp only [actV5] at hi
    rw [hg1] at hi
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    have hinv := congrArg (fun M => lam⁻¹ • M) hi
    simpa [smul_smul, inv_mul_cancel₀ hlam] using hinv
  obtain ⟨μ, hμ, hg2, hμsq⟩ := scalar_g2_of_v0_conj E.A E.B g.2.1 (inv_ne_zero hlam) hconj
  let u : Qbarˣ := Units.mk0 μ hμ
  refine ⟨u, ?_⟩
  have hlam_eq : lam = ((u⁻¹ ^ 2 : Qbarˣ) : Qbar) := by
    change lam = (μ⁻¹) ^ 2
    rw [inv_pow, hμsq, inv_inv]
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · rw [scaleG5_val1, hg1, hlam_eq]
  · rw [scaleG5_val2, hg2]; rfl

private lemma isTrans_unique_scale {E : RatEllipticCurve} {g₁ g₂ : G5T Qbar}
    {T : (E.toWeierstrass.baseChange Qbar).Point}
    (h₁ : isTrans E g₁ T) (h₂ : isTrans E g₂ T) :
    ∃ μ : Qbarˣ, g₂ = ((scaleG5 μ).1 * g₁.1, (scaleG5 μ).2 * g₁.2) := by
  have h0 : isTrans E (g₂.1 * g₁.1⁻¹, g₂.2 * g₁.2⁻¹) 0 := by
    simpa [add_neg_cancel] using isTrans_mul h₂ (isTrans_inv h₁)
  obtain ⟨μ, hμ⟩ := isTrans_zero_eq_scale h0
  refine ⟨μ, ?_⟩
  have h1 : g₂.1 * g₁.1⁻¹ = (scaleG5 μ).1 := congrArg Prod.fst hμ
  have h2 : g₂.2 * g₁.2⁻¹ = (scaleG5 μ).2 := congrArg Prod.snd hμ
  ext i j
  · have : g₂.1 = (scaleG5 μ).1 * g₁.1 := eq_mul_of_mul_inv_eq h1
    rw [this]
  · have : g₂.2 = (scaleG5 μ).2 * g₁.2 := eq_mul_of_mul_inv_eq h2
    rw [this]

private lemma isTrans_transfer {E : RatEllipticCurve} {g : G5T Qbar}
    {T : (E.toWeierstrass.baseChange Qbar).Point} (hg : isTrans E g T)
    {L : Type} [Field L] [CharZero L] (ι : Qbar →ₐ[ℚ] L)
    (P : (E.toWeierstrass.baseChange L).Point) :
    ∃ c : L, c ≠ 0 ∧ (mapGL ι.toRingHom g.1).1ᵀ *ᵥ embedE E P =
      c • embedE E (P + Point.map (W' := E.toWeierstrass) ι T) := by
  have hmap_pt : ∀ P₀ : (E.toWeierstrass.baseChange Qbar).Point,
      ∃ c : L, c ≠ 0 ∧
        (mapGL ι.toRingHom g.1).1ᵀ *ᵥ embedE E (Point.map (W' := E.toWeierstrass) ι P₀) =
          c • embedE E (Point.map (W' := E.toWeierstrass) ι P₀ +
            Point.map (W' := E.toWeierstrass) ι T) := by
    intro P₀
    obtain ⟨c, hc, hP₀⟩ := hg.2 P₀
    refine ⟨ι c, (map_ne_zero_iff ι ι.injective).mpr hc, ?_⟩
    rw [← map_add, embedE_map, embedE_map]
    funext i
    have hi := congrArg ι (congrFun hP₀ i)
    simpa [Matrix.mulVec, dotProduct, mapGL_val, Matrix.map_apply, map_sum, map_mul,
      Pi.smul_apply, smul_eq_mul] using hi
  cases T with
  | zero =>
    obtain ⟨μ, hμ⟩ := isTrans_zero_eq_scale hg
    rw [← Point.zero_def, map_zero, add_zero]
    refine ⟨ι ((μ⁻¹ ^ 2 : Qbarˣ) : Qbar),
      (map_ne_zero_iff ι ι.injective).mpr (Units.ne_zero _), ?_⟩
    funext i
    have hg1 : g.1.1 = ((μ⁻¹ ^ 2 : Qbarˣ) : Qbar) • (1 : Matrix (Fin 5) (Fin 5) Qbar) := by
      rw [hμ]; exact scaleG5_val1 μ
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, mapGL_val, hg1, Matrix.map_apply, Matrix.one_apply,
        Fin.sum_univ_five]
  | some xT yT hT =>
    cases P with
    | zero =>
      have h0 := hmap_pt 0
      rw [map_zero, Point.zero_def] at h0
      exact h0
    | some x y hP =>
      by_cases hx : x = ι xT
      · have hT_L : Point.map (W' := E.toWeierstrass) ι (Point.some xT yT hT) =
            Point.some (ι xT) (ι yT) ((E.toWeierstrass.baseChange_nonsingular ι.injective xT yT).mpr hT) :=
          Point.map_some ι hT
        have hX := (Point.X_eq_iff (W := E.toWeierstrass.baseChange L)
          (h₁ := hP) (h₂ := (E.toWeierstrass.baseChange_nonsingular ι.injective xT yT).mpr hT)).mp hx
        rcases hX with hEq | hNeg
        · rw [hEq, ← hT_L]; exact hmap_pt (Point.some xT yT hT)
        · rw [hNeg, ← hT_L, ← map_neg]; exact hmap_pt (-Point.some xT yT hT)
      · -- Polynomial transfer for x ≠ ι xT via QuadPoly
        let A : Qbar := (E.A : Qbar)
        let B : Qbar := (E.B : Qbar)
        let qX : QuadPoly A B := QuadPoly.varX A B
        let qY : QuadPoly A B := QuadPoly.varY A B
        let qD : QuadPoly A B := qX.sub (QuadPoly.const xT)
        let qN : QuadPoly A B := qY.sub (QuadPoly.const yT)
        let qD2 : QuadPoly A B := qD.mul qD
        let qD3 : QuadPoly A B := qD2.mul qD
        let qD4 : QuadPoly A B := qD3.mul qD
        let qD5 : QuadPoly A B := qD4.mul qD
        let qX3N : QuadPoly A B := (qN.mul qN).sub ((qX.add (QuadPoly.const xT)).mul qD2)
        let qY3N : QuadPoly A B :=
          (QuadPoly.const (-1)).mul
            ((qN.mul (qX3N.sub (qX.mul qD2))).add (qY.mul qD3))
        let numVec : Fin 5 → QuadPoly A B :=
          ![qD5, qX3N.mul qD3, qY3N.mul qD2, (qX3N.mul qX3N).mul qD, qX3N.mul qY3N]
        let uVec' : Fin 5 → QuadPoly A B := fun i =>
          ((((QuadPoly.const (g.1.1 0 i)).mul (QuadPoly.const 1)).add
            ((QuadPoly.const (g.1.1 1 i)).mul qX)).add
            (((QuadPoly.const (g.1.1 2 i)).mul qY).add
              ((QuadPoly.const (g.1.1 3 i)).mul (qX.mul qX)))).add
            ((QuadPoly.const (g.1.1 4 i)).mul (qX.mul qY))
        have heval_u : ∀ {M : Type} [Field M] [CharZero M] (φ : Qbar →ₐ[ℚ] M)
            {x₁ y₁ : M} (h1 : y₁ ^ 2 = x₁ ^ 3 + φ A * x₁ + φ B) (i : Fin 5),
            (uVec' i).evalL φ.toRingHom x₁ y₁ =
              ((mapGL φ.toRingHom g.1).1ᵀ *ᵥ ![1, x₁, y₁, x₁ ^ 2, x₁ * y₁]) i := by
          intro M _ _ φ x₁ y₁ h1 i
          simp only [uVec', qX, qY, QuadPoly.evalL_add, QuadPoly.evalL_mul φ.toRingHom h1,
            QuadPoly.evalL_const, QuadPoly.evalL_varX, QuadPoly.evalL_varY,
            Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.transpose_apply,
            mapGL_val, Matrix.map_apply, map_one,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
            Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
          ring
        have heval_num : ∀ {M : Type} [Field M] [CharZero M] (φ : Qbar →ₐ[ℚ] M)
            {x₁ y₁ : M} (h1 : (E.toWeierstrass.baseChange M).Nonsingular x₁ y₁) (hx1 : x₁ ≠ φ xT)
            (i : Fin 5),
            (numVec i).evalL φ.toRingHom x₁ y₁ =
              (x₁ - φ xT) ^ 5 *
                embedE E (Point.some x₁ y₁ h1 + Point.map (W' := E.toWeierstrass) φ (Point.some xT yT hT)) i := by
          intro M _ _ φ x₁ y₁ h1 hx1 i
          have heq1 : y₁ ^ 2 = x₁ ^ 3 + φ A * x₁ + φ B := by
            simpa [A, B, map_intCast] using (equation_short_iff E x₁ y₁).mp h1.1
          have hT_M : Point.map (W' := E.toWeierstrass) φ (Point.some xT yT hT) =
              Point.some (φ xT) (φ yT) ((E.toWeierstrass.baseChange_nonsingular φ.injective xT yT).mpr hT) :=
            Point.map_some φ hT
          rw [hT_M, Point.add_of_X_ne hx1]
          dsimp only [embedE]
          have hdx : x₁ - φ xT ≠ 0 := sub_ne_zero.mpr hx1
          have hslope : (E.toWeierstrass.baseChange M).slope x₁ (φ xT) y₁ (φ yT) =
              (y₁ - φ yT) / (x₁ - φ xT) := by
            simp [WeierstrassCurve.Affine.slope, hx1, WeierstrassCurve.baseChange, toWeierstrass]
          have haddX : (E.toWeierstrass.baseChange M).addX x₁ (φ xT) ((y₁ - φ yT) / (x₁ - φ xT)) =
              ((y₁ - φ yT) / (x₁ - φ xT)) ^ 2 - x₁ - φ xT := by
            simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange, toWeierstrass]
          have haddY : (E.toWeierstrass.baseChange M).addY x₁ (φ xT) y₁ ((y₁ - φ yT) / (x₁ - φ xT)) =
              -(((y₁ - φ yT) / (x₁ - φ xT)) * ((((y₁ - φ yT) / (x₁ - φ xT)) ^ 2 - x₁ - φ xT) - x₁) + y₁) := by
            simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.baseChange, toWeierstrass]
            try ring
          rw [hslope, haddX, haddY]
          fin_cases i <;>
            (simp [-AlgHom.toRingHom_eq_coe, numVec, qX3N, qY3N, qD5, qD4, qD3, qD2, qD, qN, qX, qY,
              QuadPoly.evalL_add, QuadPoly.evalL_sub, QuadPoly.evalL_mul φ.toRingHom heq1,
              QuadPoly.evalL_const, QuadPoly.evalL_varX, QuadPoly.evalL_varY];
             simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe];
             field_simp [hdx]; try ring)
        have hcross : ∀ i j : Fin 5,
            ((mapGL ι.toRingHom g.1).1ᵀ *ᵥ embedE E (.some x y hP)) i *
              embedE E (.some x y hP + Point.map (W' := E.toWeierstrass) ι (.some xT yT hT)) j =
            ((mapGL ι.toRingHom g.1).1ᵀ *ᵥ embedE E (.some x y hP)) j *
              embedE E (.some x y hP + Point.map (W' := E.toWeierstrass) ι (.some xT yT hT)) i := by
          intro i j
          let Fij : QuadPoly A B := ((uVec' i).mul (numVec j)).sub ((uVec' j).mul (numVec i))
          have hFij_zero : Fij.p = 0 ∧ Fij.q = 0 := by
            refine quadPoly_eq_zero_of_vanish_on_curve Fij {xT} fun x₀ y₀ hx₀ heq₀ => ?_
            have hx₀_ne : x₀ ≠ xT := by simpa using hx₀
            have hns₀ : (E.toWeierstrass.baseChange Qbar).Nonsingular x₀ y₀ :=
              (WeierstrassCurve.Affine.equation_iff_nonsingular).mp ((equation_short_iff E x₀ y₀).mpr heq₀)
            have heq₀' : y₀ ^ 2 = x₀ ^ 3 + (AlgHom.id ℚ Qbar) A * x₀ + (AlgHom.id ℚ Qbar) B := heq₀
            have hu_i := heval_u (AlgHom.id ℚ Qbar) heq₀' i
            have hu_j := heval_u (AlgHom.id ℚ Qbar) heq₀' j
            have hn_i := heval_num (AlgHom.id ℚ Qbar) hns₀ hx₀_ne i
            have hn_j := heval_num (AlgHom.id ℚ Qbar) hns₀ hx₀_ne j
            have hmapId : Point.map (W' := E.toWeierstrass) (AlgHom.id ℚ Qbar) (.some xT yT hT) =
                .some xT yT hT := by rw [Point.map_some]; rfl
            rw [hmapId] at hn_i hn_j
            have hglId : mapGL (AlgHom.id ℚ Qbar).toRingHom g.1 = g.1 := by
              ext r s; simp [mapGL_val]
            rw [hglId] at hu_i hu_j
            obtain ⟨c₀, _, hc₀⟩ := hg.2 (.some x₀ y₀ hns₀)
            have hci := congrFun hc₀ i
            have hcj := congrFun hc₀ j
            dsimp only [Fij]
            have heq₀_id : y₀ ^ 2 = x₀ ^ 3 + (RingHom.id Qbar) A * x₀ + (RingHom.id Qbar) B := heq₀
            rw [QuadPoly.evalL_sub, QuadPoly.evalL_mul (RingHom.id Qbar) heq₀_id,
              QuadPoly.evalL_mul (RingHom.id Qbar) heq₀_id]
            change (uVec' i).evalL (AlgHom.id ℚ Qbar).toRingHom x₀ y₀ *
                (numVec j).evalL (AlgHom.id ℚ Qbar).toRingHom x₀ y₀ -
              (uVec' j).evalL (AlgHom.id ℚ Qbar).toRingHom x₀ y₀ *
                (numVec i).evalL (AlgHom.id ℚ Qbar).toRingHom x₀ y₀ = 0
            rw [hu_i, hu_j, hn_i, hn_j]
            change (g.1.1ᵀ *ᵥ embedE E (.some x₀ y₀ hns₀)) i *
                ((x₀ - xT) ^ 5 * embedE E (.some x₀ y₀ hns₀ + .some xT yT hT) j) -
              (g.1.1ᵀ *ᵥ embedE E (.some x₀ y₀ hns₀)) j *
                ((x₀ - xT) ^ 5 * embedE E (.some x₀ y₀ hns₀ + .some xT yT hT) i) = 0
            rw [hci, hcj]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          have heqL : y ^ 2 = x ^ 3 + ι A * x + ι B := by
            simpa [A, B, map_intCast] using (equation_short_iff E x y).mp hP.1
          have hFijL : Fij.evalL ι.toRingHom x y = 0 := by
            simp [QuadPoly.evalL, hFij_zero.1, hFij_zero.2]
          dsimp only [Fij] at hFijL
          rw [QuadPoly.evalL_sub, QuadPoly.evalL_mul ι.toRingHom heqL,
            QuadPoly.evalL_mul ι.toRingHom heqL,
            heval_u ι heqL i, heval_u ι heqL j, heval_num ι hP hx i, heval_num ι hP hx j] at hFijL
          have hdx5 : (x - ι xT) ^ 5 ≠ 0 := pow_ne_zero 5 (sub_ne_zero.mpr hx)
          have hfac : (x - ι xT) ^ 5 *
              (((mapGL ι.toRingHom g.1).1ᵀ *ᵥ embedE E (.some x y hP)) i *
                embedE E (.some x y hP + Point.map (W' := E.toWeierstrass) ι (.some xT yT hT)) j -
              ((mapGL ι.toRingHom g.1).1ᵀ *ᵥ embedE E (.some x y hP)) j *
                embedE E (.some x y hP + Point.map (W' := E.toWeierstrass) ι (.some xT yT hT)) i) = 0 := by
            change (x - ι xT) ^ 5 *
              (((mapGL ι.toRingHom g.1).1ᵀ *ᵥ ![1, x, y, x ^ 2, x * y]) i *
                embedE E (.some x y hP + Point.map (W' := E.toWeierstrass) ι (.some xT yT hT)) j -
              ((mapGL ι.toRingHom g.1).1ᵀ *ᵥ ![1, x, y, x ^ 2, x * y]) j *
                embedE E (.some x y hP + Point.map (W' := E.toWeierstrass) ι (.some xT yT hT)) i) = 0
            linear_combination hFijL
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdx5)
        let w : Fin 5 → L := embedE E (.some x y hP + Point.map (W' := E.toWeierstrass) ι (.some xT yT hT))
        let u : Fin 5 → L := (mapGL ι.toRingHom g.1).1ᵀ *ᵥ embedE E (.some x y hP)
        have hw_ne : w ≠ 0 := embedE_ne_zero E _
        have hu_ne : u ≠ 0 := by
          intro h0
          apply embedE_ne_zero E (.some x y hP)
          have hmul : ((mapGL ι.toRingHom g.1)⁻¹ : GL (Fin 5) L).1ᵀ * (mapGL ι.toRingHom g.1).1ᵀ = 1 := by
            rw [← Matrix.transpose_mul]
            have : (mapGL ι.toRingHom g.1).1 * ((mapGL ι.toRingHom g.1)⁻¹ : GL (Fin 5) L).1 = 1 := by simp
            rw [this, Matrix.transpose_one]
          have h1 := congrArg (fun v => ((mapGL ι.toRingHom g.1)⁻¹ : GL (Fin 5) L).1ᵀ *ᵥ v) h0
          dsimp only [u] at h1
          rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        have hexw : ∃ j₀ : Fin 5, w j₀ ≠ 0 := by
          by_contra h; push Not at h; exact hw_ne (funext h)
        obtain ⟨j₀, hj₀⟩ := hexw
        let c : L := u j₀ / w j₀
        have hc_eq : u = c • w := by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, c]
          field_simp [hj₀]
          exact hcross i j₀
        have hc_ne : c ≠ 0 := by
          intro hc0; rw [hc0, zero_smul] at hc_eq; exact hu_ne hc_eq
        exact ⟨c, hc_ne, hc_eq⟩

/- Part 5: Hilbert Nullstellensatz descent `G5Tilde(ℂ) -> G5Tilde(Qbar)` -/

private lemma nullstellensatz_G5 (a b : ℤ) (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ)
    (hC : ∃ g : G5T ℂ, d1G5 g ∧ actV5 ℂ g (mvK ℂ (v0Std a b)) = mvK ℂ v) :
    ∃ g : G5T Qbar, d1G5 g ∧ actV5 Qbar g (mvK Qbar (v0Std a b)) = mvK Qbar v := by
  rcases hC with ⟨g, hg_d1, hg_act⟩
  let σ := Fin 2 × Fin 5 × Fin 5
  let evalPt : σ → ℂ := fun idx =>
    if idx.1 = 0 then g.1.1 idx.2.1 idx.2.2 else g.2.1 idx.2.1 idx.2.2
  let φ : MvPolynomial σ ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval evalPt
  let I : Ideal (MvPolynomial σ ℚ) := RingHom.ker φ.toRingHom
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ I := htop ▸ Submodule.mem_top
    have h10 : (1 : ℂ) = 0 := by simpa [I, RingHom.mem_ker, φ] using h1
    exact one_ne_zero h10
  obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hI_ne
  obtain ⟨pt, hpt⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Qbar hM_max
  have hvan : ∀ p : MvPolynomial σ ℚ, MvPolynomial.aeval evalPt p = 0 →
      MvPolynomial.aeval pt p = 0 := by
    intro p hp
    have hpI : p ∈ I := hp
    have hpM : p ∈ M := hIM hpI
    rw [hpt, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpM
    exact hpM
  let X1 : Matrix (Fin 5) (Fin 5) (MvPolynomial σ ℚ) := fun r s => MvPolynomial.X (0, r, s)
  let X2 : Matrix (Fin 5) (Fin 5) (MvPolynomial σ ℚ) := fun r s => MvPolynomial.X (1, r, s)
  let A1 : Matrix (Fin 5) (Fin 5) Qbar := fun r s => pt (0, r, s)
  let A2 : Matrix (Fin 5) (Fin 5) Qbar := fun r s => pt (1, r, s)
  have hX1_C : X1.map (MvPolynomial.aeval evalPt).toRingHom = g.1.1 := by
    ext r s; change MvPolynomial.aeval evalPt (MvPolynomial.X (0, r, s)) = _; simp [evalPt]
  have hX2_C : X2.map (MvPolynomial.aeval evalPt).toRingHom = g.2.1 := by
    ext r s; change MvPolynomial.aeval evalPt (MvPolynomial.X (1, r, s)) = _; simp [evalPt]
  have hX1_Q : X1.map (MvPolynomial.aeval pt).toRingHom = A1 := by
    ext r s; change MvPolynomial.aeval pt (MvPolynomial.X (0, r, s)) = _; simp [A1]
  have hX2_Q : X2.map (MvPolynomial.aeval pt).toRingHom = A2 := by
    ext r s; change MvPolynomial.aeval pt (MvPolynomial.X (1, r, s)) = _; simp [A2]
  -- Determinant equation det(X1) * det(X2)^2 - 1 = 0
  let pDet : MvPolynomial σ ℚ := X1.det * X2.det ^ 2 - 1
  have hpDet_C : MvPolynomial.aeval evalPt pDet = 0 := by
    dsimp only [pDet]
    rw [map_sub, map_mul, map_pow, map_one]
    change (MvPolynomial.aeval evalPt).toRingHom X1.det *
      ((MvPolynomial.aeval evalPt).toRingHom X2.det) ^ 2 - 1 = 0
    rw [RingHom.map_det, RingHom.map_det]
    change (X1.map (MvPolynomial.aeval evalPt).toRingHom).det *
      (X2.map (MvPolynomial.aeval evalPt).toRingHom).det ^ 2 - 1 = 0
    rw [hX1_C, hX2_C]
    have h1 : (g.1.det : ℂ) * (g.2.det : ℂ) ^ 2 = 1 := by
      simpa [d1G5] using congrArg Units.val hg_d1
    exact sub_eq_zero.mpr h1
  have hpDet_Q : A1.det * A2.det ^ 2 = 1 := by
    have h0 := hvan pDet hpDet_C
    dsimp only [pDet] at h0
    rw [map_sub, map_mul, map_pow, map_one] at h0
    change (MvPolynomial.aeval pt).toRingHom X1.det *
      ((MvPolynomial.aeval pt).toRingHom X2.det) ^ 2 - 1 = 0 at h0
    rw [RingHom.map_det, RingHom.map_det] at h0
    change (X1.map (MvPolynomial.aeval pt).toRingHom).det *
      (X2.map (MvPolynomial.aeval pt).toRingHom).det ^ 2 - 1 = 0 at h0
    rw [hX1_Q, hX2_Q] at h0
    exact sub_eq_zero.mp h0
  have hA1_unit : IsUnit A1.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hpDet_Q)
  have hA2_unit : IsUnit A2.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by linear_combination hpDet_Q : A2.det * (A1.det * A2.det) = 1))
  let gQ : G5T Qbar := (Matrix.nonsingInvUnit A1 hA1_unit, Matrix.nonsingInvUnit A2 hA2_unit)
  have hgQ_d1 : d1G5 gQ := by
    apply Units.ext
    simp only [gQ, Units.val_mul, Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.val_det_apply]
    exact hpDet_Q
  refine ⟨gQ, hgQ_d1, ?_⟩
  funext i; ext r s
  let v0C (j : Fin 5) : Matrix (Fin 5) (Fin 5) (MvPolynomial σ ℚ) := (v0Std a b j).map MvPolynomial.C
  let P_irs : MvPolynomial σ ℚ :=
    (∑ j : Fin 5, X1 i j * (X2 * v0C j * X2ᵀ) r s) - MvPolynomial.C (v i r s)
  have hmap_quad : ∀ {K : Type} [Field K] [CharZero K] (f : σ → K) (M2 : Matrix (Fin 5) (Fin 5) K)
      (hM2 : X2.map (MvPolynomial.aeval f).toRingHom = M2) (j : Fin 5),
      MvPolynomial.aeval f ((X2 * v0C j * X2ᵀ) r s) =
        (M2 * mvK K (v0Std a b) j * M2ᵀ) r s := by
    intro K _ _ f M2 hM2 j
    have hmap_all : (X2 * v0C j * X2ᵀ).map (MvPolynomial.aeval f).toRingHom =
        M2 * mvK K (v0Std a b) j * M2ᵀ := by
      rw [Matrix.map_mul, Matrix.map_mul, hM2, Matrix.transpose_map, hM2]
      congr 2
      ext a' b'
      change MvPolynomial.aeval f (MvPolynomial.C (v0Std a b j a' b')) = (v0Std a b j a' b' : K)
      simp
    exact congrFun (congrFun hmap_all r) s
  have hP_C : MvPolynomial.aeval evalPt P_irs = 0 := by
    have hact_irs := congrFun (congrFun (congrFun hg_act i) r) s
    dsimp only [P_irs]
    rw [map_sub, map_sum, MvPolynomial.aeval_C]
    have hterm : ∀ j : Fin 5,
        MvPolynomial.aeval evalPt (X1 i j * (X2 * v0C j * X2ᵀ) r s) =
          g.1.1 i j * (g.2.1 * mvK ℂ (v0Std a b) j * g.2.1ᵀ) r s := by
      intro j
      rw [map_mul, hmap_quad evalPt g.2.1 hX2_C j]
      congr 1
      change MvPolynomial.aeval evalPt (MvPolynomial.X (0, i, j)) = _
      simp [evalPt]
    simp_rw [hterm]
    exact sub_eq_zero.mpr (by simpa [actV5, mvK, Matrix.sum_apply, Matrix.smul_apply] using hact_irs)
  have hP_Q := hvan P_irs hP_C
  dsimp only [P_irs] at hP_Q
  rw [map_sub, map_sum, MvPolynomial.aeval_C] at hP_Q
  have htermQ : ∀ j : Fin 5,
      MvPolynomial.aeval pt (X1 i j * (X2 * v0C j * X2ᵀ) r s) =
        gQ.1.1 i j * (gQ.2.1 * mvK Qbar (v0Std a b) j * gQ.2.1ᵀ) r s := by
    intro j
    rw [map_mul, hmap_quad pt A2 hX2_Q j]
    change MvPolynomial.aeval pt (MvPolynomial.X (0, i, j)) * _ = A1 i j * _
    rw [MvPolynomial.aeval_X]
    rfl
  simp_rw [htermQ] at hP_Q
  simpa [actV5, mvK, Matrix.sum_apply, Matrix.smul_apply] using sub_eq_zero.mp hP_Q

/- Part 6: Explicit Galois descent for `G5Tilde(Qbar) / Qbar^*` and `V_5(Qbar)` -/

private lemma isGalois_algClosure (K : Type*) [Field K] [CharZero K] :
    IsGalois K (AlgebraicClosure K) := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
  have : Algebra.IsSeparable K (AlgebraicClosure K) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal K (AlgebraicClosure K) := ⟨fun _ => IsAlgClosed.splits _⟩
  exact ⟨⟩

private lemma galois_descent_G5 {k : G5T Qbar} (hk : d1G5 k)
    (hfix : ∀ σ : GQ, ∃ c : Qbarˣ, mapG5 σ.toRingHom k = ((scaleG5 c).1 * k.1, (scaleG5 c).2 * k.2)) :
    ∃ (μ : Qbarˣ) (k₀ : G5T ℚ), d1G5 k₀ ∧
      mapG5 (Rat.castHom Qbar) k₀ = ((scaleG5 μ).1 * k.1, (scaleG5 μ).2 * k.2) := by
  have hk2_ne : k.2.1 ≠ 0 := by
    intro h0
    have hdet0 : k.2.1.det = 0 := by rw [h0, Matrix.det_zero]
    exact Units.ne_zero k.2.det hdet0
  have hex : ∃ r₀ s₀ : Fin 5, k.2.1 r₀ s₀ ≠ 0 := by
    by_contra h; push Not at h; exact hk2_ne (Matrix.ext h)
  rcases hex with ⟨r₀, s₀, hu_ne⟩
  let u : Qbarˣ := Units.mk0 (k.2.1 r₀ s₀) hu_ne
  let k' : G5T Qbar := ((scaleG5 u⁻¹).1 * k.1, (scaleG5 u⁻¹).2 * k.2)
  have hk'_d1 : d1G5 k' := d1G5_mul (scaleG5_d1 u⁻¹) hk
  have hk'_fix : ∀ σ : GQ, mapG5 σ.toRingHom k' = k' := by
    intro σ
    obtain ⟨c, hc⟩ := hfix σ
    have hc1 : (mapGL σ.toRingHom k.1).1 = ((c⁻¹ ^ 2 : Qbarˣ) : Qbar) • k.1.1 := by
      have := congrArg (fun p : G5T Qbar => p.1.1) hc
      simpa [mapG5, scaleG5_val1] using this
    have hc2 : (mapGL σ.toRingHom k.2).1 = (c : Qbar) • k.2.1 := by
      have := congrArg (fun p : G5T Qbar => p.2.1) hc
      simpa [mapG5, scaleG5_val2] using this
    have hσu : σ (u : Qbar) = (c : Qbar) * (u : Qbar) := by
      have := congrFun (congrFun hc2 r₀) s₀
      simpa [mapGL_val, Matrix.map_apply, u] using this
    have hk'1 : k'.1.1 = ((u : Qbar) ^ 2) • k.1.1 := by
      simp [k', scaleG5_val1]
    have hk'2 : k'.2.1 = ((u : Qbar)⁻¹) • k.2.1 := by
      simp [k', scaleG5_val2]
    ext r s
    · change σ (k'.1.1 r s) = k'.1.1 r s
      rw [hk'1]
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, hσu]
      have hentry1 : σ (k.1.1 r s) = ((c : Qbar)⁻¹) ^ 2 * k.1.1 r s := by
        have := congrFun (congrFun hc1 r) s
        simpa [mapGL_val, Matrix.map_apply] using this
      rw [hentry1]
      have hc0 : (c : Qbar) ≠ 0 := Units.ne_zero c
      field_simp [hc0]
    · change σ (k'.2.1 r s) = k'.2.1 r s
      rw [hk'2]
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hσu]
      have hentry2 : σ (k.2.1 r s) = (c : Qbar) * k.2.1 r s := by
        have := congrFun (congrFun hc2 r) s
        simpa [mapGL_val, Matrix.map_apply] using this
      rw [hentry2]
      have hc0 : (c : Qbar) ≠ 0 := Units.ne_zero c
      have hu0 : (u : Qbar) ≠ 0 := Units.ne_zero u
      field_simp [hc0, hu0]
  have _ : IsGalois ℚ Qbar := isGalois_algClosure ℚ
  have hrat1 : ∀ r s : Fin 5, ∃ q : ℚ, (q : Qbar) = k'.1.1 r s := fun r s => by
    have hf : ∀ σ : GQ, σ (k'.1.1 r s) = k'.1.1 r s := fun σ => by
      have := congrFun (congrFun (congrArg (fun p : G5T Qbar => p.1.1) (hk'_fix σ)) r) s
      simpa [mapG5, mapGL_val, Matrix.map_apply] using this
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k'.1.1 r s)).mpr hf
    exact ⟨q, hq⟩
  have hrat2 : ∀ r s : Fin 5, ∃ q : ℚ, (q : Qbar) = k'.2.1 r s := fun r s => by
    have hf : ∀ σ : GQ, σ (k'.2.1 r s) = k'.2.1 r s := fun σ => by
      have := congrFun (congrFun (congrArg (fun p : G5T Qbar => p.2.1) (hk'_fix σ)) r) s
      simpa [mapG5, mapGL_val, Matrix.map_apply] using this
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k'.2.1 r s)).mpr hf
    exact ⟨q, hq⟩
  choose B1f hB1 using hrat1
  choose B2f hB2 using hrat2
  let B1 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of B1f
  let B2 : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of B2f
  have hB1_map : B1.map (Rat.castHom Qbar) = k'.1.1 := by ext r s; exact hB1 r s
  have hB2_map : B2.map (Rat.castHom Qbar) = k'.2.1 := by ext r s; exact hB2 r s
  have hdet_eq : B1.det * B2.det ^ 2 = 1 := by
    apply (Rat.castHom Qbar).injective
    rw [map_mul, map_pow, map_one, RingHom.map_det, RingHom.map_det]
    change (B1.map (Rat.castHom Qbar)).det * (B2.map (Rat.castHom Qbar)).det ^ 2 = 1
    rw [hB1_map, hB2_map]
    simpa [d1G5] using congrArg Units.val hk'_d1
  have hB1_unit : IsUnit B1.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_eq)
  have hB2_unit : IsUnit B2.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by linear_combination hdet_eq : B2.det * (B1.det * B2.det) = 1))
  let k₀ : G5T ℚ := (Matrix.nonsingInvUnit B1 hB1_unit, Matrix.nonsingInvUnit B2 hB2_unit)
  refine ⟨u⁻¹, k₀, ?_, ?_⟩
  · apply Units.ext
    simp only [k₀, Units.val_mul, Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.val_det_apply]
    exact hdet_eq
  · ext r s
    · change ((B1 r s : ℚ) : Qbar) = k'.1.1 r s; exact hB1 r s
    · change ((B2 r s : ℚ) : Qbar) = k'.2.1 r s; exact hB2 r s

private lemma galois_descent_V5 (vQ : Fin 5 → Matrix (Fin 5) (Fin 5) Qbar)
    (hfix : ∀ σ : GQ, mapV5 σ.toRingHom vQ = vQ) :
    ∃ v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ, mvK Qbar v = vQ := by
  have _ : IsGalois ℚ Qbar := isGalois_algClosure ℚ
  have hrat : ∀ i r s : Fin 5, ∃ q : ℚ, (q : Qbar) = vQ i r s := fun i r s => by
    have hf : ∀ σ : GQ, σ (vQ i r s) = vQ i r s := fun σ => by
      have := congrFun (congrFun (congrFun (hfix σ) i) r) s
      simpa [mapV5, Matrix.map_apply] using this
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (vQ i r s)).mpr hf
    exact ⟨q, hq⟩
  choose v hv using hrat
  exact ⟨v, by funext i; ext r s; exact hv i r s⟩

/- Part 7: Local solubility <-> local Kummer triviality (`sol K v <-> loc K ξ`) -/

private lemma restrict_algEquiv_Q {K : Type} [Field K] [CharZero K]
    (ι : Qbar →ₐ[ℚ] AlgebraicClosure K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    ∃ τ : GQ, ∀ x, σ (ι x) = ι (τ x) := by
  have hrange_any : ∀ (σ' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (x : Qbar),
      ∃ y : Qbar, σ' (ι x) = ι y := by
    intro σ' x
    have halg : IsIntegral ℚ x := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    let p := minpoly ℚ x
    have hp_ne : p ≠ 0 := minpoly.ne_zero halg
    have hroot : Polynomial.aeval (σ' (ι x)) p = 0 := by
      have h1 : Polynomial.aeval (ι x) p = 0 := by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      have h2 : Polynomial.aeval ((σ'.toAlgHom.restrictScalars ℚ) (ι x)) p = 0 := by
        rw [Polynomial.aeval_algHom_apply, h1, map_zero]
      exact h2
    have hsplits : (p.map (algebraMap ℚ Qbar)).Splits := IsAlgClosed.splits _
    have hroots := Polynomial.Splits.eq_prod_roots hsplits
    have hmap : Polynomial.aeval (σ' (ι x)) p =
        Polynomial.eval (σ' (ι x)) (p.map (algebraMap ℚ (AlgebraicClosure K))) := by
      rw [Polynomial.aeval_def, Polynomial.eval_map]
    have hmap2 : p.map (algebraMap ℚ (AlgebraicClosure K)) =
        (p.map (algebraMap ℚ Qbar)).map ι.toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      ext q
      exact (AlgHom.commutes ι q).symm
    rw [hmap, hmap2, hroots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hroot
    have hlc : ι (p.map (algebraMap ℚ Qbar)).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ Qbar).injective]
      exact (map_ne_zero_iff ι ι.injective).mpr
        ((map_ne_zero_iff (algebraMap ℚ Qbar) (algebraMap ℚ Qbar).injective).mpr
          (Polynomial.leadingCoeff_ne_zero.mpr hp_ne))
    have hprod0 : (((p.map (algebraMap ℚ Qbar)).roots.map
        (fun a => Polynomial.X - Polynomial.C a)).map (Polynomial.map ι.toRingHom) |>.map
        (Polynomial.eval (σ' (ι x)))).prod = 0 :=
      (mul_eq_zero.mp hroot).resolve_left hlc
    rw [Multiset.prod_eq_zero_iff] at hprod0
    rcases Multiset.mem_map.mp hprod0 with ⟨q, hq, hq0⟩
    rcases Multiset.mem_map.mp hq with ⟨q', hq', rfl⟩
    rcases Multiset.mem_map.mp hq' with ⟨y, _, rfl⟩
    refine ⟨y, ?_⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact hq0
  choose f hf using hrange_any σ
  have hf_add : ∀ x y, f (x + y) = f x + f y := fun x y =>
    ι.injective (by
      change ι (f (x + y)) = ι (f x + f y)
      rw [map_add, ← hf, ← hf, ← hf, map_add, map_add])
  have hf_mul : ∀ x y, f (x * y) = f x * f y := fun x y =>
    ι.injective (by
      change ι (f (x * y)) = ι (f x * f y)
      rw [map_mul, ← hf, ← hf, ← hf, map_mul, map_mul])
  have hf_comm : ∀ q : ℚ, f (algebraMap ℚ Qbar q) = algebraMap ℚ Qbar q := fun q =>
    ι.injective (by
      change ι (f (algebraMap ℚ Qbar q)) = ι (algebraMap ℚ Qbar q)
      rw [← hf, AlgHom.commutes]
      have h1 : σ (algebraMap ℚ (AlgebraicClosure K) q) = algebraMap ℚ (AlgebraicClosure K) q := by
        rw [IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K), AlgEquiv.commutes]
      rw [h1])
  let τHom : Qbar →ₐ[ℚ] Qbar :=
    { toFun := f
      map_one' := by simpa using hf_comm 1
      map_mul' := hf_mul
      map_zero' := by simpa using hf_comm 0
      map_add' := hf_add
      commutes' := hf_comm }
  have hsurj : Function.Surjective τHom := by
    intro y
    obtain ⟨x, hx⟩ := hrange_any σ.symm y
    refine ⟨x, ι.injective ?_⟩
    change ι (f x) = ι y
    rw [← hf, ← hx, AlgEquiv.apply_symm_apply]
  exact ⟨AlgEquiv.ofBijective τHom ⟨τHom.injective, hsurj⟩, hf⟩

private lemma loc_of_sol (E : RatEllipticCurve) (K : Type) [Field K] [CharZero K]
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) (g : G5T Qbar)
    (ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point)
    (hv_eq : actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v)
    (hξ : ∀ τ : GQ, isTrans E (g.1⁻¹ * mapGL τ.toRingHom g.1, g.2⁻¹ * mapGL τ.toRingHom g.2) (ξ τ))
    (hsol : ∃ x : Fin 5 → K, x ≠ 0 ∧ (∑ i : Fin 5, x i • mvK K v i).rank ≤ 2) :
    ∀ ι : Qbar →ₐ[ℚ] AlgebraicClosure K,
      ∃ P : (E.toWeierstrass.baseChange (AlgebraicClosure K)).Point,
        ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : GQ),
          (∀ x, σ (ι x) = ι (τ x)) →
          Point.map (W' := E.toWeierstrass) ι (ξ τ) =
            Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P - P := by
  intro ι
  let L := AlgebraicClosure K
  rcases hsol with ⟨x, hx_ne, hx_rank⟩
  let xL : Fin 5 → L := fun i => algebraMap K L (x i)
  have hxL_ne : xL ≠ 0 := by
    intro h0; apply hx_ne; funext i
    exact (algebraMap K L).injective (by simpa [xL] using congrFun h0 i)
  let gL : G5T L := mapG5 ι.toRingHom g
  have hvL : actV5 L gL (mvK L (v0Std E.A E.B)) = mvK L v := by
    have h1 := congrArg (mapV5 ι.toRingHom) hv_eq
    rw [actV5_map] at h1
    have hmv : ∀ w : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ, mapV5 ι.toRingHom (mvK Qbar w) = mvK L w := by
      intro w; funext i; ext r s; simp [mapV5, mvK, Matrix.map_apply]
    rw [hmv, hmv] at h1
    exact h1
  let z : Fin 5 → L := gL.1.1ᵀ *ᵥ xL
  have hz_ne : z ≠ 0 := by
    intro h0; apply hxL_ne
    have hmul : (gL.1⁻¹ : GL (Fin 5) L).1ᵀ * gL.1.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul]
      have : gL.1.1 * (gL.1⁻¹ : GL (Fin 5) L).1 = 1 := by simp
      rw [this, Matrix.transpose_one]
    have h1 := congrArg (fun w => (gL.1⁻¹ : GL (Fin 5) L).1ᵀ *ᵥ w) h0
    dsimp only [z] at h1
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hz_rank : (∑ j : Fin 5, z j • mvK L (v0Std E.A E.B) j).rank ≤ 2 := by
    have hcomb := actV5_linear_comb gL (mvK L (v0Std E.A E.B)) xL
    rw [hvL] at hcomb
    have hmapM : (∑ i : Fin 5, xL i • mvK L v i) =
        (∑ i : Fin 5, x i • mvK K v i).map (algebraMap K L) := by
      ext r s
      simp only [xL, mvK, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, map_sum,
        map_mul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
    have hrankL : (∑ i : Fin 5, xL i • mvK L v i).rank ≤ 2 := by
      rw [hmapM]
      -- If a matrix over K has rank ≤ 2, its base change to L has rank ≤ 2
      have hfactor : ∀ (A : Matrix (Fin 5) (Fin 5) K), A.rank ≤ 2 →
          (A.map (algebraMap K L)).rank ≤ 2 := by
        intro A hA
        let S : Submodule K (Fin 5 → K) := LinearMap.range A.mulVecLin
        have hfin : Module.finrank K S ≤ 2 := hA
        let b := Module.finBasis K S
        let U : Matrix (Fin 5) (Fin (Module.finrank K S)) K := fun r j => (b j).1 r
        have hcol : ∀ s : Fin 5, ∃ c : Fin (Module.finrank K S) → K,
            (fun r => A r s) = fun r => ∑ j, U r j * c j := by
          intro s
          have hmem : (fun r => A r s) ∈ S := by
            refine ⟨Pi.single s 1, ?_⟩
            funext r
            simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
          refine ⟨fun j => b.repr ⟨_, hmem⟩ j, ?_⟩
          have hsum := b.sum_repr ⟨_, hmem⟩
          funext r
          have hr : (∑ j : Fin (Module.finrank K S), b.repr ⟨_, hmem⟩ j * (b j).1 r) = A r s := by
            have := congrFun (congrArg Subtype.val hsum) r
            rw [Submodule.coe_sum, Finset.sum_apply] at this
            simpa [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using this
          simpa [U, mul_comm] using hr.symm
        choose C hC using hcol
        let V : Matrix (Fin (Module.finrank K S)) (Fin 5) K := fun j s => C s j
        have hA_eq : A = U * V := by
          ext r s
          rw [Matrix.mul_apply]
          exact congrFun (hC s) r
        rw [hA_eq, Matrix.map_mul]
        calc (U.map (algebraMap K L) * V.map (algebraMap K L)).rank
            ≤ (U.map (algebraMap K L)).rank := Matrix.rank_mul_le_left _ _
          _ ≤ Module.finrank K S := Matrix.rank_le_width _
          _ ≤ 2 := hfin
      exact hfactor _ hx_rank
    have hinv : (∑ j : Fin 5, z j • mvK L (v0Std E.A E.B) j) =
        (gL.2⁻¹ : GL (Fin 5) L).1 * (∑ i : Fin 5, xL i • mvK L v i) * (gL.2⁻¹ : GL (Fin 5) L).1ᵀ := by
      rw [hcomb]
      have h1 : (gL.2⁻¹ : GL (Fin 5) L).1 * gL.2.1 = 1 := by simp
      have h2 : gL.2.1ᵀ * (gL.2⁻¹ : GL (Fin 5) L).1ᵀ = 1 := by
        rw [← Matrix.transpose_mul]; simp
      calc (∑ j : Fin 5, z j • mvK L (v0Std E.A E.B) j)
          = 1 * (∑ j : Fin 5, z j • mvK L (v0Std E.A E.B) j) * 1 := by simp
        _ = ((gL.2⁻¹ : GL (Fin 5) L).1 * gL.2.1) *
              (∑ j : Fin 5, z j • mvK L (v0Std E.A E.B) j) *
              (gL.2.1ᵀ * (gL.2⁻¹ : GL (Fin 5) L).1ᵀ) := by rw [h1, h2]
        _ = (gL.2⁻¹ : GL (Fin 5) L).1 *
              (gL.2.1 * (∑ j : Fin 5, z j • mvK L (v0Std E.A E.B) j) * gL.2.1ᵀ) *
              (gL.2⁻¹ : GL (Fin 5) L).1ᵀ := by simp only [Matrix.mul_assoc]
    rw [hinv]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hrankL
  obtain ⟨P, c, hc, hz_eq⟩ := exists_embedE_of_v0_rank_le_two E hz_ne hz_rank
  refine ⟨P, fun σ τ hcompat => ?_⟩
  let hτ : G5T Qbar := (g.1⁻¹ * mapGL τ.toRingHom g.1, g.2⁻¹ * mapGL τ.toRingHom g.2)
  have hσ_g1 : mapGL σ.toRingHom gL.1 = gL.1 * mapGL ι.toRingHom hτ.1 := by
    have hcomp : σ.toRingHom.comp ι.toRingHom = ι.toRingHom.comp τ.toRingHom := by
      ext a; exact hcompat a
    dsimp only [gL, mapG5, hτ]
    rw [← mapGL_comp, hcomp, mapGL_comp, mapGL_mul, mapGL_inv, mul_inv_cancel_left]
  have hσz1 : (fun i => σ (z i)) = (mapGL ι.toRingHom hτ.1).1ᵀ *ᵥ z := by
    have hx_fix : ∀ i, σ (xL i) = xL i := fun i => AlgEquiv.commutes σ (x i)
    have h1 : (fun i => σ (z i)) = (mapGL σ.toRingHom gL.1).1ᵀ *ᵥ xL := by
      funext i
      simp [z, Matrix.mulVec, dotProduct, mapGL_val, Matrix.map_apply, map_sum, map_mul, hx_fix]
    rw [h1, hσ_g1, Units.val_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have hσz2 : (fun i => σ (z i)) = σ c • embedE E (Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P) := by
    rw [hz_eq, embedE_map]
    funext i
    simp [Pi.smul_apply, smul_eq_mul, map_mul]
  obtain ⟨c', hc', htr⟩ := isTrans_transfer (hξ τ) ι P
  have hσz3 : (mapGL ι.toRingHom hτ.1).1ᵀ *ᵥ z = (c * c') • embedE E (P + Point.map (W' := E.toWeierstrass) ι (ξ τ)) := by
    rw [hz_eq, Matrix.mulVec_smul, htr, smul_smul]
  have hcomb : embedE E (Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P) =
      ((σ c)⁻¹ * (c * c')) • embedE E (P + Point.map (W' := E.toWeierstrass) ι (ξ τ)) := by
    have hσc_ne : σ c ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hc
    have heq := hσz2.symm.trans (hσz1.trans hσz3)
    have := congrArg (fun w => (σ c)⁻¹ • w) heq
    simpa [smul_smul, inv_mul_cancel₀ hσc_ne] using this
  have hP_eq : Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P =
      P + Point.map (W' := E.toWeierstrass) ι (ξ τ) :=
    embedE_proj_inj E (mul_ne_zero (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr hc))
      (mul_ne_zero hc hc')) hcomb
  rw [hP_eq, add_sub_cancel_left]

private lemma sol_of_loc (E : RatEllipticCurve) (K : Type) [Field K] [CharZero K]
    (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) (hv_skew : ∀ i, (v i)ᵀ = -(v i))
    (g : G5T Qbar)
    (ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point)
    (hv_eq : actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v)
    (hξ : ∀ τ : GQ, isTrans E (g.1⁻¹ * mapGL τ.toRingHom g.1, g.2⁻¹ * mapGL τ.toRingHom g.2) (ξ τ))
    (hloc : ∀ ι : Qbar →ₐ[ℚ] AlgebraicClosure K,
      ∃ P : (E.toWeierstrass.baseChange (AlgebraicClosure K)).Point,
        ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : GQ),
          (∀ x, σ (ι x) = ι (τ x)) →
          Point.map (W' := E.toWeierstrass) ι (ξ τ) =
            Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P - P) :
    ∃ x : Fin 5 → K, x ≠ 0 ∧ (∑ i : Fin 5, x i • mvK K v i).rank ≤ 2 := by
  let L := AlgebraicClosure K
  have _ : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let ι : Qbar →ₐ[ℚ] L := IsAlgClosed.lift
  obtain ⟨P, hP⟩ := hloc ι
  let gL : G5T L := mapG5 ι.toRingHom g
  have hvL : actV5 L gL (mvK L (v0Std E.A E.B)) = mvK L v := by
    have h1 := congrArg (mapV5 ι.toRingHom) hv_eq
    rw [actV5_map] at h1
    have hmv : ∀ w : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ, mapV5 ι.toRingHom (mvK Qbar w) = mvK L w := by
      intro w; funext i; ext r s; simp [mapV5, mvK, Matrix.map_apply]
    rw [hmv, hmv] at h1
    exact h1
  let y : Fin 5 → L := (gL.1⁻¹ : GL (Fin 5) L).1ᵀ *ᵥ embedE E P
  have hy_ne : y ≠ 0 := by
    intro h0; apply embedE_ne_zero E P
    have hmul : gL.1.1ᵀ * (gL.1⁻¹ : GL (Fin 5) L).1ᵀ = 1 := by
      rw [← Matrix.transpose_mul]; simp
    have h1 := congrArg (fun w => gL.1.1ᵀ *ᵥ w) h0
    dsimp only [y] at h1
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hσy : ∀ σ : L ≃ₐ[K] L, ∃ c : L, c ≠ 0 ∧ (fun i => σ (y i)) = c • y := by
    intro σ
    obtain ⟨τ, hcompat⟩ := restrict_algEquiv_Q ι σ
    let hτ : G5T Qbar := (g.1⁻¹ * mapGL τ.toRingHom g.1, g.2⁻¹ * mapGL τ.toRingHom g.2)
    have hσ_g1_inv : mapGL σ.toRingHom gL.1⁻¹ = (mapGL ι.toRingHom hτ.1)⁻¹ * gL.1⁻¹ := by
      have hcomp : σ.toRingHom.comp ι.toRingHom = ι.toRingHom.comp τ.toRingHom := by
        ext a; exact hcompat a
      have hσ_g1 : mapGL σ.toRingHom gL.1 = gL.1 * mapGL ι.toRingHom hτ.1 := by
        dsimp only [gL, mapG5, hτ]
        rw [← mapGL_comp, hcomp, mapGL_comp, mapGL_mul, mapGL_inv, mul_inv_cancel_left]
      rw [mapGL_inv, hσ_g1, _root_.mul_inv_rev]
    have hσP : Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P =
        P + Point.map (W' := E.toWeierstrass) ι (ξ τ) := by
      have := hP σ τ hcompat
      rw [this, add_sub_cancel]
    have hinv_tr := isTrans_transfer (isTrans_inv (hξ τ)) ι
      (Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P)
    rw [hσP, map_neg, add_neg_cancel_right] at hinv_tr
    obtain ⟨c, hc, htr⟩ := hinv_tr
    refine ⟨c, hc, ?_⟩
    have h1 : (fun i => σ (y i)) = (mapGL σ.toRingHom gL.1⁻¹).1ᵀ *ᵥ
        embedE E (Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P) := by
      rw [embedE_map]
      funext i
      simp [y, Matrix.mulVec, dotProduct, mapGL_val, Matrix.map_apply, map_sum, map_mul]
    rw [h1, hσ_g1_inv, Units.val_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    have hmap_inv : ((mapGL ι.toRingHom hτ.1)⁻¹ : GL (Fin 5) L) = mapGL ι.toRingHom hτ.1⁻¹ :=
      (mapGL_inv ι.toRingHom hτ.1).symm
    rw [hmap_inv, hσP]
    have htr' : (mapGL ι.toRingHom hτ.1⁻¹).1ᵀ *ᵥ embedE E (P + Point.map (W' := E.toWeierstrass) ι (ξ τ)) =
        c • embedE E P := htr
    rw [htr', Matrix.mulVec_smul]
  have hexy : ∃ i₀ : Fin 5, y i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hy_ne (funext h)
  obtain ⟨i₀, hi₀⟩ := hexy
  let xL : Fin 5 → L := (y i₀)⁻¹ • y
  have hxL_fix : ∀ (i : Fin 5) (σ : L ≃ₐ[K] L), σ (xL i) = xL i := by
    intro i σ
    obtain ⟨c, hc, hcy⟩ := hσy σ
    have hyi := congrFun hcy i
    have hy0 := congrFun hcy i₀
    simp only [xL, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀] at hyi hy0 ⊢
    rw [hyi, hy0, mul_inv]
    calc (c⁻¹ * (y i₀)⁻¹) * (c * y i) = (c⁻¹ * c) * ((y i₀)⁻¹ * y i) := by ring
      _ = (y i₀)⁻¹ * y i := by rw [inv_mul_cancel₀ hc, one_mul]
  have _ : IsGalois K L := isGalois_algClosure K
  have hx_mem : ∀ i : Fin 5, ∃ q : K, algebraMap K L q = xL i := fun i =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (xL i)).mpr (hxL_fix i)
  choose x hx using hx_mem
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 : xL i₀ = 1 := by simp [xL, inv_mul_cancel₀ hi₀]
    have h2 : xL i₀ = 0 := by rw [← hx i₀, h0]; simp
    exact one_ne_zero (h1.symm.trans h2)
  refine ⟨x, hx_ne, ?_⟩
  have hskewM : (∑ i : Fin 5, x i • mvK K v i)ᵀ = -(∑ i : Fin 5, x i • mvK K v i) := by
    rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_smul, ← smul_neg]
    congr 1; ext r s
    have h1 := congrFun (congrFun (hv_skew i) r) s
    simpa [mvK, Matrix.map_apply, map_neg] using congrArg (Rat.castHom K) h1
  refine rank_map_le_two_of_skew (algebraMap K L) _ hskewM ?_
  have hmapM : (∑ i : Fin 5, x i • mvK K v i).map (algebraMap K L) =
      ∑ i : Fin 5, xL i • mvK L v i := by
    ext r s
    simp only [← hx, mvK, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, map_sum,
      map_mul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  rw [hmapM, ← hvL, actV5_linear_comb]
  have hgxL : gL.1.1ᵀ *ᵥ xL = (y i₀)⁻¹ • embedE E P := by
    dsimp only [xL, y]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hmul : gL.1.1ᵀ * (gL.1⁻¹ : GL (Fin 5) L).1ᵀ = 1 := by
      rw [← Matrix.transpose_mul]; simp
    rw [hmul, Matrix.one_mulVec]
  rw [hgxL]
  have hsmul : (∑ j : Fin 5, ((y i₀)⁻¹ • embedE E P) j • mvK L (v0Std E.A E.B) j) =
      (y i₀)⁻¹ • (∑ j : Fin 5, embedE E P j • mvK L (v0Std E.A E.B) j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [smul_smul]
  rw [hsmul, mul_smul_comm, smul_mul_assoc]
  have hrP := v0_rank_le_two_of_embedE E P
  have hrSmul : ((y i₀)⁻¹ • (gL.2.1 * (∑ j : Fin 5, embedE E P j • mvK L (v0Std E.A E.B) j) * gL.2.1ᵀ)).rank =
      (gL.2.1 * (∑ j : Fin 5, embedE E P j • mvK L (v0Std E.A E.B) j) * gL.2.1ᵀ).rank := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hi₀))]
  rw [hrSmul]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hrP

/- Part 8: Assembly helpers (`relQ_of_cohom`, `orb_to_cocycle`, `cocycle_to_orb`) -/

private lemma relQ_of_cohom (E : RatEllipticCurve)
    (hstab1 : ∀ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 →
      ∃ g : G5T Qbar, d1G5 g ∧ isTrans E g T)
    {v₁ v₂ : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ}
    {g₁ g₂ : G5T Qbar} {ξ₁ ξ₂ : GQ → (E.toWeierstrass.baseChange Qbar).Point}
    (hg₁ : d1G5 g₁) (hg₂ : d1G5 g₂)
    (hv₁ : actV5 Qbar g₁ (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v₁)
    (hv₂ : actV5 Qbar g₂ (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v₂)
    (hξ₁ : ∀ σ : GQ, isTrans E (g₁.1⁻¹ * mapGL σ.toRingHom g₁.1, g₁.2⁻¹ * mapGL σ.toRingHom g₁.2) (ξ₁ σ))
    (hξ₂ : ∀ σ : GQ, isTrans E (g₂.1⁻¹ * mapGL σ.toRingHom g₂.1, g₂.2⁻¹ * mapGL σ.toRingHom g₂.2) (ξ₂ σ))
    (hcohom : ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧
      ∀ σ : GQ, ξ₁ σ - ξ₂ σ = Point.map (W' := E.toWeierstrass) σ.toAlgHom T - T) :
    relQ v₁ v₂ := by
  rcases hcohom with ⟨T, hT5, hT⟩
  obtain ⟨s, hs_d1, hs_tr⟩ := hstab1 T hT5
  let k1 : G5T Qbar := (g₂.1 * s.1, g₂.2 * s.2)
  have hk1_d1 : d1G5 k1 := d1G5_mul hg₂ hs_d1
  let k : G5T Qbar := (k1.1 * g₁.1⁻¹, k1.2 * g₁.2⁻¹)
  have hk_d1 : d1G5 k := d1G5_mul_inv hk1_d1 hg₁
  have hk_fix : ∀ σ : GQ, ∃ c : Qbarˣ,
      mapG5 σ.toRingHom k = ((scaleG5 c).1 * k.1, (scaleG5 c).2 * k.2) := by
    intro σ
    have hlhs := isTrans_mul (hξ₂ σ) (isTrans_gal σ hs_tr)
    have hrhs := isTrans_mul hs_tr (hξ₁ σ)
    have hpt_eq : ξ₂ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom T = T + ξ₁ σ := by
      have h1 := hT σ
      calc ξ₂ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom T
          = ξ₂ σ + (Point.map (W' := E.toWeierstrass) σ.toAlgHom T - T) + T := by abel
        _ = ξ₂ σ + (ξ₁ σ - ξ₂ σ) + T := by rw [← h1]
        _ = T + ξ₁ σ := by abel
    rw [hpt_eq] at hlhs
    obtain ⟨c, hc⟩ := isTrans_unique_scale hrhs hlhs
    refine ⟨c, ?_⟩
    have h1 : g₂.1⁻¹ * mapGL σ.toRingHom g₂.1 * mapGL σ.toRingHom s.1 =
        (scaleG5 c).1 * (s.1 * (g₁.1⁻¹ * mapGL σ.toRingHom g₁.1)) := congrArg Prod.fst hc
    have h2 : g₂.2⁻¹ * mapGL σ.toRingHom g₂.2 * mapGL σ.toRingHom s.2 =
        (scaleG5 c).2 * (s.2 * (g₁.2⁻¹ * mapGL σ.toRingHom g₁.2)) := congrArg Prod.snd hc
    have hsc_comm : ∀ (M : GL (Fin 5) Qbar) (d : Qbarˣ),
        M * Units.map (Matrix.scalar (Fin 5)).toMonoidHom d =
          Units.map (Matrix.scalar (Fin 5)).toMonoidHom d * M := fun M d => by
      ext r s'
      simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hmul1 : mapGL σ.toRingHom g₂.1 * mapGL σ.toRingHom s.1 * (mapGL σ.toRingHom g₁.1)⁻¹ =
        (scaleG5 c).1 * (g₂.1 * s.1 * g₁.1⁻¹) := by
      calc mapGL σ.toRingHom g₂.1 * mapGL σ.toRingHom s.1 * (mapGL σ.toRingHom g₁.1)⁻¹
          = g₂.1 * (g₂.1⁻¹ * mapGL σ.toRingHom g₂.1 * mapGL σ.toRingHom s.1) *
              (mapGL σ.toRingHom g₁.1)⁻¹ := by group
        _ = g₂.1 * ((scaleG5 c).1 * (s.1 * (g₁.1⁻¹ * mapGL σ.toRingHom g₁.1))) *
              (mapGL σ.toRingHom g₁.1)⁻¹ := by rw [h1]
        _ = (g₂.1 * (scaleG5 c).1) * (s.1 * g₁.1⁻¹) := by group
        _ = (scaleG5 c).1 * (g₂.1 * s.1 * g₁.1⁻¹) := by
            rw [show g₂.1 * (scaleG5 c).1 = (scaleG5 c).1 * g₂.1 from hsc_comm g₂.1 (c⁻¹ ^ 2)]
            group
    have hmul2 : mapGL σ.toRingHom g₂.2 * mapGL σ.toRingHom s.2 * (mapGL σ.toRingHom g₁.2)⁻¹ =
        (scaleG5 c).2 * (g₂.2 * s.2 * g₁.2⁻¹) := by
      calc mapGL σ.toRingHom g₂.2 * mapGL σ.toRingHom s.2 * (mapGL σ.toRingHom g₁.2)⁻¹
          = g₂.2 * (g₂.2⁻¹ * mapGL σ.toRingHom g₂.2 * mapGL σ.toRingHom s.2) *
              (mapGL σ.toRingHom g₁.2)⁻¹ := by group
        _ = g₂.2 * ((scaleG5 c).2 * (s.2 * (g₁.2⁻¹ * mapGL σ.toRingHom g₁.2))) *
              (mapGL σ.toRingHom g₁.2)⁻¹ := by rw [h2]
        _ = (g₂.2 * (scaleG5 c).2) * (s.2 * g₁.2⁻¹) := by group
        _ = (scaleG5 c).2 * (g₂.2 * s.2 * g₁.2⁻¹) := by
            rw [show g₂.2 * (scaleG5 c).2 = (scaleG5 c).2 * g₂.2 from hsc_comm g₂.2 c]
            group
    refine Prod.ext ?_ ?_
    · change mapGL σ.toRingHom (g₂.1 * s.1 * g₁.1⁻¹) = (scaleG5 c).1 * (g₂.1 * s.1 * g₁.1⁻¹)
      rw [mapGL_mul, mapGL_mul, mapGL_inv]
      exact hmul1
    · change mapGL σ.toRingHom (g₂.2 * s.2 * g₁.2⁻¹) = (scaleG5 c).2 * (g₂.2 * s.2 * g₁.2⁻¹)
      rw [mapGL_mul, mapGL_mul, mapGL_inv]
      exact hmul2
  obtain ⟨μ, k₀, hk₀_d1, hk₀_eq⟩ := galois_descent_G5 hk_d1 hk_fix
  refine ⟨k₀, hk₀_d1, ?_⟩
  funext i; ext r s'
  apply (Rat.castHom Qbar).injective
  have hactQ : actV5 Qbar (mapG5 (Rat.castHom Qbar) k₀) (mvK Qbar v₁) = mvK Qbar v₂ := by
    rw [hk₀_eq, actV5_mul, actV5_scale]
    dsimp only [k, k1]
    rw [← hv₁, ← actV5_mul, show g₂.1 * s.1 * g₁.1⁻¹ * g₁.1 = g₂.1 * s.1 by group,
      show g₂.2 * s.2 * g₁.2⁻¹ * g₁.2 = g₂.2 * s.2 by group, actV5_mul, hs_tr.1, hv₂]
  have hactQ' : mapV5 (Rat.castHom Qbar) (actV5 ℚ k₀ v₁) = mapV5 (Rat.castHom Qbar) v₂ := by
    rw [actV5_map]
    exact hactQ
  have h1 := congrFun (congrFun (congrFun hactQ' i) r) s'
  simpa [mapV5, Matrix.map_apply] using h1

private lemma cohom_of_relQ (E : RatEllipticCurve)
    (hstab2 : ∀ g : G5T Qbar, d1G5 g → actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) →
      ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧ isTrans E g T)
    {v₁ v₂ : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ}
    {g₁ g₂ : G5T Qbar} {ξ₁ ξ₂ : GQ → (E.toWeierstrass.baseChange Qbar).Point}
    (hg₁ : d1G5 g₁) (hg₂ : d1G5 g₂)
    (hv₁ : actV5 Qbar g₁ (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v₁)
    (hv₂ : actV5 Qbar g₂ (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v₂)
    (hξ₁ : ∀ σ : GQ, isTrans E (g₁.1⁻¹ * mapGL σ.toRingHom g₁.1, g₁.2⁻¹ * mapGL σ.toRingHom g₁.2) (ξ₁ σ))
    (hξ₂ : ∀ σ : GQ, isTrans E (g₂.1⁻¹ * mapGL σ.toRingHom g₂.1, g₂.2⁻¹ * mapGL σ.toRingHom g₂.2) (ξ₂ σ))
    (hrelV : relQ v₁ v₂) :
    ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧
      ∀ σ : GQ, ξ₁ σ - ξ₂ σ = Point.map (W' := E.toWeierstrass) σ.toAlgHom T - T := by
  rcases hrelV with ⟨k₀, hk₀_d1, hk₀_act⟩
  let kQ : G5T Qbar := mapG5 (Rat.castHom Qbar) k₀
  have hkQ_d1 : d1G5 kQ := d1G5_map (Rat.castHom Qbar) hk₀_d1
  have hkQ_act : actV5 Qbar kQ (mvK Qbar v₁) = mvK Qbar v₂ := by
    have hact := congrArg (mapV5 (Rat.castHom Qbar)) hk₀_act
    rw [actV5_map] at hact
    exact hact
  let s1 : G5T Qbar := (g₂.1⁻¹ * kQ.1, g₂.2⁻¹ * kQ.2)
  have hs1_d1 : d1G5 s1 := d1G5_inv_mul hg₂ hkQ_d1
  let s : G5T Qbar := (s1.1 * g₁.1, s1.2 * g₁.2)
  have hs_d1 : d1G5 s := d1G5_mul hs1_d1 hg₁
  have hs_act : actV5 Qbar s (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) := by
    dsimp only [s]
    rw [actV5_mul Qbar s1 g₁, hv₁]
    dsimp only [s1]
    rw [actV5_mul Qbar (g₂.1⁻¹, g₂.2⁻¹) kQ, hkQ_act, ← hv₂, ← actV5_mul Qbar (g₂.1⁻¹, g₂.2⁻¹) g₂]
    simp [actV5_one]
  obtain ⟨T, hT5, hT_tr⟩ := hstab2 s hs_d1 hs_act
  refine ⟨T, hT5, fun σ => ?_⟩
  have h1σ : mapGL σ.toRingHom kQ.1 = kQ.1 := by
    ext r s'; simp [mapG5, kQ, mapGL_val, Matrix.map_apply]
  have h2σ : mapGL σ.toRingHom kQ.2 = kQ.2 := by
    ext r s'; simp [mapG5, kQ, mapGL_val, Matrix.map_apply]
  have hrel_g :
      ((g₂.1⁻¹ * mapGL σ.toRingHom g₂.1) * mapGL σ.toRingHom s.1,
       (g₂.2⁻¹ * mapGL σ.toRingHom g₂.2) * mapGL σ.toRingHom s.2) =
      (s.1 * (g₁.1⁻¹ * mapGL σ.toRingHom g₁.1),
       s.2 * (g₁.2⁻¹ * mapGL σ.toRingHom g₁.2)) := by
    dsimp only [s, s1]
    simp only [mapGL_mul, mapGL_inv, h1σ, h2σ]
    exact Prod.ext (by group) (by group)
  have hlhs := isTrans_mul (hξ₂ σ) (isTrans_gal σ hT_tr)
  have hrhs := isTrans_mul hT_tr (hξ₁ σ)
  dsimp only [mapG5] at hlhs hrhs
  rw [hrel_g] at hlhs
  have hpt := isTrans_point_unique hlhs hrhs
  calc ξ₁ σ - ξ₂ σ
      = (T + ξ₁ σ) - ξ₂ σ - T := by abel
    _ = (ξ₂ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom T) - ξ₂ σ - T := by rw [← hpt]
    _ = Point.map (W' := E.toWeierstrass) σ.toAlgHom T - T := by abel

private abbrev locSel (E : RatEllipticCurve) (K : Type) [Field K] [CharZero K]
    (ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point) : Prop :=
  ∀ ι : Qbar →ₐ[ℚ] AlgebraicClosure K, ∃ P : (E.toWeierstrass.baseChange (AlgebraicClosure K)).Point,
    ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : GQ), (∀ x, σ (ι x) = ι (τ x)) →
      Point.map (W' := E.toWeierstrass) ι (ξ τ) =
        Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P - P

private abbrev ZSelDef (E : RatEllipticCurve) : Type :=
  { ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point //
    (∀ σ, (5 : ℕ) • ξ σ = 0) ∧
    (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom (ξ τ)) ∧
    (∃ S : Finset Qbar, ∀ σ τ : GQ, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
    locSel E ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], locSel E (Padic p) ξ }

private abbrev relSelDef (E : RatEllipticCurve) (ξ η : ZSelDef E) : Prop :=
  ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧
    ∀ σ : GQ, ξ.1 σ - η.1 σ = Point.map (W' := E.toWeierstrass) σ.toAlgHom T - T

private abbrev SelDef (E : RatEllipticCurve) : Type := Quot (relSelDef E)

private abbrev solK (K : Type) [Field K] [CharZero K] (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) : Prop :=
  ∃ x : Fin 5 → K, x ≠ 0 ∧ (∑ i : Fin 5, x i • mvK K v i).rank ≤ 2

private abbrev orbsDef (a b : ℤ) : Set (Quot relQ) :=
  { O | ∃ v, Quot.mk relQ v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
    (∃ g : G5T ℂ, d1G5 g ∧ actV5 ℂ g (mvK ℂ (v0Std a b)) = mvK ℂ v) ∧
    ¬ relQ (v0Std a b) v ∧ solK ℝ v ∧ ∀ p [Fact p.Prime], solK (Padic p) v }

private lemma relSelDef_equiv (E : RatEllipticCurve) : Equivalence (relSelDef E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ξ; exact ⟨0, nsmul_zero 5, fun σ => by simp⟩
  · rintro ξ η ⟨T, hT5, hT⟩
    refine ⟨-T, ?_, fun σ => ?_⟩
    · rw [show (5 : ℕ) • (-T) = -((5 : ℕ) • T) from map_neg (nsmulAddMonoidHom 5) T, hT5, neg_zero]
    · have h1 := hT σ
      rw [map_neg]
      calc η.1 σ - ξ.1 σ = -(ξ.1 σ - η.1 σ) := by abel
        _ = -(Point.map (W' := E.toWeierstrass) σ.toAlgHom T - T) := congrArg Neg.neg h1
        _ = -Point.map (W' := E.toWeierstrass) σ.toAlgHom T - -T := by abel
  · rintro ξ η ζ ⟨T₁, h1, hT1⟩ ⟨T₂, h2, hT2⟩
    refine ⟨T₁ + T₂, by rw [nsmul_add, h1, h2, add_zero], fun σ => ?_⟩
    rw [map_add]
    have a1 := hT1 σ; have a2 := hT2 σ
    calc ξ.1 σ - ζ.1 σ
        = (ξ.1 σ - η.1 σ) + (η.1 σ - ζ.1 σ) := by abel
      _ = (Point.map (W' := E.toWeierstrass) σ.toAlgHom T₁ - T₁) +
            (Point.map (W' := E.toWeierstrass) σ.toAlgHom T₂ - T₂) := by rw [a1, a2]
      _ = Point.map (W' := E.toWeierstrass) σ.toAlgHom T₁ + Point.map (W' := E.toWeierstrass) σ.toAlgHom T₂ - (T₁ + T₂) := by abel

private lemma orb_to_sel_data (E : RatEllipticCurve)
    (hstab2 : ∀ g : G5T Qbar, d1G5 g → actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) →
      ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧ isTrans E g T)
    (O : orbsDef E.A E.B) :
    ∃ (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) (g : G5T Qbar) (ξ : ZSelDef E),
      Quot.mk relQ v = O.1 ∧ d1G5 g ∧
      actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v ∧
      (∀ σ : GQ, isTrans E (g.1⁻¹ * mapGL σ.toRingHom g.1, g.2⁻¹ * mapGL σ.toRingHom g.2) (ξ.1 σ)) := by
  rcases O with ⟨O, v, hvO, _, hC, _, hsolR, hsolP⟩
  obtain ⟨g, hg_d1, hg_act⟩ := nullstellensatz_G5 E.A E.B v hC
  have hmv_fix : ∀ (σ : GQ) (w : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ),
      mapV5 σ.toRingHom (mvK Qbar w) = mvK Qbar w := fun σ w => by
    funext i; ext r s; simp [mapV5, mvK, Matrix.map_apply]
  have hstab_σ : ∀ σ : GQ,
      d1G5 (g.1⁻¹ * mapGL σ.toRingHom g.1, g.2⁻¹ * mapGL σ.toRingHom g.2) ∧
      actV5 Qbar (g.1⁻¹ * mapGL σ.toRingHom g.1, g.2⁻¹ * mapGL σ.toRingHom g.2) (mvK Qbar (v0Std E.A E.B)) =
        mvK Qbar (v0Std E.A E.B) := by
    intro σ
    refine ⟨d1G5_coboundary σ.toRingHom hg_d1, ?_⟩
    have h1 : actV5 Qbar (mapG5 σ.toRingHom g) (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v := by
      rw [← hmv_fix σ (v0Std E.A E.B), ← actV5_map, hg_act, hmv_fix σ v]
    change actV5 Qbar ((g.1⁻¹, g.2⁻¹).1 * (mapG5 σ.toRingHom g).1,
        (g.1⁻¹, g.2⁻¹).2 * (mapG5 σ.toRingHom g).2) (mvK Qbar (v0Std E.A E.B)) =
      mvK Qbar (v0Std E.A E.B)
    rw [actV5_mul Qbar (g.1⁻¹, g.2⁻¹) (mapG5 σ.toRingHom g), h1, ← hg_act,
      ← actV5_mul Qbar (g.1⁻¹, g.2⁻¹) g]
    simp [actV5_one]
  have hexT : ∀ σ : GQ, ∃ T : (E.toWeierstrass.baseChange Qbar).Point,
      (5 : ℕ) • T = 0 ∧
      isTrans E (g.1⁻¹ * mapGL σ.toRingHom g.1, g.2⁻¹ * mapGL σ.toRingHom g.2) T := fun σ =>
    hstab2 _ (hstab_σ σ).1 (hstab_σ σ).2
  choose ξ hξ5 hξ_tr using hexT
  have hcoc : ∀ σ τ : GQ, ξ (σ * τ) = ξ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom (ξ τ) := by
    intro σ τ
    have hprod : (g.1⁻¹ * mapGL (σ * τ).toRingHom g.1, g.2⁻¹ * mapGL (σ * τ).toRingHom g.2) =
        ((g.1⁻¹ * mapGL σ.toRingHom g.1) * mapGL σ.toRingHom (g.1⁻¹ * mapGL τ.toRingHom g.1),
         (g.2⁻¹ * mapGL σ.toRingHom g.2) * mapGL σ.toRingHom (g.2⁻¹ * mapGL τ.toRingHom g.2)) := by
      simp only [mapGL_mul, mapGL_inv]
      have hcomp : (σ * τ).toRingHom = σ.toRingHom.comp τ.toRingHom := rfl
      rw [hcomp, mapGL_comp, mapGL_comp]
      exact Prod.ext (by group) (by group)
    have htr_mul := isTrans_mul (hξ_tr σ) (isTrans_gal σ (hξ_tr τ))
    dsimp only [mapG5] at htr_mul
    rw [← hprod] at htr_mul
    exact isTrans_point_unique (hξ_tr (σ * τ)) htr_mul
  have hcont : ∃ S : Finset Qbar, ∀ σ τ : GQ, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ := by
    let S : Finset Qbar :=
      (Finset.univ.biUnion fun r : Fin 5 => Finset.univ.image fun s : Fin 5 => g.1.1 r s) ∪
      (Finset.univ.biUnion fun r : Fin 5 => Finset.univ.image fun s : Fin 5 => g.2.1 r s)
    refine ⟨S, fun σ τ hagree => ?_⟩
    have heq1 : mapGL σ.toRingHom g.1 = mapGL τ.toRingHom g.1 := by
      ext r s
      exact hagree (g.1.1 r s) (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩))
    have heq2 : mapGL σ.toRingHom g.2 = mapGL τ.toRingHom g.2 := by
      ext r s
      exact hagree (g.2.1 r s) (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩))
    have htrτ := hξ_tr τ
    rw [← heq1, ← heq2] at htrτ
    exact isTrans_point_unique (hξ_tr σ) htrτ
  have hlocR : locSel E ℝ ξ := loc_of_sol E ℝ v g ξ hg_act hξ_tr hsolR
  have hlocP : ∀ (p : ℕ) [Fact p.Prime], locSel E (Padic p) ξ := fun p _ =>
    loc_of_sol E (Padic p) v g ξ hg_act hξ_tr (hsolP p)
  exact ⟨v, g, ⟨ξ, hξ5, hcoc, hcont, hlocR, hlocP⟩, hvO, hg_d1, hg_act, hξ_tr⟩

private lemma orbs_finite_of_hyp (E : RatEllipticCurve)
    (hfin : Finite (SelDef E))
    (hstab1 : ∀ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 →
      ∃ g : G5T Qbar, d1G5 g ∧ isTrans E g T)
    (hstab2 : ∀ g : G5T Qbar, d1G5 g → actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) →
      ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧ isTrans E g T) :
    (orbsDef E.A E.B).Finite := by
  choose v_of g_of ξ_of hvO_of hg_d1_of hg_act_of hξ_tr_of using orb_to_sel_data E hstab2
  let toSel : orbsDef E.A E.B → SelDef E := fun O => Quot.mk (relSelDef E) (ξ_of O)
  have htoSel_inj : Function.Injective toSel := by
    intro O₁ O₂ hEq
    have hrel : relSelDef E (ξ_of O₁) (ξ_of O₂) := ((relSelDef_equiv E).eqvGen_iff).mp (Quot.eq.mp hEq)
    have hrelV : relQ (v_of O₁) (v_of O₂) :=
      relQ_of_cohom E hstab1 (hg_d1_of O₁) (hg_d1_of O₂) (hg_act_of O₁) (hg_act_of O₂)
        (hξ_tr_of O₁) (hξ_tr_of O₂) hrel
    apply Subtype.ext
    rw [← hvO_of O₁, ← hvO_of O₂]
    exact Quot.sound hrelV
  have _ : Finite (orbsDef E.A E.B) := Finite.of_injective toSel htoSel_inj
  exact Set.toFinite (orbsDef E.A E.B)

private noncomputable def zeroCocDef (E : RatEllipticCurve) : ZSelDef E :=
  ⟨fun _ => 0,
   fun _ => nsmul_zero 5,
   fun _ _ => by simp,
   ⟨∅, fun _ _ _ => rfl⟩,
   fun _ => ⟨0, fun _ _ _ => by simp⟩,
   fun _ _ _ => ⟨0, fun _ _ _ => by simp⟩⟩

private lemma mkOrb_of_sel (E : RatEllipticCurve)
    (hstab2 : ∀ g : G5T Qbar, d1G5 g → actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) →
      ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧ isTrans E g T)
    (hbrauer : ∀ ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point,
      (∀ σ, (5 : ℕ) • ξ σ = 0) →
      (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom (ξ τ)) →
      (∃ S : Finset Qbar, ∀ σ τ : GQ, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) →
      locSel E ℝ ξ → (∀ (p : ℕ) [Fact p.Prime], locSel E (Padic p) ξ) →
      ∃ g : G5T Qbar, d1G5 g ∧ ∀ σ : GQ,
        isTrans E (g.1⁻¹ * mapGL σ.toRingHom g.1, g.2⁻¹ * mapGL σ.toRingHom g.2) (ξ σ))
    (ξ : ZSelDef E) (hne : ¬ relSelDef E ξ (zeroCocDef E)) :
    ∃ (v : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ) (g : G5T Qbar) (_hmem : Quot.mk relQ v ∈ orbsDef E.A E.B),
      d1G5 g ∧ actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v ∧
      ∀ σ : GQ, isTrans E (g.1⁻¹ * mapGL σ.toRingHom g.1, g.2⁻¹ * mapGL σ.toRingHom g.2) (ξ.1 σ) := by
  obtain ⟨g, hg_d1, hg_tr⟩ := hbrauer ξ.1 ξ.2.1 ξ.2.2.1 ξ.2.2.2.1 ξ.2.2.2.2.1 ξ.2.2.2.2.2
  let vQ := actV5 Qbar g (mvK Qbar (v0Std E.A E.B))
  have hvQ_fix : ∀ σ : GQ, mapV5 σ.toRingHom vQ = vQ := by
    intro σ
    dsimp only [vQ]
    rw [actV5_map]
    have hmv_fix : mapV5 σ.toRingHom (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) := by
      funext i; ext r s; simp [mapV5, mvK, Matrix.map_apply]
    rw [hmv_fix]
    have hsplit : mapG5 σ.toRingHom g =
        (g.1 * (g.1⁻¹ * mapGL σ.toRingHom g.1), g.2 * (g.2⁻¹ * mapGL σ.toRingHom g.2)) := by
      ext r s <;> simp [mapG5]
    rw [hsplit, actV5_mul Qbar g (g.1⁻¹ * mapGL σ.toRingHom g.1, g.2⁻¹ * mapGL σ.toRingHom g.2),
      (hg_tr σ).1]
  obtain ⟨v, hv_eq⟩ := galois_descent_V5 vQ hvQ_fix
  have hv_act : actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar v := hv_eq.symm
  have hv_skew : ∀ i : Fin 5, (v i)ᵀ = -(v i) := by
    intro i; ext r s
    apply (Rat.castHom Qbar).injective
    have hskew0 : ∀ j : Fin 5, (mvK Qbar (v0Std E.A E.B) j)ᵀ = -(mvK Qbar (v0Std E.A E.B) j) := by
      intro j; ext a b
      have h1 := congrFun (congrFun (v0Std_skew E.A E.B j) a) b
      simpa [mvK, Matrix.map_apply, map_neg] using congrArg (Rat.castHom Qbar) h1
    have hskewV := actV5_preserves_skew Qbar g (mvK Qbar (v0Std E.A E.B)) hskew0 i
    rw [hv_act] at hskewV
    have h1 := congrFun (congrFun hskewV r) s
    simpa [mvK, Matrix.map_apply, map_neg] using h1
  have hv_C : ∃ gC : G5T ℂ, d1G5 gC ∧ actV5 ℂ gC (mvK ℂ (v0Std E.A E.B)) = mvK ℂ v := by
    have _ : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    let ιC : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
    refine ⟨mapG5 ιC.toRingHom g, d1G5_map ιC.toRingHom hg_d1, ?_⟩
    have h1 := congrArg (mapV5 ιC.toRingHom) hv_act
    rw [actV5_map] at h1
    have hmv : ∀ w : Fin 5 → Matrix (Fin 5) (Fin 5) ℚ, mapV5 ιC.toRingHom (mvK Qbar w) = mvK ℂ w := by
      intro w; funext i; ext r s; simp [mapV5, mvK, Matrix.map_apply]
    rw [hmv, hmv] at h1
    exact h1
  have hv_not_triv : ¬ relQ (v0Std E.A E.B) v := by
    intro hrel0
    apply hne
    have htr0 : ∀ σ : GQ, isTrans E ((1 : GL (Fin 5) Qbar)⁻¹ * mapGL σ.toRingHom 1,
        (1 : GL (Fin 5) Qbar)⁻¹ * mapGL σ.toRingHom 1) (0 : (E.toWeierstrass.baseChange Qbar).Point) := by
      intro σ
      have h1 : (1 : GL (Fin 5) Qbar)⁻¹ * mapGL σ.toRingHom 1 = 1 := by
        simp [mapGL]
      rw [h1]
      refine ⟨actV5_one Qbar _, fun P => ⟨1, one_ne_zero, by simp⟩⟩
    exact cohom_of_relQ E hstab2 hg_d1 d1G5_one hv_act (actV5_one Qbar _) hg_tr htr0
      (relQ_equiv.symm hrel0)
  have hsolR : solK ℝ v := sol_of_loc E ℝ v hv_skew g ξ.1 hv_act hg_tr ξ.2.2.2.2.1
  have hsolP : ∀ (p : ℕ) [Fact p.Prime], solK (Padic p) v := fun p _ =>
    sol_of_loc E (Padic p) v hv_skew g ξ.1 hv_act hg_tr (ξ.2.2.2.2.2 p)
  have hmem : Quot.mk relQ v ∈ orbsDef E.A E.B :=
    ⟨v, rfl, hv_skew, hv_C, hv_not_triv, hsolR, hsolP⟩
  exact ⟨v, g, hmem, hg_d1, hv_act, hg_tr⟩

private lemma sel_inj_of_hyp (E : RatEllipticCurve)
    (hstab1 : ∀ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 →
      ∃ g : G5T Qbar, d1G5 g ∧ isTrans E g T)
    (hstab2 : ∀ g : G5T Qbar, d1G5 g → actV5 Qbar g (mvK Qbar (v0Std E.A E.B)) = mvK Qbar (v0Std E.A E.B) →
      ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℕ) • T = 0 ∧ isTrans E g T)
    (hbrauer : ∀ ξ : GQ → (E.toWeierstrass.baseChange Qbar).Point,
      (∀ σ, (5 : ℕ) • ξ σ = 0) →
      (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom (ξ τ)) →
      (∃ S : Finset Qbar, ∀ σ τ : GQ, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) →
      locSel E ℝ ξ → (∀ (p : ℕ) [Fact p.Prime], locSel E (Padic p) ξ) →
      ∃ g : G5T Qbar, d1G5 g ∧ ∀ σ : GQ,
        isTrans E (g.1⁻¹ * mapGL σ.toRingHom g.1, g.2⁻¹ * mapGL σ.toRingHom g.2) (ξ σ)) :
    ∃ f : SelDef E → Option (orbsDef E.A E.B), Function.Injective f := by
  let hmkOrb := mkOrb_of_sel E hstab2 hbrauer
  let liftF : ZSelDef E → Option (orbsDef E.A E.B) := fun ξ =>
    if h : relSelDef E ξ (zeroCocDef E) then none
    else some ⟨Quot.mk relQ (hmkOrb ξ h).choose, (hmkOrb ξ h).choose_spec.choose_spec.choose⟩
  have hwd : ∀ ξ₁ ξ₂ : ZSelDef E, relSelDef E ξ₁ ξ₂ → liftF ξ₁ = liftF ξ₂ := by
    intro ξ₁ ξ₂ h12
    have hiff : relSelDef E ξ₁ (zeroCocDef E) ↔ relSelDef E ξ₂ (zeroCocDef E) :=
      ⟨fun h1 => (relSelDef_equiv E).trans ((relSelDef_equiv E).symm h12) h1,
       fun h2 => (relSelDef_equiv E).trans h12 h2⟩
    by_cases h1 : relSelDef E ξ₁ (zeroCocDef E)
    · have h2 : relSelDef E ξ₂ (zeroCocDef E) := hiff.mp h1
      simp [liftF, h1, h2]
    · have h2 : ¬ relSelDef E ξ₂ (zeroCocDef E) := fun hc => h1 (hiff.mpr hc)
      simp only [liftF, dif_neg h1, dif_neg h2, Option.some.injEq]
      apply Subtype.ext
      have hspec1 := (hmkOrb ξ₁ h1).choose_spec.choose_spec.choose_spec
      have hspec2 := (hmkOrb ξ₂ h2).choose_spec.choose_spec.choose_spec
      exact Quot.sound (relQ_of_cohom E hstab1 hspec1.1 hspec2.1 hspec1.2.1 hspec2.2.1
        hspec1.2.2 hspec2.2.2 h12)
  let f : SelDef E → Option (orbsDef E.A E.B) := Quot.lift liftF hwd
  refine ⟨f, ?_⟩
  intro x₁ x₂ hEq
  induction x₁ using Quot.ind with
  | _ ξ₁ =>
    induction x₂ using Quot.ind with
    | _ ξ₂ =>
      change liftF ξ₁ = liftF ξ₂ at hEq
      by_cases h1 : relSelDef E ξ₁ (zeroCocDef E)
      · by_cases h2 : relSelDef E ξ₂ (zeroCocDef E)
        · exact Quot.sound ((relSelDef_equiv E).trans h1 ((relSelDef_equiv E).symm h2))
        · simp [liftF, h1, h2] at hEq
      · by_cases h2 : relSelDef E ξ₂ (zeroCocDef E)
        · simp [liftF, h1, h2] at hEq
        · simp only [liftF, dif_neg h1, dif_neg h2, Option.some.injEq, Subtype.mk.injEq] at hEq
          have hspec1 := (hmkOrb ξ₁ h1).choose_spec.choose_spec.choose_spec
          have hspec2 := (hmkOrb ξ₂ h2).choose_spec.choose_spec.choose_spec
          have hrelV : relQ (hmkOrb ξ₁ h1).choose (hmkOrb ξ₂ h2).choose :=
            (relQ_equiv.eqvGen_iff).mp (Quot.eq.mp hEq)
          exact Quot.sound (cohom_of_relQ E hstab2 hspec1.1 hspec2.1 hspec1.2.1 hspec2.2.1
            hspec1.2.2 hspec2.2.2 hrelV)

/- Part 9: The three independent sub-hypotheses and `main` -/

/-- Weak Mordell-Weil: the canonical 5-Selmer group `Sel_5(E)` is finite for every rational
elliptic curve `E`. -/
def H1 : Prop :=
  let Q := AlgebraicClosure ℚ; let G := Q ≃ₐ[ℚ] Q
  let Sel (E : RatEllipticCurve) : Type :=
    let W := E.toWeierstrass
    let loc (K : Type) [Field K] [CharZero K] (ξ : G → (W.baseChange Q).Point) :=
      ∀ ι : Q →ₐ[ℚ] AlgebraicClosure K, ∃ P : (W.baseChange (AlgebraicClosure K)).Point,
        ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : G), (∀ x, σ (ι x) = ι (τ x)) →
          Point.map (W' := W) ι (ξ τ) = Point.map (W' := W) (σ.toAlgHom.restrictScalars ℚ) P - P
    Quot (fun ξ η : { ξ : G → (W.baseChange Q).Point //
      (∀ σ, (5 : ℕ) • ξ σ = 0) ∧ (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := W) σ.toAlgHom (ξ τ)) ∧
      (∃ S : Finset Q, ∀ σ τ : G, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) ∧
      loc ℝ ξ ∧ ∀ (p : ℕ) [Fact p.Prime], loc (Padic p) ξ } =>
      ∃ T : (W.baseChange Q).Point, (5 : ℕ) • T = 0 ∧
        ∀ σ : G, ξ.1 σ - η.1 σ = Point.map (W' := W) σ.toAlgHom T - T)
  ∀ E : RatEllipticCurve, Finite (Sel E)

/-- Heisenberg / Kostant 5-torsion stabilizer theorem: over `AlgebraicClosure ℚ`, the stabilizer
of the Kostant 5-covering `v0(E.A, E.B)` in `G5Tilde` modulo central scaling corresponds exactly
to translation by 5-torsion points `E(Qbar)[5]` on the degree-5 embedding `embedE`. -/
def H2 : Prop :=
  let Q := AlgebraicClosure ℚ
  let F := Fin 5; let M R := Matrix F F R; let G5 := GL F Q × GL F Q
  let d1 (g : G5) := g.1.det * g.2.det ^ 2 = 1
  let act (g : G5) (v : F → M Q) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let e p q (c : ℚ) : M ℚ := fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0
  let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
    e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let mv (v : F → M ℚ) i := (v i).map (Rat.castHom Q)
  let emb (E : RatEllipticCurve) (P : (E.toWeierstrass.baseChange Q).Point) : F → Q :=
    Point.casesOn P ![0, 0, 0, 0, 1] (fun x y _ => ![1, x, y, x ^ 2, x * y])
  let isTr (E : RatEllipticCurve) (g : G5) (T : (E.toWeierstrass.baseChange Q).Point) :=
    act g (mv (v0 E.A E.B)) = mv (v0 E.A E.B) ∧
    ∀ P : (E.toWeierstrass.baseChange Q).Point,
      ∃ c : Q, c ≠ 0 ∧ g.1.1ᵀ *ᵥ emb E P = c • emb E (P + T)
  ∀ E : RatEllipticCurve,
    (∀ T : (E.toWeierstrass.baseChange Q).Point, (5 : ℕ) • T = 0 →
      ∃ g : G5, d1 g ∧ isTr E g T) ∧
    (∀ g : G5, d1 g → act g (mv (v0 E.A E.B)) = mv (v0 E.A E.B) →
      ∃ T : (E.toWeierstrass.baseChange Q).Point, (5 : ℕ) • T = 0 ∧ isTr E g T)

/-- Vanishing of the period-index / Brauer obstruction on `Sel_5(E)`: every 5-Selmer cocycle `ξ`
splits in `G5Tilde(Qbar) / Qbar^*`, i.e., there exists `g ∈ G5Tilde(Qbar)` whose coboundary
`g⁻¹ * σ(g)` stabilizes `v0(E.A, E.B)` and acts by translation by `ξ σ` on `embedE`. -/
def H3 : Prop :=
  let Q := AlgebraicClosure ℚ; let G := Q ≃ₐ[ℚ] Q
  let F := Fin 5; let M R := Matrix F F R; let G5 := GL F Q × GL F Q
  let d1 (g : G5) := g.1.det * g.2.det ^ 2 = 1
  let act (g : G5) (v : F → M Q) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let e p q (c : ℚ) : M ℚ := fun a b => if a = p ∧ b = q then c else if a = q ∧ b = p then -c else 0
  let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1,
    e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let mv (v : F → M ℚ) i := (v i).map (Rat.castHom Q)
  let emb (E : RatEllipticCurve) (P : (E.toWeierstrass.baseChange Q).Point) : F → Q :=
    Point.casesOn P ![0, 0, 0, 0, 1] (fun x y _ => ![1, x, y, x ^ 2, x * y])
  let mGL (σ : G) (A : GL F Q) : GL F Q := Units.map (RingHom.mapMatrix σ.toRingHom).toMonoidHom A
  let loc (E : RatEllipticCurve) (K : Type) [Field K] [CharZero K]
      (ξ : G → (E.toWeierstrass.baseChange Q).Point) :=
    ∀ ι : Q →ₐ[ℚ] AlgebraicClosure K, ∃ P : (E.toWeierstrass.baseChange (AlgebraicClosure K)).Point,
      ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (τ : G), (∀ x, σ (ι x) = ι (τ x)) →
        Point.map (W' := E.toWeierstrass) ι (ξ τ) =
          Point.map (W' := E.toWeierstrass) (σ.toAlgHom.restrictScalars ℚ) P - P
  ∀ E : RatEllipticCurve,
    ∀ ξ : G → (E.toWeierstrass.baseChange Q).Point,
      (∀ σ, (5 : ℕ) • ξ σ = 0) →
      (∀ σ τ, ξ (σ * τ) = ξ σ + Point.map (W' := E.toWeierstrass) σ.toAlgHom (ξ τ)) →
      (∃ S : Finset Q, ∀ σ τ : G, (∀ x ∈ S, σ x = τ x) → ξ σ = ξ τ) →
      loc E ℝ ξ → (∀ (p : ℕ) [Fact p.Prime], loc E (Padic p) ξ) →
      ∃ g : G5, d1 g ∧ ∀ σ : G,
        let h : G5 := (g.1⁻¹ * mGL σ g.1, g.2⁻¹ * mGL σ g.2)
        act h (mv (v0 E.A E.B)) = mv (v0 E.A E.B) ∧
        ∀ P : (E.toWeierstrass.baseChange Q).Point,
          ∃ c : Q, c ≠ 0 ∧ h.1.1ᵀ *ᵥ emb E P = c • emb E (P + ξ σ)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hfin hstab hbrauer E
  exact ⟨orbs_finite_of_hyp E (hfin E) (hstab E).1 (hstab E).2,
         sel_inj_of_hyp E (hstab E).1 (hstab E).2 (hbrauer E)⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
