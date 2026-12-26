import OMAStatements.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Bertrand
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
Disproof: the hiding constant grows at least like a power of n

For every R at least 1 there is n with R at most n at most 288 R^6 and R / 32 at most C(n)
(theorem OMA.HidingAux.hiding_power). Hence C(n) is not O(log n).

Construction. Fix h = 6 R^3 and a prime p with 2h < p at most 4h. For each quadratic polynomial P
over ZMod p take the unit vector psi_P = h^(-1/2) sum_u |u, P(u)>, u < h, and the sign pattern
s_P(x, y) = cos, sin of 2 pi y P(h + x) / p. Two quadratics agree in at most two points, so both
families are almost orthogonal, and evaluation at three points is independent, so the patterns are
orthogonal to all quadratic forms in the psi_P. The device is the thresholded sum of the patterns
weighted by the overlaps |<psi_P, psi>|^2.
-/

namespace OMA.HidingAux

open scoped BigOperators ComplexConjugate

/-- Almost orthogonal families: norm of a combination. -/
lemma gram_bound {𝕜 E T : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [DecidableEq T] (v : T → E) (D μ : ℝ) (hμ : 0 ≤ μ) (hD : ∀ t, ‖v t‖ ^ 2 ≤ D)
    (hv : ∀ t t', t ≠ t' → ‖inner 𝕜 (v t) (v t')‖ ≤ μ) (S : Finset T) (c : T → 𝕜) :
    ‖∑ t ∈ S, c t • v t‖ ^ 2 ≤ (D + μ * S.card) * ∑ t ∈ S, ‖c t‖ ^ 2 := by
  have h1 : ‖∑ t ∈ S, c t • v t‖ ^ 2
      ≤ ∑ t ∈ S, ∑ t' ∈ S, ‖c t‖ * ‖c t'‖ * ((if t = t' then D else 0) + μ) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner, map_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [inner_sum, map_sum]
    refine Finset.sum_le_sum fun t' _ => ?_
    refine (RCLike.re_le_norm _).trans ?_
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h : t = t'
    · subst h
      have := hD t
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
      simp only [norm_pow, RCLike.norm_ofReal, abs_norm]
      linarith
    · rw [if_neg h]
      have := hv t t' h
      linarith
  refine h1.trans ?_
  have h2 : ∑ t ∈ S, ∑ t' ∈ S, ‖c t‖ * ‖c t'‖ * ((if t = t' then D else 0) + μ)
      = D * ∑ t ∈ S, ‖c t‖ ^ 2 + μ * (∑ t ∈ S, ‖c t‖) ^ 2 := by
    have : ∀ t ∈ S, ∑ t' ∈ S, ‖c t‖ * ‖c t'‖ * ((if t = t' then D else 0) + μ)
        = D * ‖c t‖ ^ 2 + μ * (‖c t‖ * ∑ t' ∈ S, ‖c t'‖) := by
      intro t ht
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, if_pos ht]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sq (∑ t ∈ S, ‖c t‖)]
  rw [h2]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun t => ‖c t‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hμ
  nlinarith [h4]

/-- Bessel type bound with constant two. -/
lemma bessel_two {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq T] (v : T → E) (μ : ℝ) (hμ : 0 ≤ μ) (hD : ∀ t, ‖v t‖ = 1)
    (hv : ∀ t t', t ≠ t' → ‖inner ℂ (v t) (v t')‖ ≤ μ) (S : Finset T) (hS : μ * S.card ≤ 1)
    (ψ : E) (hψ : ‖ψ‖ = 1) :
    ∑ t ∈ S, ‖inner ℂ (v t) ψ‖ ^ 2 ≤ 2 := by
  have h1 := gram_bound (𝕜 := ℂ) v 1 μ hμ (fun t => by rw [hD t]; norm_num) hv S
    (fun t => inner ℂ (v t) ψ)
  set w := ∑ t ∈ S, (inner ℂ (v t) ψ) • v t with hw
  set a := ∑ t ∈ S, ‖inner ℂ (v t) ψ‖ ^ 2 with ha
  have h2 : inner ℂ w ψ = (a : ℂ) := by
    rw [hw, sum_inner, ha]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have h3 : a ≤ ‖w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) w ψ
    rw [h2, hψ, mul_one, Complex.norm_real] at this
    exact (le_abs_self a).trans this
  have h0 : 0 ≤ a := by positivity
  have h4 : a ^ 2 ≤ 2 * a := by
    calc a ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
      _ ≤ (1 + μ * S.card) * a := h1
      _ ≤ 2 * a := by nlinarith
  nlinarith

/-- A set all of whose subsets of size `k` are excluded has fewer than `k` elements. -/
lemma card_lt_of_no_subset {T : Type*} (S : Finset T) (k : ℕ)
    (h : ∀ S' ⊆ S, S'.card = k → False) : S.card < k := by
  by_contra hc
  obtain ⟨S', h1, h2⟩ := Finset.exists_subset_card_eq (not_lt.mp hc)
  exact h S' h1 h2

/-- Few overlaps above the threshold. -/
lemma card_big {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq T] (v : T → E) (h R : ℕ) (hR : 1 ≤ R) (hh : h = 6 * R ^ 3)
    (hD : ∀ t, ‖v t‖ = 1)
    (hv : ∀ t t', t ≠ t' → ‖inner ℂ (v t) (v t')‖ ≤ 2 / h) (S : Finset T)
    (ψ : E) (hψ : ‖ψ‖ = 1) (hS : ∀ t ∈ S, 1 / (R : ℝ) ^ 3 ≤ ‖inner ℂ (v t) ψ‖ ^ 2) :
    ∑ t ∈ S, ‖inner ℂ (v t) ψ‖ ^ 2 ≤ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR3 : (1 : ℝ) ≤ (R : ℝ) ^ 3 := one_le_pow₀ hR'
  have hhr : (h : ℝ) = 6 * (R : ℝ) ^ 3 := by rw [hh]; push_cast; ring
  have hcard : S.card < 2 * R ^ 3 + 1 := by
    apply card_lt_of_no_subset
    intro S' hS' hc
    have hc' : (S'.card : ℝ) = 2 * (R : ℝ) ^ 3 + 1 := by rw [hc]; push_cast; ring
    have h1 := bessel_two v (2 / h) (by positivity) hD hv S' (by
      rw [hc', hhr, div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith) ψ hψ
    have h2 : (S'.card : ℝ) * (1 / (R : ℝ) ^ 3) ≤ ∑ t ∈ S', ‖inner ℂ (v t) ψ‖ ^ 2 := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun t ht => hS t (hS' ht)
    have h3 := h2.trans h1
    rw [hc', mul_one_div, div_le_iff₀ (by positivity)] at h3
    linarith
  refine bessel_two v (2 / h) (by positivity) hD hv S ?_ ψ hψ
  have hc' : (S.card : ℝ) ≤ 2 * (R : ℝ) ^ 3 := by
    have : S.card ≤ 2 * R ^ 3 := by omega
    exact_mod_cast this
  rw [hhr, div_mul_eq_mul_div, div_le_one (by positivity)]
  nlinarith

/-- Few sign patterns correlate with a given one. -/
lemma card_corr {X T : Type*} [Fintype X] [DecidableEq T] (s : T → X → ℝ)
    (h R : ℕ) (hR : 1 ≤ R) (hh : h = 6 * R ^ 3) (M : ℝ) (hM : 0 < M) (hMX : M = Fintype.card X)
    (hs : ∀ t x, |s t x| ≤ 1)
    (hc : ∀ t t', t ≠ t' → |∑ x, s t x * s t' x| ≤ M / h)
    (e : X → ℝ) (he : ∀ x, |e x| ≤ 1) (S : Finset T)
    (hS : ∀ t ∈ S, M / R ≤ |∑ x, e x * s t x|) : (S.card : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR'
  have hhr : (h : ℝ) = 6 * (R : ℝ) ^ 3 := by rw [hh]; push_cast; ring
  have hR23 : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 3 := pow_le_pow_right₀ hR' (by norm_num)
  have hhpos : (0 : ℝ) < h := by rw [hhr]; positivity
  have key : S.card < 2 * R ^ 2 + 1 := by
    apply card_lt_of_no_subset
    intro S' hS' hcard
    have hk : (S'.card : ℝ) = 2 * (R : ℝ) ^ 2 + 1 := by rw [hcard]; push_cast; ring
    let V : T → EuclideanSpace ℝ X := fun t => WithLp.toLp 2 (s t)
    let W : EuclideanSpace ℝ X := WithLp.toLp 2 e
    have hin : ∀ a b : X → ℝ, inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ X) (WithLp.toLp 2 b)
        = ∑ x, a x * b x := by
      intro a b
      simp [PiLp.inner_apply, mul_comm]
    have hn : ∀ a : X → ℝ, (∀ x, |a x| ≤ 1) →
        ‖(WithLp.toLp 2 a : EuclideanSpace ℝ X)‖ ^ 2 ≤ M := by
      intro a ha
      rw [← real_inner_self_eq_norm_sq, hin, hMX]
      have : ∑ x : X, a x * a x ≤ ∑ _x : X, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => by
          have := abs_le.mp (ha x)
          nlinarith
      simpa using this
    let σ : T → ℝ := fun t => if 0 ≤ ∑ x, e x * s t x then 1 else -1
    have hσ : ∀ t, ‖σ t‖ ^ 2 = 1 := by
      intro t; dsimp [σ]; split_ifs <;> norm_num
    have hσ2 : ∀ t, σ t * ∑ x, e x * s t x = |∑ x, e x * s t x| := by
      intro t; dsimp [σ]; split_ifs with h0
      · rw [abs_of_nonneg h0, one_mul]
      · rw [abs_of_neg (not_le.mp h0)]; ring
    have h1 := gram_bound (𝕜 := ℝ) V M (M / h) (by positivity) (fun t => hn _ (hs t))
      (fun t t' htt => by
        have := hc t t' htt
        rw [← hin] at this
        exact this) S' σ
    have hsum : ∑ t ∈ S', ‖σ t‖ ^ 2 = S'.card := by
      rw [Finset.sum_congr rfl fun t _ => hσ t]; simp
    rw [hsum] at h1
    have h2 : inner ℝ W (∑ t ∈ S', σ t • V t) = ∑ t ∈ S', |∑ x, e x * s t x| := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [inner_smul_right, ← hσ2 t, ← hin]
    have h3 : (S'.card : ℝ) * (M / R) ≤ ∑ t ∈ S', |∑ x, e x * s t x| := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun t ht => hS t (hS' ht)
    have h4 : (S'.card : ℝ) * (M / R) ≤ ‖W‖ * ‖∑ t ∈ S', σ t • V t‖ :=
      (h3.trans h2.symm.le).trans (real_inner_le_norm _ _)
    have h5 : ((S'.card : ℝ) * (M / R)) ^ 2 ≤ M * ((M + M / h * S'.card) * S'.card) := by
      calc ((S'.card : ℝ) * (M / R)) ^ 2 ≤ (‖W‖ * ‖∑ t ∈ S', σ t • V t‖) ^ 2 := by
            gcongr
        _ = ‖W‖ ^ 2 * ‖∑ t ∈ S', σ t • V t‖ ^ 2 := by ring
        _ ≤ M * ((M + M / h * S'.card) * S'.card) := by
            gcongr
            exact hn _ he
    set k : ℝ := (S'.card : ℝ) with hkdef
    have hkpos : 0 < k := by rw [hk]; positivity
    have hkh : k ≤ h := by rw [hk, hhr]; nlinarith
    have h6 : k ≤ (R : ℝ) ^ 2 * (1 + k / h) := by
      have e1 : (k * (M / R)) ^ 2 = (k * M ^ 2) * (k / (R : ℝ) ^ 2) := by
        field_simp
      have e2 : M * ((M + M / h * k) * k) = (k * M ^ 2) * (1 + k / h) := by
        field_simp
      rw [e1, e2] at h5
      have h7 := le_of_mul_le_mul_left h5 (by positivity)
      rwa [div_le_iff₀ (by positivity), mul_comm] at h7
    have h8 : k / h ≤ 1 := by rwa [div_le_one hhpos]
    have h9 : k ≤ (R : ℝ) ^ 2 * 2 := h6.trans (by gcongr; linarith)
    linarith
  have : S.card ≤ 2 * R ^ 2 := by omega
  exact_mod_cast this

end OMA.HidingAux

namespace OMA.HidingAux

open scoped BigOperators ComplexConjugate
open OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089

variable {d m : ℕ}

/-- The real linear functional on matrices attached to `A`. -/
def lin (A ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ := (∑ i, ∑ j, A i j * ρ j i).re

lemma hermExpect_eq (A : Matrix (Fin d) (Fin d) ℂ) (ψ : UnitVec d) :
    hermExpect A ψ = lin A (pureProj ψ.val) := by
  unfold hermExpect lin
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [pureProj, Matrix.of_apply]
  ring

lemma lin_zero (A : Matrix (Fin d) (Fin d) ℂ) : lin A 0 = 0 := by simp [lin]

lemma lin_sum_right {J : Type*} (S : Finset J) (A : Matrix (Fin d) (Fin d) ℂ) (c : J → ℝ)
    (P : J → Matrix (Fin d) (Fin d) ℂ) :
    lin A (∑ k ∈ S, (c k : ℂ) • P k) = ∑ k ∈ S, c k * lin A (P k) := by
  unfold lin
  have h1 : ∀ k, c k * (∑ i, ∑ j, A i j * P k j i).re
      = (∑ i, ∑ j, A i j * ((c k : ℂ) * P k j i)).re := by
    intro k
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← Complex.re_sum]
  congr 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma lin_sum_left {J : Type*} (S : Finset J) (ρ : Matrix (Fin d) (Fin d) ℂ) (c : J → ℝ)
    (P : J → Matrix (Fin d) (Fin d) ℂ) :
    lin (∑ k ∈ S, (c k : ℂ) • P k) ρ = ∑ k ∈ S, c k * lin (P k) ρ := by
  have hsymm : ∀ A B : Matrix (Fin d) (Fin d) ℂ, lin A B = lin B A := by
    intro A B
    unfold lin
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hsymm, lin_sum_right]
  exact Finset.sum_congr rfl fun k _ => by rw [hsymm]

lemma trace_pureProj (ψ : UnitVec d) : ∑ i, pureProj ψ.val i i = 1 := by
  have h := ψ.2
  have : ((∑ i : Fin d, Complex.normSq (ψ.1 i) : ℝ) : ℂ) = 1 := by rw [h]; simp
  rw [← this]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pureProj, Complex.mul_conj]

lemma tvDist_nonneg (p q : Fin m → ℝ) : 0 ≤ tvDist p q := by
  unfold tvDist; positivity

lemma avg_nonneg (f : UnitVec d → ProbSimplex m) (E : Ensemble d) (x : Fin m) :
    0 ≤ E.avgOutcome f x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (E.weights_nonneg i) ((f _).2.1 x)

lemma avg_sum (f : UnitVec d → ProbSimplex m) (E : Ensemble d) :
    ∑ x, E.avgOutcome f x = 1 := by
  unfold Ensemble.avgOutcome
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (f _).2.2, mul_one]
  exact E.weights_sum

lemma tv_le_one (p q : Fin m → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) : tvDist p q ≤ 1 := by
  unfold tvDist
  have : ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) :=
    Finset.sum_le_sum fun x _ => abs_le.mpr ⟨by linarith [hp x, hq x], by linarith [hp x, hq x]⟩
  rw [Finset.sum_add_distrib, hp1, hq1] at this
  linarith

lemma signal_bdd (f : UnitVec d → ProbSimplex m) :
    BddAbove {t : ℝ | ∃ E₁ E₂ : Ensemble d, E₁.densityMatrix = E₂.densityMatrix ∧
      t = tvDist (E₁.avgOutcome f) (E₂.avgOutcome f)} := by
  refine ⟨1, ?_⟩
  rintro t ⟨E₁, E₂, -, rfl⟩
  exact tv_le_one _ _ (avg_nonneg f E₁) (avg_nonneg f E₂) (avg_sum f E₁) (avg_sum f E₂)

lemma signal_nonneg (f : UnitVec d → ProbSimplex m) : 0 ≤ signal f := by
  refine Real.sSup_nonneg ?_
  rintro t ⟨E₁, E₂, -, rfl⟩
  exact tvDist_nonneg _ _

lemma le_signal (f : UnitVec d → ProbSimplex m) (E₁ E₂ : Ensemble d)
    (h : E₁.densityMatrix = E₂.densityMatrix) :
    tvDist (E₁.avgOutcome f) (E₂.avgOutcome f) ≤ signal f :=
  le_csSup (signal_bdd f) ⟨E₁, E₂, h, rfl⟩

/-- An ensemble from nonnegative weights over any finite index type. -/
noncomputable def mkEns {J : Type*} [Fintype J] [Nonempty J] (w : J → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : ∑ k, w k = 1) (φ : J → UnitVec d) : Ensemble d where
  size := Fintype.card J
  size_pos := Fintype.card_pos
  weights := fun i => w ((Fintype.equivFin J).symm i)
  weights_nonneg := fun i => hw _
  weights_sum := by rw [Equiv.sum_comp (Fintype.equivFin J).symm w]; exact hs
  states := fun i => φ ((Fintype.equivFin J).symm i)

lemma mkEns_density {J : Type*} [Fintype J] [Nonempty J] (w : J → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : ∑ k, w k = 1) (φ : J → UnitVec d) :
    (mkEns w hw hs φ).densityMatrix = ∑ k, (w k : ℂ) • pureProj (φ k).val :=
  Equiv.sum_comp (Fintype.equivFin J).symm fun k => (w k : ℂ) • pureProj (φ k).val

lemma mkEns_avg {J : Type*} [Fintype J] [Nonempty J] (w : J → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : ∑ k, w k = 1) (φ : J → UnitVec d) (f : UnitVec d → ProbSimplex m) (x : Fin m) :
    (mkEns w hw hs φ).avgOutcome f x = ∑ k, w k * (f (φ k)).val x :=
  Equiv.sum_comp (Fintype.equivFin J).symm fun k => w k * (f (φ k)).val x

/-- Signal controls every signed combination with zero barycentre. -/
lemma signed_le {J : Type*} [Fintype J] (f : UnitVec d → ProbSimplex m) (c : J → ℝ)
    (φ : J → UnitVec d) (h : ∑ k, (c k : ℂ) • pureProj (φ k).val = 0) :
    (1 / 2 : ℝ) * ∑ x, |∑ k, c k * (f (φ k)).val x| ≤ (∑ k, |c k|) * signal f := by
  have hsum : ∑ k, c k = 0 := by
    have h1 : ∑ i, (∑ k, (c k : ℂ) • pureProj (φ k).val) i i = 0 := by rw [h]; simp
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [Finset.sum_comm] at h1
    simp_rw [← Finset.mul_sum, trace_pureProj, mul_one] at h1
    exact_mod_cast h1
  let a : J → ℝ := fun k => max (c k) 0
  let b : J → ℝ := fun k => max (-c k) 0
  have hab : ∀ k, c k = a k - b k := by
    intro k; dsimp [a, b]
    rcases le_total 0 (c k) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have habs : ∀ k, |c k| = a k + b k := by
    intro k; dsimp [a, b]
    rcases le_total 0 (c k) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), abs_of_nonneg h0]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith), abs_of_nonpos h0]; ring
  have ha : ∀ k, 0 ≤ a k := fun k => le_max_right _ _
  have hb : ∀ k, 0 ≤ b k := fun k => le_max_right _ _
  set W := ∑ k, a k with hW
  have hWb : ∑ k, b k = W := by
    have : ∑ k, c k = ∑ k, a k - ∑ k, b k := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => hab k
    linarith
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun k _ => ha k
  have hC : ∑ k, |c k| = 2 * W := by
    rw [Finset.sum_congr rfl fun k _ => habs k, Finset.sum_add_distrib, hWb]; ring
  have hsig := signal_nonneg f
  rcases hW0.eq_or_lt with h0 | hpos
  · have hz : ∀ k, c k = 0 := by
      have h2 : ∑ k, |c k| = 0 := by rw [hC, ← h0]; ring
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (c k))).mp h2 k
        (Finset.mem_univ k)
      exact abs_eq_zero.mp this
    simp [hz]
  · have : Nonempty J := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [hW] at hpos
      simp at hpos
    let E₁ := mkEns (fun k => a k / W) (fun k => div_nonneg (ha k) hW0)
      (by rw [← Finset.sum_div, ← hW, div_self hpos.ne']) φ
    let E₂ := mkEns (fun k => b k / W) (fun k => div_nonneg (hb k) hW0)
      (by rw [← Finset.sum_div, hWb, div_self hpos.ne']) φ
    have hd : E₁.densityMatrix = E₂.densityMatrix := by
      rw [mkEns_density, mkEns_density, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      have : ∀ k, ((a k / W : ℝ) : ℂ) • pureProj (φ k).val - ((b k / W : ℝ) : ℂ) • pureProj (φ k).val
          = ((1 / W : ℝ) : ℂ) • ((c k : ℂ) • pureProj (φ k).val) := by
        intro k
        rw [← sub_smul, smul_smul, hab k]
        congr 1
        push_cast; ring
      rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.smul_sum, h, smul_zero]
    have h1 := le_signal f E₁ E₂ hd
    have h2 : tvDist (E₁.avgOutcome f) (E₂.avgOutcome f)
        = (1 / W) * ((1 / 2 : ℝ) * ∑ x, |∑ k, c k * (f (φ k)).val x|) := by
      unfold tvDist
      rw [mul_left_comm, Finset.mul_sum (a := 1 / W)]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mkEns_avg, mkEns_avg, ← Finset.sum_sub_distrib]
      have hWi : (1 / W) = |1 / W| := (abs_of_nonneg (by positivity)).symm
      rw [hWi, ← abs_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hab k]; ring
    rw [h2, one_div, inv_mul_le_iff₀ hpos] at h1
    rw [hC]
    nlinarith

end OMA.HidingAux

namespace OMA.HidingAux

open scoped BigOperators ComplexConjugate
open OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089

variable {d m : ℕ}

lemma lin_add_left (A B ρ : Matrix (Fin d) (Fin d) ℂ) : lin (A + B) ρ = lin A ρ + lin B ρ := by
  simp [lin, add_mul, Finset.sum_add_distrib]

lemma lin_conjTranspose (B ρ : Matrix (Fin d) (Fin d) ℂ) (h : ρ.IsHermitian) :
    lin B.conjTranspose ρ = lin B ρ := by
  unfold lin
  rw [← Complex.conj_re (∑ i, ∑ j, B i j * ρ j i), map_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Matrix.conjTranspose_apply, ← h.apply i j]
  simp

lemma herm_of_form (B : Matrix (Fin d) (Fin d) ℂ) : ∃ A : Matrix (Fin d) (Fin d) ℂ,
    A.IsHermitian ∧ ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.IsHermitian → lin A ρ = lin B ρ := by
  refine ⟨((1 / 2 : ℝ) : ℂ) • (B + B.conjTranspose), ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    congr 1
    simp
  · intro ρ h
    have := lin_sum_left (Finset.univ : Finset Unit) ρ (fun _ => (1 / 2 : ℝ))
      (fun _ => B + B.conjTranspose)
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    rw [this, lin_add_left, lin_conjTranspose B ρ h]
    ring

lemma pureProj_herm (ψ : Fin d → ℂ) : (pureProj ψ).IsHermitian := by
  ext i j
  simp [pureProj, mul_comm]

lemma lin_repr (F : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ) :
    ∃ B : Matrix (Fin d) (Fin d) ℂ, ∀ ρ, F ρ = lin B ρ := by
  refine ⟨Matrix.of fun i j => (F (Matrix.single j i 1) : ℂ)
    - Complex.I * (F (Matrix.single j i Complex.I) : ℂ), fun ρ => ?_⟩
  have h1 : ρ = ∑ j, ∑ i, ((ρ j i).re • Matrix.single j i (1 : ℂ)
      + (ρ j i).im • Matrix.single j i Complex.I) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
    congr 1
    simp [Complex.re_add_im]
  conv_lhs => rw [h1]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  unfold lin
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]
  ring

lemma norm_entry_le (ψ : UnitVec d) (i j : Fin d) : ‖pureProj ψ.val i j‖ ≤ 1 := by
  have h : ∀ i, ‖ψ.val i‖ ≤ 1 := by
    intro i
    have h1 := Finset.single_le_sum (f := fun i => Complex.normSq (ψ.val i))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [ψ.2] at h1
    simp only [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (ψ.val i)]
  simp only [pureProj, Matrix.of_apply, norm_mul, RCLike.norm_conj]
  exact mul_le_one₀ (h i) (norm_nonneg _) (h j)

lemma lin_bound (B : Matrix (Fin d) (Fin d) ℂ) (ψ : UnitVec d) :
    |lin B (pureProj ψ.val)| ≤ ∑ i, ∑ j, ‖B i j‖ := by
  unfold lin
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_entry_le ψ j i)

lemma nonlin_nonneg (f : UnitVec d → ProbSimplex m) : 0 ≤ nonlinearity f := by
  refine Real.sInf_nonneg ?_
  rintro δ ⟨L, -, rfl⟩
  refine Real.sSup_nonneg ?_
  rintro t ⟨ψ, rfl⟩
  exact tvDist_nonneg _ _

lemma nonlin_le (f : UnitVec d → ProbSimplex m) (L : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hL : ∀ x, (L x).IsHermitian) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ ψ, tvDist (f ψ).val (fun x => hermExpect (L x) ψ) ≤ b) : nonlinearity f ≤ b := by
  have h1 : nonlinearity f ≤ sSup {t : ℝ | ∃ ψ : UnitVec d,
      t = tvDist (f ψ).val (fun x => hermExpect (L x) ψ)} := by
    refine csInf_le ⟨0, ?_⟩ ⟨L, hL, rfl⟩
    rintro δ ⟨L', -, rfl⟩
    refine Real.sSup_nonneg ?_
    rintro t ⟨ψ, rfl⟩
    exact tvDist_nonneg _ _
  refine h1.trans (Real.sSup_le ?_ hb)
  rintro t ⟨ψ, rfl⟩
  exact h ψ

/-- In a fixed dimension the nonlinearity is at most a constant times the signal. -/
lemma exists_bound (d : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) (f : UnitVec d → ProbSimplex m),
    nonlinearity f ≤ B * signal f := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℝ
    (Set.range fun ψ : UnitVec d => pureProj ψ.val)
  have : Fintype b := hli.setFinite.fintype
  have hφ : ∀ k : b, ∃ φ : UnitVec d, pureProj φ.val = (k : Matrix (Fin d) (Fin d) ℂ) :=
    fun k => hbS k.2
  choose φ hφ using hφ
  have hrange : Set.range ((↑) : b → Matrix (Fin d) (Fin d) ℂ) = b := Subtype.range_coe
  let bs := Module.Basis.span hli
  have hex : ∀ k : b, ∃ F : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ,
      F ∘ₗ (Submodule.span ℝ (Set.range ((↑) : b → Matrix (Fin d) (Fin d) ℂ))).subtype
        = bs.coord k := fun k => LinearMap.exists_extend _
  choose F hF using hex
  have hdec : ∀ ψ : UnitVec d, ∑ k, F k (pureProj ψ.val) • pureProj (φ k).val = pureProj ψ.val := by
    intro ψ
    have hmem : pureProj ψ.val ∈ Submodule.span ℝ
        (Set.range ((↑) : b → Matrix (Fin d) (Fin d) ℂ)) := by
      rw [hrange, hspan]
      exact Submodule.subset_span ⟨ψ, rfl⟩
    have h1 := bs.sum_repr ⟨_, hmem⟩
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h2
    have h3 := LinearMap.congr_fun (hF k) ⟨_, hmem⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply] at h3
    rw [h3, hφ k, Submodule.coe_smul, Module.Basis.span_apply]
  have hB := fun k => lin_repr (F k)
  choose B hB using hB
  have hA := fun k => herm_of_form (B k)
  choose A hAh hA using hA
  refine ⟨1 + ∑ k, ∑ i, ∑ j, ‖B k i j‖, by positivity, fun m f => ?_⟩
  have hsig := signal_nonneg f
  refine nonlin_le f (fun x => ∑ k, (((f (φ k)).val x : ℝ) : ℂ) • A k) ?_ _ (by positivity) ?_
  · intro x
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, (hAh k).eq]
    congr 1
    simp
  · intro ψ
    let c : Option b → ℝ := fun o => o.elim 1 fun k => -F k (pureProj ψ.val)
    let Φ : Option b → UnitVec d := fun o => o.elim ψ φ
    have h1 := signed_le f c Φ (by
      rw [Fintype.sum_option]
      have h2 : ∑ k : b, ((c (some k) : ℝ) : ℂ) • pureProj (Φ (some k)).val = -pureProj ψ.val := by
        conv_rhs => rw [← hdec ψ]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [c, Φ, Option.elim]
        rw [← neg_smul]
        exact Complex.coe_smul _ _
      rw [h2]
      simp [c, Φ])
    have h3 : tvDist (f ψ).val (fun x => hermExpect (∑ k, (((f (φ k)).val x : ℝ) : ℂ) • A k) ψ)
        = (1 / 2 : ℝ) * ∑ x, |∑ o, c o * (f (Φ o)).val x| := by
      unfold tvDist
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      beta_reduce
      rw [hermExpect_eq, lin_sum_left, Fintype.sum_option, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [c, Φ, Option.elim, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hA k _ (pureProj_herm _), ← hB k]
      ring
    rw [h3]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hsig)
    rw [Fintype.sum_option]
    simp only [c, Option.elim, abs_one, abs_neg]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    rw [hB k]
    exact lin_bound _ _

lemma hiding_bdd (n : ℕ) : BddAbove {r : ℝ | ∃ (d m : ℕ) (_ : 1 ≤ d) (_ : d ≤ n + 1) (_ : 1 ≤ m)
    (_ : m ≤ 2 * n) (f : UnitVec d → ProbSimplex m),
    0 < signal f ∧ r = nonlinearity f / signal f} := by
  choose B hB0 hB using exists_bound
  refine ⟨∑ d ∈ Finset.range (n + 2), B d, ?_⟩
  rintro r ⟨d, m, -, hd, -, -, f, hf, rfl⟩
  rw [div_le_iff₀ hf]
  refine (hB d m f).trans (mul_le_mul_of_nonneg_right ?_ hf.le)
  exact Finset.single_le_sum (f := B) (fun d _ => hB0 d) (Finset.mem_range.mpr (by omega))

end OMA.HidingAux

namespace OMA.HidingAux

open scoped BigOperators ComplexConjugate
open OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089

variable {d m : ℕ}

/-- The two-sided device built from a bounded vector valued function. -/
noncomputable def dev {X : Type*} [Fintype X] (e : Fin m ≃ X × Bool) (z : UnitVec d → X → ℝ)
    (hz : ∀ ψ x, |z ψ x| ≤ 1) (hX : 0 < (Fintype.card X : ℝ)) : UnitVec d → ProbSimplex m :=
  fun ψ => ⟨fun k => (1 + (if (e k).2 then 1 else -1) * z ψ (e k).1) / (2 * Fintype.card X), by
    intro k
    have h := abs_le.mp (hz ψ (e k).1)
    refine div_nonneg ?_ (by positivity)
    split_ifs <;> linarith [h.1, h.2], by
    rw [Equiv.sum_comp e (fun o : X × Bool =>
      (1 + (if o.2 then 1 else -1) * z ψ o.1) / (2 * (Fintype.card X : ℝ))),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    have : ∀ x : X, (1 + 1 * z ψ x) / (2 * (Fintype.card X : ℝ))
        + (1 + -1 * z ψ x) / (2 * (Fintype.card X : ℝ)) = 1 / Fintype.card X := by
      intro x; field_simp; ring
    rw [Finset.sum_congr rfl fun x _ => this x]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp⟩

lemma dev_signal {X : Type*} [Fintype X] (e : Fin m ≃ X × Bool) (z : UnitVec d → X → ℝ)
    (hz : ∀ ψ x, |z ψ x| ≤ 1) (hX : 0 < (Fintype.card X : ℝ)) (B : ℝ) (hB : 0 ≤ B)
    (H : ∀ g : X → ℝ, (∀ x, |g x| ≤ 1) → ∃ A : Matrix (Fin d) (Fin d) ℂ, ∀ ψ : UnitVec d,
      |∑ x, g x * z ψ x - lin A (pureProj ψ.val)| ≤ B) :
    signal (dev e z hz hX) ≤ B / Fintype.card X := by
  set M : ℝ := (Fintype.card X : ℝ) with hM
  refine Real.sSup_le ?_ (by positivity)
  rintro t ⟨E₁, E₂, hE, rfl⟩
  let Z : Ensemble d → X → ℝ := fun E x => ∑ i, E.weights i * z (E.states i) x
  have havg : ∀ (E : Ensemble d) k, E.avgOutcome (dev e z hz hX) k
      = (1 + (if (e k).2 then 1 else -1) * Z E (e k).1) / (2 * M) := by
    intro E k
    unfold Ensemble.avgOutcome
    have : ∀ i, E.weights i * ((dev e z hz hX) (E.states i)).val k
        = (E.weights i + (if (e k).2 then 1 else -1) * (E.weights i * z (E.states i) (e k).1))
          / (2 * M) := by
      intro i; simp only [dev]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_div, Finset.sum_add_distrib,
      E.weights_sum, ← Finset.mul_sum]
  have htv : tvDist (E₁.avgOutcome (dev e z hz hX)) (E₂.avgOutcome (dev e z hz hX))
      = (1 / (2 * M)) * ∑ x, |Z E₁ x - Z E₂ x| := by
    unfold tvDist
    have h1 : ∀ k, |E₁.avgOutcome (dev e z hz hX) k - E₂.avgOutcome (dev e z hz hX) k|
        = |Z E₁ (e k).1 - Z E₂ (e k).1| / (2 * M) := by
      intro k
      rw [havg, havg, ← sub_div, abs_div, abs_of_pos (show 0 < 2 * M by positivity)]
      congr 1
      split_ifs
      · congr 1; ring
      · rw [← abs_neg]; congr 1; ring
    rw [Finset.sum_congr rfl fun k _ => h1 k,
      Equiv.sum_comp e (fun o : X × Bool => |Z E₁ o.1 - Z E₂ o.1| / (2 * M)),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  let g : X → ℝ := fun x => if 0 ≤ Z E₁ x - Z E₂ x then 1 else -1
  have hg : ∀ x, |g x| ≤ 1 := by
    intro x; dsimp [g]; split_ifs <;> norm_num
  have hg2 : ∀ x, |Z E₁ x - Z E₂ x| = g x * (Z E₁ x - Z E₂ x) := by
    intro x; dsimp [g]; split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · rw [abs_of_neg (not_le.mp h0)]; ring
  obtain ⟨A, hA⟩ := H g hg
  have hE' : ∀ E : Ensemble d, |∑ x, g x * Z E x - lin A E.densityMatrix| ≤ B := by
    intro E
    have h1 : ∑ x, g x * Z E x = ∑ i, E.weights i * ∑ x, g x * z (E.states i) x := by
      simp only [Z, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
    have h2 : lin A E.densityMatrix = ∑ i, E.weights i * lin A (pureProj (E.states i).val) :=
      lin_sum_right _ _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h3 : ∑ i, E.weights i * B = B := by rw [← Finset.sum_mul, E.weights_sum, one_mul]
    rw [← h3]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (E.weights_nonneg i)]
    exact mul_le_mul_of_nonneg_left (hA _) (E.weights_nonneg i)
  have h5 : ∑ x, |Z E₁ x - Z E₂ x| ≤ 2 * B := by
    rw [Finset.sum_congr rfl fun x _ => hg2 x]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h6 := abs_le.mp (hE' E₁)
    have h7 := abs_le.mp (hE' E₂)
    rw [hE] at h6
    linarith [h6.1, h6.2, h7.1, h7.2]
  rw [htv]
  calc (1 / (2 * M)) * ∑ x, |Z E₁ x - Z E₂ x| ≤ (1 / (2 * M)) * (2 * B) := by gcongr
    _ = B / M := by field_simp

lemma tv_bdd (f : UnitVec d → ProbSimplex m) (L : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    BddAbove {t : ℝ | ∃ ψ : UnitVec d, t = tvDist (f ψ).val (fun x => hermExpect (L x) ψ)} := by
  refine ⟨(1 / 2 : ℝ) * ∑ x, (1 + ∑ i, ∑ j, ‖L x i j‖), ?_⟩
  rintro t ⟨ψ, rfl⟩
  unfold tvDist
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg ((f ψ).2.1 x)]
    have := Finset.single_le_sum (f := (f ψ).val) (fun x _ => (f ψ).2.1 x) (Finset.mem_univ x)
    rwa [(f ψ).2.2] at this
  · beta_reduce
    rw [hermExpect_eq]
    exact lin_bound _ _

lemma dev_nonlin {X T : Type*} [Fintype X] [Fintype T] [Nonempty T] (e : Fin m ≃ X × Bool)
    (z : UnitVec d → X → ℝ)
    (hz : ∀ ψ x, |z ψ x| ≤ 1) (hX : 0 < (Fintype.card X : ℝ))
    (v : T → UnitVec d) (s s' : T → X → ℝ) (hs' : ∀ t x, |s' t x| ≤ 1)
    (hzv : ∀ t x, z (v t) x = s t x / 2)
    (h0 : ∀ x, ∑ t, (s' t x : ℂ) • pureProj (v t).val = 0)
    (h4 : ∀ t, (Fintype.card X : ℝ) / 4 ≤ ∑ x, s' t x * s t x) :
    1 / 16 ≤ nonlinearity (dev e z hz hX) := by
  set M : ℝ := (Fintype.card X : ℝ) with hM
  set f := dev e z hz hX with hf
  refine le_csInf ⟨_, fun _ => 0, fun _ => Matrix.isHermitian_zero, rfl⟩ ?_
  rintro δ ⟨L, -, rfl⟩
  set δ := sSup {t : ℝ | ∃ ψ : UnitVec d, t = tvDist (f ψ).val (fun x => hermExpect (L x) ψ)}
    with hδ
  have hle : ∀ t, tvDist (f (v t)).val (fun x => hermExpect (L x) (v t)) ≤ δ :=
    fun t => le_csSup (tv_bdd f L) ⟨v t, rfl⟩
  let a : X → Matrix (Fin d) (Fin d) ℂ → ℝ :=
    fun x ρ => lin (L (e.symm (x, true))) ρ - lin (L (e.symm (x, false))) ρ
  have h1 : ∀ t, (1 / 2 : ℝ) * ∑ x, s' t x * (s t x / (2 * M) - a x (pureProj (v t).val))
      ≤ δ := by
    intro t
    refine le_trans ?_ (hle t)
    unfold tvDist
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [Fintype.sum_bool, hermExpect_eq]
    have e1 : (f (v t)).val (e.symm (x, true)) = (1 + s t x / 2) / (2 * M) := by
      simp [hf, dev, hzv, hM]
    have e2 : (f (v t)).val (e.symm (x, false)) = (1 - s t x / 2) / (2 * M) := by
      simp [hf, dev, hzv, hM, sub_eq_add_neg]
    rw [e1, e2]
    set l1 := lin (L (e.symm (x, true))) (pureProj (v t).val)
    set l2 := lin (L (e.symm (x, false))) (pureProj (v t).val)
    have e3 : s t x / (2 * M) - a x (pureProj (v t).val)
        = ((1 + s t x / 2) / (2 * M) - l1) - ((1 - s t x / 2) / (2 * M) - l2) := by
      simp only [a]; ring
    rw [e3]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hs' t x)).trans ?_
    exact abs_sub _ _
  have h2 : ∑ t, ∑ x, s' t x * a x (pureProj (v t).val) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [a, mul_sub, Finset.sum_sub_distrib]
    rw [← lin_sum_right, ← lin_sum_right, h0 x, lin_zero, lin_zero, sub_zero]
  have h3 : ∑ t : T, (1 / 16 : ℝ) ≤ ∑ t : T, δ := by
    calc ∑ t : T, (1 / 16 : ℝ)
        ≤ ∑ t, (1 / 2 : ℝ) * ((1 / (2 * M)) * ∑ x, s' t x * s t x) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have := mul_le_mul_of_nonneg_left (h4 t) (show 0 ≤ 1 / (2 * M) by positivity)
          have e5 : 1 / (2 * M) * (M / 4) = 1 / 8 := by field_simp; norm_num
          linarith
      _ = ∑ t, (1 / 2 : ℝ) * ∑ x, s' t x * (s t x / (2 * M) - a x (pureProj (v t).val)) := by
          have e6 : ∑ t, ∑ x, s' t x * (s t x / (2 * M) - a x (pureProj (v t).val))
              = ∑ t, ∑ x, s' t x * (s t x / (2 * M)) := by
            simp only [mul_sub, Finset.sum_sub_distrib]
            rw [h2, sub_zero]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, e6, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ t : T, δ := Finset.sum_le_sum fun t _ => h1 t
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  exact le_of_mul_le_mul_left h3 (by exact_mod_cast Fintype.card_pos)

/-- Overlap of two vectors, as an inner product. -/
def E (ψ : Fin d → ℂ) : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 ψ

lemma E_norm (ψ : UnitVec d) : ‖E ψ.val‖ = 1 := by
  have h := ψ.2
  simp only [Complex.normSq_eq_norm_sq] at h
  rw [EuclideanSpace.norm_eq]
  simp only [E]
  rw [h, Real.sqrt_one]

lemma E_inner (a b : Fin d → ℂ) : inner ℂ (E a) (E b) = ∑ i, conj (a i) * b i := by
  simp [E, PiLp.inner_apply, mul_comm]

lemma lin_pure (a b : Fin d → ℂ) : lin (pureProj a) (pureProj b) = ‖inner ℂ (E a) (E b)‖ ^ 2 := by
  have h : ∑ i, ∑ j, pureProj a i j * pureProj b j i
      = conj (inner ℂ (E a) (E b)) * inner ℂ (E a) (E b) := by
    rw [E_inner, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [pureProj]; ring
  unfold lin
  rw [h, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The abstract construction. -/
theorem core {X T : Type*} [Fintype X] [Fintype T] [Nonempty T] [DecidableEq T]
    (e : Fin m ≃ X × Bool) (hX : 0 < (Fintype.card X : ℝ)) (h R : ℕ) (hR : 1 ≤ R)
    (hh : h = 6 * R ^ 3) (v : T → UnitVec d) (s s' : T → X → ℝ)
    (hs : ∀ t x, |s t x| ≤ 1) (hs' : ∀ t x, |s' t x| ≤ 1)
    (hv : ∀ t t', t ≠ t' → ‖inner ℂ (E (v t).val) (E (v t').val)‖ ≤ 2 / h)
    (hc : ∀ t t', t ≠ t' → |∑ x, s t x * s t' x| ≤ (Fintype.card X : ℝ) / h)
    (h0 : ∀ x, ∑ t, (s' t x : ℂ) • pureProj (v t).val = 0)
    (h4 : ∀ t, (Fintype.card X : ℝ) / 4 ≤ ∑ x, s' t x * s t x) :
    ∃ f : UnitVec d → ProbSimplex m, signal f ≤ 2 / R ∧ 1 / 16 ≤ nonlinearity f := by
  classical
  set M : ℝ := (Fintype.card X : ℝ) with hM
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR3 : (1 : ℝ) ≤ (R : ℝ) ^ 3 := one_le_pow₀ hR'
  have hhr : (h : ℝ) = 6 * (R : ℝ) ^ 3 := by rw [hh]; push_cast; ring
  let p : T → UnitVec d → ℝ := fun t ψ => ‖inner ℂ (E (v t).val) (E ψ.val)‖ ^ 2
  have hp0 : ∀ t ψ, 0 ≤ p t ψ := fun t ψ => by positivity
  let big : UnitVec d → Finset T := fun ψ => Finset.univ.filter fun t => 1 / (R : ℝ) ^ 3 ≤ p t ψ
  have hbig : ∀ ψ, ∑ t ∈ big ψ, p t ψ ≤ 2 := by
    intro ψ
    exact card_big (fun t => E (v t).val) h R hR hh (fun t => E_norm _) hv (big ψ) (E ψ.val)
      (E_norm ψ) (fun t ht => (Finset.mem_filter.mp ht).2)
  let z : UnitVec d → X → ℝ := fun ψ x => (∑ t ∈ big ψ, p t ψ * s t x) / 2
  have hz : ∀ ψ x, |z ψ x| ≤ 1 := by
    intro ψ x
    have h1 : |∑ t ∈ big ψ, p t ψ * s t x| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hbig ψ))
      refine Finset.sum_le_sum fun t _ => ?_
      rw [abs_mul, abs_of_nonneg (hp0 t ψ)]
      exact mul_le_of_le_one_right (hp0 t ψ) (hs t x)
    simp only [z]
    rw [abs_div, abs_two]
    linarith
  have hzv : ∀ t x, z (v t) x = s t x / 2 := by
    intro t x
    have h1 : big (v t) = {t} := by
      ext t'
      simp only [big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h2
        by_contra hne
        have h3 := hv t' t hne
        have h5 : p t' (v t) ≤ (2 / h) ^ 2 := by
          simp only [p]; gcongr
        have h6 : (2 / (h : ℝ)) ^ 2 < 1 / (R : ℝ) ^ 3 := by
          rw [hhr, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      · rintro rfl
        have : p t' (v t') = 1 := by
          simp only [p]
          rw [inner_self_eq_norm_sq_to_K, E_norm]; simp
        rw [this, div_le_one (by positivity)]
        exact hR3
    have h2 : p t (v t) = 1 := by
      simp only [p]
      rw [inner_self_eq_norm_sq_to_K, E_norm]; simp
    simp only [z]
    rw [h1, Finset.sum_singleton, h2, one_mul]
  refine ⟨dev e z hz hX, ?_, dev_nonlin e z hz hX v s s' hs' hzv h0 h4⟩
  have key := dev_signal e z hz hX (2 * M / R) (by positivity) (by
    intro g hg
    let G : T → ℝ := fun t => ∑ x, g x * s t x
    let S : Finset T := Finset.univ.filter fun t => M / R ≤ |G t|
    have hS := card_corr s h R hR hh M hX hM hs hc g hg S
      (fun t ht => (Finset.mem_filter.mp ht).2)
    have hG : ∀ t, |G t| ≤ M := by
      intro t
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ x : X, |g x * s t x| ≤ ∑ _x : X, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => by
          rw [abs_mul]; exact mul_le_one₀ (hg x) (abs_nonneg _) (hs t x)
      simpa using this
    refine ⟨∑ t ∈ S, ((G t / 2 : ℝ) : ℂ) • pureProj (v t).val, fun ψ => ?_⟩
    have e1 : ∑ x, g x * z ψ x = (∑ t ∈ big ψ, G t * p t ψ) / 2 := by
      simp only [z, G, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by ring
    have e2 : lin (∑ t ∈ S, ((G t / 2 : ℝ) : ℂ) • pureProj (v t).val) (pureProj ψ.val)
        = (∑ t ∈ S, G t * p t ψ) / 2 := by
      rw [lin_sum_left, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [lin_pure]; simp only [p]; ring
    have e3 : ∑ t ∈ big ψ, G t * p t ψ - ∑ t ∈ S, G t * p t ψ
        = ∑ t ∈ big ψ \ S, G t * p t ψ - ∑ t ∈ S \ big ψ, G t * p t ψ := by
      rw [← Finset.sum_sdiff_sub_sum_sdiff]
    have b1 : |∑ t ∈ big ψ \ S, G t * p t ψ| ≤ 2 * M / R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ big ψ \ S, |G t * p t ψ| ≤ ∑ t ∈ big ψ \ S, M / R * p t ψ := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [abs_mul, abs_of_nonneg (hp0 t ψ)]
            refine mul_le_mul_of_nonneg_right ?_ (hp0 t ψ)
            have := (Finset.mem_sdiff.mp ht).2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this.le
        _ = M / R * ∑ t ∈ big ψ \ S, p t ψ := by rw [Finset.mul_sum]
        _ ≤ M / R * 2 := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (hbig ψ)) (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun t _ _ => hp0 t ψ
        _ = 2 * M / R := by ring
    have b2 : |∑ t ∈ S \ big ψ, G t * p t ψ| ≤ 2 * M / R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ S \ big ψ, |G t * p t ψ| ≤ ∑ _t ∈ S \ big ψ, M * (1 / (R : ℝ) ^ 3) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [abs_mul, abs_of_nonneg (hp0 t ψ)]
            have := (Finset.mem_sdiff.mp ht).2
            simp only [big, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact mul_le_mul (hG t) this.le (hp0 t ψ) hX.le
        _ = ((S \ big ψ).card : ℝ) * (M * (1 / (R : ℝ) ^ 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (R : ℝ) ^ 2) * (M * (1 / (R : ℝ) ^ 3)) := by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ hS) (by positivity)
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        _ = 2 * M / R := by field_simp
    rw [e1, e2, ← sub_div, e3, abs_div, abs_two]
    have := abs_sub (∑ t ∈ big ψ \ S, G t * p t ψ) (∑ t ∈ S \ big ψ, G t * p t ψ)
    linarith)
  refine key.trans (le_of_eq ?_)
  rw [← hM]
  field_simp

end OMA.HidingAux

namespace OMA.HidingAux

open scoped BigOperators ComplexConjugate
open OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089

section family

variable {p h : ℕ} [Fact p.Prime]

/-- Value at `z` of the quadratic polynomial with coefficients `t`. -/
def P (t : ZMod p × ZMod p × ZMod p) (z : ZMod p) : ZMod p := t.1 + t.2.1 * z + t.2.2 * z ^ 2

lemma agree_card (g : Fin h → ZMod p) (hg : Function.Injective g)
    (t t' : ZMod p × ZMod p × ZMod p) (htt : t ≠ t') :
    (Finset.univ.filter fun u => P t (g u) = P t' (g u)).card ≤ 2 := by
  by_contra hc
  obtain ⟨x, y, w, hx, hy, hw, hxy, hxw, hyw⟩ := Finset.two_lt_card_iff.mp (not_le.mp hc)
  replace hx := (Finset.mem_filter.mp hx).2
  replace hy := (Finset.mem_filter.mp hy).2
  replace hw := (Finset.mem_filter.mp hw).2
  simp only [P] at hx hy hw
  have d1 : g x - g y ≠ 0 := sub_ne_zero.mpr (hg.ne hxy)
  have d2 : g x - g w ≠ 0 := sub_ne_zero.mpr (hg.ne hxw)
  have d3 : g y - g w ≠ 0 := sub_ne_zero.mpr (hg.ne hyw)
  have e1 : (t.2.1 - t'.2.1) + (t.2.2 - t'.2.2) * (g x + g y) = 0 := by
    apply mul_left_cancel₀ d1
    linear_combination hx - hy
  have e2 : (t.2.1 - t'.2.1) + (t.2.2 - t'.2.2) * (g x + g w) = 0 := by
    apply mul_left_cancel₀ d2
    linear_combination hx - hw
  have e3 : t.2.2 - t'.2.2 = 0 := by
    apply mul_left_cancel₀ d3
    linear_combination e1 - e2
  have e4 : t.2.1 - t'.2.1 = 0 := by rw [e3] at e1; simpa using e1
  have e5 : t.1 - t'.1 = 0 := by linear_combination hx - g x * e4 - g x ^ 2 * e3
  exact htt (Prod.ext (sub_eq_zero.mp e5) (Prod.ext (sub_eq_zero.mp e4) (sub_eq_zero.mp e3)))

/-- Indicator of the graph of a polynomial, normalised. -/
noncomputable def vec {d : ℕ} (e1 : Fin d ≃ Fin h × ZMod p) (g : Fin h → ZMod p)
    (t : ZMod p × ZMod p × ZMod p) (i : Fin d) : ℝ :=
  if P t (g (e1 i).1) = (e1 i).2 then 1 / Real.sqrt h else 0

lemma vec_sum {d : ℕ} (e1 : Fin d ≃ Fin h × ZMod p) (g : Fin h → ZMod p)
    (t t' : ZMod p × ZMod p × ZMod p) :
    ∑ i, vec e1 g t i * vec e1 g t' i
      = ((Finset.univ.filter fun u => P t (g u) = P t' (g u)).card : ℝ) / h := by
  unfold vec
  rw [Equiv.sum_comp e1 (fun o : Fin h × ZMod p =>
    (if P t (g o.1) = o.2 then 1 / Real.sqrt h else 0)
      * (if P t' (g o.1) = o.2 then 1 / Real.sqrt h else 0)), Fintype.sum_prod_type]
  have h1 : ∀ u : Fin h, ∑ y : ZMod p, (if P t (g u) = y then 1 / Real.sqrt h else 0)
      * (if P t' (g u) = y then 1 / Real.sqrt h else 0)
      = if P t (g u) = P t' (g u) then 1 / (h : ℝ) else 0 := by
    intro u
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_zero]
    by_cases hh : P t (g u) = P t' (g u)
    · rw [if_pos hh, if_pos hh, div_mul_div_comm, one_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg h)]
    · rw [if_neg hh, if_neg hh]
  rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The unit vectors of the family. -/
noncomputable def vst {d : ℕ} (hh : 0 < h) (e1 : Fin d ≃ Fin h × ZMod p) (g : Fin h → ZMod p)
    (t : ZMod p × ZMod p × ZMod p) : UnitVec d :=
  ⟨fun i => (vec e1 g t i : ℂ), by
    have h1 := vec_sum e1 g t t
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    rw [div_self (by exact_mod_cast hh.ne')] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => Complex.normSq_ofReal _⟩

lemma vst_inner {d : ℕ} (hh : 0 < h) (e1 : Fin d ≃ Fin h × ZMod p) (g : Fin h → ZMod p)
    (hg : Function.Injective g) (t t' : ZMod p × ZMod p × ZMod p) (htt : t ≠ t') :
    ‖inner ℂ (E (vst hh e1 g t).val) (E (vst hh e1 g t').val)‖ ≤ 2 / h := by
  have h1 : inner ℂ (E (vst hh e1 g t).val) (E (vst hh e1 g t').val)
      = ((∑ i, vec e1 g t i * vec e1 g t' i : ℝ) : ℂ) := by
    rw [E_inner]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [vst]
  rw [h1, Complex.norm_real, vec_sum, Real.norm_of_nonneg (by positivity)]
  have := agree_card g hg t t' htt
  gcongr
  exact_mod_cast this

/-- The character used for the outcomes. -/
noncomputable def chi (a : ZMod p) : ℂ := ZMod.stdAddChar a

lemma chi_add (a b : ZMod p) : chi (a + b) = chi a * chi b := AddChar.map_add_eq_mul _ _ _

lemma chi_norm (a : ZMod p) : ‖chi a‖ = 1 := by
  unfold chi; rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma chi_mul_conj (a b : ZMod p) : chi a * conj (chi b) = chi (a - b) := by
  have h1 : chi a = chi (a - b) * chi b := by rw [← chi_add, sub_add_cancel]
  rw [h1, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, chi_norm]
  simp

lemma chi_sum (b : ZMod p) : ∑ y : ZMod p, chi (y * b) = if b = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at this
  unfold chi
  rw [this]
  split_ifs <;> simp

/-- Signs (in `[-1,1]`) attached to a polynomial. -/
noncomputable def sg (g : Fin h → ZMod p) (t : ZMod p × ZMod p × ZMod p)
    (o : Fin h × ZMod p × Bool) : ℝ :=
  if o.2.2 then (chi (o.2.1 * P t (g o.1))).re else (chi (o.2.1 * P t (g o.1))).im

/-- The same without the constant frequency. -/
noncomputable def sg' (g : Fin h → ZMod p) (t : ZMod p × ZMod p × ZMod p)
    (o : Fin h × ZMod p × Bool) : ℝ := if o.2.1 = 0 then 0 else sg g t o

lemma sg_le (g : Fin h → ZMod p) (t : ZMod p × ZMod p × ZMod p) (o : Fin h × ZMod p × Bool) :
    |sg g t o| ≤ 1 := by
  unfold sg
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (chi_norm _).le
  · exact (Complex.abs_im_le_norm _).trans (chi_norm _).le

lemma sg'_le (g : Fin h → ZMod p) (t : ZMod p × ZMod p × ZMod p) (o : Fin h × ZMod p × Bool) :
    |sg' g t o| ≤ 1 := by
  unfold sg'
  split_ifs
  · simp
  · exact sg_le _ _ _

lemma sg_pair (g : Fin h → ZMod p) (t t' : ZMod p × ZMod p × ZMod p) (x : Fin h) (y : ZMod p) :
    ∑ b : Bool, sg g t (x, y, b) * sg g t' (x, y, b)
      = (chi (y * (P t (g x) - P t' (g x)))).re := by
  rw [mul_sub, ← chi_mul_conj, Fintype.sum_bool]
  simp [sg, Complex.mul_re]

lemma sg_corr (g : Fin h → ZMod p) (hg : Function.Injective g)
    (t t' : ZMod p × ZMod p × ZMod p) (htt : t ≠ t') :
    |∑ o, sg g t o * sg g t' o| ≤ 2 * p := by
  have h1 : ∑ o, sg g t o * sg g t' o
      = ((Finset.univ.filter fun u => P t (g u) = P t' (g u)).card : ℝ) * p := by
    have h2 : ∀ x : Fin h, ∑ o : ZMod p × Bool, sg g t (x, o) * sg g t' (x, o)
        = if P t (g x) = P t' (g x) then (p : ℝ) else 0 := by
      intro x
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun y _ => sg_pair g t t' x y,
        ← Complex.re_sum, chi_sum]
      by_cases hx : P t (g x) = P t' (g x)
      · rw [if_pos (sub_eq_zero.mpr hx), if_pos hx]; simp
      · rw [if_neg (sub_ne_zero.mpr hx), if_neg hx]; simp
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => h2 x, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  rw [h1, abs_of_nonneg (by positivity)]
  have := agree_card g hg t t' htt
  gcongr
  exact_mod_cast this

lemma sg_self (g : Fin h → ZMod p) (t : ZMod p × ZMod p × ZMod p) :
    ∑ o, sg' g t o * sg g t o = h * ((p : ℝ) - 1) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : Fin h, ∑ o : ZMod p × Bool, sg' g t (x, o) * sg g t (x, o) = (p : ℝ) - 1 := by
    intro x
    rw [Fintype.sum_prod_type]
    have h2 : ∀ y : ZMod p, ∑ b : Bool, sg' g t (x, y, b) * sg g t (x, y, b)
        = 1 - if y = 0 then 1 else 0 := by
      intro y
      by_cases hy : y = 0
      · simp [sg', hy]
      · have : ∑ b : Bool, sg' g t (x, y, b) * sg g t (x, y, b)
            = ∑ b : Bool, sg g t (x, y, b) * sg g t (x, y, b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [sg', hy]
        rw [this, sg_pair, sub_self, mul_zero, if_neg hy]
        simp [chi]
    rw [Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_sub_distrib]
    simp [ZMod.card]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin]

lemma chi_ne (a : ZMod p) (ha : a ≠ 0) : chi a ≠ 1 := by
  intro h1
  apply ha
  apply ZMod.injective_stdAddChar (N := p)
  rw [AddChar.map_zero_eq_one]
  exact h1

/-- Two evaluations say nothing about a third one. -/
lemma chi_balance (a b w y : ZMod p) (hwa : w ≠ a) (hwb : w ≠ b) (hy : y ≠ 0)
    (I : ZMod p → ZMod p → ℂ) :
    ∑ t : ZMod p × ZMod p × ZMod p, chi (y * P t w) * I (P t a) (P t b) = 0 := by
  set k : ZMod p := (w - a) * (w - b) with hk
  have hk0 : k ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hwa) (sub_ne_zero.mpr hwb)
  let τ : ZMod p × ZMod p × ZMod p := (a * b, -(a + b), 1)
  have hP : ∀ t z, P (t + τ) z = P t z + (z - a) * (z - b) := by
    intro t z; simp only [P, τ, Prod.fst_add, Prod.snd_add]; ring
  set S := ∑ t : ZMod p × ZMod p × ZMod p, chi (y * P t w) * I (P t a) (P t b) with hS
  have h1 : S = chi (y * k) * S := by
    conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.addRight τ)]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addRight, hP, sub_self, zero_mul, mul_zero, add_zero, mul_add, chi_add, hk]
    ring
  have h2 : (1 - chi (y * k)) * S = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3).symm (chi_ne _ (mul_ne_zero hy hk0))
  · exact h3

lemma vst_balance {d : ℕ} (hh : 0 < h) (e1 : Fin d ≃ Fin h × ZMod p) (g g' : Fin h → ZMod p)
    (hgg : ∀ u x, g' x ≠ g u) (o : Fin h × ZMod p × Bool) :
    ∑ t, (sg' g' t o : ℂ) • pureProj (vst hh e1 g t).val = 0 := by
  obtain ⟨x, y, b⟩ := o
  by_cases hy : y = 0
  · simp [sg', hy]
  ext i j
  have h1 := chi_balance (g (e1 i).1) (g (e1 j).1) (g' x) y (hgg _ _) (hgg _ _) hy
    (fun α β => (((if α = (e1 i).2 then 1 / Real.sqrt h else 0)
      * (if β = (e1 j).2 then 1 / Real.sqrt h else 0) : ℝ) : ℂ))
  have h2 : ∑ t, chi (y * P t (g' x)) * ((vec e1 g t i * vec e1 g t j : ℝ) : ℂ) = 0 := h1
  have h3 : ∑ t, sg' g' t (x, y, b) * (vec e1 g t i * vec e1 g t j) = 0 := by
    cases b
    · have := congrArg Complex.im h2
      rw [Complex.im_sum] at this
      simpa [sg', hy, sg] using this
    · have := congrArg Complex.re h2
      rw [Complex.re_sum] at this
      simpa [sg', hy, sg] using this
  rw [Matrix.sum_apply]
  have h4 : ∀ t, ((sg' g' t (x, y, b) : ℂ) • pureProj (vst hh e1 g t).val) i j
      = ((sg' g' t (x, y, b) * (vec e1 g t i * vec e1 g t j) : ℝ) : ℂ) := by
    intro t
    simp [pureProj, vst]
  rw [Finset.sum_congr rfl fun t _ => h4 t, ← Complex.ofReal_sum, h3]
  simp

end family

/-- A device of polynomial size with constant nonlinearity and signal at most `2 / R`. -/
theorem family_device (R h p : ℕ) (hp : p.Prime) (hR : 1 ≤ R) (hh : h = 6 * R ^ 3)
    (hpp : 2 * h < p) : ∃ f : UnitVec (h * p) → ProbSimplex (2 * (2 * h * p)),
      signal f ≤ 2 / R ∧ 1 / 16 ≤ nonlinearity f := by
  have : Fact p.Prime := ⟨hp⟩
  have hR3 : 0 < R ^ 3 := by positivity
  have hpos : 0 < h := by omega
  let e1 : Fin (h * p) ≃ Fin h × ZMod p := Fintype.equivOfCardEq (by simp [ZMod.card])
  have hcard : Fintype.card (Fin h × ZMod p × Bool) = 2 * h * p := by
    simp [ZMod.card]; ring
  let e2 : Fin (2 * (2 * h * p)) ≃ (Fin h × ZMod p × Bool) × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, hcard]; simp; ring)
  let g : Fin h → ZMod p := fun u => ((u : ℕ) : ZMod p)
  let g' : Fin h → ZMod p := fun x => ((h + (x : ℕ) : ℕ) : ZMod p)
  have hcast : ∀ a b : ℕ, a < p → b < p → (a : ZMod p) = (b : ZMod p) → a = b := by
    intro a b ha hb hab
    have := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  have hg : Function.Injective g := by
    intro a b hab
    exact Fin.ext (hcast _ _ (by omega) (by omega) hab)
  have hg' : Function.Injective g' := by
    intro a b hab
    have := hcast (h + a) (h + b) (by omega) (by omega) hab
    exact Fin.ext (by omega)
  have hgg : ∀ u x, g' x ≠ g u := by
    intro u x hab
    have := hcast (h + x) u (by omega) (by omega) hab
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hpos
  have hcr : (Fintype.card (Fin h × ZMod p × Bool) : ℝ) = 2 * h * p := by
    rw [hcard]; push_cast; ring
  refine core e2 (by rw [hcr]; positivity) h R hR hh (vst hpos e1 g) (sg g') (sg' g')
    (sg_le g') (sg'_le g') (vst_inner hpos e1 g hg) ?_ (vst_balance hpos e1 g g' hgg) ?_
  · intro t t' htt
    refine (sg_corr g' hg' t t' htt).trans (le_of_eq ?_)
    rw [hcr]; field_simp
  · intro t
    rw [sg_self, hcr]
    nlinarith

/-- Power lower bound for the hiding constant. -/
theorem hiding_power (R : ℕ) (hR : 1 ≤ R) : ∃ n : ℕ, R ≤ n ∧ 2 ≤ n ∧ n ≤ 288 * R ^ 6 ∧
    (R : ℝ) / 32 ≤ hidingConstant n := by
  have hR3 : R ≤ R ^ 3 := Nat.le_self_pow (by norm_num) R
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (6 * R ^ 3)) (by omega)
  set h := 6 * R ^ 3 with hh
  obtain ⟨f, hf1, hf2⟩ := family_device R h p hp hR hh hp1
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hpos : 0 < h := by omega
  have hhp : h ≤ h * p := Nat.le_mul_of_pos_right _ hp.pos
  have hn : 2 * h * p = 2 * (h * p) := by ring
  refine ⟨2 * h * p, by omega, by omega, ?_, ?_⟩
  · calc 2 * h * p ≤ 2 * h * (2 * (2 * h)) := Nat.mul_le_mul_left _ hp2
      _ = 288 * R ^ 6 := by rw [hh]; ring
  · obtain ⟨B, hB0, hB⟩ := exists_bound (h * p)
    have hs : 0 < signal f := by
      rcases (signal_nonneg f).eq_or_lt with h0 | h0
      · have := hB _ f
        rw [← h0, mul_zero] at this
        linarith
      · exact h0
    refine le_trans ?_ (le_csSup (hiding_bdd (2 * h * p))
      ⟨h * p, 2 * (2 * h * p), by omega, by omega, by omega, le_rfl, f, hs, rfl⟩)
    rw [le_div_iff₀ hs]
    calc (R : ℝ) / 32 * signal f ≤ (R : ℝ) / 32 * (2 / R) := by gcongr
      _ = 1 / 16 := by field_simp; norm_num
      _ ≤ nonlinearity f := hf2

end OMA.HidingAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_how_well_can_a_many_outcome_quantum_device_hide_its_nonlinea_p_0089.main) := by
  rintro ⟨K, hK⟩
  obtain ⟨S, hS⟩ := exists_nat_gt (max 1 (768 * |K|))
  have hS1 : (1 : ℝ) < S := (le_max_left _ _).trans_lt hS
  have hS2 : 768 * |K| < S := (le_max_right _ _).trans_lt hS
  have hS1' : 1 ≤ S := by exact_mod_cast hS1.le
  obtain ⟨n, -, hn2, hn, hC⟩ := OMA.HidingAux.hiding_power (S ^ 2) (Nat.one_le_pow _ _ hS1')
  have h1 := hC.trans (hK n hn2)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hle : (n : ℝ) ≤ (2 * S) ^ 12 := by
    have h2 : n ≤ (2 * S) ^ 12 := by
      calc n ≤ 288 * (S ^ 2) ^ 6 := hn
        _ ≤ 4096 * (S ^ 2) ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (2 * S) ^ 12 := by ring
    exact_mod_cast h2
  have hlog : Real.log n ≤ 24 * S := by
    calc Real.log n ≤ Real.log ((2 * S) ^ 12) := Real.log_le_log hn0 hle
      _ = 12 * Real.log (2 * S) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * (2 * S) := by
          have := Real.log_le_self (show (0 : ℝ) ≤ 2 * S by positivity)
          linarith
      _ = 24 * S := by ring
  have h3 : K * Real.log n ≤ |K| * (24 * S) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) hlog0).trans
      (mul_le_mul_of_nonneg_left hlog (abs_nonneg K))
  push_cast at h1
  nlinarith [h1.trans h3]
