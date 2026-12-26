import OMAStatements.S_no_influential_coalitions_of_size_n_10_p_0103

/-!
Disproof of `no-influential-coalitions-of-size-n-10-p-0103` via entropy and hypercontractivity (see https://arxiv.org/abs/1409.3033).
-/


open scoped BigOperators
open Finset

namespace Coalitions

/-- Sign representation of a Boolean value in `{-1, 1}`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> simp [sign]

@[simp] lemma abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

/-- Product Bernoulli(`h`) weight on subsets `M : Finset (Fin n)`. -/
def setWeight {n : ℕ} (h : ℝ) (M : Finset (Fin n)) : ℝ :=
  h ^ M.card * (1 - h) ^ (n - M.card)

lemma setWeight_nonneg {n : ℕ} {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (M : Finset (Fin n)) :
    0 ≤ setWeight h M := by
  unfold setWeight
  positivity

/-- Uniform expectation on `{0,1}^n`. -/
noncomputable def Emu {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, g x) / (2 : ℝ) ^ n

/-- Replace coordinates of `x` in `M` by those of `z`. -/
def patch {n : ℕ} (M : Finset (Fin n)) (x z : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ M then z i else x i

/-- Conditional expectation of `g` given `M` and `x|_{Mᶜ}`. -/
noncomputable def KM {n : ℕ} (M : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (∑ z : Fin n → Bool, g (patch M x z)) / (2 : ℝ) ^ n

lemma sum_setWeight {n : ℕ} (h : ℝ) :
    ∑ M : Finset (Fin n), setWeight h M = 1 := by
  have h1 : ∑ M : Finset (Fin n), setWeight h M =
      ∑ M ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ _i ∈ M, h) * (∏ _i ∈ (Finset.univ : Finset (Fin n)) \ M, (1 - h)) := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp [setWeight, Finset.prod_const, Finset.card_sdiff, Finset.card_univ]
  rw [h1, ← Finset.prod_add]
  simp

lemma Emu_const {n : ℕ} (c : ℝ) : Emu (n := n) (fun _ => c) = c := by
  unfold Emu
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

lemma Emu_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    Emu (fun x => f x + g x) = Emu f + Emu g := by
  unfold Emu
  rw [Finset.sum_add_distrib, add_div]

lemma Emu_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    Emu (fun x => f x - g x) = Emu f - Emu g := by
  unfold Emu
  rw [Finset.sum_sub_distrib, sub_div]

lemma Emu_mul_const {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    Emu (fun x => c * f x) = c * Emu f := by
  unfold Emu
  rw [← Finset.mul_sum, mul_div_assoc]

lemma Emu_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ Emu f := by
  unfold Emu
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (by positivity)

lemma Emu_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    Emu f ≤ Emu g := by
  unfold Emu
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hfg x) (by positivity)

lemma patch_eq_of_eq_outside {n : ℕ} {M : Finset (Fin n)} {x y z : Fin n → Bool}
    (hxy : ∀ i, i ∉ M → x i = y i) : patch M x z = patch M y z := by
  funext i
  simp only [patch]
  split_ifs with hi
  · rfl
  · exact hxy i hi

lemma KM_eq_of_eq_outside {n : ℕ} {M : Finset (Fin n)} {g : (Fin n → Bool) → ℝ}
    {x y : Fin n → Bool} (hxy : ∀ i, i ∉ M → x i = y i) :
    KM M g x = KM M g y := by
  unfold KM
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [patch_eq_of_eq_outside hxy]

lemma KM_abs_le {n : ℕ} (M : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    |KM M g x| ≤ KM M (fun y => |g y|) x := by
  unfold KM
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma patch_swap_bijective {n : ℕ} (M : Finset (Fin n)) :
    Function.Bijective (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      (patch M p.1 p.2, patch M p.2 p.1)) := by
  refine Function.Involutive.bijective ?_
  intro ⟨x, z⟩
  ext i <;> simp only [patch] <;> split_ifs <;> rfl

lemma Emu_mul_invariant {n : ℕ} (M : Finset (Fin n)) (f h : (Fin n → Bool) → ℝ)
    (hh : ∀ x y, (∀ i, i ∉ M → x i = y i) → h x = h y) :
    Emu (fun x => KM M f x * h x) = Emu (fun x => f x * h x) := by
  unfold Emu KM
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, div_div]
  have hsum : ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, f (patch M x z) * h x =
      (2 : ℝ) ^ n * ∑ x : Fin n → Bool, f x * h x := by
    have hbij : ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, f (patch M x z) * h x =
        ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, f x * h x := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_bijective
        (fun p : (Fin n → Bool) × (Fin n → Bool) => (patch M p.1 p.2, patch M p.2 p.1))
        (patch_swap_bijective M) _ _ ?_
      intro ⟨x, z⟩
      have hheq : h (patch M x z) = h x := hh _ _ (fun i hi => by simp [patch, hi])
      simp [hheq]
    rw [hbij]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [hsum]
  field_simp [h2]

lemma Emu_KM_mul {n : ℕ} (M : Finset (Fin n)) (f g : (Fin n → Bool) → ℝ) :
    Emu (fun x => KM M f x * KM M g x) = Emu (fun x => f x * KM M g x) :=
  Emu_mul_invariant M f (KM M g) (fun _ _ hxy => KM_eq_of_eq_outside hxy)

lemma Emu_KM_sq {n : ℕ} (M : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) :
    Emu (fun x => (KM M g x) ^ 2) = Emu (fun x => g x * KM M g x) := by
  simpa [sq] using Emu_KM_mul M g g

lemma Emu_KM {n : ℕ} (M : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) :
    Emu (KM M g) = Emu g := by
  simpa using Emu_mul_invariant M g (fun _ => 1) (fun _ _ _ => rfl)

/-- Weighted L^p triangle inequality (Minkowski) for two nonnegative functions, `p ≥ 1`. -/
lemma weighted_minkowski_two {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, w i * (a i + b i) ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, w i * a i ^ p) ^ (1 / p) + (∑ i ∈ s, w i * b i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set A := (∑ i ∈ s, w i * a i ^ p) ^ (1 / p) with hA_def
  set B := (∑ i ∈ s, w i * b i ^ p) ^ (1 / p) with hB_def
  have hA0 : 0 ≤ A := Real.rpow_nonneg (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) (Real.rpow_nonneg (ha i hi) p)) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) (Real.rpow_nonneg (hb i hi) p)) _
  have hAp : A ^ p = ∑ i ∈ s, w i * a i ^ p := by
    rw [hA_def, ← Real.rpow_mul (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (Real.rpow_nonneg (ha i hi) p))]
    simp [ne_of_gt hp0]
  have hBp : B ^ p = ∑ i ∈ s, w i * b i ^ p := by
    rw [hB_def, ← Real.rpow_mul (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (Real.rpow_nonneg (hb i hi) p))]
    simp [ne_of_gt hp0]
  by_cases hA_eq : A = 0
  · have ha0 : ∀ i ∈ s, w i * a i ^ p = 0 := by
      have hsum0 : ∑ i ∈ s, w i * a i ^ p = 0 := by rw [← hAp, hA_eq, Real.zero_rpow (ne_of_gt hp0)]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (hw i hi) (Real.rpow_nonneg (ha i hi) p)).mp hsum0
    have hEq : ∑ i ∈ s, w i * (a i + b i) ^ p = ∑ i ∈ s, w i * b i ^ p := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases mul_eq_zero.mp (ha0 i hi) with hwi | hai
      · simp [hwi]
      · have hai0 : a i = 0 := by
          by_contra hne
          have hpos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hne)
          exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hai
        simp [hai0]
    rw [hEq, hA_eq, zero_add]
  · by_cases hB_eq : B = 0
    · have hb0 : ∀ i ∈ s, w i * b i ^ p = 0 := by
        have hsum0 : ∑ i ∈ s, w i * b i ^ p = 0 := by rw [← hBp, hB_eq, Real.zero_rpow (ne_of_gt hp0)]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
          mul_nonneg (hw i hi) (Real.rpow_nonneg (hb i hi) p)).mp hsum0
      have hEq : ∑ i ∈ s, w i * (a i + b i) ^ p = ∑ i ∈ s, w i * a i ^ p := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases mul_eq_zero.mp (hb0 i hi) with hwi | hbi
        · simp [hwi]
        · have hbi0 : b i = 0 := by
            by_contra hne
            have hpos : 0 < b i := lt_of_le_of_ne (hb i hi) (Ne.symm hne)
            exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hbi
          simp [hbi0]
      rw [hEq, hB_eq, add_zero]
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_eq)
      have hABpos : 0 < A + B := add_pos hApos hBpos
      set lam := A / (A + B)
      set mu := B / (A + B)
      have hlam0 : 0 ≤ lam := div_nonneg hA0 (le_of_lt hABpos)
      have hmu0 : 0 ≤ mu := div_nonneg hB0 (le_of_lt hABpos)
      have hlm : lam + mu = 1 := by simp only [lam, mu]; field_simp [ne_of_gt hABpos]
      have hconv := convexOn_rpow hp
      have hterm : ∀ i ∈ s,
          w i * ((a i + b i) / (A + B)) ^ p ≤
            w i * (lam * (a i / A) ^ p + mu * (b i / B) ^ p) := by
        intro i hi
        refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
        have hcomb : (a i + b i) / (A + B) = lam * (a i / A) + mu * (b i / B) := by
          simp only [lam, mu]
          field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hABpos]
        rw [hcomb]
        exact hconv.2 (div_nonneg (ha i hi) (le_of_lt hApos))
          (div_nonneg (hb i hi) (le_of_lt hBpos)) hlam0 hmu0 hlm
      have hsum_le : ∑ i ∈ s, w i * ((a i + b i) / (A + B)) ^ p ≤ 1 := by
        calc ∑ i ∈ s, w i * ((a i + b i) / (A + B)) ^ p
            ≤ ∑ i ∈ s, w i * (lam * (a i / A) ^ p + mu * (b i / B) ^ p) :=
              Finset.sum_le_sum hterm
          _ = lam / A ^ p * (∑ i ∈ s, w i * a i ^ p) + mu / B ^ p * (∑ i ∈ s, w i * b i ^ p) := by
              have h1 : ∀ i ∈ s, w i * (lam * (a i / A) ^ p + mu * (b i / B) ^ p) =
                  lam / A ^ p * (w i * a i ^ p) + mu / B ^ p * (w i * b i ^ p) := by
                intro i hi
                rw [Real.div_rpow (ha i hi) (le_of_lt hApos),
                    Real.div_rpow (hb i hi) (le_of_lt hBpos)]
                ring
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = lam + mu := by
              rw [← hAp, ← hBp]
              have hAp0 : A ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hApos p)
              have hBp0 : B ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hBpos p)
              field_simp [hAp0, hBp0]
          _ = 1 := hlm
      have hsum_scaled : ∑ i ∈ s, w i * (a i + b i) ^ p ≤ (A + B) ^ p := by
        have hABp : 0 < (A + B) ^ p := Real.rpow_pos_of_pos hABpos p
        have hrew : ∑ i ∈ s, w i * ((a i + b i) / (A + B)) ^ p =
            (∑ i ∈ s, w i * (a i + b i) ^ p) / (A + B) ^ p := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Real.div_rpow (add_nonneg (ha i hi) (hb i hi)) (le_of_lt hABpos)]
          ring
        rw [hrew, div_le_one hABp] at hsum_le
        exact hsum_le
      calc (∑ i ∈ s, w i * (a i + b i) ^ p) ^ (1 / p)
          ≤ ((A + B) ^ p) ^ (1 / p) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi)
              (Real.rpow_nonneg (add_nonneg (ha i hi) (hb i hi)) p))
            hsum_scaled (by positivity)
        _ = A + B := by
            rw [← Real.rpow_mul (le_of_lt hABpos)]
            simp [ne_of_gt hp0]

/-- Bernoulli inequality for `r ∈ [0, 1]` and `x ≥ 0`: `(1 + x) ^ r ≤ 1 + r * x`. -/
lemma rpow_one_add_le {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + x) ^ r ≤ 1 + r * x := by
  let f : ℝ → ℝ := fun u => 1 + r * u - (1 + u) ^ r
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (r - r * (1 + u) ^ (r - 1)) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hd1 : HasDerivAt (fun t => 1 + r * t) r u := by
      simpa using ((hasDerivAt_id u).const_mul r).const_add 1
    have hd2 : HasDerivAt (fun t => (1 + t) ^ r) (r * (1 + u) ^ (r - 1)) u := by
      have := ((hasDerivAt_id u).const_add 1).rpow_const (p := r) (Or.inl (ne_of_gt h1u))
      simpa using this
    exact hd1.sub hd2
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hderiv u hu').deriv]
      have hle1 : (1 + u) ^ (r - 1) ≤ 1 := by
        calc (1 + u) ^ (r - 1) ≤ (1 : ℝ) ^ (r - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu'.1]) (by linarith)
          _ = 1 := by simp
      nlinarith
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by
    rw [← hf0]
    exact hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only [f] at hfx
  linarith

/-- Core inequality on `[0, 1)`: `1 + q(q-1)/2 * s^2 ≤ ((1+s)^q + (1-s)^q)/2` for `1 ≤ q ≤ 2`. -/
lemma hypercontractive_1d_aux {q s : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 + q * (q - 1) / 2 * s ^ 2 ≤ ((1 + s) ^ q + (1 - s) ^ q) / 2 := by
  have hq0 : 0 < q := by linarith
  let φ : ℝ → ℝ := fun u => ((1 + u) ^ q + (1 - u) ^ q) / 2 - (1 + q * (q - 1) / 2 * u ^ 2)
  let ψ : ℝ → ℝ := fun u => q / 2 * ((1 + u) ^ (q - 1) - (1 - u) ^ (q - 1)) - q * (q - 1) * u
  have hderiv_φ : ∀ u ∈ Set.Icc (0 : ℝ) s, HasDerivAt φ (ψ u) u := by
    intro u hu
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => (1 + x) ^ q) (q * (1 + u) ^ (q - 1)) u := by
      have := ((hasDerivAt_id' u).const_add 1).rpow_const (p := q) (Or.inl (ne_of_gt h1p))
      exact this.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ q) (-(q * (1 - u) ^ (q - 1))) u := by
      have := ((hasDerivAt_id' u).const_sub 1).rpow_const (p := q) (Or.inl (ne_of_gt h1m))
      exact this.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun x : ℝ => 1 + q * (q - 1) / 2 * x ^ 2) (q * (q - 1) * u) u := by
      have := ((hasDerivAt_pow 2 u).const_mul (q * (q - 1) / 2)).const_add 1
      exact this.congr_deriv (by ring)
    exact (((hd1.add hd2).div_const 2).sub hd3).congr_deriv (by simp only [ψ]; ring)
  have hderiv_ψ : ∀ u ∈ Set.Icc (0 : ℝ) s,
      HasDerivAt ψ (q * (q - 1) * (((1 + u) ^ (q - 2) + (1 - u) ^ (q - 2)) / 2 - 1)) u := by
    intro u hu
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have hqm : q - 1 - 1 = q - 2 := by ring
    have hd1 : HasDerivAt (fun x : ℝ => (1 + x) ^ (q - 1)) ((q - 1) * (1 + u) ^ (q - 2)) u := by
      have := ((hasDerivAt_id' u).const_add 1).rpow_const (p := q - 1) (Or.inl (ne_of_gt h1p))
      rw [hqm] at this
      exact this.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (q - 1)) (-((q - 1) * (1 - u) ^ (q - 2))) u := by
      have := ((hasDerivAt_id' u).const_sub 1).rpow_const (p := q - 1) (Or.inl (ne_of_gt h1m))
      rw [hqm] at this
      exact this.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun x : ℝ => q * (q - 1) * x) (q * (q - 1)) u := by
      simpa using (hasDerivAt_id' u).const_mul (q * (q - 1))
    exact (((hd1.sub hd2).const_mul (q / 2)).sub hd3).congr_deriv (by ring)
  have hψ_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) s, 0 ≤ ψ u := by
    intro u hu
    have hmono : MonotoneOn ψ (Set.Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ?_ ?_ ?_
      · exact fun x hx => (hderiv_ψ x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv_ψ x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hderiv_ψ x hx').deriv]
        refine mul_nonneg (mul_nonneg (le_of_lt hq0) (by linarith)) ?_
        have h1p : 0 < 1 + x := by linarith [hx'.1]
        have h1m : 0 < 1 - x := by linarith [hx'.2]
        have hprod : (1 + x) ^ (q - 2) * (1 - x) ^ (q - 2) = (1 - x ^ 2) ^ (q - 2) := by
          rw [← Real.mul_rpow (le_of_lt h1p) (le_of_lt h1m)]
          congr 1; ring
        have hge1 : 1 ≤ (1 - x ^ 2) ^ (q - 2) := by
          have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith [hx'.1]
          have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
          calc (1 : ℝ) = 1 ^ (q - 2) := by simp
            _ ≤ (1 - x ^ 2) ^ (q - 2) :=
              Real.rpow_le_rpow_of_nonpos hpos hle1 (by linarith)
        have ha0 : 0 ≤ (1 + x) ^ (q - 2) := Real.rpow_nonneg (le_of_lt h1p) _
        have hb0 : 0 ≤ (1 - x) ^ (q - 2) := Real.rpow_nonneg (le_of_lt h1m) _
        have ham : 2 * Real.sqrt ((1 + x) ^ (q - 2) * (1 - x) ^ (q - 2)) ≤
            (1 + x) ^ (q - 2) + (1 - x) ^ (q - 2) := by
          have hsq : 0 ≤ (Real.sqrt ((1 + x) ^ (q - 2)) - Real.sqrt ((1 - x) ^ (q - 2))) ^ 2 := sq_nonneg _
          rw [sub_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0] at hsq
          rw [Real.sqrt_mul ha0]
          linarith
        have hrt : 1 ≤ Real.sqrt ((1 + x) ^ (q - 2) * (1 - x) ^ (q - 2)) := by
          rw [hprod]
          calc (1 : ℝ) = Real.sqrt 1 := by simp
            _ ≤ Real.sqrt ((1 - x ^ 2) ^ (q - 2)) := Real.sqrt_le_sqrt hge1
        linarith
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hmono ⟨le_rfl, hs0⟩ hu hu.1
  have hφ_mono : MonotoneOn φ (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ?_ ?_ ?_
    · exact fun x hx => (hderiv_φ x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv_φ x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv_φ x (interior_subset hx)).deriv]
      exact hψ_nonneg x (interior_subset hx)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφs : 0 ≤ φ s := by
    rw [← hφ0]
    exact hφ_mono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
  dsimp only [φ] at hφs
  linarith

/-- Elementary 1D hypercontractive inequality: for `1 ≤ q ≤ 2` and `0 ≤ t ≤ 1`,
`1 + (q - 1) * t^2 ≤ (( (1 + t)^q + (1 - t)^q ) / 2) ^ (2 / q)`. -/
lemma hypercontractive_1d {q t : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + (q - 1) * t ^ 2 ≤ (((1 + t) ^ q + (1 - t) ^ q) / 2) ^ (2 / q) := by
  have hq0 : 0 < q := by linarith
  have hstep1 : (1 + (q - 1) * t ^ 2) ^ (q / 2) ≤ 1 + q * (q - 1) / 2 * t ^ 2 := by
    have h := rpow_one_add_le (x := (q - 1) * t ^ 2) (r := q / 2)
      (by nlinarith) (by linarith) (by linarith)
    linarith
  have hstep2 : 1 + q * (q - 1) / 2 * t ^ 2 ≤ ((1 + t) ^ q + (1 - t) ^ q) / 2 := by
    by_cases ht_eq : t = 1
    · subst ht_eq
      have hcont : ContinuousOn (fun s : ℝ => ((1 + s) ^ q + (1 - s) ^ q) / 2 - (1 + q * (q - 1) / 2 * s ^ 2)) (Set.Icc 0 1) := by
        refine ContinuousOn.sub ?_ (by fun_prop)
        refine ContinuousOn.div_const (ContinuousOn.add ?_ ?_) 2
        · exact (continuousOn_const.add continuousOn_id).rpow_const fun x _ => Or.inr (by linarith)
        · exact (continuousOn_const.sub continuousOn_id).rpow_const fun x _ => Or.inr (by linarith)
      have hopen : ∀ s ∈ Set.Ico (0 : ℝ) 1,
          0 ≤ ((1 + s) ^ q + (1 - s) ^ q) / 2 - (1 + q * (q - 1) / 2 * s ^ 2) := by
        intro s ⟨hs0, hs1⟩
        linarith [hypercontractive_1d_aux hq1 hq2 hs0 hs1]
      have hlim : Filter.Tendsto (fun s : ℝ => ((1 + s) ^ q + (1 - s) ^ q) / 2 - (1 + q * (q - 1) / 2 * s ^ 2))
          (nhdsWithin 1 (Set.Ico 0 1)) (nhds (((1 + 1) ^ q + (1 - 1) ^ q) / 2 - (1 + q * (q - 1) / 2 * 1 ^ 2))) :=
        (hcont 1 ⟨by norm_num, le_rfl⟩).mono_left (nhdsWithin_mono 1 Set.Ico_subset_Icc_self)
      have hne : (nhdsWithin (1 : ℝ) (Set.Ico 0 1)).NeBot := by
        apply mem_closure_iff_nhdsWithin_neBot.mp
        rw [closure_Ico zero_ne_one]
        exact ⟨by norm_num, le_rfl⟩
      have hle := ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hopen)
      linarith
    · exact hypercontractive_1d_aux hq1 hq2 ht0 (lt_of_le_of_ne ht1 ht_eq)
  have hcomb : (1 + (q - 1) * t ^ 2) ^ (q / 2) ≤ ((1 + t) ^ q + (1 - t) ^ q) / 2 :=
    le_trans hstep1 hstep2
  have hbase : 0 ≤ 1 + (q - 1) * t ^ 2 := by nlinarith
  calc 1 + (q - 1) * t ^ 2
      = ((1 + (q - 1) * t ^ 2) ^ (q / 2)) ^ (2 / q) := by
          rw [← Real.rpow_mul hbase]
          have : q / 2 * (2 / q) = 1 := by field_simp [ne_of_gt hq0]
          rw [this, Real.rpow_one]
    _ ≤ (((1 + t) ^ q + (1 - t) ^ q) / 2) ^ (2 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hcomb (by positivity)

/-- Two-point hypercontractive inequality for arbitrary `a b : ℝ` and `h ∈ [0, 1]`. -/
lemma hypercontractive_two_point {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (a b : ℝ) :
    h * ((a + b) / 2) ^ 2 + (1 - h) * ((a ^ 2 + b ^ 2) / 2) ≤
      ((|a| ^ (2 - h) + |b| ^ (2 - h)) / 2) ^ (2 / (2 - h)) := by
  set q := 2 - h
  have hq1 : 1 ≤ q := by linarith
  have hq2 : q ≤ 2 := by linarith
  have hq0 : 0 < q := by linarith
  have hstep_abs : h * ((a + b) / 2) ^ 2 + (1 - h) * ((a ^ 2 + b ^ 2) / 2) ≤
      h * ((|a| + |b|) / 2) ^ 2 + (1 - h) * ((|a| ^ 2 + |b| ^ 2) / 2) := by
    have h1' : ((a + b) / 2) ^ 2 ≤ ((|a| + |b|) / 2) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ (|a| + |b|) / 2)]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
    simp only [sq_abs]
    nlinarith
  refine le_trans hstep_abs ?_
  set s := (|a| + |b|) / 2 with hs_def
  set d := |(|a| - |b|)| / 2 with hd_def
  have hs0 : 0 ≤ s := by positivity
  by_cases hs_zero : s = 0
  · have hab : |a| + |b| = 0 := by linarith [hs_def]
    have ha0 : |a| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
    have hb0 : |b| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
    rw [hs_zero, ha0, hb0]
    simp [Real.zero_rpow (ne_of_gt hq0), Real.zero_rpow (by positivity : (2 : ℝ) / q ≠ 0)]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    set t := d / s with ht_def
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [div_le_one hspos]
      have htri : |(|a| - |b|)| ≤ |a| + |b| := by
        rcases le_or_gt |a| |b| with hle | hgt
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [abs_nonneg a]
        · rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [abs_nonneg b]
      linarith [hs_def, hd_def]
    have h1d := hypercontractive_1d hq1 hq2 ht0 ht1
    have hst : s * t = d := by rw [ht_def, mul_div_cancel₀ _ (ne_of_gt hspos)]
    have hpair : |a| ^ q + |b| ^ q = s ^ q * ((1 + t) ^ q + (1 - t) ^ q) := by
      have hmax : max |a| |b| = s * (1 + t) := by
        rw [mul_add, mul_one, hst, hs_def, hd_def]
        rcases le_or_gt |a| |b| with hle | hgt
        · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [max_eq_left (le_of_lt hgt), abs_of_pos (sub_pos.mpr hgt)]; ring
      have hmin : min |a| |b| = s * (1 - t) := by
        rw [mul_sub, mul_one, hst, hs_def, hd_def]
        rcases le_or_gt |a| |b| with hle | hgt
        · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [min_eq_right (le_of_lt hgt), abs_of_pos (sub_pos.mpr hgt)]; ring
      have hsum_eq : |a| ^ q + |b| ^ q = (max |a| |b|) ^ q + (min |a| |b|) ^ q := by
        rcases le_total |a| |b| with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, add_comm]
        · rw [max_eq_left hle, min_eq_right hle]
      rw [hsum_eq, hmax, hmin, Real.mul_rpow hs0 (by linarith),
          Real.mul_rpow hs0 (by linarith)]
      ring
    have hlhs : h * ((|a| + |b|) / 2) ^ 2 + (1 - h) * ((|a| ^ 2 + |b| ^ 2) / 2) =
        s ^ 2 * (1 + (q - 1) * t ^ 2) := by
      have hsq : (|a| ^ 2 + |b| ^ 2) / 2 = s ^ 2 + d ^ 2 := by
        have hd2 : d ^ 2 = ((|a| - |b|) / 2) ^ 2 := by
          rw [hd_def, div_pow, div_pow, sq_abs]
        rw [hd2, hs_def]; ring
      rw [hsq, ← hs_def, ← hst]
      simp only [q]; ring
    rw [hlhs, hpair, mul_div_assoc,
        Real.mul_rpow (Real.rpow_nonneg hs0 q)
          (div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) q)
            (Real.rpow_nonneg (by linarith) q)) (by norm_num))]
    have hsp : (s ^ q) ^ (2 / q) = s ^ 2 := by
      rw [← Real.rpow_mul hs0]
      have : q * (2 / q) = (2 : ℝ) := by field_simp [ne_of_gt hq0]
      rw [this, Real.rpow_two]
    rw [hsp]
    exact mul_le_mul_of_nonneg_left h1d (sq_nonneg s)

/-- Equivalence splitting `Fin (n + 1) → Bool` into head bit and tail. -/
def boolCubeSplit (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp

/-- Equivalence splitting `Finset (Fin (n + 1))` into whether `0 ∈ M` and the shifted tail. -/
def finsetSplit (n : ℕ) : Finset (Fin (n + 1)) ≃ Bool × Finset (Fin n) where
  toFun M := (decide (0 ∈ M), Finset.univ.filter fun i : Fin n => i.succ ∈ M)
  invFun p :=
    let tail := p.2.map ⟨Fin.succ, Fin.succ_injective n⟩
    if p.1 then insert 0 tail else tail
  left_inv M := by
    ext i
    refine Fin.cases ?_ ?_ i
    · by_cases h0 : (0 : Fin (n + 1)) ∈ M <;> simp [h0]
    · intro j
      by_cases h0 : (0 : Fin (n + 1)) ∈ M <;> simp [h0]
  right_inv p := by
    rcases p with ⟨b, M'⟩
    cases b <;> ext <;> simp

lemma Emu_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    Emu g = (Emu (fun y => g (Fin.cons false y)) + Emu (fun y => g (Fin.cons true y))) / 2 := by
  unfold Emu
  have hsum : ∑ x : Fin (n + 1) → Bool, g x =
      (∑ y : Fin n → Bool, g (Fin.cons false y)) + (∑ y : Fin n → Bool, g (Fin.cons true y)) := by
    rw [← Equiv.sum_comp (boolCubeSplit n).symm]
    simp [boolCubeSplit, Fintype.sum_prod_type, add_comm]
  rw [hsum, pow_succ]
  ring

lemma KM_succ_false {n : ℕ} (M' : Finset (Fin n)) (g : (Fin (n + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin n → Bool) :
    KM (M'.map ⟨Fin.succ, Fin.succ_injective n⟩) g (Fin.cons b y) =
      KM M' (fun u => g (Fin.cons b u)) y := by
  unfold KM
  have hsum : ∑ z : Fin (n + 1) → Bool,
      g (patch (M'.map ⟨Fin.succ, Fin.succ_injective n⟩) (Fin.cons b y) z) =
      2 * ∑ z' : Fin n → Bool, g (Fin.cons b (patch M' y z')) := by
    rw [← Equiv.sum_comp (boolCubeSplit n).symm]
    simp only [boolCubeSplit, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    have hpatch : ∀ (c : Bool) (z' : Fin n → Bool),
        patch (M'.map ⟨Fin.succ, Fin.succ_injective n⟩) (Fin.cons b y) (Fin.cons c z') =
          Fin.cons b (patch M' y z') := by
      intro c z'
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [patch]
      · intro j; simp [patch]
    simp only [hpatch]
    ring
  rw [hsum, pow_succ]
  ring

lemma KM_succ_true {n : ℕ} (M' : Finset (Fin n)) (g : (Fin (n + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin n → Bool) :
    KM (insert 0 (M'.map ⟨Fin.succ, Fin.succ_injective n⟩)) g (Fin.cons b y) =
      (KM M' (fun u => g (Fin.cons false u)) y + KM M' (fun u => g (Fin.cons true u)) y) / 2 := by
  unfold KM
  have hsum : ∑ z : Fin (n + 1) → Bool,
      g (patch (insert 0 (M'.map ⟨Fin.succ, Fin.succ_injective n⟩)) (Fin.cons b y) z) =
      (∑ z' : Fin n → Bool, g (Fin.cons false (patch M' y z'))) +
      (∑ z' : Fin n → Bool, g (Fin.cons true (patch M' y z'))) := by
    rw [← Equiv.sum_comp (boolCubeSplit n).symm]
    simp only [boolCubeSplit, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    have hpatch : ∀ (c : Bool) (z' : Fin n → Bool),
        patch (insert 0 (M'.map ⟨Fin.succ, Fin.succ_injective n⟩)) (Fin.cons b y) (Fin.cons c z') =
          Fin.cons c (patch M' y z') := by
      intro c z'
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [patch]
      · intro j; simp [patch]
    simp only [hpatch, add_comm]
  rw [hsum, pow_succ]
  ring

lemma setWeight_succ_false {n : ℕ} (h : ℝ) (M' : Finset (Fin n)) :
    setWeight h (M'.map ⟨Fin.succ, Fin.succ_injective n⟩) = (1 - h) * setWeight h M' := by
  unfold setWeight
  have hle : M'.card ≤ n := by simpa using M'.card_le_univ
  have hsub : n + 1 - M'.card = (n - M'.card) + 1 := by omega
  simp only [Finset.card_map, hsub, pow_succ]
  ring

lemma setWeight_succ_true {n : ℕ} (h : ℝ) (M' : Finset (Fin n)) :
    setWeight h (insert 0 (M'.map ⟨Fin.succ, Fin.succ_injective n⟩)) = h * setWeight h M' := by
  unfold setWeight
  have hnotmem : (0 : Fin (n + 1)) ∉ M'.map ⟨Fin.succ, Fin.succ_injective n⟩ := by simp
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]
  have hsub : n + 1 - (M'.card + 1) = n - M'.card := by omega
  rw [hsub, pow_succ]
  ring

/-- Hypercontractive inequality (3.1) on `{0, 1}^n`:
`E_{M ~ M_h} E_μ[(K_M g)^2] ≤ (E_μ[|g|^(2 - h)])^(2 / (2 - h))`. -/
theorem hypercontractive : ∀ (n : ℕ) {h : ℝ} (_h0 : 0 ≤ h) (_h1 : h ≤ 1)
    (g : (Fin n → Bool) → ℝ),
    ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => (KM M g x) ^ 2) ≤
      (Emu (fun x => |g x| ^ (2 - h))) ^ (2 / (2 - h))
  | 0, h, h0, h1, g => by
      have hq0 : 0 < 2 - h := by linarith
      simp only [Fintype.sum_unique, setWeight, Emu, KM, pow_zero, div_one]
      have hdefM : (default : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
      have hpatch : ∀ (M : Finset (Fin 0)) (x z : Fin 0 → Bool), patch M x z = default := fun _ _ _ => by
        funext i; exact Fin.elim0 i
      rw [hpatch, hdefM, Finset.card_empty, pow_zero, Nat.sub_zero, pow_zero, mul_one, one_mul]
      rw [← Real.rpow_mul (abs_nonneg _)]
      have hexp : (2 - h) * (2 / (2 - h)) = (2 : ℝ) := by field_simp [ne_of_gt hq0]
      rw [hexp, Real.rpow_two, sq_abs]
      exact le_of_eq (by congr 2; exact Subsingleton.elim _ _)
  | n + 1, h, h0, h1, g => by
      set q := 2 - h
      have hq1 : 1 ≤ q := by linarith
      have hq2 : q ≤ 2 := by linarith
      have hq0 : 0 < q := by linarith
      set p := 2 / q
      have hp1 : 1 ≤ p := by rw [one_le_div hq0]; exact hq2
      let g0 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons false y)
      let g1 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons true y)
      have hlhs : ∑ M : Finset (Fin (n + 1)), setWeight h M * Emu (fun x => (KM M g x) ^ 2) =
          ∑ M' : Finset (Fin n), setWeight h M' *
            Emu (fun y =>
              h * ((KM M' g0 y + KM M' g1 y) / 2) ^ 2 +
              (1 - h) * (((KM M' g0 y) ^ 2 + (KM M' g1 y) ^ 2) / 2)) := by
        rw [← Equiv.sum_comp (finsetSplit n).symm]
        simp only [finsetSplit, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool,
          Bool.false_eq_true, ite_true, ite_false]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M' _ => ?_
        rw [setWeight_succ_true, setWeight_succ_false, Emu_succ, Emu_succ]
        simp only [KM_succ_true, KM_succ_false, g0, g1]
        rw [Emu_add, Emu_mul_const, Emu_mul_const]
        have hE2 : Emu (fun y => ((KM M' g0 y) ^ 2 + (KM M' g1 y) ^ 2) / 2) =
            (Emu (fun y => (KM M' g0 y) ^ 2) + Emu (fun y => (KM M' g1 y) ^ 2)) / 2 := by
          unfold Emu; rw [← Finset.sum_div, Finset.sum_add_distrib]; ring
        rw [hE2]
        ring
      rw [hlhs]
      have hpoint : ∑ M' : Finset (Fin n), setWeight h M' *
            Emu (fun y =>
              h * ((KM M' g0 y + KM M' g1 y) / 2) ^ 2 +
              (1 - h) * (((KM M' g0 y) ^ 2 + (KM M' g1 y) ^ 2) / 2)) ≤
          ∑ M' : Finset (Fin n), setWeight h M' *
            Emu (fun y => ((|KM M' g0 y| ^ q + |KM M' g1 y| ^ q) / 2) ^ p) := by
        refine Finset.sum_le_sum fun M' _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (setWeight_nonneg h0 h1 M')
        exact Emu_mono fun y => hypercontractive_two_point h0 h1 (KM M' g0 y) (KM M' g1 y)
      refine le_trans hpoint ?_
      let w : Finset (Fin n) × (Fin n → Bool) → ℝ := fun z => setWeight h z.1 / (2 : ℝ) ^ n
      let a : Finset (Fin n) × (Fin n → Bool) → ℝ := fun z => |KM z.1 g0 z.2| ^ q / 2
      let b : Finset (Fin n) × (Fin n → Bool) → ℝ := fun z => |KM z.1 g1 z.2| ^ q / 2
      have hw : ∀ z ∈ (Finset.univ : Finset (Finset (Fin n) × (Fin n → Bool))), 0 ≤ w z := fun z _ =>
        div_nonneg (setWeight_nonneg h0 h1 z.1) (by positivity)
      have ha : ∀ z ∈ (Finset.univ : Finset (Finset (Fin n) × (Fin n → Bool))), 0 ≤ a z := fun z _ =>
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)
      have hb : ∀ z ∈ (Finset.univ : Finset (Finset (Fin n) × (Fin n → Bool))), 0 ≤ b z := fun z _ =>
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)
      have hmink := weighted_minkowski_two Finset.univ w a b hp1 hw ha hb
      have hsum_ab : ∑ M' : Finset (Fin n), setWeight h M' *
            Emu (fun y => ((|KM M' g0 y| ^ q + |KM M' g1 y| ^ q) / 2) ^ p) =
          ∑ z : Finset (Fin n) × (Fin n → Bool), w z * (a z + b z) ^ p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun M' _ => ?_
        unfold Emu
        rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [w, a, b, ← add_div]
        ring
      have hsum_a : ∑ z : Finset (Fin n) × (Fin n → Bool), w z * a z ^ p =
          (1 / 2) ^ p * ∑ M' : Finset (Fin n), setWeight h M' * Emu (fun y => (KM M' g0 y) ^ 2) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M' _ => ?_
        unfold Emu
        rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [w, a]
        rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num),
            Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
            ← Real.rpow_mul (abs_nonneg _)]
        have hexp : q * p = 2 := by simp only [p]; field_simp [ne_of_gt hq0]
        rw [hexp, Real.rpow_two, sq_abs]
        ring
      have hsum_b : ∑ z : Finset (Fin n) × (Fin n → Bool), w z * b z ^ p =
          (1 / 2) ^ p * ∑ M' : Finset (Fin n), setWeight h M' * Emu (fun y => (KM M' g1 y) ^ 2) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M' _ => ?_
        unfold Emu
        rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [w, b]
        rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num),
            Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
            ← Real.rpow_mul (abs_nonneg _)]
        have hexp : q * p = 2 := by simp only [p]; field_simp [ne_of_gt hq0]
        rw [hexp, Real.rpow_two, sq_abs]
        ring
      have hIH0 := hypercontractive n h0 h1 g0
      have hIH1 := hypercontractive n h0 h1 g1
      have hp0 : 0 < p := by linarith
      have hbound_a : (∑ z : Finset (Fin n) × (Fin n → Bool), w z * a z ^ p) ^ (1 / p) ≤
          Emu (fun y => |g0 y| ^ q) / 2 := by
        rw [hsum_a, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
          (Finset.sum_nonneg fun M' _ => mul_nonneg (setWeight_nonneg h0 h1 M')
            (Emu_nonneg fun y => sq_nonneg _))]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        simp only [mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
        have hstep : (∑ M' : Finset (Fin n), setWeight h M' * Emu (fun y => (KM M' g0 y) ^ 2)) ^ (1 / p) ≤
            Emu (fun y => |g0 y| ^ q) := by
          calc (∑ M' : Finset (Fin n), setWeight h M' * Emu (fun y => (KM M' g0 y) ^ 2)) ^ (1 / p)
              ≤ ((Emu (fun y => |g0 y| ^ q)) ^ p) ^ (1 / p) :=
                Real.rpow_le_rpow
                  (Finset.sum_nonneg fun M' _ => mul_nonneg (setWeight_nonneg h0 h1 M')
                    (Emu_nonneg fun y => sq_nonneg _))
                  hIH0 (by positivity)
            _ = Emu (fun y => |g0 y| ^ q) := by
                rw [← Real.rpow_mul (Emu_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _),
                    mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
        linarith
      have hbound_b : (∑ z : Finset (Fin n) × (Fin n → Bool), w z * b z ^ p) ^ (1 / p) ≤
          Emu (fun y => |g1 y| ^ q) / 2 := by
        rw [hsum_b, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
          (Finset.sum_nonneg fun M' _ => mul_nonneg (setWeight_nonneg h0 h1 M')
            (Emu_nonneg fun y => sq_nonneg _))]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        simp only [mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
        have hstep : (∑ M' : Finset (Fin n), setWeight h M' * Emu (fun y => (KM M' g1 y) ^ 2)) ^ (1 / p) ≤
            Emu (fun y => |g1 y| ^ q) := by
          calc (∑ M' : Finset (Fin n), setWeight h M' * Emu (fun y => (KM M' g1 y) ^ 2)) ^ (1 / p)
              ≤ ((Emu (fun y => |g1 y| ^ q)) ^ p) ^ (1 / p) :=
                Real.rpow_le_rpow
                  (Finset.sum_nonneg fun M' _ => mul_nonneg (setWeight_nonneg h0 h1 M')
                    (Emu_nonneg fun y => sq_nonneg _))
                  hIH1 (by positivity)
            _ = Emu (fun y => |g1 y| ^ q) := by
                rw [← Real.rpow_mul (Emu_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _),
                    mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
        linarith
      have hcomb : (∑ z : Finset (Fin n) × (Fin n → Bool), w z * (a z + b z) ^ p) ^ (1 / p) ≤
          Emu (fun x => |g x| ^ q) := by
        rw [Emu_succ (fun x => |g x| ^ q)]
        linarith [hmink, hbound_a, hbound_b]
      rw [hsum_ab]
      calc ∑ z : Finset (Fin n) × (Fin n → Bool), w z * (a z + b z) ^ p
          = ((∑ z : Finset (Fin n) × (Fin n → Bool), w z * (a z + b z) ^ p) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul (Finset.sum_nonneg fun z _ => mul_nonneg (hw z (mem_univ z))
                (Real.rpow_nonneg (add_nonneg (ha z (mem_univ z)) (hb z (mem_univ z))) p))]
              simp [ne_of_gt hp0]
        _ ≤ (Emu (fun x => |g x| ^ q)) ^ p :=
            Real.rpow_le_rpow
              (Real.rpow_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hw z (mem_univ z))
                (Real.rpow_nonneg (add_nonneg (ha z (mem_univ z)) (hb z (mem_univ z))) p)) _)
              hcomb (le_of_lt hp0)

/-- Sum of product weights over subsets of any finite type. -/
lemma sum_setWeight_type {α : Type*} [Fintype α] [DecidableEq α] (h : ℝ) :
    ∑ M : Finset α, h ^ M.card * (1 - h) ^ (Fintype.card α - M.card) = 1 := by
  have h1 : ∑ M : Finset α, h ^ M.card * (1 - h) ^ (Fintype.card α - M.card) =
      ∑ M ∈ (Finset.univ : Finset α).powerset,
        (∏ _i ∈ M, h) * (∏ _i ∈ (Finset.univ : Finset α) \ M, (1 - h)) := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp [Finset.prod_const, Finset.card_sdiff, Finset.card_univ]
  rw [h1, ← Finset.prod_add]
  simp

/-- Hypercontractive inequality restricted to coordinates outside a fixed subset `T`:
`E_{M ~ M_h} E_μ[(K_{M \ T} g)^2] ≤ E_μ[(K_{Tᶜ} (|g|^(2-h)))^(2/(2-h))]`. -/
theorem hypercontractive_sdiff {n : ℕ} (T : Finset (Fin n)) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (g : (Fin n → Bool) → ℝ) :
    ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => (KM (M \ T) g x) ^ 2) ≤
      Emu (fun x => (KM Tᶜ (fun y => |g y| ^ (2 - h)) x) ^ (2 / (2 - h))) := by
  classical
  let k := Tᶜ.card
  let e_c : {i : Fin n // i ∈ Tᶜ} ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe Tᶜ)
  let join : ({i : Fin n // i ∈ T} → Bool) × (Fin k → Bool) → (Fin n → Bool) :=
    fun p i => if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 (e_c ⟨i, Finset.mem_compl.mpr hi⟩)
  let splitX : (Fin n → Bool) ≃ ({i : Fin n // i ∈ T} → Bool) × (Fin k → Bool) :=
    { toFun := fun x => (fun a => x a.1, fun j => x (e_c.symm j).1)
      invFun := join
      left_inv := fun x => by
        funext i
        dsimp only [join]
        split_ifs with hi
        · rfl
        · simp
      right_inv := fun ⟨z, u⟩ => by
        ext a
        · simp [join, a.2]
        · have hnot : (e_c.symm a).1 ∉ T := Finset.mem_compl.mp (e_c.symm a).2
          simp [join, hnot] }
  let injT : {i : Fin n // i ∈ T} ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let injC : Fin k ↪ Fin n := ⟨fun j => (e_c.symm j).1, Subtype.val_injective.comp e_c.symm.injective⟩
  let splitM : Finset (Fin n) ≃ Finset {i : Fin n // i ∈ T} × Finset (Fin k) :=
    { toFun := fun M =>
        (Finset.univ.filter (fun a : {i : Fin n // i ∈ T} => a.1 ∈ M),
         Finset.univ.filter (fun j : Fin k => (e_c.symm j).1 ∈ M))
      invFun := fun p => p.1.map injT ∪ p.2.map injC
      left_inv := fun M => by
        ext i
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          injT, injC, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
        · intro hi
          by_cases hT : i ∈ T
          · exact Or.inl ⟨⟨i, hT⟩, hi, rfl⟩
          · refine Or.inr ⟨e_c ⟨i, Finset.mem_compl.mpr hT⟩, ?_, ?_⟩ <;> simp [hi]
      right_inv := fun ⟨M1, M2⟩ => by
        ext a
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
            injT, injC, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨b, hb, hba⟩ | ⟨j, _, hj⟩)
            · exact Subtype.ext hba ▸ hb
            · exfalso
              have hnot : (e_c.symm j).1 ∉ T := Finset.mem_compl.mp (e_c.symm j).2
              exact hnot (hj ▸ a.2)
          · intro ha; exact Or.inl ⟨a, ha, rfl⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
            injT, injC, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨b, _, hb⟩ | ⟨j, hj, hja⟩)
            · exfalso
              have hnot : (e_c.symm a).1 ∉ T := Finset.mem_compl.mp (e_c.symm a).2
              exact hnot (hb ▸ b.2)
            · have : j = a := e_c.symm.injective (Subtype.ext hja)
              exact this ▸ hj
          · intro ha; exact Or.inr ⟨a, ha, rfl⟩ }
  have hcard_n : T.card + k = n := by
    have := Finset.card_add_card_compl T
    simp [k, Fintype.card_fin] at this ⊢
  have hdisj : ∀ (M1 : Finset {i : Fin n // i ∈ T}) (M2 : Finset (Fin k)),
      Disjoint (M1.map injT) (M2.map injC) := by
    intro M1 M2
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_map.mp hi1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hi2 with ⟨j, _, hj⟩
    have hj' : (e_c.symm j).1 = a.1 := hj
    exact Finset.mem_compl.mp (e_c.symm j).2 (hj' ▸ a.2)
  have hweight : ∀ M1 M2,
      setWeight h (splitM.symm (M1, M2)) =
        (h ^ M1.card * (1 - h) ^ (T.card - M1.card)) * setWeight h M2 := by
    intro M1 M2
    have hcard : (splitM.symm (M1, M2)).card = M1.card + M2.card := by
      change (M1.map injT ∪ M2.map injC).card = M1.card + M2.card
      rw [Finset.card_union_of_disjoint (hdisj M1 M2), Finset.card_map, Finset.card_map]
    have hle1 : M1.card ≤ T.card := by
      calc M1.card ≤ Fintype.card {i : Fin n // i ∈ T} := M1.card_le_univ
        _ = T.card := Fintype.card_coe T
    have hle2 : M2.card ≤ k := by simpa using M2.card_le_univ
    have hsub : n - (M1.card + M2.card) = (T.card - M1.card) + (k - M2.card) := by omega
    unfold setWeight
    rw [hcard, hsub, pow_add, pow_add]
    ring
  have hEmu_split : ∀ φ : (Fin n → Bool) → ℝ,
      Emu φ = (∑ z : {i : Fin n // i ∈ T} → Bool, Emu (fun u : Fin k → Bool => φ (join (z, u)))) /
        (2 : ℝ) ^ T.card := by
    intro φ
    unfold Emu
    rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type]
    simp only [splitX, Equiv.coe_fn_symm_mk]
    rw [← Finset.sum_div, div_div, ← pow_add, add_comm k T.card, hcard_n]
  have hKM_sdiff : ∀ M1 M2 z u,
      KM (splitM.symm (M1, M2) \ T) g (join (z, u)) =
        KM M2 (fun v => g (join (z, v))) u := by
    intro M1 M2 z u
    unfold KM
    rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type]
    simp only [splitX, Equiv.coe_fn_symm_mk]
    have hpatch : ∀ z' v, patch (splitM.symm (M1, M2) \ T) (join (z, u)) (join (z', v)) =
        join (z, patch M2 u v) := by
      intro z' v
      funext i
      simp only [patch, join]
      by_cases hi : i ∈ T
      · simp [hi]
      · have hmem : i ∈ splitM.symm (M1, M2) \ T ↔ e_c ⟨i, Finset.mem_compl.mpr hi⟩ ∈ M2 := by
          simp only [Finset.mem_sdiff, hi, not_false_eq_true, and_true, splitM, Equiv.coe_fn_symm_mk,
            Finset.mem_union, Finset.mem_map, injT, injC, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨a, _, rfl⟩ | ⟨j, hj, hji⟩)
            · exact absurd a.2 hi
            · have : e_c ⟨i, Finset.mem_compl.mpr hi⟩ = j := by
                apply e_c.symm.injective
                ext
                simp [hji]
              exact this ▸ hj
          · intro hm
            exact Or.inr ⟨e_c ⟨i, Finset.mem_compl.mpr hi⟩, hm, by simp⟩
        simp [hi, hmem]
    simp only [hpatch]
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ T.card * (2 : ℝ) ^ k := by rw [← pow_add, hcard_n]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, h2n]
    have h2 : (2 : ℝ) ^ T.card ≠ 0 := by positivity
    field_simp [h2]
  have hKM_compl : ∀ φ z u,
      KM Tᶜ φ (join (z, u)) = Emu (fun v : Fin k → Bool => φ (join (z, v))) := by
    intro φ z u
    unfold KM Emu
    rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type]
    simp only [splitX, Equiv.coe_fn_symm_mk]
    have hpatch : ∀ z' v, patch Tᶜ (join (z, u)) (join (z', v)) = join (z, v) := by
      intro z' v
      funext i
      simp only [patch, join, Finset.mem_compl]
      by_cases hi : i ∈ T <;> simp [hi]
    simp only [hpatch]
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ T.card * (2 : ℝ) ^ k := by rw [← pow_add, hcard_n]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, h2n]
    have h2 : (2 : ℝ) ^ T.card ≠ 0 := by positivity
    field_simp [h2]
  -- Rewrite LHS using splitM and hEmu_split
  rw [← Equiv.sum_comp splitM.symm, Fintype.sum_prod_type]
  have hlhs : ∑ M1 : Finset {i : Fin n // i ∈ T}, ∑ M2 : Finset (Fin k),
        setWeight h (splitM.symm (M1, M2)) * Emu (fun x => (KM (splitM.symm (M1, M2) \ T) g x) ^ 2) =
      (∑ z : {i : Fin n // i ∈ T} → Bool,
        ∑ M2 : Finset (Fin k), setWeight h M2 * Emu (fun u => (KM M2 (fun v => g (join (z, v))) u) ^ 2)) /
        (2 : ℝ) ^ T.card := by
    have hstep1 : ∀ M1 : Finset {i : Fin n // i ∈ T}, ∑ M2 : Finset (Fin k),
        setWeight h (splitM.symm (M1, M2)) * Emu (fun x => (KM (splitM.symm (M1, M2) \ T) g x) ^ 2) =
        (h ^ M1.card * (1 - h) ^ (T.card - M1.card)) *
          ((∑ z : {i : Fin n // i ∈ T} → Bool,
            ∑ M2 : Finset (Fin k), setWeight h M2 *
              Emu (fun u => (KM M2 (fun v => g (join (z, v))) u) ^ 2)) / (2 : ℝ) ^ T.card) := by
      intro M1
      have hterm : ∀ M2 : Finset (Fin k),
          setWeight h (splitM.symm (M1, M2)) * Emu (fun x => (KM (splitM.symm (M1, M2) \ T) g x) ^ 2) =
          (h ^ M1.card * (1 - h) ^ (T.card - M1.card)) *
            ((∑ z : {i : Fin n // i ∈ T} → Bool,
              setWeight h M2 * Emu (fun u => (KM M2 (fun v => g (join (z, v))) u) ^ 2)) / (2 : ℝ) ^ T.card) := by
        intro M2
        rw [hweight, hEmu_split]
        simp only [hKM_sdiff]
        rw [mul_assoc, ← mul_div_assoc, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun M2 _ => hterm M2, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun M1 _ => hstep1 M1, ← Finset.sum_mul]
    have hsum1 : ∑ M1 : Finset {i : Fin n // i ∈ T}, h ^ M1.card * (1 - h) ^ (T.card - M1.card) = 1 := by
      have := sum_setWeight_type (α := {i : Fin n // i ∈ T}) h
      simpa [Fintype.card_coe] using this
    rw [hsum1, one_mul]
  rw [hlhs, hEmu_split]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ?_) (by positivity)
  have hhc := hypercontractive k h0 h1 (fun v => g (join (z, v)))
  refine le_trans hhc ?_
  have hconst : Emu (fun u : Fin k → Bool =>
      (KM Tᶜ (fun y => |g y| ^ (2 - h)) (join (z, u))) ^ (2 / (2 - h))) =
      (Emu (fun v : Fin k → Bool => |g (join (z, v))| ^ (2 - h))) ^ (2 / (2 - h)) := by
    simp only [hKM_compl]
    exact Emu_const _
  rw [hconst]

/-- Flip coordinate `i` of `x : Fin n → Bool`. -/
def flipCoord {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Coordinate influence `I_i(g) = μ{x : g x ≠ g (x^⊕i)}`. -/
noncomputable def coordInf {n : ℕ} (g : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  Emu (fun x => if g x ≠ g (flipCoord i x) then (1 : ℝ) else 0)

lemma coordInf_nonneg {n : ℕ} (g : (Fin n → Bool) → Bool) (i : Fin n) : 0 ≤ coordInf g i :=
  Emu_nonneg fun x => by split_ifs <;> norm_num

/-- KKL variance-influence inequality (4.7): for any Boolean `g` with mean `u` and
`0 < I_* < 1` upper-bounding all `coordInf g i`,
`u * (1 - u) ≤ (∑ i, coordInf g i) / (2 * Real.log (1 / I_*))`. -/
theorem kkl_variance_bound {n : ℕ} (g : (Fin n → Bool) → Bool) {Istar : ℝ}
    (hIpos : 0 < Istar) (hIlt : Istar < 1) (hImax : ∀ i : Fin n, coordInf g i ≤ Istar) :
    let gR : (Fin n → Bool) → ℝ := fun x => if g x then 1 else 0
    let u := Emu gR
    u * (1 - u) ≤ (∑ i : Fin n, coordInf g i) / (2 * Real.log (1 / Istar)) := by
  intro gR u
  let V : ℝ → ℝ := fun t => ∑ M : Finset (Fin n), setWeight (1 - t) M * Emu (fun x => (KM M gR x) ^ 2)
  have hlog_pos : 0 < Real.log (1 / Istar) := Real.log_pos ((one_lt_div hIpos).mpr hIlt)
  let S_inf := ∑ i : Fin n, coordInf g i
  have hS_nonneg : 0 ≤ S_inf := Finset.sum_nonneg fun i _ => coordInf_nonneg g i
  -- Boundary values V(0) = u^2 and V(1) = u
  have hV0 : V 0 = u ^ 2 := by
    simp only [V, sub_zero, setWeight]
    rw [Finset.sum_eq_single Finset.univ]
    · simp only [Finset.card_univ, Fintype.card_fin, one_pow, Nat.sub_self, pow_zero, mul_one, one_mul]
      have hKM_univ : ∀ x, KM Finset.univ gR x = u := fun x => by
        dsimp only [u]; unfold KM Emu
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        have : patch Finset.univ x z = z := by funext i; simp [patch]
        rw [this]
      simp only [hKM_univ]
      exact Emu_const (u ^ 2)
    · intro M _ hM
      have hlt : M.card < n := by
        have hss : M ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hM
        simpa using Finset.card_lt_card hss
      have hne : n - M.card ≠ 0 := by omega
      simp [zero_pow hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV1 : V 1 = u := by
    simp only [V, sub_self, setWeight, sub_zero]
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp only [Finset.card_empty, pow_zero, Nat.sub_zero, one_pow, mul_one, one_mul]
      have hKM_empty : ∀ x, KM ∅ gR x = gR x := fun x => by
        unfold KM
        have hp : ∀ z, patch ∅ x z = x := fun z => by funext i; simp [patch]
        simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2]
      have hsq : ∀ x, (KM ∅ gR x) ^ 2 = gR x := fun x => by
        rw [hKM_empty]
        simp only [gR]; split_ifs <;> norm_num
      simp only [hsq]
      rfl
    · intro M _ hM
      have hne : M.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
      simp [zero_pow hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Express setWeight (1 - t) M as product over Fin n
  have hweight_prod : ∀ (t : ℝ) (M : Finset (Fin n)),
      setWeight (1 - t) M = ∏ j : Fin n, if j ∈ M then 1 - t else t := by
    intro t M
    have hsub : 1 - (1 - t) = t := by ring
    unfold setWeight
    rw [hsub, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 1
    · congr 1; simp
    · congr 1
      have h1 : (Finset.univ.filter fun j : Fin n => j ∉ M) = Mᶜ := by ext j; simp
      rw [h1, Finset.card_compl, Fintype.card_fin]
  -- Derivative of V at t ∈ [0, 1]
  have hderiv_V : ∀ t : ℝ,
      HasDerivAt V
        (∑ i : Fin n, ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M),
          (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) *
            (Emu (fun x => (KM M gR x) ^ 2) - Emu (fun x => (KM (insert i M) gR x) ^ 2))) t := by
    intro t
    have hV_eq : V = fun s => ∑ M : Finset (Fin n),
        (∏ j : Fin n, if j ∈ M then 1 - s else s) * Emu (fun x => (KM M gR x) ^ 2) := by
      funext s; refine Finset.sum_congr rfl fun M _ => ?_; rw [hweight_prod]
    rw [hV_eq]
    have hterm : ∀ M : Finset (Fin n),
        HasDerivAt (fun s => (∏ j : Fin n, if j ∈ M then 1 - s else s) * Emu (fun x => (KM M gR x) ^ 2))
          ((∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) *
            (if i ∈ M then (-1 : ℝ) else 1)) * Emu (fun x => (KM M gR x) ^ 2)) t := by
      intro M
      refine HasDerivAt.mul_const ?_ _
      have hprod : HasDerivAt (fun s => ∏ j : Fin n, (fun r => if j ∈ M then 1 - r else r) s)
          (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (fun r => if j ∈ M then 1 - r else r) t) *
            (if i ∈ M then (-1 : ℝ) else 1)) t := by
        have hp := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
          (f := fun j r => if j ∈ M then 1 - r else r)
          (f' := fun j => if j ∈ M then (-1 : ℝ) else 1) (x := t) fun i _ => by
            by_cases hi : i ∈ M
            · simp only [hi, ite_true]; simpa using (hasDerivAt_id' t).const_sub 1
            · simp only [hi, ite_false]; exact hasDerivAt_id' t
        have hp' : HasDerivAt (fun s => ∏ j : Fin n, if j ∈ M then 1 - s else s)
            (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) •
              if i ∈ M then (-1 : ℝ) else 1) t :=
          hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [Finset.prod_apply])
        exact hp'.congr_deriv (Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul])
      exact hprod
    have hsum_d : HasDerivAt (fun s => ∑ M : Finset (Fin n),
        (∏ j : Fin n, if j ∈ M then 1 - s else s) * Emu (fun x => (KM M gR x) ^ 2))
        (∑ M : Finset (Fin n), (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) *
          (if i ∈ M then (-1 : ℝ) else 1)) * Emu (fun x => (KM M gR x) ^ 2)) t := by
      have hs := HasDerivAt.sum fun M (_ : M ∈ (Finset.univ : Finset (Finset (Fin n)))) => hterm M
      have hfn : (∑ M : Finset (Fin n), fun s => (∏ j : Fin n, if j ∈ M then 1 - s else s) * Emu (fun x => (KM M gR x) ^ 2)) =
          (fun s => ∑ M : Finset (Fin n), (∏ j : Fin n, if j ∈ M then 1 - s else s) * Emu (fun x => (KM M gR x) ^ 2)) := by
        funext s; simp [Finset.sum_apply]
      rwa [hfn] at hs
    refine hsum_d.congr_deriv ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Split sum over M into i ∈ M and i ∉ M, pairing M with insert i M
    have hsplit : ∑ M : Finset (Fin n),
        (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) * (if i ∈ M then (-1 : ℝ) else 1) *
          Emu (fun x => (KM M gR x) ^ 2) =
        (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M),
          (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) * Emu (fun x => (KM M gR x) ^ 2)) +
        (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∈ M),
          -((∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) * Emu (fun x => (KM M gR x) ^ 2))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun M : Finset (Fin n) => i ∉ M)]
      congr 1
      · refine Finset.sum_congr rfl fun M hM => ?_
        have hi : i ∉ M := (Finset.mem_filter.mp hM).2
        simp [hi]
      · refine Finset.sum_congr ?_ fun M hM => ?_
        · ext M; simp
        · have hi : i ∈ M := by simpa using (Finset.mem_filter.mp hM).2
          simp [hi]
    rw [hsplit]
    have hbij : ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∈ M),
          -((∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) * Emu (fun x => (KM M gR x) ^ 2)) =
        ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M),
          -((∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) * Emu (fun x => (KM (insert i M) gR x) ^ 2)) := by
      refine Finset.sum_bij (fun M _ => M.erase i) ?_ ?_ ?_ ?_
      · intro M _; simp
      · intro M1 hM1 M2 hM2 heq
        have hi1 : i ∈ M1 := (Finset.mem_filter.mp hM1).2
        have hi2 : i ∈ M2 := (Finset.mem_filter.mp hM2).2
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
      · intro M hM
        have hi : i ∉ M := (Finset.mem_filter.mp hM).2
        exact ⟨insert i M, by simp, Finset.erase_insert hi⟩
      · intro M hM
        have hi : i ∈ M := (Finset.mem_filter.mp hM).2
        rw [Finset.insert_erase hi]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [Finset.mem_erase, hji]
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    ring
  -- Bound V'(t) ≤ (1/4) * S_inf * Istar^((1 - t)/2) for t ∈ [0, 1]
  have hV'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      deriv V t ≤ (1 / 4) * S_inf * Istar ^ ((1 - t) / 2) := by
    intro t ⟨ht0, ht1⟩
    rw [(hderiv_V t).deriv]
    have hper_i : ∀ i : Fin n,
        ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M),
          (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) *
            (Emu (fun x => (KM M gR x) ^ 2) - Emu (fun x => (KM (insert i M) gR x) ^ 2)) ≤
          (1 / 4) * (coordInf g i) ^ (2 / (1 + t)) := by
      intro i
      let delta : (Fin n → Bool) → ℝ :=
        fun x => gR (Function.update x i true) - gR (Function.update x i false)
      have hdiff_eq : ∀ M : Finset (Fin n), i ∉ M →
          Emu (fun x => (KM M gR x) ^ 2) - Emu (fun x => (KM (insert i M) gR x) ^ 2) =
            (1 / 4) * Emu (fun x => (KM M delta x) ^ 2) := by
        intro M hiM
        -- Pointwise pairing x and flipCoord i x
        have hKM_ins : ∀ x, KM (insert i M) gR x =
            (KM M gR (Function.update x i false) + KM M gR (Function.update x i true)) / 2 := by
          intro x
          unfold KM
          have hsum_split : ∑ z : Fin n → Bool, gR (patch (insert i M) x z) =
              (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = false), gR (patch (insert i M) x z)) +
              (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = true), gR (patch (insert i M) x z)) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin n → Bool => z i = false)]
            congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl; ext z; cases z i <;> simp
          have hf0 : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = false),
                gR (patch (insert i M) x z) =
              (∑ z : Fin n → Bool, gR (patch M (Function.update x i false) z)) / 2 := by
            have h2 : ∑ z : Fin n → Bool, gR (patch M (Function.update x i false) z) =
                2 * ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = false),
                  gR (patch (insert i M) x z) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin n → Bool => z i = false)]
              have h1 : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = false),
                    gR (patch M (Function.update x i false) z) =
                  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = false),
                    gR (patch (insert i M) x z) := by
                refine Finset.sum_congr rfl fun z hz => ?_
                have hzi : z i = false := (Finset.mem_filter.mp hz).2
                congr 1; funext j; simp only [patch, Finset.mem_insert]
                by_cases hji : j = i
                · subst hji; simp [hiM, hzi]
                · simp [hji]
              have h2' : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ¬z i = false),
                    gR (patch M (Function.update x i false) z) =
                  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = false),
                    gR (patch (insert i M) x z) := by
                refine Finset.sum_bij (fun z _ => flipCoord i z) ?_ ?_ ?_ ?_
                · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipCoord] at hz ⊢
                  have hzt : z i = true := by cases h : z i <;> simp_all
                  simp [hzt]
                · intro z1 _ z2 _ heq
                  have : flipCoord i (flipCoord i z1) = flipCoord i (flipCoord i z2) := by rw [heq]
                  simpa [flipCoord, Function.update_idem] using this
                · intro z hz
                  refine ⟨flipCoord i z, ?_, by simp [flipCoord, Function.update_idem]⟩
                  have hzf : z i = false := (Finset.mem_filter.mp hz).2
                  simp [flipCoord, hzf]
                · intro z hz
                  have hzt : z i = true := by
                    have := (Finset.mem_filter.mp hz).2
                    cases h : z i <;> simp_all
                  congr 1; funext j; simp only [patch, Finset.mem_insert, flipCoord]
                  by_cases hji : j = i
                  · subst hji; simp [hiM, hzt]
                  · simp [hji]
              rw [h1, h2']; ring
            linarith
          have hf1 : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = true),
                gR (patch (insert i M) x z) =
              (∑ z : Fin n → Bool, gR (patch M (Function.update x i true) z)) / 2 := by
            have h2 : ∑ z : Fin n → Bool, gR (patch M (Function.update x i true) z) =
                2 * ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = true),
                  gR (patch (insert i M) x z) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin n → Bool => z i = true)]
              have h1 : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = true),
                    gR (patch M (Function.update x i true) z) =
                  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = true),
                    gR (patch (insert i M) x z) := by
                refine Finset.sum_congr rfl fun z hz => ?_
                have hzi : z i = true := (Finset.mem_filter.mp hz).2
                congr 1; funext j; simp only [patch, Finset.mem_insert]
                by_cases hji : j = i
                · subst hji; simp [hiM, hzi]
                · simp [hji]
              have h2' : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ¬z i = true),
                    gR (patch M (Function.update x i true) z) =
                  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = true),
                    gR (patch (insert i M) x z) := by
                refine Finset.sum_bij (fun z _ => flipCoord i z) ?_ ?_ ?_ ?_
                · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipCoord] at hz ⊢
                  have hzf : z i = false := by cases h : z i <;> simp_all
                  simp [hzf]
                · intro z1 _ z2 _ heq
                  have : flipCoord i (flipCoord i z1) = flipCoord i (flipCoord i z2) := by rw [heq]
                  simpa [flipCoord, Function.update_idem] using this
                · intro z hz
                  refine ⟨flipCoord i z, ?_, by simp [flipCoord, Function.update_idem]⟩
                  have hzt : z i = true := (Finset.mem_filter.mp hz).2
                  simp [flipCoord, hzt]
                · intro z hz
                  have hzf : z i = false := by
                    have := (Finset.mem_filter.mp hz).2
                    cases h : z i <;> simp_all
                  congr 1; funext j; simp only [patch, Finset.mem_insert, flipCoord]
                  by_cases hji : j = i
                  · subst hji; simp [hiM, hzf]
                  · simp [hji]
              rw [h1, h2']; ring
            linarith
          rw [hsum_split, hf0, hf1]; ring
        have hKM_delta : ∀ x, KM M delta x =
            KM M gR (Function.update x i true) - KM M gR (Function.update x i false) := by
          intro x
          unfold KM delta
          rw [Finset.sum_sub_distrib, sub_div]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun z _ => ?_
            congr 1; funext j; simp only [patch]
            by_cases hji : j = i
            · subst hji; simp [hiM]
            · simp [patch, hji]
          · congr 1; refine Finset.sum_congr rfl fun z _ => ?_
            congr 1; funext j; simp only [patch]
            by_cases hji : j = i
            · subst hji; simp [hiM]
            · simp [patch, hji]
        have hflip_Emu : ∀ φ : (Fin n → Bool) → ℝ,
            Emu φ = Emu (fun x => (φ (Function.update x i false) + φ (Function.update x i true)) / 2) := by
          intro φ
          unfold Emu
          have hpair : ∑ x : Fin n → Bool, φ x = ∑ x : Fin n → Bool, φ (flipCoord i x) := by
            refine Fintype.sum_bijective (flipCoord i) (Function.Involutive.bijective fun x => by
              simp [flipCoord, Function.update_idem]) _ _ fun x => by
                simp [flipCoord, Function.update_idem]
          have hadd : ∑ x : Fin n → Bool, (φ x + φ (flipCoord i x)) =
              ∑ x : Fin n → Bool, (φ (Function.update x i false) + φ (Function.update x i true)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            cases hx : x i
            · have h1 : Function.update x i false = x := by
                funext j; by_cases hji : j = i <;> simp [hji, hx]
              have h2 : flipCoord i x = Function.update x i true := by simp [flipCoord, hx]
              rw [h1, h2]
            · have h1 : Function.update x i true = x := by
                funext j; by_cases hji : j = i <;> simp [hji, hx]
              have h2 : flipCoord i x = Function.update x i false := by simp [flipCoord, hx]
              rw [h1, h2, add_comm]
          rw [← Finset.sum_div, ← hadd, Finset.sum_add_distrib, ← hpair]
          ring
        rw [hflip_Emu (fun x => (KM M gR x) ^ 2), ← Emu_sub, ← Emu_mul_const]
        refine congrArg Emu (funext fun x => ?_)
        rw [hKM_ins, hKM_delta]
        ring
      have hrew : ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M),
            (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) *
              (Emu (fun x => (KM M gR x) ^ 2) - Emu (fun x => (KM (insert i M) gR x) ^ 2)) =
          (1 / 4) * ∑ M : Finset (Fin n), setWeight (1 - t) M * Emu (fun x => (KM (M \ {i}) delta x) ^ 2) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun M : Finset (Fin n) => i ∉ M)]
        have hpair : ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => ¬i ∉ M),
              (1 / 4) * (setWeight (1 - t) M * Emu (fun x => (KM (M \ {i}) delta x) ^ 2)) =
            ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M),
              (1 / 4) * (setWeight (1 - t) (insert i M) * Emu (fun x => (KM M delta x) ^ 2)) := by
          refine Finset.sum_bij (fun M _ => M.erase i) ?_ ?_ ?_ ?_
          · intro M _; simp
          · intro M1 hM1 M2 hM2 heq
            have hi1 : i ∈ M1 := by simpa using (Finset.mem_filter.mp hM1).2
            have hi2 : i ∈ M2 := by simpa using (Finset.mem_filter.mp hM2).2
            rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
          · intro M hM
            have hi : i ∉ M := (Finset.mem_filter.mp hM).2
            exact ⟨insert i M, by simp, Finset.erase_insert hi⟩
          · intro M hM
            have hi : i ∈ M := by simpa using (Finset.mem_filter.mp hM).2
            rw [Finset.insert_erase hi, Finset.sdiff_singleton_eq_erase]
        rw [hpair, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M hM => ?_
        have hiM : i ∉ M := (Finset.mem_filter.mp hM).2
        have hsdiff : M \ {i} = M := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hiM]
        rw [hdiff_eq M hiM, hsdiff, hweight_prod, hweight_prod]
        have hp1 : (∏ j : Fin n, if j ∈ M then 1 - t else t) =
            t * (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp [hiM]
        have hp2 : (∏ j : Fin n, if j ∈ insert i M then 1 - t else t) =
            (1 - t) * (∏ j ∈ Finset.univ.erase i, if j ∈ M then 1 - t else t) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [Finset.mem_insert, true_or, ite_true]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji]
        rw [hp1, hp2]
        ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hhc := hypercontractive_sdiff ({i} : Finset (Fin n)) (h := 1 - t) (by linarith) (by linarith) delta
      have hsub2 : 2 - (1 - t) = 1 + t := by ring
      rw [hsub2] at hhc
      refine le_trans hhc ?_
      -- Evaluate KM {i}ᶜ (|delta|^(1+t)) x = coordInf g i
      have hdelta_pow : ∀ y, |delta y| ^ (1 + t) = if g y ≠ g (flipCoord i y) then 1 else 0 := by
        intro y
        have ht1p : 1 + t ≠ 0 := by linarith
        have hyeq : y = Function.update y i (y i) := (Function.update_eq_self i y).symm
        cases hy : y i
        · have hyf : g y = g (Function.update y i false) := congrArg g (by rw [← hy]; exact hyeq)
          have hyt : g (flipCoord i y) = g (Function.update y i true) :=
            congrArg g (by simp [flipCoord, hy])
          rw [hyf, hyt]
          simp only [delta, gR]
          cases g (Function.update y i true) <;> cases g (Function.update y i false) <;>
            simp [Real.zero_rpow ht1p]
        · have hyt : g y = g (Function.update y i true) := congrArg g (by rw [← hy]; exact hyeq)
          have hyf : g (flipCoord i y) = g (Function.update y i false) :=
            congrArg g (by simp [flipCoord, hy])
          rw [hyt, hyf]
          simp only [delta, gR]
          cases g (Function.update y i true) <;> cases g (Function.update y i false) <;>
            simp [Real.zero_rpow ht1p]
      have hKM_const : ∀ x, KM ({i} : Finset (Fin n))ᶜ (fun y => |delta y| ^ (1 + t)) x = coordInf g i := by
        intro x
        simp only [hdelta_pow]
        unfold KM coordInf Emu
        congr 1
        have hinv : ∀ z, (if g (patch ({i} : Finset (Fin n))ᶜ x z) ≠
              g (flipCoord i (patch ({i} : Finset (Fin n))ᶜ x z)) then (1 : ℝ) else 0) =
            if g (Function.update z i (x i)) ≠ g (flipCoord i (Function.update z i (x i))) then 1 else 0 := by
          intro z
          have hp : patch ({i} : Finset (Fin n))ᶜ x z = Function.update z i (x i) := by
            funext j; by_cases hji : j = i <;> simp [patch, hji]
          rw [hp]
        simp only [hinv]
        -- Function.update z i (x i) doesn't change whether g y ≠ g (flipCoord i y)
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases heq : z i = x i
        · have : Function.update z i (x i) = z := by rw [← heq, Function.update_eq_self]
          rw [this]
        · have hflip : Function.update z i (x i) = flipCoord i z := by
            funext j
            by_cases hji : j = i
            · subst hji; cases hz : z j <;> cases hx : x j <;> simp_all [flipCoord]
            · simp [flipCoord, hji]
          rw [hflip]
          have hff : flipCoord i (flipCoord i z) = z := by simp [flipCoord, Function.update_idem]
          rw [hff]
          by_cases hne : g z ≠ g (flipCoord i z)
          · simp [hne, Ne.symm hne]
          · simp only [ne_eq, not_not] at hne; simp [hne]
      simp only [hKM_const]
      rw [Emu_const]
    have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
    refine le_trans hsum_i ?_
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi0 : 0 ≤ coordInf g i := coordInf_nonneg g i
    by_cases hiz : coordInf g i = 0
    · rw [hiz, Real.zero_rpow (by positivity), zero_mul]
    · have hipos : 0 < coordInf g i := lt_of_le_of_ne hi0 (Ne.symm hiz)
      have hexp_eq : 2 / (1 + t) = 1 + (1 - t) / (1 + t) := by
        have : 1 + t ≠ 0 := by linarith
        field_simp [this]; ring
      rw [hexp_eq, Real.rpow_add hipos, Real.rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ hi0
      have h1 : (coordInf g i) ^ ((1 - t) / (1 + t)) ≤ Istar ^ ((1 - t) / (1 + t)) :=
        Real.rpow_le_rpow hi0 (hImax i) (div_nonneg (by linarith) (by linarith))
      have h2 : Istar ^ ((1 - t) / (1 + t)) ≤ Istar ^ ((1 - t) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_ge hIpos (le_of_lt hIlt) ?_
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      exact le_trans h1 h2
  -- Apply antitoneOn_of_deriv_nonpos to Ψ(t) = V(t) - (S_inf / (2 * log(1/Istar))) * Istar^((1-t)/2)
  let C := S_inf / (2 * Real.log (1 / Istar))
  let Ψ : ℝ → ℝ := fun t => V t - C * Istar ^ ((1 - t) / 2)
  have hderiv_Ψ : ∀ t : ℝ, HasDerivAt Ψ
      (deriv V t - (1 / 4) * S_inf * Istar ^ ((1 - t) / 2)) t := by
    intro t
    have hV_d : HasDerivAt V (deriv V t) t := by
      have h := hderiv_V t
      rwa [h.deriv]
    have hpow_d : HasDerivAt (fun s : ℝ => Istar ^ ((1 - s) / 2))
        (Istar ^ ((1 - t) / 2) * Real.log Istar * (-1 / 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ => (1 - s) / 2) (-1 / 2) t := by
        have := ((hasDerivAt_id' t).const_sub 1).div_const 2
        exact this.congr_deriv (by ring)
      exact (hlin.const_rpow hIpos).congr_deriv (by ring)
    have hC_d : HasDerivAt (fun s : ℝ => C * Istar ^ ((1 - s) / 2))
        ((1 / 4) * S_inf * Istar ^ ((1 - t) / 2)) t := by
      refine (hpow_d.const_mul C).congr_deriv ?_
      have hlog_neg : Real.log Istar = -Real.log (1 / Istar) := by
        rw [Real.log_div one_ne_zero (ne_of_gt hIpos), Real.log_one, zero_sub, neg_neg]
      simp only [C, hlog_neg]
      field_simp [ne_of_gt hlog_pos]
      ring
    exact hV_d.sub hC_d
  have hanti : AntitoneOn Ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t _ => (hderiv_Ψ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv_Ψ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv_Ψ t).deriv]
      linarith [hV'_le t (interior_subset ht)]
  have h01 : Ψ 1 ≤ Ψ 0 := hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  dsimp only [Ψ] at h01
  rw [hV0, hV1] at h01
  have h10 : Istar ^ ((1 - (1 : ℝ)) / 2) = 1 := by simp
  have h00 : 0 ≤ Istar ^ ((1 - (0 : ℝ)) / 2) := Real.rpow_nonneg (le_of_lt hIpos) _
  have hC0 : 0 ≤ C := div_nonneg hS_nonneg (by positivity)
  rw [h10, mul_one] at h01
  nlinarith


-- PART 2
lemma flipCoord_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flipCoord i) := by
  intro x; simp [flipCoord, Function.update_idem]

/-- Bernoulli union identity: union of independent `M_{p₁}` and `M_{p₂}` has law `M_{p₁+p₂-p₁p₂}`. -/
lemma setWeight_union_sum : ∀ (n : ℕ) (p₁ p₂ : ℝ) (Φ : Finset (Fin n) → ℝ),
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), setWeight p₁ A * setWeight p₂ B * Φ (A ∪ B) =
      ∑ C : Finset (Fin n), setWeight (p₁ + p₂ - p₁ * p₂) C * Φ C
  | 0, p₁, p₂, Φ => by
      simp only [Fintype.sum_unique, setWeight]
      have hdef : (default : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
      have hunion : (default : Finset (Fin 0)) ∪ default = default := by rw [hdef]; simp
      rw [hunion, hdef]; simp
  | n + 1, p₁, p₂, Φ => by
      let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
      let Φ0 : Finset (Fin n) → ℝ := fun C => Φ (C.map emb)
      let Φ1 : Finset (Fin n) → ℝ := fun C => Φ (insert 0 (C.map emb))
      rw [← Equiv.sum_comp (finsetSplit n).symm]
      simp only [finsetSplit, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool,
        Bool.false_eq_true, ite_true, ite_false]
      have hinner : ∀ (b1 : Bool) (A' : Finset (Fin n)),
          ∑ B : Finset (Fin (n + 1)),
              setWeight p₁ (if b1 then insert 0 (A'.map emb) else A'.map emb) * setWeight p₂ B *
                Φ ((if b1 then insert 0 (A'.map emb) else A'.map emb) ∪ B) =
            ∑ B' : Finset (Fin n),
              (setWeight p₁ (if b1 then insert 0 (A'.map emb) else A'.map emb) * (p₂ * setWeight p₂ B') *
                Φ1 (A' ∪ B') +
               setWeight p₁ (if b1 then insert 0 (A'.map emb) else A'.map emb) * ((1 - p₂) * setWeight p₂ B') *
                (if b1 then Φ1 (A' ∪ B') else Φ0 (A' ∪ B'))) := by
        intro b1 A'
        rw [← Equiv.sum_comp (finsetSplit n).symm]
        simp only [finsetSplit, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool,
          Bool.false_eq_true, ite_true, ite_false, setWeight_succ_true, setWeight_succ_false]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B' _ => ?_
        have hmap_u : A'.map emb ∪ B'.map emb = (A' ∪ B').map emb := by
          ext i; simp only [Finset.mem_union, Finset.mem_map]
          constructor
          · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
            · exact ⟨a, Or.inl ha, rfl⟩
            · exact ⟨a, Or.inr ha, rfl⟩
          · rintro ⟨a, ha | ha, rfl⟩
            · exact Or.inl ⟨a, ha, rfl⟩
            · exact Or.inr ⟨a, ha, rfl⟩
        cases b1
        · simp only [Bool.false_eq_true, ite_false, Φ0, Φ1]
          have h1 : A'.map emb ∪ insert 0 (B'.map emb) = insert 0 ((A' ∪ B').map emb) := by
            rw [Finset.union_insert, hmap_u]
          rw [h1, hmap_u]
        · simp only [ite_true, Φ1]
          have h1 : insert 0 (A'.map emb) ∪ insert 0 (B'.map emb) = insert 0 ((A' ∪ B').map emb) := by
            rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem, hmap_u]
          have h2 : insert 0 (A'.map emb) ∪ B'.map emb = insert 0 ((A' ∪ B').map emb) := by
            rw [Finset.insert_union, hmap_u]
          rw [h1, h2]
      have h1 : ∑ A' : Finset (Fin n), ∑ B : Finset (Fin (n + 1)),
            setWeight p₁ (insert 0 (A'.map emb)) * setWeight p₂ B *
              Φ (insert 0 (A'.map emb) ∪ B) =
          ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
            (setWeight p₁ (insert 0 (A'.map emb)) * (p₂ * setWeight p₂ B') * Φ1 (A' ∪ B') +
             setWeight p₁ (insert 0 (A'.map emb)) * ((1 - p₂) * setWeight p₂ B') * Φ1 (A' ∪ B')) :=
        Finset.sum_congr rfl fun A' _ => by simpa using hinner true A'
      have h0 : ∑ A' : Finset (Fin n), ∑ B : Finset (Fin (n + 1)),
            setWeight p₁ (A'.map emb) * setWeight p₂ B *
              Φ (A'.map emb ∪ B) =
          ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
            (setWeight p₁ (A'.map emb) * (p₂ * setWeight p₂ B') * Φ1 (A' ∪ B') +
             setWeight p₁ (A'.map emb) * ((1 - p₂) * setWeight p₂ B') * Φ0 (A' ∪ B')) :=
        Finset.sum_congr rfl fun A' _ => by simpa using hinner false A'
      rw [h1, h0]
      simp only [emb, setWeight_succ_true, setWeight_succ_false]
      -- Combine terms for Φ1 and Φ0 and apply IH
      have hcomb :
          (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
              (p₁ * setWeight p₁ A' * (p₂ * setWeight p₂ B') * Φ1 (A' ∪ B') +
               p₁ * setWeight p₁ A' * ((1 - p₂) * setWeight p₂ B') * Φ1 (A' ∪ B'))) +
          (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
              ((1 - p₁) * setWeight p₁ A' * (p₂ * setWeight p₂ B') * Φ1 (A' ∪ B') +
               (1 - p₁) * setWeight p₁ A' * ((1 - p₂) * setWeight p₂ B') * Φ0 (A' ∪ B'))) =
          (p₁ + p₂ - p₁ * p₂) * (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
              setWeight p₁ A' * setWeight p₂ B' * Φ1 (A' ∪ B')) +
          (1 - (p₁ + p₂ - p₁ * p₂)) * (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
              setWeight p₁ A' * setWeight p₂ B' * Φ0 (A' ∪ B')) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun B' _ => ?_
        ring
      rw [hcomb, setWeight_union_sum n p₁ p₂ Φ1, setWeight_union_sum n p₁ p₂ Φ0]
      rw [← Equiv.sum_comp (finsetSplit n).symm]
      simp only [finsetSplit, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool,
        Bool.false_eq_true, ite_true, ite_false, setWeight_succ_true, setWeight_succ_false,
        Φ0, Φ1, Finset.mul_sum]
      congr 1 <;> (refine Finset.sum_congr rfl fun C _ => ?_; ring)

/-- Halving identity: sampling `M ~ M_{2h}` then uniform `T ⊆ M` gives `T ~ M_h`. -/
lemma setWeight_halving {n : ℕ} (h : ℝ) (Φ : Finset (Fin n) → ℝ) :
    ∑ M : Finset (Fin n), setWeight (2 * h) M * ((∑ T ∈ M.powerset, Φ T) / (2 : ℝ) ^ M.card) =
      ∑ T : Finset (Fin n), setWeight h T * Φ T := by
  have hrew : ∑ M : Finset (Fin n), setWeight (2 * h) M * ((∑ T ∈ M.powerset, Φ T) / (2 : ℝ) ^ M.card) =
      ∑ M : Finset (Fin n), ∑ T : Finset (Fin n),
        if T ⊆ M then setWeight (2 * h) M / (2 : ℝ) ^ M.card * Φ T else 0 := by
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [mul_div_assoc', ← div_mul_eq_mul_div, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T; simp
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hT : ∑ M : Finset (Fin n), (if T ⊆ M then setWeight (2 * h) M / (2 : ℝ) ^ M.card * Φ T else 0) =
      (∑ R ∈ Tᶜ.powerset, h ^ (T.card + R.card) * (1 - 2 * h) ^ (n - (T.card + R.card))) * Φ T := by
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_bij (fun M _ => M \ T) ?_ ?_ ?_ ?_
    · intro M _; simp [Finset.subset_compl_iff_disjoint_left, disjoint_sdiff_self_right]
    · intro M1 hM1 M2 hM2 heq
      have h1 : T ⊆ M1 := (Finset.mem_filter.mp hM1).2
      have h2 : T ⊆ M2 := (Finset.mem_filter.mp hM2).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro R hR
      have hRc : R ⊆ Tᶜ := Finset.mem_powerset.mp hR
      have hdisj : Disjoint T R := Finset.subset_compl_iff_disjoint_left.mp hRc
      exact ⟨T ∪ R, by simp, Finset.union_sdiff_cancel_left hdisj⟩
    · intro M hM
      have hTM : T ⊆ M := (Finset.mem_filter.mp hM).2
      have hcard : T.card + (M \ T).card = M.card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hTM]
      rw [hcard]
      unfold setWeight
      have h2 : (2 : ℝ) ^ M.card ≠ 0 := by positivity
      rw [mul_pow]
      field_simp [h2]
  rw [hT]
  congr 1
  have hfact : ∑ R ∈ Tᶜ.powerset, h ^ (T.card + R.card) * (1 - 2 * h) ^ (n - (T.card + R.card)) =
      h ^ T.card * ∑ R ∈ Tᶜ.powerset, (∏ _i ∈ R, h) * (∏ _i ∈ Tᶜ \ R, (1 - 2 * h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    have hRc : R ⊆ Tᶜ := Finset.mem_powerset.mp hR
    have hcard_c : Tᶜ.card = n - T.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hsub : (Tᶜ \ R).card = n - (T.card + R.card) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRc, hcard_c]; omega
    simp only [Finset.prod_const, hsub, pow_add]
    ring
  rw [hfact, ← Finset.prod_add]
  have h1 : (∏ _i ∈ Tᶜ, (h + (1 - 2 * h))) = (1 - h) ^ (n - T.card) := by
    have : h + (1 - 2 * h) = 1 - h := by ring
    simp [this, Finset.card_compl, Fintype.card_fin]
  rw [h1]
  rfl

/-- Elementary log-sum inequality via `log x ≤ x - 1`. -/
lemma log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, 0 < a i → 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA0 : 0 ≤ A := Finset.sum_nonneg ha
  have hB0 : 0 ≤ B := Finset.sum_nonneg hb
  by_cases hAz : A = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hAz
    have hrhs : ∑ i ∈ s, a i * Real.log (a i / b i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [ha0 i hi]
    rw [hAz, zero_mul, hrhs]
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
    have hBpos : 0 < B := by
      by_contra hle
      have hle' : B ≤ 0 := le_of_not_gt hle
      have hBz : B = 0 := le_antisymm hle' hB0
      have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hBz
      have ha0 : ∀ i ∈ s, a i = 0 := fun i hi => by
        by_contra hne
        have hpos := hab i hi (lt_of_le_of_ne (ha i hi) (Ne.symm hne))
        linarith [hb0 i hi]
      exact hAz (Finset.sum_eq_zero ha0)
    have hterm : ∀ i ∈ s,
        a i * Real.log (A / B) - a i * Real.log (a i / b i) ≤ (A / B) * b i - a i := by
      intro i hi
      by_cases hai : a i = 0
      · rw [hai, zero_mul, zero_mul, sub_zero, sub_zero]
        exact mul_nonneg (div_nonneg hA0 (le_of_lt hBpos)) (hb i hi)
      · have haipos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
        have hbipos : 0 < b i := hab i hi haipos
        have hratio_pos : 0 < (A * b i) / (B * a i) := by positivity
        have hlog_eq : Real.log (A / B) - Real.log (a i / b i) = Real.log ((A * b i) / (B * a i)) := by
          rw [Real.log_div (ne_of_gt hApos) (ne_of_gt hBpos),
              Real.log_div (ne_of_gt haipos) (ne_of_gt hbipos),
              Real.log_div (by positivity) (by positivity),
              Real.log_mul (ne_of_gt hApos) (ne_of_gt hbipos),
              Real.log_mul (ne_of_gt hBpos) (ne_of_gt haipos)]
          ring
        have hineq := Real.log_le_sub_one_of_pos hratio_pos
        have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt haipos)
        have hrhs_eq : a i * ((A * b i) / (B * a i) - 1) = (A / B) * b i - a i := by
          field_simp [ne_of_gt haipos, ne_of_gt hBpos]
        rw [← mul_sub, hlog_eq]
        linarith [hmul, hrhs_eq]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hcancel : A / B * B - A = 0 := by field_simp [ne_of_gt hBpos]; ring
    linarith [hsum, hcancel]

section FixedSet

variable {n : ℕ} (A : Finset (Fin n → Bool))

/-- Uniform expectation over `A ⊆ {0, 1}^n` (`ν = p⁻¹ f μ`). -/
noncomputable def Enu (φ : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x ∈ A, φ x) / (A.card : ℝ)

/-- Canonical representative of coordinates outside `M` (zeroing coordinates inside `M`). -/
def restrictOut (M : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ M then false else x i

lemma restrictOut_eq_iff (M : Finset (Fin n)) (x y : Fin n → Bool) :
    restrictOut M y = restrictOut M x ↔ ∀ i, i ∉ M → y i = x i := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [restrictOut, hi] using this
  · intro h
    funext i
    simp only [restrictOut]
    split_ifs with hi
    · rfl
    · exact h i hi

/-- Fiber of `A` through `x` varying coordinates in `M`. -/
def fib (M : Finset (Fin n)) (x : Fin n → Bool) : Finset (Fin n → Bool) :=
  A.filter fun y => restrictOut M y = restrictOut M x

/-- Fiber size `N(M, x)`. -/
def fibCard (M : Finset (Fin n)) (x : Fin n → Bool) : ℕ :=
  (fib A M x).card

lemma mem_fib_self {M : Finset (Fin n)} {x : Fin n → Bool} (hx : x ∈ A) :
    x ∈ fib A M x := by simp [fib, hx]

lemma fibCard_pos {M : Finset (Fin n)} {x : Fin n → Bool} (hx : x ∈ A) :
    0 < fibCard A M x := Finset.card_pos.mpr ⟨x, mem_fib_self A hx⟩

lemma fib_eq_of_mem {M : Finset (Fin n)} {x y : Fin n → Bool} (hy : y ∈ fib A M x) :
    fib A M y = fib A M x := by
  have h := (Finset.mem_filter.mp hy).2
  ext z; simp [fib, h]

/-- Entropy deficiency `R(M) = |M| log 2 - H_ν(x_M | x_{Mᶜ})`. -/
noncomputable def R (M : Finset (Fin n)) : ℝ :=
  (M.card : ℝ) * Real.log 2 - Enu A (fun x => Real.log (fibCard A M x : ℝ))

/-- `g(M) = R(M) - ∑_{i ∈ M} (R(M) - R(M \ {i}))`. -/
noncomputable def gR (M : Finset (Fin n)) : ℝ :=
  R A M - ∑ i ∈ M, (R A M - R A (M.erase i))

/-- Boundary total influence ratio `B = (1 / |A|) ∑_i |{x ∈ A : x^⊕i ∉ A}|`. -/
noncomputable def B_val : ℝ :=
  ∑ i : Fin n, Enu A (fun x => if flipCoord i x ∉ A then (1 : ℝ) else 0)

/-- `U_j = 2^j E_{M ~ M_{2^{-j}}}[R(M)]`. -/
noncomputable def U_val (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * ∑ M : Finset (Fin n), setWeight ((2 : ℝ) ^ (-(j : ℤ))) M * R A M

/-- `Δ_h = E_{M ~ M_h}[g(M)]`. -/
noncomputable def Delta_val (h : ℝ) : ℝ :=
  ∑ M : Finset (Fin n), setWeight h M * gR A M

/-- Conditional mean `u_i(M, x) = E_ν[sign(x_i) | x_{[n] \ (M ∪ {i})}]`. -/
noncomputable def u_val (M : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  if fibCard A (insert i M) x = 0 then 0
  else (∑ y ∈ fib A (insert i M) x, sign (y i)) / (fibCard A (insert i M) x : ℝ)

/-- `ū_i(x) = E_{M ~ M_h}[u_i(M, x)]`. -/
noncomputable def ubar (h : ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  ∑ M : Finset (Fin n), setWeight h M * u_val A M i x

/-- `F_j = ∑_i E_{M ~ M_{2^{-j}}, ν}[u_i(M, x)^2]`. -/
noncomputable def F_val (j : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ M : Finset (Fin n),
    setWeight ((2 : ℝ) ^ (-(j : ℤ))) M * Enu A (fun x => (u_val A M i x) ^ 2)

lemma R_empty (_hA : A.Nonempty) : R A ∅ = 0 := by
  unfold R Enu
  have h1 : ∀ x ∈ A, fibCard A ∅ x = 1 := by
    intro x hx
    have hfib : fib A ∅ x = {x} := by
      ext y
      simp only [fib, Finset.mem_filter, Finset.mem_singleton, restrictOut_eq_iff,
        Finset.notMem_empty, not_false_eq_true, forall_const]
      constructor
      · rintro ⟨_, h⟩; funext i; exact h i
      · rintro rfl; exact ⟨hx, fun _ => rfl⟩
    simp [fibCard, hfib]
  have hsum : ∑ x ∈ A, Real.log (fibCard A ∅ x : ℝ) = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [h1 x hx]
  simp [hsum]

lemma R_univ (hA : A.Nonempty) :
    R A Finset.univ = Real.log ((2 : ℝ) ^ n / (A.card : ℝ)) := by
  unfold R Enu
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have h1 : ∀ x ∈ A, fibCard A Finset.univ x = A.card := by
    intro x _
    have hfib : fib A Finset.univ x = A := by
      ext y; simp [fib, restrictOut_eq_iff]
    simp [fibCard, hfib]
  have hsum : ∑ x ∈ A, Real.log (fibCard A Finset.univ x : ℝ) =
      (A.card : ℝ) * Real.log (A.card : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx => by rw [h1 x hx], Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ (ne_of_gt hApos), Finset.card_univ, Fintype.card_fin]
  rw [Real.log_div (by positivity) (ne_of_gt hApos), Real.log_pow]

lemma R_singleton (hA : A.Nonempty) (i : Fin n) :
    R A {i} = Real.log 2 * Enu A (fun x => if flipCoord i x ∉ A then (1 : ℝ) else 0) := by
  unfold R Enu
  have hcard : ∀ x ∈ A,
      Real.log (fibCard A {i} x : ℝ) = if flipCoord i x ∉ A then 0 else Real.log 2 := by
    intro x hx
    by_cases hfl : flipCoord i x ∈ A
    · have hfib : fib A {i} x = {x, flipCoord i x} := by
        ext y
        simp only [fib, Finset.mem_filter, restrictOut_eq_iff, Finset.mem_singleton,
          Finset.mem_insert]
        constructor
        · rintro ⟨hy, heq⟩
          by_cases hxi : y i = x i
          · left; funext j; by_cases hji : j = i
            · subst hji; exact hxi
            · exact heq j hji
          · right; funext j; by_cases hji : j = i
            · subst hji; cases hyi : y j <;> cases hxj : x j <;> simp_all [flipCoord]
            · simp [flipCoord, hji, heq j hji]
        · rintro (rfl | rfl)
          · exact ⟨hx, fun _ _ => rfl⟩
          · exact ⟨hfl, fun j hji => by simp [flipCoord, hji]⟩
      have hne : x ≠ flipCoord i x := by
        intro h; have := congrFun h i; simp [flipCoord] at this
      have hc : fibCard A {i} x = 2 := by
        simp [fibCard, hfib, Finset.card_pair hne]
      simp [hfl, hc]
    · have hfib : fib A {i} x = {x} := by
        ext y
        simp only [fib, Finset.mem_filter, restrictOut_eq_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hy, heq⟩
          by_cases hxi : y i = x i
          · funext j; by_cases hji : j = i
            · subst hji; exact hxi
            · exact heq j hji
          · exfalso; apply hfl
            have : y = flipCoord i x := by
              funext j; by_cases hji : j = i
              · subst hji; cases hyi : y j <;> cases hxj : x j <;> simp_all [flipCoord]
              · simp [flipCoord, hji, heq j hji]
            exact this ▸ hy
        · rintro rfl; exact ⟨hx, fun _ _ => rfl⟩
      have hc : fibCard A {i} x = 1 := by simp [fibCard, hfib]
      simp [hfl, hc]
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [Finset.card_singleton, Nat.cast_one, one_mul]
  rw [Finset.sum_congr rfl hcard]
  have hsplit : ∑ x ∈ A, (if flipCoord i x ∉ A then (0 : ℝ) else Real.log 2) =
      (A.card : ℝ) * Real.log 2 - Real.log 2 * ∑ x ∈ A, (if flipCoord i x ∉ A then (1 : ℝ) else 0) := by
    have h1 : (A.card : ℝ) * Real.log 2 = ∑ _x ∈ A, Real.log 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  field_simp [ne_of_gt hApos]
  ring

/-- Submodularity of `R`: enlarging `M` decreases marginal `R(M) - R(M \ {i})`. -/
lemma R_submod {M₁ M₂ : Finset (Fin n)} {i : Fin n} (hsub : M₁ ⊆ M₂) (hi : i ∈ M₁) :
    R A M₂ - R A (M₂.erase i) ≤ R A M₁ - R A (M₁.erase i) := by
  by_cases hAe : A = ∅
  · subst hAe
    have h1 : ((M₁.erase i).card : ℝ) + 1 = (M₁.card : ℝ) := by exact_mod_cast Finset.card_erase_add_one hi
    have h2 : ((M₂.erase i).card : ℝ) + 1 = (M₂.card : ℝ) := by exact_mod_cast Finset.card_erase_add_one (hsub hi)
    simp only [R, Enu, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, div_zero, sub_zero]
    rw [← h1, ← h2]
    exact le_of_eq (by ring)
  · have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hAe).card_pos
    have hi2 : i ∈ M₂ := hsub hi
    -- Rewrite R(M) - R(M.erase i) = log 2 + (1/|A|) * ∑_{x ∈ A} log(fibCard (M.erase i) x / fibCard M x)
    have hdiff : ∀ (M : Finset (Fin n)), i ∈ M →
        R A M - R A (M.erase i) =
          Real.log 2 + (∑ x ∈ A, Real.log ((fibCard A (M.erase i) x : ℝ) / (fibCard A M x : ℝ))) / (A.card : ℝ) := by
      intro M hiM
      unfold R Enu
      have hc : (M.card : ℝ) - ((M.erase i).card : ℝ) = 1 := by
        have := Finset.card_erase_add_one hiM
        linarith [show ((M.erase i).card : ℝ) + 1 = (M.card : ℝ) by exact_mod_cast this]
      have hlog : ∑ x ∈ A, Real.log ((fibCard A (M.erase i) x : ℝ) / (fibCard A M x : ℝ)) =
          (∑ x ∈ A, Real.log (fibCard A (M.erase i) x : ℝ)) -
          (∑ x ∈ A, Real.log (fibCard A M x : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        exact Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt (fibCard_pos A hx)))
          (Nat.cast_ne_zero.mpr (ne_of_gt (fibCard_pos A hx)))
      rw [hlog, sub_div]
      calc (M.card : ℝ) * Real.log 2 - (∑ x ∈ A, Real.log (fibCard A M x : ℝ)) / (A.card : ℝ) -
            ((M.erase i).card * Real.log 2 - (∑ x ∈ A, Real.log (fibCard A (M.erase i) x : ℝ)) / (A.card : ℝ))
          = ((M.card : ℝ) - (M.erase i).card) * Real.log 2 +
            ((∑ x ∈ A, Real.log (fibCard A (M.erase i) x : ℝ)) / (A.card : ℝ) -
             (∑ x ∈ A, Real.log (fibCard A M x : ℝ)) / (A.card : ℝ)) := by ring
        _ = Real.log 2 + _ := by rw [hc, one_mul]
    rw [hdiff M₂ hi2, hdiff M₁ hi]
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ (le_of_lt hApos)) _
    -- Partition A by restrictOut M₂ into fibers F
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrictOut M₂) (t := A.image (restrictOut M₂))
          (fun x hx => Finset.mem_image_of_mem _ hx),
        ← Finset.sum_fiberwise_of_maps_to (g := restrictOut M₂) (t := A.image (restrictOut M₂))
          (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_le_sum fun c hc => ?_
    let F := A.filter fun x => restrictOut M₂ x = c
    -- Within F, partition by restrictOut M₁ into subfibers F_d
    let D := F.image (restrictOut M₁)
    let subF : (Fin n → Bool) → Finset (Fin n → Bool) := fun d => F.filter fun x => restrictOut M₁ x = d
    have hsubF_eq : ∀ d ∈ D, ∀ x ∈ subF d, fib A M₁ x = subF d := by
      intro d _ x hx
      have h1 : restrictOut M₁ x = d := (Finset.mem_filter.mp hx).2
      have h2 : restrictOut M₂ x = c := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      ext y
      simp only [fib, subF, F, Finset.mem_filter, h1]
      constructor
      · rintro ⟨hyA, hy1⟩
        refine ⟨⟨hyA, ?_⟩, hy1⟩
        rw [← h2, restrictOut_eq_iff]
        intro j hj2
        exact (restrictOut_eq_iff M₁ x y).mp (hy1.trans h1.symm) j (fun hj1 => hj2 (hsub hj1))
      · rintro ⟨⟨hyA, _⟩, hy1⟩; exact ⟨hyA, hy1⟩
    have hF_eq : ∀ x ∈ F, fib A M₂ x = F := by
      intro x hx
      have h2 : restrictOut M₂ x = c := (Finset.mem_filter.mp hx).2
      ext y; simp [fib, F, h2]
    -- Count false/true on coordinate i in F and in each subF d
    let a0 : (Fin n → Bool) → ℝ := fun d => ((subF d).filter fun x => x i = false).card
    let a1 : (Fin n → Bool) → ℝ := fun d => ((subF d).filter fun x => x i = true).card
    let tot : (Fin n → Bool) → ℝ := fun d => (subF d).card
    have htot_eq : ∀ d ∈ D, tot d = a0 d + a1 d := by
      intro d _
      have := Finset.card_filter_add_card_filter_not (s := subF d) (p := fun x : Fin n → Bool => x i = false)
      have hneg : (subF d).filter (fun x => ¬x i = false) = (subF d).filter (fun x => x i = true) := by
        ext x; cases x i <;> simp
      rw [hneg] at this
      simp only [tot, a0, a1]
      exact_mod_cast this.symm
    have hsum_a0 : ∑ d ∈ D, a0 d = ((F.filter fun x => x i = false).card : ℝ) := by
      have hnat : ∑ d ∈ D, ((subF d).filter fun x => x i = false).card = (F.filter fun x => x i = false).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := restrictOut M₁) (t := D)
          (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp [subF]; tauto
      simp only [a0]; exact_mod_cast hnat
    have hsum_a1 : ∑ d ∈ D, a1 d = ((F.filter fun x => x i = true).card : ℝ) := by
      have hnat : ∑ d ∈ D, ((subF d).filter fun x => x i = true).card = (F.filter fun x => x i = true).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := restrictOut M₁) (t := D)
          (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp [subF]; tauto
      simp only [a1]; exact_mod_cast hnat
    have hsum_tot : ∑ d ∈ D, tot d = (F.card : ℝ) := by
      have hnat : ∑ d ∈ D, (subF d).card = F.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := restrictOut M₁) (t := D)
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.card_eq_sum_ones]
      simp only [tot]; exact_mod_cast hnat
    -- Evaluate LHS on F
    have hlhs_F : ∑ x ∈ F, Real.log ((fibCard A (M₂.erase i) x : ℝ) / (fibCard A M₂ x : ℝ)) =
        (∑ d ∈ D, a0 d) * Real.log ((∑ d ∈ D, a0 d) / (∑ d ∈ D, tot d)) +
        (∑ d ∈ D, a1 d) * Real.log ((∑ d ∈ D, a1 d) / (∑ d ∈ D, tot d)) := by
      rw [hsum_a0, hsum_a1, hsum_tot]
      rw [← Finset.sum_filter_add_sum_filter_not F (fun x => x i = false)]
      have hneg : F.filter (fun x => ¬x i = false) = F.filter (fun x => x i = true) := by
        ext x; cases x i <;> simp
      rw [hneg]
      have hf_erase : ∀ (b : Bool), ∀ x ∈ F.filter (fun x => x i = b),
          fib A (M₂.erase i) x = F.filter (fun y => y i = b) := by
        intro b x hx
        have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
        have hxb : x i = b := (Finset.mem_filter.mp hx).2
        have h2 : restrictOut M₂ x = c := (Finset.mem_filter.mp hxF).2
        ext y
        simp only [fib, F, Finset.mem_filter, restrictOut_eq_iff, Finset.mem_erase, not_and_or,
          not_not]
        constructor
        · rintro ⟨hyA, hy⟩
          refine ⟨⟨hyA, ?_⟩, ?_⟩
          · rw [← h2, restrictOut_eq_iff]
            intro j hj2; exact hy j (Or.inr hj2)
          · rw [← hxb]; exact hy i (Or.inl rfl)
        · rintro ⟨⟨hyA, hy2⟩, hyb⟩
          refine ⟨hyA, fun j hj => ?_⟩
          rcases hj with rfl | hj2
          · rw [hyb, hxb]
          · exact (restrictOut_eq_iff M₂ x y).mp (hy2.trans h2.symm) j hj2
      congr 1
      · rw [Finset.sum_congr rfl fun x hx => by
            rw [fibCard, fibCard, hf_erase false x hx, hF_eq x (Finset.mem_filter.mp hx).1],
          Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_congr rfl fun x hx => by
            rw [fibCard, fibCard, hf_erase true x hx, hF_eq x (Finset.mem_filter.mp hx).1],
          Finset.sum_const, nsmul_eq_mul]
    -- Evaluate RHS on F
    have hrhs_F : ∑ x ∈ F, Real.log ((fibCard A (M₁.erase i) x : ℝ) / (fibCard A M₁ x : ℝ)) =
        (∑ d ∈ D, a0 d * Real.log (a0 d / tot d)) + (∑ d ∈ D, a1 d * Real.log (a1 d / tot d)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise_of_maps_to (g := restrictOut M₁) (t := D)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      refine Finset.sum_congr rfl fun d hd => ?_
      change ∑ x ∈ subF d, Real.log ((fibCard A (M₁.erase i) x : ℝ) / (fibCard A M₁ x : ℝ)) =
        a0 d * Real.log (a0 d / tot d) + a1 d * Real.log (a1 d / tot d)
      rw [← Finset.sum_filter_add_sum_filter_not (subF d) (fun x => x i = false)]
      have hneg : (subF d).filter (fun x => ¬x i = false) = (subF d).filter (fun x => x i = true) := by
        ext x; cases x i <;> simp
      rw [hneg]
      have hf_erase : ∀ (b : Bool), ∀ x ∈ (subF d).filter (fun x => x i = b),
          fib A (M₁.erase i) x = (subF d).filter (fun y => y i = b) := by
        intro b x hx
        have hxd : x ∈ subF d := (Finset.mem_filter.mp hx).1
        have hxb : x i = b := (Finset.mem_filter.mp hx).2
        have hsub_eq := hsubF_eq d hd x hxd
        ext y
        simp only [Finset.mem_filter, ← hsub_eq, fib, restrictOut_eq_iff, Finset.mem_erase,
          not_and_or, not_not]
        constructor
        · rintro ⟨hyA, hy⟩
          exact ⟨⟨hyA, fun j hj1 => hy j (Or.inr hj1)⟩, by rw [← hxb]; exact hy i (Or.inl rfl)⟩
        · rintro ⟨⟨hyA, hy1⟩, hyb⟩
          refine ⟨hyA, fun j hj => ?_⟩
          rcases hj with rfl | hj1
          · rw [hyb, hxb]
          · exact hy1 j hj1
      congr 1
      · rw [Finset.sum_congr rfl fun x hx => by
            rw [fibCard, fibCard, hf_erase false x hx, hsubF_eq d hd x (Finset.mem_filter.mp hx).1],
          Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_congr rfl fun x hx => by
            rw [fibCard, fibCard, hf_erase true x hx, hsubF_eq d hd x (Finset.mem_filter.mp hx).1],
          Finset.sum_const, nsmul_eq_mul]
    rw [hlhs_F, hrhs_F]
    have hls0 := log_sum_ineq D a0 tot (fun d _ => Nat.cast_nonneg _) (fun d _ => Nat.cast_nonneg _)
      (fun d hd hpos => by linarith [htot_eq d hd, (Nat.cast_nonneg _ : (0 : ℝ) ≤ a1 d)])
    have hls1 := log_sum_ineq D a1 tot (fun d _ => Nat.cast_nonneg _) (fun d _ => Nat.cast_nonneg _)
      (fun d hd hpos => by linarith [htot_eq d hd, (Nat.cast_nonneg _ : (0 : ℝ) ≤ a0 d)])
    linarith

/-- Telescoping submodularity bound: `R(M) - R(T) ≤ ∑_{i ∈ M \ T} (R(T ∪ {i}) - R(T))`. -/
lemma R_submod_diff {T M : Finset (Fin n)} (hTM : T ⊆ M) :
    R A M - R A T ≤ ∑ i ∈ M \ T, (R A (insert i T) - R A T) := by
  have hstep : ∀ k : ℕ, ∀ M' : Finset (Fin n), T ⊆ M' → (M' \ T).card = k →
      R A M' - R A T ≤ ∑ i ∈ M' \ T, (R A (insert i T) - R A T) := by
    intro k
    induction k with
    | zero =>
        intro M' hsub' hc0
        have hMT : M' \ T = ∅ := Finset.card_eq_zero.mp hc0
        have heq : M' = T := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hMT) hsub'
        subst heq; simp
    | succ k ihk =>
        intro M' hsub' hck
        have hne : (M' \ T).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨b, hb⟩
        have hbM : b ∈ M' := (Finset.mem_sdiff.mp hb).1
        have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
        have hsub_e : T ⊆ M'.erase b := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hxb => hbT (hxb ▸ hx), hsub' hx⟩
        have heq : (M'.erase b) \ T = (M' \ T).erase b := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hcard_e : ((M'.erase b) \ T).card = k := by
          rw [heq, Finset.card_erase_of_mem hb]; omega
        have hIH := ihk (M'.erase b) hsub_e hcard_e
        have hsm : R A M' - R A (M'.erase b) ≤ R A (insert b T) - R A T := by
          have h1 : insert b T ⊆ M' := Finset.insert_subset_iff.mpr ⟨hbM, hsub'⟩
          have h2 := R_submod A h1 (Finset.mem_insert_self b T)
          rwa [Finset.erase_insert hbT] at h2
        have hsum_split : ∑ i ∈ M' \ T, (R A (insert i T) - R A T) =
            (R A (insert b T) - R A T) + ∑ i ∈ (M'.erase b) \ T, (R A (insert i T) - R A T) := by
          rw [heq, ← Finset.add_sum_erase _ _ hb]
        linarith
  exact hstep (M \ T).card M hTM rfl

/-- Estimate (2.5) part 1: `R(M) + E_{T ⊆ M}[g(T)] ≤ 2 E_{T ⊆ M}[R(T)]`. -/
lemma R_add_avg_gR_le (M : Finset (Fin n)) :
    R A M + (∑ T ∈ M.powerset, gR A T) / (2 : ℝ) ^ M.card ≤
      2 * ((∑ T ∈ M.powerset, R A T) / (2 : ℝ) ^ M.card) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M.card := by positivity
  have hcard : (M.powerset.card : ℝ) = (2 : ℝ) ^ M.card := by simp
  -- Sum R(M) - R(T) ≤ ∑_{i ∈ M \ T} (R(insert i T) - R(T)) over T ∈ M.powerset
  have hsum_le : ∑ T ∈ M.powerset, (R A M - R A T) ≤
      ∑ T ∈ M.powerset, ∑ i ∈ M \ T, (R A (insert i T) - R A T) :=
    Finset.sum_le_sum fun T hT => R_submod_diff A (Finset.mem_powerset.mp hT)
  -- Swap sum on RHS and match T (i ∉ T) with insert i T (i ∈ T')
  have hrhs_eq : ∑ T ∈ M.powerset, ∑ i ∈ M \ T, (R A (insert i T) - R A T) =
      ∑ T ∈ M.powerset, (R A T - gR A T) := by
    have h1 : ∑ T ∈ M.powerset, ∑ i ∈ M \ T, (R A (insert i T) - R A T) =
        ∑ i ∈ M, ∑ T ∈ M.powerset.filter (fun T => i ∉ T), (R A (insert i T) - R A T) := by
      have hrew : ∀ T ∈ M.powerset,
          ∑ i ∈ M \ T, (R A (insert i T) - R A T) =
            ∑ i ∈ M, if i ∉ T then R A (insert i T) - R A T else 0 := by
        intro T _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp [Finset.mem_sdiff]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
    have h2 : ∑ T ∈ M.powerset, (R A T - gR A T) =
        ∑ i ∈ M, ∑ T ∈ M.powerset.filter (fun T => i ∈ T), (R A T - R A (T.erase i)) := by
      have hrew : ∀ T ∈ M.powerset, R A T - gR A T =
          ∑ i ∈ M, if i ∈ T then R A T - R A (T.erase i) else 0 := by
        intro T hT
        have hTM : T ⊆ M := Finset.mem_powerset.mp hT
        simp only [gR, sub_sub_cancel]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hTM h, h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
    · intro T hT
      have hTM : T ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hi, hTM⟩),
        Finset.mem_insert_self i T⟩
    · intro T1 hT1 T2 hT2 heq
      have hi1 : i ∉ T1 := (Finset.mem_filter.mp hT1).2
      have hi2 : i ∉ T2 := (Finset.mem_filter.mp hT2).2
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
    · intro T' hT'
      have hT'M : T' ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1
      have hiT' : i ∈ T' := (Finset.mem_filter.mp hT').2
      exact ⟨T'.erase i, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i T').trans hT'M),
        Finset.notMem_erase i T'⟩, Finset.insert_erase hiT'⟩
    · intro T hT
      have hiT : i ∉ T := (Finset.mem_filter.mp hT).2
      rw [Finset.erase_insert hiT]
  rw [hrhs_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt h2pos)
  rw [sub_div, sub_div, mul_div_cancel_left₀ _ (ne_of_gt h2pos)] at hdiv
  linarith

/-- Estimate (2.5): `2^j Δ_{2^{-j}} ≤ 2(U_j - U_{j-1})`, `U_0 = R(univ)`, `U_j ≤ log 2 * B`. -/
lemma Delta_U_bound {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ j * Delta_val A ((2 : ℝ) ^ (-(j : ℤ))) ≤ 2 * (U_val A j - U_val A (j - 1)) := by
  set h := (2 : ℝ) ^ (-(j : ℤ))
  have h2h : 2 * h = (2 : ℝ) ^ (-((j - 1 : ℕ) : ℤ)) := by
    simp only [h]
    have hjz : -(j : ℤ) + 1 = -((j - 1 : ℕ) : ℤ) := by omega
    rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm, hjz]
  have h2h0 : 0 ≤ 2 * h := by positivity
  have h2h1 : 2 * h ≤ 1 := by
    rw [h2h]
    calc (2 : ℝ) ^ (-((j - 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := by simp
  have havg : ∑ M : Finset (Fin n), setWeight (2 * h) M *
        (R A M + (∑ T ∈ M.powerset, gR A T) / (2 : ℝ) ^ M.card) ≤
      ∑ M : Finset (Fin n), setWeight (2 * h) M *
        (2 * ((∑ T ∈ M.powerset, R A T) / (2 : ℝ) ^ M.card)) :=
    Finset.sum_le_sum fun M _ =>
      mul_le_mul_of_nonneg_left (R_add_avg_gR_le A M) (setWeight_nonneg h2h0 h2h1 M)
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (2 : ℝ)] at havg
  have hhalve_g := setWeight_halving h (gR A)
  have hhalve_R := setWeight_halving h (R A)
  have h1 : ∑ M : Finset (Fin n), setWeight (2 * h) M * R A M + Delta_val A h ≤
      2 * ∑ T : Finset (Fin n), setWeight h T * R A T := by
    unfold Delta_val
    have hrhs : ∑ M : Finset (Fin n), 2 * setWeight (2 * h) M *
        ((∑ T ∈ M.powerset, R A T) / (2 : ℝ) ^ M.card) =
        2 * ∑ M : Finset (Fin n), setWeight (2 * h) M *
        ((∑ T ∈ M.powerset, R A T) / (2 : ℝ) ^ M.card) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrhs, hhalve_g, hhalve_R] at havg
    exact havg
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
  unfold U_val
  have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    cases j with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [h2h, mul_add] at hmul
  have h1' : 2 * (2 : ℝ) ^ (j - 1) * ∑ M : Finset (Fin n), setWeight ((2 : ℝ) ^ (-((j - 1 : ℕ) : ℤ))) M * R A M +
      (2 : ℝ) ^ j * Delta_val A h ≤
      2 * ((2 : ℝ) ^ j * ∑ T : Finset (Fin n), setWeight h T * R A T) := by
    calc 2 * (2 : ℝ) ^ (j - 1) * ∑ M : Finset (Fin n), setWeight ((2 : ℝ) ^ (-((j - 1 : ℕ) : ℤ))) M * R A M +
          (2 : ℝ) ^ j * Delta_val A h
        = (2 : ℝ) ^ j * ∑ M : Finset (Fin n), setWeight ((2 : ℝ) ^ (-((j - 1 : ℕ) : ℤ))) M * R A M +
          (2 : ℝ) ^ j * Delta_val A h := by rw [← hpow]
      _ ≤ (2 : ℝ) ^ j * (2 * ∑ T : Finset (Fin n), setWeight h T * R A T) := hmul
      _ = 2 * ((2 : ℝ) ^ j * ∑ T : Finset (Fin n), setWeight h T * R A T) := by ring
  dsimp only [h] at h1'
  linarith [h1']

lemma U_val_zero (hA : A.Nonempty) : U_val A 0 = Real.log ((2 : ℝ) ^ n / (A.card : ℝ)) := by
  unfold U_val
  simp only [pow_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul]
  rw [Finset.sum_eq_single Finset.univ]
  · simp [setWeight, R_univ A hA]
  · intro M _ hM
    have hlt : M.card < n := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hM)
    have hne : n - M.card ≠ 0 := by omega
    simp [setWeight, zero_pow hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma U_val_le (hA : A.Nonempty) (j : ℕ) : U_val A j ≤ Real.log 2 * B_val A := by
  unfold U_val
  set h := (2 : ℝ) ^ (-(j : ℤ))
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by
    calc (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := by simp
  have hR_le : ∀ M : Finset (Fin n), R A M ≤ ∑ i ∈ M, R A {i} := by
    intro M
    have h1 := R_submod_diff A (Finset.empty_subset M)
    rw [R_empty A hA, sub_zero, Finset.sdiff_empty] at h1
    refine le_trans h1 (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_zero]; rfl
  have hsum_le : ∑ M : Finset (Fin n), setWeight h M * R A M ≤
      ∑ M : Finset (Fin n), setWeight h M * ∑ i ∈ M, R A {i} :=
    Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hR_le M) (setWeight_nonneg hh0 hh1 M)
  -- Swap sum: ∑_M w_h(M) ∑_{i ∈ M} R({i}) = h * ∑_i R({i})
  have hswap : ∑ M : Finset (Fin n), setWeight h M * ∑ i ∈ M, R A {i} =
      h * ∑ i : Fin n, R A {i} := by
    have h1 : ∀ M : Finset (Fin n), setWeight h M * ∑ i ∈ M, R A {i} =
        ∑ i : Fin n, if i ∈ M then setWeight h M * R A {i} else 0 := by
      intro M; rw [Finset.mul_sum, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl; ext i; simp
    rw [Finset.sum_congr rfl fun M _ => h1 M, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    congr 1
    -- ∑_{M : i ∈ M} setWeight h M = h
    have hprob : ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∈ M), setWeight h M = h := by
      have hbi : ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∈ M), setWeight h M =
          h * ∑ M ∈ (Finset.univ.erase i).powerset,
            (∏ _j ∈ M, h) * (∏ _j ∈ (Finset.univ.erase i) \ M, (1 - h)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun M _ => M.erase i) ?_ ?_ ?_ ?_
        · intro M _; simp [Finset.erase_subset_erase]
        · intro M1 hM1 M2 hM2 heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hM1).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hM2).2, heq]
        · intro M' hM'
          have hiM' : i ∉ M' := fun h => (Finset.notMem_erase i Finset.univ) (Finset.mem_powerset.mp hM' h)
          exact ⟨insert i M', by simp, Finset.erase_insert hiM'⟩
        · intro M hM
          have hiM : i ∈ M := (Finset.mem_filter.mp hM).2
          have hsub : M.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ M)
          have hc1 : M.card = (M.erase i).card + 1 := (Finset.card_erase_add_one hiM).symm
          have hc2 : ((Finset.univ.erase i) \ M.erase i).card = n - M.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
                Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]; omega
          unfold setWeight
          rw [Finset.prod_const, Finset.prod_const, hc2, hc1, pow_succ]
          have hc1' : n - ((M.erase i).card + 1) = n - M.card := by rw [← hc1]
          rw [hc1']
          ring
      rw [hbi, ← Finset.prod_add]; simp
    exact hprob
  have hB : ∑ i : Fin n, R A {i} = Real.log 2 * B_val A := by
    unfold B_val
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => R_singleton A hA i
  have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_le (le_of_eq (hswap.trans (by rw [hB]))))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
  have hcancel : (2 : ℝ) ^ j * h = 1 := by
    simp only [h]
    rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  linarith [hmul, show (2 : ℝ) ^ j * (h * (Real.log 2 * B_val A)) = Real.log 2 * B_val A by
    rw [← mul_assoc, hcancel, one_mul]]

/-- Basic properties of `u_val`. -/
lemma u_val_insert_self (M : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) :
    u_val A (insert i M) i x = u_val A M i x := by
  simp [u_val]

lemma u_val_erase_self (M : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) :
    u_val A (M.erase i) i x = u_val A M i x := by
  have h : insert i (M.erase i) = insert i M := by
    ext j; simp only [Finset.mem_insert, Finset.mem_erase]; by_cases hji : j = i <;> simp [hji]
  simp only [u_val, h]

lemma abs_u_val_le_one (M : Finset (Fin n)) (i : Fin n) (x : Fin n → Bool) :
    |u_val A M i x| ≤ 1 := by
  unfold u_val
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < (fibCard A (insert i M) x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    calc |∑ y ∈ fib A (insert i M) x, sign (y i)|
        ≤ ∑ y ∈ fib A (insert i M) x, |sign (y i)| := Finset.abs_sum_le_sum_abs _ _
      _ = (fibCard A (insert i M) x : ℝ) := by simp [fibCard]

lemma u_val_eq_on_fib {M : Finset (Fin n)} {i : Fin n} {x y : Fin n → Bool}
    (hy : y ∈ fib A (insert i M) x) : u_val A M i y = u_val A M i x := by
  unfold u_val fibCard
  rw [fib_eq_of_mem A hy]

/-- Tower property of conditional expectation `u_i`: averaging `u_i(M, ·)` over a larger fiber `M'` gives `u_i(M', ·)`. -/
lemma u_val_tower {M M' : Finset (Fin n)} {i : Fin n} (hsub : M ⊆ M') {x : Fin n → Bool} (hx : x ∈ A) :
    ∑ y ∈ fib A (insert i M') x, u_val A M i y =
      (fibCard A (insert i M') x : ℝ) * u_val A M' i x := by
  have hpos' : fibCard A (insert i M') x ≠ 0 := ne_of_gt (fibCard_pos A hx)
  simp only [u_val, hpos', ↓reduceIte]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos')]
  let F := fib A (insert i M') x
  rw [← Finset.sum_fiberwise_of_maps_to (g := restrictOut (insert i M))
    (t := F.image (restrictOut (insert i M))) (fun y hy => Finset.mem_image_of_mem _ hy)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := restrictOut (insert i M))
    (t := F.image (restrictOut (insert i M))) (fun y hy => Finset.mem_image_of_mem _ hy)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rcases Finset.mem_image.mp hd with ⟨y0, hy0F, rfl⟩
  have hy0A : y0 ∈ A := (Finset.mem_filter.mp hy0F).1
  have hsub_fib : F.filter (fun y => restrictOut (insert i M) y = restrictOut (insert i M) y0) =
      fib A (insert i M) y0 := by
    ext y
    simp only [F, fib, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyA, _⟩, hyM⟩; exact ⟨hyA, hyM⟩
    · rintro ⟨hyA, hyM⟩
      refine ⟨⟨hyA, ?_⟩, hyM⟩
      have hy0x := (Finset.mem_filter.mp hy0F).2
      rw [← hy0x, restrictOut_eq_iff]
      intro j hj
      exact (restrictOut_eq_iff (insert i M) y0 y).mp hyM j
        (fun h => hj (Finset.insert_subset_insert i hsub h))
  rw [hsub_fib]
  have hconst : ∀ y ∈ fib A (insert i M) y0,
      u_val A M i y = (∑ z ∈ fib A (insert i M) y0, sign (z i)) / (fibCard A (insert i M) y0 : ℝ) := by
    intro y hy
    rw [u_val_eq_on_fib A hy]
    have hp : fibCard A (insert i M) y0 ≠ 0 := ne_of_gt (fibCard_pos A hy0A)
    simp [u_val, hp]
  change ∑ y ∈ fib A (insert i M) y0, u_val A M i y = ∑ y ∈ fib A (insert i M) y0, sign (y i)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hp : (fibCard A (insert i M) y0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (fibCard_pos A hy0A))
  exact mul_div_cancel₀ _ hp

/-- L^1 monotonicity of `u_val`: `E_ν |u_i(M', x)| ≤ E_ν |u_i(M, x)|` for `M ⊆ M'`. -/
lemma u_val_L1_mono {M M' : Finset (Fin n)} (i : Fin n) (hsub : M ⊆ M') :
    Enu A (fun x => |u_val A M' i x|) ≤ Enu A (fun x => |u_val A M i x|) := by
  unfold Enu
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_fiberwise_of_maps_to (g := restrictOut (insert i M'))
    (t := A.image (restrictOut (insert i M'))) (fun x hx => Finset.mem_image_of_mem _ hx),
      ← Finset.sum_fiberwise_of_maps_to (g := restrictOut (insert i M'))
    (t := A.image (restrictOut (insert i M'))) (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun c hc => ?_
  rcases Finset.mem_image.mp hc with ⟨x0, hx0A, rfl⟩
  have hfib_eq : A.filter (fun x => restrictOut (insert i M') x = restrictOut (insert i M') x0) =
      fib A (insert i M') x0 := rfl
  rw [hfib_eq]
  have hconst : ∑ y ∈ fib A (insert i M') x0, |u_val A M' i y| =
      (fibCard A (insert i M') x0 : ℝ) * |u_val A M' i x0| := by
    rw [Finset.sum_congr rfl fun y hy => by rw [u_val_eq_on_fib A hy], Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hconst, ← abs_of_nonneg (Nat.cast_nonneg (fibCard A (insert i M') x0) : (0 : ℝ) ≤ _), ← abs_mul,
      ← u_val_tower A hsub hx0A]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Base L^1 identity: `∑_i E_ν |u_i(∅, x)| = B`. -/
lemma sum_u_val_empty_abs :
    ∑ i : Fin n, Enu A (fun x => |u_val A ∅ i x|) = B_val A := by
  unfold B_val Enu
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hfl : flipCoord i x ∈ A
  · have hfib : fib A {i} x = {x, flipCoord i x} := by
      ext y
      simp only [fib, Finset.mem_filter, restrictOut_eq_iff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨hy, heq⟩
        by_cases hxi : y i = x i
        · left; funext j; by_cases hji : j = i
          · subst hji; exact hxi
          · exact heq j hji
        · right; funext j; by_cases hji : j = i
          · subst hji; cases hyi : y j <;> cases hxj : x j <;> simp_all [flipCoord]
          · simp [flipCoord, hji, heq j hji]
      · rintro (rfl | rfl)
        · exact ⟨hx, fun _ _ => rfl⟩
        · exact ⟨hfl, fun j hji => by simp [flipCoord, hji]⟩
    have hne : x ≠ flipCoord i x := fun h => by have := congrFun h i; simp [flipCoord] at this
    have hsum : ∑ y ∈ fib A {i} x, sign (y i) = 0 := by
      rw [hfib, Finset.sum_pair hne]
      cases hxi : x i <;> simp [flipCoord, sign, hxi]
    dsimp only
    unfold u_val
    have hins : insert i (∅ : Finset (Fin n)) = {i} := rfl
    rw [hins, hsum]
    simp [hfl]
  · have hfib : fib A {i} x = {x} := by
      ext y
      simp only [fib, Finset.mem_filter, restrictOut_eq_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, heq⟩
        by_cases hxi : y i = x i
        · funext j; by_cases hji : j = i
          · subst hji; exact hxi
          · exact heq j hji
        · exfalso; apply hfl
          have : y = flipCoord i x := by
            funext j; by_cases hji : j = i
            · subst hji; cases hyi : y j <;> cases hxj : x j <;> simp_all [flipCoord]
            · simp [flipCoord, hji, heq j hji]
          exact this ▸ hy
      · rintro rfl; exact ⟨hx, fun _ _ => rfl⟩
    have hc : fibCard A {i} x = 1 := by simp [fibCard, hfib]
    dsimp only
    unfold u_val
    have hins : insert i (∅ : Finset (Fin n)) = {i} := rfl
    rw [hins, hc, hfib]
    simp [hfl]

/-- Estimate (2.7): `∑_i E_ν |u_i(M, x)| ≤ B` and `0 ≤ F_j ≤ B`. -/
lemma sum_u_val_abs_le (M : Finset (Fin n)) :
    ∑ i : Fin n, Enu A (fun x => |u_val A M i x|) ≤ B_val A := by
  rw [← sum_u_val_empty_abs A]
  exact Finset.sum_le_sum fun i _ => u_val_L1_mono A i (Finset.empty_subset M)

lemma F_val_nonneg (j : ℕ) : 0 ≤ F_val A j := by
  unfold F_val
  have hh0 : 0 ≤ (2 : ℝ) ^ (-(j : ℤ)) := by positivity
  have hh1 : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(j : ℤ) ≤ 0)).trans (by simp)
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun M _ =>
    mul_nonneg (setWeight_nonneg hh0 hh1 M) ?_
  unfold Enu
  exact div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma F_val_le_B (j : ℕ) : F_val A j ≤ B_val A := by
  unfold F_val
  set h := (2 : ℝ) ^ (-(j : ℤ))
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(j : ℤ) ≤ 0)).trans (by simp)
  rw [Finset.sum_comm]
  calc ∑ M : Finset (Fin n), ∑ i : Fin n, setWeight h M * Enu A (fun x => (u_val A M i x) ^ 2)
      = ∑ M : Finset (Fin n), setWeight h M * ∑ i : Fin n, Enu A (fun x => (u_val A M i x) ^ 2) := by
          refine Finset.sum_congr rfl fun M _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ M : Finset (Fin n), setWeight h M * B_val A := by
          refine Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left ?_ (setWeight_nonneg hh0 hh1 M)
          calc ∑ i : Fin n, Enu A (fun x => (u_val A M i x) ^ 2)
              ≤ ∑ i : Fin n, Enu A (fun x => |u_val A M i x|) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  unfold Enu
                  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
                  have hle := abs_u_val_le_one A M i x
                  rw [← sq_abs]; nlinarith [abs_nonneg (u_val A M i x)]
            _ ≤ B_val A := sum_u_val_abs_le A M
    _ = B_val A := by rw [← Finset.sum_mul, sum_setWeight, one_mul]

/-- L^2 orthogonality for `M ⊆ M'`: `E_ν[(u_i(M) - u_i(M'))^2] = E_ν[u_i(M)^2] - E_ν[u_i(M')^2]`. -/
lemma u_val_L2_orthog {M M' : Finset (Fin n)} (i : Fin n) (hsub : M ⊆ M') :
    Enu A (fun x => (u_val A M i x - u_val A M' i x) ^ 2) =
      Enu A (fun x => (u_val A M i x) ^ 2) - Enu A (fun x => (u_val A M' i x) ^ 2) := by
  unfold Enu
  rw [← sub_div]
  congr 1
  have hcross : ∑ x ∈ A, u_val A M i x * u_val A M' i x = ∑ x ∈ A, (u_val A M' i x) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrictOut (insert i M'))
      (t := A.image (restrictOut (insert i M'))) (fun x hx => Finset.mem_image_of_mem _ hx),
        ← Finset.sum_fiberwise_of_maps_to (g := restrictOut (insert i M'))
      (t := A.image (restrictOut (insert i M'))) (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_congr rfl fun c hc => ?_
    rcases Finset.mem_image.mp hc with ⟨x0, hx0A, rfl⟩
    change ∑ y ∈ fib A (insert i M') x0, u_val A M i y * u_val A M' i y =
      ∑ y ∈ fib A (insert i M') x0, (u_val A M' i y) ^ 2
    have hL : ∑ y ∈ fib A (insert i M') x0, u_val A M i y * u_val A M' i y =
        (∑ y ∈ fib A (insert i M') x0, u_val A M i y) * u_val A M' i x0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y hy => by rw [u_val_eq_on_fib A hy]
    have hR : ∑ y ∈ fib A (insert i M') x0, (u_val A M' i y) ^ 2 =
        (fibCard A (insert i M') x0 : ℝ) * (u_val A M' i x0) ^ 2 := by
      rw [Finset.sum_congr rfl fun y hy => by rw [u_val_eq_on_fib A hy], Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hL, hR, u_val_tower A hsub hx0A]
    ring
  calc ∑ x ∈ A, (u_val A M i x - u_val A M' i x) ^ 2
      = (∑ x ∈ A, (u_val A M i x) ^ 2) - 2 * (∑ x ∈ A, u_val A M i x * u_val A M' i x) +
          (∑ x ∈ A, (u_val A M' i x) ^ 2) := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          congr 1; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ x ∈ A, (u_val A M i x) ^ 2) - (∑ x ∈ A, (u_val A M' i x) ^ 2) := by
          rw [hcross]; ring

lemma u_val_L2_anti {M M' : Finset (Fin n)} (i : Fin n) (hsub : M ⊆ M') :
    Enu A (fun x => (u_val A M' i x) ^ 2) ≤ Enu A (fun x => (u_val A M i x) ^ 2) := by
  have h := u_val_L2_orthog A i hsub
  have h0 : 0 ≤ Enu A (fun x => (u_val A M i x - u_val A M' i x) ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- Independence of `i ∈ M` for any function of `M` that doesn't depend on `i ∈ M`. -/
lemma setWeight_mem_indep {h : ℝ} (i : Fin n) (Φ : Finset (Fin n) → ℝ)
    (hΦ : ∀ M, Φ (insert i M) = Φ M) :
    ∑ M : Finset (Fin n), setWeight h M * (if i ∈ M then Φ M else 0) =
      h * ∑ M : Finset (Fin n), setWeight h M * Φ M := by
  have hsplit : ∑ M : Finset (Fin n), setWeight h M * Φ M =
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∈ M), setWeight h M * Φ M) +
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M), setWeight h M * Φ M) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun M : Finset (Fin n) => i ∈ M)]
  have hbij : ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∈ M), setWeight h M * Φ M =
      h * ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M),
        h ^ M.card * (1 - h) ^ (n - 1 - M.card) * Φ M := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun M _ => M.erase i) ?_ ?_ ?_ ?_
    · intro M _; simp
    · intro M1 hM1 M2 hM2 heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hM1).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hM2).2, heq]
    · intro M hM
      exact ⟨insert i M, by simp, Finset.erase_insert (Finset.mem_filter.mp hM).2⟩
    · intro M hM
      have hiM : i ∈ M := (Finset.mem_filter.mp hM).2
      have hcard : M.card = (M.erase i).card + 1 := (Finset.card_erase_add_one hiM).symm
      have hsub : n - M.card = n - 1 - (M.erase i).card := by omega
      have hΦeq : Φ M = Φ (M.erase i) := by
        conv_lhs => rw [← Finset.insert_erase hiM]
        exact hΦ (M.erase i)
      unfold setWeight
      rw [hsub, hcard, ← hΦeq, pow_succ]
      ring
  have hnot : ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M), setWeight h M * Φ M =
      (1 - h) * ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∉ M),
        h ^ M.card * (1 - h) ^ (n - 1 - M.card) * Φ M := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hiM : i ∉ M := (Finset.mem_filter.mp hM).2
    have hlt : M.card < n := by
      have hss : M ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hiM (h ▸ Finset.mem_univ i))
      simpa using Finset.card_lt_card hss
    have hsub : n - M.card = (n - 1 - M.card) + 1 := by omega
    unfold setWeight
    rw [hsub, pow_succ]
    ring
  have hlhs : ∑ M : Finset (Fin n), setWeight h M * (if i ∈ M then Φ M else 0) =
      ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => i ∈ M), setWeight h M * Φ M := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ => ?_
    split_ifs <;> ring
  rw [hlhs, hsplit, hbij, hnot]
  ring

/-- Estimate (2.9): `E_{M ~ M_h, ν}[∑_{i ∈ M} |u_i(M, x)|] ≤ h * B`. -/
lemma u_val_sum_abs_bound {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => ∑ i ∈ M, |u_val A M i x|) ≤
      h * B_val A := by
  have hrew : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => ∑ i ∈ M, |u_val A M i x|) =
      ∑ i : Fin n, ∑ M : Finset (Fin n), setWeight h M *
        (if i ∈ M then Enu A (fun x => |u_val A M i x|) else 0) := by
    have h1' : ∀ M : Finset (Fin n),
        Enu A (fun x => ∑ i ∈ M, |u_val A M i x|) =
          ∑ i : Fin n, if i ∈ M then Enu A (fun x => |u_val A M i x|) else 0 := by
      intro M
      unfold Enu
      rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp
    simp only [h1', Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hrew]
  have hind : ∀ i : Fin n,
      ∑ M : Finset (Fin n), setWeight h M * (if i ∈ M then Enu A (fun x => |u_val A M i x|) else 0) =
        h * ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => |u_val A M i x|) := fun i =>
    setWeight_mem_indep i (fun M => Enu A (fun x => |u_val A M i x|))
      (fun M => by simp [u_val_insert_self])
  rw [Finset.sum_congr rfl fun i _ => hind i, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ h0
  rw [Finset.sum_comm]
  calc ∑ M : Finset (Fin n), ∑ i : Fin n, setWeight h M * Enu A (fun x => |u_val A M i x|)
      = ∑ M : Finset (Fin n), setWeight h M * ∑ i : Fin n, Enu A (fun x => |u_val A M i x|) := by
          refine Finset.sum_congr rfl fun M _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ M : Finset (Fin n), setWeight h M * B_val A :=
          Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (sum_u_val_abs_le A M) (setWeight_nonneg h0 h1 M)
    _ = B_val A := by rw [← Finset.sum_mul, sum_setWeight, one_mul]

/-- Estimate (2.8): for `j ≥ 1`, `h = 2^{-j}`,
`E_{M ~ M_h, ν}[∑_{i ∈ M} (u_i(M, x) - ū_i(x))^2] ≤ 2 h (F_j - F_{j-1})`. -/
lemma u_val_var_bound {j : ℕ} (hj : 1 ≤ j) :
    let h := (2 : ℝ) ^ (-(j : ℤ))
    ∑ M : Finset (Fin n), setWeight h M *
        Enu A (fun x => ∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) ≤
      2 * h * (F_val A j - F_val A (j - 1)) := by
  intro h
  have hh0 : 0 ≤ h := by positivity
  have hh_half : h ≤ 1 / 2 := by
    simp only [h]
    calc (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hh1 : h ≤ 1 := by linarith
  have h2h : 2 * h = (2 : ℝ) ^ (-((j - 1 : ℕ) : ℤ)) := by
    simp only [h]
    have hjz : -(j : ℤ) + 1 = -((j - 1 : ℕ) : ℤ) := by omega
    rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm, hjz]
  -- Swap sum over M and i, pull out factor h by independence of i ∈ M
  have hrew : ∑ M : Finset (Fin n), setWeight h M *
        Enu A (fun x => ∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) =
      h * ∑ i : Fin n, ∑ M : Finset (Fin n),
        setWeight h M * Enu A (fun x => (u_val A M i x - ubar A h i x) ^ 2) := by
    have h1 : ∀ M : Finset (Fin n),
        Enu A (fun x => ∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) =
          ∑ i : Fin n, if i ∈ M then Enu A (fun x => (u_val A M i x - ubar A h i x) ^ 2) else 0 := by
      intro M; unfold Enu; rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl; ext i; simp
    simp only [h1]
    rw [Finset.sum_congr rfl fun M _ => Finset.mul_sum _ _ _, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact setWeight_mem_indep (h := h) i
      (fun M => Enu A (fun x => (u_val A M i x - ubar A h i x) ^ 2))
      (fun M => by simp [u_val_insert_self])
  rw [hrew]
  have hrhs_rew : 2 * h * (F_val A j - F_val A (j - 1)) =
      h * ∑ i : Fin n, 2 * ((∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => (u_val A M i x) ^ 2)) -
        (∑ M : Finset (Fin n), setWeight (2 * h) M * Enu A (fun x => (u_val A M i x) ^ 2))) := by
    unfold F_val
    rw [← h2h, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hrhs_rew]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hh0
  -- Per-coordinate variance bound: E_M[(u_M - ū)^2] ≤ 2(E_M[u_M^2] - E_{M''~M_{2h}}[u_{M''}^2])
  have hvar_eq : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => (u_val A M i x - ubar A h i x) ^ 2) =
      (1 / 2) * ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
        setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M i x - u_val A M' i x) ^ 2) := by
    unfold Enu
    have hlhs_swap : ∑ M : Finset (Fin n), setWeight h M * ((∑ x ∈ A, (u_val A M i x - ubar A h i x) ^ 2) / (A.card : ℝ)) =
        (∑ x ∈ A, ∑ M : Finset (Fin n), setWeight h M * (u_val A M i x - ubar A h i x) ^ 2) / (A.card : ℝ) := by
      simp only [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hrhs_swap : (1 / 2) * ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
        setWeight h M * setWeight h M' * ((∑ x ∈ A, (u_val A M i x - u_val A M' i x) ^ 2) / (A.card : ℝ)) =
        (∑ x ∈ A, (1 / 2) * ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
          setWeight h M * setWeight h M' * (u_val A M i x - u_val A M' i x) ^ 2) / (A.card : ℝ) := by
      simp only [mul_div_assoc', ← Finset.sum_div]
      congr 1
      have h1 : ∀ M M', setWeight h M * setWeight h M' * ∑ x ∈ A, (u_val A M i x - u_val A M' i x) ^ 2 =
          ∑ x ∈ A, setWeight h M * setWeight h M' * (u_val A M i x - u_val A M' i x) ^ 2 := fun _ _ => Finset.mul_sum _ _ _
      simp only [h1]
      have h2 : ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n), ∑ x ∈ A,
            setWeight h M * setWeight h M' * (u_val A M i x - u_val A M' i x) ^ 2 =
          ∑ x ∈ A, ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
            setWeight h M * setWeight h M' * (u_val A M i x - u_val A M' i x) ^ 2 := by
        rw [Finset.sum_congr rfl fun M _ => Finset.sum_comm, Finset.sum_comm]
      rw [h2, Finset.mul_sum]
    rw [hlhs_swap, hrhs_swap]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsw : ∑ M : Finset (Fin n), setWeight h M = 1 := sum_setWeight h
    have hub : ubar A h i x = ∑ M : Finset (Fin n), setWeight h M * u_val A M i x := rfl
    have hL : ∑ M : Finset (Fin n), setWeight h M * (u_val A M i x - ubar A h i x) ^ 2 =
        (∑ M : Finset (Fin n), setWeight h M * (u_val A M i x) ^ 2) - (ubar A h i x) ^ 2 := by
      have hexp : ∀ M, setWeight h M * (u_val A M i x - ubar A h i x) ^ 2 =
          setWeight h M * (u_val A M i x) ^ 2 - 2 * ubar A h i x * (setWeight h M * u_val A M i x) +
          (ubar A h i x) ^ 2 * setWeight h M := fun M => by ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hub, hsw]
      ring
    have hR : ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
          setWeight h M * setWeight h M' * (u_val A M i x - u_val A M' i x) ^ 2 =
        2 * ((∑ M : Finset (Fin n), setWeight h M * (u_val A M i x) ^ 2) - (ubar A h i x) ^ 2) := by
      have hexp : ∀ M M', setWeight h M * setWeight h M' * (u_val A M i x - u_val A M' i x) ^ 2 =
          (setWeight h M * (u_val A M i x) ^ 2) * setWeight h M' -
          2 * (setWeight h M * u_val A M i x) * (setWeight h M' * u_val A M' i x) +
          setWeight h M * (setWeight h M' * (u_val A M' i x) ^ 2) := fun M M' => by ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← hub, hsw]
      ring
    rw [hL, hR]; ring
  rw [hvar_eq]
  have htri : (1 / 2) * ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
        setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M i x - u_val A M' i x) ^ 2) ≤
      2 * ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
        setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M i x - u_val A (M ∪ M') i x) ^ 2) := by
    have hpt : ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
          setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M i x - u_val A M' i x) ^ 2) ≤
        2 * (∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
          setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M i x - u_val A (M ∪ M') i x) ^ 2)) +
        2 * (∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
          setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M' i x - u_val A (M ∪ M') i x) ^ 2)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun M' _ => ?_
      have hw0 : 0 ≤ setWeight h M * setWeight h M' := mul_nonneg (setWeight_nonneg hh0 hh1 M) (setWeight_nonneg hh0 hh1 M')
      have hsq : Enu A (fun x => (u_val A M i x - u_val A M' i x) ^ 2) ≤
          2 * Enu A (fun x => (u_val A M i x - u_val A (M ∪ M') i x) ^ 2) +
          2 * Enu A (fun x => (u_val A M' i x - u_val A (M ∪ M') i x) ^ 2) := by
        unfold Enu
        rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
        nlinarith [sq_nonneg ((u_val A M i x - u_val A (M ∪ M') i x) + (u_val A M' i x - u_val A (M ∪ M') i x))]
      nlinarith
    have hsym : ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
          setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M' i x - u_val A (M ∪ M') i x) ^ 2) =
        ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
          setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M i x - u_val A (M ∪ M') i x) ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun M' _ => ?_
      rw [Finset.union_comm M' M]; ring
    linarith [hpt, hsym]
  refine le_trans htri ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have horth : ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
        setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M i x - u_val A (M ∪ M') i x) ^ 2) =
      (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => (u_val A M i x) ^ 2)) -
      (∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
        setWeight h M * setWeight h M' * Enu A (fun x => (u_val A (M ∪ M') i x) ^ 2)) := by
    have h1 : ∀ M M', setWeight h M * setWeight h M' * Enu A (fun x => (u_val A M i x - u_val A (M ∪ M') i x) ^ 2) =
        setWeight h M * Enu A (fun x => (u_val A M i x) ^ 2) * setWeight h M' -
        setWeight h M * setWeight h M' * Enu A (fun x => (u_val A (M ∪ M') i x) ^ 2) := by
      intro M M'
      rw [u_val_L2_orthog A i Finset.subset_union_left]
      ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_setWeight, mul_one]
  rw [horth]
  -- Enlarge M ∪ M' (law 2h - h^2) to M'' (law 2h) using setWeight_union_sum
  have hcouple : ∑ M : Finset (Fin n), setWeight (2 * h) M * Enu A (fun x => (u_val A M i x) ^ 2) ≤
      ∑ M : Finset (Fin n), ∑ M' : Finset (Fin n),
        setWeight h M * setWeight h M' * Enu A (fun x => (u_val A (M ∪ M') i x) ^ 2) := by
    rw [setWeight_union_sum n h h (fun M => Enu A (fun x => (u_val A M i x) ^ 2))]
    set p1 := h + h - h * h
    set q := h ^ 2 / (1 - h) ^ 2
    have h1mh : 0 < 1 - h := by linarith
    have hp1_0 : 0 ≤ p1 := by nlinarith
    have hp1_1 : p1 ≤ 1 := by nlinarith
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hpq : p1 + q - p1 * q = 2 * h := by
      simp only [p1, q]
      field_simp [ne_of_gt h1mh]
      ring
    rw [← hpq, ← setWeight_union_sum n p1 q (fun M => Enu A (fun x => (u_val A M i x) ^ 2))]
    have hmono : ∑ S : Finset (Fin n), ∑ R : Finset (Fin n),
          setWeight p1 S * setWeight q R * Enu A (fun x => (u_val A (S ∪ R) i x) ^ 2) ≤
        ∑ S : Finset (Fin n), ∑ R : Finset (Fin n),
          setWeight p1 S * setWeight q R * Enu A (fun x => (u_val A S i x) ^ 2) :=
      Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun R _ =>
        mul_le_mul_of_nonneg_left (u_val_L2_anti A i Finset.subset_union_left)
          (mul_nonneg (setWeight_nonneg hp1_0 hp1_1 S) (setWeight_nonneg hq0 hq1 R))
    refine le_trans hmono (le_of_eq ?_)
    refine Finset.sum_congr rfl fun S _ => ?_
    have : ∑ R : Finset (Fin n), setWeight p1 S * setWeight q R * Enu A (fun x => (u_val A S i x) ^ 2) =
        (∑ R : Finset (Fin n), setWeight q R) * (setWeight p1 S * Enu A (fun x => (u_val A S i x) ^ 2)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [this, sum_setWeight, one_mul]
  linarith

end FixedSet

end Coalitions


open scoped BigOperators
open Finset

namespace Coalitions


-- ============================================================================
-- PART 3: Lemma 1, Proposition 1, KKL Greedy, Minimization, Master Theorem
-- ============================================================================

section Section3

variable {n : ℕ}

/-- Projection set `π_{[n] \ S}(f)`. -/
def projSet (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∃ y : Fin n → Bool, (∀ i, i ∉ S → y i = x i) ∧ f y = true

/-- Boolean function indicator of the projection set `f^S`. -/
def projFun (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  decide (∃ y : Fin n → Bool, (∀ i, i ∉ S → y i = x i) ∧ f y = true)

/-- Expectation `E f = μ{x : f x = true}`. -/
noncomputable def Ef (f : (Fin n → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Fin n → Bool => f x = true).card : ℝ) / (2 : ℝ) ^ n

/-- Projection measure `J^+_S(f) = μ(projSet S f)`. -/
noncomputable def Jplus (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : ℝ :=
  ((projSet S f).card : ℝ) / (2 : ℝ) ^ n

lemma filter_projFun_eq (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    Finset.univ.filter (fun x => projFun S f x = true) = projSet S f := by
  ext x; simp [projFun, projSet]

lemma Ef_projFun (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    Ef (projFun S f) = Jplus S f := by
  simp [Ef, Jplus, filter_projFun_eq]

lemma projSet_projFun (S T : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    projSet T (projFun S f) = projSet (S ∪ T) f := by
  ext x
  simp only [projSet, projFun, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    Finset.mem_union, not_or]
  constructor
  · rintro ⟨y, hy, ⟨z, hz, hfz⟩⟩
    exact ⟨z, fun i ⟨hiS, hiT⟩ => (hz i hiS).trans (hy i hiT), hfz⟩
  · rintro ⟨z, hz, hfz⟩
    let y : Fin n → Bool := fun i => if i ∈ T then z i else x i
    refine ⟨y, fun i hiT => by simp [y, hiT], z, fun i hiS => ?_, hfz⟩
    by_cases hiT : i ∈ T
    · simp [y, hiT]
    · simp [y, hiT, hz i ⟨hiS, hiT⟩]

lemma Jplus_projFun (S T : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    Jplus T (projFun S f) = Jplus (S ∪ T) f := by
  simp [Jplus, projSet_projFun]

lemma projSet_empty (f : (Fin n → Bool) → Bool) :
    projSet ∅ f = Finset.univ.filter (fun x => f x = true) := by
  ext x
  simp only [projSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    not_false_eq_true, forall_const]
  constructor
  · rintro ⟨y, hy, hfy⟩; have : y = x := funext hy; rwa [← this]
  · intro hfx; exact ⟨x, fun _ => rfl, hfx⟩

lemma Jplus_empty (f : (Fin n → Bool) → Bool) : Jplus ∅ f = Ef f := by
  simp [Jplus, Ef, projSet_empty]

lemma projSet_mono {S T : Finset (Fin n)} (hST : S ⊆ T) (f : (Fin n → Bool) → Bool) :
    projSet S f ⊆ projSet T f := by
  intro x hx
  simp only [projSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨y, hy, hfy⟩
  exact ⟨y, fun i hiT => hy i (fun hiS => hiT (hST hiS)), hfy⟩

lemma Jplus_mono {S T : Finset (Fin n)} (hST : S ⊆ T) (f : (Fin n → Bool) → Bool) :
    Jplus S f ≤ Jplus T f :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (projSet_mono hST f))) (by positivity)

lemma Jplus_le_one (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Jplus S f ≤ 1 := by
  unfold Jplus
  rw [div_le_one (by positivity)]
  have hle : (projSet S f).card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  exact_mod_cast hle

/-- Relation between `Jplus {i} f`, `Ef f`, and `coordInf f i`. -/
lemma Jplus_singleton_eq (f : (Fin n → Bool) → Bool) (i : Fin n) :
    let A := Finset.univ.filter (fun x : Fin n → Bool => f x = true)
    Jplus {i} f = Ef f + ((A.filter fun x => flipCoord i x ∉ A).card : ℝ) / (2 : ℝ) ^ n := by
  intro A
  unfold Jplus Ef
  rw [← add_div]
  congr 1
  have hdisj : Disjoint A (Finset.univ.filter fun x : Fin n → Bool => x ∉ A ∧ flipCoord i x ∈ A) := by
    rw [Finset.disjoint_left]; intro x hxA hx2; exact (Finset.mem_filter.mp hx2).2.1 hxA
  have hunion : projSet {i} f = A ∪ (Finset.univ.filter fun x : Fin n → Bool => x ∉ A ∧ flipCoord i x ∈ A) := by
    ext x
    simp only [projSet, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy, hfy⟩
      by_cases hfx : f x = true
      · exact Or.inl hfx
      · right; refine ⟨hfx, ?_⟩
        have hyx : y = flipCoord i x := by
          funext j; by_cases hji : j = i
          · subst hji
            by_cases heq : y j = x j
            · have : y = x := funext fun k => by
                by_cases hkj : k = j
                · exact hkj ▸ heq
                · exact hy k hkj
              exact absurd (this ▸ hfy) hfx
            · cases hyj : y j <;> cases hxj : x j <;> simp_all [flipCoord]
          · simp [flipCoord, hji, hy j hji]
        exact hyx ▸ hfy
    · rintro (hfx | ⟨_, hfl⟩)
      · exact ⟨x, fun _ _ => rfl, hfx⟩
      · exact ⟨flipCoord i x, fun j hji => by simp [flipCoord, hji], hfl⟩
  have hcard_eq : (Finset.univ.filter fun x : Fin n → Bool => x ∉ A ∧ flipCoord i x ∈ A).card =
      (A.filter fun x => flipCoord i x ∉ A).card := by
    refine Finset.card_bij (fun x _ => flipCoord i x) ?_ ?_ ?_
    · intro x hx
      have ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨hx2, by simpa [flipCoord_involutive i x] using hx1⟩
    · intro x1 _ x2 _ heq; exact (flipCoord_involutive i).injective heq
    · intro y hy
      have ⟨hyA, hfl⟩ := Finset.mem_filter.mp hy
      exact ⟨flipCoord i y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl, by simpa [flipCoord_involutive i y]⟩,
        flipCoord_involutive i y⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, Nat.cast_add]

lemma coordInf_eq_two_mul_boundary (f : (Fin n → Bool) → Bool) (i : Fin n) :
    let A := Finset.univ.filter (fun x : Fin n → Bool => f x = true)
    coordInf f i = 2 * (((A.filter fun x => flipCoord i x ∉ A).card : ℝ) / (2 : ℝ) ^ n) := by
  intro A
  unfold coordInf Emu
  rw [mul_div_assoc']
  congr 1
  have h1 : ∑ x : Fin n → Bool, (if f x ≠ f (flipCoord i x) then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun x : Fin n → Bool => f x ≠ f (flipCoord i x)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  have hunion : Finset.univ.filter (fun x : Fin n → Bool => f x ≠ f (flipCoord i x)) =
      (A.filter fun x => flipCoord i x ∉ A) ∪
      (Finset.univ.filter fun x : Fin n → Bool => x ∉ A ∧ flipCoord i x ∈ A) := by
    ext x
    simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f x <;> cases f (flipCoord i x) <;> simp
  have hdisj : Disjoint (A.filter fun x => flipCoord i x ∉ A)
      (Finset.univ.filter fun x : Fin n → Bool => x ∉ A ∧ flipCoord i x ∈ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).1
  have hcard_eq : (Finset.univ.filter fun x : Fin n → Bool => x ∉ A ∧ flipCoord i x ∈ A).card =
      (A.filter fun x => flipCoord i x ∉ A).card := by
    refine Finset.card_bij (fun x _ => flipCoord i x) ?_ ?_ ?_
    · intro x hx
      have ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨hx2, by simpa [flipCoord_involutive i x] using hx1⟩
    · intro x1 _ x2 _ heq; exact (flipCoord_involutive i).injective heq
    · intro y hy
      have ⟨hyA, hfl⟩ := Finset.mem_filter.mp hy
      exact ⟨flipCoord i y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl, by simpa [flipCoord_involutive i y]⟩,
        flipCoord_involutive i y⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, Nat.cast_add]; ring

lemma Jplus_singleton_sub_Ef (f : (Fin n → Bool) → Bool) (i : Fin n) :
    Jplus {i} f - Ef f = coordInf f i / 2 := by
  have h1 := Jplus_singleton_eq f i
  have h2 := coordInf_eq_two_mul_boundary f i
  dsimp only at h1 h2
  linarith

lemma Jplus_singleton_le_two_Ef (f : (Fin n → Bool) → Bool) (i : Fin n) :
    Jplus {i} f ≤ 2 * Ef f := by
  have h1 := Jplus_singleton_eq f i
  dsimp only at h1
  rw [h1]
  unfold Ef
  have hle : ((Finset.univ.filter fun x => f x = true).filter
      (fun x => flipCoord i x ∉ Finset.univ.filter fun x => f x = true)).card ≤
      (Finset.univ.filter fun x => f x = true).card := Finset.card_filter_le _ _
  have hleR : (((Finset.univ.filter fun x => f x = true).filter
      (fun x => flipCoord i x ∉ Finset.univ.filter fun x => f x = true)).card : ℝ) / (2 : ℝ) ^ n ≤
      ((Finset.univ.filter fun x => f x = true).card : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
  linarith

lemma B_val_eq_sum_Jplus (f : (Fin n → Bool) → Bool)
    (hA : (Finset.univ.filter fun x : Fin n → Bool => f x = true).Nonempty) :
    let A := Finset.univ.filter (fun x : Fin n → Bool => f x = true)
    B_val A = ∑ i : Fin n, (Jplus {i} f / Ef f - 1) := by
  intro A
  unfold B_val Enu
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine Finset.sum_congr rfl fun i _ => ?_
  have hJ := Jplus_singleton_eq f i
  dsimp only at hJ
  have hsum : ∑ x ∈ A, (if flipCoord i x ∉ A then (1 : ℝ) else 0) =
      ((A.filter fun x => flipCoord i x ∉ A).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, hJ]
  have hEf : Ef f = (A.card : ℝ) / (2 : ℝ) ^ n := rfl
  rw [hEf]
  field_simp [ne_of_gt hApos, ne_of_gt h2pos]
  ring

/-- Subsets of `E` of size at most `k`. -/
def L_sub (k : ℕ) (E : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  E.powerset.filter fun s => s.card ≤ k

lemma L_sub_card_le {K k : ℕ} {E : Finset (Fin n)} (hE : E.card ≤ K) :
    (L_sub k E).card ≤ (K + 1) ^ k := by
  have hbi : L_sub k E = (Finset.range (k + 1)).biUnion (fun i => E.powersetCard i) := by
    ext s
    simp only [L_sub, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsE, hsk⟩; exact ⟨s.card, Nat.lt_succ_of_le hsk, hsE, rfl⟩
    · rintro ⟨i, hi, hsE, hsi⟩; exact ⟨hsE, hsi ▸ Nat.lt_succ_iff.mp hi⟩
  rw [hbi]
  calc ((Finset.range (k + 1)).biUnion (fun i => E.powersetCard i)).card
      ≤ ∑ i ∈ Finset.range (k + 1), (E.powersetCard i).card := Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range (k + 1), E.card.choose i := by simp
    _ ≤ ∑ i ∈ Finset.range (k + 1), K ^ i * 1 ^ (k - i) * k.choose i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hch1 : E.card.choose i ≤ K.choose i := Nat.choose_le_choose i hE
        have hch2 : K.choose i ≤ K ^ i := by
          have h1 : i.factorial * K.choose i = K.descFactorial i := (Nat.descFactorial_eq_factorial_mul_choose K i).symm
          have h2 : K.descFactorial i ≤ K ^ i := Nat.descFactorial_le_pow K i
          have h3 : 1 ≤ i.factorial := Nat.factorial_pos i
          nlinarith
        have hch3 : 1 ≤ k.choose i := Nat.choose_pos hik
        simp only [one_pow, mul_one]
        calc E.card.choose i ≤ K ^ i := le_trans hch1 hch2
          _ = K ^ i * 1 := (mul_one _).symm
          _ ≤ K ^ i * k.choose i := Nat.mul_le_mul_left _ hch3
    _ = (K + 1) ^ k := (add_pow K 1 k).symm

/-- Product of `1 + v_i * sign(z_i)` averaged over `z : Fin n → Bool` equals `1`. -/
lemma avg_prod_one_add_mul_sign (S : Finset (Fin n)) (v : Fin n → ℝ) :
    (∑ z : Fin n → Bool, ∏ i ∈ S, (1 + v i * sign (z i))) / (2 : ℝ) ^ n = 1 := by
  have h1 : ∑ z : Fin n → Bool, ∏ i ∈ S, (1 + v i * sign (z i)) =
      ∑ z : Fin n → Bool, ∏ i : Fin n, (if i ∈ S then 1 + v i * sign (z i) else 1) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  have hps := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      if i ∈ S then 1 + v i * sign b else (1 : ℝ))).symm
  rw [h1, hps]
  have hprod : ∏ i : Fin n, ∑ b : Bool, (if i ∈ S then 1 + v i * sign b else (1 : ℝ)) = (2 : ℝ) ^ n := by
    have hterm : ∀ i : Fin n, ∑ b : Bool, (if i ∈ S then 1 + v i * sign b else (1 : ℝ)) = 2 := by
      intro i
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ S <;> simp [hi, sign] <;> ring
    simp_rw [hterm]
    simp
  rw [hprod, div_self (by positivity)]

/-- Average of `(∏_{i ∈ S} (1 + v_i * sign(z_i)))^2` over `z : Fin n → Bool` equals `∏_{i ∈ S} (1 + v_i^2)`. -/
lemma avg_prod_one_add_mul_sign_sq (S : Finset (Fin n)) (v : Fin n → ℝ) :
    (∑ z : Fin n → Bool, (∏ i ∈ S, (1 + v i * sign (z i))) ^ 2) / (2 : ℝ) ^ n =
      ∏ i ∈ S, (1 + v i ^ 2) := by
  have h1 : ∑ z : Fin n → Bool, (∏ i ∈ S, (1 + v i * sign (z i))) ^ 2 =
      ∑ z : Fin n → Bool, ∏ i : Fin n, (if i ∈ S then (1 + v i * sign (z i)) ^ 2 else 1) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.prod_pow, Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  have hps := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      if i ∈ S then (1 + v i * sign b) ^ 2 else (1 : ℝ))).symm
  rw [h1, hps]
  have hprod : ∏ i : Fin n, ∑ b : Bool, (if i ∈ S then (1 + v i * sign b) ^ 2 else (1 : ℝ)) =
      (2 : ℝ) ^ n * ∏ i ∈ S, (1 + v i ^ 2) := by
    have hterm : ∀ i : Fin n, ∑ b : Bool, (if i ∈ S then (1 + v i * sign b) ^ 2 else (1 : ℝ)) =
        2 * (if i ∈ S then 1 + v i ^ 2 else 1) := by
      intro i
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ S <;> simp [hi, sign] <;> ring
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  rw [hprod, mul_div_cancel_left₀ _ (by positivity)]

/-- Product of one-dimensional marginals of `ν` given `x_{Mᶜ}`. -/
noncomputable def qProd (A : Finset (Fin n → Bool)) (M : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ M, ((1 + u_val A M i x * sign (x i)) / 2)

/-- Auxiliary measure `P'(M, x)` with product marginals on `M`. -/
noncomputable def Pprime (A : Finset (Fin n → Bool)) (h : ℝ) (M : Finset (Fin n))
    (x : Fin n → Bool) : ℝ :=
  setWeight h M * ((fibCard A M x : ℝ) / (A.card : ℝ)) * qProd A M x

lemma qProd_nonneg (A : Finset (Fin n → Bool)) (M : Finset (Fin n)) (x : Fin n → Bool) :
    0 ≤ qProd A M x := by
  unfold qProd
  refine Finset.prod_nonneg fun i _ => ?_
  have hu := abs_u_val_le_one A M i x
  have hmul : -1 ≤ u_val A M i x * sign (x i) := by
    have hle : |u_val A M i x * sign (x i)| ≤ 1 := by
      rw [abs_mul, abs_sign, mul_one]; exact hu
    exact (abs_le.mp hle).1
  linarith

lemma Pprime_nonneg (A : Finset (Fin n → Bool)) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (M : Finset (Fin n)) (x : Fin n → Bool) : 0 ≤ Pprime A h M x := by
  unfold Pprime
  exact mul_nonneg (mul_nonneg (setWeight_nonneg h0 h1 M) (by positivity)) (qProd_nonneg A M x)

/-- For `x ∈ A` and `i ∈ M`, `(1 + u_i(M, x) * sign(x_i)) / 2 = N(M \ {i}, x) / N(M, x)`. -/
lemma qProd_factor_eq (A : Finset (Fin n → Bool)) {M : Finset (Fin n)} {x : Fin n → Bool}
    (hx : x ∈ A) {i : Fin n} (hi : i ∈ M) :
    (1 + u_val A M i x * sign (x i)) / 2 =
      (fibCard A (M.erase i) x : ℝ) / (fibCard A M x : ℝ) := by
  have hins : insert i M = M := Finset.insert_eq_of_mem hi
  have hpos : fibCard A M x ≠ 0 := ne_of_gt (fibCard_pos A hx)
  have hposR : (fibCard A M x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
  simp only [u_val, hins, hpos, ↓reduceIte]
  let F := fib A M x
  let F0 := F.filter (fun y => y i = false)
  let F1 := F.filter (fun y => y i = true)
  have hF_split : (F0.card : ℝ) + (F1.card : ℝ) = (fibCard A M x : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := F) (p := fun y : Fin n → Bool => y i = false)
    have hneg : F.filter (fun y => ¬y i = false) = F1 := by ext y; cases y i <;> simp [F1]
    rw [hneg] at h
    exact_mod_cast h
  have hsum_sign : ∑ y ∈ F, sign (y i) = (F1.card : ℝ) - (F0.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun y => y i = false)]
    have hneg : F.filter (fun y => ¬y i = false) = F1 := by ext y; cases y i <;> simp [F1]
    rw [hneg]
    have h0 : ∑ y ∈ F0, sign (y i) = -(F0.card : ℝ) := by
      have : ∀ y ∈ F0, sign (y i) = -1 := fun y hy => by simp [sign, (Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    have h1 : ∑ y ∈ F1, sign (y i) = (F1.card : ℝ) := by
      have : ∀ y ∈ F1, sign (y i) = 1 := fun y hy => by simp [sign, (Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h0, h1]; ring
  have hfib_erase : ∀ b : Bool, x i = b → fib A (M.erase i) x = F.filter (fun y => y i = b) := by
    intro b hxb
    ext y
    simp only [F, fib, Finset.mem_filter, restrictOut_eq_iff, Finset.mem_erase, not_and_or, not_not]
    constructor
    · rintro ⟨hyA, hy⟩
      exact ⟨⟨hyA, fun j hj => hy j (Or.inr hj)⟩, by rw [← hxb]; exact hy i (Or.inl rfl)⟩
    · rintro ⟨⟨hyA, hyM⟩, hyb⟩
      refine ⟨hyA, fun j hj => ?_⟩
      rcases hj with rfl | hjM
      · rw [hyb, hxb]
      · exact hyM j hjM
  change (1 + (∑ y ∈ F, sign (y i)) / (fibCard A M x : ℝ) * sign (x i)) / 2 =
    (fibCard A (M.erase i) x : ℝ) / (fibCard A M x : ℝ)
  rw [hsum_sign]
  cases hxi : x i
  · have hfe := hfib_erase false hxi
    have hfc : fibCard A (M.erase i) x = F0.card := by simp [fibCard, hfe, F0]
    rw [hfc]; simp only [sign, Bool.false_eq_true, ↓reduceIte]
    field_simp [hposR]; linarith [hF_split]
  · have hfe := hfib_erase true hxi
    have hfc : fibCard A (M.erase i) x = F1.card := by simp [fibCard, hfe, F1]
    rw [hfc]; simp only [sign, ↓reduceIte]
    field_simp [hposR]; linarith [hF_split]

lemma qProd_pos_of_mem (A : Finset (Fin n → Bool)) (M : Finset (Fin n)) {x : Fin n → Bool}
    (hx : x ∈ A) : 0 < qProd A M x := by
  unfold qProd
  refine Finset.prod_pos fun i hi => ?_
  rw [qProd_factor_eq A hx hi]
  exact div_pos (Nat.cast_pos.mpr (fibCard_pos A hx)) (Nat.cast_pos.mpr (fibCard_pos A hx))

/-- Identity (3.7): `g(M) = E_ν[log((1 / N(M, x)) / qProd(M, x))]`. -/
lemma gR_eq_KL (A : Finset (Fin n → Bool)) (hA : A.Nonempty) (M : Finset (Fin n)) :
    gR A M = Enu A (fun x => Real.log ((1 / (fibCard A M x : ℝ)) / qProd A M x)) := by
  unfold gR R Enu
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiff : ∀ i ∈ M,
      (M.card : ℝ) * Real.log 2 - (∑ x ∈ A, Real.log (fibCard A M x : ℝ)) / (A.card : ℝ) -
      (((M.erase i).card : ℝ) * Real.log 2 - (∑ x ∈ A, Real.log (fibCard A (M.erase i) x : ℝ)) / (A.card : ℝ)) =
      Real.log 2 + (∑ x ∈ A, Real.log ((1 + u_val A M i x * sign (x i)) / 2)) / (A.card : ℝ) := by
    intro i hi
    have hc : (M.card : ℝ) - ((M.erase i).card : ℝ) = 1 := by
      have := Finset.card_erase_add_one hi
      linarith [show ((M.erase i).card : ℝ) + 1 = (M.card : ℝ) by exact_mod_cast this]
    have hsum : ∑ x ∈ A, Real.log ((1 + u_val A M i x * sign (x i)) / 2) =
        (∑ x ∈ A, Real.log (fibCard A (M.erase i) x : ℝ)) -
        (∑ x ∈ A, Real.log (fibCard A M x : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [qProd_factor_eq A hx hi]
      exact Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt (fibCard_pos A hx)))
        (Nat.cast_ne_zero.mpr (ne_of_gt (fibCard_pos A hx)))
    rw [hsum, sub_div]
    calc (M.card : ℝ) * Real.log 2 - (∑ x ∈ A, Real.log (fibCard A M x : ℝ)) / (A.card : ℝ) -
          (((M.erase i).card : ℝ) * Real.log 2 - (∑ x ∈ A, Real.log (fibCard A (M.erase i) x : ℝ)) / (A.card : ℝ))
        = ((M.card : ℝ) - (M.erase i).card) * Real.log 2 +
          ((∑ x ∈ A, Real.log (fibCard A (M.erase i) x : ℝ)) / (A.card : ℝ) -
           (∑ x ∈ A, Real.log (fibCard A M x : ℝ)) / (A.card : ℝ)) := by ring
      _ = Real.log 2 + _ := by rw [hc, one_mul]
  rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div, Finset.sum_comm]
  have hlog_eq : ∀ x ∈ A,
      Real.log ((1 / (fibCard A M x : ℝ)) / qProd A M x) =
        -Real.log (fibCard A M x : ℝ) - ∑ i ∈ M, Real.log ((1 + u_val A M i x * sign (x i)) / 2) := by
    intro x hx
    have hNpos : (0 : ℝ) < (fibCard A M x : ℝ) := Nat.cast_pos.mpr (fibCard_pos A hx)
    have hqpos : 0 < qProd A M x := qProd_pos_of_mem A M hx
    rw [Real.log_div (by positivity) (ne_of_gt hqpos),
        Real.log_div one_ne_zero (ne_of_gt hNpos), Real.log_one, zero_sub]
    congr 1
    unfold qProd
    rw [Real.log_prod fun i hi => by
      rw [qProd_factor_eq A hx hi]
      exact ne_of_gt (div_pos (Nat.cast_pos.mpr (fibCard_pos A hx)) (Nat.cast_pos.mpr (fibCard_pos A hx)))]
  rw [Finset.sum_congr rfl hlog_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_div, neg_div]
  ring

/-- Integrating an `M`-invariant function against `P'(M, ·)` gives `setWeight h M * Enu A φ`. -/
lemma sum_Pprime_invariant (A : Finset (Fin n → Bool)) (h : ℝ) (M : Finset (Fin n))
    (φ : (Fin n → Bool) → ℝ) (hφ : ∀ x y, restrictOut M y = restrictOut M x → φ y = φ x) :
    ∑ x : Fin n → Bool, Pprime A h M x * φ x = setWeight h M * Enu A φ := by
  -- Use patch_swap_bijective M to average over z : Fin n → Bool!
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have havg : ∑ x : Fin n → Bool, Pprime A h M x * φ x =
      (∑ x : Fin n → Bool, ∑ z : Fin n → Bool, Pprime A h M (patch M x z) * φ (patch M x z)) / (2 : ℝ) ^ n := by
    have hbij : ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, Pprime A h M (patch M x z) * φ (patch M x z) =
        ∑ x : Fin n → Bool, ∑ _z : Fin n → Bool, Pprime A h M x * φ x := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_bijective
        (fun p : (Fin n → Bool) × (Fin n → Bool) => (patch M p.1 p.2, patch M p.2 p.1))
        (patch_swap_bijective M) _ _ fun _ => rfl
    rw [hbij]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    exact (mul_div_cancel_left₀ _ (ne_of_gt h2pos)).symm
  rw [havg]
  have hinner : ∀ x : Fin n → Bool,
      (∑ z : Fin n → Bool, Pprime A h M (patch M x z) * φ (patch M x z)) / (2 : ℝ) ^ n =
        setWeight h M * ((fibCard A M x : ℝ) / (A.card : ℝ)) * φ x / (2 : ℝ) ^ M.card := by
    intro x
    have hterm : ∀ z : Fin n → Bool,
        Pprime A h M (patch M x z) * φ (patch M x z) =
          (setWeight h M * ((fibCard A M x : ℝ) / (A.card : ℝ)) * φ x / (2 : ℝ) ^ M.card) *
          ∏ i ∈ M, (1 + u_val A M i x * sign (z i)) := by
      intro z
      have hro : restrictOut M (patch M x z) = restrictOut M x :=
        (restrictOut_eq_iff M x (patch M x z)).mpr fun i hi => by simp [patch, hi]
      have hfib_eq : fib A M (patch M x z) = fib A M x := by ext y; simp [fib, hro]
      have hfc_eq : fibCard A M (patch M x z) = fibCard A M x := by simp [fibCard, hfib_eq]
      have hφ_eq : φ (patch M x z) = φ x := hφ x (patch M x z) hro
      have hu_eq : ∀ i ∈ M, u_val A M i (patch M x z) = u_val A M i x := by
        intro i hi; have hins : insert i M = M := Finset.insert_eq_of_mem hi
        simp only [u_val, hins, hfib_eq, hfc_eq]
      have hq : qProd A M (patch M x z) =
          (∏ i ∈ M, (1 + u_val A M i x * sign (z i))) / (2 : ℝ) ^ M.card := by
        unfold qProd
        rw [Finset.prod_div_distrib, Finset.prod_const]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hu_eq i hi]; simp [patch, hi]
      unfold Pprime
      rw [hfc_eq, hφ_eq, hq]; ring
    rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum, mul_div_assoc,
        avg_prod_one_add_mul_sign M (fun i => u_val A M i x), mul_one]
  rw [Finset.sum_div, Finset.sum_congr rfl fun x _ => hinner x]
  -- Now sum over x : Fin n → Bool of setWeight * (fibCard M x / |A|) * φ x / 2^|M|
  -- Each fiber of restrictOut M in Ω_n has size 2^|M|!
  have hsum_fib : ∑ x : Fin n → Bool,
        setWeight h M * ((fibCard A M x : ℝ) / (A.card : ℝ)) * φ x / (2 : ℝ) ^ M.card =
      setWeight h M * ((∑ x ∈ A, φ x) / (A.card : ℝ)) := by
    have hfactor : ∑ x : Fin n → Bool,
          setWeight h M * ((fibCard A M x : ℝ) / (A.card : ℝ)) * φ x / (2 : ℝ) ^ M.card =
        setWeight h M / (A.card : ℝ) *
          (∑ x : Fin n → Bool, (fibCard A M x : ℝ) * φ x / (2 : ℝ) ^ M.card) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor]
    have hcore : ∑ x : Fin n → Bool, (fibCard A M x : ℝ) * φ x / (2 : ℝ) ^ M.card = ∑ x ∈ A, φ x := by
      -- Expand fibCard A M x = ∑ y ∈ A, if restrictOut M y = restrictOut M x then 1 else 0
      have h1 : ∀ x : Fin n → Bool, (fibCard A M x : ℝ) * φ x =
          ∑ y ∈ A, if restrictOut M y = restrictOut M x then φ y else 0 := by
        intro x
        have hfc : (fibCard A M x : ℝ) = ∑ y ∈ A, if restrictOut M y = restrictOut M x then (1 : ℝ) else 0 := by
          simp [fibCard, fib, Finset.sum_boole]
        rw [hfc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs with hro
        · rw [one_mul, hφ x y hro]
        · ring
      rw [← Finset.sum_div, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcnt : (Finset.univ.filter fun x : Fin n → Bool => restrictOut M y = restrictOut M x).card = 2 ^ M.card := by
        -- Bijection with M → Bool via patch
        have hbij : (Finset.univ.filter fun x : Fin n → Bool => restrictOut M y = restrictOut M x).card =
            (Finset.univ : Finset ({i : Fin n // i ∈ M} → Bool)).card := by
          refine Finset.card_bij (fun x _ a => x a.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x1 hx1 x2 hx2 heq
            have h1 := (restrictOut_eq_iff M x1 y).mp (Finset.mem_filter.mp hx1).2
            have h2 := (restrictOut_eq_iff M x2 y).mp (Finset.mem_filter.mp hx2).2
            funext i
            by_cases hi : i ∈ M
            · exact congrFun heq ⟨i, hi⟩
            · rw [← h1 i hi, ← h2 i hi]
          · intro z _
            let x : Fin n → Bool := fun i => if hi : i ∈ M then z ⟨i, hi⟩ else y i
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (restrictOut_eq_iff M x y).mpr fun i hi => by simp [x, hi]⟩, ?_⟩
            funext a; simp [x, a.2]
        rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel_left₀ _ (by positivity)
    rw [hcore]; ring
  exact hsum_fib

/-- Core bound for (3.9): conditional Cauchy-Schwarz under `P'` for a fixed subset `T`. -/
lemma sum_Pprime_W_le (A : Finset (Fin n → Bool)) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (M T : Finset (Fin n)) (gs : (Fin n → Bool) → ℝ) (hgs : ∀ x, gs x = 0 ∨ gs x = 1)
    (Cind : (Fin n → Bool) → ℝ) (hC0 : ∀ x, 0 ≤ Cind x)
    (hCinv : ∀ x y, restrictOut M y = restrictOut M x → Cind y = Cind x) :
    let Gs : (Fin n → Bool) → ℝ := KM (M \ T) gs
    let cs : (Fin n → Bool) → ℝ := fun x => ∑ i ∈ M \ T, (u_val A M i x) ^ 2
    let Ws : (Fin n → Bool) → ℝ := fun x =>
      if Gs x = 0 then 0 else Cind x * gs x * (Gs x) ^ (-(1 / 2 : ℝ)) * Real.exp (-cs x / 2)
    ∑ x : Fin n → Bool, Pprime A h M x * Ws x ≤ ∑ x : Fin n → Bool, Pprime A h M x * Cind x := by
  intro Gs cs Ws
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Average both sides over z : Fin n → Bool via patch_swap_bijective (M \ T)
  have havg : ∀ φ : (Fin n → Bool) → ℝ,
      ∑ x : Fin n → Bool, φ x = (∑ x : Fin n → Bool, ∑ z : Fin n → Bool, φ (patch (M \ T) x z)) / (2 : ℝ) ^ n := by
    intro φ
    have hbij : ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, φ (patch (M \ T) x z) =
        ∑ x : Fin n → Bool, ∑ _z : Fin n → Bool, φ x := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_bijective
        (fun p : (Fin n → Bool) × (Fin n → Bool) => (patch (M \ T) p.1 p.2, patch (M \ T) p.2 p.1))
        (patch_swap_bijective (M \ T)) _ _ fun _ => rfl
    rw [hbij]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    exact (mul_div_cancel_left₀ _ (ne_of_gt h2pos)).symm
  rw [havg (fun x => Pprime A h M x * Ws x), havg (fun x => Pprime A h M x * Cind x)]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (le_of_lt h2pos)
  -- For fixed x, compare ∑ z, Pprime(patch) * Ws(patch) ≤ ∑ z, Pprime(patch) * Cind(patch)
  have hinv_all : ∀ z : Fin n → Bool,
      restrictOut M (patch (M \ T) x z) = restrictOut M x := fun z =>
    (restrictOut_eq_iff M x (patch (M \ T) x z)).mpr fun i hi => by simp [patch, hi]
  have hGs_inv : ∀ z : Fin n → Bool, Gs (patch (M \ T) x z) = Gs x := fun z =>
    KM_eq_of_eq_outside fun i hi => by simp [patch, hi]
  have hcs_inv : ∀ z : Fin n → Bool, cs (patch (M \ T) x z) = cs x := by
    intro z; refine Finset.sum_congr rfl fun i hi => ?_
    have hiM : i ∈ M := (Finset.mem_sdiff.mp hi).1
    have hins : insert i M = M := Finset.insert_eq_of_mem hiM
    have hfib_eq : fib A M (patch (M \ T) x z) = fib A M x := by ext y; simp [fib, hinv_all z]
    simp only [u_val, hins, hfib_eq, fibCard]
  have hP_factor : ∀ z : Fin n → Bool,
      Pprime A h M (patch (M \ T) x z) =
        (setWeight h M * ((fibCard A M x : ℝ) / (A.card : ℝ)) *
          (∏ i ∈ M ∩ T, ((1 + u_val A M i x * sign (x i)) / 2)) / (2 : ℝ) ^ (M \ T).card) *
        ∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i)) := by
    intro z
    have hfib_eq : fib A M (patch (M \ T) x z) = fib A M x := by ext y; simp [fib, hinv_all z]
    have hfc_eq : fibCard A M (patch (M \ T) x z) = fibCard A M x := by simp [fibCard, hfib_eq]
    have hu_eq : ∀ i ∈ M, u_val A M i (patch (M \ T) x z) = u_val A M i x := by
      intro i hi; have hins : insert i M = M := Finset.insert_eq_of_mem hi
      simp only [u_val, hins, hfib_eq, hfc_eq]
    have hq_split : qProd A M (patch (M \ T) x z) =
        (∏ i ∈ M ∩ T, ((1 + u_val A M i x * sign (x i)) / 2)) *
        ((∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i))) / (2 : ℝ) ^ (M \ T).card) := by
      unfold qProd
      have hunion : (M ∩ T) ∪ (M \ T) = M := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (M ∩ T) (M \ T) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hsplit : ∏ i ∈ M, ((1 + u_val A M i (patch (M \ T) x z) * sign (patch (M \ T) x z i)) / 2) =
          (∏ i ∈ M ∩ T, ((1 + u_val A M i (patch (M \ T) x z) * sign (patch (M \ T) x z i)) / 2)) *
          (∏ i ∈ M \ T, ((1 + u_val A M i (patch (M \ T) x z) * sign (patch (M \ T) x z i)) / 2)) := by
        rw [← Finset.prod_union hdisj, hunion]
      rw [hsplit]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiM : i ∈ M := (Finset.mem_inter.mp hi).1
        have hiT : i ∈ T := (Finset.mem_inter.mp hi).2
        have hnot : i ∉ M \ T := fun h => (Finset.mem_sdiff.mp h).2 hiT
        rw [hu_eq i hiM]; simp [patch, hnot]
      · rw [Finset.prod_div_distrib, Finset.prod_const]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiM : i ∈ M := (Finset.mem_sdiff.mp hi).1
        rw [hu_eq i hiM]; simp [patch, hi]
    unfold Pprime
    rw [hfc_eq, hq_split]; ring
  set α := setWeight h M * ((fibCard A M x : ℝ) / (A.card : ℝ)) *
    (∏ i ∈ M ∩ T, ((1 + u_val A M i x * sign (x i)) / 2)) / (2 : ℝ) ^ (M \ T).card
  have hα0 : 0 ≤ α := by
    refine div_nonneg (mul_nonneg (mul_nonneg (setWeight_nonneg h0 h1 M) (by positivity)) ?_) (by positivity)
    refine Finset.prod_nonneg fun i _ => ?_
    have hu := abs_u_val_le_one A M i x
    have hle : |u_val A M i x * sign (x i)| ≤ 1 := by rw [abs_mul, abs_sign, mul_one]; exact hu
    linarith [(abs_le.mp hle).1]
  have hrhs_eval : ∑ z : Fin n → Bool, Pprime A h M (patch (M \ T) x z) * Cind (patch (M \ T) x z) =
      α * Cind x * (2 : ℝ) ^ n := by
    have hrew : ∀ z, Pprime A h M (patch (M \ T) x z) * Cind (patch (M \ T) x z) =
        (α * Cind x) * ∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i)) := fun z => by
      rw [hP_factor z, hCinv x _ (hinv_all z)]; ring
    rw [Finset.sum_congr rfl fun z _ => hrew z, ← Finset.mul_sum]
    have havg1 := avg_prod_one_add_mul_sign (M \ T) (fun i => u_val A M i x)
    have hsum1 : ∑ z : Fin n → Bool, ∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i)) = (2 : ℝ) ^ n := by
      rwa [div_eq_iff (ne_of_gt h2pos), one_mul] at havg1
    rw [hsum1]
  rw [hrhs_eval]
  by_cases hGs0 : Gs x = 0
  · have hlhs0 : ∑ z : Fin n → Bool, Pprime A h M (patch (M \ T) x z) * Ws (patch (M \ T) x z) = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [Ws, hGs_inv z, hGs0]
    rw [hlhs0]
    exact mul_nonneg (mul_nonneg hα0 (hC0 x)) (le_of_lt h2pos)
  · have hGs_nonneg : 0 ≤ Gs x := by
      unfold Gs KM
      refine div_nonneg (Finset.sum_nonneg fun z _ => ?_) (le_of_lt h2pos)
      rcases hgs (patch (M \ T) x z) with h | h <;> linarith
    have hGs_pos : 0 < Gs x := lt_of_le_of_ne hGs_nonneg (Ne.symm hGs0)
    have hlhs_rew : ∑ z : Fin n → Bool, Pprime A h M (patch (M \ T) x z) * Ws (patch (M \ T) x z) =
        α * Cind x * (Gs x) ^ (-(1 / 2 : ℝ)) * Real.exp (-cs x / 2) *
          ∑ z : Fin n → Bool, gs (patch (M \ T) x z) * ∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Ws, hGs_inv z, hGs0, ↓reduceIte, hcs_inv z, hCinv x _ (hinv_all z), hP_factor z]
      ring
    rw [hlhs_rew]
    -- Cauchy-Schwarz over z : Fin n → Bool
    have hCS : ∑ z : Fin n → Bool, gs (patch (M \ T) x z) * ∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i)) ≤
        (2 : ℝ) ^ n * (Gs x) ^ (1 / 2 : ℝ) * Real.exp (cs x / 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
        (fun z => gs (patch (M \ T) x z)) (fun z => ∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i)))
      have hsum_gs : ∑ z : Fin n → Bool, (gs (patch (M \ T) x z)) ^ 2 = (2 : ℝ) ^ n * Gs x := by
        have hsq_eq : ∀ z, (gs (patch (M \ T) x z)) ^ 2 = gs (patch (M \ T) x z) := fun z => by
          rcases hgs (patch (M \ T) x z) with h | h <;> simp [h]
        rw [Finset.sum_congr rfl fun z _ => hsq_eq z]
        unfold Gs KM
        exact (mul_div_cancel₀ _ (ne_of_gt h2pos)).symm
      have hsum_p2 : ∑ z : Fin n → Bool, (∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i))) ^ 2 =
          (2 : ℝ) ^ n * ∏ i ∈ M \ T, (1 + (u_val A M i x) ^ 2) := by
        have h := avg_prod_one_add_mul_sign_sq (M \ T) (fun i => u_val A M i x)
        rwa [div_eq_iff (ne_of_gt h2pos), mul_comm] at h
      have hprod_exp : ∏ i ∈ M \ T, (1 + (u_val A M i x) ^ 2) ≤ Real.exp (cs x) := by
        unfold cs
        rw [Real.exp_sum]
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
        linarith [Real.add_one_le_exp ((u_val A M i x) ^ 2)]
      have hsq_le : (∑ z : Fin n → Bool, gs (patch (M \ T) x z) * ∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i))) ^ 2 ≤
          ((2 : ℝ) ^ n * (Gs x) ^ (1 / 2 : ℝ) * Real.exp (cs x / 2)) ^ 2 := by
        have hrhs_sq : ((2 : ℝ) ^ n * (Gs x) ^ (1 / 2 : ℝ) * Real.exp (cs x / 2)) ^ 2 =
            ((2 : ℝ) ^ n * Gs x) * ((2 : ℝ) ^ n * Real.exp (cs x)) := by
          have hGsq : ((Gs x) ^ (1 / 2 : ℝ)) ^ 2 = Gs x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hGs_pos)]; norm_num
          have hEsq : (Real.exp (cs x / 2)) ^ 2 = Real.exp (cs x) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc ((2 : ℝ) ^ n * (Gs x) ^ (1 / 2 : ℝ) * Real.exp (cs x / 2)) ^ 2
              = ((2 : ℝ) ^ n) ^ 2 * ((Gs x) ^ (1 / 2 : ℝ)) ^ 2 * (Real.exp (cs x / 2)) ^ 2 := by ring
            _ = ((2 : ℝ) ^ n) ^ 2 * Gs x * Real.exp (cs x) := by rw [hGsq, hEsq]
            _ = ((2 : ℝ) ^ n * Gs x) * ((2 : ℝ) ^ n * Real.exp (cs x)) := by ring
        rw [hrhs_sq]
        refine le_trans hsq ?_
        rw [hsum_gs, hsum_p2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_exp (le_of_lt h2pos)) (by positivity)
      have hnonneg_rhs : 0 ≤ (2 : ℝ) ^ n * (Gs x) ^ (1 / 2 : ℝ) * Real.exp (cs x / 2) := by positivity
      exact le_of_sq_le_sq hsq_le hnonneg_rhs
    have hcoeff0 : 0 ≤ α * Cind x * (Gs x) ^ (-(1 / 2 : ℝ)) * Real.exp (-cs x / 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα0 (hC0 x)) (Real.rpow_nonneg (le_of_lt hGs_pos) _)) (Real.exp_nonneg _)
    calc α * Cind x * (Gs x) ^ (-(1 / 2 : ℝ)) * Real.exp (-cs x / 2) *
          ∑ z : Fin n → Bool, gs (patch (M \ T) x z) * ∏ i ∈ M \ T, (1 + u_val A M i x * sign (z i))
        ≤ α * Cind x * (Gs x) ^ (-(1 / 2 : ℝ)) * Real.exp (-cs x / 2) *
          ((2 : ℝ) ^ n * (Gs x) ^ (1 / 2 : ℝ) * Real.exp (cs x / 2)) :=
          mul_le_mul_of_nonneg_left hCS hcoeff0
      _ = α * Cind x * (2 : ℝ) ^ n := by
          have hG1 : (Gs x) ^ (-(1 / 2 : ℝ)) * (Gs x) ^ (1 / 2 : ℝ) = 1 := by
            rw [← Real.rpow_add hGs_pos]; norm_num
          have hE1 : Real.exp (-cs x / 2) * Real.exp (cs x / 2) = 1 := by
            rw [← Real.exp_add]; have h0' : -cs x / 2 + cs x / 2 = 0 := by ring
            rw [h0', Real.exp_zero]
          calc α * Cind x * (Gs x) ^ (-(1 / 2 : ℝ)) * Real.exp (-cs x / 2) *
                ((2 : ℝ) ^ n * (Gs x) ^ (1 / 2 : ℝ) * Real.exp (cs x / 2))
              = α * Cind x * (2 : ℝ) ^ n * ((Gs x) ^ (-(1 / 2 : ℝ)) * (Gs x) ^ (1 / 2 : ℝ)) *
                (Real.exp (-cs x / 2) * Real.exp (cs x / 2)) := by ring
            _ = α * Cind x * (2 : ℝ) ^ n := by rw [hG1, hE1, mul_one, mul_one]

/-- Jensen's inequality for `log` on a finite probability distribution:
`∑ i ∈ s, p i * log(X i) ≤ log(∑ i ∈ s, p i * X i)`. -/
lemma jensen_log_finset {ι : Type*} (s : Finset ι) (p X : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum_p : ∑ i ∈ s, p i = 1) (hX : ∀ i ∈ s, 0 < X i) :
    ∑ i ∈ s, p i * Real.log (X i) ≤ Real.log (∑ i ∈ s, p i * X i) := by
  set E := ∑ i ∈ s, p i * X i
  have hEpos : 0 < E := by
    have hne : ∃ i ∈ s, 0 < p i := by
      by_contra hall
      simp only [not_exists, not_and, not_lt] at hall
      have h0 : ∑ i ∈ s, p i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hp i hi)
      linarith
    rcases hne with ⟨i0, hi0, hp0⟩
    calc (0 : ℝ) < p i0 * X i0 := mul_pos hp0 (hX i0 hi0)
      _ ≤ ∑ i ∈ s, p i * X i := Finset.single_le_sum (fun i hi => mul_nonneg (hp i hi) (le_of_lt (hX i hi))) hi0
  have hterm : ∀ i ∈ s, p i * (Real.log (X i) - Real.log E) ≤ p i * (X i / E - 1) := by
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (hp i hi)
    rw [← Real.log_div (ne_of_gt (hX i hi)) (ne_of_gt hEpos)]
    exact Real.log_le_sub_one_of_pos (div_pos (hX i hi) hEpos)
  have hsum := Finset.sum_le_sum hterm
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p, one_mul, mul_one] at hsum
  have hrhs : ∑ i ∈ s, p i * (X i / E) = 1 := by
    have : ∑ i ∈ s, p i * (X i / E) = (∑ i ∈ s, p i * X i) / E := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, div_self (ne_of_gt hEpos)]
  linarith [hsum, hrhs]

set_option maxHeartbeats 400000 in
/-- Lemma 1 (eq. 3.4): For any choice `σ(M, x) ∈ L(A(x) ∩ C(M, x)) ∪ {*}`,
`a ≤ 3 log(m + 1) + 2 Δ_h + E_{M, ν}[c_σ]`. -/
lemma lemma1_entropy_bound (f : (Fin n → Bool) → Bool)
    (hA : (Finset.univ.filter fun x : Fin n → Bool => f x = true).Nonempty)
    {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    {boundT K k : ℕ}
    (hJ : ∀ T : Finset (Fin n), T.card ≤ boundT → Jplus T f ≤ Real.exp 1 * Ef f)
    (A_idx : (Fin n → Bool) → Finset (Fin n)) (hA_card : ∀ x, (A_idx x).card ≤ K)
    (C_idx : Finset (Fin n) → (Fin n → Bool) → Finset (Fin n))
    (hC_card : ∀ M x, (C_idx M x).card ≤ K)
    (hC_inv : ∀ M x y, restrictOut M y = restrictOut M x → C_idx M y = C_idx M x)
    (Ts : Finset (Fin n) → Finset (Fin n)) (hTs_card : ∀ s, s.card ≤ k → (Ts s).card ≤ boundT)
    (sigma : Finset (Fin n) → (Fin n → Bool) → Option (Finset (Fin n)))
    (hsigma : ∀ M x s, x ∈ Finset.univ.filter (fun y => f y = true) → sigma M x = some s →
      s.card ≤ k ∧ s ⊆ A_idx x ∧ s ⊆ C_idx M x) :
    let A := Finset.univ.filter (fun x : Fin n → Bool => f x = true)
    let p := Ef f
    let D := Real.log (1 / p)
    let r := h / (2 - h)
    let a := r * (D - 1)
    let m : ℕ := (K + 1) ^ k
    let c_sigma : Finset (Fin n) → (Fin n → Bool) → ℝ := fun M x =>
      match sigma M x with
      | none => a
      | some s => ∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2
    a ≤ 3 * Real.log ((m : ℝ) + 1) + 2 * Delta_val A h +
      ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => c_sigma M x) := by
  intro A p D r a m c_sigma
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hp_pos : 0 < p := div_pos hApos (by positivity)
  have hr_pos : 0 < r := div_pos h0 (by linarith)
  have h2mh_pos : 0 < 2 - h := by linarith
  have hexp_a : (Real.exp 1 * p) ^ r = Real.exp (-a) := by
    have h1' : Real.exp 1 * p = Real.exp (1 - D) := by
      rw [Real.exp_sub, show Real.exp D = 1 / p from Real.exp_log (div_pos one_pos hp_pos)]
      field_simp [ne_of_gt hp_pos]
    rw [h1', ← Real.exp_mul]
    congr 1; simp only [a]; ring
  let gs : Finset (Fin n) → (Fin n → Bool) → ℝ := fun s x =>
    if x ∈ A ∧ s ⊆ A_idx x then 1 else 0
  let Gs : Finset (Fin n) → Finset (Fin n) → (Fin n → Bool) → ℝ := fun s M x =>
    KM (M \ Ts s) (gs s) x
  let G_sigma : Finset (Fin n) → (Fin n → Bool) → ℝ := fun M x =>
    match sigma M x with
    | none => Real.exp (-a)
    | some s => Gs s M x
  -- Step 1 (eq. 3.5): for |s| ≤ k, E_{M, μ}[Gs^2] ≤ exp(-a) * E_μ[gs]
  have h35 : ∀ s : Finset (Fin n), s.card ≤ k →
      ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => (Gs s M x) ^ 2) ≤
        Real.exp (-a) * Emu (gs s) := by
    intro s hsk
    have hhc := hypercontractive_sdiff (Ts s) (le_of_lt h0) (le_of_lt h1) (gs s)
    refine le_trans hhc ?_
    have hpow_gs : ∀ y, |gs s y| ^ (2 - h) = gs s y := fun y => by
      simp only [gs]; split_ifs
      · simp
      · simp [Real.zero_rpow (ne_of_gt h2mh_pos)]
    simp only [hpow_gs]
    have h2div : 2 / (2 - h) = 1 + r := by simp only [r]; field_simp [ne_of_gt h2mh_pos]; ring
    rw [h2div]
    have hKM_le : ∀ x, KM (Ts s)ᶜ (gs s) x ≤ Real.exp 1 * p := by
      intro x
      refine le_trans ?_ (hJ (Ts s) (hTs_card s hsk))
      unfold KM Jplus projSet
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsub : (Finset.univ.filter fun z : Fin n → Bool =>
          patch (Ts s)ᶜ x z ∈ A ∧ s ⊆ A_idx (patch (Ts s)ᶜ x z)) ⊆
          Finset.univ.filter (fun z : Fin n → Bool =>
            ∃ y : Fin n → Bool, (∀ i, i ∉ Ts s → y i = z i) ∧ f y = true) := by
        intro z hz
        have hmem := (Finset.mem_filter.mp hz).2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, patch (Ts s)ᶜ x z, ?_, (Finset.mem_filter.mp hmem).2⟩
        intro i hi
        simp [patch, Finset.mem_compl, hi]
      have hcard := Finset.card_le_card hsub
      have hsum : ∑ z : Fin n → Bool, gs s (patch (Ts s)ᶜ x z) =
          ((Finset.univ.filter fun z : Fin n → Bool =>
            patch (Ts s)ᶜ x z ∈ A ∧ s ⊆ A_idx (patch (Ts s)ᶜ x z)).card : ℝ) := by
        simp [gs, Finset.sum_boole]
      rw [hsum]
      exact_mod_cast hcard
    have hpt : ∀ x, (KM (Ts s)ᶜ (gs s) x) ^ (1 + r) ≤ Real.exp (-a) * KM (Ts s)ᶜ (gs s) x := by
      intro x
      have hK0 : 0 ≤ KM (Ts s)ᶜ (gs s) x := by
        unfold KM; refine div_nonneg (Finset.sum_nonneg fun z _ => by simp only [gs]; split_ifs <;> norm_num) (by positivity)
      by_cases hKz : KM (Ts s)ᶜ (gs s) x = 0
      · rw [hKz, Real.zero_rpow (by linarith), mul_zero]
      · have hKpos : 0 < KM (Ts s)ᶜ (gs s) x := lt_of_le_of_ne hK0 (Ne.symm hKz)
        rw [Real.rpow_add hKpos, Real.rpow_one, mul_comm, ← hexp_a]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hK0 (hKM_le x) (le_of_lt hr_pos)) hK0
    calc Emu (fun x => (KM (Ts s)ᶜ (gs s) x) ^ (1 + r))
        ≤ Emu (fun x => Real.exp (-a) * KM (Ts s)ᶜ (gs s) x) := Emu_mono hpt
      _ = Real.exp (-a) * Emu (KM (Ts s)ᶜ (gs s)) := Emu_mul_const _ _
      _ = Real.exp (-a) * Emu (gs s) := by rw [Emu_KM]
  -- Step 2 (eq. 3.6): E_{M, ν}[G_σ] ≤ (m + 1) * exp(-a) and E_{M, ν}[-log G_σ] ≥ a - log(m + 1)
  have hG_pos : ∀ M, ∀ x ∈ A, 0 < G_sigma M x := by
    intro M x hx
    simp only [G_sigma]
    cases hsig : sigma M x with
    | none => exact Real.exp_pos _
    | some s =>
        have ⟨_, hsA, _⟩ := hsigma M x s hx hsig
        unfold Gs KM
        refine div_pos ?_ (by positivity)
        have hx_patch : patch (M \ Ts s) x x = x := by funext i; simp [patch]
        calc (0 : ℝ) < gs s (patch (M \ Ts s) x x) := by simp [gs, hx_patch, hx, hsA]
          _ ≤ ∑ z : Fin n → Bool, gs s (patch (M \ Ts s) x z) :=
              Finset.single_le_sum (f := fun z => gs s (patch (M \ Ts s) x z))
                (fun z _ => by simp only [gs]; split_ifs <;> norm_num) (Finset.mem_univ x)
  have hEG_le : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => G_sigma M x) ≤
      ((m : ℝ) + 1) * Real.exp (-a) := by
    let allS := (Finset.univ : Finset (Finset (Fin n))).filter fun s => s.card ≤ k
    have hpt : ∀ M, ∀ x ∈ A, G_sigma M x ≤ Real.exp (-a) + ∑ s ∈ allS, gs s x * Gs s M x := by
      intro M x hx
      simp only [G_sigma]
      cases hsig : sigma M x with
      | none =>
          have hsum0 : 0 ≤ ∑ s ∈ allS, gs s x * Gs s M x :=
            Finset.sum_nonneg fun s _ => mul_nonneg (by simp only [gs]; split_ifs <;> norm_num)
              (by unfold Gs KM; exact div_nonneg (Finset.sum_nonneg fun z _ => by simp only [gs]; split_ifs <;> norm_num) (by positivity))
          linarith
      | some s =>
          have ⟨hsk, hsA, _⟩ := hsigma M x s hx hsig
          have hs_mem : s ∈ allS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk⟩
          have hgs1 : gs s x = 1 := by simp [gs, hx, hsA]
          have hle : Gs s M x ≤ ∑ s' ∈ allS, gs s' x * Gs s' M x := by
            calc Gs s M x = gs s x * Gs s M x := by rw [hgs1, one_mul]
              _ ≤ ∑ s' ∈ allS, gs s' x * Gs s' M x :=
                  Finset.single_le_sum (f := fun s' => gs s' x * Gs s' M x)
                    (fun s' _ => mul_nonneg (by simp only [gs]; split_ifs <;> norm_num)
                      (by dsimp only [Gs]; unfold KM; exact div_nonneg (Finset.sum_nonneg fun z _ => by simp only [gs]; split_ifs <;> norm_num) (by positivity)))
                    hs_mem
          linarith [Real.exp_pos (-a)]
    have hstep1 : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => G_sigma M x) ≤
        Real.exp (-a) + p⁻¹ * ∑ s ∈ allS, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => (Gs s M x) ^ 2) := by
      have hEnu_le : ∀ M, Enu A (fun x => G_sigma M x) ≤
          Real.exp (-a) + p⁻¹ * ∑ s ∈ allS, Emu (fun x => (Gs s M x) ^ 2) := by
        intro M
        have h1' : Enu A (fun x => G_sigma M x) ≤
            Enu A (fun x => Real.exp (-a) + ∑ s ∈ allS, gs s x * Gs s M x) := by
          unfold Enu
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => hpt M x hx) (le_of_lt hApos)
        refine le_trans h1' (le_of_eq ?_)
        unfold Enu
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div,
            mul_div_cancel_left₀ _ (ne_of_gt hApos)]
        congr 1
        rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [Gs]
        rw [Emu_KM_sq (M \ Ts s) (gs s)]
        unfold Emu p Ef
        have hsum_A : ∑ x : Fin n → Bool, gs s x * KM (M \ Ts s) (gs s) x =
            ∑ x ∈ A, gs s x * KM (M \ Ts s) (gs s) x := by
          rw [← Finset.sum_subset (Finset.subset_univ A)]
          intro x _ hxA; simp [gs, hxA]
        rw [hsum_A]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        change (∑ x ∈ A, gs s x * KM (M \ Ts s) (gs s) x) / (A.card : ℝ) =
          ((A.card : ℝ) / (2 : ℝ) ^ n)⁻¹ * ((∑ x ∈ A, gs s x * KM (M \ Ts s) (gs s) x) / (2 : ℝ) ^ n)
        rw [inv_div, div_mul_div_comm, mul_comm ((2 : ℝ) ^ n), mul_div_mul_right _ _ (ne_of_gt h2pos)]
      calc ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => G_sigma M x)
          ≤ ∑ M : Finset (Fin n), setWeight h M *
              (Real.exp (-a) + p⁻¹ * ∑ s ∈ allS, Emu (fun x => (Gs s M x) ^ 2)) :=
            Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hEnu_le M) (setWeight_nonneg (le_of_lt h0) (le_of_lt h1) M)
        _ = Real.exp (-a) + p⁻¹ * ∑ s ∈ allS, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => (Gs s M x) ^ 2) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_setWeight, one_mul]
            congr 1
            have hpull : ∀ M : Finset (Fin n), setWeight h M * (p⁻¹ * ∑ s ∈ allS, Emu (fun x => (Gs s M x) ^ 2)) =
                p⁻¹ * ∑ s ∈ allS, setWeight h M * Emu (fun x => (Gs s M x) ^ 2) := fun M => by
              rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => by ring
            rw [Finset.sum_congr rfl fun M _ => hpull M, ← Finset.mul_sum, Finset.sum_comm]
    refine le_trans hstep1 ?_
    have hstep2 : ∑ s ∈ allS, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => (Gs s M x) ^ 2) ≤
        Real.exp (-a) * ∑ s ∈ allS, Emu (gs s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s hs => h35 s (Finset.mem_filter.mp hs).2
    have hstep3 : p⁻¹ * ∑ s ∈ allS, Emu (gs s) ≤ (m : ℝ) := by
      have hrew : p⁻¹ * ∑ s ∈ allS, Emu (gs s) = Enu A (fun x => ((L_sub k (A_idx x)).card : ℝ)) := by
        unfold Enu Emu p Ef
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [← Finset.sum_div, Finset.sum_comm]
        have hsum_A : ∑ x : Fin n → Bool, ∑ s ∈ allS, gs s x =
            ∑ x ∈ A, ((L_sub k (A_idx x)).card : ℝ) := by
          rw [← Finset.sum_subset (Finset.subset_univ A)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hfilt : allS.filter (fun s => s ⊆ A_idx x) = L_sub k (A_idx x) := by
              ext s; simp [allS, L_sub]; tauto
            have heq_ite : ∑ s ∈ allS, gs s x = ∑ s ∈ allS, if s ⊆ A_idx x then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun s _ => by simp [gs, hx]
            rw [heq_ite, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
          · intro x _ hxA; exact Finset.sum_eq_zero fun s _ => by simp [gs, hxA]
        rw [hsum_A]
        change ((A.card : ℝ) / (2 : ℝ) ^ n)⁻¹ * ((∑ x ∈ A, ((L_sub k (A_idx x)).card : ℝ)) / (2 : ℝ) ^ n) =
          (∑ x ∈ A, ((L_sub k (A_idx x)).card : ℝ)) / (A.card : ℝ)
        rw [inv_div, div_mul_div_comm, mul_comm ((2 : ℝ) ^ n), mul_div_mul_right _ _ (ne_of_gt h2pos)]
      rw [hrew]
      unfold Enu
      calc (∑ x ∈ A, ((L_sub k (A_idx x)).card : ℝ)) / (A.card : ℝ)
          ≤ (∑ _x ∈ A, (m : ℝ)) / (A.card : ℝ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (le_of_lt hApos)
            exact_mod_cast L_sub_card_le (hA_card x)
        _ = (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hApos)]
    calc Real.exp (-a) + p⁻¹ * ∑ s ∈ allS, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => (Gs s M x) ^ 2)
        ≤ Real.exp (-a) + p⁻¹ * (Real.exp (-a) * ∑ s ∈ allS, Emu (gs s)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hstep2 (by positivity)) _
      _ = Real.exp (-a) + Real.exp (-a) * (p⁻¹ * ∑ s ∈ allS, Emu (gs s)) := by ring
      _ ≤ Real.exp (-a) + Real.exp (-a) * (m : ℝ) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hstep3 (Real.exp_nonneg _)) _
      _ = ((m : ℝ) + 1) * Real.exp (-a) := by ring
  -- Apply Jensen to get (3.6): E_{M, ν}[-log G_σ] ≥ a - log(m + 1)
  have h36 : a - Real.log ((m : ℝ) + 1) ≤
      ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => -Real.log (G_sigma M x)) := by
    let sP : Finset (Finset (Fin n) × (Fin n → Bool)) := Finset.univ ×ˢ A
    let wP : Finset (Fin n) × (Fin n → Bool) → ℝ := fun q => setWeight h q.1 / (A.card : ℝ)
    have hwP_sum : ∑ q ∈ sP, wP q = 1 := by
      rw [Finset.sum_product]
      simp only [wP, Finset.sum_const, nsmul_eq_mul]
      simp only [mul_div_cancel₀ _ (ne_of_gt hApos), sum_setWeight]
    have hj := jensen_log_finset sP wP (fun q => G_sigma q.1 q.2)
      (fun q _ => div_nonneg (setWeight_nonneg (le_of_lt h0) (le_of_lt h1) q.1) (le_of_lt hApos))
      hwP_sum (fun q hq => hG_pos q.1 q.2 (Finset.mem_product.mp hq).2)
    have hlhs_eq : ∑ q ∈ sP, wP q * Real.log (G_sigma q.1 q.2) =
        -(∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => -Real.log (G_sigma M x))) := by
      rw [Finset.sum_product]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun M _ => ?_
      unfold Enu
      simp only [wP, Finset.sum_neg_distrib, neg_div, mul_neg, neg_neg, ← Finset.mul_sum,
        mul_div_assoc']
      ring
    have hrhs_eq : ∑ q ∈ sP, wP q * G_sigma q.1 q.2 =
        ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => G_sigma M x) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun M _ => ?_
      unfold Enu; simp only [wP, ← Finset.mul_sum, mul_div_assoc']; ring
    rw [hlhs_eq, hrhs_eq] at hj
    have hlog_le : Real.log (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => G_sigma M x)) ≤
        Real.log ((m : ℝ) + 1) - a := by
      have hpos_sum : 0 < ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => G_sigma M x) := by
        rw [← hrhs_eq]
        have hpos_M : ∃ M : Finset (Fin n), 0 < setWeight h M := ⟨∅, by unfold setWeight; positivity⟩
        rcases hpos_M with ⟨M0, hM0⟩
        rcases hA with ⟨x0, hx0⟩
        calc (0 : ℝ) < wP (M0, x0) * G_sigma M0 x0 :=
              mul_pos (div_pos hM0 hApos) (hG_pos M0 x0 hx0)
          _ ≤ ∑ q ∈ sP, wP q * G_sigma q.1 q.2 :=
              Finset.single_le_sum (fun q hq => mul_nonneg (div_nonneg (setWeight_nonneg (le_of_lt h0) (le_of_lt h1) q.1) (le_of_lt hApos))
                (le_of_lt (hG_pos q.1 q.2 (Finset.mem_product.mp hq).2))) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hx0⟩)
      calc Real.log (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => G_sigma M x))
          ≤ Real.log (((m : ℝ) + 1) * Real.exp (-a)) := Real.log_le_log hpos_sum hEG_le
        _ = Real.log ((m : ℝ) + 1) - a := by
            rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp]; ring
    linarith [hj, hlog_le]
  -- Step 3 (eq. 3.9): E_{P'}[W_σ] ≤ m + 1
  let W_sigma : Finset (Fin n) → (Fin n → Bool) → ℝ := fun M x =>
    match sigma M x with
    | none => 1
    | some s =>
        if Gs s M x = 0 then 0
        else (if s ⊆ C_idx M x then (1 : ℝ) else 0) * gs s x * (Gs s M x) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2) / 2)
  have h39 : ∑ M : Finset (Fin n), ∑ x : Fin n → Bool, Pprime A h M x * W_sigma M x ≤ (m : ℝ) + 1 := by
    let allS := (Finset.univ : Finset (Finset (Fin n))).filter fun s => s.card ≤ k
    let Ws_fn : Finset (Fin n) → Finset (Fin n) → (Fin n → Bool) → ℝ := fun s M x =>
      if Gs s M x = 0 then 0
      else (if s ⊆ C_idx M x then (1 : ℝ) else 0) * gs s x * (Gs s M x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2) / 2)
    have hptW : ∀ M x, W_sigma M x ≤ 1 + ∑ s ∈ allS, Ws_fn s M x := by
      intro M x
      have hWs0 : ∀ s, 0 ≤ Ws_fn s M x := fun s => by
        dsimp only [Ws_fn]
        by_cases hG0 : Gs s M x = 0
        · simp [hG0]
        · rw [if_neg hG0]
          refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (Real.rpow_nonneg ?_ _)) (Real.exp_nonneg _)
          · split_ifs <;> norm_num
          · simp only [gs]; split_ifs <;> norm_num
          · unfold Gs KM; exact div_nonneg (Finset.sum_nonneg fun z _ => by simp only [gs]; split_ifs <;> norm_num) (by positivity)
      simp only [W_sigma]
      cases hsig : sigma M x with
      | none => linarith [Finset.sum_nonneg fun s (_ : s ∈ allS) => hWs0 s]
      | some s =>
          by_cases hxA : x ∈ A
          · have ⟨hsk, _, _⟩ := hsigma M x s hxA hsig
            have hs_mem : s ∈ allS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk⟩
            have hle := Finset.single_le_sum (fun s' _ => hWs0 s') hs_mem
            linarith
          · have hgs0 : gs s x = 0 := by simp [gs, hxA]
            have h0' : (if Gs s M x = 0 then 0 else (if s ⊆ C_idx M x then (1 : ℝ) else 0) * gs s x *
                (Gs s M x) ^ (-(1 / 2 : ℝ)) * Real.exp (-(∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2) / 2)) = 0 := by
              rw [hgs0]; split_ifs <;> ring
            dsimp only
            rw [h0']
            linarith [Finset.sum_nonneg fun s' (_ : s' ∈ allS) => hWs0 s']
    calc ∑ M : Finset (Fin n), ∑ x : Fin n → Bool, Pprime A h M x * W_sigma M x
        ≤ ∑ M : Finset (Fin n), ∑ x : Fin n → Bool, Pprime A h M x * (1 + ∑ s ∈ allS, Ws_fn s M x) :=
          Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hptW M x) (Pprime_nonneg A (le_of_lt h0) (le_of_lt h1) M x)
      _ = (∑ M : Finset (Fin n), ∑ x : Fin n → Bool, Pprime A h M x * 1) +
          ∑ s ∈ allS, ∑ M : Finset (Fin n), ∑ x : Fin n → Bool, Pprime A h M x * Ws_fn s M x := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          calc ∑ M : Finset (Fin n), ∑ x : Fin n → Bool, ∑ s ∈ allS, Pprime A h M x * Ws_fn s M x
              = ∑ M : Finset (Fin n), ∑ s ∈ allS, ∑ x : Fin n → Bool, Pprime A h M x * Ws_fn s M x :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ s ∈ allS, ∑ M : Finset (Fin n), ∑ x : Fin n → Bool, Pprime A h M x * Ws_fn s M x :=
                  Finset.sum_comm
      _ ≤ 1 + ∑ s ∈ allS, ∑ M : Finset (Fin n), ∑ x : Fin n → Bool,
            Pprime A h M x * (if s ⊆ C_idx M x then (1 : ℝ) else 0) := by
          have h1_eq : ∑ M : Finset (Fin n), ∑ x : Fin n → Bool, Pprime A h M x * 1 = 1 := by
            simp only [sum_Pprime_invariant A h _ (fun _ => 1) (fun _ _ _ => rfl)]
            have hEnu1 : Enu A (fun _ => (1 : ℝ)) = 1 := by
              unfold Enu; simp [div_self (ne_of_gt hApos)]
            simp [hEnu1, sum_setWeight]
          rw [h1_eq]
          refine add_le_add_right (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun M _ => ?_) _
          exact sum_Pprime_W_le A (le_of_lt h0) (le_of_lt h1) M (Ts s) (gs s)
            (fun x => by simp only [gs]; split_ifs <;> simp)
            (fun x => if s ⊆ C_idx M x then 1 else 0) (fun x => by split_ifs <;> norm_num)
            (fun x y hro => by simp [hC_inv M x y hro])
      _ ≤ 1 + (m : ℝ) := by
          refine add_le_add_right ?_ 1
          have hswap : ∑ s ∈ allS, ∑ M : Finset (Fin n), ∑ x : Fin n → Bool,
                Pprime A h M x * (if s ⊆ C_idx M x then (1 : ℝ) else 0) =
              ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => ((L_sub k (C_idx M x)).card : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun M _ => ?_
            rw [Finset.sum_comm]
            have hcomb : ∑ x : Fin n → Bool, ∑ s ∈ allS, Pprime A h M x * (if s ⊆ C_idx M x then (1 : ℝ) else 0) =
                ∑ x : Fin n → Bool, Pprime A h M x * ((L_sub k (C_idx M x)).card : ℝ) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              have hfilt : allS.filter (fun s => s ⊆ C_idx M x) = L_sub k (C_idx M x) := by
                ext s; simp [allS, L_sub]; tauto
              rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hcomb]
            exact sum_Pprime_invariant A h M (fun x => ((L_sub k (C_idx M x)).card : ℝ))
              (fun x y hro => by simp [hC_inv M x y hro])
          rw [hswap]
          calc ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => ((L_sub k (C_idx M x)).card : ℝ))
              ≤ ∑ M : Finset (Fin n), setWeight h M * (m : ℝ) := by
                refine Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left ?_ (setWeight_nonneg (le_of_lt h0) (le_of_lt h1) M)
                unfold Enu
                calc (∑ x ∈ A, ((L_sub k (C_idx M x)).card : ℝ)) / (A.card : ℝ)
                    ≤ (∑ _x ∈ A, (m : ℝ)) / (A.card : ℝ) := by
                      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (le_of_lt hApos)
                      exact_mod_cast L_sub_card_le (hC_card M x)
                  _ = (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hApos)]
            _ = (m : ℝ) := by rw [← Finset.sum_mul, sum_setWeight, one_mul]
      _ = (m : ℝ) + 1 := add_comm _ _
  -- Step 4: Combine KL divergence with Jensen on W_σ * P' / P
  have hW_on_A : ∀ M, ∀ x ∈ A, W_sigma M x = (G_sigma M x) ^ (-(1 / 2 : ℝ)) * Real.exp (-c_sigma M x / 2) := by
    intro M x hx
    simp only [W_sigma, G_sigma, c_sigma]
    cases hsig : sigma M x with
    | none =>
        symm
        rw [← Real.exp_mul, ← Real.exp_add]
        have : -a * -(1 / 2 : ℝ) + -a / 2 = 0 := by ring
        rw [this, Real.exp_zero]
    | some s =>
        have ⟨_, hsA, hsC⟩ := hsigma M x s hx hsig
        have hGpos : Gs s M x ≠ 0 := by
          have := hG_pos M x hx; simp only [G_sigma, hsig] at this; exact ne_of_gt this
        simp [hGpos, hsC, gs, hx, hsA]
  let sP : Finset (Finset (Fin n) × (Fin n → Bool)) := Finset.univ ×ˢ A
  let wP : Finset (Fin n) × (Fin n → Bool) → ℝ := fun q => setWeight h q.1 / (A.card : ℝ)
  have hwP_pos : ∀ q ∈ sP, 0 < wP q := fun q _ =>
    div_pos (by unfold setWeight; exact mul_pos (pow_pos h0 _) (pow_pos (by linarith) _)) hApos
  have hwP_sum : ∑ q ∈ sP, wP q = 1 := by
    rw [Finset.sum_product]
    simp only [wP, Finset.sum_const, nsmul_eq_mul]
    simp only [mul_div_cancel₀ _ (ne_of_gt hApos), sum_setWeight]
  let X : Finset (Fin n) × (Fin n → Bool) → ℝ := fun q =>
    W_sigma q.1 q.2 * Pprime A h q.1 q.2 / wP q
  have hX_pos : ∀ q ∈ sP, 0 < X q := by
    intro ⟨M, x⟩ hq
    have hxA : x ∈ A := (Finset.mem_product.mp hq).2
    have hWpos : 0 < W_sigma M x := by
      rw [hW_on_A M x hxA]
      exact mul_pos (Real.rpow_pos_of_pos (hG_pos M x hxA) _) (Real.exp_pos _)
    have hPpos : 0 < Pprime A h M x := by
      unfold Pprime
      exact mul_pos (mul_pos (by unfold setWeight; exact mul_pos (pow_pos h0 _) (pow_pos (by linarith) _))
        (div_pos (Nat.cast_pos.mpr (fibCard_pos A hxA)) hApos)) (qProd_pos_of_mem A M hxA)
    exact div_pos (mul_pos hWpos hPpos) (hwP_pos (M, x) hq)
  have hj2 := jensen_log_finset sP wP X (fun q hq => le_of_lt (hwP_pos q hq)) hwP_sum hX_pos
  have hrhs_le : ∑ q ∈ sP, wP q * X q ≤ (m : ℝ) + 1 := by
    have heq : ∑ q ∈ sP, wP q * X q = ∑ M : Finset (Fin n), ∑ x ∈ A, Pprime A h M x * W_sigma M x := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun x hx => ?_
      have hwne : wP (M, x) ≠ 0 := ne_of_gt (hwP_pos (M, x) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩))
      simp only [X]; field_simp [hwne]
    rw [heq]
    refine le_trans ?_ h39
    refine Finset.sum_le_sum fun M _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) ?_
    intro x _ _
    refine mul_nonneg (Pprime_nonneg A (le_of_lt h0) (le_of_lt h1) M x) ?_
    dsimp only [W_sigma]; cases sigma M x with
    | none => norm_num
    | some s =>
        dsimp only
        by_cases hG0 : Gs s M x = 0
        · simp [hG0]
        · rw [if_neg hG0]
          refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (Real.rpow_nonneg ?_ _)) (Real.exp_nonneg _)
          · split_ifs <;> norm_num
          · simp only [gs]; split_ifs <;> norm_num
          · unfold Gs KM; exact div_nonneg (Finset.sum_nonneg fun z _ => by simp only [gs]; split_ifs <;> norm_num) (by positivity)
  have hsumX_pos : 0 < ∑ q ∈ sP, wP q * X q := by
    rcases hA with ⟨x0, hx0⟩
    have hmem : (∅, x0) ∈ sP := Finset.mem_product.mpr ⟨Finset.mem_univ _, hx0⟩
    calc (0 : ℝ) < wP (∅, x0) * X (∅, x0) := mul_pos (hwP_pos _ hmem) (hX_pos _ hmem)
      _ ≤ ∑ q ∈ sP, wP q * X q := Finset.single_le_sum (fun q hq => mul_nonneg (le_of_lt (hwP_pos q hq)) (le_of_lt (hX_pos q hq))) hmem
  have hlog_rhs : Real.log (∑ q ∈ sP, wP q * X q) ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log hsumX_pos hrhs_le
  -- Evaluate LHS of hj2 = (1/2) E[-log G_σ - c_σ] - Δ_h
  have hlhs_eval : ∑ q ∈ sP, wP q * Real.log (X q) =
      (1 / 2) * (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => -Real.log (G_sigma M x))) -
      (1 / 2) * (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => c_sigma M x)) -
      Delta_val A h := by
    rw [Finset.sum_product]
    unfold Delta_val
    simp only [gR_eq_KL A hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    unfold Enu
    simp only [wP, mul_div_assoc', ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [show setWeight h M / (A.card : ℝ) * Real.log (X (M, x)) =
      setWeight h M * Real.log (X (M, x)) / (A.card : ℝ) by ring]
    congr 1
    have hW := hW_on_A M x hx
    have hGpos := hG_pos M x hx
    have hqpos := qProd_pos_of_mem A M hx
    have hNpos : (0 : ℝ) < (fibCard A M x : ℝ) := Nat.cast_pos.mpr (fibCard_pos A hx)
    have hsw_pos : 0 < setWeight h M := by
      unfold setWeight; exact mul_pos (pow_pos h0 _) (pow_pos (by linarith) _)
    have hX_simp : X (M, x) = (G_sigma M x) ^ (-(1 / 2 : ℝ)) * Real.exp (-c_sigma M x / 2) *
        ((fibCard A M x : ℝ) * qProd A M x) := by
      simp only [X, hW, Pprime, wP]
      field_simp [ne_of_gt hApos, ne_of_gt hsw_pos]
    have hlog_X : Real.log (X (M, x)) =
        -(1 / 2) * Real.log (G_sigma M x) - (1 / 2) * c_sigma M x -
        Real.log ((1 / (fibCard A M x : ℝ)) / qProd A M x) := by
      rw [hX_simp,
          Real.log_mul (ne_of_gt (mul_pos (Real.rpow_pos_of_pos hGpos _) (Real.exp_pos _)))
            (ne_of_gt (mul_pos hNpos hqpos)),
          Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hGpos _)) (ne_of_gt (Real.exp_pos _)),
          Real.log_rpow hGpos, Real.log_exp,
          Real.log_mul (ne_of_gt hNpos) (ne_of_gt hqpos),
          Real.log_div (by positivity) (ne_of_gt hqpos),
          Real.log_div one_ne_zero (ne_of_gt hNpos), Real.log_one]
      ring
    rw [hlog_X]; ring
  linarith [hj2, hlog_rhs, hlhs_eval, h36]

end Section3

-- ============================================================================
-- PART 4: Scale Bound, Proposition 1, KKL Greedy, Minimization, Master Theorem
-- ============================================================================

section Section3Prop1

variable {n : ℕ}

set_option maxHeartbeats 400000 in
/-- Non-asymptotic single-scale inequality combining Lemma 1 with (2.8), (2.9), (3.11), (3.15). -/
lemma prop1_scale_bound (f : (Fin n → Bool) → Bool)
    (hA : (Finset.univ.filter fun x : Fin n → Bool => f x = true).Nonempty)
    {j : ℕ} (hj : 1 ≤ j)
    {η τ : ℝ} (hη : 0 < η) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {K k boundT : ℕ} (hKpos : 0 < K) (_hkpos : 1 ≤ k)
    (hKT : (K : ℝ) / τ ≤ (boundT : ℝ))
    (hJ : ∀ T : Finset (Fin n), T.card ≤ boundT → Jplus T f ≤ Real.exp 1 * Ef f)
    (hD1 : 1 ≤ Real.log (1 / Ef f)) :
    let A := Finset.univ.filter (fun x : Fin n → Bool => f x = true)
    let h := (2 : ℝ) ^ (-(j : ℤ))
    let r := h / (2 - h)
    let D := Real.log (1 / Ef f)
    let a := r * (D - 1)
    let m : ℕ := (K + 1) ^ k
    let B := B_val A
    a ≤ 3 * Real.log ((m : ℝ) + 1) + 2 * Delta_val A h +
      h * η * B + 8 * h * (F_val A j - F_val A (j - 1)) +
      a * (3 * B / (η * (K : ℝ)) + (m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ)) := by
  classical
  intro A h r D a m B
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hp_pos : 0 < Ef f := div_pos hApos (by positivity)
  have hh0 : 0 < h := by positivity
  have hh_half : h ≤ 1 / 2 := by
    simp only [h]
    calc (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hh1 : h < 1 := by linarith
  have hr0 : 0 < r := div_pos hh0 (by linarith)
  have hr1 : r ≤ 1 := by
    simp only [r]; rw [div_le_one (by linarith)]; linarith
  have ha0 : 0 ≤ a := mul_nonneg (le_of_lt hr0) (by linarith)
  -- Raw and truncated index sets A0, C0, A_idx, C_idx
  let A0 : (Fin n → Bool) → Finset (Fin n) := fun x =>
    Finset.univ.filter fun i : Fin n => η / 2 ≤ |ubar A h i x|
  let C0 : Finset (Fin n) → (Fin n → Bool) → Finset (Fin n) := fun M x =>
    M.filter fun i : Fin n => η ≤ |u_val A M i x|
  let A_idx : (Fin n → Bool) → Finset (Fin n) := fun x => if (A0 x).card ≤ K then A0 x else ∅
  let C_idx : Finset (Fin n) → (Fin n → Bool) → Finset (Fin n) := fun M x =>
    if (C0 M x).card ≤ K then C0 M x else ∅
  have hA_card : ∀ x, (A_idx x).card ≤ K := fun x => by
    simp only [A_idx]; split_ifs with hle
    · exact hle
    · simp
  have hC_card : ∀ M x, (C_idx M x).card ≤ K := fun M x => by
    simp only [C_idx]; split_ifs with hle
    · exact hle
    · simp
  have hC0_inv : ∀ M x y, restrictOut M y = restrictOut M x → C0 M y = C0 M x := by
    intro M x y hro
    ext i
    simp only [C0, Finset.mem_filter]
    refine and_congr_right fun hiM => ?_
    have hins : insert i M = M := Finset.insert_eq_of_mem hiM
    have hfib : fib A M y = fib A M x := by ext z; simp [fib, hro]
    simp only [u_val, hins, hfib, fibCard]
  have hC_inv : ∀ M x y, restrictOut M y = restrictOut M x → C_idx M y = C_idx M x := by
    intro M x y hro; simp only [C_idx, hC0_inv M x y hro]
  -- Define π_s and T_s
  let pi_s : Finset (Fin n) → ℝ := fun s => Enu A (fun x => if s ⊆ A_idx x then (1 : ℝ) else 0)
  let Ts : Finset (Fin n) → Finset (Fin n) := fun s =>
    Finset.univ.filter fun i : Fin n => τ * pi_s s < pi_s (insert i s)
  have hpi_nonneg : ∀ s, 0 ≤ pi_s s := fun s =>
    div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num) (le_of_lt hApos)
  have hTs_card : ∀ s : Finset (Fin n), s.card ≤ k → (Ts s).card ≤ boundT := by
    intro s _
    by_cases hpi0 : pi_s s = 0
    · have hTe : Ts s = ∅ := by
        ext i; simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt, hpi0, mul_zero]
        have hle : pi_s (insert i s) ≤ pi_s s := by
          unfold pi_s Enu
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (le_of_lt hApos)
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (Finset.subset_insert i s |>.trans h1) h2
          · norm_num
          · exact le_rfl
        linarith
      rw [hTe]; simp
    · have hpipos : 0 < pi_s s := lt_of_le_of_ne (hpi_nonneg s) (Ne.symm hpi0)
      have hsum_pi : ∑ i : Fin n, pi_s (insert i s) ≤ (K : ℝ) * pi_s s := by
        unfold pi_s Enu
        rw [← Finset.sum_div, Finset.sum_comm, mul_div_assoc', Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (le_of_lt hApos)
        by_cases hsA : s ⊆ A_idx x
        · simp only [hsA, ↓reduceIte, mul_one]
          have hfilt : (Finset.univ.filter fun i : Fin n => insert i s ⊆ A_idx x) = A_idx x := by
            ext i; simp [Finset.insert_subset_iff, hsA]
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hA_card x
        · simp only [hsA, ↓reduceIte, mul_zero]
          have h0' : ∑ i : Fin n, (if insert i s ⊆ A_idx x then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have : ¬insert i s ⊆ A_idx x := fun h => hsA ((Finset.subset_insert i s).trans h)
              simp [this]
          rw [h0']
      have hcard_le : τ * pi_s s * ((Ts s).card : ℝ) ≤ (K : ℝ) * pi_s s := by
        calc τ * pi_s s * ((Ts s).card : ℝ)
            = ∑ _i ∈ Ts s, τ * pi_s s := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ i ∈ Ts s, pi_s (insert i s) :=
              Finset.sum_le_sum fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i : Fin n, pi_s (insert i s) :=
              Finset.sum_le_univ_sum_of_nonneg fun i => hpi_nonneg (insert i s)
          _ ≤ (K : ℝ) * pi_s s := hsum_pi
      have hR : ((Ts s).card : ℝ) ≤ (boundT : ℝ) := by
        have h1 : ((Ts s).card : ℝ) ≤ (K : ℝ) / τ := by
          rw [le_div_iff₀ hτ0]
          have h2 := le_of_mul_le_mul_right (by linarith : ((Ts s).card : ℝ) * τ * pi_s s ≤ (K : ℝ) * pi_s s) hpipos
          linarith
        exact le_trans h1 hKT
      exact_mod_cast hR
  -- Bad events E1 and E2
  let E1 : Finset (Fin n) → (Fin n → Bool) → Prop := fun M x => K < (A0 x).card ∨ K < (C0 M x).card
  let Sbad : Finset (Finset (Fin n)) := Finset.univ.filter fun s => s.card ≤ k ∧ pi_s s ≤ τ ^ k
  let E2 : Finset (Fin n) → (Fin n → Bool) → Prop := fun M x =>
    ∃ s ∈ Sbad, s ⊆ A_idx x ∧ s ⊆ C_idx M x
  -- Choice function sigma
  let choose_s : Finset (Fin n) → (Fin n → Bool) → Option (Finset (Fin n)) := fun M x =>
    if hx : x ∈ A ∧ ¬E1 M x ∧ ¬E2 M x then
      let cand := (L_sub k (A_idx x ∩ C_idx M x)).filter fun s => pi_s s ≤ τ ^ s.card
      have hne : cand.Nonempty := ⟨∅, by
        simp only [cand, L_sub, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
          Finset.card_empty, Nat.zero_le, and_self, pow_zero, true_and]
        unfold pi_s Enu
        have : ∑ _y ∈ A, (if (∅ : Finset (Fin n)) ⊆ A_idx _y then (1 : ℝ) else 0) = (A.card : ℝ) := by
          simp
        rw [this, div_self (ne_of_gt hApos)]⟩
      some (Classical.choose (Finset.exists_max_image cand Finset.card hne))
    else none
  have hsigma_ok : ∀ M x s, x ∈ A → choose_s M x = some s →
      s.card ≤ k ∧ s ⊆ A_idx x ∧ s ⊆ C_idx M x := by
    intro M x s _ hsig
    simp only [choose_s] at hsig
    split_ifs at hsig with hx
    · rcases Option.some.inj hsig with rfl
      let cand := (L_sub k (A_idx x ∩ C_idx M x)).filter fun s => pi_s s ≤ τ ^ s.card
      have hspec : ∀ (h : ∃ m ∈ cand, ∀ y ∈ cand, y.card ≤ m.card),
          (Classical.choose h).card ≤ k ∧ Classical.choose h ⊆ A_idx x ∧ Classical.choose h ⊆ C_idx M x := by
        intro h
        have hmem := (Classical.choose_spec h).1
        have h1 := (Finset.mem_filter.mp hmem).1
        rw [L_sub, Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff] at h1
        exact ⟨h1.2, h1.1.1, h1.1.2⟩
      exact hspec _
  -- Apply Lemma 1!
  have hL1 := lemma1_entropy_bound f hA hh0 hh1 hJ A_idx hA_card C_idx hC_card hC_inv
    Ts hTs_card choose_s hsigma_ok
  dsimp only at hL1
  -- Bound E_{M, ν}[c_sigma] (eq. 3.16)!
  -- First, pointwise bound when x ∈ A ∧ ¬E1 M x ∧ ¬E2 M x: A0 x ∩ C0 M x ⊆ Ts s
  have hgood : ∀ M, ∀ x ∈ A, ¬E1 M x → ¬E2 M x →
      (match choose_s M x with
        | none => a
        | some s => ∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2) ≤
      η * (∑ i ∈ M, |u_val A M i x|) + 4 * (∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) := by
    intro M x hx hnotE1 hnotE2
    have hcond : x ∈ A ∧ ¬E1 M x ∧ ¬E2 M x := ⟨hx, hnotE1, hnotE2⟩
    simp only [choose_s, hcond]
    set cand := (L_sub k (A_idx x ∩ C_idx M x)).filter fun s => pi_s s ≤ τ ^ s.card
    have hne_c : cand.Nonempty :=
      ⟨∅, by
        simp only [cand, L_sub, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
          Finset.card_empty, Nat.zero_le, and_self, pow_zero, true_and]
        unfold pi_s Enu; simp [div_self (ne_of_gt hApos)]⟩
    have hspec := Classical.choose_spec (Finset.exists_max_image cand Finset.card hne_c)
    set s := Classical.choose (Finset.exists_max_image cand Finset.card hne_c)
    have hs_mem : s ∈ cand := hspec.1
    have hs_max : ∀ t ∈ cand, t.card ≤ s.card := hspec.2
    simp only [cand, Finset.mem_filter, L_sub, Finset.mem_powerset, Finset.subset_inter_iff] at hs_mem
    have hsk : s.card ≤ k := hs_mem.1.2
    have hsA : s ⊆ A_idx x := hs_mem.1.1.1
    have hsC : s ⊆ C_idx M x := hs_mem.1.1.2
    have hspi : pi_s s ≤ τ ^ s.card := hs_mem.2
    have hsltk : s.card < k := by
      by_contra hge
      have hkeq : s.card = k := by omega
      apply hnotE2
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, ?_⟩, hsA, hsC⟩
      rwa [← hkeq]
    have hA_eq : A_idx x = A0 x := by
      have hle : (A0 x).card ≤ K := not_lt.mp fun hlt => hnotE1 (Or.inl hlt)
      simp [A_idx, hle]
    have hC_eq : C_idx M x = C0 M x := by
      have hle : (C0 M x).card ≤ K := not_lt.mp fun hlt => hnotE1 (Or.inr hlt)
      simp [C_idx, hle]
    have hpi_pos : 0 < pi_s s := by
      unfold pi_s Enu
      refine div_pos ?_ hApos
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = (if s ⊆ A_idx x then (1 : ℝ) else 0) := by simp [hsA]
        _ ≤ ∑ y ∈ A, if s ⊆ A_idx y then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun y => if s ⊆ A_idx y then (1 : ℝ) else 0)
              (fun y _ => by split_ifs <;> norm_num) hx
    have hAC_sub : A0 x ∩ C0 M x ⊆ Ts s := by
      intro i hi
      have hiA : i ∈ A_idx x := by rw [hA_eq]; exact (Finset.mem_inter.mp hi).1
      have hiC : i ∈ C_idx M x := by rw [hC_eq]; exact (Finset.mem_inter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases his : i ∈ s
      · rw [Finset.insert_eq_of_mem his]; nlinarith
      · have hnotcand : insert i s ∉ cand := by
          intro hmem
          have := hs_max (insert i s) hmem
          rw [Finset.card_insert_of_notMem his] at this
          omega
        have hinL : insert i s ∈ L_sub k (A_idx x ∩ C_idx M x) := by
          simp only [L_sub, Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff,
            Finset.insert_subset_iff]
          refine ⟨⟨⟨hiA, hsA⟩, ⟨hiC, hsC⟩⟩, ?_⟩
          rw [Finset.card_insert_of_notMem his]; omega
        have hgt : τ ^ (insert i s).card < pi_s (insert i s) := by
          by_contra hle
          exact hnotcand (Finset.mem_filter.mpr ⟨hinL, not_lt.mp hle⟩)
        rw [Finset.card_insert_of_notMem his, pow_succ'] at hgt
        calc τ * pi_s s ≤ τ * τ ^ s.card := mul_le_mul_of_nonneg_left hspi (le_of_lt hτ0)
          _ < pi_s (insert i s) := hgt
    -- Now bound each i ∈ M \ Ts s
    calc ∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2
        ≤ ∑ i ∈ M \ Ts s, (η * |u_val A M i x| + 4 * (u_val A M i x - ubar A h i x) ^ 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiM : i ∈ M := (Finset.mem_sdiff.mp hi).1
          have hiT : i ∉ Ts s := (Finset.mem_sdiff.mp hi).2
          by_cases hu : |u_val A M i x| < η
          · have hsq : (u_val A M i x) ^ 2 ≤ η * |u_val A M i x| := by
              rw [← sq_abs]; nlinarith [abs_nonneg (u_val A M i x)]
            linarith [sq_nonneg (u_val A M i x - ubar A h i x)]
          · have hu_ge : η ≤ |u_val A M i x| := not_lt.mp hu
            have hiC0 : i ∈ C0 M x := Finset.mem_filter.mpr ⟨hiM, hu_ge⟩
            have hiA0 : i ∉ A0 x := fun hA0 => hiT (hAC_sub (Finset.mem_inter.mpr ⟨hA0, hiC0⟩))
            have hub_lt : |ubar A h i x| < η / 2 := by
              by_contra hge; exact hiA0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
            have hdiff : |u_val A M i x| ≤ 2 * |u_val A M i x - ubar A h i x| := by
              have htri : |u_val A M i x| - |ubar A h i x| ≤ |u_val A M i x - ubar A h i x| :=
                abs_sub_abs_le_abs_sub _ _
              linarith
            have hsq : (u_val A M i x) ^ 2 ≤ 4 * (u_val A M i x - ubar A h i x) ^ 2 := by
              rw [← sq_abs (u_val A M i x), ← sq_abs (u_val A M i x - ubar A h i x)]
              nlinarith [abs_nonneg (u_val A M i x), abs_nonneg (u_val A M i x - ubar A h i x)]
            linarith [mul_nonneg (le_of_lt hη) (abs_nonneg (u_val A M i x))]
      _ ≤ ∑ i ∈ M, (η * |u_val A M i x| + 4 * (u_val A M i x - ubar A h i x) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ =>
            add_nonneg (mul_nonneg (le_of_lt hη) (abs_nonneg _)) (by positivity)
      _ = η * (∑ i ∈ M, |u_val A M i x|) + 4 * (∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Pointwise bound for ALL M, x ∈ A:
  have hc_pt : ∀ M, ∀ x ∈ A,
      (match choose_s M x with
        | none => a
        | some s => ∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2) ≤
      η * (∑ i ∈ M, |u_val A M i x|) + 4 * (∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) +
      a * (if E1 M x then 1 else 0) + a * (if E2 M x then 1 else 0) := by
    intro M x hx
    have hnonneg1 : 0 ≤ η * (∑ i ∈ M, |u_val A M i x|) + 4 * (∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) :=
      add_nonneg (mul_nonneg (le_of_lt hη) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    by_cases h1 : E1 M x
    · have hcond : ¬(x ∈ A ∧ ¬E1 M x ∧ ¬E2 M x) := fun hc => hc.2.1 h1
      have hch : choose_s M x = none := dif_neg hcond
      rw [hch]; simp only [h1, ↓reduceIte, mul_one]
      have h20 : 0 ≤ a * (if E2 M x then (1 : ℝ) else 0) := mul_nonneg ha0 (by split_ifs <;> norm_num)
      linarith
    · by_cases h2 : E2 M x
      · have hcond : ¬(x ∈ A ∧ ¬E1 M x ∧ ¬E2 M x) := fun hc => hc.2.2 h2
        have hch : choose_s M x = none := dif_neg hcond
        rw [hch]; simp only [h1, h2, ↓reduceIte, mul_zero, mul_one, add_zero]
        linarith
      · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
        exact hgood M x hx h1 h2
  -- Bound E1 measure ≤ 3 B / (η K) (eq. 3.11)
  have hE1_bound : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if E1 M x then (1 : ℝ) else 0) ≤
      3 * B / (η * (K : ℝ)) := by
    have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    have h1_union : ∀ M x, (if E1 M x then (1 : ℝ) else 0) ≤
        (if K < (A0 x).card then (1 : ℝ) else 0) + (if K < (C0 M x).card then (1 : ℝ) else 0) := by
      intro M x; simp only [E1]; by_cases ha : K < (A0 x).card <;> by_cases hc : K < (C0 M x).card <;> simp [ha, hc]
    have hA0_markov : Enu A (fun x => if K < (A0 x).card then (1 : ℝ) else 0) ≤ 2 * B / (η * (K : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hη hKposR)]
      have h1 : ∀ x ∈ A, (K : ℝ) * (if K < (A0 x).card then (1 : ℝ) else 0) ≤ ((A0 x).card : ℝ) := by
        intro x _; split_ifs with hlt
        · rw [mul_one]; exact_mod_cast le_of_lt hlt
        · rw [mul_zero]; exact Nat.cast_nonneg _
      have h2 : ∀ x ∈ A, η * ((A0 x).card : ℝ) ≤ 2 * ∑ i : Fin n, |ubar A h i x| := by
        intro x _
        have hstep : ∑ i ∈ A0 x, (η / 2) ≤ ∑ i ∈ A0 x, |ubar A h i x| :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        rw [Finset.sum_const, nsmul_eq_mul] at hstep
        have hle_all : ∑ i ∈ A0 x, |ubar A h i x| ≤ ∑ i : Fin n, |ubar A h i x| :=
          Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _
        linarith
      have h3 : Enu A (fun x => ∑ i : Fin n, |ubar A h i x|) ≤ B := by
        have hub : ∀ x, ∑ i : Fin n, |ubar A h i x| ≤
            ∑ M : Finset (Fin n), setWeight h M * ∑ i : Fin n, |u_val A M i x| := by
          intro x
          calc ∑ i : Fin n, |ubar A h i x|
              ≤ ∑ i : Fin n, ∑ M : Finset (Fin n), setWeight h M * |u_val A M i x| := by
                refine Finset.sum_le_sum fun i _ => ?_
                calc |∑ M : Finset (Fin n), setWeight h M * u_val A M i x|
                    ≤ ∑ M : Finset (Fin n), |setWeight h M * u_val A M i x| := Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ M : Finset (Fin n), setWeight h M * |u_val A M i x| := by
                      refine Finset.sum_congr rfl fun M _ => ?_
                      rw [abs_mul, abs_of_nonneg (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)]
            _ = ∑ M : Finset (Fin n), setWeight h M * ∑ i : Fin n, |u_val A M i x| := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun M _ => (Finset.mul_sum _ _ _).symm
        unfold Enu
        calc (∑ x ∈ A, ∑ i : Fin n, |ubar A h i x|) / (A.card : ℝ)
            ≤ (∑ x ∈ A, ∑ M : Finset (Fin n), setWeight h M * ∑ i : Fin n, |u_val A M i x|) / (A.card : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hub x) (le_of_lt hApos)
          _ = ∑ M : Finset (Fin n), setWeight h M * ∑ i : Fin n, Enu A (fun x => |u_val A M i x|) := by
              rw [Finset.sum_comm, Finset.sum_div]
              refine Finset.sum_congr rfl fun M _ => ?_
              unfold Enu
              rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
          _ ≤ ∑ M : Finset (Fin n), setWeight h M * B :=
              Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (sum_u_val_abs_le A M) (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
          _ = B := by rw [← Finset.sum_mul, sum_setWeight, one_mul]
      calc Enu A (fun x => if K < (A0 x).card then (1 : ℝ) else 0) * (η * (K : ℝ))
          = Enu A (fun x => η * ((K : ℝ) * (if K < (A0 x).card then (1 : ℝ) else 0))) := by
            unfold Enu; rw [div_mul_eq_mul_div, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ Enu A (fun x => 2 * ∑ i : Fin n, |ubar A h i x|) := by
            unfold Enu; refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => ?_) (le_of_lt hApos)
            exact le_trans (mul_le_mul_of_nonneg_left (h1 x hx) (le_of_lt hη)) (h2 x hx)
        _ = 2 * Enu A (fun x => ∑ i : Fin n, |ubar A h i x|) := by
            unfold Enu; rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ 2 * B := mul_le_mul_of_nonneg_left h3 (by norm_num)
    have hC0_markov : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if K < (C0 M x).card then (1 : ℝ) else 0) ≤
        h * B / (η * (K : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hη hKposR)]
      have hpt : ∀ M, ∀ x ∈ A, η * (K : ℝ) * (if K < (C0 M x).card then (1 : ℝ) else 0) ≤ ∑ i ∈ M, |u_val A M i x| := by
        intro M x _
        have h1 : (K : ℝ) * (if K < (C0 M x).card then (1 : ℝ) else 0) ≤ ((C0 M x).card : ℝ) := by
          split_ifs with hlt
          · rw [mul_one]; exact_mod_cast le_of_lt hlt
          · rw [mul_zero]; exact Nat.cast_nonneg _
        have h2 : η * ((C0 M x).card : ℝ) ≤ ∑ i ∈ M, |u_val A M i x| := by
          calc η * ((C0 M x).card : ℝ) = ∑ _i ∈ C0 M x, η := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ i ∈ C0 M x, |u_val A M i x| := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
            _ ≤ ∑ i ∈ M, |u_val A M i x| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
        calc η * (K : ℝ) * (if K < (C0 M x).card then (1 : ℝ) else 0)
            = η * ((K : ℝ) * (if K < (C0 M x).card then (1 : ℝ) else 0)) := by ring
          _ ≤ η * ((C0 M x).card : ℝ) := mul_le_mul_of_nonneg_left h1 (le_of_lt hη)
          _ ≤ ∑ i ∈ M, |u_val A M i x| := h2
      calc (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if K < (C0 M x).card then (1 : ℝ) else 0)) * (η * (K : ℝ))
          = ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => η * (K : ℝ) * (if K < (C0 M x).card then (1 : ℝ) else 0)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun M _ => ?_
            unfold Enu; rw [mul_assoc, div_mul_eq_mul_div, Finset.sum_mul]
            congr 1; congr 1; refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => ∑ i ∈ M, |u_val A M i x|) :=
            Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => hpt M x hx) (le_of_lt hApos))
              (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
        _ ≤ h * B := u_val_sum_abs_bound A (le_of_lt hh0) (le_of_lt hh1)
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ =>
      div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num) (le_of_lt hApos)
    calc ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if E1 M x then (1 : ℝ) else 0)
        ≤ ∑ M : Finset (Fin n), setWeight h M *
            (Enu A (fun x => if K < (A0 x).card then (1 : ℝ) else 0) +
             Enu A (fun x => if K < (C0 M x).card then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left ?_ (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
          unfold Enu; rw [← add_div, ← Finset.sum_add_distrib]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h1_union M x) (le_of_lt hApos)
      _ = Enu A (fun x => if K < (A0 x).card then (1 : ℝ) else 0) +
          ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if K < (C0 M x).card then (1 : ℝ) else 0) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_setWeight, one_mul]
      _ ≤ 2 * B / (η * (K : ℝ)) + h * B / (η * (K : ℝ)) := add_le_add hA0_markov hC0_markov
      _ = (2 + h) * B / (η * (K : ℝ)) := by ring
      _ ≤ 3 * B / (η * (K : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt (mul_pos hη hKposR))
          nlinarith
  -- Bound E2 measure ≤ m * (τ^(k*r) * exp D)^(1/2) (eq. 3.15)
  have hE2_bound : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if E2 M x then (1 : ℝ) else 0) ≤
      (m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ) := by
    let gs : Finset (Fin n) → (Fin n → Bool) → ℝ := fun s x => if x ∈ A ∧ s ⊆ A_idx x then 1 else 0
    let ds : Finset (Fin n) → Finset (Fin n) → (Fin n → Bool) → ℝ := fun s M x =>
      if s ⊆ C_idx M x then 1 else 0
    have hptE2 : ∀ M, ∀ x ∈ A, (if E2 M x then (1 : ℝ) else 0) ≤ ∑ s ∈ Sbad, gs s x * ds s M x := by
      intro M x hx
      by_cases h2 : E2 M x
      · have h2' := h2
        rcases h2' with ⟨s, hs, hsA, hsC⟩
        simp only [h2, ↓reduceIte]
        calc (1 : ℝ) = gs s x * ds s M x := by simp [gs, ds, hx, hsA, hsC]
          _ ≤ ∑ s' ∈ Sbad, gs s' x * ds s' M x :=
              Finset.single_le_sum (f := fun s' => gs s' x * ds s' M x)
                (fun s' _ => mul_nonneg (by simp only [gs]; split_ifs <;> norm_num)
                  (by simp only [ds]; split_ifs <;> norm_num)) hs
      · simp only [h2, ↓reduceIte]
        exact Finset.sum_nonneg fun s' _ => mul_nonneg (by simp only [gs]; split_ifs <;> norm_num)
          (by simp only [ds]; split_ifs <;> norm_num)
    have hstep1 : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if E2 M x then (1 : ℝ) else 0) ≤
        (Ef f)⁻¹ * ∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => KM M (gs s) x * ds s M x) := by
      have hEnu_le : ∀ M, Enu A (fun x => if E2 M x then (1 : ℝ) else 0) ≤
          (Ef f)⁻¹ * ∑ s ∈ Sbad, Emu (fun x => KM M (gs s) x * ds s M x) := by
        intro M
        calc Enu A (fun x => if E2 M x then (1 : ℝ) else 0)
            ≤ Enu A (fun x => ∑ s ∈ Sbad, gs s x * ds s M x) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => hptE2 M x hx) (le_of_lt hApos)
          _ = (Ef f)⁻¹ * ∑ s ∈ Sbad, Emu (fun x => gs s x * ds s M x) := by
              unfold Enu Emu Ef
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              rw [Finset.sum_comm, ← Finset.sum_div]
              have hsub : ∀ s ∈ Sbad, ∑ x : Fin n → Bool, gs s x * ds s M x = ∑ x ∈ A, gs s x * ds s M x := by
                intro s _; rw [← Finset.sum_subset (Finset.subset_univ A)]
                intro x _ hxA; simp [gs, hxA]
              rw [Finset.sum_congr rfl hsub]
              change (∑ s ∈ Sbad, ∑ x ∈ A, gs s x * ds s M x) / (A.card : ℝ) =
                ((A.card : ℝ) / (2 : ℝ) ^ n)⁻¹ * ((∑ s ∈ Sbad, ∑ x ∈ A, gs s x * ds s M x) / (2 : ℝ) ^ n)
              field_simp [ne_of_gt hApos, ne_of_gt h2pos]
          _ = (Ef f)⁻¹ * ∑ s ∈ Sbad, Emu (fun x => KM M (gs s) x * ds s M x) := by
              congr 1; refine Finset.sum_congr rfl fun s _ => ?_
              exact (Emu_mul_invariant M (gs s) (ds s M) fun x y hxy => by
                have hro : restrictOut M y = restrictOut M x := (restrictOut_eq_iff M x y).mpr (fun i hi => (hxy i hi).symm)
                simp [ds, hC_inv M x y hro]).symm
      calc ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if E2 M x then (1 : ℝ) else 0)
          ≤ ∑ M : Finset (Fin n), setWeight h M * ((Ef f)⁻¹ * ∑ s ∈ Sbad, Emu (fun x => KM M (gs s) x * ds s M x)) :=
            Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hEnu_le M) (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
        _ = (Ef f)⁻¹ * ∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => KM M (gs s) x * ds s M x) := by
            have hpull : ∀ M : Finset (Fin n), setWeight h M * ((Ef f)⁻¹ * ∑ s ∈ Sbad, Emu (fun x => KM M (gs s) x * ds s M x)) =
                (Ef f)⁻¹ * ∑ s ∈ Sbad, setWeight h M * Emu (fun x => KM M (gs s) x * ds s M x) := fun M => by
              rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [Finset.sum_congr rfl fun M _ => hpull M, ← Finset.mul_sum, Finset.sum_comm]
    refine le_trans hstep1 ?_
    -- Per-s Cauchy-Schwarz + hypercontractivity
    have hper_s : ∀ s ∈ Sbad,
        ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => KM M (gs s) x * ds s M x) ≤
          ((Ef f * pi_s s) ^ (1 + r)) ^ (1 / 2 : ℝ) *
          (∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x)) ^ (1 / 2 : ℝ) := by
      intro s _
      let w : Finset (Fin n) × (Fin n → Bool) → ℝ := fun q => setWeight h q.1 / (2 : ℝ) ^ n
      have hw0 : ∀ q, 0 ≤ w q := fun q => div_nonneg (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) q.1) (by positivity)
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin n) × (Fin n → Bool)))
        (fun q => Real.sqrt (w q) * KM q.1 (gs s) q.2) (fun q => Real.sqrt (w q) * ds s q.1 q.2)
      have hL : ∑ q : Finset (Fin n) × (Fin n → Bool),
            (Real.sqrt (w q) * KM q.1 (gs s) q.2) * (Real.sqrt (w q) * ds s q.1 q.2) =
          ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => KM M (gs s) x * ds s M x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun M _ => ?_
        unfold Emu; rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        have : Real.sqrt (w (M, x)) * KM M (gs s) x * (Real.sqrt (w (M, x)) * ds s M x) =
            (Real.sqrt (w (M, x)) * Real.sqrt (w (M, x))) * (KM M (gs s) x * ds s M x) := by ring
        rw [this, Real.mul_self_sqrt (hw0 (M, x))]; simp only [w]; ring
      have hR1 : ∑ q : Finset (Fin n) × (Fin n → Bool), (Real.sqrt (w q) * KM q.1 (gs s) q.2) ^ 2 =
          ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => (KM M (gs s) x) ^ 2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun M _ => ?_
        unfold Emu; rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (hw0 (M, x))]; simp only [w]; ring
      have hR2 : ∑ q : Finset (Fin n) × (Fin n → Bool), (Real.sqrt (w q) * ds s q.1 q.2) ^ 2 =
          ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun M _ => ?_
        unfold Emu; rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hds2 : (ds s M x) ^ 2 = ds s M x := by simp only [ds]; split_ifs <;> norm_num
        rw [mul_pow, Real.sq_sqrt (hw0 (M, x)), hds2]; simp only [w]; ring
      have hhc := hypercontractive n (le_of_lt hh0) (le_of_lt hh1) (gs s)
      have h2mh : 0 < 2 - h := by linarith
      have hpow_gs : Emu (fun x => |gs s x| ^ (2 - h)) = Ef f * pi_s s := by
        have hpt : ∀ x, |gs s x| ^ (2 - h) = gs s x := fun x => by
          simp only [gs]; split_ifs
          · simp
          · simp [Real.zero_rpow (ne_of_gt h2mh)]
        simp only [hpt]
        unfold Emu Ef pi_s Enu
        have hsub : ∑ x : Fin n → Bool, gs s x = ∑ x ∈ A, if s ⊆ A_idx x then (1 : ℝ) else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ A)]
          · refine Finset.sum_congr rfl fun x hx => by simp [gs, hx]
          · intro x _ hxA; simp [gs, hxA]
        rw [hsub]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        change (∑ x ∈ A, if s ⊆ A_idx x then (1 : ℝ) else 0) / (2 : ℝ) ^ n =
          ((A.card : ℝ) / (2 : ℝ) ^ n) * ((∑ x ∈ A, if s ⊆ A_idx x then (1 : ℝ) else 0) / (A.card : ℝ))
        field_simp [ne_of_gt hApos, ne_of_gt h2pos]
      have h2div : 2 / (2 - h) = 1 + r := by simp only [r]; field_simp [ne_of_gt h2mh]; ring
      rw [hpow_gs, h2div] at hhc
      have hsq_le : (∑ M : Finset (Fin n), setWeight h M * Emu (fun x => KM M (gs s) x * ds s M x)) ^ 2 ≤
          (((Ef f * pi_s s) ^ (1 + r)) ^ (1 / 2 : ℝ) *
           (∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x)) ^ (1 / 2 : ℝ)) ^ 2 := by
        have hnonneg1 : 0 ≤ (Ef f * pi_s s) ^ (1 + r) := Real.rpow_nonneg (mul_nonneg (le_of_lt hp_pos) (hpi_nonneg s)) _
        have hnonneg2 : 0 ≤ ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x) :=
          Finset.sum_nonneg fun M _ => mul_nonneg (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
            (Emu_nonneg fun x => by simp only [ds]; split_ifs <;> norm_num)
        rw [mul_pow]
        have hsq1 : (((Ef f * pi_s s) ^ (1 + r)) ^ (1 / 2 : ℝ)) ^ 2 = (Ef f * pi_s s) ^ (1 + r) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (mul_nonneg (le_of_lt hp_pos) (hpi_nonneg s)) _)]; norm_num
        have hsq2 : ((∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x)) ^ (1 / 2 : ℝ)) ^ 2 =
            ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg2]; norm_num
        rw [hsq1, hsq2, ← hL]
        refine le_trans hCS ?_
        rw [hR1, hR2]
        exact mul_le_mul_of_nonneg_right hhc hnonneg2
      exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (mul_nonneg (le_of_lt hp_pos) (hpi_nonneg s)) _) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun M _ => mul_nonneg (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
          (Emu_nonneg fun x => by simp only [ds]; split_ifs <;> norm_num)) _))
    -- Cauchy-Schwarz over s ∈ Sbad
    have hsum_CS : ∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => KM M (gs s) x * ds s M x) ≤
        (∑ s ∈ Sbad, (Ef f * pi_s s) ^ (1 + r)) ^ (1 / 2 : ℝ) *
        (∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x)) ^ (1 / 2 : ℝ) := by
      refine le_trans (Finset.sum_le_sum hper_s) ?_
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Sbad
        (fun s => ((Ef f * pi_s s) ^ (1 + r)) ^ (1 / 2 : ℝ))
        (fun s => (∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x)) ^ (1 / 2 : ℝ))
      have h1 : ∀ s ∈ Sbad, (((Ef f * pi_s s) ^ (1 + r)) ^ (1 / 2 : ℝ)) ^ 2 = (Ef f * pi_s s) ^ (1 + r) := by
        intro s _
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (mul_nonneg (le_of_lt hp_pos) (hpi_nonneg s)) _)]
        norm_num
      have h2 : ∀ s ∈ Sbad, ((∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x)) ^ (1 / 2 : ℝ)) ^ 2 =
          ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x) := by
        intro s _
        have hnn : 0 ≤ ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x) :=
          Finset.sum_nonneg fun M _ => mul_nonneg (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
            (Emu_nonneg fun x => by simp only [ds]; split_ifs <;> norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2] at hsq
      have hnn1 : 0 ≤ ∑ s ∈ Sbad, (Ef f * pi_s s) ^ (1 + r) :=
        Finset.sum_nonneg fun s _ => Real.rpow_nonneg (mul_nonneg (le_of_lt hp_pos) (hpi_nonneg s)) _
      have hnn2 : 0 ≤ ∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x) :=
        Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun M _ =>
          mul_nonneg (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
            (Emu_nonneg fun x => by simp only [ds]; split_ifs <;> norm_num)
      have hrhs_sq : ((∑ s ∈ Sbad, (Ef f * pi_s s) ^ (1 + r)) ^ (1 / 2 : ℝ) *
          (∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x)) ^ (1 / 2 : ℝ)) ^ 2 =
          (∑ s ∈ Sbad, (Ef f * pi_s s) ^ (1 + r)) *
          (∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x)) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnn1, ← Real.rpow_natCast, ← Real.rpow_mul hnn2]
        norm_num
      exact le_of_sq_le_sq (hrhs_sq ▸ hsq) (mul_nonneg (Real.rpow_nonneg hnn1 _) (Real.rpow_nonneg hnn2 _))
    -- Bound the two factors in hsum_CS
    have hfac1 : ∑ s ∈ Sbad, (Ef f * pi_s s) ^ (1 + r) ≤ (Ef f) ^ (1 + r) * τ ^ ((k : ℝ) * r) * (m : ℝ) := by
      have hterm : ∀ s ∈ Sbad, (Ef f * pi_s s) ^ (1 + r) ≤ (Ef f) ^ (1 + r) * τ ^ ((k : ℝ) * r) * pi_s s := by
        intro s hs
        have hle_tau : pi_s s ≤ τ ^ k := (Finset.mem_filter.mp hs).2.2
        rw [Real.mul_rpow (le_of_lt hp_pos) (hpi_nonneg s)]
        by_cases hpi0 : pi_s s = 0
        · rw [hpi0, Real.zero_rpow (by linarith), mul_zero, mul_zero]
        · have hpipos : 0 < pi_s s := lt_of_le_of_ne (hpi_nonneg s) (Ne.symm hpi0)
          rw [Real.rpow_add hpipos, Real.rpow_one]
          have hpow : (pi_s s) ^ r ≤ τ ^ ((k : ℝ) * r) := by
            calc (pi_s s) ^ r ≤ (τ ^ k) ^ r := Real.rpow_le_rpow (hpi_nonneg s) hle_tau (le_of_lt hr0)
              _ = (τ ^ (k : ℝ)) ^ r := by rw [Real.rpow_natCast]
              _ = τ ^ ((k : ℝ) * r) := by rw [← Real.rpow_mul (le_of_lt hτ0)]
          have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (le_of_lt hpipos))
            (Real.rpow_nonneg (le_of_lt hp_pos) (1 + r))
          linarith [show (Ef f) ^ (1 + r) * (pi_s s * τ ^ ((k : ℝ) * r)) =
            (Ef f) ^ (1 + r) * τ ^ ((k : ℝ) * r) * pi_s s by ring]
      calc ∑ s ∈ Sbad, (Ef f * pi_s s) ^ (1 + r)
          ≤ ∑ s ∈ Sbad, (Ef f) ^ (1 + r) * τ ^ ((k : ℝ) * r) * pi_s s := Finset.sum_le_sum hterm
        _ = (Ef f) ^ (1 + r) * τ ^ ((k : ℝ) * r) * ∑ s ∈ Sbad, pi_s s := (Finset.mul_sum _ _ _).symm
        _ ≤ (Ef f) ^ (1 + r) * τ ^ ((k : ℝ) * r) * (m : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.rpow_nonneg (le_of_lt hp_pos) _) (Real.rpow_nonneg (le_of_lt hτ0) _))
            have hsum_all : ∑ s ∈ Sbad, pi_s s ≤ ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card ≤ k), pi_s s :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩)
                (fun s _ _ => hpi_nonneg s)
            refine le_trans hsum_all ?_
            unfold pi_s Enu
            rw [← Finset.sum_div, Finset.sum_comm]
            calc (∑ x ∈ A, ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card ≤ k),
                    if s ⊆ A_idx x then (1 : ℝ) else 0) / (A.card : ℝ)
                ≤ (∑ _x ∈ A, (m : ℝ)) / (A.card : ℝ) := by
                  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (le_of_lt hApos)
                  have hfilt : (Finset.univ.filter (fun s : Finset (Fin n) => s.card ≤ k)).filter (fun s => s ⊆ A_idx x) =
                      L_sub k (A_idx x) := by ext s; simp [L_sub]; tauto
                  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
                  exact_mod_cast L_sub_card_le (hA_card x)
              _ = (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hApos)]
    have hfac2 : ∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x) ≤ (m : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ M : Finset (Fin n), ∑ s ∈ Sbad, setWeight h M * Emu (fun x => ds s M x)
          = ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ∑ s ∈ Sbad, ds s M x) := by
            refine Finset.sum_congr rfl fun M _ => ?_
            rw [← Finset.mul_sum]; congr 1; unfold Emu; rw [← Finset.sum_div, Finset.sum_comm]
        _ ≤ ∑ M : Finset (Fin n), setWeight h M * (m : ℝ) := by
            refine Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left ?_ (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
            calc Emu (fun x => ∑ s ∈ Sbad, ds s M x)
                ≤ Emu (fun _ => (m : ℝ)) := Emu_mono fun x => by
                  have hsub : Sbad.filter (fun s => s ⊆ C_idx M x) ⊆ L_sub k (C_idx M x) := by
                    intro s hs; simp only [Sbad, L_sub, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
                    exact ⟨hs.2, hs.1.2.1⟩
                  calc ∑ s ∈ Sbad, ds s M x = ((Sbad.filter fun s => s ⊆ C_idx M x).card : ℝ) := by
                        simp [ds, Finset.sum_boole]
                    _ ≤ ((L_sub k (C_idx M x)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
                    _ ≤ (m : ℝ) := by exact_mod_cast L_sub_card_le (hC_card M x)
              _ = (m : ℝ) := Emu_const _
        _ = (m : ℝ) := by rw [← Finset.sum_mul, sum_setWeight, one_mul]
    have hnn1 : 0 ≤ ∑ s ∈ Sbad, (Ef f * pi_s s) ^ (1 + r) :=
      Finset.sum_nonneg fun s _ => Real.rpow_nonneg (mul_nonneg (le_of_lt hp_pos) (hpi_nonneg s)) _
    have hnn2 : 0 ≤ ∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => ds s M x) :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun M _ =>
        mul_nonneg (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
          (Emu_nonneg fun x => by simp only [ds]; split_ifs <;> norm_num)
    calc (Ef f)⁻¹ * ∑ s ∈ Sbad, ∑ M : Finset (Fin n), setWeight h M * Emu (fun x => KM M (gs s) x * ds s M x)
        ≤ (Ef f)⁻¹ * (((Ef f) ^ (1 + r) * τ ^ ((k : ℝ) * r) * (m : ℝ)) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (le_trans hsum_CS ?_) (by positivity)
          exact mul_le_mul (Real.rpow_le_rpow hnn1 hfac1 (by norm_num))
            (Real.rpow_le_rpow hnn2 hfac2 (by norm_num))
            (Real.rpow_nonneg hnn2 _) (Real.rpow_nonneg (by positivity) _)
      _ = (m : ℝ) * ((Ef f) ^ (r - 1) * τ ^ ((k : ℝ) * r)) ^ (1 / 2 : ℝ) := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
          rw [Real.mul_rpow (by positivity) hm0, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hp_pos) _) (Real.rpow_nonneg (le_of_lt hτ0) _)]
          have hmm : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by
            by_cases hm0' : (m : ℝ) = 0
            · simp [hm0']
            · rw [← Real.rpow_add (lt_of_le_of_ne hm0 (Ne.symm hm0'))]; norm_num
          have hpf : (Ef f)⁻¹ * ((Ef f) ^ (1 + r)) ^ (1 / 2 : ℝ) = ((Ef f) ^ (r - 1)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul (le_of_lt hp_pos), ← Real.rpow_mul (le_of_lt hp_pos),
                ← Real.rpow_add hp_pos]
            congr 1; ring
          rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hp_pos) _) (Real.rpow_nonneg (le_of_lt hτ0) _)]
          calc (Ef f)⁻¹ * (((Ef f) ^ (1 + r)) ^ (1 / 2 : ℝ) * (τ ^ ((k : ℝ) * r)) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
              = ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) *
                (((Ef f)⁻¹ * ((Ef f) ^ (1 + r)) ^ (1 / 2 : ℝ)) * (τ ^ ((k : ℝ) * r)) ^ (1 / 2 : ℝ)) := by ring
            _ = (m : ℝ) * (((Ef f) ^ (r - 1)) ^ (1 / 2 : ℝ) * (τ ^ ((k : ℝ) * r)) ^ (1 / 2 : ℝ)) := by rw [hmm, hpf]
      _ ≤ (m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (Nat.cast_nonneg _)
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hτ0) _)
          have hpr : (Ef f) ^ (r - 1) = Real.exp ((1 - r) * D) := by
            have h1p : Ef f = Real.exp (-D) := by
              rw [Real.exp_neg, show Real.exp D = 1 / Ef f from Real.exp_log (div_pos one_pos hp_pos)]
              field_simp [ne_of_gt hp_pos]
            rw [h1p, ← Real.exp_mul]; congr 1; ring
          rw [hpr]
          exact Real.exp_le_exp.mpr (by nlinarith)
  -- Assemble E_{M, ν}[c_sigma] bound into hL1!
  have hEc_le : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x =>
        match choose_s M x with
        | none => a
        | some s => ∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2) ≤
      h * η * B + 8 * h * (F_val A j - F_val A (j - 1)) +
      a * (3 * B / (η * (K : ℝ)) + (m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ)) := by
    have hsum1 : ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x =>
          match choose_s M x with
          | none => a
          | some s => ∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2) ≤
        η * (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => ∑ i ∈ M, |u_val A M i x|)) +
        4 * (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => ∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2)) +
        a * (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if E1 M x then (1 : ℝ) else 0)) +
        a * (∑ M : Finset (Fin n), setWeight h M * Enu A (fun x => if E2 M x then (1 : ℝ) else 0)) := by
      have hterm : ∀ M, Enu A (fun x =>
            match choose_s M x with
            | none => a
            | some s => ∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2) ≤
          η * Enu A (fun x => ∑ i ∈ M, |u_val A M i x|) +
          4 * Enu A (fun x => ∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) +
          a * Enu A (fun x => if E1 M x then (1 : ℝ) else 0) +
          a * Enu A (fun x => if E2 M x then (1 : ℝ) else 0) := by
        intro M
        unfold Enu
        simp only [mul_div_assoc', ← add_div]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp only [← Finset.sum_add_distrib]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => hc_pt M x hx) (le_of_lt hApos)
      calc ∑ M : Finset (Fin n), setWeight h M * Enu A (fun x =>
              match choose_s M x with
              | none => a
              | some s => ∑ i ∈ M \ Ts s, (u_val A M i x) ^ 2)
          ≤ ∑ M : Finset (Fin n), setWeight h M *
              (η * Enu A (fun x => ∑ i ∈ M, |u_val A M i x|) +
               4 * Enu A (fun x => ∑ i ∈ M, (u_val A M i x - ubar A h i x) ^ 2) +
               a * Enu A (fun x => if E1 M x then (1 : ℝ) else 0) +
               a * Enu A (fun x => if E2 M x then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hterm M) (setWeight_nonneg (le_of_lt hh0) (le_of_lt hh1) M)
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
              exact Finset.sum_congr rfl fun M _ => by ring
    have h29 := u_val_sum_abs_bound A (le_of_lt hh0) (le_of_lt hh1)
    have h28 := u_val_var_bound A hj
    dsimp only at h28
    have hmul_a := add_le_add (mul_le_mul_of_nonneg_left hE1_bound ha0) (mul_le_mul_of_nonneg_left hE2_bound ha0)
    nlinarith [hsum1, h29, h28, hmul_a]
  linarith [hL1, hEc_le]

/-- Elementary asymptotic helper: `log x / x^α → 0` for `α > 0`. -/
lemma tendsto_log_div_rpow_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun x : ℝ => Real.log x / x ^ α) Filter.atTop (nhds 0) :=
  (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero

/-- Elementary asymptotic helper: `(log x)^k / x^α → 0` for `α > 0`. -/
lemma tendsto_log_pow_div_rpow_zero (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ α) Filter.atTop (nhds 0) := by
  by_cases hk : k = 0
  · subst hk; simp only [pow_zero]
    exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα)
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have h1 := tendsto_log_div_rpow_zero (α := α / (k : ℝ)) (div_pos hα hkpos)
    have hpow := h1.pow k
    simp only [zero_pow hk] at hpow
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (α / (k : ℝ))), ← Real.rpow_mul (le_of_lt hx)]
    have : α / (k : ℝ) * (k : ℝ) = α := div_mul_cancel₀ α (ne_of_gt hkpos)
    rw [this]

set_option maxHeartbeats 1200000 in
/-- Proposition 1 (eq. 1.8, with slack constant `1 / 100`):
For fixed `c > 0`, for all sufficiently large `n`, if `c * log n ≤ D ≤ (log n)^2`
and `Jplus T f ≤ exp 1 * Ef f` for all `|T| ≤ √n`, then `(1 / 100) * D * log (log n) ≤ B_val A`. -/
theorem prop1_B_lower_bound {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ f : (Fin n → Bool) → Bool,
      let A := Finset.univ.filter (fun x : Fin n → Bool => f x = true)
      let p := Ef f
      let N := Real.log (n : ℝ)
      let D := Real.log (1 / p)
      A.Nonempty → c * N ≤ D → D ≤ N ^ 2 →
      (∀ T : Finset (Fin n), (T.card : ℝ) ≤ Real.sqrt (n : ℝ) → Jplus T f ≤ Real.exp 1 * p) →
      (1 / 100) * D * Real.log N ≤ B_val A := by
  -- Gather all asymptotic conditions on real x = (n : ℝ)
  have hN_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogN_atTop : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hN_atTop
  have hcond_N : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp 2 ≤ Real.log (n : ℝ) ∧
      12 / c ≤ Real.log (n : ℝ) ∧
      9600 / c ≤ Real.log (n : ℝ) ∧
      6 ≤ Real.log (Real.log (n : ℝ)) ∧
      (Real.log (n : ℝ) ^ 6 + 1) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ∧
      (32 * (1 + 1 / c) * 21) * (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ (3 / 10 : ℝ)) ≤ 1 / 32 ∧
      (20 * 7) * (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ (6 / 10 : ℝ)) ≤ 1 / 4 ∧
      Real.exp (-(3 / 4) * Real.log (n : ℝ)) ≤ 1 / 32 := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, Real.exp 2 ≤ Real.log (n : ℝ) :=
      hN_atTop.eventually_ge_atTop _
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, 12 / c ≤ Real.log (n : ℝ) :=
      hN_atTop.eventually_ge_atTop _
    have h3 : ∀ᶠ n : ℕ in Filter.atTop, 9600 / c ≤ Real.log (n : ℝ) :=
      hN_atTop.eventually_ge_atTop _
    have h4 : ∀ᶠ n : ℕ in Filter.atTop, 6 ≤ Real.log (Real.log (n : ℝ)) :=
      hlogN_atTop.eventually_ge_atTop _
    have h5 : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ) ^ 6 + 1) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have ht := (tendsto_log_pow_div_rpow_zero 6 (α := 1 / 4) (by norm_num)).comp tendsto_natCast_atTop_atTop
      have ht2 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        Filter.eventually_ge_atTop 2] with n hn1 hn2 hnge
      have hnp : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      dsimp only [Function.comp_apply] at hn1 hn2
      rw [div_lt_iff₀ hnp] at hn1 hn2
      linarith
    have h6 : ∀ᶠ n : ℕ in Filter.atTop,
        (32 * (1 + 1 / c) * 21) * (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ (3 / 10 : ℝ)) ≤ 1 / 32 := by
      have hpos : 0 < 32 * (1 + 1 / c) * 21 := by positivity
      have ht := (tendsto_log_div_rpow_zero (α := 3 / 10) (by norm_num)).comp hN_atTop
      filter_upwards [ht.eventually (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 32) hpos))] with n hn
      dsimp only [Function.comp_apply] at hn
      exact le_of_lt ((lt_div_iff₀' hpos).mp hn)
    have h7 : ∀ᶠ n : ℕ in Filter.atTop,
        (20 * 7) * (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ (6 / 10 : ℝ)) ≤ 1 / 4 := by
      have ht := (tendsto_log_div_rpow_zero (α := 6 / 10) (by norm_num)).comp hN_atTop
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / (4 * 140)))] with n hn
      dsimp only [Function.comp_apply] at hn
      linarith
    have h8 : ∀ᶠ n : ℕ in Filter.atTop, Real.exp (-(3 / 4) * Real.log (n : ℝ)) ≤ 1 / 32 := by
      filter_upwards [hN_atTop.eventually_ge_atTop (8 : ℝ)] with n hn
      calc Real.exp (-(3 / 4) * Real.log (n : ℝ)) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 32 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h26 : (32 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
            have h6e : (2 : ℝ) ^ 6 ≤ Real.exp 6 := by
              calc (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he2 6
                _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
            linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with n a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rw [Filter.eventually_atTop] at hcond_N
  rcases hcond_N with ⟨N0, hN0⟩
  refine ⟨max N0 16, fun n hn f => ?_⟩
  intro A p N D hA hDcN hDN2 hJ
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have ⟨hN_ge_e2, hN_ge_12c, hN_ge_9600c, hlogN_ge_6, hKtau_aux, hbound_m, hbound_zeta, hexp_34⟩ := hN0 n hnN0
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos 2) hN_ge_e2
  have hN_ge_4 : 4 ≤ N := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hD_ge_12 : 12 ≤ D := by
    have : 12 ≤ c * N := by rwa [div_le_iff₀' hc] at hN_ge_12c
    linarith
  have hD_pos : 0 < D := by linarith
  have hlogN_pos : 0 < Real.log N := by linarith
  -- If B > N^3, result is immediate since (1/100) * D * log N ≤ (1/100) * N^2 * N < N^3
  by_cases hBbig : N ^ 3 < B_val A
  · have hlog_le : Real.log N ≤ N := le_trans (Real.log_le_sub_one_of_pos hN_pos) (by linarith)
    have h1 : (1 / 100) * D * Real.log N ≤ (1 / 100) * N ^ 2 * N := by
      have := mul_le_mul hDN2 hlog_le (le_of_lt hlogN_pos) (by positivity)
      linarith
    nlinarith [pow_pos hN_pos 3]
  have hB_le : B_val A ≤ N ^ 3 := not_lt.mp hBbig
  have hB_nonneg : 0 ≤ B_val A := Finset.sum_nonneg fun i _ =>
    div_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  -- Parameters (3.17)-(3.18)
  set J : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.log N)
  have hJ_ge : (1 / 3 : ℝ) * Real.log N ≤ (J : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((1 / 2 : ℝ) * Real.log N)
    linarith
  have hJ_le : (J : ℝ) ≤ (1 / 2 : ℝ) * Real.log N := Nat.floor_le (by linarith)
  set η : ℝ := c / (100 * N ^ 2)
  set K : ℕ := Nat.ceil (N ^ 6)
  set τ : ℝ := Real.exp (-N / 4)
  set boundT : ℕ := Nat.floor (Real.sqrt (n : ℝ))
  have hη_pos : 0 < η := by positivity
  have hτ_pos : 0 < τ := Real.exp_pos _
  have hτ_lt1 : τ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (pow_pos hN_pos 6)
  have hK_ge : N ^ 6 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ N ^ 6 + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hKT : (K : ℝ) / τ ≤ (boundT : ℝ) := by
    have hτ_inv : (τ)⁻¹ = (n : ℝ) ^ (1 / 4 : ℝ) := by
      simp only [τ, ← Real.exp_neg]
      have : -(-N / 4) = (1 / 4 : ℝ) * Real.log (n : ℝ) := by ring
      rw [this, mul_comm, ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
    have hprod : (K : ℝ) / τ ≤ (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
      rw [div_eq_mul_inv, hτ_inv]
      have hsq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (n : ℝ) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ)), Real.sqrt_eq_rpow]
        norm_num
      calc (K : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
          ≤ (N ^ 6 + 1) * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hKtau_aux (by positivity)
        _ = (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by rw [mul_assoc, hsq]
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 16 ≤ n)
    have hfl := Nat.sub_one_lt_floor (Real.sqrt (n : ℝ))
    linarith
  -- Per-scale bound for each j ∈ {1, ..., J}
  have hper_j : ∀ j ∈ Finset.Icc 1 J,
      (3 / 8 : ℝ) * D - 1 / 2 ≤ 4 * (U_val A j - U_val A (j - 1)) + 8 * (F_val A j - F_val A (j - 1)) := by
    intro j hj_mem
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
    have hjJ : j ≤ J := (Finset.mem_Icc.mp hj_mem).2
    set h := (2 : ℝ) ^ (-(j : ℤ))
    set r := h / (2 - h)
    set a := r * (D - 1)
    set k : ℕ := Nat.ceil (16 * (D + N) / (N * h))
    set m : ℕ := (K + 1) ^ k
    have hh0 : 0 < h := by positivity
    have hh_half : h ≤ 1 / 2 := by
      calc h ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have hr_ge : h / 2 ≤ r := by
      simp only [r]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    have hr_le : r ≤ h := by
      simp only [r]; rw [div_le_iff₀ (by linarith)]; nlinarith
    have ha_ge : h / 2 * (D - 1) ≤ a := mul_le_mul_of_nonneg_right hr_ge (by linarith)
    have ha_le : a ≤ h * D := by nlinarith
    have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
    have hk_ge : 16 * (D + N) / (N * h) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_le : (k : ℝ) ≤ 16 * (D + N) / (N * h) + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    -- Lower bound h ≥ N^(-7/20) since j ≤ (1/2) log N and log 2 < 7/10
    have hh_lb : N ^ (-(7 / 20 : ℝ)) ≤ h := by
      have hjR : (j : ℝ) ≤ (1 / 2 : ℝ) * Real.log N := le_trans (Nat.cast_le.mpr hjJ) hJ_le
      have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hh_exp : h = Real.exp (-(j : ℝ) * Real.log 2) := by
        simp only [h]
        rw [show (2 : ℝ) ^ (-(j : ℤ)) = (2 : ℝ) ^ (-(j : ℝ)) by exact_mod_cast (Real.rpow_intCast 2 (-(j : ℤ))).symm]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring_nf
      rw [hh_exp, Real.rpow_def_of_pos hN_pos]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hNh2_lb : N ^ (3 / 10 : ℝ) ≤ N * h ^ 2 := by
      have hh2 : N ^ (-(7 / 10 : ℝ)) ≤ h ^ 2 := by
        calc N ^ (-(7 / 10 : ℝ)) = (N ^ (-(7 / 20 : ℝ))) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]; norm_num
          _ ≤ h ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hN_pos) _) hh_lb 2
      calc N ^ (3 / 10 : ℝ) = N ^ (1 : ℝ) * N ^ (-(7 / 10 : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; norm_num
        _ = N * N ^ (-(7 / 10 : ℝ)) := by rw [Real.rpow_one]
        _ ≤ N * h ^ 2 := mul_le_mul_of_nonneg_left hh2 (le_of_lt hN_pos)
    have hNh_lb : N ^ (6 / 10 : ℝ) ≤ N * h := by
      calc N ^ (6 / 10 : ℝ) ≤ N ^ (13 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN_ge_4]) (by norm_num)
        _ = N ^ (1 : ℝ) * N ^ (-(7 / 20 : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; norm_num
        _ = N * N ^ (-(7 / 20 : ℝ)) := by rw [Real.rpow_one]
        _ ≤ N * h := mul_le_mul_of_nonneg_left hh_lb (le_of_lt hN_pos)
    have hlogK2 : Real.log ((K : ℝ) + 2) ≤ 7 * Real.log N := by
      have hK2_le : (K : ℝ) + 2 ≤ N ^ 7 := by
        have hN6_ge1 : (1 : ℝ) ≤ N ^ 6 := one_le_pow₀ (by linarith)
        have hN6 : 3 ≤ N ^ 6 * (N - 1) := by nlinarith only [hN6_ge1, hN_ge_4]
        linarith only [hK_le, hN6]
      calc Real.log ((K : ℝ) + 2) ≤ Real.log (N ^ 7) := Real.log_le_log (by positivity) hK2_le
        _ = 7 * Real.log N := by rw [Real.log_pow]; norm_num
    have hlogm1 : Real.log ((m : ℝ) + 1) ≤ (k : ℝ) * (7 * Real.log N) := by
      have hm1 : (m : ℝ) + 1 ≤ ((K : ℝ) + 2) ^ k := by
        have hnat : (K + 1) ^ k + 1 ≤ (K + 2) ^ k := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
          rw [hk']
          exact Nat.pow_lt_pow_left (by omega) (Nat.succ_ne_zero k')
        exact_mod_cast hnat
      calc Real.log ((m : ℝ) + 1) ≤ Real.log (((K : ℝ) + 2) ^ k) := Real.log_le_log (by positivity) hm1
        _ = (k : ℝ) * Real.log ((K : ℝ) + 2) := Real.log_pow _ _
        _ ≤ (k : ℝ) * (7 * Real.log N) := mul_le_mul_of_nonneg_left hlogK2 (Nat.cast_nonneg _)
    -- Error term 1: 3 * log(m + 1) ≤ (1 / 32) * h * D
    have herr1 : 3 * Real.log ((m : ℝ) + 1) ≤ (1 / 32) * h * D := by
      have hDN_le : D + N ≤ (1 + 1 / c) * D := by
        have hN_le : N ≤ (1 / c) * D := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀' hc]; exact hDcN
        linarith
      have h1_le : (1 : ℝ) ≤ 16 * (D + N) / (N * h) := by
        rw [one_le_div (mul_pos hN_pos hh0)]; nlinarith
      have hk_bound : (k : ℝ) ≤ 32 * (1 + 1 / c) * D / (N * h) := by
        have hdup : 32 * (D + N) / (N * h) = 2 * (16 * (D + N) / (N * h)) := by ring
        have h1 : (k : ℝ) ≤ 32 * (D + N) / (N * h) := by linarith only [hk_le, h1_le, hdup]
        have h2 : 32 * (D + N) / (N * h) ≤ 32 * (1 + 1 / c) * D / (N * h) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt (mul_pos hN_pos hh0))
        exact le_trans h1 h2
      have hdiv_le : Real.log N / (N * h ^ 2) ≤ Real.log N / N ^ (3 / 10 : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hlogN_pos) (Real.rpow_pos_of_pos hN_pos _) hNh2_lb
      calc 3 * Real.log ((m : ℝ) + 1)
          ≤ 3 * ((k : ℝ) * (7 * Real.log N)) := mul_le_mul_of_nonneg_left hlogm1 (by norm_num)
        _ ≤ 3 * ((32 * (1 + 1 / c) * D / (N * h)) * (7 * Real.log N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_bound (by positivity)) (by norm_num)
        _ = (32 * (1 + 1 / c) * 21) * (Real.log N / (N * h ^ 2)) * (h * D) := by
            field_simp [ne_of_gt hN_pos, ne_of_gt hh0]; ring
        _ ≤ (32 * (1 + 1 / c) * 21) * (Real.log N / N ^ (3 / 10 : ℝ)) * (h * D) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (by positivity)
        _ ≤ (1 / 32) * (h * D) := mul_le_mul_of_nonneg_right hbound_m (by positivity)
        _ = (1 / 32) * h * D := by ring
    -- Error term 2: h * η * B ≤ (1 / 100) * h * D
    have herr2 : h * η * B_val A ≤ (1 / 100) * h * D := by
      have h1 : η * B_val A ≤ (1 / 100) * (c * N) := by
        simp only [η]
        have hN2 : N ^ 2 ≠ 0 := ne_of_gt (pow_pos hN_pos 2)
        calc c / (100 * N ^ 2) * B_val A
            ≤ c / (100 * N ^ 2) * N ^ 3 := mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = (1 / 100) * (c * N) := by field_simp [hN2]
      nlinarith
    -- Error term 3: a * (3 * B / (η * K)) ≤ (1 / 32) * h * D
    have herr3 : a * (3 * B_val A / (η * (K : ℝ))) ≤ (1 / 32) * h * D := by
      have hfrac : 3 * B_val A / (η * (K : ℝ)) ≤ 1 / 32 := by
        have hden : η * (K : ℝ) ≥ c / 100 * N ^ 4 := by
          simp only [η]
          calc c / (100 * N ^ 2) * (K : ℝ) ≥ c / (100 * N ^ 2) * N ^ 6 :=
                mul_le_mul_of_nonneg_left hK_ge (by positivity)
            _ = c / 100 * N ^ 4 := by field_simp [ne_of_gt (pow_pos hN_pos 2)]
        have hnum : 3 * B_val A ≤ 3 * N ^ 3 := by linarith
        have h1 : 3 * B_val A / (η * (K : ℝ)) ≤ 3 * N ^ 3 / (c / 100 * N ^ 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        have h2 : 3 * N ^ 3 / (c / 100 * N ^ 4) = 300 / (c * N) := by
          field_simp [ne_of_gt hc, ne_of_gt hN_pos]; ring
        have h3 : 300 / (c * N) ≤ 1 / 32 := by
          rw [div_le_div_iff₀ (mul_pos hc hN_pos) (by norm_num)]
          have : 9600 ≤ c * N := by rwa [div_le_iff₀' hc] at hN_ge_9600c
          linarith
        linarith
      have ha0 : 0 ≤ a := by
        have hD1 : 1 ≤ D := by linarith only [hD_ge_12]
        exact mul_nonneg (div_nonneg (le_of_lt hh0) (by linarith only [hh_half])) (by linarith only [hD1])
      calc a * (3 * B_val A / (η * (K : ℝ)))
          ≤ a * (1 / 32) := mul_le_mul_of_nonneg_left hfrac ha0
        _ ≤ (h * D) * (1 / 32) := mul_le_mul_of_nonneg_right ha_le (by norm_num)
        _ = (1 / 32) * h * D := by ring
    -- Error term 4: a * m * (τ^(k*r) * exp D)^(1/2) ≤ (1 / 32) * h * D
    have herr4 : a * ((m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ)) ≤ (1 / 32) * h * D := by
      have hkr : 2 * (D + N) ≤ (k : ℝ) * r * (N / 4) := by
        have h1 : 16 * (D + N) / (N * h) * (h / 2) * (N / 4) = 2 * (D + N) := by
          field_simp [ne_of_gt hN_pos, ne_of_gt hh0]; ring
        have h2 : 16 * (D + N) / (N * h) * (h / 2) ≤ (k : ℝ) * r :=
          mul_le_mul hk_ge hr_ge (by positivity) (Nat.cast_nonneg _)
        calc 2 * (D + N) = 16 * (D + N) / (N * h) * (h / 2) * (N / 4) := h1.symm
          _ ≤ (k : ℝ) * r * (N / 4) := mul_le_mul_of_nonneg_right h2 (by linarith only [hN_pos])
      have htau_exp : (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ) ≤ Real.exp (-D / 2 - N) := by
        have h1 : τ ^ ((k : ℝ) * r) = Real.exp (-((k : ℝ) * r * (N / 4))) := by
          simp only [τ, ← Real.exp_mul]; congr 1; ring
        rw [h1, ← Real.exp_add, ← Real.exp_mul]
        exact Real.exp_le_exp.mpr (by linarith)
      have hm_exp : (m : ℝ) ≤ Real.exp ((1 / 4) * (D + N)) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [← Real.log_le_iff_le_exp hmpos]
        have h1_le : (1 : ℝ) ≤ 4 * (D + N) / (N * h) := by
          rw [one_le_div (mul_pos hN_pos hh0)]; nlinarith
        have h20 : 20 * (D + N) / (N * h) = 16 * (D + N) / (N * h) + 4 * (D + N) / (N * h) := by ring
        have hk20 : (k : ℝ) ≤ 20 * (D + N) / (N * h) := by linarith only [hk_le, h1_le, h20]
        have hdiv : Real.log N / (N * h) ≤ Real.log N / N ^ (6 / 10 : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hlogN_pos) (Real.rpow_pos_of_pos hN_pos _) hNh_lb
        calc Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log hmpos (by linarith)
          _ ≤ (k : ℝ) * (7 * Real.log N) := hlogm1
          _ ≤ (20 * (D + N) / (N * h)) * (7 * Real.log N) :=
              mul_le_mul_of_nonneg_right hk20 (by positivity)
          _ = (20 * 7) * (Real.log N / (N * h)) * (D + N) := by ring
          _ ≤ (20 * 7) * (Real.log N / N ^ (6 / 10 : ℝ)) * (D + N) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by linarith)
          _ ≤ (1 / 4) * (D + N) := mul_le_mul_of_nonneg_right hbound_zeta (by linarith)
      have hprod_le : (m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ) ≤ 1 / 32 := by
        calc (m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ)
            ≤ Real.exp ((1 / 4) * (D + N)) * Real.exp (-D / 2 - N) :=
              mul_le_mul hm_exp htau_exp (by positivity) (Real.exp_nonneg _)
          _ = Real.exp (-(1 / 4) * D - (3 / 4) * N) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(3 / 4) * N) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / 32 := hexp_34
      have ha0 : 0 ≤ a := by
        have hD1 : 1 ≤ D := by linarith only [hD_ge_12]
        exact mul_nonneg (div_nonneg (le_of_lt hh0) (by linarith only [hh_half])) (by linarith only [hD1])
      calc a * ((m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ))
          ≤ a * (1 / 32) := mul_le_mul_of_nonneg_left hprod_le ha0
        _ ≤ (h * D) * (1 / 32) := mul_le_mul_of_nonneg_right ha_le (by norm_num)
        _ = (1 / 32) * h * D := by ring
    -- Apply prop1_scale_bound + Delta_U_bound (2.5)!
    have hsc := prop1_scale_bound f hA hj1 hη_pos hτ_pos hτ_lt1 hK_pos hk_pos hKT
      (fun T hT => hJ T (le_trans (Nat.cast_le.mpr hT) (Nat.floor_le (Real.sqrt_nonneg _))))
      (by linarith)
    dsimp only at hsc
    have hDU := Delta_U_bound A hj1
    have hDelta_le : 2 * Delta_val A h ≤ 4 * h * (U_val A j - U_val A (j - 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hDU (le_of_lt hh0)
      have hcancel : h * (2 : ℝ) ^ j = 1 := by
        simp only [h]; rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      have h1 : h * ((2 : ℝ) ^ j * Delta_val A h) = Delta_val A h := by
        rw [← mul_assoc, hcancel, one_mul]
      rw [h1] at hmul
      linarith only [hmul]
    have hcomb : h / 2 * (D - 1) ≤ (1 / 8) * h * D + 4 * h * (U_val A j - U_val A (j - 1)) +
        8 * h * (F_val A j - F_val A (j - 1)) := by
      change a ≤ 3 * Real.log ((m : ℝ) + 1) + 2 * Delta_val A h + h * η * B_val A +
          8 * h * (F_val A j - F_val A (j - 1)) +
          a * (3 * B_val A / (η * (K : ℝ)) + (m : ℝ) * (τ ^ ((k : ℝ) * r) * Real.exp D) ^ (1 / 2 : ℝ)) at hsc
      rw [mul_add] at hsc
      have hhD0 : 0 ≤ h * D := mul_nonneg (le_of_lt hh0) (le_of_lt hD_pos)
      linarith only [hsc, ha_ge, herr1, herr2, herr3, herr4, hDelta_le, hhD0]
    have hdiv := le_of_mul_le_mul_left (show h * ((3 / 8 : ℝ) * D - 1 / 2) ≤
        h * (4 * (U_val A j - U_val A (j - 1)) + 8 * (F_val A j - F_val A (j - 1))) by linarith only [hcomb]) hh0
    exact hdiv
  -- Telescope over j = 1, ..., J!
  have hsum_Icc := Finset.sum_le_sum hper_j
  have hlhs_sum : ∑ _j ∈ Finset.Icc 1 J, ((3 / 8 : ℝ) * D - 1 / 2) = (J : ℝ) * ((3 / 8 : ℝ) * D - 1 / 2) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have htele : ∀ (g : ℕ → ℝ), ∑ j ∈ Finset.Icc 1 J, (g j - g (j - 1)) = g J - g 0 := by
    intro g
    induction J with
    | zero => simp
    | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnot, ih]
        simp
  have hrhs_sum : ∑ j ∈ Finset.Icc 1 J, (4 * (U_val A j - U_val A (j - 1)) + 8 * (F_val A j - F_val A (j - 1))) =
      4 * (U_val A J - U_val A 0) + 8 * (F_val A J - F_val A 0) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htele, htele]
  rw [hlhs_sum, hrhs_sum] at hsum_Icc
  have hU0_nonneg : 0 ≤ U_val A 0 := by
    rw [U_val_zero A hA]
    have hle : (A.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : A.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      have h2 : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [← h2]; exact_mod_cast h1
    exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hA.card_pos)).mpr hle)
  have hUJ_le := U_val_le A hA J
  have hFJ_le := F_val_le_B A J
  have hF0_nonneg := F_val_nonneg A 0
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hupper : 4 * (U_val A J - U_val A 0) + 8 * (F_val A J - F_val A 0) ≤ 11 * B_val A := by
    have hlog2B : Real.log 2 * B_val A ≤ (7 / 10 : ℝ) * B_val A :=
      mul_le_mul_of_nonneg_right (le_of_lt hlog2) hB_nonneg
    linarith only [hU0_nonneg, hUJ_le, hFJ_le, hF0_nonneg, hlog2B, hB_nonneg]
  have hlower : (1 / 9 : ℝ) * D * Real.log N ≤ (J : ℝ) * ((3 / 8 : ℝ) * D - 1 / 2) := by
    have hD3 : (1 / 3 : ℝ) * D ≤ (3 / 8 : ℝ) * D - 1 / 2 := by linarith
    calc (1 / 9 : ℝ) * D * Real.log N = ((1 / 3 : ℝ) * Real.log N) * ((1 / 3 : ℝ) * D) := by ring
      _ ≤ (J : ℝ) * ((3 / 8 : ℝ) * D - 1 / 2) := mul_le_mul hJ_ge hD3 (by positivity) (by positivity)
  have h100 : (1 / 100 : ℝ) * D * Real.log N ≤ (1 / 9 : ℝ) * D * Real.log N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hD_pos)) (le_of_lt hlogN_pos)
  linarith only [h100, hlower, hsum_Icc, hupper]

-- ============================================================================
-- SECTION 4: KKL Greedy + Potential Minimization + Master Theorem
-- ============================================================================

/-- One greedy step using KKL (4.7): if `0 < Ef g ≤ 3/4` and `n ≥ 16`, there exists `i` with
`log (Jplus {i} g) ≥ log (Ef g) + log n / (16 * n)`. -/
lemma kkl_greedy_step {n : ℕ} (hn : 16 ≤ n) (g : (Fin n → Bool) → Bool)
    (hpos : 0 < Ef g) (hle : Ef g ≤ 3 / 4) :
    ∃ i : Fin n, Real.log (Ef g) + Real.log (n : ℝ) / (16 * (n : ℝ)) ≤ Real.log (Jplus {i} g) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  rcases Finset.exists_max_image Finset.univ (coordInf g) hne with ⟨i0, _, hi0_max⟩
  set Istar := coordInf g i0
  -- First show Istar / (2 * Ef g) ≥ log n / (8 * n)
  have hratio_lb : Real.log (n : ℝ) / (8 * (n : ℝ)) ≤ Istar / (2 * Ef g) := by
    by_cases hbig : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Istar
    · -- Since Ef g ≤ 3/4 < 1, Istar / (2 * Ef g) ≥ n^(-1/2) / 2 ≥ log n / (8 n)
      have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)) (by linarith)
        rw [Real.log_rpow hn_pos] at h1
        linarith
      have hstep1 : Real.log (n : ℝ) / (8 * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hmul : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith [hlog_le, hmul]
      have hstep2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) / 2 ≤ Istar / (2 * Ef g) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hpos_r : (0 : ℝ) < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
        nlinarith [hle, hbig, hpos]
      exact le_trans hstep1 hstep2
    · have hlt : Istar < (n : ℝ) ^ (-(1 / 2 : ℝ)) := not_le.mp hbig
      have hIlt1 : Istar < 1 := by
        refine lt_of_lt_of_le hlt ?_
        calc (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
          _ = 1 := by simp
      -- Show Istar > 0 (if Istar = 0, then g is constant, contradicting 0 < Ef g ≤ 3/4)
      have hIpos : 0 < Istar := by
        by_contra hle0
        have hI0 : Istar = 0 := le_antisymm (not_lt.mp hle0) (coordInf_nonneg g i0)
        have hall0 : ∀ i : Fin n, coordInf g i = 0 := fun i =>
          le_antisymm (hI0 ▸ hi0_max i (Finset.mem_univ i)) (coordInf_nonneg g i)
        -- Use kkl_variance_bound with Istar' = 1/2 to get u * (1 - u) ≤ 0!
        have hkkl := kkl_variance_bound g (Istar := 1 / 2) (by norm_num) (by norm_num)
          (fun i => by rw [hall0 i]; norm_num)
        dsimp only at hkkl
        have hsum0 : ∑ i : Fin n, coordInf g i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
        rw [hsum0, zero_div] at hkkl
        have hu_eq : Emu (fun x => if g x = true then (1 : ℝ) else 0) = Ef g := by
          unfold Emu Ef; simp [Finset.sum_boole]
        rw [hu_eq] at hkkl
        nlinarith
      have hkkl := kkl_variance_bound g hIpos hIlt1 (fun i => hi0_max i (Finset.mem_univ i))
      dsimp only at hkkl
      have hu_eq : Emu (fun x => if g x = true then (1 : ℝ) else 0) = Ef g := by
        unfold Emu Ef; simp [Finset.sum_boole]
      rw [hu_eq] at hkkl
      have hsum_le : ∑ i : Fin n, coordInf g i ≤ (n : ℝ) * Istar := by
        calc ∑ i : Fin n, coordInf g i ≤ ∑ _i : Fin n, Istar := Finset.sum_le_sum fun i _ => hi0_max i (Finset.mem_univ i)
          _ = (n : ℝ) * Istar := by simp
      have hlog_lb : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (1 / Istar) := by
        have hinv : (n : ℝ) ^ (1 / 2 : ℝ) < 1 / Istar := by
          rw [lt_div_iff₀ hIpos]
          calc (n : ℝ) ^ (1 / 2 : ℝ) * Istar < (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
                mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hn_pos _)
            _ = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
        calc (1 / 2 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) := (Real.log_rpow hn_pos _).symm
          _ ≤ Real.log (1 / Istar) := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (le_of_lt hinv)
      have h14 : Ef g * (1 / 4) ≤ (n : ℝ) * Istar / Real.log (n : ℝ) := by
        have hlog1 : 0 < Real.log (1 / Istar) := by linarith
        calc Ef g * (1 / 4) ≤ Ef g * (1 - Ef g) := by nlinarith
          _ ≤ (∑ i : Fin n, coordInf g i) / (2 * Real.log (1 / Istar)) := hkkl
          _ ≤ ((n : ℝ) * Istar) / (2 * ((1 / 2 : ℝ) * Real.log (n : ℝ))) :=
              div_le_div₀ (by positivity) hsum_le (by positivity) (by linarith)
          _ = (n : ℝ) * Istar / Real.log (n : ℝ) := by ring
      rw [le_div_iff₀ hlogn_pos] at h14
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- Convert ratio lower bound into log(Jplus {i0} g) - log(Ef g) ≥ log n / (16 n)
  refine ⟨i0, ?_⟩
  set x := Istar / (2 * Ef g)
  have hx0 : 0 ≤ x := div_nonneg (coordInf_nonneg g i0) (by positivity)
  have hJ_eq : Jplus {i0} g = Ef g * (1 + x) := by
    have hsub := Jplus_singleton_sub_Ef g i0
    simp only [x, Istar]
    field_simp [ne_of_gt hpos]
    linarith
  have hx1 : x ≤ 1 := by
    have h2 := Jplus_singleton_le_two_Ef g i0
    rw [hJ_eq] at h2
    nlinarith
  have hlog_step : x / 2 ≤ Real.log (1 + x) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + x)
    have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [show (1 : ℝ) - (1 + x)⁻¹ = x / (1 + x) by field_simp [ne_of_gt (by linarith : 0 < 1 + x)]; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact le_trans h2 h1
  rw [hJ_eq, Real.log_mul (ne_of_gt hpos) (by linarith)]
  have hx_ge : Real.log (n : ℝ) / (8 * (n : ℝ)) ≤ x := hratio_lb
  have hhalf_eq : Real.log (n : ℝ) / (16 * (n : ℝ)) = (Real.log (n : ℝ) / (8 * (n : ℝ))) / 2 := by ring
  linarith only [hlog_step, hx_ge, hhalf_eq]

/-- Iterated greedy KKL: starting from `S` with `Jplus S f > n^(-c)`, adding at most `k` coordinates
reaches `Jplus S' f ≥ 3/4` whenever `k ≥ 16 * c * n + 1`. -/
lemma kkl_greedy_iter {n : ℕ} (hn : 16 ≤ n) (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (hpos : 0 < Jplus S f) :
    ∀ k : ℕ, ∃ S' : Finset (Fin n), S ⊆ S' ∧ S'.card ≤ S.card + k ∧
      (3 / 4 ≤ Jplus S' f ∨
       Real.log (Jplus S f) + (k : ℝ) * (Real.log (n : ℝ) / (16 * (n : ℝ))) ≤ Real.log (Jplus S' f))
  | 0 => ⟨S, Finset.Subset.rfl, by simp, Or.inr (by simp)⟩
  | k + 1 => by
      rcases kkl_greedy_iter hn f S hpos k with ⟨S1, hSS1, hcard1, hcase1⟩
      rcases hcase1 with hdone | hlog1
      · exact ⟨S1, hSS1, by omega, Or.inl hdone⟩
      · by_cases h34 : 3 / 4 ≤ Jplus S1 f
        · exact ⟨S1, hSS1, by omega, Or.inl h34⟩
        · have hpos1 : 0 < Ef (projFun S1 f) := by
            rw [Ef_projFun]; exact lt_of_lt_of_le hpos (Jplus_mono hSS1 f)
          have hle1 : Ef (projFun S1 f) ≤ 3 / 4 := by
            rw [Ef_projFun]; exact le_of_lt (not_le.mp h34)
          rcases kkl_greedy_step hn (projFun S1 f) hpos1 hle1 with ⟨i, hi⟩
          rw [Ef_projFun, Jplus_projFun] at hi
          refine ⟨S1 ∪ {i}, hSS1.trans Finset.subset_union_left, ?_, Or.inr ?_⟩
          · calc (S1 ∪ {i}).card ≤ S1.card + ({i} : Finset (Fin n)).card := Finset.card_union_le _ _
              _ = S1.card + 1 := by simp
              _ ≤ S.card + (k + 1) := by omega
          · push_cast; linarith

set_option maxHeartbeats 400000 in
/-- Master Theorem (disproves both `p-0103` and `p-0104`):
For every `β > 0`, for all sufficiently large `n`, every Boolean function `f : (Fin n → Bool) → Bool`
with `n^(-β) < Ef f` has a coalition `S` with `|S| ≤ n / 10` and `Jplus S f ≥ 3 / 4`. -/
theorem master_coalition_theorem {β : ℝ} (hβ : 0 < β) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) < Ef f →
      ∃ S : Finset (Fin n), S.card ≤ n / 10 ∧ 3 / 4 ≤ Jplus S f := by
  let c : ℝ := 1 / 1000
  have hc : 0 < c := by norm_num
  rcases prop1_B_lower_bound hc with ⟨N1, hProp1⟩
  have hN_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogN_atTop : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hN_atTop
  -- Asymptotic conditions for Section 4
  have hcond : ∀ᶠ n : ℕ in Filter.atTop,
      N1 ≤ n ∧ 100 ≤ n ∧
      200 ≤ Real.log (Real.log (n : ℝ)) ∧
      β ≤ Real.log (n : ℝ) ∧
      1 + 200 * β / c < (20 / 19 : ℝ) ^ ((1 / 200 : ℝ) * Real.log (Real.log (n : ℝ))) ∧
      (1 / 200 : ℝ) * Real.log (Real.log (n : ℝ)) * (Real.sqrt (n : ℝ) / ((19 / 20 : ℝ) * (n : ℝ))) *
        ((1 / 200 : ℝ) * c * Real.log (n : ℝ) + β * Real.log (n : ℝ)) ≤ 1 / 4 := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, N1 ≤ n := Filter.eventually_ge_atTop N1
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, 100 ≤ n := Filter.eventually_ge_atTop 100
    have h3 : ∀ᶠ n : ℕ in Filter.atTop, 200 ≤ Real.log (Real.log (n : ℝ)) :=
      hlogN_atTop.eventually_ge_atTop 200
    have h4 : ∀ᶠ n : ℕ in Filter.atTop, β ≤ Real.log (n : ℝ) :=
      hN_atTop.eventually_ge_atTop β
    have h5 : ∀ᶠ n : ℕ in Filter.atTop,
        1 + 200 * β / c < (20 / 19 : ℝ) ^ ((1 / 200 : ℝ) * Real.log (Real.log (n : ℝ))) := by
      have ht : Filter.Tendsto (fun n : ℕ => (20 / 19 : ℝ) ^ ((1 / 200 : ℝ) * Real.log (Real.log (n : ℝ))))
          Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop_of_base_gt_one (20 / 19 : ℝ) (by norm_num)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num) hlogN_atTop)
      exact ht.eventually_gt_atTop _
    have h6 : ∀ᶠ n : ℕ in Filter.atTop,
        (1 / 200 : ℝ) * Real.log (Real.log (n : ℝ)) * (Real.sqrt (n : ℝ) / ((19 / 20 : ℝ) * (n : ℝ))) *
          ((1 / 200 : ℝ) * c * Real.log (n : ℝ) + β * Real.log (n : ℝ)) ≤ 1 / 4 := by
      have ht := (tendsto_log_pow_div_rpow_zero 2 (α := 1 / 2) (by norm_num)).comp tendsto_natCast_atTop_atTop
      have hKpos : 0 < (1 / 200 : ℝ) * (20 / 19) * ((1 / 200) * c + β) := by positivity
      filter_upwards [ht.eventually (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hKpos)),
        hN_atTop.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop 4] with n hn hN1 hn4
      dsimp only [Function.comp_apply] at hn
      have hnp : (0 : ℝ) < (n : ℝ) := by positivity
      have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      have hsqrt_div : Real.sqrt (n : ℝ) / ((19 / 20 : ℝ) * (n : ℝ)) = (20 / 19) / (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hnp]; norm_num
        nth_rw 2 [h1]
        have hhalf : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnp _)
        field_simp [hhalf]
      rw [hsqrt_div]
      have hstep : (1 / 200 : ℝ) * Real.log (Real.log (n : ℝ)) * ((20 / 19) / (n : ℝ) ^ (1 / 2 : ℝ)) *
            ((1 / 200 : ℝ) * c * Real.log (n : ℝ) + β * Real.log (n : ℝ)) ≤
          ((1 / 200 : ℝ) * (20 / 19) * ((1 / 200) * c + β)) *
            ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ)) := by
        have hrew : (1 / 200 : ℝ) * Real.log (Real.log (n : ℝ)) * ((20 / 19) / (n : ℝ) ^ (1 / 2 : ℝ)) *
              ((1 / 200 : ℝ) * c * Real.log (n : ℝ) + β * Real.log (n : ℝ)) =
            ((1 / 200 : ℝ) * (20 / 19) * ((1 / 200) * c + β)) *
              (Real.log (Real.log (n : ℝ)) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (le_of_lt hKpos)
        rw [sq]; exact mul_le_mul_of_nonneg_right hloglog_le (by linarith)
      refine le_trans hstep ?_
      exact le_of_lt ((lt_div_iff₀' hKpos).mp hn)
    filter_upwards [h1, h2, h3, h4, h5, h6] with n a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  rw [Filter.eventually_atTop] at hcond
  rcases hcond with ⟨N0, hN0⟩
  refine ⟨N0, fun n hn f hf_lb => ?_⟩
  have ⟨hnN1, hn100, hlogN_200, hβN, h20_19, hsmall_q⟩ := hN0 n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set N := Real.log (n : ℝ)
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact Real.log_pos this
  have hEf_pos : 0 < Ef f := lt_trans (Real.rpow_pos_of_pos hn_pos _) hf_lb
  have hD_lt : Real.log (1 / Ef f) < β * N := by
    have hinv : 1 / Ef f < (n : ℝ) ^ β := by
      rw [div_lt_iff₀ hEf_pos]
      have h1 : (n : ℝ) ^ (-β) * (n : ℝ) ^ β = 1 := by
        rw [← Real.rpow_add hn_pos]; simp
      calc (1 : ℝ) = (n : ℝ) ^ (-β) * (n : ℝ) ^ β := h1.symm
        _ < Ef f * (n : ℝ) ^ β := mul_lt_mul_of_pos_right hf_lb (Real.rpow_pos_of_pos hn_pos _)
        _ = (n : ℝ) ^ β * Ef f := mul_comm _ _
    calc Real.log (1 / Ef f) < Real.log ((n : ℝ) ^ β) := Real.log_lt_log (div_pos one_pos hEf_pos) hinv
      _ = β * N := Real.log_rpow hn_pos β
  -- Minimize Φ(S) = (a₀ + D_S) / (1 - |S|/n)^d over proper subsets S ⊊ Fin n
  set a0 : ℝ := (1 / 200) * c * N
  set d : ℝ := (1 / 200) * Real.log N
  have ha0_pos : 0 < a0 := by positivity
  have hd_ge1 : 1 ≤ d := by dsimp only [d]; linarith [hlogN_200]
  let proper : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card < n
  have hproper_ne : proper.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
  let Φ : Finset (Fin n) → ℝ := fun S =>
    (a0 + Real.log (1 / Jplus S f)) / (1 - (S.card : ℝ) / (n : ℝ)) ^ d
  rcases Finset.exists_min_image proper Φ hproper_ne with ⟨S, hS_mem, hS_min⟩
  have hS_lt : S.card < n := (Finset.mem_filter.mp hS_mem).2
  have hJS_pos : 0 < Jplus S f := lt_of_lt_of_le hEf_pos (by rw [← Jplus_empty]; exact Jplus_mono (Finset.empty_subset S) f)
  have hDS_nonneg : 0 ≤ Real.log (1 / Jplus S f) :=
    Real.log_nonneg ((one_le_div hJS_pos).mpr (Jplus_le_one S f))
  have hDS_le : Real.log (1 / Jplus S f) ≤ β * N := by
    have h1 : 1 / Jplus S f ≤ 1 / Ef f :=
      div_le_div_of_nonneg_left (by norm_num) hEf_pos (by rw [← Jplus_empty]; exact Jplus_mono (Finset.empty_subset S) f)
    exact le_trans (Real.log_le_log (div_pos one_pos hJS_pos) h1) (le_of_lt hD_lt)
  set m0 : ℕ := n - S.card
  have hm0_pos : 0 < m0 := by omega
  have hm0_cast : (m0 : ℝ) = (n : ℝ) - (S.card : ℝ) := Nat.cast_sub (le_of_lt hS_lt)
  have hm0_ratio : 1 - (S.card : ℝ) / (n : ℝ) = (m0 : ℝ) / (n : ℝ) := by
    rw [hm0_cast]; field_simp [ne_of_gt hn_pos]
  -- Step 1 (eq. 4.3): Compare S with ∅ to prove S.card ≤ n / 20 (i.e. m0 ≥ (19/20)*n)
  have hm0_ge : (19 / 20 : ℝ) * (n : ℝ) ≤ (m0 : ℝ) := by
    have hcmp := hS_min ∅ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩)
    simp only [Φ, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, Real.one_rpow, div_one,
      Jplus_empty] at hcmp
    rw [hm0_ratio] at hcmp
    have hm0_div_pos : 0 < ((m0 : ℝ) / (n : ℝ)) ^ d := Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hm0_pos) hn_pos) d
    have hinv_pow : ((n : ℝ) / (m0 : ℝ)) ^ d ≤ (a0 + Real.log (1 / Ef f)) / a0 := by
      have h1 : ((m0 : ℝ) / (n : ℝ)) ^ d = (((n : ℝ) / (m0 : ℝ)) ^ d)⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      rw [h1, div_inv_eq_mul] at hcmp
      rw [le_div_iff₀ ha0_pos]
      have hle_a0 : a0 ≤ a0 + Real.log (1 / Jplus S f) := by linarith
      have hpow_nn : 0 ≤ ((n : ℝ) / (m0 : ℝ)) ^ d := Real.rpow_nonneg (by positivity) d
      calc ((n : ℝ) / (m0 : ℝ)) ^ d * a0 = a0 * ((n : ℝ) / (m0 : ℝ)) ^ d := mul_comm _ _
        _ ≤ (a0 + Real.log (1 / Jplus S f)) * ((n : ℝ) / (m0 : ℝ)) ^ d := mul_le_mul_of_nonneg_right hle_a0 hpow_nn
        _ ≤ a0 + Real.log (1 / Ef f) := hcmp
    have hlt_pow : ((n : ℝ) / (m0 : ℝ)) ^ d < (20 / 19 : ℝ) ^ d := by
      have h2 : (a0 + Real.log (1 / Ef f)) / a0 < 1 + 200 * β / c := by
        rw [add_div, div_self (ne_of_gt ha0_pos)]
        have : Real.log (1 / Ef f) / a0 < (β * N) / a0 := div_lt_div_of_pos_right hD_lt ha0_pos
        have heq : (β * N) / a0 = 200 * β / c := by simp only [a0]; field_simp [ne_of_gt hc, ne_of_gt hN_pos]
        linarith
      exact lt_trans (lt_of_le_of_lt hinv_pow h2) h20_19
    have hratio_lt : (n : ℝ) / (m0 : ℝ) < 20 / 19 := by
      by_contra hge
      have hpow_ge : (20 / 19 : ℝ) ^ d ≤ ((n : ℝ) / (m0 : ℝ)) ^ d :=
        Real.rpow_le_rpow (by norm_num) (not_lt.mp hge) (by linarith)
      linarith
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm0_pos)] at hratio_lt
    linarith
  have hS_card_le : S.card ≤ n / 20 := by
    have hR : (S.card : ℝ) ≤ (n : ℝ) / 20 := by linarith [hm0_cast, hm0_ge]
    have h20 : 20 * S.card ≤ n := by
      have : (20 * S.card : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    omega
  -- Step 2 (eq. 4.4): Compare S with S ∪ T for |T| ≤ √n
  have hstep44 : ∀ T : Finset (Fin n), (T.card : ℝ) ≤ Real.sqrt (n : ℝ) →
      Real.log (Jplus T (projFun S f) / Jplus S f) ≤
        d * ((T.card : ℝ) / (m0 : ℝ)) * (a0 + Real.log (1 / Jplus S f)) := by
    intro T hT
    set q := (T \ S).card
    have hq_le : (q : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    have hq_lt_m0 : q < m0 := by
      have hsq_lt : Real.sqrt (n : ℝ) < (19 / 20 : ℝ) * (n : ℝ) := by
        have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
          have h2 : (n : ℝ) ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 4 ≤ n)]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
        linarith
      have hqR : (q : ℝ) < (m0 : ℝ) := lt_of_le_of_lt (le_trans hq_le hT) (lt_of_lt_of_le hsq_lt hm0_ge)
      exact_mod_cast hqR
    have hST_card : (S ∪ T).card = S.card + q := by
      have h1 : S ∪ T = S ∪ (T \ S) := (Finset.union_sdiff_self_eq_union).symm
      rw [h1, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have hST_proper : S ∪ T ∈ proper :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcmp := hS_min (S ∪ T) hST_proper
    simp only [Φ] at hcmp
    have hratio_ST : 1 - ((S ∪ T).card : ℝ) / (n : ℝ) = ((m0 : ℝ) - (q : ℝ)) / (n : ℝ) := by
      have h1 : ((S ∪ T).card : ℝ) = (S.card : ℝ) + (q : ℝ) := by exact_mod_cast hST_card
      rw [h1]; field_simp [ne_of_gt hn_pos]; linarith [hm0_cast]
    rw [hm0_ratio, hratio_ST] at hcmp
    have hm0q_pos : 0 < (m0 : ℝ) - (q : ℝ) := by
      have : (q : ℝ) < (m0 : ℝ) := Nat.cast_lt.mpr hq_lt_m0
      linarith
    have hdiv_rpow : (((m0 : ℝ) - (q : ℝ)) / (n : ℝ)) ^ d = ((m0 : ℝ) / (n : ℝ)) ^ d * (1 - (q : ℝ) / (m0 : ℝ)) ^ d := by
      rw [← Real.mul_rpow (by positivity) (by rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hm0_pos)]; exact le_of_lt (Nat.cast_lt.mpr hq_lt_m0))]
      congr 1; field_simp [ne_of_gt (Nat.cast_pos.mpr hm0_pos), ne_of_gt hn_pos]
    rw [hdiv_rpow] at hcmp
    have hm0n_pos : 0 < ((m0 : ℝ) / (n : ℝ)) ^ d := Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hm0_pos) hn_pos) d
    have h1mq_pos : 0 < (1 - (q : ℝ) / (m0 : ℝ)) ^ d :=
      Real.rpow_pos_of_pos (by rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hm0_pos)]; exact Nat.cast_lt.mpr hq_lt_m0) d
    have hD_diff : Real.log (1 / Jplus S f) - Real.log (1 / Jplus (S ∪ T) f) ≤
        (a0 + Real.log (1 / Jplus S f)) * (1 - (1 - (q : ℝ) / (m0 : ℝ)) ^ d) := by
      rw [div_le_div_iff₀ hm0n_pos (mul_pos hm0n_pos h1mq_pos)] at hcmp
      have hmul : ((m0 : ℝ) / (n : ℝ)) ^ d * ((a0 + Real.log (1 / Jplus S f)) * (1 - (q : ℝ) / (m0 : ℝ)) ^ d) ≤
          ((m0 : ℝ) / (n : ℝ)) ^ d * (a0 + Real.log (1 / Jplus (S ∪ T) f)) := by linarith
      have hcancel := le_of_mul_le_mul_left hmul hm0n_pos
      linarith
    -- Bernoulli for d ≥ 1: (1 - x)^d ≥ 1 - d * x for x ∈ [0, 1]
    have hbern : 1 - d * ((q : ℝ) / (m0 : ℝ)) ≤ (1 - (q : ℝ) / (m0 : ℝ)) ^ d := by
      set x := (q : ℝ) / (m0 : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x < 1 := (div_lt_one (Nat.cast_pos.mpr hm0_pos)).mpr (Nat.cast_lt.mpr hq_lt_m0)
      let g : ℝ → ℝ := fun t => (1 - t) ^ d - (1 - d * t)
      have hdg : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (d * (1 - (1 - t) ^ (d - 1))) t := by
        intro t ht
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        have hd1 : HasDerivAt (fun u : ℝ => (1 - u) ^ d) (-(d * (1 - t) ^ (d - 1))) t := by
          have := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := d) (Or.inl (ne_of_gt h1mt))
          exact this.congr_deriv (by ring)
        have hd2 : HasDerivAt (fun u : ℝ => 1 - d * u) (-d) t := by
          have := ((hasDerivAt_id' t).const_mul d).const_sub 1
          exact this.congr_deriv (by ring)
        exact (hd1.sub hd2).congr_deriv (by ring)
      have hmono : MonotoneOn g (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
        · exact fun t ht => (hdg t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hdg t ht').deriv]
          have hle1 : (1 - t) ^ (d - 1) ≤ 1 := by
            calc (1 - t) ^ (d - 1) ≤ (1 : ℝ) ^ (d - 1) :=
                  Real.rpow_le_rpow (by linarith [ht'.2]) (by linarith [ht'.1]) (by linarith)
              _ = 1 := by simp
          nlinarith
      have hg0 : g 0 = 0 := by simp [g]
      have hgx : 0 ≤ g x := by rw [← hg0]; exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
      dsimp only [g] at hgx; linarith
    have hlog_eq : Real.log (Jplus T (projFun S f) / Jplus S f) =
        Real.log (1 / Jplus S f) - Real.log (1 / Jplus (S ∪ T) f) := by
      have hJST_pos : 0 < Jplus (S ∪ T) f := lt_of_lt_of_le hJS_pos (Jplus_mono Finset.subset_union_left f)
      rw [Jplus_projFun, Real.log_div (ne_of_gt hJST_pos) (ne_of_gt hJS_pos),
          Real.log_div one_ne_zero (ne_of_gt hJS_pos), Real.log_div one_ne_zero (ne_of_gt hJST_pos),
          Real.log_one]
      ring
    rw [hlog_eq]
    calc Real.log (1 / Jplus S f) - Real.log (1 / Jplus (S ∪ T) f)
        ≤ (a0 + Real.log (1 / Jplus S f)) * (1 - (1 - (q : ℝ) / (m0 : ℝ)) ^ d) := hD_diff
      _ ≤ (a0 + Real.log (1 / Jplus S f)) * (d * ((q : ℝ) / (m0 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ (a0 + Real.log (1 / Jplus S f)) * (d * ((T.card : ℝ) / (m0 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hq_le (Nat.cast_nonneg _)) (by linarith)) (by linarith)
      _ = d * ((T.card : ℝ) / (m0 : ℝ)) * (a0 + Real.log (1 / Jplus S f)) := by ring
  -- Step 3: Deduce Jplus S f > n^(-c) using Proposition 1 on projFun S f!
  have hDS_lt_cN : Real.log (1 / Jplus S f) < c * N := by
    by_contra hge
    have hDS_ge : c * N ≤ Real.log (1 / Jplus S f) := not_lt.mp hge
    have hDS_le_N2 : Real.log (1 / Jplus S f) ≤ N ^ 2 :=
      calc Real.log (1 / Jplus S f) ≤ Real.log (1 / Ef f) :=
            Real.log_le_log (div_pos one_pos hJS_pos) (one_div_le_one_div_of_le hEf_pos (by
              have : Jplus (∅ : Finset (Fin n)) f = Ef f := by
                unfold Jplus Ef projSet
                have hfe : (Finset.univ.filter fun x : Fin n → Bool =>
                    ∃ y : Fin n → Bool, (∀ i, i ∉ (∅ : Finset (Fin n)) → y i = x i) ∧ f y = true) =
                    Finset.univ.filter fun x : Fin n → Bool => f x = true := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                    not_false_eq_true, forall_true_left]
                  exact ⟨fun ⟨y, hyx, hfy⟩ => by rwa [← funext hyx], fun hfx => ⟨x, fun _ => rfl, hfx⟩⟩
                rw [hfe]
              rw [← this]; exact Jplus_mono (Finset.empty_subset S) f))
        _ ≤ β * N := le_of_lt hD_lt
        _ ≤ N * N := mul_le_mul_of_nonneg_right hβN (le_of_lt hN_pos)
        _ = N ^ 2 := (sq N).symm
    have hJ_cond : ∀ T : Finset (Fin n), (T.card : ℝ) ≤ Real.sqrt (n : ℝ) →
        Jplus T (projFun S f) ≤ Real.exp 1 * Ef (projFun S f) := by
      intro T hT
      rw [Ef_projFun]
      have hlog_le := hstep44 T hT
      have hle_half : d * ((T.card : ℝ) / (m0 : ℝ)) * (a0 + Real.log (1 / Jplus S f)) ≤ 1 / 4 := by
        calc d * ((T.card : ℝ) / (m0 : ℝ)) * (a0 + Real.log (1 / Jplus S f))
            ≤ d * (Real.sqrt (n : ℝ) / ((19 / 20 : ℝ) * (n : ℝ))) * (a0 + β * N) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (div_le_div₀ (Real.sqrt_nonneg _) hT (by positivity) hm0_ge) (by linarith))
                (by linarith) (by linarith) (by positivity)
          _ ≤ 1 / 4 := hsmall_q
      have hle1 : Real.log (Jplus T (projFun S f) / Jplus S f) ≤ 1 := by linarith
      have hJT_pos : 0 < Jplus T (projFun S f) := by
        rw [Jplus_projFun]; exact lt_of_lt_of_le hJS_pos (Jplus_mono Finset.subset_union_left f)
      have hexp := Real.exp_le_exp.mpr hle1
      rw [Real.exp_log (div_pos hJT_pos hJS_pos), div_le_iff₀ hJS_pos] at hexp
      exact hexp
    have hAS_ne : (Finset.univ.filter fun x : Fin n → Bool => projFun S f x = true).Nonempty := by
      rw [filter_projFun_eq]
      refine Finset.card_pos.mp ?_
      have : (0 : ℝ) < ((projSet S f).card : ℝ) := by
        unfold Jplus at hJS_pos; exact (div_pos_iff_of_pos_right (by positivity)).mp hJS_pos
      exact_mod_cast this
    have hProp1_S := hProp1 n hnN1 (projFun S f) hAS_ne (by rwa [Ef_projFun]) (by rwa [Ef_projFun]) hJ_cond
    rw [Ef_projFun, filter_projFun_eq] at hProp1_S
    -- Upper bound B_val (projSet S f) ≤ (3/2) * d * (a0 + D_S) (eq. 4.5)
    have hB_upper : B_val (projSet S f) ≤ (3 / 2 : ℝ) * d * (a0 + Real.log (1 / Jplus S f)) := by
      have hBeq := B_val_eq_sum_Jplus (projFun S f) hAS_ne
      dsimp only at hBeq
      rw [filter_projFun_eq, Ef_projFun] at hBeq
      rw [hBeq]
      -- Terms with i ∈ S are 0!
      have hzero_S : ∀ i ∈ S, Jplus {i} (projFun S f) / Jplus S f - 1 = 0 := by
        intro i hi
        rw [Jplus_projFun, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hi),
            div_self (ne_of_gt hJS_pos), sub_self]
      have hsum_compl : ∑ i : Fin n, (Jplus {i} (projFun S f) / Jplus S f - 1) =
          ∑ i ∈ Sᶜ, (Jplus {i} (projFun S f) / Jplus S f - 1) := by
        rw [← Finset.sum_subset (Finset.subset_univ Sᶜ)]
        intro i _ hi; exact hzero_S i (by simpa using hi)
      rw [hsum_compl]
      set x := d * (1 / (m0 : ℝ)) * (a0 + Real.log (1 / Jplus S f))
      have hx_le_quarter : x ≤ 1 / 4 := by
        have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ n)
        calc x ≤ d * (Real.sqrt (n : ℝ) / ((19 / 20 : ℝ) * (n : ℝ))) * (a0 + β * N) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (div_le_div₀ (Real.sqrt_nonneg _) h1_le_sqrt (by positivity) hm0_ge) (by linarith))
                (by linarith) (by linarith) (by positivity)
          _ ≤ 1 / 4 := hsmall_q
      have hexp_32 : Real.exp x - 1 ≤ (3 / 2 : ℝ) * x := by
        have hx0 : 0 ≤ x := by positivity
        have h1mx_pos : 0 < 1 - x := by linarith
        have hinv : 1 - x ≤ (Real.exp x)⁻¹ := by
          rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
        have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
          rw [← inv_inv (Real.exp x)]
          exact inv_anti₀ h1mx_pos hinv
        have hrat : (1 - x)⁻¹ - 1 ≤ (3 / 2 : ℝ) * x := by
          have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [ne_of_gt h1mx_pos]; ring
          rw [hsub, div_le_iff₀ h1mx_pos]
          nlinarith
        linarith
      have hterm : ∀ i ∈ Sᶜ, Jplus {i} (projFun S f) / Jplus S f - 1 ≤ (3 / 2 : ℝ) * x := by
        intro i _
        have h1_le_sqrt : (({i} : Finset (Fin n)).card : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Finset.card_singleton, Nat.cast_one, Real.le_sqrt (by norm_num) (by positivity)]
          exact_mod_cast (by omega : 1 ≤ n)
        have hlog_le := hstep44 {i} h1_le_sqrt
        rw [Finset.card_singleton, Nat.cast_one] at hlog_le
        have hJ_pos : 0 < Jplus {i} (projFun S f) := by
          rw [Jplus_projFun]; exact lt_of_lt_of_le hJS_pos (Jplus_mono Finset.subset_union_left f)
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log (div_pos hJ_pos hJS_pos)] at hexp
        linarith
      calc ∑ i ∈ Sᶜ, (Jplus {i} (projFun S f) / Jplus S f - 1)
          ≤ ∑ _i ∈ Sᶜ, ((3 / 2 : ℝ) * x) := Finset.sum_le_sum hterm
        _ = (m0 : ℝ) * ((3 / 2 : ℝ) * x) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
        _ = (3 / 2 : ℝ) * d * (a0 + Real.log (1 / Jplus S f)) := by
            simp only [x]; field_simp [ne_of_gt (Nat.cast_pos.mpr hm0_pos)]
    -- Contradiction: (1/100) D_S log N ≤ B_val ≤ (3/2)*(1/200)*(1 + 1/200) D_S log N < (1/100) D_S log N!
    have ha0_le : a0 ≤ (1 / 200) * Real.log (1 / Jplus S f) := by
      simp only [a0]; linarith
    have hlogN_pos : 0 < Real.log N := by linarith
    have hDS_pos : 0 < Real.log (1 / Jplus S f) := lt_of_lt_of_le (mul_pos hc hN_pos) hDS_ge
    simp only [d] at hB_upper
    nlinarith [hProp1_S, hB_upper, ha0_le]
  -- Step 4: Run KKL greedy for k = n / 20 steps from S!
  set k : ℕ := n / 20
  rcases kkl_greedy_iter (by omega : 16 ≤ n) f S hJS_pos k with ⟨S', hSS', hcard', hcase⟩
  have hS'_card : S'.card ≤ n / 10 := by omega
  rcases hcase with hdone | hlog_lb
  · exact ⟨S', hS'_card, hdone⟩
  · -- Show log(Jplus S' f) > 0, contradicting Jplus S' f ≤ 1!
    exfalso
    have hk_lb : (n : ℝ) / 25 ≤ (k : ℝ) := by
      have hnat : 20 * k + 19 ≥ n := by omega
      have hR : 20 * (k : ℝ) + 19 ≥ (n : ℝ) := by exact_mod_cast hnat
      have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      linarith
    have hlogJS : -(c * N) < Real.log (Jplus S f) := by
      have h1 : Real.log (1 / Jplus S f) = -Real.log (Jplus S f) := by
        rw [Real.log_div one_ne_zero (ne_of_gt hJS_pos), Real.log_one, zero_sub]
      rw [h1] at hDS_lt_cN
      exact neg_lt.mp hDS_lt_cN
    have hstep_pos : c * N ≤ (k : ℝ) * (N / (16 * (n : ℝ))) := by
      have h1 : (n : ℝ) / 25 * (N / (16 * (n : ℝ))) = (1 / 400 : ℝ) * N := by
        field_simp [ne_of_gt hn_pos]; ring
      have h2 : (n : ℝ) / 25 * (N / (16 * (n : ℝ))) ≤ (k : ℝ) * (N / (16 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hk_lb (by positivity)
      simp only [c]; linarith
    have hlog_pos : 0 < Real.log (Jplus S' f) := by
      change Real.log (Jplus S f) + (k : ℝ) * (N / (16 * (n : ℝ))) ≤ Real.log (Jplus S' f) at hlog_lb
      have hsum : 0 < Real.log (Jplus S f) + c * N := neg_lt_iff_pos_add.mp hlogJS
      have hle : Real.log (Jplus S f) + c * N ≤ Real.log (Jplus S f) + (k : ℝ) * (N / (16 * (n : ℝ))) :=
        add_le_add le_rfl hstep_pos
      exact lt_of_lt_of_le hsum (le_trans hle hlog_lb)
    have hJ'_le1 : Real.log (Jplus S' f) ≤ 0 :=
      Real.log_nonpos (le_of_lt (lt_of_lt_of_le hJS_pos (Jplus_mono hSS' f))) (Jplus_le_one S' f)
    linarith

end Section3Prop1

end Coalitions

theorem OMA.disproof : ¬ (type_of% @OMA.S_no_influential_coalitions_of_size_n_10_p_0103.main) := by
  intro hmain
  rcases hmain with ⟨β, hβ, f, hE, hI⟩
  rcases Coalitions.master_coalition_theorem hβ with ⟨N0, hN0⟩
  have hI_q := hI (1 / 4 : ℝ) (by norm_num)
  have hev := (hE.and (hI_q.and (Filter.eventually_ge_atTop N0)))
  rcases hev.exists with ⟨n, ⟨hElb, hEub⟩, hIub, hnN0⟩
  have hElb' : (n : ℝ) ^ (-β) < Coalitions.Ef (f n) := hElb
  rcases hN0 n hnN0 (f n) hElb' with ⟨S, hScard, hJlb⟩
  have hle_univ : n / 10 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; omega
  rcases Finset.exists_superset_card_eq hScard hle_univ with ⟨S', hSS', hS'card⟩
  have hJ' : (3 / 4 : ℝ) ≤ Coalitions.Jplus S' (f n) :=
    le_trans hJlb (Coalitions.Jplus_mono hSS' (f n))
  have hI' : (1 / 4 : ℝ) ≤ OMA.S_no_influential_coalitions_of_size_n_10_p_0103.Iplus S' (f n) := by
    change (1 / 4 : ℝ) ≤ Coalitions.Jplus S' (f n) - Coalitions.Ef (f n)
    have hEub' : Coalitions.Ef (f n) ≤ 1 / 2 := hEub
    linarith
  have hlt := hIub S' hS'card
  linarith
