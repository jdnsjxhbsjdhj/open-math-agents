import OMAStatements.S_mo_256402
import Mathlib

open OMA.S_mo_256402

namespace OMA256402

lemma aug_props (G : Type u) [Group G] :
    (∀ g : G, aug G (MonoidAlgebra.single g 1) = 1) ∧
    (∀ x : MonoidAlgebra ℚ G,
      x ∈ augIdeal G ↔
        x ∈ Ideal.span { y : MonoidAlgebra ℚ G | ∃ g : G, y = MonoidAlgebra.single g 1 - 1 }) ∧
    (∀ g h : G, MonoidAlgebra.single (g * h * g⁻¹ * h⁻¹) (1 : ℚ) - 1 ∈ augIdeal G ^ 2) := by
  have hsingle : ∀ g : G, aug G (MonoidAlgebra.single g 1) = 1 := fun g => by
    simp [aug]
  refine ⟨hsingle, ?_, ?_⟩
  · intro x
    let S : Ideal (MonoidAlgebra ℚ G) :=
      Ideal.span { y : MonoidAlgebra ℚ G | ∃ g : G, y = MonoidAlgebra.single g 1 - 1 }
    constructor
    · intro hx
      have hx0 : aug G x = 0 := hx
      have hdecomp : x = ∑ g ∈ x.coeff.support,
          MonoidAlgebra.single 1 (x.coeff g) * (MonoidAlgebra.single g 1 - 1) +
          MonoidAlgebra.single 1 (aug G x) := by
        have hsum_x : x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
          apply MonoidAlgebra.ext; apply Finsupp.ext; intro g
          change x.coeff g = (∑ k ∈ x.coeff.support, MonoidAlgebra.single k (x.coeff k)).coeff g
          have hcoeff_sum : ∀ (s : Finset G) (f : G → MonoidAlgebra ℚ G),
              (∑ k ∈ s, f k).coeff = ∑ k ∈ s, (f k).coeff := by
            intro s f
            induction s using Finset.cons_induction with
            | empty => rfl
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
          rw [hcoeff_sum, Finsupp.finsetSum_apply]
          change x.coeff g = ∑ k ∈ x.coeff.support, (Finsupp.single k (x.coeff k)) g
          by_cases hg : g ∈ x.coeff.support
          · rw [Finset.sum_eq_single g]
            · simp
            · intro k _ hkg; exact Finsupp.single_eq_of_ne hkg.symm
            · intro h; exact absurd hg h
          · rw [Finset.sum_eq_zero]
            · exact (Finsupp.notMem_support_iff.mp hg)
            · intro k hk; exact Finsupp.single_eq_of_ne (fun heq => hg (heq ▸ hk))
        have hsum_aug : aug G x = ∑ g ∈ x.coeff.support, x.coeff g := by
          conv_lhs => rw [hsum_x]
          rw [map_sum]
          apply Finset.sum_congr rfl; intro g _
          have : MonoidAlgebra.single g (x.coeff g) =
              MonoidAlgebra.single 1 (x.coeff g) * MonoidAlgebra.single g 1 := by
            rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
          rw [this, map_mul, hsingle g, mul_one]
          simp [aug]
        rw [hsum_aug]
        calc x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := hsum_x
          _ = ∑ g ∈ x.coeff.support,
                (MonoidAlgebra.single 1 (x.coeff g) * (MonoidAlgebra.single g 1 - 1) +
                  MonoidAlgebra.single 1 (x.coeff g)) := by
            apply Finset.sum_congr rfl; intro g _
            rw [mul_sub, mul_one, sub_add_cancel, MonoidAlgebra.single_mul_single, one_mul, mul_one]
          _ = (∑ g ∈ x.coeff.support,
                MonoidAlgebra.single 1 (x.coeff g) * (MonoidAlgebra.single g 1 - 1)) +
              ∑ g ∈ x.coeff.support, MonoidAlgebra.single 1 (x.coeff g) := Finset.sum_add_distrib
          _ = _ := by
            congr 1
            symm
            apply map_sum (MonoidAlgebra.singleOneRingHom : ℚ →+* MonoidAlgebra ℚ G)
      rw [hdecomp, hx0, MonoidAlgebra.single_zero, add_zero]
      exact S.sum_mem fun g _ => S.mul_mem_left _ (Ideal.subset_span ⟨g, rfl⟩)
    · intro hx
      have hle : S ≤ augIdeal G := by
        rw [Ideal.span_le]
        rintro _ ⟨g, rfl⟩
        change aug G (MonoidAlgebra.single g 1 - 1) = 0
        rw [map_sub, hsingle g, map_one, sub_self]
      exact hle hx
  · intro g h
    have hmem : ∀ k : G, MonoidAlgebra.single k (1 : ℚ) - 1 ∈ augIdeal G := fun k => by
      change aug G (MonoidAlgebra.single k 1 - 1) = 0
      rw [map_sub, hsingle k, map_one, sub_self]
    have hid : MonoidAlgebra.single (g * h * g⁻¹ * h⁻¹) (1 : ℚ) - 1 =
        ((MonoidAlgebra.single g 1 - 1) * (MonoidAlgebra.single h 1 - 1) -
         (MonoidAlgebra.single h 1 - 1) * (MonoidAlgebra.single g 1 - 1)) *
        MonoidAlgebra.single (g⁻¹ * h⁻¹) 1 := by
      have hmul : ∀ a b : G,
          (MonoidAlgebra.single a (1 : ℚ) : MonoidAlgebra ℚ G) * MonoidAlgebra.single b 1 =
            MonoidAlgebra.single (a * b) 1 := fun a b => by
        rw [MonoidAlgebra.single_mul_single, mul_one]
      have hone : (1 : MonoidAlgebra ℚ G) = MonoidAlgebra.single 1 1 := rfl
      simp only [sub_mul, mul_sub, mul_one, one_mul, hmul]
      have h1 : h * g * (g⁻¹ * h⁻¹) = (1 : G) := by group
      have h2 : g * h * (g⁻¹ * h⁻¹) = g * h * g⁻¹ * h⁻¹ := by group
      simp only [h1, h2, ← hone]
      abel
    rw [hid]
    have hsq : augIdeal G ^ 2 = augIdeal G * augIdeal G := by
      have h2 : (2 : ℕ) = 1 + 1 := rfl
      rw [h2, Submodule.pow_succ, Submodule.pow_one]
    rw [hsq]
    rw [show ((MonoidAlgebra.single g (1 : ℚ) - 1) * (MonoidAlgebra.single h 1 - 1) -
        (MonoidAlgebra.single h 1 - 1) * (MonoidAlgebra.single g 1 - 1)) *
        MonoidAlgebra.single (g⁻¹ * h⁻¹) 1 =
        (MonoidAlgebra.single g 1 - 1) * ((MonoidAlgebra.single h 1 - 1) * MonoidAlgebra.single (g⁻¹ * h⁻¹) 1) -
        (MonoidAlgebra.single h 1 - 1) * ((MonoidAlgebra.single g 1 - 1) * MonoidAlgebra.single (g⁻¹ * h⁻¹) 1) from by
      rw [sub_mul, mul_assoc, mul_assoc]]
    have hmul_r : ∀ a ∈ augIdeal G, ∀ b : MonoidAlgebra ℚ G, a * b ∈ augIdeal G := fun a ha b => by
      change aug G (a * b) = 0
      rw [map_mul, show aug G a = 0 from ha, zero_mul]
    exact Ideal.sub_mem _
      (Ideal.mul_mem_mul (hmem g) (hmul_r _ (hmem h) _))
      (Ideal.mul_mem_mul (hmem h) (hmul_r _ (hmem g) _))

lemma texp_add (A : Type u) [CommRing A] [Algebra ℚ A] (N : ℕ) (x y : A)
    (hnil : ∀ i j : ℕ, N ≤ i + j → x ^ i * y ^ j = 0) :
    texp N (x + y) = texp N x * texp N y := by
  unfold texp
  rw [Finset.sum_mul]
  have hrhs : ∑ i ∈ Finset.range N, ((i.factorial : ℚ)⁻¹ • x ^ i) *
      ∑ j ∈ Finset.range N, (j.factorial : ℚ)⁻¹ • y ^ j =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        (((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹)) • (x ^ p.1 * y ^ p.2) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_mul_smul_comm]
  rw [hrhs]
  have hsub : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      (((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹)) • (x ^ p.1 * y ^ p.2) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
        (((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹)) • (x ^ p.1 * y ^ p.2) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    rw [Finset.mem_filter] at hnot
    have hge : N ≤ p.1 + p.2 := by push Not at hnot; exact hnot hp
    rw [hnil p.1 p.2 hge, smul_zero]
  rw [hsub]
  have hpart : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
      (((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹)) • (x ^ p.1 * y ^ p.2) =
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1),
        (((i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹)) • (x ^ i * y ^ (k - i)) := by
    have hmap : ∀ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
        p.1 + p.2 ∈ Finset.range N := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl; intro k hk
    rw [Finset.mem_range] at hk
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_range.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ h1
      rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext h1 (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨(i, k - i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
         by omega⟩, by omega⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      have h2 : p.2 = k - p.1 := by omega
      rw [h2]
  rw [hpart]
  apply Finset.sum_congr rfl; intro k _
  rw [add_pow, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.mem_range] at hi
  have hle : i ≤ k := by omega
  have hbinom : (k.factorial : ℚ)⁻¹ * (k.choose i : ℚ) =
      (i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹ := by
    have hf : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have h3 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    field_simp [h1, h2, h3]
    linarith
  rw [mul_comm (x ^ i * y ^ (k - i)) (k.choose i : A)]
  rw [show (k.choose i : A) * (x ^ i * y ^ (k - i)) = ((k.choose i : ℚ) • (x ^ i * y ^ (k - i))) from by
    rw [Algebra.smul_def, map_natCast]]
  rw [← mul_smul, hbinom]

lemma poly_texp_deriv (N : ℕ) (hN : 1 ≤ N) :
    let P : Polynomial ℚ := ∑ k ∈ Finset.range N, Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k
    ∀ k < N - 1, (Polynomial.derivative P).coeff k = P.coeff k := by
  intro P k hk
  simp only [P, map_sum, Polynomial.finsetSum_coeff, Polynomial.derivative_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow]
  have hL : ∑ x ∈ Finset.range N,
      (if k = x - 1 then (x.factorial : ℚ)⁻¹ * (x : ℚ) else 0) =
      ((k + 1).factorial : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ) := by
    rw [Finset.sum_eq_single (k + 1)]
    · rw [if_pos (by omega)]
    · intro x _ hne
      by_cases hx0 : x = 0
      · subst hx0; simp
      · rw [if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hR : ∑ x ∈ Finset.range N, (if k = x then (x.factorial : ℚ)⁻¹ else 0) = (k.factorial : ℚ)⁻¹ := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hL, hR, Nat.factorial_succ]
  have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [h1, h2]

lemma poly_tlog_deriv (N : ℕ) (hN : 1 ≤ N) :
    let Q : Polynomial ℚ := ∑ k ∈ Finset.Ico 1 N, Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.X ^ k
    ∀ k < N - 1, ((1 + Polynomial.X) * Polynomial.derivative Q).coeff k = if k = 0 then 1 else 0 := by
  intro Q k hk
  have hd : ∀ m < N - 1, (Polynomial.derivative Q).coeff m = (-1 : ℚ) ^ m := fun m hm => by
    simp only [Q, map_sum, Polynomial.finsetSum_coeff, Polynomial.derivative_C_mul_X_pow]
    rw [Finset.sum_eq_single (m + 1)]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega)]
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]; field_simp [hne]
    · intro x hx hne
      rw [Finset.mem_Ico] at hx
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h
  rw [add_mul, one_mul, Polynomial.coeff_add]
  cases k with
  | zero =>
    rw [if_pos rfl, Polynomial.coeff_X_mul_zero, add_zero, hd 0 (by omega), pow_zero]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), Polynomial.coeff_X_mul, hd (m + 1) hk, hd m (by omega), pow_succ]
    ring

lemma poly_eval_eq_of_coeff_eq {A : Type u} [CommRing A] [Algebra ℚ A]
    (N : ℕ) (x : A) (hx : x ^ N = 0) (f g : Polynomial ℚ)
    (hcoeff : ∀ k < N, f.coeff k = g.coeff k) :
    Polynomial.aeval x f = Polynomial.aeval x g := by
  have hdvd : Polynomial.X ^ N ∣ f - g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, hcoeff k hk, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hev := congrArg (Polynomial.aeval x) hq
  rw [map_sub, map_mul, map_pow, Polynomial.aeval_X, hx, zero_mul] at hev
  exact sub_eq_zero.mp hev

lemma coeff_eq_of_deriv_eq (N : ℕ) (f g : Polynomial ℚ)
    (h0 : f.coeff 0 = g.coeff 0)
    (hd : ∀ k < N - 1, (Polynomial.derivative f).coeff k = (Polynomial.derivative g).coeff k) :
    ∀ k < N, f.coeff k = g.coeff k := by
  intro k hk
  cases k with
  | zero => exact h0
  | succ m =>
    have h := hd m (by omega)
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at h
    have hne : ((m : ℚ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact mul_right_cancel₀ hne h

lemma coeff_mul_lt (N : ℕ) (f₁ f₂ g₁ g₂ : Polynomial ℚ)
    (h1 : ∀ k < N, f₁.coeff k = f₂.coeff k)
    (h2 : ∀ k < N, g₁.coeff k = g₂.coeff k) :
    ∀ k < N, (f₁ * g₁).coeff k = (f₂ * g₂).coeff k := fun k hk => by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl; intro p hp
  have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

lemma coeff_comp_lt (N : ℕ) (f g₁ g₂ : Polynomial ℚ) (_h0₁ : g₁.coeff 0 = 0)
    (h : ∀ k < N, g₁.coeff k = g₂.coeff k) :
    ∀ k < N, (f.comp g₁).coeff k = (f.comp g₂).coeff k := by
  intro k hk
  have hdvd : Polynomial.X ^ N ∣ f.comp g₁ - f.comp g₂ := by
    have hg : Polynomial.X ^ N ∣ g₁ - g₂ := by
      rw [Polynomial.X_pow_dvd_iff]; intro j hj; rw [Polynomial.coeff_sub, h j hj, sub_self]
    obtain ⟨q, hq⟩ := hg
    have hg2 : g₁ = g₂ + Polynomial.X ^ N * q := eq_add_of_sub_eq' hq
    rw [hg2]
    clear hq hg2 h _h0₁ k hk
    induction f using Polynomial.induction_on with
    | C a => simp
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [Polynomial.add_comp]
      rw [show (p₁.comp (g₂ + Polynomial.X ^ N * q) + p₂.comp (g₂ + Polynomial.X ^ N * q)) -
          (p₁.comp g₂ + p₂.comp g₂) =
          (p₁.comp (g₂ + Polynomial.X ^ N * q) - p₁.comp g₂) +
          (p₂.comp (g₂ + Polynomial.X ^ N * q) - p₂.comp g₂) from by ring]
      exact dvd_add hp₁ hp₂
    | monomial n a _ih =>
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      have hpow : Polynomial.X ^ N ∣ (g₂ + Polynomial.X ^ N * q) ^ (n + 1) - g₂ ^ (n + 1) := by
        have hstep : ∀ m : ℕ, Polynomial.X ^ N ∣ (g₂ + Polynomial.X ^ N * q) ^ m - g₂ ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, pow_succ, show (g₂ + Polynomial.X ^ N * q) ^ m * (g₂ + Polynomial.X ^ N * q) - g₂ ^ m * g₂ =
              ((g₂ + Polynomial.X ^ N * q) ^ m - g₂ ^ m) * (g₂ + Polynomial.X ^ N * q) +
              g₂ ^ m * (Polynomial.X ^ N * q) from by ring]
            exact dvd_add (dvd_mul_of_dvd_left ihm _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        exact hstep (n + 1)
      simpa [mul_sub] using dvd_mul_of_dvd_right hpow (Polynomial.C a)
  rw [Polynomial.X_pow_dvd_iff] at hdvd
  exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using hdvd k hk)

lemma texp_tlog_props (A : Type u) [CommRing A] [Algebra ℚ A] (N : ℕ) (x : A) (hx : x ^ N = 0) :
    texp N x * texp N (-x) = 1 ∧
    (1 ≤ N → tlog N (texp N x - 1) = x) ∧
    (1 ≤ N → texp N (tlog N x) = 1 + x) := by
  refine ⟨?_, ?_, ?_⟩
  · cases N with
    | zero =>
      simp only [pow_zero] at hx
      simp [texp, hx.symm]
    | succ M =>
      have hnil : ∀ i j : ℕ, M + 1 ≤ i + j → x ^ i * (-x) ^ j = 0 := fun i j hij => by
        rw [neg_eq_neg_one_mul x, mul_pow, mul_left_comm, ← pow_add]
        have : x ^ (i + j) = 0 := by
          rw [show i + j = (M + 1) + (i + j - (M + 1)) from by omega, pow_add, hx, zero_mul]
        rw [this, mul_zero]
      have h := texp_add A (M + 1) x (-x) hnil
      rw [add_neg_cancel] at h
      rw [← h]
      unfold texp
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hne; simp [zero_pow hne]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h0
  · intro hN
    let P : Polynomial ℚ := ∑ k ∈ Finset.range N, Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k
    let Q : Polynomial ℚ := ∑ k ∈ Finset.Ico 1 N, Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.X ^ k
    have hP0 : (P - 1).coeff 0 = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero]
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hP_eval : Polynomial.aeval x P = texp N x := by
      simp [P, texp, map_sum, Algebra.smul_def]
    have hQ_eval : ∀ y : A, Polynomial.aeval y Q = tlog N y := fun y => by
      simp [Q, tlog, map_sum, Algebra.smul_def]
    have hQP_eval : Polynomial.aeval x (Q.comp (P - 1)) = tlog N (texp N x - 1) := by
      rw [Polynomial.aeval_comp, map_sub, map_one, hP_eval, hQ_eval]
    rw [← hQP_eval]
    conv_rhs => rw [← Polynomial.aeval_X (R := ℚ) x]
    apply poly_eval_eq_of_coeff_eq N x hx (Q.comp (P - 1)) Polynomial.X
    apply coeff_eq_of_deriv_eq N
    · rw [Polynomial.coeff_X_zero]
      have : (Q.comp (P - 1)).eval 0 = Q.eval ((P - 1).eval 0) := Polynomial.eval_comp
      rw [Polynomial.coeff_zero_eq_eval_zero, this, ← Polynomial.coeff_zero_eq_eval_zero, hP0]
      simp [Q, Polynomial.eval_finsetSum]
      exact Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_Ico] at hk; rw [zero_pow (by omega), mul_zero]
    · intro k hk
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
        Polynomial.derivative_X]
      have hd1 : ∀ j < N - 1, (Polynomial.derivative P).coeff j = P.coeff j := poly_texp_deriv N hN
      have hmul1 : ((Polynomial.derivative Q).comp (P - 1) * Polynomial.derivative P).coeff k =
          ((Polynomial.derivative Q).comp (P - 1) * P).coeff k :=
        coeff_mul_lt (N - 1) _ _ _ _ (fun _ _ => rfl) hd1 k hk
      rw [mul_comm (Polynomial.derivative P), hmul1]
      have hPeq : P = (1 + Polynomial.X).comp (P - 1) := by
        simp [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
      have hmul2 : ((Polynomial.derivative Q).comp (P - 1) * P).coeff k =
          ((Polynomial.derivative Q).comp (P - 1) * (1 + Polynomial.X).comp (P - 1)).coeff k := by
        rw [← hPeq]
      rw [hmul2, ← Polynomial.mul_comp]
      have hQ1 : ∀ j < N - 1, ((Polynomial.derivative Q) * (1 + Polynomial.X)).coeff j = (1 : Polynomial ℚ).coeff j := by
        intro j hj
        rw [mul_comm, poly_tlog_deriv N hN j hj, Polynomial.coeff_one]
      have hdvd : Polynomial.X ^ (N - 1) ∣ Polynomial.derivative Q * (1 + Polynomial.X) - 1 := by
        rw [Polynomial.X_pow_dvd_iff]; intro j hj; rw [Polynomial.coeff_sub, hQ1 j hj, sub_self]
      obtain ⟨r, hr⟩ := hdvd
      have hcomp_dvd : Polynomial.X ^ (N - 1) ∣
          ((Polynomial.derivative Q * (1 + Polynomial.X)).comp (P - 1)) - 1 := by
        have hcomp_eq : (Polynomial.derivative Q * (1 + Polynomial.X) - 1).comp (P - 1) =
            (Polynomial.derivative Q * (1 + Polynomial.X)).comp (P - 1) - 1 := by
          simp [Polynomial.sub_comp, Polynomial.one_comp]
        rw [← hcomp_eq, hr, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
        have hX_dvd : Polynomial.X ∣ P - 1 := Polynomial.X_dvd_iff.mpr hP0
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX_dvd (N - 1)) _
      rw [Polynomial.X_pow_dvd_iff] at hcomp_dvd
      have := hcomp_dvd k hk
      rw [Polynomial.coeff_sub] at this
      exact sub_eq_zero.mp this
  · intro hN
    let P : Polynomial ℚ := ∑ k ∈ Finset.range N, Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k
    let Q : Polynomial ℚ := ∑ k ∈ Finset.Ico 1 N, Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.X ^ k
    have hQ0 : Q.coeff 0 = 0 := by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      exact Finset.sum_eq_zero fun k hk => by rw [Finset.mem_Ico] at hk; rw [if_neg (by omega)]
    have hP_eval : ∀ y : A, Polynomial.aeval y P = texp N y := fun y => by
      simp [P, texp, map_sum, Algebra.smul_def]
    have hQ_eval : Polynomial.aeval x Q = tlog N x := by
      simp [Q, tlog, map_sum, Algebra.smul_def]
    have hPQ_eval : Polynomial.aeval x (P.comp Q) = texp N (tlog N x) := by
      rw [Polynomial.aeval_comp, hQ_eval, hP_eval]
    rw [← hPQ_eval, show 1 + x = Polynomial.aeval x ((1 + Polynomial.X : Polynomial ℚ)) from by
      rw [map_add, map_one, Polynomial.aeval_X]]
    apply poly_eval_eq_of_coeff_eq N x hx (P.comp Q) (1 + Polynomial.X)
    -- Show `(1 + X) * (P.comp Q)' ≡ P.comp Q (mod X^{N-1})`!
    let R : Polynomial ℚ := P.comp Q
    have hR0 : R.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, show R.eval 0 = P.eval (Q.eval 0) from Polynomial.eval_comp,
        ← Polynomial.coeff_zero_eq_eval_zero, hQ0]
      simp only [P, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hne; simp [zero_pow hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hode : ∀ m < N - 1, ((1 + Polynomial.X) * Polynomial.derivative R).coeff m = R.coeff m := by
      intro m hm
      have hderiv : Polynomial.derivative R = (Polynomial.derivative P).comp Q * Polynomial.derivative Q :=
        (Polynomial.derivative_comp P Q).trans (mul_comm _ _)
      rw [hderiv, show (1 + Polynomial.X) * ((Polynomial.derivative P).comp Q * Polynomial.derivative Q) =
          (Polynomial.derivative P).comp Q * ((1 + Polynomial.X) * Polynomial.derivative Q) from by ring]
      have h1 : ∀ j < N - 1, ((Polynomial.derivative P).comp Q).coeff j = (P.comp Q).coeff j := by
        intro j hj
        have hdP : ∀ i < N - 1, (Polynomial.derivative P).coeff i = P.coeff i := poly_texp_deriv N hN
        have hdvd : Polynomial.X ^ (N - 1) ∣ Polynomial.derivative P - P := by
          rw [Polynomial.X_pow_dvd_iff]; intro i hi; rw [Polynomial.coeff_sub, hdP i hi, sub_self]
        obtain ⟨s, hs⟩ := hdvd
        have hcd : Polynomial.X ^ (N - 1) ∣ (Polynomial.derivative P).comp Q - P.comp Q := by
          have : (Polynomial.derivative P - P).comp Q = (Polynomial.derivative P).comp Q - P.comp Q :=
            Polynomial.sub_comp
          rw [← this, hs, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
          exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hQ0) (N - 1)) _
        rw [Polynomial.X_pow_dvd_iff] at hcd
        exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using hcd j hj)
      have h2 : ∀ j < N - 1, ((1 + Polynomial.X) * Polynomial.derivative Q).coeff j = (1 : Polynomial ℚ).coeff j := by
        intro j hj; rw [poly_tlog_deriv N hN j hj, Polynomial.coeff_one]
      have := coeff_mul_lt (N - 1) _ _ _ _ h1 h2 m hm
      simpa [R] using this
    intro k hk
    induction k with
    | zero => rw [hR0]; simp
    | succ m ih =>
      have hm : m < N - 1 := by omega
      have hstep := hode m hm
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at hstep
      have hprev : (Polynomial.X * Polynomial.derivative R).coeff m = (m : ℚ) * R.coeff m := by
        cases m with
        | zero => simp
        | succ j =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          push_cast; ring
      rw [hprev] at hstep
      have hlin : R.coeff (m + 1) * ((m : ℚ) + 1) = (1 - (m : ℚ)) * R.coeff m := by linarith
      have hm_ne : ((m : ℚ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      cases m with
      | zero =>
        rw [hR0] at hlin
        have hR1 : R.coeff 1 = 1 := by norm_num at hlin; exact hlin
        rw [hR1]; simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      | succ j =>
        have ih' := ih (by omega)
        have hRHS : (1 + Polynomial.X : Polynomial ℚ).coeff (j + 1) = if j = 0 then 1 else 0 := by
          cases j <;> simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        rw [hRHS] at ih'
        have hRHS2 : (1 + Polynomial.X : Polynomial ℚ).coeff (j + 2) = 0 := by
          simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        rw [hRHS2]
        cases j with
        | zero =>
          have h0_eq : (1 - ((0 + 1 : ℕ) : ℚ)) * R.coeff (0 + 1) = 0 := by ring
          rw [h0_eq] at hlin
          exact (mul_eq_zero.mp hlin).resolve_right hm_ne
        | succ t =>
          simp only [Nat.succ_ne_zero, ite_false] at ih'
          rw [ih', mul_zero] at hlin
          exact (mul_eq_zero.mp hlin).resolve_right hm_ne

end OMA256402

theorem OMA.solution : type_of% @OMA.S_mo_256402.main :=
  ⟨OMA256402.aug_props, OMA256402.texp_add, OMA256402.texp_tlog_props⟩
