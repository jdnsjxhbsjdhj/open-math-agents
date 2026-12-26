import OMAStatements.S_mo_408182
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_408182

namespace OMA.P_mo_408182

theorem part1 (R A : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A] [Module.Flat R A]
    (π : R) (hπ : Irreducible π) (hπm : algebraMap R A π ∈ IsLocalRing.maximalIdeal A)
    (hred : IsReduced (A ⧸ Ideal.span {algebraMap R A π}))
    (hq : ∃ q : Ideal A, q.IsPrime ∧ Ideal.span {algebraMap R A π} ≤ q ∧
          q < IsLocalRing.maximalIdeal A) :
    ¬ ∃ p ∈ minimalPrimes A, (p ⊔ Ideal.span {algebraMap R A π}).radical =
          IsLocalRing.maximalIdeal A := by
  rintro ⟨p, hp, hrad⟩
  obtain ⟨q, -, hπq, hqm⟩ := hq
  set u := algebraMap R A π with hu
  set m := IsLocalRing.maximalIdeal A with hm
  have hnzd : ∀ x : A, u * x = 0 → x = 0 := by
    intro x hx
    have hreg : IsSMulRegular A π :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
    apply hreg
    simp only [smul_zero]
    rw [Algebra.smul_def]; exact hx
  have hann : Module.annihilator A A = ⊥ := Module.annihilator_eq_bot.mpr inferInstance
  have hpass : p ∈ associatedPrimes A A :=
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A A (by rw [hann]; exact hp)
  obtain ⟨hpprime, a, ha⟩ := (isAssociatedPrime_iff).mp hpass
  have hpa : ∀ x ∈ p, x * a = 0 := by
    intro x hx
    rw [ha, Submodule.mem_colon_singleton] at hx
    simpa using hx
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hpprime.ne_top
    rw [ha, eq_top_iff]
    intro x _
    rw [Submodule.mem_colon_singleton]; simp
  have hspan_ne : Ideal.span {u} ≠ ⊤ := by
    intro h
    have : Ideal.span {u} ≤ m := (Ideal.span_singleton_le_iff_mem _).mpr hπm
    rw [h] at this
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp this)
  -- find b0 with p b0 = 0, b0 ∉ (u)
  have hb0 : ∃ b, (∀ x ∈ p, x * b = 0) ∧ b ∉ Ideal.span {u} := by
    by_contra hcon
    push Not at hcon
    have key : ∀ n : ℕ, ∀ b : A, (∀ x ∈ p, x * b = 0) → b ≠ 0 → b ∈ Ideal.span {u} ^ n := by
      intro n
      induction n with
      | zero => intro b _ _; simp
      | succ n ih =>
        intro b hb hb0
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hcon b hb)
        have hc0 : c ≠ 0 := by rintro rfl; simp at hb0
        have hpc : ∀ x ∈ p, x * c = 0 := by
          intro x hx
          apply hnzd
          have := hb x hx
          linear_combination this
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih c hpc hc0) (Ideal.mem_span_singleton_self u)
    have : a ∈ ⨅ n : ℕ, Ideal.span {u} ^ n := by
      rw [Submodule.mem_iInf]; intro n; exact key n a hpa ha0
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hspan_ne] at this
    exact ha0 ((Submodule.mem_bot A).mp this)
  obtain ⟨b0, hpb0, hb0u⟩ := hb0
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge
    (IsNoetherian.noetherian m)
  have hmn : ∀ y ∈ m ^ n, y * b0 ∈ Ideal.span {u} := by
    intro y hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp (hn hy)
    rw [add_mul, hpb0 y1 hy1, zero_add]
    exact Ideal.mul_mem_right _ _ hy2
  have desc : ∀ n : ℕ, ∀ b : A, b ∉ Ideal.span {u} → (∀ y ∈ m ^ n, y * b ∈ Ideal.span {u}) →
      ∃ c, c ∉ Ideal.span {u} ∧ ∀ y ∈ m, y * c ∈ Ideal.span {u} := by
    intro n
    induction n with
    | zero =>
      intro b hb h
      exact absurd (by simpa using h 1 (by simp)) hb
    | succ n ih =>
      intro b hb h
      by_cases hall : ∀ y ∈ m, y * b ∈ Ideal.span {u}
      · exact ⟨b, hb, hall⟩
      · push Not at hall
        obtain ⟨x, hx, hxb⟩ := hall
        apply ih (x * b) hxb
        intro y hy
        rw [← mul_assoc]
        apply h
        rw [pow_succ]
        exact Ideal.mul_mem_mul hy hx
  obtain ⟨c, hcu, hmc⟩ := desc n b0 hb0u hmn
  by_cases hcm : c ∈ m
  · apply hcu
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hred.eq_zero
    refine ⟨2, ?_⟩
    rw [pow_two, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hmc c hcm
  · have hcunit : IsUnit c := by
      by_contra h
      exact hcm ((IsLocalRing.mem_maximalIdeal c).mpr h)
    obtain ⟨cu, rfl⟩ := hcunit
    have hmu : m ≤ Ideal.span {u} := by
      intro y hy
      have := Ideal.mul_mem_right (↑cu⁻¹ : A) _ (hmc y hy)
      simpa [mul_assoc] using this
    exact (lt_irrefl _ (lt_of_le_of_lt (hmu.trans hπq) hqm))



open MvPolynomial

noncomputable def JJ {R : Type} [CommRing R] (s t : R) : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span {X 0 * X 1, X 0 * X 2 - C s * (X 0 * X 3), X 1 * X 2, X 2 ^ 2 - C t * (X 2 * X 3)}

inductive Sd where
  | xx (a e : ℕ)
  | yy (b e : ℕ)
  | zz (e : ℕ)
  | ww (e : ℕ)
  deriving DecidableEq

def Sd.deg : Sd → ℕ
  | .xx a e => (a + 1) + e
  | .yy b e => (b + 1) + e
  | .zz e => 1 + e
  | .ww e => e

noncomputable def stdP (R : Type) [CommRing R] : Sd → MvPolynomial (Fin 4) R
  | .xx a e => X 0 ^ (a + 1) * X 3 ^ e
  | .yy b e => X 1 ^ (b + 1) * X 3 ^ e
  | .zz e => X 2 * X 3 ^ e
  | .ww e => X 3 ^ e

theorem stdP_homog (R : Type) [CommRing R] (i : Sd) : (stdP R i).IsHomogeneous i.deg := by
  cases i with
  | xx a e => exact (isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)
  | yy b e => exact (isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)
  | zz e => exact (isHomogeneous_X _ _).mul (isHomogeneous_X_pow _ _)
  | ww e => exact isHomogeneous_X_pow _ _

theorem monomial_eq4 {R : Type} [CommRing R] (u : Fin 4 →₀ ℕ) :
    (monomial u (1 : R)) = X 0 ^ u 0 * X 1 ^ u 1 * X 2 ^ u 2 * X 3 ^ u 3 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]

section mach
variable {R : Type} [CommRing R] (s t : R)

theorem reduce (a b c e : ℕ) : ∃ (r : R) (i : Sd), i.deg = a + b + c + e ∧
    Ideal.Quotient.mk (JJ s t) (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ e) =
      Ideal.Quotient.mk (JJ s t) (C r) * Ideal.Quotient.mk (JJ s t) (stdP R i) := by
  have h01 : Ideal.Quotient.mk (JJ s t) (X 0) * Ideal.Quotient.mk (JJ s t) (X 1) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  have h12 : Ideal.Quotient.mk (JJ s t) (X 1) * Ideal.Quotient.mk (JJ s t) (X 2) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  have h02 : Ideal.Quotient.mk (JJ s t) (X 0) * Ideal.Quotient.mk (JJ s t) (X 2) =
      Ideal.Quotient.mk (JJ s t) (C s) *
        (Ideal.Quotient.mk (JJ s t) (X 0) * Ideal.Quotient.mk (JJ s t) (X 3)) := by
    rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq]; exact Ideal.subset_span (by simp)
  have h22 : Ideal.Quotient.mk (JJ s t) (X 2) ^ 2 =
      Ideal.Quotient.mk (JJ s t) (C t) *
        (Ideal.Quotient.mk (JJ s t) (X 2) * Ideal.Quotient.mk (JJ s t) (X 3)) := by
    rw [← map_mul, ← map_mul, ← map_pow, Ideal.Quotient.eq]; exact Ideal.subset_span (by simp)
  simp only [map_mul, map_pow, stdP]
  set x := Ideal.Quotient.mk (JJ s t) (X 0)
  set y := Ideal.Quotient.mk (JJ s t) (X 1)
  set z := Ideal.Quotient.mk (JJ s t) (X 2)
  set w := Ideal.Quotient.mk (JJ s t) (X 3)
  set S := Ideal.Quotient.mk (JJ s t) (C s)
  set T := Ideal.Quotient.mk (JJ s t) (C t)
  have L1 : ∀ a c e : ℕ, x ^ (a + 1) * z ^ c * w ^ e = S ^ c * (x ^ (a + 1) * w ^ (e + c)) := by
    intro a c
    induction c with
    | zero => intro e; simp
    | succ c ih =>
      intro e
      have := ih (e + 1)
      linear_combination (x ^ a * z ^ c * w ^ e) * h02 + S * this
  have L2 : ∀ c e : ℕ, z ^ (c + 1) * w ^ e = T ^ c * (z * w ^ (e + c)) := by
    intro c
    induction c with
    | zero => intro e; simp
    | succ c ih =>
      intro e
      have := ih (e + 1)
      linear_combination (z ^ c * w ^ e) * h22 + T * this
  cases b with
  | succ b =>
    cases a with
    | succ a =>
      refine ⟨0, .ww (a + 1 + (b + 1) + c + e), rfl, ?_⟩
      have : x ^ (a + 1) * y ^ (b + 1) * z ^ c * w ^ e = (x * y) * (x ^ a * y ^ b * z ^ c * w ^ e) := by
        ring
      rw [this, h01]; simp
    | zero =>
      cases c with
      | succ c =>
        refine ⟨0, .ww (0 + (b + 1) + (c + 1) + e), rfl, ?_⟩
        have : x ^ 0 * y ^ (b + 1) * z ^ (c + 1) * w ^ e = (y * z) * (y ^ b * z ^ c * w ^ e) := by
          ring
        rw [this, h12]; simp
      | zero =>
        refine ⟨1, .yy b e, by simp [Sd.deg], ?_⟩
        simp <;> rfl
  | zero =>
    cases a with
    | succ a =>
      refine ⟨s ^ c, .xx a (e + c), by simp [Sd.deg]; omega, ?_⟩
      simp only [map_pow, pow_zero, mul_one]
      exact L1 a c e
    | zero =>
      cases c with
      | zero => exact ⟨1, .ww e, by simp [Sd.deg], by simp <;> rfl⟩
      | succ c =>
        refine ⟨t ^ c, .zz (e + c), by simp [Sd.deg]; omega, ?_⟩
        simp only [map_pow, pow_zero, one_mul]
        exact L2 c e

theorem mono_mem (u : Fin 4 →₀ ℕ) : ∃ (r : R) (i : Sd), i.deg = u 0 + u 1 + u 2 + u 3 ∧
    Ideal.Quotient.mkₐ R (JJ s t) (monomial u 1) = r • Ideal.Quotient.mkₐ R (JJ s t) (stdP R i) := by
  obtain ⟨r, i, hi, h⟩ := reduce s t (u 0) (u 1) (u 2) (u 3)
  refine ⟨r, i, hi, ?_⟩
  rw [← map_smul, smul_eq_C_mul, map_mul, Ideal.Quotient.mkₐ_eq_mk, monomial_eq4, h]

theorem span_top : (⊤ : Submodule R (MvPolynomial (Fin 4) R ⧸ JJ s t)) ≤
    Submodule.span R (Set.range (fun i => Ideal.Quotient.mkₐ R (JJ s t) (stdP R i))) := by
  intro q _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (JJ s t) q
  have key : ∀ u ∈ f.support, Ideal.Quotient.mkₐ R (JJ s t) (monomial u (coeff u f)) ∈
      Submodule.span R (Set.range (fun i => Ideal.Quotient.mkₐ R (JJ s t) (stdP R i))) := by
    intro u _
    rw [show monomial u (coeff u f) = coeff u f • monomial u (1 : R) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    obtain ⟨r, i, -, h⟩ := mono_mem s t u
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have := Submodule.sum_mem _ key
  rwa [← map_sum, ← f.as_sum] at this

def gS (n : ℕ) (j : Fin (2 * (n + 1) + 2)) : Sd :=
  if j.val < n + 1 then .xx j.val (n - j.val)
  else if j.val < 2 * n + 2 then .yy (j.val - (n + 1)) (2 * n + 1 - j.val)
  else if j.val = 2 * n + 2 then .zz n
  else .ww (n + 1)

theorem gS_deg (n : ℕ) (j : Fin (2 * (n + 1) + 2)) : (gS n j).deg = n + 1 := by
  have := j.isLt
  unfold gS; split_ifs <;> simp only [Sd.deg] <;> omega

theorem gS_inj (n : ℕ) : Function.Injective (gS n) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold gS at h
  split_ifs at h <;>
    (try simp at h) <;>
    omega

theorem gS_surj (n : ℕ) (i : Sd) (hi : i.deg = n + 1) : ∃ j, gS n j = i := by
  cases i with
  | xx a e =>
    simp only [Sd.deg] at hi
    refine ⟨⟨a, by omega⟩, ?_⟩
    simp only [gS]
    rw [if_pos (show a < n + 1 by omega)]
    congr 1; omega
  | yy b e =>
    simp only [Sd.deg] at hi
    refine ⟨⟨n + 1 + b, by omega⟩, ?_⟩
    simp only [gS]
    rw [if_neg (show ¬ (n + 1 + b < n + 1) by omega), if_pos (show n + 1 + b < 2 * n + 2 by omega)]
    congr 1 <;> omega
  | zz e =>
    simp only [Sd.deg] at hi
    refine ⟨⟨2 * n + 2, by omega⟩, ?_⟩
    simp only [gS]
    rw [if_neg (show ¬ (2 * n + 2 < n + 1) by omega), if_neg (show ¬ (2 * n + 2 < 2 * n + 2) by omega),
      if_pos trivial]
    congr 1; omega
  | ww e =>
    simp only [Sd.deg] at hi
    refine ⟨⟨2 * n + 3, by omega⟩, ?_⟩
    simp only [gS]
    rw [if_neg (show ¬ (2 * n + 3 < n + 1) by omega), if_neg (show ¬ (2 * n + 3 < 2 * n + 2) by omega),
      if_neg (show ¬ (2 * n + 3 = 2 * n + 2) by omega)]
    congr 1; omega

theorem slice_le (n : ℕ) : homSlice (JJ s t) (n + 1) ≤
    Submodule.span R (Set.range (fun j => Ideal.Quotient.mkₐ R (JJ s t) (stdP R (gS n j)))) := by
  rw [homSlice, Submodule.map_le_iff_le_comap]
  intro f hf
  rw [Submodule.mem_comap]
  rw [mem_homogeneousSubmodule] at hf
  have key : ∀ u ∈ f.support, Ideal.Quotient.mkₐ R (JJ s t) (monomial u (coeff u f)) ∈
      Submodule.span R (Set.range (fun j => Ideal.Quotient.mkₐ R (JJ s t) (stdP R (gS n j)))) := by
    intro u hu
    have h1 : Finsupp.weight 1 u = n + 1 := hf (mem_support_iff.mp hu)
    have h2 : u 0 + u 1 + u 2 + u 3 = n + 1 := by
      rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four]; simp
    rw [show monomial u (coeff u f) = coeff u f • monomial u (1 : R) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    obtain ⟨r, i, hi, h⟩ := mono_mem s t u
    obtain ⟨j, rfl⟩ := gS_surj n i (hi.trans h2)
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have := Submodule.sum_mem _ key
  rw [← map_sum, ← f.as_sum] at this
  exact this

theorem slice_eq (n : ℕ) :
    Submodule.span R (Set.range ((fun i => Ideal.Quotient.mkₐ R (JJ s t) (stdP R i)) ∘ gS n)) =
      homSlice (JJ s t) (n + 1) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.mem_map_of_mem ?_
    rw [mem_homogeneousSubmodule, ← gS_deg n j]
    exact stdP_homog R _
  · exact slice_le s t n


noncomputable def mon (a e : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 e

@[simp] theorem mon_eq (a e p q : ℕ) : mon a e = mon p q ↔ a = p ∧ e = q := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp [mon] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

noncomputable def phi1 : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![0, X 0, 0, X 1]
noncomputable def phi2 : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![X 0, 0, C s * X 1, X 1]
noncomputable def phi3 : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![0, 0, C t * X 1, X 1]
noncomputable def phi : MvPolynomial (Fin 4) R →ₐ[R]
    MvPolynomial (Fin 2) R × (MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) :=
  (phi1).prod ((phi2 s).prod (phi3 t))

theorem monXY (a e : ℕ) : (X 0 ^ a * X 1 ^ e : MvPolynomial (Fin 2) R) = monomial (mon a e) 1 := by
  simp [mon, X_pow_eq_monomial, monomial_mul]

theorem phi_xx (a e : ℕ) : phi s t (stdP R (.xx a e)) = (0, monomial (mon (a + 1) e) 1, 0) := by
  simp [phi, phi1, phi2, phi3, stdP, ← monXY]

theorem phi_yy (b e : ℕ) : phi s t (stdP R (.yy b e)) = (monomial (mon (b + 1) e) 1, 0, 0) := by
  simp [phi, phi1, phi2, phi3, stdP, ← monXY]

theorem phi_zz (e : ℕ) : phi s t (stdP R (.zz e)) =
    (0, monomial (mon 0 (e + 1)) s, monomial (mon 0 (e + 1)) t) := by
  have h1 : ∀ c : R, (monomial (mon 0 (e + 1)) c : MvPolynomial (Fin 2) R) = C c * X 1 * X 1 ^ e := by
    intro c
    symm
    rw [mul_assoc, ← pow_succ', ← one_mul (X 1 ^ (e + 1)), ← pow_zero (X 0), monXY, C_mul_monomial,
      mul_one]
  simp [phi, phi1, phi2, phi3, stdP, h1]

theorem phi_ww (e : ℕ) : phi s t (stdP R (.ww e)) =
    (monomial (mon 0 e) 1, monomial (mon 0 e) 1, monomial (mon 0 e) 1) := by
  simp [phi, phi1, phi2, phi3, stdP, ← monXY]

theorem phi_vanish (hst : s * (s - t) = 0) : ∀ f ∈ JJ s t, phi s t f = 0 := by
  have hC : (C s : MvPolynomial (Fin 2) R) * C s = C t * C s := by
    rw [← C_mul, ← C_mul]; congr 1; linear_combination hst
  have : JJ s t ≤ RingHom.ker (phi s t) := by
    rw [JJ, Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hg with rfl | rfl | rfl | rfl
    · simp [phi, phi1, phi2, phi3]
    · simp [phi, phi1, phi2, phi3]; ring
    · simp [phi, phi1, phi2, phi3]
    · simp [phi, phi1, phi2, phi3]
      refine ⟨?_, ?_⟩
      · linear_combination (X 1 ^ 2) * hC
      · ring
  exact fun f hf => this hf

theorem phi_li [IsDomain R] (ht : t ≠ 0) : LinearIndependent R (fun i => phi s t (stdP R i)) := by
  rw [linearIndependent_iff']
  intro S g hsum
  have E1 : ∀ m, ∑ i ∈ S, g i * coeff m (phi s t (stdP R i)).1 = 0 := by
    intro m
    have := congrArg (fun z => coeff m z.1) hsum
    simpa [Prod.fst_sum, coeff_sum] using this
  have E2 : ∀ m, ∑ i ∈ S, g i * coeff m (phi s t (stdP R i)).2.1 = 0 := by
    intro m
    have := congrArg (fun z => coeff m z.2.1) hsum
    simpa [Prod.fst_sum, Prod.snd_sum, coeff_sum] using this
  have E3 : ∀ m, ∑ i ∈ S, g i * coeff m (phi s t (stdP R i)).2.2 = 0 := by
    intro m
    have := congrArg (fun z => coeff m z.2.2) hsum
    simpa [Prod.fst_sum, Prod.snd_sum, coeff_sum] using this
  have hW : ∀ e, Sd.ww e ∈ S → g (Sd.ww e) = 0 := by
    intro e he
    have := E1 (mon 0 e)
    have hc : ∀ i, coeff (mon 0 e) (phi s t (stdP R i)).1 = if i = Sd.ww e then 1 else 0 := by
      intro i
      cases i <;> simp [phi_xx, phi_yy, phi_zz, phi_ww, coeff_monomial]
    simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', he, if_true] at this
    exact this
  intro i hi
  cases i with
  | xx a e =>
    have := E2 (mon (a + 1) e)
    have hc : ∀ i, coeff (mon (a + 1) e) (phi s t (stdP R i)).2.1 =
        if i = Sd.xx a e then 1 else 0 := by
      intro i
      cases i <;> simp [phi_xx, phi_yy, phi_zz, phi_ww, coeff_monomial]
    simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, if_true] at this
    exact this
  | yy b e =>
    have := E1 (mon (b + 1) e)
    have hc : ∀ i, coeff (mon (b + 1) e) (phi s t (stdP R i)).1 =
        if i = Sd.yy b e then 1 else 0 := by
      intro i
      cases i <;> simp [phi_xx, phi_yy, phi_zz, phi_ww, coeff_monomial]
    simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, if_true] at this
    exact this
  | ww e => exact hW e hi
  | zz e =>
    have := E3 (mon 0 (e + 1))
    have hc : ∀ i, coeff (mon 0 (e + 1)) (phi s t (stdP R i)).2.2 =
        (if i = Sd.zz e then t else 0) + (if i = Sd.ww (e + 1) then 1 else 0) := by
      intro i
      cases i <;> simp [phi_xx, phi_yy, phi_zz, phi_ww, coeff_monomial]
    simp only [hc, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hi, if_true] at this
    by_cases hw : Sd.ww (e + 1) ∈ S
    · rw [if_pos hw, hW _ hw, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right ht
    · rw [if_neg hw, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right ht

noncomputable def phiQ (hst : s * (s - t) = 0) : (MvPolynomial (Fin 4) R ⧸ JJ s t) →ₐ[R]
    MvPolynomial (Fin 2) R × (MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) :=
  Ideal.Quotient.liftₐ (JJ s t) (phi s t) (phi_vanish s t hst)

theorem phiQ_mk (hst : s * (s - t) = 0) (f : MvPolynomial (Fin 4) R) :
    phiQ s t hst (Ideal.Quotient.mkₐ R (JJ s t) f) = phi s t f := by
  rfl

theorem std_li [IsDomain R] (hst : s * (s - t) = 0) (ht : t ≠ 0) :
    LinearIndependent R (fun i => Ideal.Quotient.mkₐ R (JJ s t) (stdP R i)) := by
  have hc : (phiQ s t hst).toLinearMap ∘ (fun i => Ideal.Quotient.mkₐ R (JJ s t) (stdP R i)) =
      fun i => phi s t (stdP R i) := funext (fun i => phiQ_mk s t hst _)
  have h := phi_li s t ht
  rw [← hc] at h
  exact LinearIndependent.of_comp _ h

noncomputable def basisQ [IsDomain R] (hst : s * (s - t) = 0) (ht : t ≠ 0) :
    Module.Basis Sd R (MvPolynomial (Fin 4) R ⧸ JJ s t) :=
  Module.Basis.mk (std_li s t hst ht) (span_top s t)

theorem phiQ_inj [IsDomain R] (hst : s * (s - t) = 0) (ht : t ≠ 0) :
    Function.Injective (phiQ s t hst) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  set b := basisQ s t hst ht
  have h1 := Finsupp.apply_linearCombination R (phiQ s t hst).toLinearMap b (b.repr q)
  rw [b.linearCombination_repr] at h1
  have h2 : ((phiQ s t hst).toLinearMap ∘ b) = fun i => phi s t (stdP R i) := by
    funext i
    simp only [b, basisQ, Module.Basis.mk_apply, Function.comp_apply, AlgHom.toLinearMap_apply]
    exact phiQ_mk s t hst _
  rw [h2] at h1
  have h3 := (linearIndependent_iff.mp (phi_li s t ht)) (b.repr q) (by rw [← h1]; exact hq)
  rw [← b.linearCombination_repr q, h3, map_zero]

noncomputable def sliceBasis [IsDomain R] (hst : s * (s - t) = 0) (ht : t ≠ 0) (n : ℕ) :
    Module.Basis (Fin (2 * (n + 1) + 2)) R (homSlice (JJ s t) (n + 1)) :=
  (Module.Basis.span ((std_li s t hst ht).comp (gS n) (gS_inj n))).map
    (LinearEquiv.ofEq _ _ (slice_eq s t n))

end mach



theorem sub_theta_mem {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (ψ : MvPolynomial (Fin 4) R →ₐ[R] B) (σ : B →ₐ[R] MvPolynomial (Fin 4) R)
    (I : Ideal (MvPolynomial (Fin 4) R)) (h : ∀ i, X i - σ (ψ (X i)) ∈ I)
    (f : MvPolynomial (Fin 4) R) : f - σ (ψ f) ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add]
    convert I.add_mem hp hq using 1; ring
  | mul_X p n hp =>
    rw [map_mul, map_mul]
    convert I.add_mem (I.mul_mem_right (X n) hp) (I.mul_mem_left (σ (ψ p)) (h n)) using 1; ring

theorem ker_eq {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (ψ : MvPolynomial (Fin 4) R →ₐ[R] B) (σ : B →ₐ[R] MvPolynomial (Fin 4) R)
    (S : Set (MvPolynomial (Fin 4) R)) (h1 : ∀ x ∈ S, ψ x = 0)
    (h2 : ∀ i, X i - σ (ψ (X i)) ∈ Ideal.span S) : RingHom.ker ψ = Ideal.span S := by
  apply le_antisymm
  · intro f hf
    have := sub_theta_mem ψ σ _ h2 f
    rw [RingHom.mem_ker] at hf
    rwa [hf, map_zero, sub_zero] at this
  · rw [Ideal.span_le]; intro x hx; exact h1 x hx

theorem dim_quot {k B : Type} [Field k] [CommRing B] [Algebra k B]
    (ψ : MvPolynomial (Fin 4) k →ₐ[k] B) (hs : Function.Surjective ψ)
    (I : Ideal (MvPolynomial (Fin 4) k)) (hI : RingHom.ker ψ = I) :
    ringKrullDim (MvPolynomial (Fin 4) k ⧸ I) = ringKrullDim B := by
  subst hI
  exact ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hs).toRingEquiv

section fib
variable (k : Type) [Field k]

noncomputable def psi1 : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![0, X 0, 0, X 1]
noncomputable def sig1 : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 4) k := aeval ![X 1, X 3]
noncomputable def psi2 : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 0, 0, X 1, X 1]
noncomputable def sig2 : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 4) k := aeval ![X 0, X 3]
noncomputable def chi : MvPolynomial (Fin 4) k →ₐ[k] Polynomial k :=
  aeval ![0, 0, Polynomial.X, Polynomial.X]
noncomputable def sig3 : Polynomial k →ₐ[k] MvPolynomial (Fin 4) k := Polynomial.aeval (X 3)

theorem ker1 : RingHom.ker (psi1 k) = Ideal.span {X 0, X 2} := by
  apply ker_eq (psi1 k) (sig1 k)
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [psi1]
  · intro i
    fin_cases i <;> simp [psi1, sig1] <;> exact Ideal.subset_span (by simp)

theorem ker2 : RingHom.ker (psi2 k) = Ideal.span {X 1, X 2 - X 3} := by
  apply ker_eq (psi2 k) (sig2 k)
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [psi2]
  · intro i
    fin_cases i <;> simp [psi2, sig2] <;> exact Ideal.subset_span (by simp)

theorem ker3 : RingHom.ker (chi k) = Ideal.span {X 0, X 1, X 2 - X 3} := by
  apply ker_eq (chi k) (sig3 k)
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [chi]
  · intro i
    fin_cases i <;> simp [chi, sig3] <;> exact Ideal.subset_span (by simp)

theorem surj1 : Function.Surjective (psi1 k) := by
  have h : (psi1 k).comp (sig1 k) = AlgHom.id k _ := by
    ext i; fin_cases i <;> simp [psi1, sig1]
  intro b; exact ⟨sig1 k b, by simpa using AlgHom.congr_fun h b⟩

theorem surj2 : Function.Surjective (psi2 k) := by
  have h : (psi2 k).comp (sig2 k) = AlgHom.id k _ := by
    ext i; fin_cases i <;> simp [psi2, sig2]
  intro b; exact ⟨sig2 k b, by simpa using AlgHom.congr_fun h b⟩

theorem surj3 : Function.Surjective (chi k) := by
  have h : (chi k).comp (sig3 k) = AlgHom.id k _ := by
    ext; simp [chi, sig3]
  intro b; exact ⟨sig3 k b, by simpa using AlgHom.congr_fun h b⟩

theorem dimA : ringKrullDim (MvPolynomial (Fin 2) k) = 2 := by
  simp [ringKrullDim_eq_zero_of_field]

theorem dimP : ringKrullDim (Polynomial k) = 1 := by
  simp [ringKrullDim_eq_zero_of_field]

theorem dim1 : ringKrullDim (MvPolynomial (Fin 4) k ⧸
    (Ideal.span {X 0, X 2} : Ideal (MvPolynomial (Fin 4) k))) = 2 := by
  rw [dim_quot (psi1 k) (surj1 k) _ (ker1 k), dimA]

theorem dim2 : ringKrullDim (MvPolynomial (Fin 4) k ⧸
    (Ideal.span {X 1, X 2 - X 3} : Ideal (MvPolynomial (Fin 4) k))) = 2 := by
  rw [dim_quot (psi2 k) (surj2 k) _ (ker2 k), dimA]

theorem dim3 : ringKrullDim (MvPolynomial (Fin 4) k ⧸
    (Ideal.span {X 0, X 1, X 2 - X 3} : Ideal (MvPolynomial (Fin 4) k))) = 1 := by
  rw [dim_quot (chi k) (surj3 k) _ (ker3 k), dimP]

theorem prime1 : (Ideal.span {X 0, X 2} : Ideal (MvPolynomial (Fin 4) k)).IsPrime := by
  rw [← ker1]; exact RingHom.ker_isPrime _
theorem prime2 : (Ideal.span {X 1, X 2 - X 3} : Ideal (MvPolynomial (Fin 4) k)).IsPrime := by
  rw [← ker2]; exact RingHom.ker_isPrime _
theorem prime3 : (Ideal.span {X 0, X 1, X 2 - X 3} : Ideal (MvPolynomial (Fin 4) k)).IsPrime := by
  rw [← ker3]; exact RingHom.ker_isPrime _

theorem minprimes1 : ∀ p ∈ (familyIdeal₁ (1 : k)).minimalPrimes,
    ringKrullDim (MvPolynomial (Fin 4) k ⧸ p) = 2 := by
  intro p hp
  have hpr : p.IsPrime := hp.1.1
  have hIp : familyIdeal₁ (1 : k) ≤ p := hp.1.2
  have hmin : ∀ q : Ideal (MvPolynomial (Fin 4) k), q.IsPrime → familyIdeal₁ (1 : k) ≤ q →
      q ≤ p → p ≤ q := fun q hq hIq hqp => hp.2 ⟨hq, hIq⟩ hqp
  have e1 : X 0 * X 1 ∈ p := hIp (Ideal.subset_span (by simp))
  have e2 : X 0 * (X 2 - X 3) ∈ p := by
    have := hIp (Ideal.subset_span (show X 0 * X 2 - C 1 * (X 0 * X 3) ∈ _ by simp))
    convert this using 1; simp; ring
  have e3 : X 1 * X 2 ∈ p := hIp (Ideal.subset_span (by simp))
  have e4 : X 2 * (X 2 - X 3) ∈ p := by
    have := hIp (Ideal.subset_span (show X 2 ^ 2 - C 1 * (X 2 * X 3) ∈ _ by simp))
    convert this using 1; simp; ring
  have hI1 : familyIdeal₁ (1 : k) ≤ Ideal.span {X 0, X 2} := by
    rw [← ker1, familyIdeal₁, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [psi1]
  have hI2 : familyIdeal₁ (1 : k) ≤ Ideal.span {X 1, X 2 - X 3} := by
    rw [← ker2, familyIdeal₁, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [psi2] <;> ring
  have pair : ∀ a b : MvPolynomial (Fin 4) k, a ∈ p → b ∈ p → Ideal.span {a, b} ≤ p := by
    intro a b ha hb
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcase : Ideal.span {X 0, X 2} ≤ p ∨ Ideal.span {X 1, X 2 - X 3} ≤ p := by
    by_cases h0 : X 0 ∈ p
    · by_cases h2 : X 2 ∈ p
      · exact Or.inl (pair _ _ h0 h2)
      · exact Or.inr (pair _ _ ((hpr.mem_or_mem e3).resolve_right h2)
          ((hpr.mem_or_mem e4).resolve_left h2))
    · exact Or.inr (pair _ _ ((hpr.mem_or_mem e1).resolve_left h0)
          ((hpr.mem_or_mem e2).resolve_left h0))
  rcases hcase with h | h
  · have : p = Ideal.span {X 0, X 2} := le_antisymm (hmin _ (prime1 k) hI1 h) h
    rw [this]; exact dim1 k
  · have : p = Ideal.span {X 1, X 2 - X 3} := le_antisymm (hmin _ (prime2 k) hI2 h) h
    rw [this]; exact dim2 k

theorem minprimes2 : ∃ p₁ ∈ (familyIdeal₂ (1 : k)).minimalPrimes,
    ∃ p₂ ∈ (familyIdeal₂ (1 : k)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₁) = 2 ∧
      ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₂) = 1 := by
  have hI1 : familyIdeal₂ (1 : k) ≤ Ideal.span {X 0, X 2} := by
    rw [← ker1, familyIdeal₂, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [psi1]
  have hI3 : familyIdeal₂ (1 : k) ≤ Ideal.span {X 0, X 1, X 2 - X 3} := by
    rw [← ker3, familyIdeal₂, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [chi] <;> ring
  have g1 : ∀ q : Ideal (MvPolynomial (Fin 4) k), familyIdeal₂ (1 : k) ≤ q → X 0 * X 1 ∈ q :=
    fun q h => h (Ideal.subset_span (by simp))
  have g2 : ∀ q : Ideal (MvPolynomial (Fin 4) k), familyIdeal₂ (1 : k) ≤ q → X 0 * X 2 ∈ q :=
    fun q h => h (Ideal.subset_span (by simp))
  have g3 : ∀ q : Ideal (MvPolynomial (Fin 4) k), familyIdeal₂ (1 : k) ≤ q → X 1 * X 2 ∈ q :=
    fun q h => h (Ideal.subset_span (by simp))
  have g4 : ∀ q : Ideal (MvPolynomial (Fin 4) k), familyIdeal₂ (1 : k) ≤ q →
      X 2 * (X 2 - X 3) ∈ q := by
    intro q h
    have := h (Ideal.subset_span (show X 2 ^ 2 - C 1 * (X 2 * X 3) ∈ _ by simp))
    convert this using 1; simp; ring
  have hX1 : X 1 ∉ (Ideal.span {X 0, X 2} : Ideal (MvPolynomial (Fin 4) k)) := by
    rw [← ker1, RingHom.mem_ker]; simp [psi1]
  have hX2 : X 2 ∉ (Ideal.span {X 0, X 1, X 2 - X 3} : Ideal (MvPolynomial (Fin 4) k)) := by
    rw [← ker3, RingHom.mem_ker]; simp [chi]
  refine ⟨Ideal.span {X 0, X 2}, ⟨⟨prime1 k, hI1⟩, ?_⟩, Ideal.span {X 0, X 1, X 2 - X 3},
    ⟨⟨prime3 k, hI3⟩, ?_⟩, dim1 k, dim3 k⟩
  · rintro q ⟨hq, hIq⟩ hqP
    have hy : X 1 ∉ q := fun h => hX1 (hqP h)
    have h0 : X 0 ∈ q := (hq.mem_or_mem (g1 q hIq)).resolve_right hy
    have h2 : X 2 ∈ q := (hq.mem_or_mem (g3 q hIq)).resolve_left hy
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  · rintro q ⟨hq, hIq⟩ hqP
    have hz : X 2 ∉ q := fun h => hX2 (hqP h)
    have h0 : X 0 ∈ q := (hq.mem_or_mem (g2 q hIq)).resolve_right hz
    have h1 : X 1 ∈ q := (hq.mem_or_mem (g3 q hIq)).resolve_right hz
    have h23 : X 2 - X 3 ∈ q := (hq.mem_or_mem (g4 q hIq)).resolve_left hz
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

theorem nonred0 : ¬ IsReduced (MvPolynomial (Fin 4) k ⧸ familyIdeal₁ (0 : k)) := by
  intro hR
  have hnil : IsNilpotent (Ideal.Quotient.mk (familyIdeal₁ (0 : k)) (X 2)) :=
    ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)⟩
  have h0 := hR.eq_zero _ hnil
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  let ψ : MvPolynomial (Fin 4) k →ₐ[k] DualNumber k := aeval ![0, 0, DualNumber.eps, 0]
  have hle : familyIdeal₁ (0 : k) ≤ RingHom.ker ψ := by
    rw [familyIdeal₁, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [ψ, pow_two, DualNumber.eps_mul_eps]
  have h1 := hle h0
  rw [RingHom.mem_ker] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp [ψ, DualNumber.snd_eps] at h2

theorem red1 : IsReduced (MvPolynomial (Fin 4) k ⧸ familyIdeal₁ (1 : k)) := by
  have hst : (1 : k) * (1 - 1) = 0 := by simp
  exact isReduced_of_injective (phiQ (1 : k) 1 hst) (phiQ_inj 1 1 hst one_ne_zero)

end fib

theorem fam1 {R : Type} [CommRing R] (t : R) : familyIdeal₁ t = JJ t t := rfl
theorem fam2 {R : Type} [CommRing R] (t : R) : familyIdeal₂ t = JJ 0 t := by
  simp [familyIdeal₂, JJ]

end OMA.P_mo_408182

theorem OMA.solution : type_of% @OMA.S_mo_408182.main := by
  refine ⟨fun R A _ _ _ _ _ _ _ _ => OMA.P_mo_408182.part1 R A, ?_⟩
  intro k _
  have hst1 : (Polynomial.X : Polynomial k) * (Polynomial.X - Polynomial.X) = 0 := by simp
  have hst2 : (0 : Polynomial k) * (0 - Polynomial.X) = 0 := by simp
  have hX : (Polynomial.X : Polynomial k) ≠ 0 := Polynomial.X_ne_zero
  refine ⟨?_, ?_, ?_, ?_, OMA.P_mo_408182.nonred0 k, OMA.P_mo_408182.red1 k,
    OMA.P_mo_408182.minprimes1 k, OMA.P_mo_408182.minprimes2 k⟩
  · rw [OMA.P_mo_408182.fam1]
    have := Module.Free.of_basis (OMA.P_mo_408182.basisQ _ _ hst1 hX)
    infer_instance
  · rw [OMA.P_mo_408182.fam2]
    have := Module.Free.of_basis (OMA.P_mo_408182.basisQ _ _ hst2 hX)
    infer_instance
  · intro d hd
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [OMA.P_mo_408182.fam1, OMA.P_mo_408182.fam2]
    exact ⟨⟨(OMA.P_mo_408182.sliceBasis _ _ hst1 hX n).equivFun⟩,
      ⟨(OMA.P_mo_408182.sliceBasis _ _ hst2 hX n).equivFun⟩⟩
  · simp [familyIdeal₁, familyIdeal₂]
