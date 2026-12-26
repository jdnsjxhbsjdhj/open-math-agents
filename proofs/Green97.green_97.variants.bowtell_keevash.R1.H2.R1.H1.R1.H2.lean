import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Probabilistic existence of a quasirandom outer reserve with bounded fractional perfect matchings
under bounded deletions for the Bowtell-Keevash toroidal n-queens reduction.
-/

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H2

open Finset
open scoped BigOperators

/- === Section 1: Finite Product Probability and Hoeffding Inequality === -/

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_bound hu (by norm_num : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
    pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at h
  have hnum : ((2 + 1 : ℕ) : ℝ) / (((1 + 1) * (1 * 1) : ℕ) * (2 : ℝ)) = 3 / 4 := by norm_num
  have hdiv : u / ((1 * 1 : ℕ) : ℝ) = u := by norm_num
  rw [hdiv, hnum, sq_abs] at h
  have hle := le_abs_self (Real.exp u - (1 + u))
  nlinarith [sq_nonneg u]

private def prodWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then p i else 1 - p i

private lemma prodWeight_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : ι → Bool) : 0 ≤ prodWeight p ω := by
  apply Finset.prod_nonneg
  intro i _
  cases ω i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hp i).2]
  · simp only [↓reduceIte]; exact (hp i).1

private lemma sum_prodWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ ω : ι → Bool, prodWeight p ω = 1 := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => if b then p i else 1 - p i)
  unfold prodWeight
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  simp

private lemma sum_prodWeight_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (A : Finset ι) (f g : (ι → Bool) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ i ∈ A, ω₁ i = ω₂ i) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ i ∉ A, ω₁ i = ω₂ i) → g ω₁ = g ω₂) :
    ∑ ω : ι → Bool, prodWeight p ω * (f ω * g ω) =
      (∑ ω : ι → Bool, prodWeight p ω * f ω) * (∑ ω : ι → Bool, prodWeight p ω * g ω) := by
  let e : (ι → Bool) ≃ ({i : ι // i ∈ A} → Bool) × ({i : ι // i ∉ A} → Bool) :=
    { toFun := fun ω => (fun x => ω x.1, fun x => ω x.1)
      invFun := fun q i => if h : i ∈ A then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩
      left_inv := fun ω => by ext i; by_cases h : i ∈ A <;> simp [h]
      right_inv := fun ⟨a, b⟩ => by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [hi] }
  let wA (a : {i : ι // i ∈ A} → Bool) : ℝ :=
    ∏ x : {i : ι // i ∈ A}, if a x then p x.1 else 1 - p x.1
  let wB (b : {i : ι // i ∉ A} → Bool) : ℝ :=
    ∏ x : {i : ι // i ∉ A}, if b x then p x.1 else 1 - p x.1
  have hwA : ∑ a, wA a = 1 := sum_prodWeight (fun x : {i : ι // i ∈ A} => p x.1)
  have hwB : ∑ b, wB b = 1 := sum_prodWeight (fun x : {i : ι // i ∉ A} => p x.1)
  have hw_split : ∀ (a : {i : ι // i ∈ A} → Bool) (b : {i : ι // i ∉ A} → Bool),
      prodWeight p (e.symm (a, b)) = wA a * wB b := by
    intro a b
    unfold prodWeight wA wB
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
    congr 1
    · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i : ι // i ∈ A}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_filter.mp hi).2])
    · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i : ι // i ∉ A}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_filter.mp hi).2])
  have hf_eq : ∀ a b, f (e.symm (a, b)) = f (e.symm (a, fun _ => false)) := fun a b =>
    hf _ _ (fun i hi => by simp [e, hi])
  have hg_eq : ∀ a b, g (e.symm (a, b)) = g (e.symm (fun _ => false, b)) := fun a b =>
    hg _ _ (fun i hi => by simp [e, hi])
  have hmain : ∀ (F G : (ι → Bool) → ℝ)
      (hF : ∀ a b, F (e.symm (a, b)) = F (e.symm (a, fun _ => false)))
      (hG : ∀ a b, G (e.symm (a, b)) = G (e.symm (fun _ => false, b))),
      ∑ ω : ι → Bool, prodWeight p ω * (F ω * G ω) =
        (∑ a, wA a * F (e.symm (a, fun _ => false))) *
        (∑ b, wB b * G (e.symm (fun _ => false, b))) := by
    intro F G hF hG
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hw_split, hF, hG]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  have h1 := hmain f g hf_eq hg_eq
  have h2 := hmain f (fun _ => 1) hf_eq (fun _ _ => rfl)
  have h3 := hmain (fun _ => 1) g (fun _ _ => rfl) hg_eq
  simp only [mul_one, one_mul, hwA, hwB] at h2 h3
  rw [h1, h2, h3]

private lemma sum_prodWeight_prod_indep {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (p : ι → ℝ) (s : Finset α) (S : α → Finset ι) (f : α → (ι → Bool) → ℝ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (S a) (S b))
    (hdep : ∀ a ∈ s, ∀ ω₁ ω₂, (∀ i ∈ S a, ω₁ i = ω₂ i) → f a ω₁ = f a ω₂) :
    ∑ ω : ι → Bool, prodWeight p ω * ∏ a ∈ s, f a ω =
      ∏ a ∈ s, ∑ ω : ι → Bool, prodWeight p ω * f a ω := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, mul_one, sum_prodWeight]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have h1 : ∀ ω₁ ω₂, (∀ i ∈ S a, ω₁ i = ω₂ i) → f a ω₁ = f a ω₂ :=
      hdep a (Finset.mem_insert_self a s)
    have h2 : ∀ ω₁ ω₂, (∀ i ∉ S a, ω₁ i = ω₂ i) →
        (∏ b ∈ s, f b ω₁) = (∏ b ∈ s, f b ω₂) := by
      intro ω₁ ω₂ hω
      apply Finset.prod_congr rfl
      intro b hb
      apply hdep b (Finset.mem_insert_of_mem hb)
      intro i hi
      apply hω i
      intro hiA
      exact Finset.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (by rintro rfl; exact ha hb))
        hiA hi
    rw [sum_prodWeight_split p (S a) (f a) (fun ω => ∏ b ∈ s, f b ω) h1 h2]
    congr 1
    exact ih
      (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
      (fun x hx => hdep x (Finset.mem_insert_of_mem hx))

private lemma sum_prodWeight_indicator_tuple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (T : Finset ι) (val : ι → Bool) :
    ∑ ω : ι → Bool, prodWeight p ω * (if ∀ i ∈ T, ω i = val i then (1 : ℝ) else 0) =
      ∏ i ∈ T, (if val i then p i else 1 - p i) := by
  have hind : ∀ ω : ι → Bool,
      (if ∀ i ∈ T, ω i = val i then (1 : ℝ) else 0) =
        ∏ i ∈ T, (if ω i = val i then (1 : ℝ) else 0) := by
    intro ω
    by_cases h : ∀ i ∈ T, ω i = val i
    · rw [if_pos h, Finset.prod_eq_one (fun i hi => by rw [if_pos (h i hi)])]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨i, hi, hne⟩
      exact (Finset.prod_eq_zero hi (by rw [if_neg hne])).symm
  simp_rw [hind]
  rw [sum_prodWeight_prod_indep p T (fun i => {i}) (fun i ω => if ω i = val i then 1 else 0)
    (fun a _ b _ hab => Finset.disjoint_singleton.mpr hab)
    (fun a _ ω₁ ω₂ h => by rw [h a (Finset.mem_singleton_self a)])]
  apply Finset.prod_congr rfl
  intro i _
  let e : (ι → Bool) ≃ Bool × ({j : ι // j ≠ i} → Bool) :=
    { toFun := fun ω => (ω i, fun x => ω x.1)
      invFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
      left_inv := fun ω => by ext j; by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨b, r⟩ => by
        ext
        · simp
        · rename_i x; simp [x.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hw : ∀ (b : Bool) (r : {j : ι // j ≠ i} → Bool),
      prodWeight p (e.symm (b, r)) =
        (if b then p i else 1 - p i) * ∏ x : {j : ι // j ≠ i}, if r x then p x.1 else 1 - p x.1 := by
    intro b r
    unfold prodWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : ι // j ≠ i}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by simp [e, (Finset.mem_erase.mp hj).1])
  simp_rw [hw]
  have hsimp : ∀ b : Bool, ∀ r : {j : ι // j ≠ i} → Bool, e.symm (b, r) i = b := fun b r => by simp [e]
  simp_rw [hsimp]
  have hsum_r : ∑ r : {j : ι // j ≠ i} → Bool,
      ∏ x : {j : ι // j ≠ i}, (if r x then p x.1 else 1 - p x.1) = 1 :=
    sum_prodWeight (fun x : {j : ι // j ≠ i} => p x.1)
  have hfactor : ∀ b : Bool,
      ∑ r : {j : ι // j ≠ i} → Bool,
        ((if b then p i else 1 - p i) *
          ∏ x : {j : ι // j ≠ i}, (if r x then p x.1 else 1 - p x.1)) *
        (if b = val i then (1 : ℝ) else 0) =
      (if b then p i else 1 - p i) * (if b = val i then (1 : ℝ) else 0) := by
    intro b
    calc ∑ r : {j : ι // j ≠ i} → Bool,
          ((if b then p i else 1 - p i) *
            ∏ x : {j : ι // j ≠ i}, (if r x then p x.1 else 1 - p x.1)) *
          (if b = val i then (1 : ℝ) else 0)
        = (if b then p i else 1 - p i) * (if b = val i then (1 : ℝ) else 0) *
          ∑ r : {j : ι // j ≠ i} → Bool,
            ∏ x : {j : ι // j ≠ i}, (if r x then p x.1 else 1 - p x.1) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      _ = (if b then p i else 1 - p i) * (if b = val i then (1 : ℝ) else 0) := by
          rw [hsum_r, mul_one]
  simp_rw [hfactor, Fintype.sum_bool]
  cases val i <;> simp

private lemma mgf_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (g : (ι → Bool) → ℝ)
    (hg : ∀ ω, g ω = 0 ∨ g ω = 1) {t : ℝ} (ht : |t| ≤ 1) :
    ∑ ω, prodWeight p ω * Real.exp (t * (g ω - ∑ ω', prodWeight p ω' * g ω')) ≤ Real.exp (t ^ 2) := by
  set μ : ℝ := ∑ ω', prodWeight p ω' * g ω' with hμ_def
  have hsum1 : ∑ ω, prodWeight p ω = 1 := sum_prodWeight p
  have hg_bounds : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := by
    intro ω; rcases hg ω with h | h <;> rw [h] <;> norm_num
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun ω _ => mul_nonneg (prodWeight_nonneg hp ω) (hg_bounds ω).1)
  have hμ1 : μ ≤ 1 := by
    calc μ ≤ ∑ ω, prodWeight p ω * 1 := by
          apply Finset.sum_le_sum; intro ω _
          exact mul_le_mul_of_nonneg_left (hg_bounds ω).2 (prodWeight_nonneg hp ω)
      _ = 1 := by simp only [mul_one, hsum1]
  have hstep : ∀ ω, Real.exp (t * (g ω - μ)) ≤ 1 + t * (g ω - μ) + t ^ 2 := by
    intro ω
    have hdiff : |g ω - μ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hg_bounds ω).1, (hg_bounds ω).2]
    have htu : |t * (g ω - μ)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (g ω - μ)]
    have hexp := exp_le_one_add_add_sq htu
    have hsq : (t * (g ω - μ)) ^ 2 ≤ t ^ 2 := by
      have h1 : (g ω - μ) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (g ω - μ)]
      calc (t * (g ω - μ)) ^ 2 = t ^ 2 * (g ω - μ) ^ 2 := by ring
        _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
        _ = t ^ 2 := mul_one _
    linarith
  have hbound : ∑ ω, prodWeight p ω * Real.exp (t * (g ω - μ)) ≤ 1 + t ^ 2 := by
    calc ∑ ω, prodWeight p ω * Real.exp (t * (g ω - μ))
        ≤ ∑ ω, prodWeight p ω * (1 + t * (g ω - μ) + t ^ 2) := by
          apply Finset.sum_le_sum; intro ω _
          exact mul_le_mul_of_nonneg_left (hstep ω) (prodWeight_nonneg hp ω)
      _ = ∑ ω, ((1 + t ^ 2 - t * μ) * prodWeight p ω + t * (prodWeight p ω * g ω)) := by
          apply Finset.sum_congr rfl; intro ω _; ring
      _ = (1 + t ^ 2 - t * μ) * (∑ ω, prodWeight p ω) + t * (∑ ω, prodWeight p ω * g ω) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 + t ^ 2 := by rw [hsum1, ← hμ_def]; ring
  exact le_trans hbound (by linarith [Real.add_one_le_exp (t ^ 2)])

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma hoeffding_two_sided {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : Finset α) (S : α → Finset ι) (g : α → (ι → Bool) → ℝ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (S a) (S b))
    (hdep : ∀ a ∈ s, ∀ ω₁ ω₂, (∀ i ∈ S a, ω₁ i = ω₂ i) → g a ω₁ = g a ω₂)
    (h01 : ∀ a ∈ s, ∀ ω, g a ω = 0 ∨ g a ω = 1)
    {M lam : ℝ} (hM : 0 < M) (hcard : (s.card : ℝ) ≤ M) (hlam0 : 0 < lam) (hlamM : lam ≤ 2 * M) :
    let μ := fun a => ∑ ω, prodWeight p ω * g a ω
    ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ |∑ a ∈ s, (g a ω - μ a)|), prodWeight p ω ≤
      2 * Real.exp (-(lam ^ 2) / (4 * M)) := by
  intro μ
  set t := lam / (2 * M)
  have ht0 : 0 < t := div_pos hlam0 (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr hlamM
  have hone_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω ≤
        Real.exp (-(lam ^ 2) / (4 * M)) := by
    intro sgn hsgn
    have hst : |sgn * t| ≤ 1 := by
      rw [abs_mul]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos ht0, ht1]
    have hmarkov : Real.exp (t * lam) *
        ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω ≤
        ∑ ω : ι → Bool, prodWeight p ω * Real.exp (sgn * t * ∑ a ∈ s, (g a ω - μ a)) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)),
            Real.exp (t * lam) * prodWeight p ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)),
            prodWeight p ω * Real.exp (sgn * t * ∑ a ∈ s, (g a ω - μ a)) := by
            apply Finset.sum_le_sum; intro ω hω
            have hω' := (Finset.mem_filter.mp hω).2
            rw [mul_comm (Real.exp (t * lam))]
            apply mul_le_mul_of_nonneg_left _ (prodWeight_nonneg hp ω)
            apply Real.exp_le_exp.mpr
            have hmul : t * lam ≤ t * (sgn * ∑ a ∈ s, (g a ω - μ a)) :=
              mul_le_mul_of_nonneg_left hω' ht0.le
            linarith [show t * (sgn * ∑ a ∈ s, (g a ω - μ a)) = sgn * t * ∑ a ∈ s, (g a ω - μ a) by ring]
        _ ≤ ∑ ω : ι → Bool, prodWeight p ω * Real.exp (sgn * t * ∑ a ∈ s, (g a ω - μ a)) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro ω; exact mul_nonneg (prodWeight_nonneg hp ω) (Real.exp_pos _).le
    have hprod_exp : ∀ ω : ι → Bool,
        Real.exp (sgn * t * ∑ a ∈ s, (g a ω - μ a)) =
          ∏ a ∈ s, Real.exp ((sgn * t) * (g a ω - μ a)) := by
      intro ω
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod_exp] at hmarkov
    rw [sum_prodWeight_prod_indep p s S (fun a ω => Real.exp ((sgn * t) * (g a ω - μ a))) hdisj
      (fun a ha ω₁ ω₂ h => by rw [hdep a ha ω₁ ω₂ h])] at hmarkov
    have hprod_le : ∏ a ∈ s, ∑ ω, prodWeight p ω * Real.exp ((sgn * t) * (g a ω - μ a)) ≤
        Real.exp (M * t ^ 2) := by
      calc ∏ a ∈ s, ∑ ω, prodWeight p ω * Real.exp ((sgn * t) * (g a ω - μ a))
          ≤ ∏ _a ∈ s, Real.exp ((sgn * t) ^ 2) := by
            apply Finset.prod_le_prod
            · intro a _
              exact Finset.sum_nonneg (fun ω _ => mul_nonneg (prodWeight_nonneg hp ω) (Real.exp_pos _).le)
            · intro a ha
              exact mgf_bernoulli hp (g a) (h01 a ha) hst
        _ = Real.exp ((s.card : ℝ) * (sgn * t) ^ 2) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ Real.exp (M * t ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hsgn2 : (sgn * t) ^ 2 = t ^ 2 := by
              rcases hsgn with rfl | rfl <;> ring
            rw [hsgn2]
            exact mul_le_mul_of_nonneg_right hcard (sq_nonneg t)
    have hfinal := le_trans hmarkov hprod_le
    have hexp_pos : 0 < Real.exp (t * lam) := Real.exp_pos _
    calc ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω
        ≤ Real.exp (M * t ^ 2) / Real.exp (t * lam) := (le_div_iff₀' hexp_pos).mpr hfinal
      _ = Real.exp (M * t ^ 2 - t * lam) := (Real.exp_sub _ _).symm
      _ = Real.exp (-(lam ^ 2) / (4 * M)) := by
          congr 1; simp only [t]; field_simp [hM.ne']; ring
  have hsub : Finset.univ.filter (fun ω => lam ≤ |∑ a ∈ s, (g a ω - μ a)|) ⊆
      Finset.univ.filter (fun ω => lam ≤ 1 * ∑ a ∈ s, (g a ω - μ a)) ∪
      Finset.univ.filter (fun ω => lam ≤ (-1) * ∑ a ∈ s, (g a ω - μ a)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · left; linarith
    · right; linarith
  calc ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ |∑ a ∈ s, (g a ω - μ a)|), prodWeight p ω
      ≤ ∑ ω ∈ (Finset.univ.filter (fun ω => lam ≤ 1 * ∑ a ∈ s, (g a ω - μ a)) ∪
          Finset.univ.filter (fun ω => lam ≤ (-1) * ∑ a ∈ s, (g a ω - μ a))), prodWeight p ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => prodWeight_nonneg hp ω)
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ 1 * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ (-1) * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω) :=
        sum_union_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
    _ ≤ Real.exp (-(lam ^ 2) / (4 * M)) + Real.exp (-(lam ^ 2) / (4 * M)) :=
        add_le_add (hone_side 1 (Or.inl rfl)) (hone_side (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-(lam ^ 2) / (4 * M)) := by ring

/- === Section 2: Greedy 5-Coloring and Toroidal 4-Partite Geometry -/

private lemma greedy_five_coloring {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u)
    (hdeg : ∀ v ∈ V, (V.filter fun w => w ≠ v ∧ adj v w).card ≤ 4) :
    ∃ col : α → Fin 5, ∀ u ∈ V, ∀ v ∈ V, u ≠ v → adj u v → col u ≠ col v := by
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    have hdeg_s : ∀ v ∈ s, (s.filter fun w => w ≠ v ∧ adj v w).card ≤ 4 := by
      intro v hv
      calc (s.filter fun w => w ≠ v ∧ adj v w).card
          ≤ ((insert a s).filter fun w => w ≠ v ∧ adj v w).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))
        _ ≤ 4 := hdeg v (Finset.mem_insert_of_mem hv)
    rcases ih hdeg_s with ⟨col, hcol⟩
    let nbrs := s.filter fun w => w ≠ a ∧ adj a w
    have hnbrs_card : nbrs.card ≤ 4 := by
      calc nbrs.card
          ≤ ((insert a s).filter fun w => w ≠ a ∧ adj a w).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))
        _ ≤ 4 := hdeg a (Finset.mem_insert_self a s)
    have hused : (nbrs.image col).card < (Finset.univ : Finset (Fin 5)).card := by
      have h1 : (nbrs.image col).card ≤ nbrs.card := Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hused with ⟨c, _, hc⟩
    refine ⟨fun x => if x = a then c else col x, ?_⟩
    intro u hu v hv huv hadj
    rcases Finset.mem_insert.mp hu with rfl | hus <;>
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact absurd rfl huv
    · simp only [↓reduceIte, if_neg huv.symm]
      intro hEq
      apply hc
      rw [hEq]
      exact Finset.mem_image_of_mem col (Finset.mem_filter.mpr ⟨hvs, huv.symm, hadj⟩)
    · simp only [if_neg huv, ↓reduceIte]
      intro hEq
      apply hc
      rw [← hEq]
      exact Finset.mem_image_of_mem col (Finset.mem_filter.mpr ⟨hus, huv, hsym u v hadj⟩)
    · have hua : u ≠ a := fun h => ha (h ▸ hus)
      have hva : v ≠ a := fun h => ha (h ▸ hvs)
      simp only [if_neg hua, if_neg hva]
      exact hcol u hus v hvs huv hadj

private def pi (n : ℕ) (i : Fin 4) (p : ZMod n × ZMod n) : ZMod n :=
  match i with
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2
  | ⟨2, _⟩ => p.2 - p.1
  | ⟨3, _⟩ => p.2 + p.1

private lemma two_mul_inv2_eq_one {n : ℕ} (hn : Odd n) :
    (2 : ZMod n) * ((n / 2 + 1 : ℕ) : ZMod n) = 1 := by
  rcases hn with ⟨m, rfl⟩
  have h1 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
  rw [h1]
  have hcast : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
      (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := by
    push_cast; ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private def pairEquiv {n : ℕ} (hn : Odd n) (i j : Fin 4) (hij : i ≠ j) :
    (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) :=
  let inv2 : ZMod n := ((n / 2 + 1 : ℕ) : ZMod n)
  { toFun := fun p => (pi n i p, pi n j p)
    invFun := fun q =>
      match i, j with
      | ⟨0, _⟩, ⟨1, _⟩ => (q.1, q.2)
      | ⟨1, _⟩, ⟨0, _⟩ => (q.2, q.1)
      | ⟨0, _⟩, ⟨2, _⟩ => (q.1, q.1 + q.2)
      | ⟨2, _⟩, ⟨0, _⟩ => (q.2, q.2 + q.1)
      | ⟨0, _⟩, ⟨3, _⟩ => (q.1, q.2 - q.1)
      | ⟨3, _⟩, ⟨0, _⟩ => (q.2, q.1 - q.2)
      | ⟨1, _⟩, ⟨2, _⟩ => (q.1 - q.2, q.1)
      | ⟨2, _⟩, ⟨1, _⟩ => (q.2 - q.1, q.2)
      | ⟨1, _⟩, ⟨3, _⟩ => (q.2 - q.1, q.1)
      | ⟨3, _⟩, ⟨1, _⟩ => (q.1 - q.2, q.2)
      | ⟨2, _⟩, ⟨3, _⟩ => (inv2 * (q.2 - q.1), inv2 * (q.2 + q.1))
      | ⟨3, _⟩, ⟨2, _⟩ => (inv2 * (q.1 - q.2), inv2 * (q.1 + q.2))
      | _, _ => (0, 0)
    left_inv := fun ⟨r, c⟩ => by
      have h2 : (2 : ZMod n) * inv2 = 1 := two_mul_inv2_eq_one hn
      fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      all_goals (apply Prod.ext <;> simp only [pi] <;> ring_nf <;>
        try rw [mul_right_comm, mul_comm inv2, h2, one_mul])
    right_inv := fun ⟨x, y⟩ => by
      have h2 : (2 : ZMod n) * inv2 = 1 := two_mul_inv2_eq_one hn
      fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      all_goals (apply Prod.ext <;> simp only [pi] <;> ring_nf <;>
        try rw [mul_right_comm, mul_comm inv2, h2, one_mul]) }

private lemma pi_pairEquiv_symm_fst {n : ℕ} (hn : Odd n) (i j : Fin 4) (hij : i ≠ j)
    (x y : ZMod n) : pi n i ((pairEquiv hn i j hij).symm (x, y)) = x := by
  have h := (pairEquiv hn i j hij).apply_symm_apply (x, y)
  exact congrArg Prod.fst h

private lemma pi_pairEquiv_symm_snd {n : ℕ} (hn : Odd n) (i j : Fin 4) (hij : i ≠ j)
    (x y : ZMod n) : pi n j ((pairEquiv hn i j hij).symm (x, y)) = y := by
  have h := (pairEquiv hn i j hij).apply_symm_apply (x, y)
  exact congrArg Prod.snd h

private lemma eq_of_pi_eq {n : ℕ} (hn : Odd n) {i j : Fin 4} (hij : i ≠ j)
    {p q : ZMod n × ZMod n} (hi : pi n i p = pi n i q) (hj : pi n j p = pi n j q) :
    p = q := by
  apply (pairEquiv hn i j hij).injective
  exact Prod.ext hi hj

private def projEquiv {n : ℕ} (hn : Odd n) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k)
    (v : ZMod n) : ZMod n ≃ ZMod n where
  toFun x := pi n k ((pairEquiv hn i j hij).symm (v, x))
  invFun y := pi n j ((pairEquiv hn i k hik).symm (v, y))
  left_inv x := by
    dsimp only
    set p := (pairEquiv hn i j hij).symm (v, x)
    have h1 : (pairEquiv hn i k hik).symm (v, pi n k p) = p := by
      apply (pairEquiv hn i k hik).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (pi_pairEquiv_symm_fst hn i j hij v x).symm rfl
    rw [h1]
    exact pi_pairEquiv_symm_snd hn i j hij v x
  right_inv y := by
    dsimp only
    set p := (pairEquiv hn i k hik).symm (v, y)
    have h1 : (pairEquiv hn i j hij).symm (v, pi n j p) = p := by
      apply (pairEquiv hn i j hij).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (pi_pairEquiv_symm_fst hn i k hik v y).symm rfl
    rw [h1]
    exact pi_pairEquiv_symm_snd hn i k hik v y

private lemma projEquiv_ne_of_ne {n : ℕ} (hn : Odd n) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {u u' : ZMod n} (hu : u ≠ u') (x : ZMod n) :
    projEquiv hn i j k hij hik u x ≠ projEquiv hn i j k hij hik u' x := by
  intro hEq
  set p := (pairEquiv hn i j hij).symm (u, x) with hp_def
  set p' := (pairEquiv hn i j hij).symm (u', x) with hp'_def
  have hpj : pi n j p = pi n j p' := by
    rw [pi_pairEquiv_symm_snd, pi_pairEquiv_symm_snd]
  have hpp' : p = p' := eq_of_pi_eq hn hjk hpj hEq
  have huEq : u = u' := by
    rw [← pi_pairEquiv_symm_fst hn i j hij u x, ← pi_pairEquiv_symm_fst hn i j hij u' x,
      ← hp_def, ← hp'_def, hpp']
  exact hu huEq

/- === Section 3: Deterministic Linear-Algebra Fractional Matching Theorem -/

private lemma off_E_bound {n : ℕ} [NeZero n] (hn : Odd n)
    (E X : Fin 4 → Finset (ZMod n)) (hXE : ∀ i, X i ⊆ E i)
    (hEcard : ∀ i, (E i).card = (E 0).card)
    {dmax μ_c cdev : ℝ} (hdmax : 0 ≤ dmax) (hμc : 0 ≤ μ_c) (hcdev : 0 ≤ cdev)
    (hdE_le : ∀ i : Fin 4, ∀ v ∈ E i,
      (((Finset.univ.filter fun p : ZMod n × ZMod n =>
          ∀ r : Fin 4, pi n r p ∈ E r).filter fun p => pi n i p = v).card : ℝ) ≤ dmax)
    (hcodegE : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u ∈ E i, ∀ u' ∈ E i, u ≠ u' →
      |((Finset.univ.filter fun x : ZMod n =>
          x ∈ E j ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r) ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r)).card : ℝ) - μ_c| ≤ cdev)
    (y0 : Fin 4 → ZMod n → ℝ)
    (hy0_supp : ∀ i v, v ∉ X i → y0 i v = 0)
    (hy0_sum : ∀ i : Fin 4, ∑ v ∈ X i, y0 i v = 0)
    (i j : Fin 4) (hij : i ≠ j) :
    let E_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ r : Fin 4, pi n r p ∈ E r
    |∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
      Real.sqrt (dmax + ((E 0).card : ℝ) * cdev) *
        Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) * Real.sqrt (∑ v ∈ X j, y0 j v ^ 2) := by
  intro E_edges
  set mE := (E 0).card
  have hy0_E_zero : ∀ r : Fin 4, ∑ v ∈ E r, y0 r v = 0 := by
    intro r
    rw [← Finset.sum_subset (hXE r) (fun v _ hv => hy0_supp r v hv)]
    exact hy0_sum r
  have hy0_sq_E : ∀ r : Fin 4, ∑ v ∈ E r, y0 r v ^ 2 = ∑ v ∈ X r, y0 r v ^ 2 := by
    intro r
    symm
    exact Finset.sum_subset (hXE r) (fun v _ hv => by rw [hy0_supp r v hv]; ring)
  let Bv (u : ZMod n) : ℝ := ∑ p ∈ E_edges.filter (fun p => pi n i p = u), y0 j (pi n j p)
  have hsplit_u : ∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p) =
      ∑ u ∈ E i, y0 i u * Bv u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pi n i) (t := E i)
      (by intro p hp; exact (Finset.mem_filter.mp hp).2 i)]
    apply Finset.sum_congr rfl; intro u _
    simp only [Bv, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  have hcs1 : |∑ u ∈ E i, y0 i u * Bv u| ≤
      Real.sqrt (∑ u ∈ E i, y0 i u ^ 2) * Real.sqrt (∑ u ∈ E i, Bv u ^ 2) := by
    calc |∑ u ∈ E i, y0 i u * Bv u|
        ≤ ∑ u ∈ E i, |y0 i u| * |Bv u| := by
          calc |∑ u ∈ E i, y0 i u * Bv u|
              ≤ ∑ u ∈ E i, |y0 i u * Bv u| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ u ∈ E i, |y0 i u| * |Bv u| := by simp_rw [abs_mul]
      _ ≤ Real.sqrt (∑ u ∈ E i, |y0 i u| ^ 2) * Real.sqrt (∑ u ∈ E i, |Bv u| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ u ∈ E i, y0 i u ^ 2) * Real.sqrt (∑ u ∈ E i, Bv u ^ 2) := by
          simp_rw [sq_abs]
  let indE (u v : ZMod n) : ℝ :=
    if ∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r then 1 else 0
  have hBv_eq : ∀ u ∈ E i, Bv u = ∑ v ∈ E j, indE u v * y0 j v := by
    intro u _
    have hrhs : ∑ v ∈ E j, indE u v * y0 j v =
        ∑ v ∈ (E j).filter (fun v => ∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r),
          y0 j v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro v _
      unfold indE; split_ifs <;> ring
    rw [hrhs]
    unfold Bv
    refine Finset.sum_nbij (pi n j) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hpi⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpE).2 j, ?_⟩
      have hpeq : (pairEquiv hn j i hij.symm).symm (pi n j p, u) = p := by
        apply (pairEquiv hn j i hij.symm).injective
        rw [Equiv.apply_symm_apply]; exact Prod.ext rfl hpi.symm
      rw [hpeq]; exact (Finset.mem_filter.mp hpE).2
    · intro p hp q hq hEq
      exact eq_of_pi_eq hn hij
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hEq
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hcond⟩
      refine ⟨(pairEquiv hn j i hij.symm).symm (v, u), ?_, pi_pairEquiv_symm_fst hn j i hij.symm v u⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩,
        pi_pairEquiv_symm_snd hn j i hij.symm v u⟩
    · intro _ _; rfl
  have hexpand : ∑ u ∈ E i, Bv u ^ 2 =
      ∑ v ∈ E j, ∑ v' ∈ E j, (∑ u ∈ E i, indE u v * indE u v') * (y0 j v * y0 j v') := by
    calc ∑ u ∈ E i, Bv u ^ 2
        = ∑ u ∈ E i, (∑ v ∈ E j, indE u v * y0 j v) * (∑ v' ∈ E j, indE u v' * y0 j v') := by
          apply Finset.sum_congr rfl; intro u hu; rw [hBv_eq u hu, sq]
      _ = ∑ u ∈ E i, ∑ v ∈ E j, ∑ v' ∈ E j, (indE u v * indE u v') * (y0 j v * y0 j v') := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v' _; ring
      _ = ∑ v ∈ E j, ∑ v' ∈ E j, (∑ u ∈ E i, indE u v * indE u v') * (y0 j v * y0 j v') := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v' _
          rw [Finset.sum_mul]
  have hzero_mu : ∑ v ∈ E j, ∑ v' ∈ E j, μ_c * (y0 j v * y0 j v') = 0 := by
    calc ∑ v ∈ E j, ∑ v' ∈ E j, μ_c * (y0 j v * y0 j v')
        = ∑ v ∈ E j, (μ_c * y0 j v) * ∑ v' ∈ E j, y0 j v' := by
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v' _; ring
      _ = 0 := by simp [hy0_E_zero j]
  have hdiag : ∀ v ∈ E j, (∑ u ∈ E i, indE u v * indE u v) ≤ dmax := by
    intro v hv
    have h1 : ∀ u, indE u v * indE u v = indE u v := by intro u; unfold indE; split_ifs <;> ring
    simp_rw [h1]
    have h2 : ∑ u ∈ E i, indE u v =
        (((E i).filter fun u => ∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r).card : ℝ) := by
      simp only [indE, Finset.sum_boole]
    rw [h2]
    have hcard_eq : ((E i).filter fun u => ∀ r : Fin 4,
        pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r).card =
        (E_edges.filter fun p => pi n j p = v).card := by
      refine Finset.card_bij (fun u _ => (pairEquiv hn j i hij.symm).symm (v, u)) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩,
          pi_pairEquiv_symm_fst hn j i hij.symm v u⟩
      · intro u₁ _ u₂ _ hEq
        have h := congrArg (pairEquiv hn j i hij.symm) hEq
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
        exact congrArg Prod.snd h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, hpj⟩
        have hcond := (Finset.mem_filter.mp hpE).2
        have hpeq : (pairEquiv hn j i hij.symm).symm (v, pi n i p) = p := by
          apply (pairEquiv hn j i hij.symm).injective
          rw [Equiv.apply_symm_apply]; exact Prod.ext hpj.symm rfl
        exact ⟨pi n i p, Finset.mem_filter.mpr ⟨hcond i, by rw [hpeq]; exact hcond⟩, hpeq⟩
    rw [hcard_eq]
    exact hdE_le j v hv
  have hoff_codeg : ∀ v ∈ E j, ∀ v' ∈ E j, v ≠ v' →
      |(∑ u ∈ E i, indE u v * indE u v') - μ_c| ≤ cdev := by
    intro v hv v' hv' hvv'
    have h1 : ∀ u, indE u v * indE u v' =
        if (∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r) ∧
           (∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v', u)) ∈ E r) then 1 else 0 := by
      intro u; unfold indE; split_ifs <;> simp_all
    have hsum_eq : ∑ u ∈ E i, indE u v * indE u v' =
        ((Finset.univ.filter fun u : ZMod n =>
          u ∈ E i ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r) ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v', u)) ∈ E r)).card : ℝ) := by
      simp_rw [h1, Finset.sum_boole]
      congr 2; ext u; simp
    rw [hsum_eq]
    exact hcodegE j i hij.symm v hv v' hv' hvv'
  have hBv_sq : ∑ u ∈ E i, Bv u ^ 2 ≤ (dmax + (mE : ℝ) * cdev) * ∑ v ∈ E j, y0 j v ^ 2 := by
    rw [hexpand]
    have hsub_mu : ∑ v ∈ E j, ∑ v' ∈ E j, (∑ u ∈ E i, indE u v * indE u v') * (y0 j v * y0 j v') =
        ∑ v ∈ E j, ∑ v' ∈ E j, ((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v') := by
      have : ∑ v ∈ E j, ∑ v' ∈ E j, ((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v') =
          (∑ v ∈ E j, ∑ v' ∈ E j, (∑ u ∈ E i, indE u v * indE u v') * (y0 j v * y0 j v')) -
          (∑ v ∈ E j, ∑ v' ∈ E j, μ_c * (y0 j v * y0 j v')) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [this, hzero_mu, sub_zero]
    rw [hsub_mu]
    have hterm_le : ∀ v ∈ E j, ∀ v' ∈ E j,
        ((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v') ≤
          (if v = v' then dmax * y0 j v ^ 2 else 0) + cdev * (|y0 j v| * |y0 j v'|) := by
      intro v hv v' hv'
      by_cases hEq : v = v'
      · subst hEq
        rw [if_pos rfl]
        have hdle := hdiag v hv
        have hnn : 0 ≤ cdev * (|y0 j v| * |y0 j v|) := mul_nonneg hcdev (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        nlinarith [sq_nonneg (y0 j v)]
      · rw [if_neg hEq, zero_add]
        have h1 := le_abs_self (((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v'))
        rw [abs_mul, abs_mul] at h1
        have h2 := hoff_codeg v hv v' hv' hEq
        have h3 : 0 ≤ |y0 j v| * |y0 j v'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
    calc ∑ v ∈ E j, ∑ v' ∈ E j, ((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v')
        ≤ ∑ v ∈ E j, ∑ v' ∈ E j,
            ((if v = v' then dmax * y0 j v ^ 2 else 0) + cdev * (|y0 j v| * |y0 j v'|)) :=
          Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun v' hv' => hterm_le v hv v' hv'))
      _ = (∑ v ∈ E j, dmax * y0 j v ^ 2) + cdev * (∑ v ∈ E j, |y0 j v|) ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · apply Finset.sum_congr rfl; intro v hv; simp [hv]
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _
            rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ dmax * (∑ v ∈ E j, y0 j v ^ 2) + cdev * ((mE : ℝ) * ∑ v ∈ E j, y0 j v ^ 2) := by
          rw [← Finset.mul_sum]
          have hcs := sq_sum_le_card_mul_sum_sq (s := E j) (f := fun v => |y0 j v|)
          simp_rw [sq_abs] at hcs
          rw [hEcard j] at hcs
          have hmul := mul_le_mul_of_nonneg_left hcs hcdev
          linarith
      _ = (dmax + (mE : ℝ) * cdev) * ∑ v ∈ E j, y0 j v ^ 2 := by ring
  rw [hsplit_u]
  calc |∑ u ∈ E i, y0 i u * Bv u|
      ≤ Real.sqrt (∑ u ∈ E i, y0 i u ^ 2) * Real.sqrt (∑ u ∈ E i, Bv u ^ 2) := hcs1
    _ ≤ Real.sqrt (∑ u ∈ E i, y0 i u ^ 2) *
          Real.sqrt ((dmax + (mE : ℝ) * cdev) * ∑ v ∈ E j, y0 j v ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBv_sq) (Real.sqrt_nonneg _)
    _ = Real.sqrt (dmax + (mE : ℝ) * cdev) *
          Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) * Real.sqrt (∑ v ∈ X j, y0 j v ^ 2) := by
        rw [Real.sqrt_mul (by positivity), hy0_sq_E i, hy0_sq_E j]; ring

private lemma off_del_bound {n : ℕ} [NeZero n] (hn : Odd n)
    (E S : Fin 4 → Finset (ZMod n)) (hScard : ∀ i, (S i).card = (S 0).card)
    {k : ℕ} (hSk : (S 0).card ≤ 3 * k)
    (y0 : Fin 4 → ZMod n → ℝ)
    (hy0_supp : ∀ i v, v ∉ E i \ S i → y0 i v = 0)
    (i j : Fin 4) (hij : i ≠ j) :
    let X := fun r => E r \ S r
    let E_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ r : Fin 4, pi n r p ∈ E r
    let H_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ r : Fin 4, pi n r p ∈ X r
    |∑ p ∈ E_edges \ H_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
      3 * (k : ℝ) * ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) := by
  intro X E_edges H_edges
  have hbad_card : ∀ (a b : Fin 4), a ≠ b → ∀ (v : ZMod n),
      (E_edges.filter fun p => pi n a p = v ∧ pi n b p ∈ S b).card ≤ (S b).card := by
    intro a b hab v
    refine Finset.card_le_card_of_injOn (pi n b) (fun p hp => (Finset.mem_filter.mp hp).2.2) ?_
    intro p hp q hq hEq
    exact eq_of_pi_eq hn hab
      ((Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm) hEq
  let Δedges : Finset (ZMod n × ZMod n) :=
    (E_edges \ H_edges).filter fun p => pi n i p ∈ X i ∧ pi n j p ∈ X j
  have hsum_eq : ∑ p ∈ E_edges \ H_edges, y0 i (pi n i p) * y0 j (pi n j p) =
      ∑ p ∈ Δedges, y0 i (pi n i p) * y0 j (pi n j p) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hpnot
    simp only [Finset.mem_filter, hp, true_and] at hpnot
    push Not at hpnot
    by_cases hi : pi n i p ∈ X i
    · rw [hy0_supp j (pi n j p) (hpnot hi), mul_zero]
    · rw [hy0_supp i (pi n i p) hi, zero_mul]
  have hdeg_del : ∀ (a b : Fin 4), a ≠ b → ∀ v ∈ X a,
      (Δedges.filter fun p => pi n a p = v ∧ pi n b p ∈ X b).card ≤ 6 * k := by
    intro a b hab v hv
    have hsub : (Δedges.filter fun p => pi n a p = v ∧ pi n b p ∈ X b) ⊆
        ((Finset.univ.erase a).erase b).biUnion fun r =>
          E_edges.filter fun p => pi n a p = v ∧ pi n r p ∈ S r := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpΔ, hpa, hpbX⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hpΔ).1 with ⟨hpE, hpH⟩
      simp only [H_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hpH
      push Not at hpH
      rcases hpH with ⟨r, hr⟩
      have hpEr : pi n r p ∈ E r := (Finset.mem_filter.mp hpE).2 r
      have hpSr : pi n r p ∈ S r := by
        by_contra hnot; exact hr (Finset.mem_sdiff.mpr ⟨hpEr, hnot⟩)
      have hra : r ≠ a := by rintro rfl; rw [hpa] at hpSr; exact (Finset.mem_sdiff.mp hv).2 hpSr
      have hrb : r ≠ b := by rintro rfl; exact (Finset.mem_sdiff.mp hpbX).2 hpSr
      exact Finset.mem_biUnion.mpr ⟨r,
        Finset.mem_erase.mpr ⟨hrb, Finset.mem_erase.mpr ⟨hra, Finset.mem_univ r⟩⟩,
        Finset.mem_filter.mpr ⟨hpE, hpa, hpSr⟩⟩
    calc (Δedges.filter fun p => pi n a p = v ∧ pi n b p ∈ X b).card
        ≤ (((Finset.univ.erase a).erase b).biUnion fun r =>
            E_edges.filter fun p => pi n a p = v ∧ pi n r p ∈ S r).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ (Finset.univ.erase a).erase b,
            (E_edges.filter fun p => pi n a p = v ∧ pi n r p ∈ S r).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ (Finset.univ.erase a).erase b, (S r).card := by
          apply Finset.sum_le_sum; intro r hr
          exact hbad_card a r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm v
      _ = 2 * (S 0).card := by
          simp_rw [hScard]
          rw [Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          norm_num
      _ ≤ 6 * k := by omega
  have hpart_bound : ∀ (a : Fin 4) (hmaps : ∀ p ∈ Δedges, pi n a p ∈ X a)
      (hdeg : ∀ v ∈ X a, (Δedges.filter fun p => pi n a p = v).card ≤ 6 * k),
      ∑ p ∈ Δedges, y0 a (pi n a p) ^ 2 ≤ 6 * (k : ℝ) * ∑ v ∈ X a, y0 a v ^ 2 := by
    intro a hmaps hdeg
    rw [← Finset.sum_fiberwise_of_maps_to (g := pi n a) (t := X a) hmaps]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v hv
    have hconst : ∑ p ∈ Δedges.filter (fun p => pi n a p = v), y0 a (pi n a p) ^ 2 =
        ((Δedges.filter fun p => pi n a p = v).card : ℝ) * y0 a v ^ 2 := by
      calc ∑ p ∈ Δedges.filter (fun p => pi n a p = v), y0 a (pi n a p) ^ 2
          = ∑ _p ∈ Δedges.filter (fun p => pi n a p = v), y0 a v ^ 2 :=
            Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        _ = ((Δedges.filter fun p => pi n a p = v).card : ℝ) * y0 a v ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hle : ((Δedges.filter fun p => pi n a p = v).card : ℝ) ≤ 6 * (k : ℝ) := by
      exact_mod_cast hdeg v hv
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hpart_i := hpart_bound i (fun p hp => (Finset.mem_filter.mp hp).2.1) (fun v hv => by
    have heq : Δedges.filter (fun p => pi n i p = v) =
        Δedges.filter (fun p => pi n i p = v ∧ pi n j p ∈ X j) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hpi⟩ => ⟨hp, hpi, (Finset.mem_filter.mp hp).2.2⟩, fun ⟨hp, hpi, _⟩ => ⟨hp, hpi⟩⟩
    rw [heq]; exact hdeg_del i j hij v hv)
  have hpart_j := hpart_bound j (fun p hp => (Finset.mem_filter.mp hp).2.2) (fun v hv => by
    have heq : Δedges.filter (fun p => pi n j p = v) =
        Δedges.filter (fun p => pi n j p = v ∧ pi n i p ∈ X i) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hpj⟩ => ⟨hp, hpj, (Finset.mem_filter.mp hp).2.1⟩, fun ⟨hp, hpj, _⟩ => ⟨hp, hpj⟩⟩
    rw [heq]; exact hdeg_del j i hij.symm v hv)
  rw [hsum_eq]
  calc |∑ p ∈ Δedges, y0 i (pi n i p) * y0 j (pi n j p)|
      ≤ ∑ p ∈ Δedges, |y0 i (pi n i p) * y0 j (pi n j p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Δedges, ((y0 i (pi n i p) ^ 2 + y0 j (pi n j p) ^ 2) / 2) := by
        apply Finset.sum_le_sum; intro p _
        have h1 : |y0 i (pi n i p) * y0 j (pi n j p)| = |y0 i (pi n i p)| * |y0 j (pi n j p)| := abs_mul _ _
        rw [h1]
        nlinarith [sq_nonneg (|y0 i (pi n i p)| - |y0 j (pi n j p)|),
          sq_abs (y0 i (pi n i p)), sq_abs (y0 j (pi n j p))]
    _ = ((∑ p ∈ Δedges, y0 i (pi n i p) ^ 2) + (∑ p ∈ Δedges, y0 j (pi n j p) ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (6 * (k : ℝ) * (∑ v ∈ X i, y0 i v ^ 2) + 6 * (k : ℝ) * (∑ v ∈ X j, y0 j v ^ 2)) / 2 := by
        linarith
    _ = 3 * (k : ℝ) * ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) := by ring

private lemma coercivity_on_U {n : ℕ} [NeZero n] (hn : Odd n)
    (E S : Fin 4 → Finset (ZMod n))
    (hSE : ∀ i, S i ⊆ E i)
    (hEcard : ∀ i, (E i).card = (E 0).card)
    (hScard : ∀ i, (S i).card = (S 0).card)
    {k : ℕ} (hSk : (S 0).card ≤ 3 * k)
    {dbar δE μ_c cdev d0 : ℝ}
    (hδE : 0 ≤ δE) (hμc : 0 ≤ μ_c) (hcdev : 0 ≤ cdev)
    (hmX_pos : 0 < (E 0).card - (S 0).card)
    (hdmin_pos : 0 < dbar - δE - 9 * (k : ℝ))
    (hdE_bounds : ∀ i : Fin 4, ∀ v ∈ E i,
      dbar - δE ≤ ((Finset.univ.filter fun p : ZMod n × ZMod n =>
        pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) ∧
      ((Finset.univ.filter fun p : ZMod n × ZMod n =>
        pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) ≤ dbar + δE)
    (hcodegE : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u ∈ E i, ∀ u' ∈ E i, u ≠ u' →
      |((Finset.univ.filter fun x : ZMod n =>
          x ∈ E j ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r) ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r)).card : ℝ) - μ_c| ≤ cdev)
    (hdX_bounds : ∀ i : Fin 4, ∀ v ∈ E i \ S i,
      dbar - δE - 9 * (k : ℝ) ≤
        (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ E r \ S r).filter
          fun p => pi n i p = v).card : ℝ) ∧
      (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ E r \ S r).filter
          fun p => pi n i p = v).card : ℝ) ≤ dbar + δE)
    (hd0_bounds : dbar - δE - 9 * (k : ℝ) ≤ d0 ∧ d0 ≤ dbar + δE)
    (hHcard_eq : ((Finset.univ.filter fun p : ZMod n × ZMod n =>
      ∀ r : Fin 4, pi n r p ∈ E r \ S r).card : ℝ) = (((E 0).card - (S 0).card : ℕ) : ℝ) * d0)
    (hcoerc : 3 * Real.sqrt ((dbar + δE) + ((E 0).card : ℝ) * cdev) + 18 * (k : ℝ) +
        4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2)
    (y : Fin 4 → ZMod n → ℝ)
    (hy_eq : ∀ i j : Fin 4, ∑ v ∈ E i \ S i, y i v = ∑ v ∈ E j \ S j, y j v) :
    let X := fun i => E i \ S i
    let H_edges := Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r
    ((dbar - δE - 9 * (k : ℝ)) / 2) * (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤
      ∑ p ∈ H_edges, (∑ i : Fin 4, y i (pi n i p)) ^ 2 := by
  intro X H_edges
  set mE := (E 0).card
  set mX := (E 0).card - (S 0).card
  set dmin := dbar - δE - 9 * (k : ℝ)
  set dmax := dbar + δE
  have hXcard : ∀ i : Fin 4, (X i).card = mX := fun i => by
    change (E i \ S i).card = mX
    rw [Finset.card_sdiff_of_subset (hSE i), hEcard i, hScard i]
  have hmX_r : (0 : ℝ) < (mX : ℝ) := Nat.cast_pos.mpr hmX_pos
  have hdmax_pos : 0 < dmax := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hdmin_pos, hδE, hk0]
  let E_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ i : Fin 4, pi n i p ∈ E i
  have hHsubE : H_edges ⊆ E_edges := by
    intro p hp
    simp only [H_edges, E_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i; exact (Finset.mem_sdiff.mp (hp i)).1
  let dX (i : Fin 4) (v : ZMod n) : ℕ := (H_edges.filter fun p => pi n i p = v).card
  let AT (z : Fin 4 → ZMod n → ℝ) (p : ZMod n × ZMod n) : ℝ := ∑ i : Fin 4, z i (pi n i p)
  set α : ℝ := (∑ v ∈ X 0, y 0 v) / (mX : ℝ)
  let y0 : Fin 4 → ZMod n → ℝ := fun i v => if v ∈ X i then y i v - α else 0
  have hy0_supp : ∀ i v, v ∉ X i → y0 i v = 0 := fun i v hv => by simp [y0, hv]
  have hy0_sum : ∀ i : Fin 4, ∑ v ∈ X i, y0 i v = 0 := by
    intro i
    have h1 : ∑ v ∈ X i, y0 i v = (∑ v ∈ X i, y i v) - (mX : ℝ) * α := by
      calc ∑ v ∈ X i, y0 i v
          = ∑ v ∈ X i, (y i v - α) := Finset.sum_congr rfl (fun v hv => by simp [y0, hv])
        _ = (∑ v ∈ X i, y i v) - ((X i).card : ℝ) * α := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ v ∈ X i, y i v) - (mX : ℝ) * α := by rw [hXcard i]
    rw [h1, hy_eq i 0]
    simp only [α]; field_simp [hmX_r.ne']; ring
  have hnorm_split : ∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2 =
      (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) + 4 * (mX : ℝ) * α ^ 2 := by
    have hpart : ∀ i : Fin 4, ∑ v ∈ X i, y i v ^ 2 =
        (∑ v ∈ X i, y0 i v ^ 2) + (mX : ℝ) * α ^ 2 := by
      intro i
      have h1 : ∀ v ∈ X i, y i v ^ 2 = y0 i v ^ 2 + 2 * α * y0 i v + α ^ 2 := by
        intro v hv; simp only [y0, hv, ↓reduceIte]; ring
      calc ∑ v ∈ X i, y i v ^ 2
          = ∑ v ∈ X i, (y0 i v ^ 2 + 2 * α * y0 i v + α ^ 2) := Finset.sum_congr rfl h1
        _ = (∑ v ∈ X i, y0 i v ^ 2) + 2 * α * (∑ v ∈ X i, y0 i v) + ((X i).card : ℝ) * α ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ v ∈ X i, y0 i v ^ 2) + (mX : ℝ) * α ^ 2 := by rw [hy0_sum i, hXcard i]; ring
    simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num; ring
  have hAT_split : ∀ p ∈ H_edges, AT y p = AT y0 p + 4 * α := by
    intro p hp
    have hpX := (Finset.mem_filter.mp hp).2
    unfold AT
    calc ∑ i : Fin 4, y i (pi n i p)
        = ∑ i : Fin 4, (y0 i (pi n i p) + α) :=
          Finset.sum_congr rfl (fun i _ => by simp only [y0, hpX i, ↓reduceIte]; ring)
      _ = (∑ i : Fin 4, y0 i (pi n i p)) + 4 * α := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
  have hquad_expand : ∑ p ∈ H_edges, (AT y p) ^ 2 =
      (∑ p ∈ H_edges, (AT y0 p) ^ 2) + 8 * α * (∑ p ∈ H_edges, AT y0 p) +
      16 * (H_edges.card : ℝ) * α ^ 2 := by
    calc ∑ p ∈ H_edges, (AT y p) ^ 2
        = ∑ p ∈ H_edges, ((AT y0 p) ^ 2 + 8 * α * AT y0 p + 16 * α ^ 2) :=
          Finset.sum_congr rfl (fun p hp => by rw [hAT_split p hp]; ring)
      _ = (∑ p ∈ H_edges, (AT y0 p) ^ 2) + 8 * α * (∑ p ∈ H_edges, AT y0 p) +
          16 * (H_edges.card : ℝ) * α ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  set δ := 2 * δE + 9 * (k : ℝ)
  have hδ_nonneg : 0 ≤ δ := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hδE, hk0]
  have hcross : |8 * α * ∑ p ∈ H_edges, AT y0 p| ≤
      4 * δ * ((∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) + 4 * (mX : ℝ) * α ^ 2) := by
    have hsum_AT : ∑ p ∈ H_edges, AT y0 p = ∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) * y0 i v := by
      unfold AT; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      have hfib : ∑ p ∈ H_edges, y0 i (pi n i p) = ∑ v ∈ X i, (dX i v : ℝ) * y0 i v := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := pi n i) (t := X i)
          (by intro p hp; exact (Finset.mem_filter.mp hp).2 i)]
        apply Finset.sum_congr rfl; intro v _
        calc ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y0 i (pi n i p)
            = ∑ _p ∈ H_edges.filter (fun p => pi n i p = v), y0 i v :=
              Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
          _ = (dX i v : ℝ) * y0 i v := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hfib]
      have hzero : ∑ v ∈ X i, d0 * y0 i v = 0 := by rw [← Finset.mul_sum, hy0_sum i, mul_zero]
      simp_rw [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero]
    rw [hsum_AT]
    have hle_sum : |∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) * y0 i v| ≤
        δ * ∑ i : Fin 4, ∑ v ∈ X i, |y0 i v| := by
      calc |∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) * y0 i v|
          ≤ ∑ i : Fin 4, ∑ v ∈ X i, |((dX i v : ℝ) - d0) * y0 i v| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin 4, ∑ v ∈ X i, δ * |y0 i v| := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro v hv
            rw [abs_mul]
            have hdiff : |(dX i v : ℝ) - d0| ≤ δ := by
              rw [abs_le]
              have h1 := hdX_bounds i v hv
              constructor <;> linarith only [h1.1, h1.2, hd0_bounds.1, hd0_bounds.2]
            exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
        _ = δ * ∑ i : Fin 4, ∑ v ∈ X i, |y0 i v| := by simp_rw [← Finset.mul_sum]
    have hcs_y0 : ∑ i : Fin 4, ∑ v ∈ X i, |y0 i v| ≤
        Real.sqrt (4 * (mX : ℝ)) * Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
      have hpart_cs : ∀ i : Fin 4, ∑ v ∈ X i, |y0 i v| ≤
          Real.sqrt (mX : ℝ) * Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) := by
        intro i
        have h := sq_sum_le_card_mul_sum_sq (s := X i) (f := fun v => |y0 i v|)
        simp_rw [sq_abs, hXcard i] at h
        calc ∑ v ∈ X i, |y0 i v|
            = Real.sqrt ((∑ v ∈ X i, |y0 i v|) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg (fun v _ => abs_nonneg _))).symm
          _ ≤ Real.sqrt ((mX : ℝ) * ∑ v ∈ X i, y0 i v ^ 2) := Real.sqrt_le_sqrt h
          _ = Real.sqrt (mX : ℝ) * Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) := Real.sqrt_mul hmX_r.le _
      have hsum4 : (∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2)) ^ 2 ≤
          4 * ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
          (f := fun i => Real.sqrt (∑ v ∈ X i, y0 i v ^ 2))
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
        have hsq : ∀ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) ^ 2 = ∑ v ∈ X i, y0 i v ^ 2 :=
          fun i => Real.sq_sqrt (Finset.sum_nonneg (fun v _ => sq_nonneg _))
        simp_rw [hsq] at h; exact h
      calc ∑ i : Fin 4, ∑ v ∈ X i, |y0 i v|
          ≤ Real.sqrt (mX : ℝ) * ∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => hpart_cs i)
        _ ≤ Real.sqrt (mX : ℝ) * Real.sqrt (4 * ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            calc ∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2)
                = Real.sqrt ((∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2)) ^ 2) :=
                  (Real.sqrt_sq (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))).symm
              _ ≤ Real.sqrt (4 * ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := Real.sqrt_le_sqrt hsum4
        _ = Real.sqrt (4 * (mX : ℝ)) * Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; ring
    have hamgm : 2 * (Real.sqrt (4 * (mX : ℝ)) * |α|) *
          Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ≤
        4 * (mX : ℝ) * α ^ 2 + ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2 := by
      have h1 : (Real.sqrt (4 * (mX : ℝ)) * |α|) ^ 2 = 4 * (mX : ℝ) * α ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      have h2 : Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ^ 2 =
          ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => sq_nonneg _)))
      have hsq := sq_nonneg (Real.sqrt (4 * (mX : ℝ)) * |α| -
        Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2))
      nlinarith only [h1, h2, hsq]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hprod : 8 * |α| * |∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) * y0 i v| ≤
        8 * |α| * (δ * (Real.sqrt (4 * (mX : ℝ)) * Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2))) :=
      mul_le_mul_of_nonneg_left (le_trans hle_sum (mul_le_mul_of_nonneg_left hcs_y0 hδ_nonneg)) (by positivity)
    have h4δ := mul_le_mul_of_nonneg_left hamgm (show 0 ≤ 4 * δ by linarith only [hδ_nonneg])
    linarith only [hprod, h4δ]
  set BE := Real.sqrt (dmax + (mE : ℝ) * cdev)
  have hquad_y0 : (dmin - 3 * BE - 18 * (k : ℝ)) * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ≤
      ∑ p ∈ H_edges, (AT y0 p) ^ 2 := by
    have hexp_y0 : ∑ p ∈ H_edges, (AT y0 p) ^ 2 =
        (∑ i : Fin 4, ∑ v ∈ X i, (dX i v : ℝ) * y0 i v ^ 2) +
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p) := by
      have hsq_p : ∀ p : ZMod n × ZMod n, (AT y0 p) ^ 2 =
          (∑ i : Fin 4, y0 i (pi n i p) ^ 2) +
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, y0 i (pi n i p) * y0 j (pi n j p) := by
        intro p; unfold AT
        rw [sq, Finset.sum_mul]
        calc ∑ i : Fin 4, y0 i (pi n i p) * ∑ j : Fin 4, y0 j (pi n j p)
            = ∑ i : Fin 4, (y0 i (pi n i p) ^ 2 +
                ∑ j ∈ Finset.univ.erase i, y0 i (pi n i p) * y0 j (pi n j p)) := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
          _ = _ := Finset.sum_add_distrib
      simp_rw [hsq_p, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_fiberwise_of_maps_to (g := pi n i) (t := X i)
          (by intro p hp; exact (Finset.mem_filter.mp hp).2 i)]
        apply Finset.sum_congr rfl; intro v _
        calc ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y0 i (pi n i p) ^ 2
            = ∑ _p ∈ H_edges.filter (fun p => pi n i p = v), y0 i v ^ 2 :=
              Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
          _ = (dX i v : ℝ) * y0 i v ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    rw [hexp_y0]
    have hdiag_lo : dmin * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ≤
        ∑ i : Fin 4, ∑ v ∈ X i, (dX i v : ℝ) * y0 i v ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro v hv
      exact mul_le_mul_of_nonneg_right (hdX_bounds i v hv).1 (sq_nonneg _)
    have hdE_le : ∀ r : Fin 4, ∀ v ∈ E r,
        ((E_edges.filter fun p => pi n r p = v).card : ℝ) ≤ dmax := by
      intro r v hv
      have heq : (E_edges.filter fun p => pi n r p = v).card =
          (Finset.univ.filter fun p : ZMod n × ZMod n =>
            pi n r p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card := by
        unfold E_edges; congr 1; ext p; simp [and_comm]
      rw [heq]; exact (hdE_bounds r v hv).2
    have hoff_pair : ∀ (i j : Fin 4), i ≠ j →
        |∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
          (BE / 2 + 3 * (k : ℝ)) * ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) := by
      intro i j hij
      have hdiff_eq : ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p) =
          (∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p)) -
          (∑ p ∈ E_edges \ H_edges, y0 i (pi n i p) * y0 j (pi n j p)) := by
        have hsd := Finset.sum_sdiff hHsubE (f := fun p => y0 i (pi n i p) * y0 j (pi n j p))
        linarith only [hsd]
      rw [hdiff_eq]
      have h1 := off_E_bound hn E X (fun r => Finset.sdiff_subset) hEcard hdmax_pos.le hμc hcdev
        hdE_le hcodegE y0 hy0_supp hy0_sum i j hij
      have h2 := off_del_bound hn E S hScard hSk y0 hy0_supp i j hij
      have hBE_nonneg : 0 ≤ BE := Real.sqrt_nonneg _
      have hamgm_ij : Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) * Real.sqrt (∑ v ∈ X j, y0 j v ^ 2) ≤
          ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) / 2 := by
        have ha := Real.sq_sqrt (Finset.sum_nonneg (fun v (_ : v ∈ X i) => sq_nonneg (y0 i v)))
        have hb := Real.sq_sqrt (Finset.sum_nonneg (fun v (_ : v ∈ X j) => sq_nonneg (y0 j v)))
        have hsq := sq_nonneg (Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) - Real.sqrt (∑ v ∈ X j, y0 j v ^ 2))
        nlinarith only [ha, hb, hsq]
      have htri := abs_sub (∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p))
        (∑ p ∈ E_edges \ H_edges, y0 i (pi n i p) * y0 j (pi n j p))
      have h1' : |∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
          BE * (Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) * Real.sqrt (∑ v ∈ X j, y0 j v ^ 2)) := by
        simpa only [mul_assoc] using h1
      have hBE_mul := mul_le_mul_of_nonneg_left hamgm_ij hBE_nonneg
      linarith only [h1', h2, htri, hBE_mul]
    have hoff_total : |∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
          ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
        (3 * BE + 18 * (k : ℝ)) * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
      calc |∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p)|
          ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            |∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p)| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            (BE / 2 + 3 * (k : ℝ)) * ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj =>
              hoff_pair i j (Finset.mem_erase.mp hj).1.symm))
        _ = (3 * BE + 18 * (k : ℝ)) * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
            let f (r : Fin 4) : ℝ := ∑ v ∈ X r, y0 r v ^ 2
            have hinner : ∀ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (f i + f j) =
                2 * f i + ∑ j : Fin 4, f j := by
              intro i
              rw [Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              have her := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) f (Finset.mem_univ i)
              norm_num; linarith only [her]
            simp_rw [← Finset.mul_sum]
            change (BE / 2 + 3 * (k : ℝ)) * ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (f i + f j) =
              (3 * BE + 18 * (k : ℝ)) * ∑ i : Fin 4, f i
            simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            norm_num; ring
    have hneg := neg_abs_le (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p))
    linarith only [hdiag_lo, hoff_total, hneg]
  have hcross_lo := neg_abs_le (8 * α * ∑ p ∈ H_edges, AT y0 p)
  have hBE_nonneg : 0 ≤ BE := Real.sqrt_nonneg _
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hy0_sq_nonneg : 0 ≤ ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => sq_nonneg _))
  have hα_nonneg : 0 ≤ 4 * (mX : ℝ) * α ^ 2 := by positivity
  have hcoerc' : 3 * BE + 18 * (k : ℝ) + 4 * δ ≤ dmin / 2 := hcoerc
  have hcoerc_y0 : (dmin / 2 + 4 * δ) * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ≤
      ∑ p ∈ H_edges, (AT y0 p) ^ 2 := by
    have hcoef : dmin / 2 + 4 * δ ≤ dmin - 3 * BE - 18 * (k : ℝ) := by linarith only [hcoerc']
    exact le_trans (mul_le_mul_of_nonneg_right hcoef hy0_sq_nonneg) hquad_y0
  have hcoerc_α : (dmin / 2 + 4 * δ) * (4 * (mX : ℝ) * α ^ 2) ≤
      16 * ((mX : ℝ) * d0) * α ^ 2 := by
    have hcoef : dmin / 2 + 4 * δ ≤ 4 * d0 := by
      linarith only [hcoerc', hd0_bounds.1, hdmin_pos, hBE_nonneg, hk_nonneg]
    have hmul := mul_le_mul_of_nonneg_right hcoef hα_nonneg
    linarith only [hmul]
  change (dmin / 2) * (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤ ∑ p ∈ H_edges, (AT y p) ^ 2
  rw [hquad_expand, hnorm_split, hHcard_eq]
  linarith only [hcoerc_y0, hcoerc_α, hcross, hcross_lo]

private lemma pt_bound_of_l2 {n : ℕ} [NeZero n] (hn : Odd n)
    (X : Fin 4 → Finset (ZMod n)) {k : ℕ} {dbar δE d0 S_eps : ℝ}
    (hδE : 0 ≤ δE)
    (hdmin_pos : 0 < dbar - δE - 9 * (k : ℝ))
    (hd0_bounds : dbar - δE - 9 * (k : ℝ) ≤ d0 ∧ d0 ≤ dbar + δE)
    (hdX_bounds : ∀ i : Fin 4, ∀ v ∈ X i,
      dbar - δE - 9 * (k : ℝ) ≤
        (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r).filter
          fun p => pi n i p = v).card : ℝ) ∧
      (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r).filter
          fun p => pi n i p = v).card : ℝ) ≤ dbar + δE)
    (y : Fin 4 → ZMod n → ℝ)
    (hMy_eq : ∀ i : Fin 4, ∀ v ∈ X i,
      ∑ p ∈ (Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r).filter
        (fun p => pi n i p = v), (∑ j : Fin 4, y j (pi n j p)) =
      1 - (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r).filter
        fun p => pi n i p = v).card : ℝ) / d0)
    (hy_norm2 : Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤
      (2 / (dbar - δE - 9 * (k : ℝ))) * (Real.sqrt S_eps / d0))
    (hy_small : (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) +
      (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) * Real.sqrt S_eps ≤
      (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)))
    (i : Fin 4) (v : ZMod n) (hv : v ∈ X i) :
    |y i v| ≤ 1 / (8 * d0) := by
  set dmin := dbar - δE - 9 * (k : ℝ)
  set dmax := dbar + δE
  let H_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ r : Fin 4, pi n r p ∈ X r
  let dX (r : Fin 4) (u : ZMod n) : ℕ := (H_edges.filter fun p => pi n r p = u).card
  have hd0_pos : 0 < d0 := lt_of_lt_of_le hdmin_pos hd0_bounds.1
  have hdXv_pos : 0 < (dX i v : ℝ) := lt_of_lt_of_le hdmin_pos (hdX_bounds i v hv).1
  have hrow : (dX i v : ℝ) * y i v +
      ∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p) =
      1 - (dX i v : ℝ) / d0 := by
    rw [← hMy_eq i v hv]
    have hsplit : ∀ p ∈ H_edges.filter (fun p => pi n i p = v),
        ∑ j : Fin 4, y j (pi n j p) = y i v + ∑ j ∈ Finset.univ.erase i, y j (pi n j p) := by
      intro p hp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), (Finset.mem_filter.mp hp).2]
    calc (dX i v : ℝ) * y i v +
          ∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)
        = (∑ _p ∈ H_edges.filter (fun p => pi n i p = v), y i v) +
          ∑ p ∈ H_edges.filter (fun p => pi n i p = v), ∑ j ∈ Finset.univ.erase i, y j (pi n j p) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      _ = ∑ p ∈ H_edges.filter (fun p => pi n i p = v),
            (y i v + ∑ j ∈ Finset.univ.erase i, y j (pi n j p)) := (Finset.sum_add_distrib).symm
      _ = ∑ p ∈ H_edges.filter (fun p => pi n i p = v), ∑ j : Fin 4, y j (pi n j p) :=
          Finset.sum_congr rfl (fun p hp => (hsplit p hp).symm)
  have hoff_row : ∀ j ∈ Finset.univ.erase i,
      |∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)| ≤
        Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := H_edges.filter (fun p => pi n i p = v)) (f := fun p => |y j (pi n j p)|)
    simp_rw [sq_abs] at hcs
    have hsum_inj : ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p) ^ 2 ≤
        ∑ u ∈ X j, y j u ^ 2 := by
      have himg : ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p) ^ 2 =
          ∑ u ∈ (H_edges.filter (fun p => pi n i p = v)).image (pi n j), y j u ^ 2 := by
        symm
        apply Finset.sum_image
        intro p hp q hq hEq
        exact eq_of_pi_eq hn hji.symm
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hEq
      rw [himg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 j
      · intro u _ _; exact sq_nonneg _
    have hsum_all : ∑ u ∈ X j, y j u ^ 2 ≤ ∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2 :=
      Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun u _ => sq_nonneg _)) (Finset.mem_univ j)
    have hsq_le : (∑ p ∈ H_edges.filter (fun p => pi n i p = v), |y j (pi n j p)|) ^ 2 ≤
        (dX i v : ℝ) * ∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2 :=
      le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hsum_inj hsum_all) (Nat.cast_nonneg _))
    calc |∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)|
        ≤ ∑ p ∈ H_edges.filter (fun p => pi n i p = v), |y j (pi n j p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = Real.sqrt ((∑ p ∈ H_edges.filter (fun p => pi n i p = v), |y j (pi n j p)|) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg (fun p _ => abs_nonneg _))).symm
      _ ≤ Real.sqrt ((dX i v : ℝ) * ∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
  have hrow_abs : (dX i v : ℝ) * |y i v| ≤
      |1 - (dX i v : ℝ) / d0| + 3 * Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
    have heq : (dX i v : ℝ) * y i v = (1 - (dX i v : ℝ) / d0) -
        ∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p) := by
      linarith only [hrow]
    have h1 : (dX i v : ℝ) * |y i v| = |(dX i v : ℝ) * y i v| := by
      rw [abs_mul, abs_of_pos hdXv_pos]
    rw [h1, heq]
    have htri := abs_sub (1 - (dX i v : ℝ) / d0)
      (∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p))
    have hsum3 : |∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)| ≤
        3 * Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
      calc |∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)|
          ≤ ∑ j ∈ Finset.univ.erase i, |∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i,
            Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) :=
            Finset.sum_le_sum hoff_row
        _ = 3 * Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]; norm_num; ring
    linarith only [htri, hsum3]
  have hneps_pt : |1 - (dX i v : ℝ) / d0| ≤ (2 * δE + 9 * (k : ℝ)) / d0 := by
    have heq : 1 - (dX i v : ℝ) / d0 = (d0 - (dX i v : ℝ)) / d0 := by field_simp [hd0_pos.ne']
    rw [heq, abs_div, abs_of_pos hd0_pos]
    apply div_le_div_of_nonneg_right _ hd0_pos.le
    rw [abs_le]
    have hxb := hdX_bounds i v hv
    constructor <;> linarith only [hxb.1, hxb.2, hd0_bounds.1, hd0_bounds.2]
  have hdiv_row : |y i v| ≤
      |1 - (dX i v : ℝ) / d0| / (dX i v : ℝ) +
      (3 / Real.sqrt (dX i v : ℝ)) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
    have h1 := (le_div_iff₀' hdXv_pos).mpr hrow_abs
    rw [add_div] at h1
    have h2 : 3 * Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) / (dX i v : ℝ) =
        (3 / Real.sqrt (dX i v : ℝ)) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
      have hsp : 0 < Real.sqrt (dX i v : ℝ) := Real.sqrt_pos.mpr hdXv_pos
      field_simp [hdXv_pos.ne', hsp.ne']
      rw [Real.sq_sqrt hdXv_pos.le, mul_comm]
    linarith only [h1, h2]
  have hterm1 : |1 - (dX i v : ℝ) / d0| / (dX i v : ℝ) ≤ (2 * δE + 9 * (k : ℝ)) / dmin / d0 := by
    calc |1 - (dX i v : ℝ) / d0| / (dX i v : ℝ)
        ≤ ((2 * δE + 9 * (k : ℝ)) / d0) / dmin :=
          div_le_div₀ (by positivity) hneps_pt hdmin_pos (hdX_bounds i v hv).1
      _ = (2 * δE + 9 * (k : ℝ)) / dmin / d0 := by rw [div_right_comm]
  have hterm2 : (3 / Real.sqrt (dX i v : ℝ)) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) ≤
      (6 / (dmin * Real.sqrt dmin)) * Real.sqrt S_eps / d0 := by
    have hsle : Real.sqrt dmin ≤ Real.sqrt (dX i v : ℝ) := Real.sqrt_le_sqrt (hdX_bounds i v hv).1
    have hsp : 0 < Real.sqrt dmin := Real.sqrt_pos.mpr hdmin_pos
    have h3le : 3 / Real.sqrt (dX i v : ℝ) ≤ 3 / Real.sqrt dmin :=
      div_le_div_of_nonneg_left (by norm_num) hsp hsle
    calc (3 / Real.sqrt (dX i v : ℝ)) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2)
        ≤ (3 / Real.sqrt dmin) * ((2 / dmin) * (Real.sqrt S_eps / d0)) :=
          mul_le_mul h3le hy_norm2 (Real.sqrt_nonneg _) (by positivity)
      _ = (6 / (dmin * Real.sqrt dmin)) * Real.sqrt S_eps / d0 := by ring
  have hcomb : |y i v| ≤ (dmin / (8 * dmax)) / d0 := by
    have h1 : (2 * δE + 9 * (k : ℝ)) / dmin / d0 +
        (6 / (dmin * Real.sqrt dmin)) * Real.sqrt S_eps / d0 =
        ((2 * δE + 9 * (k : ℝ)) / dmin + (6 / (dmin * Real.sqrt dmin)) * Real.sqrt S_eps) / d0 := by
      rw [← add_div]
    have h2 := div_le_div_of_nonneg_right hy_small hd0_pos.le
    linarith only [hdiv_row, hterm1, hterm2, h1, h2]
  have hfin : (dmin / (8 * dmax)) / d0 ≤ 1 / (8 * d0) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdmin_le_dmax : dmin ≤ dmax := by linarith only [hδE, hk0]
    have hdmax_pos : 0 < dmax := by linarith only [hdmin_pos, hdmin_le_dmax]
    have h1 : dmin / (8 * dmax) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hdmin_le_dmax]
    calc (dmin / (8 * dmax)) / d0 ≤ (1 / 8) / d0 := div_le_div_of_nonneg_right h1 hd0_pos.le
      _ = 1 / (8 * d0) := by rw [div_div]
  exact le_trans hcomb hfin

private lemma eps_sq_bound_aux {n : ℕ} [NeZero n]
    (E S : Fin 4 → Finset (ZMod n))
    (hSE : ∀ i, S i ⊆ E i)
    (hEcard : ∀ i, (E i).card = (E 0).card)
    (hScard : ∀ i, (S i).card = (S 0).card)
    {k : ℕ} {dbar δE d0 : ℝ}
    (hδE : 0 ≤ δE) (hmX_pos : 0 < (E 0).card - (S 0).card)
    (hd0_pos : 0 < d0) (hd0_le : d0 ≤ dbar + δE)
    (dE dX : Fin 4 → ZMod n → ℕ)
    (hdX_le_dE : ∀ i v, dX i v ≤ dE i v)
    (hdE_abs : ∀ i : Fin 4, ∀ v ∈ E i, |(dE i v : ℝ) - dbar| ≤ δE)
    (hd_del_le : ∀ i : Fin 4, ∀ v ∈ E i \ S i, dE i v - dX i v ≤ 9 * k)
    (hsum_dX : ∀ i : Fin 4, ∑ v ∈ E i \ S i, dX i v = ∑ v ∈ E 0 \ S 0, dX 0 v)
    (hHcard : ((∑ v ∈ E 0 \ S 0, dX 0 v : ℕ) : ℝ) / (((E 0).card - (S 0).card : ℕ) : ℝ) = d0)
    (hsum_del : ∀ i : Fin 4, ∑ v ∈ E i \ S i, ((dE i v - dX i v : ℕ) : ℝ) ≤ 9 * (k : ℝ) * (dbar + δE)) :
    let X := fun i => E i \ S i
    let mE := (E 0).card
    let mX := (E 0).card - (S 0).card
    let dmax := dbar + δE
    let S_eps : ℝ := 3 * (4 * (mE : ℝ) * δE ^ 2 +
      4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * dmax / (mX : ℝ)) ^ 2 +
      324 * (k : ℝ) ^ 2 * dmax)
    ∑ i : Fin 4, ∑ v ∈ X i, (1 - (dX i v : ℝ) / d0) ^ 2 ≤ S_eps / d0 ^ 2 := by
  intro X mE mX dmax S_eps
  have hXcard : ∀ i : Fin 4, (X i).card = mX := fun i => by
    change (E i \ S i).card = mX
    rw [Finset.card_sdiff_of_subset (hSE i), hEcard i, hScard i]
  have hmX_r : (0 : ℝ) < (mX : ℝ) := Nat.cast_pos.mpr hmX_pos
  have hmX_le_mE : mX ≤ mE := Nat.sub_le _ _
  have hdmax_pos : 0 < dmax := by linarith only [hd0_pos, hd0_le]
  have hdiff_d0 : |dbar - d0| ≤ δE + 9 * (k : ℝ) * dmax / (mX : ℝ) := by
    rw [abs_le]
    have hhi : d0 - dbar ≤ δE + 9 * (k : ℝ) * dmax / (mX : ℝ) := by
      have hnn : 0 ≤ 9 * (k : ℝ) * dmax / (mX : ℝ) := by positivity
      linarith only [hd0_le, hnn]
    have hlo : dbar - d0 ≤ δE + 9 * (k : ℝ) * dmax / (mX : ℝ) := by
      have hsum_split : ((∑ v ∈ X 0, dX 0 v : ℕ) : ℝ) =
          (∑ v ∈ X 0, (dE 0 v : ℝ)) - ∑ v ∈ X 0, ((dE 0 v - dX 0 v : ℕ) : ℝ) := by
        rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro v _
        rw [Nat.cast_sub (hdX_le_dE 0 v)]; ring
      have hsum_E_lo : (mX : ℝ) * (dbar - δE) ≤ ∑ v ∈ X 0, (dE 0 v : ℝ) := by
        rw [← hXcard 0]
        calc ((X 0).card : ℝ) * (dbar - δE) = ∑ _v ∈ X 0, (dbar - δE) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ X 0, (dE 0 v : ℝ) :=
              Finset.sum_le_sum (fun v hv => by
                have h := abs_le.mp (hdE_abs 0 v (Finset.mem_sdiff.mp hv).1)
                linarith only [h.1])
      have hcard_lo : (mX : ℝ) * (dbar - δE) - 9 * (k : ℝ) * dmax ≤ ((∑ v ∈ X 0, dX 0 v : ℕ) : ℝ) := by
        linarith only [hsum_split, hsum_E_lo, hsum_del 0]
      have hdiv_lo := (le_div_iff₀' hmX_r).mpr (show (mX : ℝ) * (dbar - δE - 9 * (k : ℝ) * dmax / (mX : ℝ)) ≤
        ((∑ v ∈ X 0, dX 0 v : ℕ) : ℝ) by
        have hmul_eq : (mX : ℝ) * (dbar - δE - 9 * (k : ℝ) * dmax / (mX : ℝ)) =
            (mX : ℝ) * (dbar - δE) - 9 * (k : ℝ) * dmax := by field_simp [hmX_r.ne']
        linarith only [hcard_lo, hmul_eq])
      rw [hHcard] at hdiv_lo
      linarith only [hdiv_lo]
    exact ⟨by linarith only [hhi], hlo⟩
  have hnum_le : ∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) ^ 2 ≤ S_eps := by
    have hpt : ∀ i : Fin 4, ∀ v ∈ X i, ((dX i v : ℝ) - d0) ^ 2 ≤
        3 * (((dE i v : ℝ) - dbar) ^ 2 + (dbar - d0) ^ 2 + ((dE i v - dX i v : ℕ) : ℝ) ^ 2) := by
      intro i v _
      have hsub : (dX i v : ℝ) - d0 = ((dE i v : ℝ) - dbar) + (dbar - d0) - ((dE i v - dX i v : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hdX_le_dE i v)]; ring
      rw [hsub]
      set a := (dE i v : ℝ) - dbar
      set b := dbar - d0
      set c := ((dE i v - dX i v : ℕ) : ℝ)
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
    calc ∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) ^ 2
        ≤ ∑ i : Fin 4, ∑ v ∈ X i,
            3 * (((dE i v : ℝ) - dbar) ^ 2 + (dbar - d0) ^ 2 + ((dE i v - dX i v : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun v hv => hpt i v hv))
      _ = 3 * ((∑ i : Fin 4, ∑ v ∈ X i, ((dE i v : ℝ) - dbar) ^ 2) +
               (∑ i : Fin 4, ∑ _v ∈ X i, (dbar - d0) ^ 2) +
               (∑ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ S_eps := by
          have h1 : ∑ i : Fin 4, ∑ v ∈ X i, ((dE i v : ℝ) - dbar) ^ 2 ≤ 4 * (mE : ℝ) * δE ^ 2 := by
            calc ∑ i : Fin 4, ∑ v ∈ X i, ((dE i v : ℝ) - dbar) ^ 2
                ≤ ∑ i : Fin 4, ∑ _v ∈ X i, δE ^ 2 := by
                  apply Finset.sum_le_sum; intro i _
                  apply Finset.sum_le_sum; intro v hv
                  have hab := abs_le.mp (hdE_abs i v (Finset.mem_sdiff.mp hv).1)
                  nlinarith only [hab.1, hab.2]
              _ = 4 * (mX : ℝ) * δE ^ 2 := by
                  simp_rw [Finset.sum_const, nsmul_eq_mul, hXcard, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin]
                  norm_num; ring
              _ ≤ 4 * (mE : ℝ) * δE ^ 2 := by
                  have hmle : (mX : ℝ) ≤ (mE : ℝ) := by exact_mod_cast hmX_le_mE
                  nlinarith only [hmle, sq_nonneg δE]
          have h2 : ∑ i : Fin 4, ∑ _v ∈ X i, (dbar - d0) ^ 2 ≤
              4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * dmax / (mX : ℝ)) ^ 2 := by
            have hsq : (dbar - d0) ^ 2 ≤ (δE + 9 * (k : ℝ) * dmax / (mX : ℝ)) ^ 2 := by
              rw [← sq_abs]
              have hnn : 0 ≤ δE + 9 * (k : ℝ) * dmax / (mX : ℝ) := by positivity
              nlinarith only [hdiff_d0, hnn, abs_nonneg (dbar - d0)]
            have hmle : (mX : ℝ) ≤ (mE : ℝ) := by exact_mod_cast hmX_le_mE
            simp_rw [Finset.sum_const, nsmul_eq_mul, hXcard, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin]
            norm_num
            nlinarith only [hsq, hmle, sq_nonneg (δE + 9 * (k : ℝ) * dmax / (mX : ℝ))]
          have h3 : ∑ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2 ≤
              324 * (k : ℝ) ^ 2 * dmax := by
            have hpart : ∀ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2 ≤
                81 * (k : ℝ) ^ 2 * dmax := by
              intro i
              calc ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2
                  ≤ ∑ v ∈ X i, (9 * (k : ℝ)) * ((dE i v - dX i v : ℕ) : ℝ) := by
                    apply Finset.sum_le_sum; intro v hv
                    have hle : ((dE i v - dX i v : ℕ) : ℝ) ≤ 9 * (k : ℝ) := by
                      exact_mod_cast hd_del_le i v hv
                    rw [sq]
                    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
                _ = (9 * (k : ℝ)) * ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) := by
                    rw [← Finset.mul_sum]
                _ ≤ (9 * (k : ℝ)) * (9 * (k : ℝ) * dmax) :=
                    mul_le_mul_of_nonneg_left (hsum_del i) (by positivity)
                _ = 81 * (k : ℝ) ^ 2 * dmax := by ring
            calc ∑ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2
                ≤ ∑ _i : Fin 4, (81 * (k : ℝ) ^ 2 * dmax) := Finset.sum_le_sum (fun i _ => hpart i)
              _ = 324 * (k : ℝ) ^ 2 * dmax := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
          have h_unused := hsum_dX
          simp only [S_eps]; linarith only [h1, h2, h3]
  have heq_eps : ∑ i : Fin 4, ∑ v ∈ X i, (1 - (dX i v : ℝ) / d0) ^ 2 =
      (∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) ^ 2) / d0 ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    field_simp [hd0_pos.ne']; ring
  rw [heq_eps]
  exact div_le_div_of_nonneg_right hnum_le (sq_nonneg d0)

private theorem frac_matching_of_quasirandom {n : ℕ} [NeZero n] (hn : Odd n)
    (E S : Fin 4 → Finset (ZMod n))
    (hSE : ∀ i, S i ⊆ E i)
    (hEcard : ∀ i, (E i).card = (E 0).card)
    (hScard : ∀ i, (S i).card = (S 0).card)
    {k : ℕ} (hSk : (S 0).card ≤ 3 * k)
    {dbar δE μ_c cdev wmax : ℝ}
    (hδE : 0 ≤ δE) (hμc : 0 ≤ μ_c) (hcdev : 0 ≤ cdev)
    (hdegE : ∀ i : Fin 4, ∀ v ∈ E i,
      |((Finset.univ.filter fun p : ZMod n × ZMod n =>
          pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) - dbar| ≤ δE)
    (hcodegE : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u ∈ E i, ∀ u' ∈ E i, u ≠ u' →
      |((Finset.univ.filter fun x : ZMod n =>
          x ∈ E j ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r) ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r)).card : ℝ) - μ_c| ≤ cdev)
    (hmX_pos : 0 < (E 0).card - (S 0).card)
    (hdmin_pos : 0 < dbar - δE - 9 * (k : ℝ))
    (hcoerc : 3 * Real.sqrt ((dbar + δE) + ((E 0).card : ℝ) * cdev) + 18 * (k : ℝ) +
        4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2)
    (hy_small : (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) +
        (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) *
          Real.sqrt (3 * (4 * ((E 0).card : ℝ) * δE ^ 2 +
            4 * ((E 0).card : ℝ) *
              (δE + 9 * (k : ℝ) * (dbar + δE) / (((E 0).card - (S 0).card : ℕ) : ℝ)) ^ 2 +
            324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤
        (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)))
    (hwmax : 3 / (2 * (dbar - δE - 9 * (k : ℝ))) ≤ wmax) :
    let X := fun i => E i \ S i
    ∃ w : ZMod n × ZMod n → ℝ,
      (∀ p, 0 ≤ w p ∧ w p ≤ wmax) ∧
      (∀ p, ¬ (∀ i : Fin 4, pi n i p ∈ X i) → w p = 0) ∧
      (∀ i : Fin 4, ∀ v ∈ X i, ∑ p ∈ Finset.univ.filter (fun p => pi n i p = v), w p = 1) := by
  intro X
  set mE := (E 0).card
  set mX := (E 0).card - (S 0).card
  set dmin := dbar - δE - 9 * (k : ℝ)
  set dmax := dbar + δE
  have hXcard : ∀ i : Fin 4, (X i).card = mX := by
    intro i
    change (E i \ S i).card = mX
    rw [Finset.card_sdiff_of_subset (hSE i), hEcard i, hScard i]
  have hmX_r : (0 : ℝ) < (mX : ℝ) := Nat.cast_pos.mpr hmX_pos
  have hmX_le_mE : mX ≤ mE := Nat.sub_le _ _
  have hdmax_pos : 0 < dmax := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  let E_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ i : Fin 4, pi n i p ∈ E i
  let H_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ i : Fin 4, pi n i p ∈ X i
  have hHsubE : H_edges ⊆ E_edges := by
    intro p hp
    simp only [H_edges, E_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i; exact (Finset.mem_sdiff.mp (hp i)).1
  let dE (i : Fin 4) (v : ZMod n) : ℕ := (E_edges.filter fun p => pi n i p = v).card
  let dX (i : Fin 4) (v : ZMod n) : ℕ := (H_edges.filter fun p => pi n i p = v).card
  have hdE_eq : ∀ i v, dE i v =
      (Finset.univ.filter fun p : ZMod n × ZMod n => pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card := by
    intro i v; unfold dE E_edges; congr 1; ext p; simp [and_comm]
  have hdX_le_dE : ∀ i v, dX i v ≤ dE i v := by
    intro i v; exact Finset.card_le_card (Finset.filter_subset_filter _ hHsubE)
  have hdE_bounds : ∀ i : Fin 4, ∀ v ∈ E i, dbar - δE ≤ (dE i v : ℝ) ∧ (dE i v : ℝ) ≤ dmax := by
    intro i v hv
    have h := abs_le.mp (hdegE i v hv)
    rw [← hdE_eq i v] at h
    exact ⟨by linarith, by linarith⟩
  have hbad_card : ∀ (i j : Fin 4), i ≠ j → ∀ (v : ZMod n),
      (E_edges.filter fun p => pi n i p = v ∧ pi n j p ∈ S j).card ≤ (S j).card := by
    intro i j hij v
    refine Finset.card_le_card_of_injOn (pi n j) (fun p hp => (Finset.mem_filter.mp hp).2.2) ?_
    intro p hp q hq hEq
    exact eq_of_pi_eq hn hij
      ((Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm) hEq
  have hd_del_le : ∀ i : Fin 4, ∀ v ∈ X i, dE i v - dX i v ≤ 9 * k := by
    intro i v hv
    have hsub : (E_edges.filter fun p => pi n i p = v) \ (H_edges.filter fun p => pi n i p = v) ⊆
        (Finset.univ.erase i).biUnion fun j =>
          E_edges.filter fun p => pi n i p = v ∧ pi n j p ∈ S j := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpE, hpH⟩
      rcases Finset.mem_filter.mp hpE with ⟨hpE', hpi⟩
      have hpnotH : p ∉ H_edges := fun h => hpH (Finset.mem_filter.mpr ⟨h, hpi⟩)
      simp only [H_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hpnotH
      push Not at hpnotH
      rcases hpnotH with ⟨j, hj⟩
      have hpEj : pi n j p ∈ E j := (Finset.mem_filter.mp hpE').2 j
      have hpSj : pi n j p ∈ S j := by
        by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨hpEj, hnot⟩)
      have hji : j ≠ i := by
        rintro rfl; rw [hpi] at hpSj; exact (Finset.mem_sdiff.mp hv).2 hpSj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨hpE', hpi, hpSj⟩⟩
    have hcard_sdiff : ((E_edges.filter fun p => pi n i p = v) \
        (H_edges.filter fun p => pi n i p = v)).card = dE i v - dX i v := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hHsubE)]
    rw [← hcard_sdiff]
    calc ((E_edges.filter fun p => pi n i p = v) \ (H_edges.filter fun p => pi n i p = v)).card
        ≤ ((Finset.univ.erase i).biUnion fun j =>
            E_edges.filter fun p => pi n i p = v ∧ pi n j p ∈ S j).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, (E_edges.filter fun p => pi n i p = v ∧ pi n j p ∈ S j).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (S j).card := by
            apply Finset.sum_le_sum; intro j hj
            exact hbad_card i j (Finset.mem_erase.mp hj).1.symm v
      _ = 3 * (S 0).card := by
            simp_rw [hScard]
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
            norm_num
      _ ≤ 9 * k := by omega
  have hdX_bounds : ∀ i : Fin 4, ∀ v ∈ X i, dmin ≤ (dX i v : ℝ) ∧ (dX i v : ℝ) ≤ dmax := by
    intro i v hv
    have hvE : v ∈ E i := (Finset.mem_sdiff.mp hv).1
    have hE := hdE_bounds i v hvE
    have hle : dX i v ≤ dE i v := hdX_le_dE i v
    have hdel_r : (dE i v : ℝ) - (dX i v : ℝ) ≤ 9 * (k : ℝ) := by
      rw [← Nat.cast_sub hle]; exact_mod_cast hd_del_le i v hv
    have hle_r : (dX i v : ℝ) ≤ (dE i v : ℝ) := by exact_mod_cast hle
    exact ⟨by linarith, by linarith⟩
  have hsum_dX : ∀ i : Fin 4, ∑ v ∈ X i, dX i v = H_edges.card := by
    intro i
    simp only [dX]
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨v, _, hpH, _⟩; exact hpH
      · intro hpH; exact ⟨pi n i p, (Finset.mem_filter.mp hpH).2 i, hpH, rfl⟩
    · intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact huv ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  set d0 : ℝ := (H_edges.card : ℝ) / (mX : ℝ)
  have hd0_bounds : dmin ≤ d0 ∧ d0 ≤ dmax := by
    have hsum_r : ∑ v ∈ X 0, (dX 0 v : ℝ) = (H_edges.card : ℝ) := by exact_mod_cast hsum_dX 0
    have hlo : (mX : ℝ) * dmin ≤ (H_edges.card : ℝ) := by
      rw [← hsum_r, ← hXcard 0]
      calc ((X 0).card : ℝ) * dmin = ∑ _v ∈ X 0, dmin := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ X 0, (dX 0 v : ℝ) := Finset.sum_le_sum (fun v hv => (hdX_bounds 0 v hv).1)
    have hhi : (H_edges.card : ℝ) ≤ (mX : ℝ) * dmax := by
      rw [← hsum_r, ← hXcard 0]
      calc ∑ v ∈ X 0, (dX 0 v : ℝ) ≤ ∑ _v ∈ X 0, dmax :=
            Finset.sum_le_sum (fun v hv => (hdX_bounds 0 v hv).2)
        _ = ((X 0).card : ℝ) * dmax := by rw [Finset.sum_const, nsmul_eq_mul]
    exact ⟨(le_div_iff₀ hmX_r).mpr (by linarith), (div_le_iff₀ hmX_r).mpr (by linarith)⟩
  have hd0_pos : 0 < d0 := lt_of_lt_of_le hdmin_pos hd0_bounds.1
  have hsum_del : ∀ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ≤ 9 * (k : ℝ) * dmax := by
    intro i
    let Dset : Finset (ZMod n × ZMod n) := (E_edges.filter fun p => pi n i p ∈ X i) \ H_edges
    have hDcard : Dset.card = ∑ v ∈ X i, (dE i v - dX i v) := by
      have hbi : Dset = (X i).biUnion fun v =>
          (E_edges.filter fun p => pi n i p = v) \ (H_edges.filter fun p => pi n i p = v) := by
        ext p; simp only [Dset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨hpE, hpX⟩, hpH⟩
          exact ⟨pi n i p, hpX, ⟨hpE, rfl⟩, fun h => hpH h.1⟩
        · rintro ⟨v, hv, ⟨hpE, hpi⟩, hpH⟩
          exact ⟨⟨hpE, hpi ▸ hv⟩, fun h => hpH ⟨h, hpi⟩⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro v _
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hHsubE)]
      · intro u _ v _ huv
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact huv ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hp1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp2).1).2)
    have hDsub : Dset ⊆ (Finset.univ.erase i).biUnion fun j =>
        (S j).biUnion fun s => E_edges.filter fun p => pi n j p = s := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpEX, hpH⟩
      rcases Finset.mem_filter.mp hpEX with ⟨hpE, hpXi⟩
      simp only [H_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hpH
      push Not at hpH
      rcases hpH with ⟨j, hj⟩
      have hpEj : pi n j p ∈ E j := (Finset.mem_filter.mp hpE).2 j
      have hpSj : pi n j p ∈ S j := by
        by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨hpEj, hnot⟩)
      have hji : j ≠ i := by rintro rfl; exact (Finset.mem_sdiff.mp hpXi).2 hpSj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_biUnion.mpr ⟨pi n j p, hpSj, Finset.mem_filter.mpr ⟨hpE, rfl⟩⟩⟩
    have hDle_nat : ∑ v ∈ X i, (dE i v - dX i v) ≤ ∑ j ∈ Finset.univ.erase i, ∑ s ∈ S j, dE j s := by
      rw [← hDcard]
      calc Dset.card
          ≤ ((Finset.univ.erase i).biUnion fun j =>
              (S j).biUnion fun s => E_edges.filter fun p => pi n j p = s).card :=
            Finset.card_le_card hDsub
        _ ≤ ∑ j ∈ Finset.univ.erase i,
              ((S j).biUnion fun s => E_edges.filter fun p => pi n j p = s).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ s ∈ S j, dE j s :=
            Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le)
    have hDle_r : ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.univ.erase i, ∑ s ∈ S j, (dE j s : ℝ) := by exact_mod_cast hDle_nat
    calc ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.univ.erase i, ∑ s ∈ S j, (dE j s : ℝ) := hDle_r
      _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ _s ∈ S j, dmax :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun s hs => (hdE_bounds j s (hSE j hs)).2))
      _ = 3 * ((S 0).card : ℝ) * dmax := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, hScard]
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          norm_num; ring
      _ ≤ 9 * (k : ℝ) * dmax := by
          have hSk_r : ((S 0).card : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hSk
          nlinarith [hdmax_pos]
  let U : Submodule ℝ (Fin 4 → ZMod n → ℝ) :=
    { carrier := {y | (∀ i v, v ∉ X i → y i v = 0) ∧
        (∀ i j : Fin 4, ∑ v ∈ X i, y i v = ∑ v ∈ X j, y j v)}
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => by simp⟩
      add_mem' := fun {x y} hx hy =>
        ⟨fun i v hv => by simp [hx.1 i v hv, hy.1 i v hv],
         fun i j => by simp only [Pi.add_apply, Finset.sum_add_distrib, hx.2 i j, hy.2 i j]⟩
      smul_mem' := fun c {x} hx =>
        ⟨fun i v hv => by simp [hx.1 i v hv],
         fun i j => by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2 i j]⟩ }
  let AT (y : Fin 4 → ZMod n → ℝ) (p : ZMod n × ZMod n) : ℝ := ∑ i : Fin 4, y i (pi n i p)
  let MopFun (y : Fin 4 → ZMod n → ℝ) : Fin 4 → ZMod n → ℝ :=
    fun i v => if v ∈ X i then ∑ p ∈ H_edges.filter (fun p => pi n i p = v), AT y p else 0
  have hMop_mem : ∀ y, MopFun y ∈ U := by
    intro y
    refine ⟨fun i v hv => by simp [MopFun, hv], fun i j => ?_⟩
    have hpart : ∀ r : Fin 4, ∑ v ∈ X r, MopFun y r v = ∑ p ∈ H_edges, AT y p := by
      intro r
      have h1 : ∑ v ∈ X r, MopFun y r v =
          ∑ v ∈ X r, ∑ p ∈ H_edges.filter (fun p => pi n r p = v), AT y p :=
        Finset.sum_congr rfl (fun v hv => by simp [MopFun, hv])
      rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (g := pi n r) (t := X r)
        (by intro p hp; exact (Finset.mem_filter.mp hp).2 r) _
    rw [hpart i, hpart j]
  let M_lin : U →ₗ[ℝ] U :=
    { toFun := fun y => ⟨MopFun y.1, hMop_mem y.1⟩
      map_add' := fun x y => by
        ext i v; simp only [MopFun, AT, Submodule.coe_add, Pi.add_apply]
        by_cases hv : v ∈ X i
        · simp only [hv, ↓reduceIte, Finset.sum_add_distrib]
        · simp [hv]
      map_smul' := fun c x => by
        ext i v; simp only [MopFun, AT, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        by_cases hv : v ∈ X i
        · simp only [hv, ↓reduceIte, ← Finset.mul_sum]
        · simp [hv] }
  have hquad_eq : ∀ y : Fin 4 → ZMod n → ℝ,
      ∑ i : Fin 4, ∑ v ∈ X i, y i v * MopFun y i v = ∑ p ∈ H_edges, (AT y p) ^ 2 := by
    intro y
    have hstep : ∀ i : Fin 4,
        ∑ v ∈ X i, y i v * MopFun y i v = ∑ p ∈ H_edges, y i (pi n i p) * AT y p := by
      intro i
      calc ∑ v ∈ X i, y i v * MopFun y i v
          = ∑ v ∈ X i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y i (pi n i p) * AT y p := by
            apply Finset.sum_congr rfl; intro v hv
            simp only [MopFun, hv, ↓reduceIte, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p hp
            rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p ∈ H_edges, y i (pi n i p) * AT y p :=
            Finset.sum_fiberwise_of_maps_to (g := pi n i) (t := X i)
              (by intro p hp; exact (Finset.mem_filter.mp hp).2 i) _
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_mul]; unfold AT; ring
  have hcoerc_U : ∀ y ∈ U,
      (dmin / 2) * (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤
        ∑ i : Fin 4, ∑ v ∈ X i, y i v * MopFun y i v := by
    intro y hy
    rw [hquad_eq y]
    have hHcard_eq : (H_edges.card : ℝ) = (mX : ℝ) * d0 := by
      simp only [d0]; field_simp [hmX_r.ne']
    have hdE_b : ∀ i : Fin 4, ∀ v ∈ E i,
        dbar - δE ≤ ((Finset.univ.filter fun p : ZMod n × ZMod n =>
          pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) ∧
        ((Finset.univ.filter fun p : ZMod n × ZMod n =>
          pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) ≤ dbar + δE := by
      intro i v hv; rw [← hdE_eq i v]; exact hdE_bounds i v hv
    exact coercivity_on_U hn E S hSE hEcard hScard hSk hδE hμc hcdev hmX_pos hdmin_pos
      hdE_b hcodegE hdX_bounds hd0_bounds hHcard_eq hcoerc y hy.2
  have hM_inj : Function.Injective M_lin := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hzero : ∑ i : Fin 4, ∑ v ∈ X i, y.1 i v * MopFun y.1 i v = 0 := by
      have hcoe : MopFun y.1 = 0 := congrArg Subtype.val hy
      simp [hcoe]
    have hle := hcoerc_U y.1 y.2
    rw [hzero] at hle
    have hsum_zero : ∑ i : Fin 4, ∑ v ∈ X i, y.1 i v ^ 2 = 0 := by
      have hnonneg : 0 ≤ ∑ i : Fin 4, ∑ v ∈ X i, y.1 i v ^ 2 :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => sq_nonneg _))
      nlinarith only [hle, hdmin_pos, hnonneg]
    ext i v
    by_cases hv : v ∈ X i
    · have hi0 : ∑ u ∈ X i, y.1 i u ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
          Finset.sum_nonneg (fun u _ => sq_nonneg _))).mp hsum_zero i (Finset.mem_univ i)
      have hv0 : y.1 i v ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg _)).mp hi0 v hv
      exact sq_eq_zero_iff.mp hv0
    · exact y.2.1 i v hv
  have hM_surj : Function.Surjective M_lin := LinearMap.surjective_of_injective hM_inj
  let neg_eps : Fin 4 → ZMod n → ℝ := fun i v => if v ∈ X i then 1 - (dX i v : ℝ) / d0 else 0
  have hneg_eps_mem : neg_eps ∈ U := by
    refine ⟨fun i v hv => by simp [neg_eps, hv], fun i j => ?_⟩
    have hzero : ∀ r : Fin 4, ∑ v ∈ X r, neg_eps r v = 0 := by
      intro r
      calc ∑ v ∈ X r, neg_eps r v
          = ∑ v ∈ X r, (1 - (dX r v : ℝ) / d0) :=
            Finset.sum_congr rfl (fun v hv => by simp [neg_eps, hv])
        _ = ((X r).card : ℝ) - (∑ v ∈ X r, (dX r v : ℝ)) / d0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
        _ = (mX : ℝ) - (H_edges.card : ℝ) / d0 := by
            rw [hXcard r]; congr 2; exact_mod_cast hsum_dX r
        _ = 0 := by
            have hHpos : (0 : ℝ) < (H_edges.card : ℝ) := by
              have h1 : (H_edges.card : ℝ) = (mX : ℝ) * d0 := by simp only [d0]; field_simp [hmX_r.ne']
              rw [h1]; exact mul_pos hmX_r hd0_pos
            simp only [d0]; field_simp [hmX_r.ne', hHpos.ne']; ring
    rw [hzero i, hzero j]
  rcases hM_surj ⟨neg_eps, hneg_eps_mem⟩ with ⟨⟨y, hyU⟩, hMy⟩
  have hMy_eq : MopFun y = neg_eps := congrArg Subtype.val hMy
  set S_eps : ℝ := 3 * (4 * (mE : ℝ) * δE ^ 2 +
    4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * dmax / (mX : ℝ)) ^ 2 +
    324 * (k : ℝ) ^ 2 * dmax)
  have heps_sq_bound : ∑ i : Fin 4, ∑ v ∈ X i, neg_eps i v ^ 2 ≤ S_eps / d0 ^ 2 := by
    have hsum_eq : ∑ i : Fin 4, ∑ v ∈ X i, neg_eps i v ^ 2 =
        ∑ i : Fin 4, ∑ v ∈ X i, (1 - (dX i v : ℝ) / d0) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v hv => by simp only [neg_eps, hv, ↓reduceIte]))
    rw [hsum_eq]
    have hdE_abs : ∀ i : Fin 4, ∀ v ∈ E i, |(dE i v : ℝ) - dbar| ≤ δE := by
      intro i v hv; rw [hdE_eq i v]; exact hdegE i v hv
    have hsum_dX_eq : ∀ i : Fin 4, ∑ v ∈ E i \ S i, dX i v = ∑ v ∈ E 0 \ S 0, dX 0 v := fun i => by
      rw [hsum_dX i, hsum_dX 0]
    have hHcard_d0 : ((∑ v ∈ E 0 \ S 0, dX 0 v : ℕ) : ℝ) / (((E 0).card - (S 0).card : ℕ) : ℝ) = d0 := by
      rw [hsum_dX 0]
    exact eps_sq_bound_aux E S hSE hEcard hScard hδE hmX_pos hd0_pos hd0_bounds.2 dE dX
      hdX_le_dE hdE_abs hd_del_le hsum_dX_eq hHcard_d0 hsum_del
  have hy_norm2 : Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤
      (2 / dmin) * (Real.sqrt S_eps / d0) := by
    set ny := Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2)
    set neps := Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, neg_eps i v ^ 2)
    have hny_sq : ny ^ 2 = ∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => sq_nonneg _)))
    have hcs_y_eps : ∑ i : Fin 4, ∑ v ∈ X i, y i v * neg_eps i v ≤ ny * neps := by
      have hpart : ∀ i : Fin 4, ∑ v ∈ X i, y i v * neg_eps i v ≤
          Real.sqrt (∑ v ∈ X i, y i v ^ 2) * Real.sqrt (∑ v ∈ X i, neg_eps i v ^ 2) :=
        fun i => Real.sum_mul_le_sqrt_mul_sqrt (X i) (y i) (neg_eps i)
      calc ∑ i : Fin 4, ∑ v ∈ X i, y i v * neg_eps i v
          ≤ ∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y i v ^ 2) *
              Real.sqrt (∑ v ∈ X i, neg_eps i v ^ 2) :=
            Finset.sum_le_sum (fun i _ => hpart i)
        _ ≤ Real.sqrt (∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y i v ^ 2) ^ 2) *
            Real.sqrt (∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, neg_eps i v ^ 2) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = ny * neps := by
            congr 2
            · apply Finset.sum_congr rfl; intro i _
              exact Real.sq_sqrt (Finset.sum_nonneg (fun v _ => sq_nonneg _))
            · apply Finset.sum_congr rfl; intro i _
              exact Real.sq_sqrt (Finset.sum_nonneg (fun v _ => sq_nonneg _))
    have hco := hcoerc_U y hyU
    rw [hMy_eq, ← hny_sq] at hco
    have hneps_le : neps ≤ Real.sqrt S_eps / d0 := by
      calc neps ≤ Real.sqrt (S_eps / d0 ^ 2) := Real.sqrt_le_sqrt heps_sq_bound
        _ = Real.sqrt S_eps / Real.sqrt (d0 ^ 2) := Real.sqrt_div (by positivity) _
        _ = Real.sqrt S_eps / d0 := by rw [Real.sqrt_sq hd0_pos.le]
    have hny_le_neps : ny ≤ (2 / dmin) * neps := by
      by_cases hny0 : ny = 0
      · rw [hny0]; positivity
      · have hny_pos : 0 < ny := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hny0)
        have h1 : (dmin / 2) * ny ≤ neps := by nlinarith only [hco, hcs_y_eps, hny_pos]
        have h2 : ny ≤ neps / (dmin / 2) := (le_div_iff₀' (by positivity)).mpr h1
        have h3 : neps / (dmin / 2) = (2 / dmin) * neps := by field_simp [hdmin_pos.ne']
        linarith only [h2, h3]
    exact le_trans hny_le_neps (mul_le_mul_of_nonneg_left hneps_le (by positivity))
  have hy_pt : ∀ i : Fin 4, ∀ v ∈ X i, |y i v| ≤ 1 / (8 * d0) := by
    intro i v hv
    have hMy_pt : ∀ r : Fin 4, ∀ u ∈ X r,
        ∑ p ∈ (Finset.univ.filter fun p : ZMod n × ZMod n => ∀ j : Fin 4, pi n j p ∈ X j).filter
          (fun p => pi n r p = u), (∑ j : Fin 4, y j (pi n j p)) =
        1 - (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ j : Fin 4, pi n j p ∈ X j).filter
          fun p => pi n r p = u).card : ℝ) / d0 := by
      intro r u hu
      have h1 : MopFun y r u = neg_eps r u := congrFun (congrFun hMy_eq r) u
      simpa only [MopFun, neg_eps, hu, ↓reduceIte, AT] using h1
    exact pt_bound_of_l2 hn X hδE hdmin_pos hd0_bounds hdX_bounds y hMy_pt hy_norm2 hy_small i v hv
  refine ⟨fun p => if p ∈ H_edges then 1 / d0 + AT y p else 0, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ H_edges
    · simp only [hp, ↓reduceIte]
      have hpX := (Finset.mem_filter.mp hp).2
      have hAT_abs : |AT y p| ≤ 1 / (2 * d0) := by
        unfold AT
        calc |∑ i : Fin 4, y i (pi n i p)|
            ≤ ∑ i : Fin 4, |y i (pi n i p)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 4, (1 / (8 * d0)) := Finset.sum_le_sum (fun i _ => hy_pt i (pi n i p) (hpX i))
          _ = 1 / (2 * d0) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
      have hAT_bounds := abs_le.mp hAT_abs
      constructor
      · have hpos2 : 0 ≤ 1 / (2 * d0) := by positivity
        have heq1 : 1 / d0 - 1 / (2 * d0) = 1 / (2 * d0) := by ring
        linarith only [hAT_bounds.1, hpos2, heq1]
      · have h32 : 3 / (2 * d0) ≤ 3 / (2 * dmin) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hd0_bounds.1])
        have heq2 : 1 / d0 + 1 / (2 * d0) = 3 / (2 * d0) := by ring
        linarith only [hAT_bounds.2, h32, hwmax, heq2]
    · simp only [hp, ↓reduceIte]
      exact ⟨le_rfl, le_trans (by positivity) hwmax⟩
  · intro p hp
    have hnot : p ∉ H_edges := by
      simp only [H_edges, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
    simp [hnot]
  · intro i v hv
    have hfilt : ∑ p ∈ Finset.univ.filter (fun p => pi n i p = v),
          (if p ∈ H_edges then 1 / d0 + AT y p else 0) =
        ∑ p ∈ H_edges.filter (fun p => pi n i p = v), (1 / d0 + AT y p) := by
      rw [← Finset.sum_filter]
      congr 1; ext p; simp [and_comm]
    rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hMop_v : ∑ p ∈ H_edges.filter (fun p => pi n i p = v), AT y p = 1 - (dX i v : ℝ) / d0 := by
      have h1 : MopFun y i v = neg_eps i v := congrFun (congrFun hMy_eq i) v
      simpa only [MopFun, neg_eps, hv, ↓reduceIte] using h1
    rw [hMop_v]
    change (dX i v : ℝ) * (1 / d0) + (1 - (dX i v : ℝ) / d0) = 1
    ring


/- === Section 4: Probabilistic Existence of Quasirandom Outer Reserve === -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {F : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion F, f x ≤ ∑ a ∈ s, ∑ x ∈ F a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf) (add_le_add le_rfl ih)

private lemma card_abs_sub_le_of_sdiff {α : Type*} [DecidableEq α]
    {S T : Finset α} {K : ℕ} (h1 : (S \ T).card ≤ K) (h2 : (T \ S).card ≤ K) :
    |(S.card : ℝ) - (T.card : ℝ)| ≤ (K : ℝ) := by
  have hST : S.card ≤ T.card + K := by
    have hsub : S ⊆ T ∪ (S \ T) := by
      intro x hx
      by_cases hxt : x ∈ T
      · exact Finset.mem_union_left _ hxt
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxt⟩)
    calc S.card ≤ (T ∪ (S \ T)).card := Finset.card_le_card hsub
      _ ≤ T.card + (S \ T).card := Finset.card_union_le _ _
      _ ≤ T.card + K := Nat.add_le_add_left h1 _
  have hTS : T.card ≤ S.card + K := by
    have hsub : T ⊆ S ∪ (T \ S) := by
      intro x hx
      by_cases hxs : x ∈ S
      · exact Finset.mem_union_left _ hxs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxs⟩)
    calc T.card ≤ (S ∪ (T \ S)).card := Finset.card_le_card hsub
      _ ≤ S.card + (T \ S).card := Finset.card_union_le _ _
      _ ≤ S.card + K := Nat.add_le_add_left h2 _
  have h1r : (S.card : ℝ) ≤ (T.card : ℝ) + (K : ℝ) := by exact_mod_cast hST
  have h2r : (T.card : ℝ) ≤ (S.card : ℝ) + (K : ℝ) := by exact_mod_cast hTS
  rw [abs_le]
  exact ⟨by linarith only [h2r], by linarith only [h1r]⟩

private lemma adjust_finset_card {n : ℕ} [NeZero n]
    (B A0 : Finset (ZMod n)) {t mE : ℕ} {δ : ℝ}
    (hdisj : Disjoint A0 B) (hB : B.card = t) (hmE : mE ≤ n - t)
    (hdev : |(A0.card : ℝ) - (mE : ℝ)| ≤ δ) :
    ∃ A : Finset (ZMod n),
      Disjoint A B ∧ A.card = mE ∧ (((A \ A0) ∪ (A0 \ A)).card : ℝ) ≤ δ := by
  by_cases hle : A0.card ≤ mE
  · let R : Finset (ZMod n) := (Finset.univ \ B) \ A0
    have hA0sub : A0 ⊆ Finset.univ \ B := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩
    have hRcard : R.card = (n - t) - A0.card := by
      rw [Finset.card_sdiff_of_subset hA0sub, Finset.card_sdiff_of_subset (Finset.subset_univ B),
        Finset.card_univ, ZMod.card, hB]
    have hd_le : mE - A0.card ≤ R.card := by omega
    rcases Finset.exists_subset_card_eq hd_le with ⟨C, hCR, hCcard⟩
    have hCdisjA0 : Disjoint C A0 := by
      rw [Finset.disjoint_left]
      intro x hxC hxA0
      exact (Finset.mem_sdiff.mp (hCR hxC)).2 hxA0
    have hCdisjB : Disjoint C B := by
      rw [Finset.disjoint_left]
      intro x hxC hxB
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hCR hxC)).1).2 hxB
    refine ⟨A0 ∪ C, Finset.disjoint_union_left.mpr ⟨hdisj, hCdisjB⟩, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hCdisjA0.symm, hCcard]; omega
    · have h1 : (A0 ∪ C) \ A0 = C := Finset.union_sdiff_cancel_left hCdisjA0.symm
      have h2 : A0 \ (A0 ∪ C) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
      rw [h1, h2, Finset.union_empty, hCcard]
      have hcast : ((mE - A0.card : ℕ) : ℝ) = (mE : ℝ) - (A0.card : ℝ) := Nat.cast_sub hle
      rw [hcast]
      have habs := abs_le.mp hdev
      linarith only [habs.1]
  · push Not at hle
    rcases Finset.exists_subset_card_eq (Nat.le_of_lt hle) with ⟨A, hAA0, hAcard⟩
    refine ⟨A, Finset.disjoint_of_subset_left hAA0 hdisj, hAcard, ?_⟩
    have h1 : A \ A0 = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hAA0
    rw [h1, Finset.empty_union, Finset.card_sdiff_of_subset hAA0, hAcard]
    have hcast : ((A0.card - mE : ℕ) : ℝ) = (A0.card : ℝ) - (mE : ℝ) := Nat.cast_sub (Nat.le_of_lt hle)
    rw [hcast]
    have habs := abs_le.mp hdev
    linarith only [habs.2]

private lemma deg_perturbation_bound {n : ℕ} [NeZero n] (hn : Odd n)
    (diff : Fin 4 → Finset (ZMod n))
    (P1 P2 : Fin 4 → ZMod n → Prop) [∀ j, DecidablePred (P1 j)] [∀ j, DecidablePred (P2 j)]
    (hagree : ∀ j : Fin 4, ∀ w : ZMod n, w ∉ diff j → (P1 j w ↔ P2 j w))
    (i : Fin 4) (v : ZMod n) :
    |((Finset.univ.filter fun q : ZMod n × ZMod n =>
        pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → P1 j (pi n j q)).card : ℝ) -
     ((Finset.univ.filter fun q : ZMod n × ZMod n =>
        pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → P2 j (pi n j q)).card : ℝ)| ≤
      ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ) := by
  let S1 := Finset.univ.filter fun q : ZMod n × ZMod n =>
    pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → P1 j (pi n j q)
  let S2 := Finset.univ.filter fun q : ZMod n × ZMod n =>
    pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → P2 j (pi n j q)
  have hbad : ∀ (Q1 Q2 : Fin 4 → ZMod n → Prop)
      [∀ j, DecidablePred (Q1 j)] [∀ j, DecidablePred (Q2 j)],
      (∀ j w, w ∉ diff j → (Q1 j w ↔ Q2 j w)) →
      ((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → Q1 j (pi n j q)) \
       (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → Q2 j (pi n j q))).card ≤
        ∑ j ∈ Finset.univ.erase i, (diff j).card := by
    intro Q1 Q2 _ _ hQ
    have hsub :
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → Q1 j (pi n j q)) \
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → Q2 j (pi n j q)) ⊆
        (Finset.univ.erase i).biUnion fun j =>
          Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v ∧ pi n j q ∈ diff j := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hq1, hq2⟩
      rcases (Finset.mem_filter.mp hq1).2 with ⟨hqi, hQ1⟩
      have hnotQ2 : ¬ ∀ j : Fin 4, j ≠ i → Q2 j (pi n j q) := fun h =>
        hq2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi, h⟩)
      push Not at hnotQ2
      rcases hnotQ2 with ⟨j, hji, hnj⟩
      have hjdiff : pi n j q ∈ diff j := by
        by_contra hnd
        exact hnj ((hQ j (pi n j q) hnd).mp (hQ1 j hji))
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi, hjdiff⟩⟩
    calc _ ≤ ((Finset.univ.erase i).biUnion fun j =>
            Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v ∧ pi n j q ∈ diff j).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i,
            (Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v ∧ pi n j q ∈ diff j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (diff j).card := by
          apply Finset.sum_le_sum; intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          refine Finset.card_le_card_of_injOn (pi n j)
            (fun q hq => (Finset.mem_filter.mp hq).2.2) ?_
          intro q1 hq1 q2 hq2 hEq
          exact eq_of_pi_eq hn hji.symm
            ((Finset.mem_filter.mp hq1).2.1.trans (Finset.mem_filter.mp hq2).2.1.symm) hEq
  have h1 := hbad P1 P2 hagree
  have h2 := hbad P2 P1 (fun j w hw => (hagree j w hw).symm)
  have hcast : ((∑ j ∈ Finset.univ.erase i, (diff j).card : ℕ) : ℝ) =
      ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ) := by push_cast; rfl
  rw [← hcast]
  exact card_abs_sub_le_of_sdiff h1 h2

private lemma codeg_perturbation_bound {n : ℕ} [NeZero n] (hn : Odd n)
    (E E0 diff : Fin 4 → Finset (ZMod n))
    (hagree : ∀ r : Fin 4, ∀ w : ZMod n, w ∉ diff r → (w ∈ E r ↔ w ∈ E0 r))
    (i j : Fin 4) (hij : i ≠ j) (u u' : ZMod n) :
    let R := (Finset.univ.erase i).erase j
    |((Finset.univ.filter fun x : ZMod n =>
        x ∈ E j ∧ ∀ r ∈ R,
          pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r ∧
          pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r).card : ℝ) -
     ((Finset.univ.filter fun x : ZMod n =>
        x ∈ E0 j ∧ ∀ r ∈ R,
          pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 r ∧
          pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 r).card : ℝ)| ≤
      ((diff j).card : ℝ) + ∑ r ∈ R, (2 * ((diff r).card : ℝ)) := by
  intro R
  let K : ℕ := (diff j).card + ∑ r ∈ R, (2 * (diff r).card)
  have hbad : ∀ (F1 F2 : Fin 4 → Finset (ZMod n)),
      (∀ r w, w ∉ diff r → (w ∈ F1 r ↔ w ∈ F2 r)) →
      ((Finset.univ.filter fun x : ZMod n =>
          x ∈ F1 j ∧ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F1 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F1 r) \
       (Finset.univ.filter fun x : ZMod n =>
          x ∈ F2 j ∧ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F2 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F2 r)).card ≤ K := by
    intro F1 F2 hF
    let A1 := diff j
    let A2 := R.biUnion fun r =>
      (Finset.univ.filter fun x : ZMod n => pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ diff r) ∪
      (Finset.univ.filter fun x : ZMod n => pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ diff r)
    have hsub :
        (Finset.univ.filter fun x : ZMod n =>
          x ∈ F1 j ∧ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F1 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F1 r) \
        (Finset.univ.filter fun x : ZMod n =>
          x ∈ F2 j ∧ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F2 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F2 r) ⊆ A1 ∪ A2 := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
      rcases (Finset.mem_filter.mp hx1).2 with ⟨hxj, hxr⟩
      by_cases hxd : x ∈ diff j
      · exact Finset.mem_union_left _ hxd
      · refine Finset.mem_union_right _ ?_
        have hxj2 : x ∈ F2 j := (hF j x hxd).mp hxj
        have hnot : ¬ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F2 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F2 r := fun h =>
          hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj2, h⟩)
        push Not at hnot
        rcases hnot with ⟨r, hr, hfail⟩
        refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
        by_cases h1d : pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ diff r
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1d⟩)
        · refine Finset.mem_union_right _ ?_
          have h1ok : pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F2 r :=
            (hF r _ h1d).mp (hxr r hr).1
          have h2no : pi n r ((pairEquiv hn i j hij).symm (u', x)) ∉ F2 r := hfail h1ok
          have h2d : pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ diff r := by
            by_contra hnd
            exact h2no ((hF r _ hnd).mp (hxr r hr).2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2d⟩
    have hA2le : A2.card ≤ ∑ r ∈ R, (2 * (diff r).card) := by
      calc A2.card
          ≤ ∑ r ∈ R,
              ((Finset.univ.filter fun x : ZMod n => pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ diff r) ∪
               (Finset.univ.filter fun x : ZMod n => pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ diff r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ R, (2 * (diff r).card) := by
            apply Finset.sum_le_sum; intro r hr
            have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
            have hle_u : ∀ w : ZMod n,
                (Finset.univ.filter fun x : ZMod n =>
                  pi n r ((pairEquiv hn i j hij).symm (w, x)) ∈ diff r).card ≤ (diff r).card := by
              intro w
              refine Finset.card_le_card_of_injOn (projEquiv hn i j r hij hir w)
                (fun x hx => (Finset.mem_filter.mp hx).2) ?_
              intro x1 _ x2 _ hEq
              exact (projEquiv hn i j r hij hir w).injective hEq
            have hu1 := hle_u u
            have hu2 := hle_u u'
            calc _ ≤ (Finset.univ.filter fun x : ZMod n =>
                    pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ diff r).card +
                  (Finset.univ.filter fun x : ZMod n =>
                    pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ diff r).card :=
                  Finset.card_union_le _ _
              _ ≤ (diff r).card + (diff r).card := add_le_add hu1 hu2
              _ = 2 * (diff r).card := by ring
    calc _ ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
      _ ≤ A1.card + A2.card := Finset.card_union_le _ _
      _ ≤ K := add_le_add le_rfl hA2le
  have h1 := hbad E E0 hagree
  have h2 := hbad E0 E (fun r w hw => (hagree r w hw).symm)
  have hcast : (K : ℝ) = ((diff j).card : ℝ) + ∑ r ∈ R, (2 * ((diff r).card : ℝ)) := by
    simp only [K]; push_cast; rfl
  rw [← hcast]
  exact card_abs_sub_le_of_sdiff h1 h2

private lemma card_fiber_pi {n : ℕ} [NeZero n] (hn : Odd n) (i : Fin 4) (v : ZMod n) :
    (Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v).card = n := by
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have hcard : (Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v).card =
      (Finset.univ : Finset (ZMod n)).card := by
    refine Finset.card_bij (fun q _ => pi n (i + 1) q) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro q1 hq1 q2 hq2 hEq
      exact eq_of_pi_eq hn hij
        ((Finset.mem_filter.mp hq1).2.trans (Finset.mem_filter.mp hq2).2.symm) hEq
    · intro x _
      exact ⟨(pairEquiv hn i (i + 1) hij).symm (v, x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pi_pairEquiv_symm_fst hn i (i + 1) hij v x⟩,
        pi_pairEquiv_symm_snd hn i (i + 1) hij v x⟩
  rw [hcard, Finset.card_univ, ZMod.card]

private lemma prob_bad_size {n : ℕ} [NeZero n]
    (B : Fin 4 → Finset (ZMod n)) {t mE : ℕ} {L : ℝ}
    (hBcard : ∀ i : Fin 4, (B i).card = t)
    (ht_lt : t < n) (hmE_le : mE ≤ n - t)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.sqrt (n : ℝ)) (i : Fin 4) :
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    let prob : Fin 4 × ZMod n → ℝ := fun _ => p
    let E0 (ω : (Fin 4 × ZMod n) → Bool) (r : Fin 4) : Finset (ZMod n) :=
      (Finset.univ \ B r).filter fun v => ω (r, v)
    ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        Real.sqrt (n : ℝ) * L ≤ |((E0 ω i).card : ℝ) - (mE : ℝ)|),
      prodWeight prob ω ≤ 2 * Real.exp (-(L ^ 2) / 4) := by
  intro p prob E0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt)
  have hp : ∀ x : Fin 4 × ZMod n, 0 ≤ prob x ∧ prob x ≤ 1 := fun _ =>
    ⟨div_nonneg (Nat.cast_nonneg _) hnt_pos.le,
     (div_le_one hnt_pos).mpr (by exact_mod_cast hmE_le)⟩
  let s : Finset (ZMod n) := Finset.univ \ B i
  let S (v : ZMod n) : Finset (Fin 4 × ZMod n) := {(i, v)}
  let g (v : ZMod n) (ω : (Fin 4 × ZMod n) → Bool) : ℝ := if ω (i, v) then 1 else 0
  have hcard_s : s.card = n - t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hBcard i]
  have hμ : ∀ v : ZMod n, ∑ ω, prodWeight prob ω * g v ω = p := by
    intro v
    have h1 : ∀ ω, g v ω = if ∀ y ∈ ({(i, v)} : Finset (Fin 4 × ZMod n)), ω y = true then 1 else 0 := by
      intro ω; simp [g]
    simp_rw [h1]
    rw [sum_prodWeight_indicator_tuple prob {(i, v)} (fun _ => true)]
    simp [prob]
  have hsum_eq : ∀ ω : (Fin 4 × ZMod n) → Bool,
      ∑ v ∈ s, (g v ω - ∑ ω', prodWeight prob ω' * g v ω') = ((E0 ω i).card : ℝ) - (mE : ℝ) := by
    intro ω
    simp_rw [hμ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_s]
    have h1 : ∑ v ∈ s, g v ω = ((E0 ω i).card : ℝ) := by
      simp [g, E0, s, Finset.sum_boole]
    have h2 : ((n - t : ℕ) : ℝ) * p = (mE : ℝ) := by
      simp only [p]; field_simp [hnt_pos.ne']
    rw [h1, h2]
  have hscard_le : (s.card : ℝ) ≤ (n : ℝ) := by
    rw [hcard_s]; exact_mod_cast Nat.sub_le n t
  have hlam0 : 0 < Real.sqrt (n : ℝ) * L := mul_pos (Real.sqrt_pos.mpr hn_pos) hL_pos
  have hlamM : Real.sqrt (n : ℝ) * L ≤ 2 * (n : ℝ) := by
    calc Real.sqrt (n : ℝ) * L
        ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hhoef := hoeffding_two_sided hp s S g
    (fun a _ b _ hab => Finset.disjoint_singleton.mpr (fun h => hab (congrArg Prod.snd h)))
    (fun a _ ω1 ω2 h => by simp [g, h (i, a) (Finset.mem_singleton_self _)])
    (fun a _ ω => by unfold g; split_ifs <;> simp)
    hn_pos hscard_le hlam0 hlamM
  simp_rw [hsum_eq] at hhoef
  have hexp_eq : -((Real.sqrt (n : ℝ) * L) ^ 2) / (4 * (n : ℝ)) = -(L ^ 2) / 4 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  rw [hexp_eq] at hhoef
  exact hhoef

private lemma prob_bad_deg {n : ℕ} [NeZero n] (hn : Odd n)
    (B : Fin 4 → Finset (ZMod n)) {t mE : ℕ} {L : ℝ}
    (hBcard : ∀ i : Fin 4, (B i).card = t)
    (ht_lt : t < n) (hmE_le : mE ≤ n - t)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.sqrt (n : ℝ))
    (target : Bool) (i : Fin 4) (v : ZMod n) :
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    let prob : Fin 4 × ZMod n → ℝ := fun _ => p
    let qval : ℝ := if target then p else 1 - p
    let cnt (ω : (Fin 4 × ZMod n) → Bool) : ℕ :=
      (Finset.univ.filter fun q : ZMod n × ZMod n =>
        pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j ∧ ω (j, pi n j q) = target).card
    ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - (n : ℝ) * qval ^ 3|),
      prodWeight prob ω ≤ 2 * Real.exp (-(L ^ 2) / 4) := by
  intro p prob qval cnt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hnt_pos.le
  have hp1 : p ≤ 1 := (div_le_one hnt_pos).mpr (by exact_mod_cast hmE_le)
  have hp : ∀ x : Fin 4 × ZMod n, 0 ≤ prob x ∧ prob x ≤ 1 := fun _ => ⟨hp0, hp1⟩
  have hq0 : 0 ≤ qval := by unfold qval; cases target <;> simp <;> linarith only [hp0, hp1]
  have hq1 : qval ≤ 1 := by unfold qval; cases target <;> simp <;> linarith only [hp0, hp1]
  let P_iv : Finset (ZMod n × ZMod n) := Finset.univ.filter fun q => pi n i q = v
  have hPcard : P_iv.card = n := card_fiber_pi hn i v
  let S (q : ZMod n × ZMod n) : Finset (Fin 4 × ZMod n) :=
    (Finset.univ.erase i).image fun j => (j, pi n j q)
  have hScard : ∀ q, (S q).card = 3 := by
    intro q
    rw [Finset.card_image_of_injective _ (fun j1 j2 h => congrArg Prod.fst h),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hSdisj : ∀ q1 ∈ P_iv, ∀ q2 ∈ P_iv, q1 ≠ q2 → Disjoint (S q1) (S q2) := by
    intro q1 hq1 q2 hq2 hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨j2, hj2, hEq⟩
    have hj : j2 = j1 := congrArg Prod.fst hEq
    subst hj
    have hvj : pi n j2 q2 = pi n j2 q1 := congrArg Prod.snd hEq
    have hji : j2 ≠ i := (Finset.mem_erase.mp hj2).1
    exact hne (eq_of_pi_eq hn hji.symm
      ((Finset.mem_filter.mp hq1).2.trans (Finset.mem_filter.mp hq2).2.symm) hvj.symm)
  let good (q : ZMod n × ZMod n) : Prop := ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j
  let g (q : ZMod n × ZMod n) (ω : (Fin 4 × ZMod n) → Bool) : ℝ :=
    if ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j ∧ ω (j, pi n j q) = target then 1 else 0
  have hdep : ∀ q ∈ P_iv, ∀ ω1 ω2, (∀ y ∈ S q, ω1 y = ω2 y) → g q ω1 = g q ω2 := by
    intro q _ ω1 ω2 hω
    unfold g
    congr 1; apply propext
    constructor <;> intro h j hji <;>
      have hy : (j, pi n j q) ∈ S q := Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩
    · exact ⟨(h j hji).1, (hω _ hy).symm.trans (h j hji).2⟩
    · exact ⟨(h j hji).1, (hω _ hy).trans (h j hji).2⟩
  let μ (q : ZMod n × ZMod n) : ℝ := ∑ ω, prodWeight prob ω * g q ω
  have hμ_val : ∀ q, μ q = if good q then qval ^ 3 else 0 := by
    intro q
    by_cases hg : good q
    · rw [if_pos hg]
      have h1 : ∀ ω, g q ω = if ∀ y ∈ S q, ω y = target then 1 else 0 := by
        intro ω; unfold g; congr 1; apply propext
        constructor
        · intro h y hy
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          exact (h j (Finset.mem_erase.mp hj).1).2
        · intro h j hji
          exact ⟨hg j hji, h (j, pi n j q) (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩)⟩
      change ∑ ω, prodWeight prob ω * g q ω = qval ^ 3
      simp_rw [h1]
      rw [sum_prodWeight_indicator_tuple prob (S q) (fun _ => target)]
      have hprod : ∏ _y ∈ S q, (if target then p else 1 - p) = qval ^ 3 := by
        rw [Finset.prod_const, hScard q]
      simpa only [prob] using hprod
    · rw [if_neg hg]
      have h0 : ∀ ω, g q ω = 0 := by
        intro ω; unfold g; rw [if_neg]; intro h; exact hg (fun j hji => (h j hji).1)
      change ∑ ω, prodWeight prob ω * g q ω = 0
      simp [h0]
  have hbad_B : (P_iv \ P_iv.filter good).card ≤ 3 * t := by
    have hsub : P_iv \ P_iv.filter good ⊆
        (Finset.univ.erase i).biUnion fun j => P_iv.filter fun q => pi n j q ∈ B j := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqP, hqnot⟩
      have hng : ¬ good q := fun hg => hqnot (Finset.mem_filter.mpr ⟨hqP, hg⟩)
      unfold good at hng; push Not at hng
      rcases hng with ⟨j, hji, hjB⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨hqP, hjB⟩⟩
    calc (P_iv \ P_iv.filter good).card
        ≤ ((Finset.univ.erase i).biUnion fun j => P_iv.filter fun q => pi n j q ∈ B j).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, (P_iv.filter fun q => pi n j q ∈ B j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (B j).card := by
          apply Finset.sum_le_sum; intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          refine Finset.card_le_card_of_injOn (pi n j)
            (fun q hq => (Finset.mem_filter.mp hq).2) ?_
          intro q1 hq1 q2 hq2 hEq
          exact eq_of_pi_eq hn hji.symm
            ((Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2.trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2.symm) hEq
      _ = 3 * t := by
          simp_rw [hBcard, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]; norm_num
  have hμ_close : |(∑ q ∈ P_iv, μ q) - (n : ℝ) * qval ^ 3| ≤ 3 * (t : ℝ) := by
    have hsum_μ : ∑ q ∈ P_iv, μ q = ((P_iv.filter good).card : ℝ) * qval ^ 3 := by
      simp_rw [hμ_val, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_μ]
    have hcard_sub : (P_iv.filter good).card + (P_iv \ P_iv.filter good).card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hPcard]
      have : (P_iv.filter good).card ≤ n :=
        le_trans (Finset.card_filter_le _ _) (le_of_eq hPcard)
      omega
    have hdiff_eq : ((P_iv.filter good).card : ℝ) * qval ^ 3 - (n : ℝ) * qval ^ 3 =
        -(((P_iv \ P_iv.filter good).card : ℝ) * qval ^ 3) := by
      have hcast : ((P_iv.filter good).card : ℝ) + ((P_iv \ P_iv.filter good).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcard_sub
      rw [← hcast]; ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 3))]
    have hq3 : qval ^ 3 ≤ 1 := by
      calc qval ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hq0 hq1 3
        _ = 1 := one_pow 3
    have htr : ((P_iv \ P_iv.filter good).card : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hbad_B
    calc ((P_iv \ P_iv.filter good).card : ℝ) * qval ^ 3
        ≤ ((P_iv \ P_iv.filter good).card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hq3 (Nat.cast_nonneg _)
      _ ≤ 3 * (t : ℝ) := by linarith only [htr]
  have hcnt_eq : ∀ ω, ∑ q ∈ P_iv, g q ω = (cnt ω : ℝ) := by
    intro ω
    simp only [g, cnt, P_iv, Finset.sum_boole]
    congr 2; ext q; simp
  have hlam0 : 0 < Real.sqrt (n : ℝ) * L := mul_pos (Real.sqrt_pos.mpr hn_pos) hL_pos
  have hlamM : Real.sqrt (n : ℝ) * L ≤ 2 * (n : ℝ) := by
    calc Real.sqrt (n : ℝ) * L
        ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hhoef := hoeffding_two_sided hp P_iv S g hSdisj hdep
    (fun q _ ω => by unfold g; split_ifs <;> simp)
    hn_pos (by rw [hPcard]) hlam0 hlamM
  have hexp_eq : -((Real.sqrt (n : ℝ) * L) ^ 2) / (4 * (n : ℝ)) = -(L ^ 2) / 4 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  rw [hexp_eq] at hhoef
  have hsub : Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - (n : ℝ) * qval ^ 3|) ⊆
      Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        Real.sqrt (n : ℝ) * L ≤ |∑ q ∈ P_iv, (g q ω - μ q)|) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rw [Finset.sum_sub_distrib, hcnt_eq ω]
    have htri : |(cnt ω : ℝ) - (n : ℝ) * qval ^ 3| ≤
        |(cnt ω : ℝ) - ∑ q ∈ P_iv, μ q| + |(∑ q ∈ P_iv, μ q) - (n : ℝ) * qval ^ 3| := by
      have := abs_add_le ((cnt ω : ℝ) - ∑ q ∈ P_iv, μ q) ((∑ q ∈ P_iv, μ q) - (n : ℝ) * qval ^ 3)
      simpa only [sub_add_sub_cancel] using this
    linarith only [hω, htri, hμ_close]
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => prodWeight_nonneg hp ω)) hhoef

private lemma prob_bad_codeg {n : ℕ} [NeZero n] (hn : Odd n)
    (B : Fin 4 → Finset (ZMod n)) {t mE : ℕ} {L : ℝ}
    (hBcard : ∀ i : Fin 4, (B i).card = t)
    (ht_lt : t < n) (hmE_le : mE ≤ n - t)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.sqrt (n : ℝ))
    (i j : Fin 4) (hij : i ≠ j) (u u' : ZMod n) (hu : u ≠ u') :
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    let prob : Fin 4 × ZMod n → ℝ := fun _ => p
    let R := (Finset.univ.erase i).erase j
    let E0 (ω : (Fin 4 × ZMod n) → Bool) (r : Fin 4) : Finset (ZMod n) :=
      (Finset.univ \ B r).filter fun v => ω (r, v)
    let cnt (ω : (Fin 4 × ZMod n) → Bool) : ℕ :=
      (Finset.univ.filter fun x : ZMod n =>
        x ∈ E0 ω j ∧ ∀ r ∈ R,
          pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 ω r ∧
          pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 ω r).card
    ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - (n : ℝ) * p ^ 5|),
      prodWeight prob ω ≤ 10 * Real.exp (-(L ^ 2) / 4) := by
  intro p prob R E0 cnt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hnt_pos.le
  have hp1 : p ≤ 1 := (div_le_one hnt_pos).mpr (by exact_mod_cast hmE_le)
  have hp : ∀ x : Fin 4 × ZMod n, 0 ≤ prob x ∧ prob x ≤ 1 := fun _ => ⟨hp0, hp1⟩
  have hRcard : R.card = 2 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  let q1 (x : ZMod n) := (pairEquiv hn i j hij).symm (u, x)
  let q2 (x : ZMod n) := (pairEquiv hn i j hij).symm (u', x)
  let S (x : ZMod n) : Finset (Fin 4 × ZMod n) :=
    insert (j, x) (R.biUnion fun r => {(r, pi n r (q1 x)), (r, pi n r (q2 x))})
  have hScard : ∀ x : ZMod n, (S x).card = 5 := by
    intro x
    have hnotj : (j, x) ∉ R.biUnion fun r => {(r, pi n r (q1 x)), (r, pi n r (q2 x))} := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨r, hr, hpair⟩
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
      rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hrj h.symm
    rw [Finset.card_insert_of_notMem hnotj, Finset.card_biUnion]
    · have hpair_card : ∀ r ∈ R, ({(r, pi n r (q1 x)), (r, pi n r (q2 x))} : Finset (Fin 4 × ZMod n)).card = 2 := by
        intro r hr
        have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
        have hjr : j ≠ r := (Finset.mem_erase.mp hr).1.symm
        have hne : pi n r (q1 x) ≠ pi n r (q2 x) := projEquiv_ne_of_ne hn i j r hij hir hjr hu x
        rw [Finset.card_pair (fun h => hne (congrArg Prod.snd h))]
      rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, hRcard]; norm_num
    · intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy1 with rfl | rfl <;> rcases hy2 with h | h <;> exact hne (congrArg Prod.fst h)
  let good (x : ZMod n) : Prop := ∀ y ∈ S x, y.2 ∉ B y.1
  let g (x : ZMod n) (ω : (Fin 4 × ZMod n) → Bool) : ℝ :=
    if ∀ y ∈ S x, y.2 ∉ B y.1 ∧ ω y = true then 1 else 0
  have hg_iff : ∀ x ω,
      (x ∈ E0 ω j ∧ ∀ r ∈ R, pi n r (q1 x) ∈ E0 ω r ∧ pi n r (q2 x) ∈ E0 ω r) ↔
      (∀ y ∈ S x, y.2 ∉ B y.1 ∧ ω y = true) := by
    intro x ω
    simp only [E0, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxB, hxω⟩, hR⟩ y (rfl | ⟨r, hr, rfl | rfl⟩)
      · exact ⟨hxB, hxω⟩
      · exact (hR r hr).1
      · exact (hR r hr).2
    · intro h
      refine ⟨h (j, x) (Or.inl rfl), fun r hr => ⟨?_, ?_⟩⟩
      · exact h (r, pi n r (q1 x)) (Or.inr ⟨r, hr, Or.inl rfl⟩)
      · exact h (r, pi n r (q2 x)) (Or.inr ⟨r, hr, Or.inr rfl⟩)
  have hcnt_eq : ∀ ω, ∑ x : ZMod n, g x ω = (cnt ω : ℝ) := by
    intro ω
    simp only [g, cnt, Finset.sum_boole]
    congr 2; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hg_iff x ω).symm
  let μ (x : ZMod n) : ℝ := ∑ ω, prodWeight prob ω * g x ω
  have hμ_val : ∀ x, μ x = if good x then p ^ 5 else 0 := by
    intro x
    by_cases hg : good x
    · rw [if_pos hg]
      have h1 : ∀ ω, g x ω = if ∀ y ∈ S x, ω y = true then 1 else 0 := by
        intro ω; unfold g; congr 1; apply propext
        exact ⟨fun h y hy => (h y hy).2, fun h y hy => ⟨hg y hy, h y hy⟩⟩
      change ∑ ω, prodWeight prob ω * g x ω = p ^ 5
      simp_rw [h1]
      rw [sum_prodWeight_indicator_tuple prob (S x) (fun _ => true)]
      have hprod : ∏ _y ∈ S x, p = p ^ 5 := by rw [Finset.prod_const, hScard x]
      simpa only [prob, ↓reduceIte] using hprod
    · rw [if_neg hg]
      have h0 : ∀ ω, g x ω = 0 := by
        intro ω; unfold g; rw [if_neg]; intro h; exact hg (fun y hy => (h y hy).1)
      change ∑ ω, prodWeight prob ω * g x ω = 0
      simp [h0]
  have hbad_B : ((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card ≤ 5 * t := by
    have hsub : (Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good ⊆
        B j ∪ R.biUnion fun r =>
          (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
          (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r) := by
      intro x hx
      have hng : ¬ good x := fun hg =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
      unfold good at hng; push Not at hng
      rcases hng with ⟨y, hyS, hyB⟩
      simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton] at hyS
      rcases hyS with rfl | ⟨r, hr, rfl | rfl⟩
      · exact Finset.mem_union_left _ hyB
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩)⟩)
    have hRle : (R.biUnion fun r =>
          (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
          (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r)).card ≤ 4 * t := by
      calc _ ≤ ∑ r ∈ R,
              ((Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
               (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ R, (2 * t) := by
            apply Finset.sum_le_sum; intro r hr
            have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
            have hle_w : ∀ w : ZMod n,
                (Finset.univ.filter fun x : ZMod n =>
                  pi n r ((pairEquiv hn i j hij).symm (w, x)) ∈ B r).card ≤ t := by
              intro w
              rw [← hBcard r]
              refine Finset.card_le_card_of_injOn (projEquiv hn i j r hij hir w)
                (fun x hx => (Finset.mem_filter.mp hx).2) ?_
              intro x1 _ x2 _ hEq; exact (projEquiv hn i j r hij hir w).injective hEq
            calc _ ≤ (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r).card +
                  (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r).card :=
                  Finset.card_union_le _ _
              _ ≤ t + t := add_le_add (hle_w u) (hle_w u')
              _ = 2 * t := by ring
        _ = 4 * t := by rw [Finset.sum_const, hRcard]; ring
    calc _ ≤ (B j ∪ R.biUnion fun r =>
            (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
            (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r)).card :=
          Finset.card_le_card hsub
      _ ≤ (B j).card + (R.biUnion fun r =>
            (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
            (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r)).card :=
          Finset.card_union_le _ _
      _ ≤ t + 4 * t := add_le_add (le_of_eq (hBcard j)) hRle
      _ = 5 * t := by ring
  have hμ_close : |(∑ x : ZMod n, μ x) - (n : ℝ) * p ^ 5| ≤ 5 * (t : ℝ) := by
    have hsum_μ : ∑ x : ZMod n, μ x = (((Finset.univ : Finset (ZMod n)).filter good).card : ℝ) * p ^ 5 := by
      simp_rw [hμ_val, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_μ]
    have hcard_sub : ((Finset.univ : Finset (ZMod n)).filter good).card +
        ((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, ZMod.card]
      have : ((Finset.univ : Finset (ZMod n)).filter good).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_filter_le _ _
          _ = n := ZMod.card n
      omega
    have hdiff_eq : (((Finset.univ : Finset (ZMod n)).filter good).card : ℝ) * p ^ 5 - (n : ℝ) * p ^ 5 =
        -((((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card : ℝ) * p ^ 5) := by
      have hcast : (((Finset.univ : Finset (ZMod n)).filter good).card : ℝ) +
          (((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcard_sub
      rw [← hcast]; ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 5))]
    have hp5 : p ^ 5 ≤ 1 := by
      calc p ^ 5 ≤ 1 ^ 5 := pow_le_pow_left₀ hp0 hp1 5
        _ = 1 := one_pow 5
    have htr : (((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card : ℝ) ≤ 5 * (t : ℝ) := by
      exact_mod_cast hbad_B
    calc _ ≤ (((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hp5 (Nat.cast_nonneg _)
      _ ≤ 5 * (t : ℝ) := by linarith only [htr]
  let adj (x x' : ZMod n) : Prop := ¬ Disjoint (S x) (S x')
  have hdeg4 : ∀ x ∈ (Finset.univ : Finset (ZMod n)),
      ((Finset.univ : Finset (ZMod n)).filter fun x' => x' ≠ x ∧ adj x x').card ≤ 4 := by
    intro x _
    let nbrs : Finset (ZMod n) := R.biUnion fun r =>
      if hir : i ≠ r then
        {(projEquiv hn i j r hij hir u').symm (pi n r (q1 x)),
         (projEquiv hn i j r hij hir u).symm (pi n r (q2 x))}
      else ∅
    have hsub : ((Finset.univ : Finset (ZMod n)).filter fun x' => x' ≠ x ∧ adj x x') ⊆ nbrs := by
      intro x' hx'
      rcases (Finset.mem_filter.mp hx').2 with ⟨hne, hadj⟩
      change ¬ Disjoint (S x) (S x') at hadj
      rw [Finset.not_disjoint_iff] at hadj
      rcases hadj with ⟨y, hy1, hy2⟩
      simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton] at hy1 hy2
      rcases hy1 with rfl | ⟨r1, hr1, rfl | rfl⟩ <;>
      rcases hy2 with h2 | ⟨r2, hr2, h2 | h2⟩
      · exact absurd (congrArg Prod.snd h2).symm hne
      · exact absurd (congrArg Prod.fst h2).symm (Finset.mem_erase.mp hr2).1
      · exact absurd (congrArg Prod.fst h2).symm (Finset.mem_erase.mp hr2).1
      · exact absurd (congrArg Prod.fst h2) (Finset.mem_erase.mp hr1).1
      · have hr : r1 = r2 := congrArg Prod.fst h2
        subst hr
        have hir : i ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1.symm
        have heq : projEquiv hn i j r1 hij hir u x = projEquiv hn i j r1 hij hir u x' :=
          congrArg Prod.snd h2
        exact absurd ((projEquiv hn i j r1 hij hir u).injective heq).symm hne
      · have hr : r1 = r2 := congrArg Prod.fst h2
        subst hr
        have hir : i ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1.symm
        have heq : projEquiv hn i j r1 hij hir u' x' = pi n r1 (q1 x) := (congrArg Prod.snd h2).symm
        have hx'eq : x' = (projEquiv hn i j r1 hij hir u').symm (pi n r1 (q1 x)) :=
          (Equiv.eq_symm_apply _).mpr heq
        refine Finset.mem_biUnion.mpr ⟨r1, hr1, ?_⟩
        rw [dif_pos hir]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl hx'eq
      · exact absurd (congrArg Prod.fst h2) (Finset.mem_erase.mp hr1).1
      · have hr : r1 = r2 := congrArg Prod.fst h2
        subst hr
        have hir : i ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1.symm
        have heq : projEquiv hn i j r1 hij hir u x' = pi n r1 (q2 x) := (congrArg Prod.snd h2).symm
        have hx'eq : x' = (projEquiv hn i j r1 hij hir u).symm (pi n r1 (q2 x)) :=
          (Equiv.eq_symm_apply _).mpr heq
        refine Finset.mem_biUnion.mpr ⟨r1, hr1, ?_⟩
        rw [dif_pos hir]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr hx'eq
      · have hr : r1 = r2 := congrArg Prod.fst h2
        subst hr
        have hir : i ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1.symm
        have heq : projEquiv hn i j r1 hij hir u' x = projEquiv hn i j r1 hij hir u' x' :=
          congrArg Prod.snd h2
        exact absurd ((projEquiv hn i j r1 hij hir u').injective heq).symm hne
    calc _ ≤ nbrs.card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ R, (if hir : i ≠ r then
            ({(projEquiv hn i j r hij hir u').symm (pi n r (q1 x)),
              (projEquiv hn i j r hij hir u).symm (pi n r (q2 x))} : Finset (ZMod n)) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, 2 := by
          apply Finset.sum_le_sum; intro r _
          split_ifs
          · exact Finset.card_le_two
          · simp
      _ = 4 := by rw [Finset.sum_const, hRcard]; norm_num
  rcases greedy_five_coloring (Finset.univ : Finset (ZMod n)) adj
    (fun a b h hd => h hd.symm) hdeg4 with ⟨col, hcol⟩
  let C (c : Fin 5) : Finset (ZMod n) := Finset.univ.filter fun x => col x = c
  have hlam0 : 0 < Real.sqrt (n : ℝ) * L := mul_pos (Real.sqrt_pos.mpr hn_pos) hL_pos
  have hlamM : Real.sqrt (n : ℝ) * L ≤ 2 * (n : ℝ) := by
    calc Real.sqrt (n : ℝ) * L
        ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  let badC (c : Fin 5) : Finset ((Fin 4 × ZMod n) → Bool) :=
    Finset.univ.filter fun ω => Real.sqrt (n : ℝ) * L ≤ |∑ x ∈ C c, (g x ω - μ x)|
  have hbadC_le : ∀ c : Fin 5, ∑ ω ∈ badC c, prodWeight prob ω ≤ 2 * Real.exp (-(L ^ 2) / 4) := by
    intro c
    have hdisj_c : ∀ x ∈ C c, ∀ x' ∈ C c, x ≠ x' → Disjoint (S x) (S x') := by
      intro x hx x' hx' hne
      by_contra hnd
      exact hcol x (Finset.mem_univ _) x' (Finset.mem_univ _) hne hnd
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm)
    have hcard_c : ((C c).card : ℝ) ≤ (n : ℝ) := by
      have : (C c).card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_filter_le _ _
      rw [Finset.card_univ, ZMod.card] at this
      exact_mod_cast this
    have hhoef := hoeffding_two_sided hp (C c) S g hdisj_c
      (fun x _ ω1 ω2 hω => by
        unfold g; congr 1; apply propext
        exact ⟨fun h y hy => ⟨(h y hy).1, (hω y hy).symm.trans (h y hy).2⟩,
               fun h y hy => ⟨(h y hy).1, (hω y hy).trans (h y hy).2⟩⟩)
      (fun x _ ω => by unfold g; split_ifs <;> simp)
      hn_pos hcard_c hlam0 hlamM
    have hexp_eq : -((Real.sqrt (n : ℝ) * L) ^ 2) / (4 * (n : ℝ)) = -(L ^ 2) / 4 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [hexp_eq] at hhoef
    exact hhoef
  have hsub_all : Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - (n : ℝ) * p ^ 5|) ⊆
      (Finset.univ : Finset (Fin 5)).biUnion badC := by
    intro ω hω
    have hω' := (Finset.mem_filter.mp hω).2
    have htri : |(cnt ω : ℝ) - (n : ℝ) * p ^ 5| ≤
        |(cnt ω : ℝ) - ∑ x : ZMod n, μ x| + |(∑ x : ZMod n, μ x) - (n : ℝ) * p ^ 5| := by
      have := abs_add_le ((cnt ω : ℝ) - ∑ x : ZMod n, μ x) ((∑ x : ZMod n, μ x) - (n : ℝ) * p ^ 5)
      simpa only [sub_add_sub_cancel] using this
    have hsum_part : (cnt ω : ℝ) - ∑ x : ZMod n, μ x =
        ∑ c : Fin 5, ∑ x ∈ C c, (g x ω - μ x) := by
      rw [← hcnt_eq ω, ← Finset.sum_sub_distrib]
      symm
      exact Finset.sum_fiberwise_of_maps_to (g := col) (t := (Finset.univ : Finset (Fin 5)))
        (fun _ _ => Finset.mem_univ _) _
    have h5le : 5 * (Real.sqrt (n : ℝ) * L) ≤ ∑ c : Fin 5, |∑ x ∈ C c, (g x ω - μ x)| := by
      have h1 : 5 * Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - ∑ x : ZMod n, μ x| := by
        linarith only [hω', htri, hμ_close]
      have h2 : |(cnt ω : ℝ) - ∑ x : ZMod n, μ x| ≤ ∑ c : Fin 5, |∑ x ∈ C c, (g x ω - μ x)| := by
        rw [hsum_part]; exact Finset.abs_sum_le_sum_abs _ _
      linarith only [h1, h2]
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, badC, Finset.mem_filter] at hnot
    push Not at hnot
    have hlt : ∑ c : Fin 5, |∑ x ∈ C c, (g x ω - μ x)| <
        ∑ _c : Fin 5, (Real.sqrt (n : ℝ) * L) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hnot c)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hlt
    linarith only [h5le, hlt]
  calc _ ≤ ∑ ω ∈ (Finset.univ : Finset (Fin 5)).biUnion badC, prodWeight prob ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun ω _ _ => prodWeight_nonneg hp ω)
    _ ≤ ∑ c : Fin 5, ∑ ω ∈ badC c, prodWeight prob ω :=
        sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
    _ ≤ ∑ _c : Fin 5, (2 * Real.exp (-(L ^ 2) / 4)) :=
        Finset.sum_le_sum (fun c _ => hbadC_le c)
    _ = 10 * Real.exp (-(L ^ 2) / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring

private theorem exists_quasirandom_outer_reserve {n : ℕ} [NeZero n] (hn : Odd n)
    (B : Fin 4 → Finset (ZMod n)) {t mE : ℕ} {L : ℝ}
    (hBcard : ∀ i : Fin 4, (B i).card = t)
    (ht_lt : t < n) (hmE_le : mE ≤ n - t)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.sqrt (n : ℝ))
    (hunion : 200 * (n : ℝ) ^ 2 * Real.exp (-(L ^ 2) / 4) < 1) :
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    ∃ E : Fin 4 → Finset (ZMod n),
      (∀ i : Fin 4, Disjoint (E i) (B i)) ∧
      (∀ i : Fin 4, (E i).card = mE) ∧
      (∀ i : Fin 4, ∀ v : ZMod n,
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E j ∪ B j).card : ℝ) -
          (n : ℝ) * (1 - p) ^ 3| ≤ 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * L) ∧
      (∀ i : Fin 4, ∀ v : ZMod n,
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E j).card : ℝ) -
          (n : ℝ) * p ^ 3| ≤ 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * L) ∧
      (∀ i j : Fin 4, (hij : i ≠ j) → ∀ u u' : ZMod n, u ≠ u' →
        |((Finset.univ.filter fun x : ZMod n =>
            x ∈ E j ∧
            ∀ r ∈ (Finset.univ.erase i).erase j,
              pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r ∧
              pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r).card : ℝ) -
          (n : ℝ) * p ^ 5| ≤ 5 * (t : ℝ) + 10 * Real.sqrt (n : ℝ) * L) := by
  intro p
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le (n := n)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt)
  let prob : Fin 4 × ZMod n → ℝ := fun _ => p
  have hp : ∀ x : Fin 4 × ZMod n, 0 ≤ prob x ∧ prob x ≤ 1 := fun _ =>
    ⟨div_nonneg (Nat.cast_nonneg _) hnt_pos.le,
     (div_le_one hnt_pos).mpr (by exact_mod_cast hmE_le)⟩
  let E0 (ω : (Fin 4 × ZMod n) → Bool) (r : Fin 4) : Finset (ZMod n) :=
    (Finset.univ \ B r).filter fun v => ω (r, v)
  let badSize := (Finset.univ : Finset (Fin 4)).biUnion fun i =>
    Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
      Real.sqrt (n : ℝ) * L ≤ |((E0 ω i).card : ℝ) - (mE : ℝ)|
  let badOut := (Finset.univ : Finset (Fin 4 × ZMod n)).biUnion fun iv =>
    Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
      3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n iv.1 q = iv.2 ∧ ∀ j : Fin 4, j ≠ iv.1 → pi n j q ∉ B j ∧ ω (j, pi n j q) = false).card : ℝ) -
          (n : ℝ) * (1 - p) ^ 3|
  let badIn := (Finset.univ : Finset (Fin 4 × ZMod n)).biUnion fun iv =>
    Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
      3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n iv.1 q = iv.2 ∧ ∀ j : Fin 4, j ≠ iv.1 → pi n j q ∉ B j ∧ ω (j, pi n j q) = true).card : ℝ) -
          (n : ℝ) * p ^ 3|
  let badCodeg := (Finset.univ : Finset ((Fin 4 × Fin 4) × (ZMod n × ZMod n))).biUnion fun tup =>
    if h : tup.1.1 ≠ tup.1.2 ∧ tup.2.1 ≠ tup.2.2 then
      Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
        5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤
          |((Finset.univ.filter fun x : ZMod n =>
              x ∈ E0 ω tup.1.2 ∧ ∀ r ∈ (Finset.univ.erase tup.1.1).erase tup.1.2,
                pi n r ((pairEquiv hn tup.1.1 tup.1.2 h.1).symm (tup.2.1, x)) ∈ E0 ω r ∧
                pi n r ((pairEquiv hn tup.1.1 tup.1.2 h.1).symm (tup.2.2, x)) ∈ E0 ω r).card : ℝ) -
            (n : ℝ) * p ^ 5|
    else ∅
  let badAll := badSize ∪ badOut ∪ badIn ∪ badCodeg
  have hw_size : ∑ ω ∈ badSize, prodWeight prob ω ≤ 8 * Real.exp (-(L ^ 2) / 4) := by
    calc _ ≤ ∑ i : Fin 4, ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
            Real.sqrt (n : ℝ) * L ≤ |((E0 ω i).card : ℝ) - (mE : ℝ)|), prodWeight prob ω :=
          sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
      _ ≤ ∑ _i : Fin 4, (2 * Real.exp (-(L ^ 2) / 4)) :=
          Finset.sum_le_sum (fun i _ => prob_bad_size B hBcard ht_lt hmE_le hL_pos hL_le i)
      _ = 8 * Real.exp (-(L ^ 2) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
  have hw_out : ∑ ω ∈ badOut, prodWeight prob ω ≤ 8 * (n : ℝ) * Real.exp (-(L ^ 2) / 4) := by
    calc _ ≤ ∑ iv : Fin 4 × ZMod n,
            ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
              3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤
                |((Finset.univ.filter fun q : ZMod n × ZMod n =>
                    pi n iv.1 q = iv.2 ∧ ∀ j : Fin 4, j ≠ iv.1 → pi n j q ∉ B j ∧ ω (j, pi n j q) = false).card : ℝ) -
                  (n : ℝ) * (1 - p) ^ 3|), prodWeight prob ω :=
          sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
      _ ≤ ∑ _iv : Fin 4 × ZMod n, (2 * Real.exp (-(L ^ 2) / 4)) :=
          Finset.sum_le_sum (fun iv _ => by
            simpa only [Bool.false_eq_true, ↓reduceIte] using
              prob_bad_deg hn B hBcard ht_lt hmE_le hL_pos hL_le false iv.1 iv.2)
      _ = 8 * (n : ℝ) * Real.exp (-(L ^ 2) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
          simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hw_in : ∑ ω ∈ badIn, prodWeight prob ω ≤ 8 * (n : ℝ) * Real.exp (-(L ^ 2) / 4) := by
    calc _ ≤ ∑ iv : Fin 4 × ZMod n,
            ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
              3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤
                |((Finset.univ.filter fun q : ZMod n × ZMod n =>
                    pi n iv.1 q = iv.2 ∧ ∀ j : Fin 4, j ≠ iv.1 → pi n j q ∉ B j ∧ ω (j, pi n j q) = true).card : ℝ) -
                  (n : ℝ) * p ^ 3|), prodWeight prob ω :=
          sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
      _ ≤ ∑ _iv : Fin 4 × ZMod n, (2 * Real.exp (-(L ^ 2) / 4)) :=
          Finset.sum_le_sum (fun iv _ => by
            simpa only [↓reduceIte] using
              prob_bad_deg hn B hBcard ht_lt hmE_le hL_pos hL_le true iv.1 iv.2)
      _ = 8 * (n : ℝ) * Real.exp (-(L ^ 2) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
          simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hw_codeg : ∑ ω ∈ badCodeg, prodWeight prob ω ≤ 160 * (n : ℝ) ^ 2 * Real.exp (-(L ^ 2) / 4) := by
    calc _ ≤ ∑ tup : (Fin 4 × Fin 4) × (ZMod n × ZMod n),
            ∑ ω ∈ (if h : tup.1.1 ≠ tup.1.2 ∧ tup.2.1 ≠ tup.2.2 then
              Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
                5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤
                  |((Finset.univ.filter fun x : ZMod n =>
                      x ∈ E0 ω tup.1.2 ∧ ∀ r ∈ (Finset.univ.erase tup.1.1).erase tup.1.2,
                        pi n r ((pairEquiv hn tup.1.1 tup.1.2 h.1).symm (tup.2.1, x)) ∈ E0 ω r ∧
                        pi n r ((pairEquiv hn tup.1.1 tup.1.2 h.1).symm (tup.2.2, x)) ∈ E0 ω r).card : ℝ) -
                    (n : ℝ) * p ^ 5|
              else ∅), prodWeight prob ω :=
          sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
      _ ≤ ∑ _tup : (Fin 4 × Fin 4) × (ZMod n × ZMod n), (10 * Real.exp (-(L ^ 2) / 4)) := by
          apply Finset.sum_le_sum; intro tup _
          split_ifs with h
          · exact prob_bad_codeg hn B hBcard ht_lt hmE_le hL_pos hL_le tup.1.1 tup.1.2 h.1 tup.2.1 tup.2.2 h.2
          · rw [Finset.sum_empty]; positivity
      _ = 160 * (n : ℝ) ^ 2 * Real.exp (-(L ^ 2) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, ZMod.card]
          push_cast; ring
  have hw_all : ∑ ω ∈ badAll, prodWeight prob ω < 1 := by
    have h1 := sum_union_le_of_nonneg (s := badSize ∪ badOut ∪ badIn) (t := badCodeg) (fun ω => prodWeight_nonneg hp ω)
    have h2 := sum_union_le_of_nonneg (s := badSize ∪ badOut) (t := badIn) (fun ω => prodWeight_nonneg hp ω)
    have h3 := sum_union_le_of_nonneg (s := badSize) (t := badOut) (fun ω => prodWeight_nonneg hp ω)
    have hexp_pos : 0 < Real.exp (-(L ^ 2) / 4) := Real.exp_pos _
    have hcoef : (8 + 8 * (n : ℝ) + 8 * (n : ℝ) + 160 * (n : ℝ) ^ 2) ≤ 200 * (n : ℝ) ^ 2 := by
      nlinarith only [hn1]
    have hmul : (8 + 8 * (n : ℝ) + 8 * (n : ℝ) + 160 * (n : ℝ) ^ 2) * Real.exp (-(L ^ 2) / 4) ≤
        200 * (n : ℝ) ^ 2 * Real.exp (-(L ^ 2) / 4) :=
      mul_le_mul_of_nonneg_right hcoef hexp_pos.le
    change ∑ ω ∈ badSize ∪ badOut ∪ badIn ∪ badCodeg, prodWeight prob ω < 1
    linarith only [h1, h2, h3, hw_size, hw_out, hw_in, hw_codeg, hmul, hunion]
  have hex_good : ∃ ω : (Fin 4 × ZMod n) → Bool, ω ∉ badAll := by
    by_contra hnot
    push Not at hnot
    have huniv : badAll = Finset.univ := Finset.eq_univ_iff_forall.mpr hnot
    rw [huniv, sum_prodWeight] at hw_all
    exact lt_irrefl 1 hw_all
  rcases hex_good with ⟨ω, hω⟩
  have hω_size : ∀ i : Fin 4, |((E0 ω i).card : ℝ) - (mE : ℝ)| ≤ Real.sqrt (n : ℝ) * L := by
    intro i
    have hnot : ω ∉ badSize := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    simp only [badSize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hnot
    push Not at hnot
    exact (hnot i).le
  have hω_out : ∀ i : Fin 4, ∀ v : ZMod n,
      |((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E0 ω j ∪ B j).card : ℝ) -
        (n : ℝ) * (1 - p) ^ 3| ≤ 3 * (t : ℝ) + Real.sqrt (n : ℝ) * L := by
    intro i v
    have hnot : ω ∉ badOut := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    simp only [badOut, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hnot
    push Not at hnot
    have hlt := (hnot (i, v)).le
    have hfilt_eq :
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E0 ω j ∪ B j) =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j ∧ ω (j, pi n j q) = false) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E0,
        Finset.mem_sdiff, not_or, not_and]
      constructor
      · rintro ⟨hqi, h⟩; refine ⟨hqi, fun j hji => ⟨(h j hji).2, ?_⟩⟩
        cases hval : ω (j, pi n j q)
        · rfl
        · exact absurd hval ((h j hji).1 (h j hji).2)
      · rintro ⟨hqi, h⟩; refine ⟨hqi, fun j hji => ⟨?_, (h j hji).1⟩⟩
        intro _; simp [(h j hji).2]
    rw [hfilt_eq]; exact hlt
  have hω_in : ∀ i : Fin 4, ∀ v : ZMod n,
      |((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E0 ω j).card : ℝ) -
        (n : ℝ) * p ^ 3| ≤ 3 * (t : ℝ) + Real.sqrt (n : ℝ) * L := by
    intro i v
    have hnot : ω ∉ badIn := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    simp only [badIn, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hnot
    push Not at hnot
    have hlt := (hnot (i, v)).le
    have hfilt_eq :
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E0 ω j) =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j ∧ ω (j, pi n j q) = true) := by
      ext q; simp [E0]
    rw [hfilt_eq]; exact hlt
  have hω_codeg : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u u' : ZMod n, u ≠ u' →
      |((Finset.univ.filter fun x : ZMod n =>
          x ∈ E0 ω j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 ω r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 ω r).card : ℝ) -
        (n : ℝ) * p ^ 5| ≤ 5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L := by
    intro i j hij u u' hu
    have hnot : ω ∉ badCodeg := fun h => hω (Finset.mem_union_right _ h)
    have hnot_tup : ω ∉ (if h : i ≠ j ∧ u ≠ u' then
        Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
          5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤
            |((Finset.univ.filter fun x : ZMod n =>
                x ∈ E0 ω j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
                  pi n r ((pairEquiv hn i j h.1).symm (u, x)) ∈ E0 ω r ∧
                  pi n r ((pairEquiv hn i j h.1).symm (u', x)) ∈ E0 ω r).card : ℝ) -
              (n : ℝ) * p ^ 5|
      else ∅) := fun hmem =>
      hnot (Finset.mem_biUnion.mpr ⟨((i, j), (u, u')), Finset.mem_univ _, hmem⟩)
    rw [dif_pos ⟨hij, hu⟩] at hnot_tup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_tup
    exact hnot_tup.le
  have hadj : ∀ i : Fin 4, ∃ Ai : Finset (ZMod n),
      Disjoint Ai (B i) ∧ Ai.card = mE ∧ (((Ai \ E0 ω i) ∪ (E0 ω i \ Ai)).card : ℝ) ≤ Real.sqrt (n : ℝ) * L := by
    intro i
    have hdisj0 : Disjoint (E0 ω i) (B i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx2
    exact adjust_finset_card (B i) (E0 ω i) hdisj0 (hBcard i) hmE_le (hω_size i)
  choose E hEdisj hEcard hEdiff using hadj
  let diff (i : Fin 4) : Finset (ZMod n) := (E i \ E0 ω i) ∪ (E0 ω i \ E i)
  have hagree : ∀ r : Fin 4, ∀ w : ZMod n, w ∉ diff r → (w ∈ E r ↔ w ∈ E0 ω r) := by
    intro r w hw
    simp only [diff, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hw
    exact ⟨hw.1, hw.2⟩
  refine ⟨E, hEdisj, hEcard, ?_, ?_, ?_⟩
  · intro i v
    have hpert := deg_perturbation_bound hn diff
      (fun j w => w ∉ E j ∪ B j) (fun j w => w ∉ E0 ω j ∪ B j)
      (fun j w hw => by simp only [Finset.mem_union, not_or, hagree j w hw]) i v
    have hsum_d : ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ) ≤ 3 * (Real.sqrt (n : ℝ) * L) := by
      calc ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ)
          ≤ ∑ _j ∈ Finset.univ.erase i, (Real.sqrt (n : ℝ) * L) :=
            Finset.sum_le_sum (fun j _ => hEdiff j)
        _ = 3 * (Real.sqrt (n : ℝ) * L) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]; norm_num
    have htri := abs_add_le
      (((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E j ∪ B j).card : ℝ) -
       ((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E0 ω j ∪ B j).card : ℝ))
      (((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E0 ω j ∪ B j).card : ℝ) -
        (n : ℝ) * (1 - p) ^ 3)
    simp only [sub_add_sub_cancel] at htri
    linarith only [htri, hpert, hsum_d, hω_out i v]
  · intro i v
    have hpert := deg_perturbation_bound hn diff
      (fun j w => w ∈ E j) (fun j w => w ∈ E0 ω j) hagree i v
    have hsum_d : ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ) ≤ 3 * (Real.sqrt (n : ℝ) * L) := by
      calc ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ)
          ≤ ∑ _j ∈ Finset.univ.erase i, (Real.sqrt (n : ℝ) * L) :=
            Finset.sum_le_sum (fun j _ => hEdiff j)
        _ = 3 * (Real.sqrt (n : ℝ) * L) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]; norm_num
    have htri := abs_add_le
      (((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E j).card : ℝ) -
       ((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E0 ω j).card : ℝ))
      (((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E0 ω j).card : ℝ) -
        (n : ℝ) * p ^ 3)
    simp only [sub_add_sub_cancel] at htri
    linarith only [htri, hpert, hsum_d, hω_in i v]
  · intro i j hij u u' hu
    have hpert := codeg_perturbation_bound hn E (E0 ω) diff hagree i j hij u u'
    have hRcard : ((Finset.univ.erase i).erase j).card = 2 := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hsum_d : ((diff j).card : ℝ) + ∑ r ∈ (Finset.univ.erase i).erase j, (2 * ((diff r).card : ℝ)) ≤
        5 * (Real.sqrt (n : ℝ) * L) := by
      have h1 : ∑ r ∈ (Finset.univ.erase i).erase j, (2 * ((diff r).card : ℝ)) ≤
          4 * (Real.sqrt (n : ℝ) * L) := by
        calc _ ≤ ∑ _r ∈ (Finset.univ.erase i).erase j, (2 * (Real.sqrt (n : ℝ) * L)) :=
              Finset.sum_le_sum (fun r _ => by linarith only [hEdiff r])
          _ = 4 * (Real.sqrt (n : ℝ) * L) := by rw [Finset.sum_const, hRcard]; norm_num; ring
      linarith only [hEdiff j, h1]
    have htri := abs_add_le
      (((Finset.univ.filter fun x : ZMod n =>
          x ∈ E j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r).card : ℝ) -
       ((Finset.univ.filter fun x : ZMod n =>
          x ∈ E0 ω j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 ω r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 ω r).card : ℝ))
      (((Finset.univ.filter fun x : ZMod n =>
          x ∈ E0 ω j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 ω r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 ω r).card : ℝ) -
        (n : ℝ) * p ^ 5)
    simp only [sub_add_sub_cancel] at htri
    linarith only [htri, hpert, hsum_d, hω_codeg i j hij u u' hu]

/- === Section 5: Asymptotic Inequalities and Main Theorem === -/

private lemma pow100_le_two_pow : ∀ m : ℕ, 1500 ≤ m → (2 * m + 1) ^ 100 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    calc (2 * 1500 + 1) ^ 100 ≤ (2 ^ 12) ^ 100 := Nat.pow_le_pow_left (by norm_num) 100
      _ = 2 ^ 1200 := by rw [← pow_mul]
      _ ≤ 2 ^ 1500 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  | succ m hm ih =>
    have hstep_r : ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 100 ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 100 := by
      have hm1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      have hm_ge : (3001 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3001 ≤ 2 * m + 1 by omega)
      have hdiv_eq : ((2 * (m + 1) + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
          1 + 2 / ((2 * m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      have hratio_le : (((2 * (m + 1) + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ 100 ≤ 2 := by
        rw [hdiv_eq]
        have h1 : 1 + 2 / ((2 * m + 1 : ℕ) : ℝ) ≤ Real.exp (2 / ((2 * m + 1 : ℕ) : ℝ)) := by
          linarith only [Real.add_one_le_exp (2 / ((2 * m + 1 : ℕ) : ℝ))]
        have h2 : (1 + 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 100 ≤ Real.exp (200 / ((2 * m + 1 : ℕ) : ℝ)) := by
          calc (1 + 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 100
              ≤ (Real.exp (2 / ((2 * m + 1 : ℕ) : ℝ))) ^ 100 := pow_le_pow_left₀ (by positivity) h1 100
            _ = Real.exp ((100 : ℕ) * (2 / ((2 * m + 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ 100).symm
            _ = Real.exp (200 / ((2 * m + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
        have h3 : 200 / ((2 * m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [hm_ge]
        have h4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hexp := exp_le_one_add_add_sq (u := (1 / 2 : ℝ)) (by norm_num)
          norm_num at hexp
          linarith only [hexp]
        exact le_trans h2 (le_trans (Real.exp_le_exp.mpr h3) h4)
      rw [div_pow] at hratio_le
      exact (div_le_iff₀ (pow_pos hm1_pos 100)).mp hratio_le
    have hstep_nat : (2 * (m + 1) + 1) ^ 100 ≤ 2 * (2 * m + 1) ^ 100 := by exact_mod_cast hstep_r
    calc (2 * (m + 1) + 1) ^ 100 ≤ 2 * (2 * m + 1) ^ 100 := hstep_nat
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

private lemma L_pow_100_le_sqrt_n {n : ℕ} (hn : 2 ^ 3000 ≤ n) :
    ((Nat.log 2 n : ℝ)) ^ 100 ≤ Real.sqrt (n : ℝ) := by
  set L := Nat.log 2 n
  have hL3000 : 3000 ≤ L := by
    have h := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hL_pow : L ^ 100 ≤ 2 ^ (L / 2) := by
    calc L ^ 100 ≤ (2 * (L / 2) + 1) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ 2 ^ (L / 2) := pow100_le_two_pow (L / 2) (by omega)
  have hsq_nat : (L ^ 100) ^ 2 ≤ n := by
    calc (L ^ 100) ^ 2 ≤ (2 ^ (L / 2)) ^ 2 := Nat.pow_le_pow_left hL_pow 2
      _ = 2 ^ (2 * (L / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsq_r : ((L : ℝ) ^ 100) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq_nat
  calc (L : ℝ) ^ 100 = Real.sqrt (((L : ℝ) ^ 100) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq_r

private lemma union_bound_lt_one {n : ℕ} (hn : 2 ^ 3000 ≤ n) :
    200 * (n : ℝ) ^ 2 * Real.exp (-(((Nat.log 2 n : ℝ)) ^ 2) / 4) < 1 := by
  set L := Nat.log 2 n
  have hL3000 : 3000 ≤ L := by
    have h := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hLr : (3000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3000
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hn_exp : (n : ℝ) ≤ Real.exp ((L : ℝ) + 1) := by
    calc (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := hn_lt.le
      _ ≤ (Real.exp 1) ^ (L + 1) := pow_le_pow_left₀ (by norm_num) h2_le_e (L + 1)
      _ = Real.exp (((L + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (L + 1)).symm
      _ = Real.exp ((L : ℝ) + 1) := by congr 1; push_cast; ring
  have h200_exp : (200 : ℝ) ≤ Real.exp 8 := by
    calc (200 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2_le_e 8
      _ = Real.exp ((8 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 8).symm
      _ = Real.exp 8 := by norm_num
  have hprod : 200 * (n : ℝ) ^ 2 * Real.exp (-((L : ℝ) ^ 2) / 4) ≤
      Real.exp (8 + 2 * ((L : ℝ) + 1) - (L : ℝ) ^ 2 / 4) := by
    have hnsq : (n : ℝ) ^ 2 ≤ Real.exp (2 * ((L : ℝ) + 1)) := by
      calc (n : ℝ) ^ 2 ≤ (Real.exp ((L : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_exp 2
        _ = Real.exp ((2 : ℕ) * ((L : ℝ) + 1)) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (2 * ((L : ℝ) + 1)) := by norm_num
    calc 200 * (n : ℝ) ^ 2 * Real.exp (-((L : ℝ) ^ 2) / 4)
        ≤ Real.exp 8 * Real.exp (2 * ((L : ℝ) + 1)) * Real.exp (-((L : ℝ) ^ 2) / 4) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul h200_exp hnsq (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (8 + 2 * ((L : ℝ) + 1) + -((L : ℝ) ^ 2) / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (8 + 2 * ((L : ℝ) + 1) - (L : ℝ) ^ 2 / 4) := by congr 1; ring
  have hexp_neg : 8 + 2 * ((L : ℝ) + 1) - (L : ℝ) ^ 2 / 4 < 0 := by nlinarith only [hLr]
  calc 200 * (n : ℝ) ^ 2 * Real.exp (-((L : ℝ) ^ 2) / 4)
      ≤ Real.exp (8 + 2 * ((L : ℝ) + 1) - (L : ℝ) ^ 2 / 4) := hprod
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
    _ = 1 := Real.exp_zero

private def finToZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma asymp_params_ok {n : ℕ} (hn : 2 ^ 3000 ≤ n) :
    let L := Nat.log 2 n
    let s := n / L ^ 2
    let k := n / L ^ 8
    let Δ := n / L ^ 40
    let t := n / L ^ 50
    let mE := s - t
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    let dbar : ℝ := (n : ℝ) * p ^ 3
    let δE : ℝ := 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * (L : ℝ)
    let cdev : ℝ := 5 * (t : ℝ) + 10 * Real.sqrt (n : ℝ) * (L : ℝ)
    t < n ∧ mE ≤ n - t ∧ t ≤ s ∧ 3 * s ≤ n ∧
    (0 : ℝ) < (L : ℝ) ∧ (L : ℝ) ≤ 2 * Real.sqrt (n : ℝ) ∧
    (1 - (s : ℝ) / (n : ℝ) ≤ 1 - p) ∧
    δE + 1 ≤ (Δ : ℝ) ∧
    12 * (k : ℝ) ≤ dbar - δE ∧
    0 < dbar - δE - 9 * (k : ℝ) ∧
    3 / (2 * (dbar - δE - 9 * (k : ℝ))) ≤ (L : ℝ) ^ 7 / (n : ℝ) ∧
    3 * Real.sqrt ((dbar + δE) + (mE : ℝ) * cdev) + 18 * (k : ℝ) +
      4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2 ∧
    ∀ mS : ℕ, mS ≤ 3 * k →
      0 < mE - mS ∧
      (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) +
        (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) *
          Real.sqrt (3 * (4 * (mE : ℝ) * δE ^ 2 +
            4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / (((mE - mS : ℕ) : ℝ))) ^ 2 +
            324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤
        (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)) := by
  intro L s k Δ t mE p dbar δE cdev
  have hL3000 : 3000 ≤ L := by
    have h := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hLr : (3000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3000
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith only [hLr]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith only [hLr]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hL100 : (L : ℝ) ^ 100 ≤ Real.sqrt (n : ℝ) := L_pow_100_le_sqrt_n hn
  have hL200_le_n : (L : ℝ) ^ 200 ≤ (n : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hL100 2
    rw [Real.sq_sqrt hn_pos.le, ← pow_mul] at hsq
    exact hsq
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 100 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 100)]
    calc Real.sqrt (n : ℝ) * (L : ℝ) ^ 100
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hL100 (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsqrtL_le : Real.sqrt (n : ℝ) * (L : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 99 := by
    calc Real.sqrt (n : ℝ) * (L : ℝ)
        ≤ ((n : ℝ) / (L : ℝ) ^ 100) * (L : ℝ) := mul_le_mul_of_nonneg_right hsqrt_le hLpos.le
      _ = (n : ℝ) / (L : ℝ) ^ 99 := by field_simp [hLpos.ne']
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (L : ℝ) ^ a ≤ (L : ℝ) ^ b := fun hab =>
    pow_le_pow_right₀ hL1 hab
  have hdiv_pow : ∀ {a b : ℕ}, a ≤ b → (n : ℝ) / (L : ℝ) ^ b ≤ (n : ℝ) / (L : ℝ) ^ a := fun hab =>
    div_le_div_of_nonneg_left hn_pos.le (by positivity) (hpow_mono hab)
  have hone_le_n200 : (1 : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 200 :=
    (one_le_div (by positivity : (0 : ℝ) < (L : ℝ) ^ 200)).mpr hL200_le_n
  have hdiv_le_self : ∀ {d : ℕ}, 0 < d → ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    intro d hd
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast Nat.div_mul_le_self n d
  have hdiv_ge_sub : ∀ {d : ℕ}, 0 < d → (n : ℝ) / (d : ℝ) - 1 ≤ ((n / d : ℕ) : ℝ) := by
    intro d hd
    have hlt : n < (n / d + 1) * d := by
      have h1 := Nat.div_add_mod n d
      have h2 := Nat.mod_lt n hd
      nlinarith
    have hlt_r : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    have hdiv_lt : (n : ℝ) / (d : ℝ) < ((n / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ (Nat.cast_pos.mpr hd)).mpr hlt_r
    linarith only [hdiv_lt]
  have hs_hi : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have h := hdiv_le_self (d := L ^ 2) (by positivity); push_cast at h; exact h
  have hs_lo : (n : ℝ) / (L : ℝ) ^ 2 - 1 ≤ (s : ℝ) := by
    have h := hdiv_ge_sub (d := L ^ 2) (by positivity); push_cast at h; exact h
  have hk_hi : (k : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 8 := by
    have h := hdiv_le_self (d := L ^ 8) (by positivity); push_cast at h; exact h
  have hΔ_lo : (n : ℝ) / (L : ℝ) ^ 40 - 1 ≤ (Δ : ℝ) := by
    have h := hdiv_ge_sub (d := L ^ 40) (by positivity); push_cast at h; exact h
  have ht_hi : (t : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
    have h := hdiv_le_self (d := L ^ 50) (by positivity); push_cast at h; exact h
  have ht_le_s : t ≤ s := Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (by norm_num)) (by positivity)
  have hs_le_n3 : 3 * s ≤ n := by
    have h3 : 3 * (s : ℝ) ≤ (n : ℝ) := by
      have hL2 : (9 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hLr]
      have h1 : (n : ℝ) / (L : ℝ) ^ 2 ≤ (n : ℝ) / 9 :=
        div_le_div_of_nonneg_left hn_pos.le (by norm_num) hL2
      linarith only [hs_hi, h1]
    exact_mod_cast h3
  have ht_lt_n : t < n := by omega
  have hmE_le_nt : mE ≤ n - t := by omega
  have hL_le_2sqrt : (L : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : (L : ℝ) ≤ (L : ℝ) ^ 100 := le_self_pow₀ hL1 (by norm_num)
    linarith only [h1, hL100]
  have hp_le_sn : p ≤ (s : ℝ) / (n : ℝ) := by
    have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt_n)
    rw [div_le_div_iff₀ hnt_pos hn_pos]
    have hmE_r : (mE : ℝ) = (s : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_s
    have hnt_r : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub ht_lt_n.le
    rw [hmE_r, hnt_r]
    have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show s ≤ n by omega)
    nlinarith only [hsn, show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
  have hp_hi : p ≤ 1 / (L : ℝ) ^ 2 := by
    calc p ≤ (s : ℝ) / (n : ℝ) := hp_le_sn
      _ ≤ ((n : ℝ) / (L : ℝ) ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hs_hi hn_pos.le
      _ = 1 / (L : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hmE_lo : (9 / 10 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) ≤ (mE : ℝ) := by
    have hmE_r : (mE : ℝ) = (s : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_s
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 / 20 := by
      have hL198 : (20 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 200 := by
        have h1 : (20 : ℝ) ≤ (L : ℝ) ^ 198 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (20 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 198 * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 200 := by ring
      have := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 20 * (L : ℝ) ^ 2) hL198
      rw [div_mul_eq_div_div_swap] at this
      linarith only [hone_le_n200, this]
    have h2 : (n : ℝ) / (L : ℝ) ^ 50 ≤ (n : ℝ) / (L : ℝ) ^ 2 / 20 := by
      have hL48 : (20 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 50 := by
        have h1 : (20 : ℝ) ≤ (L : ℝ) ^ 48 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (20 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 48 * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 50 := by ring
      have := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 20 * (L : ℝ) ^ 2) hL48
      rw [div_mul_eq_div_div_swap] at this
      exact this
    linarith only [hmE_r, hs_lo, ht_hi, h1, h2]
  have hp_lo : (9 / 10 : ℝ) / (L : ℝ) ^ 2 ≤ p := by
    have hnt_le : ((n - t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t
    have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt_n)
    calc (9 / 10 : ℝ) / (L : ℝ) ^ 2
        = ((9 / 10 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2)) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (mE : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hmE_lo hn_pos.le
      _ ≤ (mE : ℝ) / ((n - t : ℕ) : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnt_pos hnt_le
  have hdbar_lo : (1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) ≤ dbar := by
    have hp3 : (1 / 2 : ℝ) / (L : ℝ) ^ 6 ≤ p ^ 3 := by
      calc (1 / 2 : ℝ) / (L : ℝ) ^ 6
          ≤ ((9 / 10 : ℝ) / (L : ℝ) ^ 2) ^ 3 := by
            rw [div_pow, ← pow_mul]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ p ^ 3 := pow_le_pow_left₀ (by positivity) hp_lo 3
    calc (1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6)
        = (n : ℝ) * ((1 / 2 : ℝ) / (L : ℝ) ^ 6) := by ring
      _ ≤ (n : ℝ) * p ^ 3 := mul_le_mul_of_nonneg_left hp3 hn_pos.le
  have hdbar_hi : dbar ≤ (n : ℝ) / (L : ℝ) ^ 6 := by
    have hp0 : 0 ≤ p := le_trans (by positivity) hp_lo
    have hp3 : p ^ 3 ≤ 1 / (L : ℝ) ^ 6 := by
      calc p ^ 3 ≤ (1 / (L : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hp0 hp_hi 3
        _ = 1 / (L : ℝ) ^ 6 := by rw [div_pow, one_pow, ← pow_mul]
    calc dbar = (n : ℝ) * p ^ 3 := rfl
      _ ≤ (n : ℝ) * (1 / (L : ℝ) ^ 6) := mul_le_mul_of_nonneg_left hp3 hn_pos.le
      _ = (n : ℝ) / (L : ℝ) ^ 6 := by ring
  have hδE_hi : δE ≤ 4 * ((n : ℝ) / (L : ℝ) ^ 50) := by
    have h4 : 4 * (Real.sqrt (n : ℝ) * (L : ℝ)) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
      have hL49 : (4 : ℝ) * (L : ℝ) ^ 50 ≤ (L : ℝ) ^ 99 := by
        have h1 : (4 : ℝ) ≤ (L : ℝ) ^ 49 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (4 : ℝ) * (L : ℝ) ^ 50 ≤ (L : ℝ) ^ 49 * (L : ℝ) ^ 50 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 99 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 4 * (L : ℝ) ^ 50) hL49
      have hmul : 4 * ((n : ℝ) / (L : ℝ) ^ 99) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
        rw [div_mul_eq_div_div_swap] at hdiv
        linarith only [hdiv]
      linarith only [hsqrtL_le, hmul]
    show 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * (L : ℝ) ≤ 4 * ((n : ℝ) / (L : ℝ) ^ 50)
    linarith only [ht_hi, h4]
  have hcdev_hi : cdev ≤ 6 * ((n : ℝ) / (L : ℝ) ^ 50) := by
    have h10 : 10 * (Real.sqrt (n : ℝ) * (L : ℝ)) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
      have hL49 : (10 : ℝ) * (L : ℝ) ^ 50 ≤ (L : ℝ) ^ 99 := by
        have h1 : (10 : ℝ) ≤ (L : ℝ) ^ 49 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (10 : ℝ) * (L : ℝ) ^ 50 ≤ (L : ℝ) ^ 49 * (L : ℝ) ^ 50 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 99 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 10 * (L : ℝ) ^ 50) hL49
      have hmul : 10 * ((n : ℝ) / (L : ℝ) ^ 99) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
        rw [div_mul_eq_div_div_swap] at hdiv
        linarith only [hdiv]
      linarith only [hsqrtL_le, hmul]
    show 5 * (t : ℝ) + 10 * Real.sqrt (n : ℝ) * (L : ℝ) ≤ 6 * ((n : ℝ) / (L : ℝ) ^ 50)
    linarith only [ht_hi, h10]
  have hδE_le_12 : δE ≤ (n : ℝ) / (L : ℝ) ^ 12 := by
    have hL38 : (4 : ℝ) * (L : ℝ) ^ 12 ≤ (L : ℝ) ^ 50 := by
      have h1 : (4 : ℝ) ≤ (L : ℝ) ^ 38 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
      calc (4 : ℝ) * (L : ℝ) ^ 12 ≤ (L : ℝ) ^ 38 * (L : ℝ) ^ 12 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (L : ℝ) ^ 50 := by ring
    have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 4 * (L : ℝ) ^ 12) hL38
    rw [div_mul_eq_div_div_swap] at hdiv
    linarith only [hδE_hi, hdiv]
  have hδE_le_8 : δE ≤ (n : ℝ) / (L : ℝ) ^ 8 :=
    le_trans hδE_le_12 (hdiv_pow (by norm_num))
  have houter : δE + 1 ≤ (Δ : ℝ) := by
    have h1 : 4 * ((n : ℝ) / (L : ℝ) ^ 50) ≤ (n : ℝ) / (L : ℝ) ^ 40 / 2 := by
      have hL10 : (8 : ℝ) * (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 50 := by
        have h1 : (8 : ℝ) ≤ (L : ℝ) ^ 10 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (8 : ℝ) * (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 10 * (L : ℝ) ^ 40 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 50 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 8 * (L : ℝ) ^ 40) hL10
      rw [div_mul_eq_div_div_swap] at hdiv
      linarith only [hdiv]
    have h2 : (2 : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 40 / 2 := by
      have hL160 : (4 : ℝ) * (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 200 := by
        have h1 : (4 : ℝ) ≤ (L : ℝ) ^ 160 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (4 : ℝ) * (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 160 * (L : ℝ) ^ 40 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 200 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 4 * (L : ℝ) ^ 40) hL160
      rw [div_mul_eq_div_div_swap] at hdiv
      linarith only [hone_le_n200, hdiv]
    linarith only [hδE_hi, h1, h2, hΔ_lo]
  have hL2_ge : (1000000 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hLr]
  have hn8_le_n6 : (n : ℝ) / (L : ℝ) ^ 8 ≤ ((n : ℝ) / (L : ℝ) ^ 6) / 1000000 := by
    have hL8 : (1000000 : ℝ) * (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 8 := by
      calc (1000000 : ℝ) * (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right hL2_ge (by positivity)
        _ = (L : ℝ) ^ 8 := by ring
    have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 1000000 * (L : ℝ) ^ 6) hL8
    rwa [div_mul_eq_div_div_swap] at hdiv
  have hdmin_lo : (1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) ≤ dbar - δE - 9 * (k : ℝ) := by
    linarith only [hdbar_lo, hδE_le_8, hk_hi, hn8_le_n6]
  have hdmax_hi : dbar + δE ≤ 2 * ((n : ℝ) / (L : ℝ) ^ 6) := by
    have hn6_pos : (0 : ℝ) < (n : ℝ) / (L : ℝ) ^ 6 := by positivity
    linarith only [hdbar_hi, hδE_le_8, hn8_le_n6, hn6_pos]
  have hdmin_pos : 0 < dbar - δE - 9 * (k : ℝ) := by
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) := by positivity
    linarith only [hdmin_lo, hpos]
  have hcov : 12 * (k : ℝ) ≤ dbar - δE := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hdmin_lo, hk_hi, hn8_le_n6, hk0]
  have hwmax : 3 / (2 * (dbar - δE - 9 * (k : ℝ))) ≤ (L : ℝ) ^ 7 / (n : ℝ) := by
    calc 3 / (2 * (dbar - δE - 9 * (k : ℝ)))
        ≤ 3 / (2 * ((1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hdmin_lo])
      _ = (9 / 2 : ℝ) * ((L : ℝ) ^ 6 / (n : ℝ)) := by field_simp [hn_pos.ne', hLpos.ne']; ring
      _ ≤ (L : ℝ) * ((L : ℝ) ^ 6 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hLr]) (by positivity)
      _ = (L : ℝ) ^ 7 / (n : ℝ) := by ring
  have hcoerc : 3 * Real.sqrt ((dbar + δE) + (mE : ℝ) * cdev) + 18 * (k : ℝ) +
      4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2 := by
    have hrad : (dbar + δE) + (mE : ℝ) * cdev ≤ (3 * ((n : ℝ) / (L : ℝ) ^ 26)) ^ 2 := by
      have hmE_hi : (mE : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
        have : mE ≤ s := Nat.sub_le s t
        exact le_trans (by exact_mod_cast this) hs_hi
      have hterm2 : (mE : ℝ) * cdev ≤ 6 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 52) := by
        calc (mE : ℝ) * cdev ≤ ((n : ℝ) / (L : ℝ) ^ 2) * (6 * ((n : ℝ) / (L : ℝ) ^ 50)) :=
              mul_le_mul hmE_hi hcdev_hi (by positivity) (by positivity)
          _ = 6 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 52) := by ring
      have hterm1 : dbar + δE ≤ 2 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 52) := by
        have hL46 : (L : ℝ) ^ 46 ≤ (n : ℝ) := le_trans (hpow_mono (by norm_num)) hL200_le_n
        have h1 : (n : ℝ) / (L : ℝ) ^ 6 ≤ (n : ℝ) ^ 2 / (L : ℝ) ^ 52 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (n : ℝ) * (L : ℝ) ^ 52 = (n : ℝ) * (L : ℝ) ^ 46 * (L : ℝ) ^ 6 := by ring
            _ ≤ (n : ℝ) * (n : ℝ) * (L : ℝ) ^ 6 := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hL46 hn_pos.le
            _ = (n : ℝ) ^ 2 * (L : ℝ) ^ 6 := by ring
        linarith only [hdmax_hi, h1]
      have hsq : (3 * ((n : ℝ) / (L : ℝ) ^ 26)) ^ 2 = 9 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 52) := by ring
      have hnn : 0 ≤ (n : ℝ) ^ 2 / (L : ℝ) ^ 52 := by positivity
      linarith only [hterm1, hterm2, hsq, hnn]
    have hsqrt_rad : 3 * Real.sqrt ((dbar + δE) + (mE : ℝ) * cdev) ≤ 9 * ((n : ℝ) / (L : ℝ) ^ 8) := by
      calc 3 * Real.sqrt ((dbar + δE) + (mE : ℝ) * cdev)
          ≤ 3 * Real.sqrt ((3 * ((n : ℝ) / (L : ℝ) ^ 26)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
        _ = 3 * (3 * ((n : ℝ) / (L : ℝ) ^ 26)) := by rw [Real.sqrt_sq (by positivity)]
        _ = 9 * ((n : ℝ) / (L : ℝ) ^ 26) := by ring
        _ ≤ 9 * ((n : ℝ) / (L : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_left (hdiv_pow (by norm_num)) (by norm_num)
    linarith only [hsqrt_rad, hk_hi, hδE_le_8, hn8_le_n6, hdmin_lo]
  refine ⟨ht_lt_n, hmE_le_nt, ht_le_s, hs_le_n3, hLpos, hL_le_2sqrt,
    by linarith only [hp_le_sn], houter, hcov, hdmin_pos, hwmax, hcoerc, ?_⟩
  intro mS hmS
  have hmS_hi : (mS : ℝ) ≤ 3 * ((n : ℝ) / (L : ℝ) ^ 8) := by
    have : (mS : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hmS
    linarith only [this, hk_hi]
  have hmX_lo : (1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) ≤ (mE : ℝ) - (mS : ℝ) := by
    have h3 : 3 * ((n : ℝ) / (L : ℝ) ^ 8) ≤ (1 / 10 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) := by
      have hL6 : (30 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 8 := by
        have h1 : (30 : ℝ) ≤ (L : ℝ) ^ 6 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (30 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 6 * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 8 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 30 * (L : ℝ) ^ 2) hL6
      rw [div_mul_eq_div_div_swap] at hdiv
      linarith only [hdiv]
    linarith only [hmE_lo, hmS_hi, h3]
  have hmX_pos_r : (0 : ℝ) < (mE : ℝ) - (mS : ℝ) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) := by positivity
    linarith only [hmX_lo, this]
  have hmS_lt_mE : mS < mE := by
    have : (mS : ℝ) < (mE : ℝ) := by linarith only [hmX_pos_r]
    exact_mod_cast this
  refine ⟨Nat.sub_pos_of_lt hmS_lt_mE, ?_⟩
  have hmX_cast : ((mE - mS : ℕ) : ℝ) = (mE : ℝ) - (mS : ℝ) := Nat.cast_sub hmS_lt_mE.le
  rw [hmX_cast]
  have hmE_hi : (mE : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have : mE ≤ s := Nat.sub_le s t
    exact le_trans (by exact_mod_cast this) hs_hi
  have h9kd_div : 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ)) ≤ 36 * ((n : ℝ) / (L : ℝ) ^ 12) := by
    have hnum : 9 * (k : ℝ) * (dbar + δE) ≤ 18 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 14) := by
      have h1 : (k : ℝ) * (dbar + δE) ≤ ((n : ℝ) / (L : ℝ) ^ 8) * (2 * ((n : ℝ) / (L : ℝ) ^ 6)) :=
        mul_le_mul hk_hi hdmax_hi (by positivity) (by positivity)
      have h2 : 9 * (((n : ℝ) / (L : ℝ) ^ 8) * (2 * ((n : ℝ) / (L : ℝ) ^ 6))) =
          18 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 14) := by ring
      linarith only [h1, h2]
    calc 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))
        ≤ (18 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 14)) / ((1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hmX_lo
      _ = 36 * ((n : ℝ) / (L : ℝ) ^ 12) := by field_simp [hn_pos.ne', hLpos.ne']; ring
  have hSeps_le : 3 * (4 * (mE : ℝ) * δE ^ 2 +
      4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 +
      324 * (k : ℝ) ^ 2 * (dbar + δE)) ≤ (150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11)) ^ 2 := by
    have hT1 : 4 * (mE : ℝ) * δE ^ 2 ≤ 4 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by
      have h1 : δE ^ 2 ≤ ((n : ℝ) / (L : ℝ) ^ 12) ^ 2 := pow_le_pow_left₀ (by positivity) hδE_le_12 2
      have h2 : 4 * (mE : ℝ) * δE ^ 2 ≤ 4 * ((n : ℝ) / (L : ℝ) ^ 2) * ((n : ℝ) / (L : ℝ) ^ 12) ^ 2 := by
        apply mul_le_mul (by linarith only [hmE_hi]) h1 (sq_nonneg _) (by positivity)
      have h3 : 4 * ((n : ℝ) / (L : ℝ) ^ 2) * ((n : ℝ) / (L : ℝ) ^ 12) ^ 2 = 4 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 26) := by ring
      have h4 : (n : ℝ) ^ 3 / (L : ℝ) ^ 26 ≤ (n : ℝ) ^ 3 / (L : ℝ) ^ 22 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hpow_mono (by norm_num))
      linarith only [h2, h3, h4]
    have hT2 : 4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 ≤
        5476 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by
      have hsum37 : δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ)) ≤ 37 * ((n : ℝ) / (L : ℝ) ^ 12) := by
        linarith only [hδE_le_12, h9kd_div]
      have h1 : (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 ≤
          (37 * ((n : ℝ) / (L : ℝ) ^ 12)) ^ 2 := pow_le_pow_left₀ (by positivity) hsum37 2
      have h2 : 4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 ≤
          4 * ((n : ℝ) / (L : ℝ) ^ 2) * (37 * ((n : ℝ) / (L : ℝ) ^ 12)) ^ 2 :=
        mul_le_mul (by linarith only [hmE_hi]) h1 (sq_nonneg _) (by positivity)
      have h3 : 4 * ((n : ℝ) / (L : ℝ) ^ 2) * (37 * ((n : ℝ) / (L : ℝ) ^ 12)) ^ 2 =
          5476 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 26) := by ring
      have h4 : (n : ℝ) ^ 3 / (L : ℝ) ^ 26 ≤ (n : ℝ) ^ 3 / (L : ℝ) ^ 22 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hpow_mono (by norm_num))
      linarith only [h2, h3, h4]
    have hT3 : 324 * (k : ℝ) ^ 2 * (dbar + δE) ≤ 648 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by
      have h1 : (k : ℝ) ^ 2 ≤ ((n : ℝ) / (L : ℝ) ^ 8) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_hi 2
      have h2 : 324 * (k : ℝ) ^ 2 * (dbar + δE) ≤
          324 * ((n : ℝ) / (L : ℝ) ^ 8) ^ 2 * (2 * ((n : ℝ) / (L : ℝ) ^ 6)) :=
        mul_le_mul (by linarith only [h1]) hdmax_hi (by positivity) (by positivity)
      have h3 : 324 * ((n : ℝ) / (L : ℝ) ^ 8) ^ 2 * (2 * ((n : ℝ) / (L : ℝ) ^ 6)) =
          648 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by ring
      linarith only [h2, h3]
    have hsq_rhs : (150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11)) ^ 2 =
        22500 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    have hnn : 0 ≤ (n : ℝ) ^ 3 / (L : ℝ) ^ 22 := by positivity
    linarith only [hT1, hT2, hT3, hsq_rhs, hnn]
  have htermA : (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) ≤ 33 / (L : ℝ) ^ 2 := by
    have hnum : 2 * δE + 9 * (k : ℝ) ≤ 11 * ((n : ℝ) / (L : ℝ) ^ 8) := by
      linarith only [hδE_le_8, hk_hi]
    calc (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ))
        ≤ (11 * ((n : ℝ) / (L : ℝ) ^ 8)) / ((1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hdmin_lo
      _ = 33 / (L : ℝ) ^ 2 := by field_simp [hn_pos.ne', hLpos.ne']; ring
  have hden_lo : (1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 9) ≤
      (dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)) := by
    have h14 : (1 / 4 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) ≤ dbar - δE - 9 * (k : ℝ) := by
      have hpos : 0 ≤ (n : ℝ) / (L : ℝ) ^ 6 := by positivity
      linarith only [hdmin_lo, hpos]
    have hsq14 : (1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3) ≤ Real.sqrt (dbar - δE - 9 * (k : ℝ)) := by
      have heq : (1 / 4 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) = ((1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3)) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [heq] at h14
      calc (1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3)
          = Real.sqrt (((1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (dbar - δE - 9 * (k : ℝ)) := Real.sqrt_le_sqrt h14
    calc (1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 9)
        = ((1 / 4 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6)) * ((1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3)) := by ring
      _ ≤ (dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)) :=
          mul_le_mul h14 hsq14 (by positivity) hdmin_pos.le
  have htermB : (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) *
      Real.sqrt (3 * (4 * (mE : ℝ) * δE ^ 2 +
        4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 +
        324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤ 7200 / (L : ℝ) ^ 2 := by
    have hsqrt_le_150 : Real.sqrt (3 * (4 * (mE : ℝ) * δE ^ 2 +
        4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 +
        324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤ 150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11) := by
      calc _ ≤ Real.sqrt ((150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11)) ^ 2) := Real.sqrt_le_sqrt hSeps_le
        _ = 150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11) := Real.sqrt_sq (by positivity)
    have h6_le : 6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ))) ≤
        6 / ((1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 9)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_lo
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc _ ≤ (6 / ((1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 9))) *
            (150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11)) :=
          mul_le_mul h6_le hsqrt_le_150 (Real.sqrt_nonneg _) (by positivity)
      _ = 7200 / (L : ℝ) ^ 2 := by field_simp [hn_pos.ne', hsn_pos.ne', hLpos.ne']; ring
  have hrhs_lo : (1 / 48 : ℝ) ≤ (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)) := by
    calc (1 / 48 : ℝ)
        = ((1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6)) / (8 * (2 * ((n : ℝ) / (L : ℝ) ^ 6))) := by
          field_simp [hn_pos.ne', hLpos.ne']; ring
      _ ≤ (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)) :=
          div_le_div₀ (by positivity) hdmin_lo (by positivity) (by linarith only [hdmax_hi])
  have hsum_lt : 33 / (L : ℝ) ^ 2 + 7200 / (L : ℝ) ^ 2 ≤ 1 / 48 := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 48)]
    linarith only [hL2_ge]
  linarith only [htermA, htermB, hsum_lt, hrhs_lo]

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1.H2 := by
  open Green97 OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H2 in
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h => h)
  have hge : ∀ᶠ n : ℕ in toroidalDegrees, 2 ^ 3000 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop (2 ^ 3000))
  filter_upwards [hmod, hge] with n hmodn hn
  dsimp only
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have : NeZero n := ⟨by omega⟩
  have hodd : Odd n := by rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  set L := Nat.log 2 n
  set s := n / L ^ 2
  set k := n / L ^ 8
  set Δ := n / L ^ 40
  set t := n / L ^ 50
  set mE := s - t
  let dm : Fin n × Fin n → ZMod n := fun p => (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp : Fin n × Fin n → ZMod n := fun p => (p.2.val : ZMod n) + (p.1.val : ZMod n)
  intro B1 B2 B3 B4 hB1 hB2 hB3 hB4
  let e := finToZMod n
  let B : Fin 4 → Finset (ZMod n) := fun i =>
    match i with
    | ⟨0, _⟩ => B1.map e.toEmbedding
    | ⟨1, _⟩ => B2.map e.toEmbedding
    | ⟨2, _⟩ => B3
    | ⟨3, _⟩ => B4
  have hBcard : ∀ i : Fin 4, (B i).card = t := by
    intro i; fin_cases i
    · simp [B, hB1]
    · simp [B, hB2]
    · exact hB3
    · exact hB4
  rcases asymp_params_ok hn with
    ⟨ht_lt, hmE_le, ht_le_s, h3s_le, hLpos, hL_le_2sqrt, h1p_ge, houter, hcov,
     hdmin_pos, hwmax, hcoerc, hhy_all⟩
  have hunion := union_bound_lt_one hn
  rcases exists_quasirandom_outer_reserve hodd B hBcard ht_lt hmE_le hLpos hL_le_2sqrt hunion with
    ⟨E, hEdisj, hEcard, hEout, hEin, hEcodeg⟩
  set p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
  set dbar : ℝ := (n : ℝ) * p ^ 3
  set δE : ℝ := 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * (L : ℝ)
  set μ_c : ℝ := (n : ℝ) * p ^ 5
  set cdev : ℝ := 5 * (t : ℝ) + 10 * Real.sqrt (n : ℝ) * (L : ℝ)
  let E1 : Finset (Fin n) := (E 0).map e.symm.toEmbedding
  let E2 : Finset (Fin n) := (E 1).map e.symm.toEmbedding
  let E3 : Finset (ZMod n) := E 2
  let E4 : Finset (ZMod n) := E 3
  let D : ℕ := Nat.floor ((n : ℝ) * (1 - p) ^ 3)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt))).mpr (by exact_mod_cast hmE_le)
  have hD_lo : n - 3 * s ≤ D := by
    refine Nat.le_floor ?_
    have hsn : (3 * s : ℕ) ≤ n := h3s_le
    rw [Nat.cast_sub hsn, Nat.cast_mul, Nat.cast_ofNat]
    have h1p3 : 1 - 3 * p ≤ (1 - p) ^ 3 := by nlinarith only [hp0, hp1, sq_nonneg p]
    have hps : p ≤ (s : ℝ) / (n : ℝ) := by linarith only [h1p_ge]
    have hnp_le : (n : ℝ) * p ≤ (s : ℝ) := (le_div_iff₀' (Nat.cast_pos.mpr hn_pos)).mp hps
    have hmul : (n : ℝ) * (1 - 3 * p) ≤ (n : ℝ) * (1 - p) ^ 3 :=
      mul_le_mul_of_nonneg_left h1p3 (Nat.cast_nonneg n)
    linarith only [hmul, hnp_le]
  have hD_hi : D ≤ n := by
    refine Nat.floor_le_of_le ?_
    have h1p3 : (1 - p) ^ 3 ≤ 1 := by
      calc (1 - p) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by linarith only [hp1]) (by linarith only [hp0]) 3
        _ = 1 := one_pow 3
    have hmul : (n : ℝ) * (1 - p) ^ 3 ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left h1p3 (Nat.cast_nonneg n)
    linarith only [hmul]
  have hD_close : |(D : ℝ) - (n : ℝ) * (1 - p) ^ 3| ≤ 1 := by
    have hnn : 0 ≤ (n : ℝ) * (1 - p) ^ 3 := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith only [hp1]) 3)
    have h1 := Nat.floor_le hnn
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * (1 - p) ^ 3)
    rw [abs_le]; exact ⟨by linarith only [h2], by linarith only [h1]⟩
  have hmem_E1 : ∀ x : Fin n, x ∈ E1 ↔ e x ∈ E 0 := by
    intro x; simp only [E1, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨z, hz, hzx⟩ => by rw [← hzx, Equiv.apply_symm_apply]; exact hz,
           fun hx => ⟨e x, hx, Equiv.symm_apply_apply e x⟩⟩
  have hmem_E2 : ∀ x : Fin n, x ∈ E2 ↔ e x ∈ E 1 := by
    intro x; simp only [E2, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨z, hz, hzx⟩ => by rw [← hzx, Equiv.apply_symm_apply]; exact hz,
           fun hx => ⟨e x, hx, Equiv.symm_apply_apply e x⟩⟩
  have hmem_B1 : ∀ x : Fin n, x ∈ B1 ↔ e x ∈ B 0 := by
    intro x; simp only [B, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [← e.injective hyx]⟩
  have hmem_B2 : ∀ x : Fin n, x ∈ B2 ↔ e x ∈ B 1 := by
    intro x; simp only [B, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [← e.injective hyx]⟩
  have hdisj1 : Disjoint E1 B1 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp (hEdisj 0) ((hmem_E1 x).mp hx1) ((hmem_B1 x).mp hx2)
  have hdisj2 : Disjoint E2 B2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp (hEdisj 1) ((hmem_E2 x).mp hx1) ((hmem_B2 x).mp hx2)
  have hok_of_abs : ∀ d : ℕ, |(d : ℝ) - (n : ℝ) * (1 - p) ^ 3| ≤ δE → D ≤ d + Δ ∧ d ≤ D + Δ := by
    intro d hd
    have htri : |(d : ℝ) - (D : ℝ)| ≤ δE + 1 := by
      have := abs_add_le ((d : ℝ) - (n : ℝ) * (1 - p) ^ 3) ((n : ℝ) * (1 - p) ^ 3 - (D : ℝ))
      rw [abs_sub_comm ((n : ℝ) * (1 - p) ^ 3) (D : ℝ)] at this
      simp only [sub_add_sub_cancel] at this
      linarith only [this, hd, hD_close]
    have hab := abs_le.mp htri
    have h1 : (D : ℝ) ≤ (d : ℝ) + (Δ : ℝ) := by linarith only [hab.1, houter]
    have h2 : (d : ℝ) ≤ (D : ℝ) + (Δ : ℝ) := by linarith only [hab.2, houter]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hcov_of_abs : ∀ d : ℕ, |(d : ℝ) - dbar| ≤ δE → 12 * k ≤ d := by
    intro d hd
    have hab := abs_le.mp hd
    have h1 : 12 * (k : ℝ) ≤ (d : ℝ) := by linarith only [hab.1, hcov]
    exact_mod_cast h1
  have hpi_eq : ∀ q : Fin n × Fin n,
      pi n 0 (e q.1, e q.2) = e q.1 ∧ pi n 1 (e q.1, e q.2) = e q.2 ∧
      pi n 2 (e q.1, e q.2) = dm q ∧ pi n 3 (e q.1, e q.2) = dp q := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  let eProd : (Fin n × Fin n) ≃ (ZMod n × ZMod n) := Equiv.prodCongr e e
  refine ⟨E1, E2, E1, E2, E3, E4, E3, E4, D,
    hdisj1, hdisj2, hEdisj 2, hEdisj 3,
    Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
    by simp only [E1, Finset.card_map, hEcard 0]; rfl,
    by simp only [E2, Finset.card_map, hEcard 1]; rfl,
    hEcard 2, hEcard 3,
    hD_lo, hD_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    apply hok_of_abs
    have hcard_eq : (Finset.univ.filter fun c : Fin n =>
        r ∉ E1 ∪ B1 ∧ c ∉ E2 ∪ B2 ∧ dm (r, c) ∉ E3 ∪ B3 ∧ dp (r, c) ∉ E4 ∪ B4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 0 q = e r ∧ ∀ j : Fin 4, j ≠ 0 → pi n j q ∉ E j ∪ B j).card := by
      refine Finset.card_bij (fun c _ => (e r, e c)) ?_ ?_ ?_
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨_, hc2, hcm, hcp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · change e c ∉ E 1 ∪ B 1
          simpa only [Finset.mem_union, not_or, hmem_E2, hmem_B2] using hc2
        · exact hcm
        · exact hcp
      · intro c1 _ c2 _ hEq; exact e.injective (congrArg Prod.snd hEq)
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq0, hqrest⟩
        refine ⟨e.symm q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, ?_, ?_, ?_⟩,
          Prod.ext hq0.symm (Equiv.apply_symm_apply e q.2)⟩
        · have h1 := hqrest 1 (by decide)
          simpa only [Finset.mem_union, not_or, pi, hmem_E2, hmem_B2, Equiv.apply_symm_apply] using h1
        · have h2 := hqrest 2 (by decide)
          have hdm : dm (r, e.symm q.2) = pi n 2 q := by
            change e (e.symm q.2) - e r = q.2 - q.1
            rw [Equiv.apply_symm_apply, ← hq0]; rfl
          rwa [hdm]
        · have h3 := hqrest 3 (by decide)
          have hdp : dp (r, e.symm q.2) = pi n 3 q := by
            change e (e.symm q.2) + e r = q.2 + q.1
            rw [Equiv.apply_symm_apply, ← hq0]; rfl
          rwa [hdp]
    rw [hcard_eq]; exact hEout 0 (e r)
  · intro c hc
    apply hok_of_abs
    have hcard_eq : (Finset.univ.filter fun r : Fin n =>
        r ∉ E1 ∪ B1 ∧ c ∉ E2 ∪ B2 ∧ dm (r, c) ∉ E3 ∪ B3 ∧ dp (r, c) ∉ E4 ∪ B4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 1 q = e c ∧ ∀ j : Fin 4, j ≠ 1 → pi n j q ∉ E j ∪ B j).card := by
      refine Finset.card_bij (fun r _ => (e r, e c)) ?_ ?_ ?_
      · intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨hr1, _, hrm, hrp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j hj => ?_⟩
        fin_cases j
        · change e r ∉ E 0 ∪ B 0
          simpa only [Finset.mem_union, not_or, hmem_E1, hmem_B1] using hr1
        · exact absurd rfl hj
        · exact hrm
        · exact hrp
      · intro r1 _ r2 _ hEq; exact e.injective (congrArg Prod.fst hEq)
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq1, hqrest⟩
        refine ⟨e.symm q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hc, ?_, ?_⟩,
          Prod.ext (Equiv.apply_symm_apply e q.1) hq1.symm⟩
        · have h0 := hqrest 0 (by decide)
          simpa only [Finset.mem_union, not_or, pi, hmem_E1, hmem_B1, Equiv.apply_symm_apply] using h0
        · have h2 := hqrest 2 (by decide)
          have hdm : dm (e.symm q.1, c) = pi n 2 q := by
            change e c - e (e.symm q.1) = q.2 - q.1
            rw [Equiv.apply_symm_apply, ← hq1]; rfl
          rwa [hdm]
        · have h3 := hqrest 3 (by decide)
          have hdp : dp (e.symm q.1, c) = pi n 3 q := by
            change e c + e (e.symm q.1) = q.2 + q.1
            rw [Equiv.apply_symm_apply, ← hq1]; rfl
          rwa [hdp]
    rw [hcard_eq]; exact hEout 1 (e c)
  · intro m hm
    apply hok_of_abs
    have hcard_eq : (Finset.univ.filter fun q : Fin n × Fin n =>
        (q.1 ∉ E1 ∪ B1 ∧ q.2 ∉ E2 ∪ B2 ∧ dm q ∉ E3 ∪ B3 ∧ dp q ∉ E4 ∪ B4) ∧ dm q = m).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 2 q = m ∧ ∀ j : Fin 4, j ≠ 2 → pi n j q ∉ E j ∪ B j).card := by
      refine Finset.card_bij (fun q _ => eProd q) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨⟨hq1, hq2, _, hq4⟩, hqm⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm, fun j hj => ?_⟩
        fin_cases j
        · change e q.1 ∉ E 0 ∪ B 0
          simpa only [Finset.mem_union, not_or, hmem_E1, hmem_B1] using hq1
        · change e q.2 ∉ E 1 ∪ B 1
          simpa only [Finset.mem_union, not_or, hmem_E2, hmem_B2] using hq2
        · exact absurd rfl hj
        · exact hq4
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq2, hqrest⟩
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
          Equiv.apply_symm_apply eProd q⟩
        · have h0 := hqrest 0 (by decide)
          simpa only [Finset.mem_union, not_or, pi, eProd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_fst, hmem_E1, hmem_B1, Equiv.apply_symm_apply] using h0
        · have h1 := hqrest 1 (by decide)
          simpa only [Finset.mem_union, not_or, pi, eProd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_snd, hmem_E2, hmem_B2, Equiv.apply_symm_apply] using h1
        · have hdm : dm (eProd.symm q) = m := by
            change e (e.symm q.2) - e (e.symm q.1) = m
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq2
          rw [hdm]; exact hm
        · have h3 := hqrest 3 (by decide)
          have hdp : dp (eProd.symm q) = pi n 3 q := by
            change e (e.symm q.2) + e (e.symm q.1) = q.2 + q.1
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rwa [hdp]
        · change e (e.symm q.2) - e (e.symm q.1) = m
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq2
    rw [hcard_eq]; exact hEout 2 m
  · intro u hu
    apply hok_of_abs
    have hcard_eq : (Finset.univ.filter fun q : Fin n × Fin n =>
        (q.1 ∉ E1 ∪ B1 ∧ q.2 ∉ E2 ∪ B2 ∧ dm q ∉ E3 ∪ B3 ∧ dp q ∉ E4 ∪ B4) ∧ dp q = u).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 3 q = u ∧ ∀ j : Fin 4, j ≠ 3 → pi n j q ∉ E j ∪ B j).card := by
      refine Finset.card_bij (fun q _ => eProd q) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨⟨hq1, hq2, hq3, _⟩, hqu⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu, fun j hj => ?_⟩
        fin_cases j
        · change e q.1 ∉ E 0 ∪ B 0
          simpa only [Finset.mem_union, not_or, hmem_E1, hmem_B1] using hq1
        · change e q.2 ∉ E 1 ∪ B 1
          simpa only [Finset.mem_union, not_or, hmem_E2, hmem_B2] using hq2
        · exact hq3
        · exact absurd rfl hj
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq3, hqrest⟩
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
          Equiv.apply_symm_apply eProd q⟩
        · have h0 := hqrest 0 (by decide)
          simpa only [Finset.mem_union, not_or, pi, eProd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_fst, hmem_E1, hmem_B1, Equiv.apply_symm_apply] using h0
        · have h1 := hqrest 1 (by decide)
          simpa only [Finset.mem_union, not_or, pi, eProd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_snd, hmem_E2, hmem_B2, Equiv.apply_symm_apply] using h1
        · have h2 := hqrest 2 (by decide)
          have hdm : dm (eProd.symm q) = pi n 2 q := by
            change e (e.symm q.2) - e (e.symm q.1) = q.2 - q.1
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rwa [hdm]
        · have hdp : dp (eProd.symm q) = u := by
            change e (e.symm q.2) + e (e.symm q.1) = u
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq3
          rw [hdp]; exact hu
        · change e (e.symm q.2) + e (e.symm q.1) = u
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq3
    rw [hcard_eq]; exact hEout 3 u
  · intro r _
    apply hcov_of_abs
    have hcard_eq : (Finset.univ.filter fun c : Fin n => c ∈ E2 ∧ dm (r, c) ∈ E3 ∧ dp (r, c) ∈ E4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 0 q = e r ∧ ∀ j : Fin 4, j ≠ 0 → pi n j q ∈ E j).card := by
      refine Finset.card_bij (fun c _ => (e r, e c)) ?_ ?_ ?_
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨hc2, hcm, hcp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · exact (hmem_E2 c).mp hc2
        · exact hcm
        · exact hcp
      · intro c1 _ c2 _ hEq; exact e.injective (congrArg Prod.snd hEq)
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq0, hqrest⟩
        refine ⟨e.symm q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
          Prod.ext hq0.symm (Equiv.apply_symm_apply e q.2)⟩
        · rw [hmem_E2, Equiv.apply_symm_apply]; exact hqrest 1 (by decide)
        · change e (e.symm q.2) - e r ∈ E 2
          rw [Equiv.apply_symm_apply, ← hq0]; exact hqrest 2 (by decide)
        · change e (e.symm q.2) + e r ∈ E 3
          rw [Equiv.apply_symm_apply, ← hq0]; exact hqrest 3 (by decide)
    rw [hcard_eq]; exact hEin 0 (e r)
  · intro c _
    apply hcov_of_abs
    have hcard_eq : (Finset.univ.filter fun r : Fin n => r ∈ E1 ∧ dm (r, c) ∈ E3 ∧ dp (r, c) ∈ E4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 1 q = e c ∧ ∀ j : Fin 4, j ≠ 1 → pi n j q ∈ E j).card := by
      refine Finset.card_bij (fun r _ => (e r, e c)) ?_ ?_ ?_
      · intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨hr1, hrm, hrp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j hj => ?_⟩
        fin_cases j
        · exact (hmem_E1 r).mp hr1
        · exact absurd rfl hj
        · exact hrm
        · exact hrp
      · intro r1 _ r2 _ hEq; exact e.injective (congrArg Prod.fst hEq)
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq1, hqrest⟩
        refine ⟨e.symm q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
          Prod.ext (Equiv.apply_symm_apply e q.1) hq1.symm⟩
        · rw [hmem_E1, Equiv.apply_symm_apply]; exact hqrest 0 (by decide)
        · change e c - e (e.symm q.1) ∈ E 2
          rw [Equiv.apply_symm_apply, ← hq1]; exact hqrest 2 (by decide)
        · change e c + e (e.symm q.1) ∈ E 3
          rw [Equiv.apply_symm_apply, ← hq1]; exact hqrest 3 (by decide)
    rw [hcard_eq]; exact hEin 1 (e c)
  · intro m _
    apply hcov_of_abs
    have hcard_eq : (Finset.univ.filter fun q : Fin n × Fin n =>
        dm q = m ∧ q.1 ∈ E1 ∧ q.2 ∈ E2 ∧ dp q ∈ E4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 2 q = m ∧ ∀ j : Fin 4, j ≠ 2 → pi n j q ∈ E j).card := by
      refine Finset.card_bij (fun q _ => eProd q) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hqm, hq1, hq2, hq4⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm, fun j hj => ?_⟩
        fin_cases j
        · exact (hmem_E1 q.1).mp hq1
        · exact (hmem_E2 q.2).mp hq2
        · exact absurd rfl hj
        · exact hq4
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq2, hqrest⟩
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
          Equiv.apply_symm_apply eProd q⟩
        · change e (e.symm q.2) - e (e.symm q.1) = m
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq2
        · change e.symm q.1 ∈ E1; rw [hmem_E1, Equiv.apply_symm_apply]; exact hqrest 0 (by decide)
        · change e.symm q.2 ∈ E2; rw [hmem_E2, Equiv.apply_symm_apply]; exact hqrest 1 (by decide)
        · change e (e.symm q.2) + e (e.symm q.1) ∈ E 3
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hqrest 3 (by decide)
    rw [hcard_eq]; exact hEin 2 m
  · intro u _
    apply hcov_of_abs
    have hcard_eq : (Finset.univ.filter fun q : Fin n × Fin n =>
        dp q = u ∧ q.1 ∈ E1 ∧ q.2 ∈ E2 ∧ dm q ∈ E3).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 3 q = u ∧ ∀ j : Fin 4, j ≠ 3 → pi n j q ∈ E j).card := by
      refine Finset.card_bij (fun q _ => eProd q) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hqu, hq1, hq2, hq3⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu, fun j hj => ?_⟩
        fin_cases j
        · exact (hmem_E1 q.1).mp hq1
        · exact (hmem_E2 q.2).mp hq2
        · exact hq3
        · exact absurd rfl hj
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq3, hqrest⟩
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
          Equiv.apply_symm_apply eProd q⟩
        · change e (e.symm q.2) + e (e.symm q.1) = u
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq3
        · change e.symm q.1 ∈ E1; rw [hmem_E1, Equiv.apply_symm_apply]; exact hqrest 0 (by decide)
        · change e.symm q.2 ∈ E2; rw [hmem_E2, Equiv.apply_symm_apply]; exact hqrest 1 (by decide)
        · change e (e.symm q.2) - e (e.symm q.1) ∈ E 2
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hqrest 2 (by decide)
    rw [hcard_eq]; exact hEin 3 u
  · intro S1 S2 S3 S4 hS1 hS2 hS3 hS4 hS12 hS13 hS14 hS1k
    let S : Fin 4 → Finset (ZMod n) := fun i =>
      match i with
      | ⟨0, _⟩ => S1.map e.toEmbedding
      | ⟨1, _⟩ => S2.map e.toEmbedding
      | ⟨2, _⟩ => S3
      | ⟨3, _⟩ => S4
    have hSE : ∀ i : Fin 4, S i ⊆ E i := by
      intro i; fin_cases i
      · intro z hz
        rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact (hmem_E1 x).mp (hS1 hx)
      · intro z hz
        rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact (hmem_E2 x).mp (hS2 hx)
      · exact hS3
      · exact hS4
    have hScard : ∀ i : Fin 4, (S i).card = (S 0).card := by
      intro i; fin_cases i
      · rfl
      · simp [S, hS12]
      · simp [S, hS13]
      · simp [S, hS14]
    have hS0k : (S 0).card ≤ 3 * k := by simp [S, hS1k]
    have hEcard0 : ∀ i : Fin 4, (E i).card = (E 0).card := fun i => by rw [hEcard i, hEcard 0]
    have hdegE : ∀ i : Fin 4, ∀ v ∈ E i,
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, pi n j q ∈ E j).card : ℝ) - dbar| ≤ δE := by
      intro i v hv
      have hfilt : (Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, pi n j q ∈ E j) =
          (Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E j) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hqi, hall⟩; exact ⟨hqi, fun j _ => hall j⟩
        · rintro ⟨hqi, hrest⟩; refine ⟨hqi, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji; rw [hqi]; exact hv
          · exact hrest j hji
      rw [hfilt]; exact hEin i v
    have hcodegE : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u ∈ E i, ∀ u' ∈ E i, u ≠ u' →
        |((Finset.univ.filter fun x : ZMod n =>
            x ∈ E j ∧
            (∀ r : Fin 4, pi n r ((pairEquiv hodd i j hij).symm (u, x)) ∈ E r) ∧
            (∀ r : Fin 4, pi n r ((pairEquiv hodd i j hij).symm (u', x)) ∈ E r)).card : ℝ) - μ_c| ≤ cdev := by
      intro i j hij u hu u' hu' huu'
      have hfilt : (Finset.univ.filter fun x : ZMod n =>
            x ∈ E j ∧
            (∀ r : Fin 4, pi n r ((pairEquiv hodd i j hij).symm (u, x)) ∈ E r) ∧
            (∀ r : Fin 4, pi n r ((pairEquiv hodd i j hij).symm (u', x)) ∈ E r)) =
          (Finset.univ.filter fun x : ZMod n =>
            x ∈ E j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
              pi n r ((pairEquiv hodd i j hij).symm (u, x)) ∈ E r ∧
              pi n r ((pairEquiv hodd i j hij).symm (u', x)) ∈ E r) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨hxj, h1, h2⟩; exact ⟨hxj, fun r _ => ⟨h1 r, h2 r⟩⟩
        · rintro ⟨hxj, hR⟩
          refine ⟨hxj, fun r => ?_, fun r => ?_⟩
          · by_cases hri : r = i
            · subst hri; rw [pi_pairEquiv_symm_fst]; exact hu
            · by_cases hrj : r = j
              · subst hrj; rw [pi_pairEquiv_symm_snd]; exact hxj
              · exact (hR r ⟨hrj, hri, trivial⟩).1
          · by_cases hri : r = i
            · subst hri; rw [pi_pairEquiv_symm_fst]; exact hu'
            · by_cases hrj : r = j
              · subst hrj; rw [pi_pairEquiv_symm_snd]; exact hxj
              · exact (hR r ⟨hrj, hri, trivial⟩).2
      rw [hfilt]; exact hEcodeg i j hij u u' huu'
    rcases hhy_all (S 0).card hS0k with ⟨hmX_pos, hhy_small⟩
    have hmX_pos' : 0 < (E 0).card - (S 0).card := by rwa [hEcard 0]
    have hcoerc' : 3 * Real.sqrt ((dbar + δE) + ((E 0).card : ℝ) * cdev) + 18 * (k : ℝ) +
        4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2 := by
      rwa [hEcard 0]
    have hhy' : (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) +
        (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) *
          Real.sqrt (3 * (4 * ((E 0).card : ℝ) * δE ^ 2 +
            4 * ((E 0).card : ℝ) *
              (δE + 9 * (k : ℝ) * (dbar + δE) / ((((E 0).card - (S 0).card : ℕ) : ℝ))) ^ 2 +
            324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤
        (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)) := by
      rwa [hEcard 0]
    rcases frac_matching_of_quasirandom hodd E S hSE hEcard0 hScard hS0k
      (by positivity) (by positivity) (by positivity)
      hdegE hcodegE hmX_pos' hdmin_pos hcoerc' hhy' hwmax with ⟨wZ, hwZ_b, hwZ_supp, hwZ_marg⟩
    refine ⟨fun q => wZ (eProd q), fun q => hwZ_b (eProd q), ?_, ?_, ?_, ?_, ?_⟩
    · intro q hnot
      apply hwZ_supp (eProd q)
      intro hall; apply hnot
      have h0 := Finset.mem_sdiff.mp (hall 0)
      have h1 := Finset.mem_sdiff.mp (hall 1)
      have h2 := hall 2
      have h3 := hall 3
      refine ⟨Finset.mem_sdiff.mpr ⟨(hmem_E1 q.1).mpr h0.1, fun h => h0.2 (Finset.mem_map.mpr ⟨q.1, h, rfl⟩)⟩,
        Finset.mem_sdiff.mpr ⟨(hmem_E2 q.2).mpr h1.1, fun h => h1.2 (Finset.mem_map.mpr ⟨q.2, h, rfl⟩)⟩,
        h2, h3⟩
    · intro r hr
      rcases Finset.mem_sdiff.mp hr with ⟨hrE, hrS⟩
      have hrX : e r ∈ E 0 \ S 0 := Finset.mem_sdiff.mpr ⟨(hmem_E1 r).mp hrE, fun h => by
        rcases Finset.mem_map.mp h with ⟨x, hx, hxe⟩
        exact hrS (e.injective hxe ▸ hx)⟩
      rw [← hwZ_marg 0 (e r) hrX]
      refine Finset.sum_nbij (fun c => (e r, e c)) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro c1 _ c2 _ hEq; exact e.injective (congrArg Prod.snd hEq)
      · intro q hq
        exact ⟨e.symm q.2, Finset.mem_univ _,
          Prod.ext (Finset.mem_filter.mp hq).2.symm (Equiv.apply_symm_apply e q.2)⟩
      · intro _ _; rfl
    · intro c hc
      rcases Finset.mem_sdiff.mp hc with ⟨hcE, hcS⟩
      have hcX : e c ∈ E 1 \ S 1 := Finset.mem_sdiff.mpr ⟨(hmem_E2 c).mp hcE, fun h => by
        rcases Finset.mem_map.mp h with ⟨x, hx, hxe⟩
        exact hcS (e.injective hxe ▸ hx)⟩
      rw [← hwZ_marg 1 (e c) hcX]
      refine Finset.sum_nbij (fun r => (e r, e c)) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro r1 _ r2 _ hEq; exact e.injective (congrArg Prod.fst hEq)
      · intro q hq
        exact ⟨e.symm q.1, Finset.mem_univ _,
          Prod.ext (Equiv.apply_symm_apply e q.1) (Finset.mem_filter.mp hq).2.symm⟩
      · intro _ _; rfl
    · intro m hm
      rw [← hwZ_marg 2 m hm]
      refine Finset.sum_nbij eProd ?_ ?_ ?_ ?_
      · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply eProd q⟩
        change e (e.symm q.2) - e (e.symm q.1) = m
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2
      · intro _ _; rfl
    · intro u hu
      rw [← hwZ_marg 3 u hu]
      refine Finset.sum_nbij eProd ?_ ?_ ?_ ?_
      · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply eProd q⟩
        change e (e.symm q.2) + e (e.symm q.1) = u
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2
      · intro _ _; rfl
