import OMAStatements.S_arxiv_2110_10294
import Mathlib

-- Reduction arxiv-2110.10294.R2 of Existence of stationary ballistic deposition on the infinite lattice
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Compare growth rates for the initial profiles x ↦ M x₁. If the invariant laws
obtained from all these profiles agree, the slope lost in the limit has to be
paid in growth, so the rate is affine in M. A finite box comparison excludes
this. An exponential moment bound and superadditivity connect the finite box
means with the rates.
-/

namespace OMA.R_arxiv_2110_10294_R2
open OMA.S_arxiv_2110_10294 MeasureTheory Filter
open scoped BigOperators Topology

/-- Restarting: the mean heights at the origin of the box processes are
superadditive in time when the radius of the box is allowed to grow. -/
def H1 : Prop := ∀ (d : ℕ) (hd : 0 < d) (M m n R S : ℕ),
    (Real.exp (-(Fintype.card (Box d R) : ℝ) * m) *
      ∑' j : ℕ, ((m : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d R,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => ((M : ℕ) : ℤ) * x ⟨0, hd⟩) 0 : ℤ) : ℝ)) +
    (Real.exp (-(Fintype.card (Box d S) : ℝ) * n) *
      ∑' j : ℕ, ((n : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d S,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => ((M : ℕ) : ℤ) * x ⟨0, hd⟩) 0 : ℤ) : ℝ)) ≤
    Real.exp (-(Fintype.card (Box d (R + S + 1)) : ℝ) * ((m + n : ℕ) : ℝ)) *
      ∑' j : ℕ, ((m + n : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d (R + S + 1),
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => ((M : ℕ) : ℤ) * x ⟨0, hd⟩) 0 : ℤ) : ℝ)

/-- Occupation limits and loss of slope: V M is the growth rate for slope M
and c is the propagation speed. The profiles have invariant limits, and if the
law for slope M is also the law for the flat profile, the whole slope is
converted into growth at speed c. -/
def H2 : Prop := ∀ (d : ℕ) (hd : 0 < d) (g : ℕ → ℕ → ℝ) (V : ℕ → ℝ),
    (∀ M n : ℕ, Tendsto (fun R : ℕ => Real.exp (-(Fintype.card (Box d R) : ℝ) * n) *
      ∑' j : ℕ, ((n : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d R,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => ((M : ℕ) : ℤ) * x ⟨0, hd⟩) 0 : ℤ) : ℝ)) atTop (𝓝 (g M n))) →
    (∀ M : ℕ, Tendsto (fun n : ℕ => g M n / n) atTop (𝓝 (V M))) →
    ∃ (μ : ℕ → Measure (Heights d)) (c : ℝ), (∀ M, IsInvariant (μ M)) ∧
      ∀ M : ℕ, μ M = μ 0 → V M = V 0 + M * c

/-- Quantitative comparison in every dimension: box means for slopes zero and
M at one time, against a linear bound for slope one, violate affinity. -/
def H3 : Prop := ∀ (d : ℕ) (hd : 0 < d), ∃ (M n R : ℕ) (B : ℝ), 0 < n ∧
    (∀ k S : ℕ, Real.exp (-(Fintype.card (Box d S) : ℝ) * k) *
      ∑' j : ℕ, ((k : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d S,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => ((1 : ℕ) : ℤ) * x ⟨0, hd⟩) 0 : ℤ) : ℝ) ≤ B * k) ∧
    (M : ℝ) * B * n <
      (Real.exp (-(Fintype.card (Box d R) : ℝ) * n) *
      ∑' j : ℕ, ((n : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d R,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => ((M : ℕ) : ℤ) * x ⟨0, hd⟩) 0 : ℤ) : ℝ)) +
      ((M : ℝ) - 1) *
      (Real.exp (-(Fintype.card (Box d R) : ℝ) * n) *
      ∑' j : ℕ, ((n : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d R,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => ((0 : ℕ) : ℤ) * x ⟨0, hd⟩) 0 : ℤ) : ℝ))

/-- The exponential of the new height at a ringing site is at most the sum
of the exponentials of all candidates. -/
lemma exp_deposit {d : ℕ} (h : Heights d) (x : Site d) :
    Real.exp ((deposit h x x : ℤ) : ℝ) ≤ Real.exp 1 * Real.exp (h x : ℝ) +
      ∑ i : Fin d, (Real.exp (h (x + unitSite i) : ℝ) + Real.exp (h (x - unitSite i) : ℝ)) := by
  have hpos : ∀ i : Fin d, 0 ≤ Real.exp (h (x + unitSite i) : ℝ) + Real.exp (h (x - unitSite i) : ℝ) :=
    fun i => by positivity
  have hmem : deposit h x x ∈ insert (h x + 1) ((Finset.univ : Finset (Fin d)).image
      (fun i => max (h (x + unitSite i)) (h (x - unitSite i)))) := by
    unfold deposit
    simp only [Function.update_self]
    exact Finset.max'_mem _ _
  rcases Finset.mem_insert.1 hmem with h1 | h1
  · rw [h1]
    push_cast
    rw [Real.exp_add, mul_comm]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hpos i
    linarith
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
    have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hpos j) (Finset.mem_univ i)
    have h0 : 0 ≤ Real.exp 1 * Real.exp (h x : ℝ) := by positivity
    have hm : Real.exp ((deposit h x x : ℤ) : ℝ) ≤
        Real.exp (h (x + unitSite i) : ℝ) + Real.exp (h (x - unitSite i) : ℝ) := by
      rw [← hi]
      rcases max_choice (h (x + unitSite i)) (h (x - unitSite i)) with hc | hc <;> rw [hc]
      · linarith [Real.exp_pos (h (x - unitSite i) : ℝ)]
      · linarith [Real.exp_pos (h (x + unitSite i) : ℝ)]
    exact hm.trans (hs.trans (by linarith))

/-- The heights after a word, starting from slope M. -/
lemma exp_words {d : ℕ} (i0 : Fin d) (M R m : ℕ) : ∀ x : Site d,
    ∑ w : Fin m → Box d R, Real.exp (((List.ofFn w).foldl (fun z b => deposit z (location b))
        (fun x => (M : ℤ) * x i0) x : ℤ) : ℝ) ≤
      ((Fintype.card (Box d R) : ℝ) + (Real.exp 1 + 2 * d * Real.exp M)) ^ m *
        Real.exp (M * (x i0 : ℝ)) := by
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    set A : ℝ := Real.exp 1 + 2 * d * Real.exp M with hA
    have hA0 : 0 ≤ A := by positivity
    set u : (Fin m → Box d R) → Site d → ℝ := fun w y =>
      Real.exp (((List.ofFn w).foldl (fun z b => deposit z (location b))
        (fun x => (M : ℤ) * x i0) y : ℤ) : ℝ) with hu
    have hinj : Function.Injective (location : Box d R → Site d) := by
      intro a b hab
      funext i
      have := congrFun hab i
      simp only [location] at this
      exact Fin.ext (by omega)
    have hnb : ∀ (y : Site d), |y i0 - x i0| ≤ 1 → ∑ w, u w y ≤
        ((Fintype.card (Box d R) : ℝ) + A) ^ m * (Real.exp M * Real.exp (M * (x i0 : ℝ))) := by
      intro y hy
      refine (ih y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : ((y i0 : ℤ) : ℝ) ≤ x i0 + 1 := by
        have := (abs_le.1 hy).2
        exact_mod_cast (by omega : y i0 ≤ x i0 + 1)
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    have hunit : ∀ i : Fin d, |(unitSite i : Site d) i0| ≤ 1 := by
      intro i; unfold unitSite; split_ifs <;> simp
    -- one more letter
    have hstep : ∀ w : Fin m → Box d R, ∑ b : Box d R,
        Real.exp ((deposit ((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => (M : ℤ) * x i0)) (location b) x : ℤ) : ℝ) ≤
        (Fintype.card (Box d R) : ℝ) * u w x + (Real.exp 1 * u w x +
          ∑ i : Fin d, (u w (x + unitSite i) + u w (x - unitSite i))) := by
      intro w
      set z := (List.ofFn w).foldl (fun z b => deposit z (location b)) (fun x => (M : ℤ) * x i0)
      set E : ℝ := Real.exp 1 * u w x + ∑ i : Fin d, (u w (x + unitSite i) + u w (x - unitSite i))
      have hE : 0 ≤ E := by positivity
      have hb : ∀ b : Box d R, Real.exp ((deposit z (location b) x : ℤ) : ℝ) ≤
          u w x + if location b = x then E else 0 := by
        intro b
        split_ifs with hbx
        · rw [hbx]
          have := exp_deposit z x
          have h0 : 0 ≤ u w x := by positivity
          linarith
        · have : deposit z (location b) x = z x := by
            unfold deposit
            exact Function.update_of_ne (Ne.symm hbx) _ _
          rw [this, add_zero]
      refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun b : Box d R => location b = x).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb => hinj
          ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
      have hc' : ((Finset.univ.filter fun b : Box d R => location b = x).card : ℝ) ≤ 1 := by
        exact_mod_cast hc
      calc _ ≤ 1 * E := mul_le_mul_of_nonneg_right hc' hE
        _ = E := one_mul E
    have hsplit : ∑ w : Fin (m + 1) → Box d R,
        Real.exp (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => (M : ℤ) * x i0) x : ℤ) : ℝ) =
        ∑ w : Fin m → Box d R, ∑ b : Box d R,
          Real.exp ((deposit ((List.ofFn w).foldl (fun z b => deposit z (location b))
            (fun x => (M : ℤ) * x i0)) (location b) x : ℤ) : ℝ) := by
      rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Box d R).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, -List.ofFn_succ, List.ofFn_succ_last]
    rw [hsplit]
    refine (Finset.sum_le_sum fun w _ => hstep w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
    have hx := ih x
    have hn1 : ∀ i : Fin d, ∑ w, u w (x + unitSite i) ≤
        ((Fintype.card (Box d R) : ℝ) + A) ^ m * (Real.exp M * Real.exp (M * (x i0 : ℝ))) :=
      fun i => hnb _ (by simpa using hunit i)
    have hn2 : ∀ i : Fin d, ∑ w, u w (x - unitSite i) ≤
        ((Fintype.card (Box d R) : ℝ) + A) ^ m * (Real.exp M * Real.exp (M * (x i0 : ℝ))) :=
      fun i => hnb _ (by simpa using hunit i)
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hn1 i
    have hs2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hn2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs1 hs2
    have hN : (0 : ℝ) ≤ Fintype.card (Box d R) := Nat.cast_nonneg _
    have ha := mul_le_mul_of_nonneg_left hx hN
    have hb := mul_le_mul_of_nonneg_left hx (Real.exp_pos 1).le
    refine (add_le_add ha (add_le_add hb (add_le_add hs1 hs2))).trans (le_of_eq ?_)
    rw [pow_succ, hA]
    ring

/-- The mean height at the origin in a finite box grows at most linearly,
uniformly in the box. -/
lemma mean_le {d : ℕ} (i0 : Fin d) (M n R : ℕ) :
    Real.exp (-(Fintype.card (Box d R) : ℝ) * n) *
      ∑' m : ℕ, (n : ℝ) ^ m / (m.factorial : ℝ) * ∑ w : Fin m → Box d R,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => (M : ℤ) * x i0) 0 : ℤ) : ℝ) ≤ (Real.exp 1 + 2 * d * Real.exp M) * n := by
  set A : ℝ := Real.exp 1 + 2 * d * Real.exp M with hA
  set N : ℝ := (Fintype.card (Box d R) : ℝ) with hN
  have hA0 : 0 ≤ A := by positivity
  set f : ℕ → ℝ := fun m => (n : ℝ) ^ m / (m.factorial : ℝ) * ∑ w : Fin m → Box d R,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => (M : ℤ) * x i0) 0 : ℤ) : ℝ) with hf
  by_cases hs : Summable f
  swap
  · rw [tsum_eq_zero_of_not_summable hs, mul_zero]; positivity
  have hexp : ∀ y : ℝ, HasSum (fun m : ℕ => y ^ m / (m.factorial : ℝ)) (Real.exp y) := by
    intro y
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  set a : ℝ := A * n with ha
  have hG : HasSum (fun m : ℕ => Real.exp (-a) * ((n * (N + A)) ^ m / (m.factorial : ℝ)) +
      (a - 1) * ((n * N) ^ m / (m.factorial : ℝ)))
      (Real.exp (-a) * Real.exp (n * (N + A)) + (a - 1) * Real.exp (n * N)) :=
    ((hexp _).mul_left _).add ((hexp _).mul_left _)
  have hfG : ∀ m, f m ≤ Real.exp (-a) * ((n * (N + A)) ^ m / (m.factorial : ℝ)) +
      (a - 1) * ((n * N) ^ m / (m.factorial : ℝ)) := by
    intro m
    have hw := exp_words i0 M R m 0
    have hsum : ∑ w : Fin m → Box d R, (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => (M : ℤ) * x i0) 0 : ℤ) : ℝ) ≤ Real.exp (-a) * (N + A) ^ m + (a - 1) * N ^ m := by
      calc _ ≤ ∑ w : Fin m → Box d R, (Real.exp (-a) * Real.exp (((List.ofFn w).foldl
              (fun z b => deposit z (location b)) (fun x => (M : ℤ) * x i0) 0 : ℤ) : ℝ) + (a - 1)) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [← Real.exp_add]
            have := Real.add_one_le_exp (-a + (((List.ofFn w).foldl
              (fun z b => deposit z (location b)) (fun x => (M : ℤ) * x i0) 0 : ℤ) : ℝ))
            linarith
        _ ≤ _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
            push_cast
            have h1 := mul_le_mul_of_nonneg_left hw (Real.exp_pos (-a)).le
            simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Real.exp_zero, mul_one] at h1
            simp only [hN, hA] at h1 ⊢
            linarith
    have hc : 0 ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left hsum hc).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow]
    ring
  have ht := hs.tsum_le_tsum hfG hG.summable
  rw [hG.tsum_eq] at ht
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_add, mul_left_comm, mul_left_comm (Real.exp (-N * n)), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  have e1 : -a + (-N * n + n * (N + A)) = 0 := by rw [ha]; ring
  have e2 : -N * n + n * N = 0 := by ring
  rw [e1, e2, Real.exp_zero]
  ring

/-- At time zero nothing has happened. -/
lemma mean_zero {d : ℕ} (i0 : Fin d) (M R : ℕ) :
    Real.exp (-(Fintype.card (Box d R) : ℝ) * (0 : ℕ)) *
      ∑' m : ℕ, ((0 : ℕ) : ℝ) ^ m / (m.factorial : ℝ) * ∑ w : Fin m → Box d R,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => (M : ℤ) * x i0) 0 : ℤ) : ℝ) = 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    simp [hm]

/-- Fekete's lemma for superadditive sequences with a linear upper bound. -/
lemma rate {a : ℕ → ℝ} {B : ℝ} (ha : ∀ m n, a m + a n ≤ a (m + n))
    (hB : ∀ n : ℕ, a n ≤ B * n) :
    ∃ v : ℝ, Tendsto (fun n : ℕ => a n / n) atTop (𝓝 v) ∧
      ∀ n : ℕ, 0 < n → a n ≤ v * n := by
  have hs : Subadditive (fun n => -a n) := by
    intro m n
    have := ha m n
    show -a (m + n) ≤ -a m + -a n
    linarith
  have hb : BddBelow (Set.range fun n : ℕ => (fun n => -a n) n / (n : ℝ)) := by
    refine ⟨min 0 (-B), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine (min_le_right _ _).trans ?_
      show -B ≤ -a n / n
      rw [le_div_iff₀ hn']
      have := hB n
      linarith
  refine ⟨-hs.lim, ?_, ?_⟩
  · have h := (hs.tendsto_lim hb).neg
    refine h.congr fun n => ?_
    show -(-a n / (n : ℝ)) = a n / n
    ring
  · intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hs.lim_le_div hb hn.ne'
    have h' : hs.lim * n ≤ -a n := (le_div_iff₀ hn').1 h
    linarith

/-- Finite box superadditivity and a linear bound give limits in space and
then, by Fekete's lemma, in time. -/
lemma rates (E : ℕ → ℕ → ℕ → ℝ) (A : ℕ → ℝ) (h0 : ∀ M R, E M 0 R = 0)
    (hle : ∀ M n R, E M n R ≤ A M * n)
    (hsup : ∀ M m n R S, E M m R + E M n S ≤ E M (m + n) (R + S + 1)) :
    ∃ (g : ℕ → ℕ → ℝ) (V : ℕ → ℝ), (∀ M n, Tendsto (fun R => E M n R) atTop (𝓝 (g M n))) ∧
      (∀ M, Tendsto (fun n : ℕ => g M n / n) atTop (𝓝 (V M))) ∧
      ∀ M n R, 0 < n → E M n R ≤ V M * n := by
  have hmono : ∀ M n, Monotone (fun R => E M n R) := fun M n =>
    monotone_nat_of_le_succ fun R => by
      have h := hsup M 0 n 0 R
      simpa [h0] using h
  have hbdd : ∀ M n, BddAbove (Set.range fun R => E M n R) := fun M n =>
    ⟨A M * n, by rintro _ ⟨R, rfl⟩; exact hle M n R⟩
  have ht : ∀ M n, Tendsto (fun R => E M n R) atTop (𝓝 (⨆ R, E M n R)) := fun M n =>
    tendsto_atTop_ciSup (hmono M n) (hbdd M n)
  have hr : ∀ M, ∃ v : ℝ, Tendsto (fun n : ℕ => (⨆ R, E M n R) / n) atTop (𝓝 v) ∧
      ∀ n : ℕ, 0 < n → (⨆ R, E M n R) ≤ v * n := fun M =>
    rate (a := fun n => ⨆ R, E M n R) (B := A M)
      (fun m n => le_of_tendsto' ((ht M m).add (ht M n)) fun R =>
        (hsup M m n R R).trans (le_ciSup (hbdd M (m + n)) _))
      (fun n => ciSup_le fun R => hle M n R)
  choose V hV hVle using hr
  exact ⟨fun M n => ⨆ R, E M n R, V, ht, hV, fun M n R hn =>
    (le_ciSup (hbdd M n) R).trans (hVle M n hn)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2110_10294.main := by
  intro restart loss strict d hd
  obtain ⟨g, V, hg, hV, hle⟩ := rates (fun M n R => Real.exp (-(Fintype.card (Box d R) : ℝ) * n) *
      ∑' m : ℕ, (n : ℝ) ^ m / (m.factorial : ℝ) * ∑ w : Fin m → Box d R,
        (((List.ofFn w).foldl (fun z b => deposit z (location b))
          (fun x => (M : ℤ) * x ⟨0, hd⟩) 0 : ℤ) : ℝ))
    (fun M => Real.exp 1 + 2 * d * Real.exp M) (fun M R => mean_zero ⟨0, hd⟩ M R)
    (fun M n R => mean_le ⟨0, hd⟩ M n R) (fun M m n R S => restart d hd M m n R S)
  obtain ⟨μ, c, hinv, hc⟩ := loss d hd g V hg hV
  obtain ⟨M, n, R, B, hn, hB, hlt⟩ := strict d hd
  by_contra hno
  have heq : ∀ K, μ K = μ 0 := fun K => by
    by_contra hK
    exact hno ⟨μ K, μ 0, hinv K, hinv 0, hK⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hV1 : V 1 ≤ B := by
    refine le_of_tendsto (hV 1) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    exact (div_le_iff₀ hk').2 (le_of_tendsto' (hg 1 k) fun S => hB k S)
  have h1 : V 1 = V 0 + c := by simpa using hc 1 (heq 1)
  have hM := hc M (heq M)
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp only [Nat.cast_zero, zero_mul, zero_sub, neg_mul, one_mul, add_neg_cancel,
      lt_self_iff_false] at hlt
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have e1 := hle M n R hn
  have e2 := mul_le_mul_of_nonneg_left (hle 0 n R hn) (by linarith : (0 : ℝ) ≤ (M : ℝ) - 1)
  have e3 : (M : ℝ) * n * V 1 ≤ (M : ℝ) * n * B :=
    mul_le_mul_of_nonneg_left hV1 (by positivity)
  have e4 := hlt.trans_le (add_le_add e1 e2)
  rw [hM] at e4
  rw [h1] at e3
  nlinarith [e3, e4]

end OMA.R_arxiv_2110_10294_R2
