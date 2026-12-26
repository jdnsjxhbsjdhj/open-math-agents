import FormalConjectures.ErdosProblems.«67»

/-!
Self-contained Lean 4.33.1 proof of Erdos67.erdos_67 (the Erdos discrepancy problem for +-1 sequences).

Pure-math proof outline adapted from hexagon:2612.08112v1:
random dilation and conditional scaling, bounded single-pair entropy decrement,
spectral measure on AddCircle 1 via Banach-Alaoglu and Fejer approximation,
rational-atom uniformity, elementary prime-pair sieve + Chebyshev + Abel summation
to eliminate the continuous part, and Mobius inversion + lower bound on averaged
block discrepancy. 100% original Lean 4 code; zero external Lean files read or copied.
-/

open scoped BigOperators Classical
open Filter Topology

namespace Erdos67Proof

/-! ### Part 0: Sign encoding -/

def bval (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma bval_true : bval true = 1 := rfl
@[simp] lemma bval_false : bval false = -1 := rfl

lemma abs_bval (b : Bool) : |bval b| = 1 := by cases b <;> norm_num

lemma bval_sq (b : Bool) : bval b ^ 2 = 1 := by cases b <;> norm_num

lemma abs_bval_mul (a b : Bool) : |bval a * bval b| = 1 := by
  rw [abs_mul, abs_bval, abs_bval, one_mul]

lemma bval_mul_le_one (a b : Bool) : bval a * bval b ≤ 1 := by
  cases a <;> cases b <;> norm_num

/-! ### Part 1: Finite random dilations and ultrafilter limit -/

noncomputable def Hsum (M : ℕ) : ℝ :=
  ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹

lemma Hsum_zero : Hsum 0 = 0 := by simp [Hsum]

lemma Hsum_succ (M : ℕ) : Hsum (M + 1) = Hsum M + ((M + 1 : ℕ) : ℝ)⁻¹ := by
  simp [Hsum, Finset.sum_range_succ]

lemma Hsum_nonneg (M : ℕ) : 0 ≤ Hsum M := by
  unfold Hsum
  exact Finset.sum_nonneg fun _ _ => by positivity

lemma Hsum_pos {M : ℕ} (hM : 1 ≤ M) : 0 < Hsum M := by
  have : 1 ≤ Hsum M := by
    calc (1 : ℝ) = ((0 + 1 : ℕ) : ℝ)⁻¹ := by norm_num
      _ ≤ ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ :=
        Finset.single_le_sum (f := fun t => ((t + 1 : ℕ) : ℝ)⁻¹)
          (fun _ _ => by positivity) (Finset.mem_range.mpr hM)
  linarith

lemma Hsum_mono {a b : ℕ} (h : a ≤ b) : Hsum a ≤ Hsum b := by
  unfold Hsum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by positivity)

lemma Hsum_two_pow_ge (k : ℕ) : 1 + (k : ℝ) / 2 ≤ Hsum (2 ^ k) := by
  induction k with
  | zero => simp [Hsum]
  | succ k ih =>
    have h1 : Hsum (2 ^ (k + 1)) - Hsum (2 ^ k) =
        ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((t + 1 : ℕ) : ℝ)⁻¹ := by
      unfold Hsum
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))]
      ring
    have h2 : (1 : ℝ) / 2 ≤ ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((t + 1 : ℕ) : ℝ)⁻¹ := by
      have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
        simp [Nat.pow_succ]; omega
      calc (1 : ℝ) / 2 = (2 ^ k : ℕ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
            push_cast [pow_succ]; field_simp
        _ = ∑ _t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ((t + 1 : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht' : t + 1 ≤ 2 ^ (k + 1) := (Finset.mem_Ico.mp ht).2
            exact inv_anti₀ (by positivity) (by exact_mod_cast ht')
    push_cast; linarith

lemma Hsum_tendsto_atTop : Tendsto Hsum atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B)
  refine ⟨2 ^ k, fun M hM => ?_⟩
  have h1 := Hsum_two_pow_ge k
  have h2 := Hsum_mono hM
  linarith

lemma Hsum_sub_div_le {M d : ℕ} (hd : 1 ≤ d) (_hM : d ≤ M) :
    Hsum M - Hsum (M / d) ≤ (d : ℝ) := by
  have hKM : M / d ≤ M := Nat.div_le_self M d
  have hsub : Hsum M - Hsum (M / d) =
      ∑ t ∈ Finset.Ico (M / d) M, ((t + 1 : ℕ) : ℝ)⁻¹ := by
    unfold Hsum
    rw [← Finset.sum_range_add_sum_Ico _ hKM]
    ring
  rw [hsub]
  have hcard : (Finset.Ico (M / d) M).card = M - M / d := by simp
  have hpos : (0 : ℝ) < ((M / d + 1 : ℕ) : ℝ) := by positivity
  calc ∑ t ∈ Finset.Ico (M / d) M, ((t + 1 : ℕ) : ℝ)⁻¹
      ≤ ∑ _t ∈ Finset.Ico (M / d) M, ((M / d + 1 : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun t ht => ?_
        have := (Finset.mem_Ico.mp ht).1
        exact inv_anti₀ hpos (by exact_mod_cast Nat.add_le_add_right this 1)
    _ = ((M - M / d : ℕ) : ℝ) * ((M / d + 1 : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ (d : ℝ) := by
        rw [mul_inv_le_iff₀ hpos]
        have hlt : M < d * (M / d + 1) := by
          have := Nat.div_add_mod M d
          have := Nat.mod_lt M (by omega : 0 < d)
          nlinarith
        have hle : M - M / d ≤ d * (M / d + 1) := (Nat.sub_le M _).trans hlt.le
        exact_mod_cast hle

lemma Hsum_ge_log_succ (M : ℕ) : Real.log ((M + 1 : ℕ) : ℝ) ≤ Hsum M := by
  induction M with
  | zero => simp [Hsum]
  | succ M ih =>
    rw [Hsum_succ]
    have hstep : Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ)⁻¹ := by
      have hp1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
      have hp2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
      rw [← Real.log_div hp2.ne' hp1.ne']
      calc Real.log (((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))
          ≤ (((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hp2 hp1)
        _ = ((M + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp; ring
    have : M + 1 + 1 = M + 2 := rfl
    rw [this]; linarith

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

lemma primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma primeAt_injective : Function.Injective primeAt := primeAt_strictMono.injective

lemma exists_lt_primeAt {p M : ℕ} (hp : p.Prime) (hpM : p ≤ M) :
    ∃ i : Fin M, primeAt i.val = p := by
  have hi_eq : primeAt (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hlt : Nat.count Nat.Prime p < p := by
    have hle : Nat.count Nat.Prime p ≤ p := by
      rw [Nat.count_eq_card_filter_range]
      calc ((Finset.range p).filter Nat.Prime).card
          ≤ (Finset.range p).card := Finset.card_filter_le _ _
        _ = p := Finset.card_range p
    have hne : Nat.count Nat.Prime p ≠ p := by
      intro heq
      rw [Nat.count_eq_card_filter_range] at heq
      have hsub : (Finset.range p).filter Nat.Prime = Finset.range p :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [heq, Finset.card_range])
      have h0 : 0 ∈ (Finset.range p).filter Nat.Prime := by
        rw [hsub]; exact Finset.mem_range.mpr hp.pos
      exact Nat.not_prime_zero (Finset.mem_filter.mp h0).2
    omega
  exact ⟨⟨Nat.count Nat.Prime p, lt_of_lt_of_le hlt hpM⟩, hi_eq⟩

noncomputable def dilate (M : ℕ) (e : Fin M → Fin M) : ℕ :=
  ∏ i : Fin M, (primeAt i.val) ^ (e i).val

lemma dilate_pos (M : ℕ) (e : Fin M → Fin M) : 0 < dilate M e :=
  Finset.prod_pos fun i _ => pow_pos (primeAt_prime i.val).pos _

noncomputable def expD (M : ℕ) (g : ℕ → ℝ) : ℝ :=
  ((M : ℝ) ^ M)⁻¹ * ∑ e : Fin M → Fin M, g (dilate M e)

noncomputable def expN (M : ℕ) (g : ℕ → ℝ) : ℝ :=
  (Hsum M)⁻¹ * ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 1)

lemma expD_nonneg {M : ℕ} {g : ℕ → ℝ} (hg : ∀ D, 0 ≤ g D) : 0 ≤ expD M g := by
  unfold expD
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hg _)

lemma expN_nonneg {M : ℕ} {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) : 0 ≤ expN M g := by
  unfold expN
  exact mul_nonneg (inv_nonneg.mpr (Hsum_nonneg M))
    (Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hg _))

lemma expD_const {M : ℕ} (hM : 1 ≤ M) (c : ℝ) : expD M (fun _ => c) = c := by
  unfold expD
  simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]

lemma expN_const {M : ℕ} (hM : 1 ≤ M) (c : ℝ) : expN M (fun _ => c) = c := by
  unfold expN
  rw [← Finset.sum_mul]
  change (Hsum M)⁻¹ * (Hsum M * c) = c
  rw [← mul_assoc, inv_mul_cancel₀ (Hsum_pos hM).ne', one_mul]

lemma expD_le_one {M : ℕ} (hM : 1 ≤ M) {g : ℕ → ℝ} (hg : ∀ D, g D ≤ 1) : expD M g ≤ 1 := by
  calc expD M g ≤ expD M (fun _ => 1) := by
        unfold expD
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hg _) (by positivity)
    _ = 1 := expD_const hM 1

lemma expN_le_one {M : ℕ} (hM : 1 ≤ M) {g : ℕ → ℝ} (hg : ∀ n, g n ≤ 1) : expN M g ≤ 1 := by
  calc expN M g ≤ expN M (fun _ => 1) := by
        unfold expN
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hg _) (by positivity))
          (inv_nonneg.mpr (Hsum_nonneg M))
    _ = 1 := expN_const hM 1

lemma expN_shift_bound {M : ℕ} (hM : 1 ≤ M) {g : ℕ → ℝ}
    (hg0 : ∀ n, 0 ≤ g n) (hg1 : ∀ n, g n ≤ 1) :
    |expN M (fun n => g (n + 1)) - expN M g| ≤ 2 / Hsum M := by
  unfold expN
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Hsum_pos hM).le)]
  have hle : |∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 2) -
      ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 1)| ≤ 2 := by
    cases M with
    | zero => omega
    | succ m =>
      have h1 : ∑ t ∈ Finset.range (m + 1), ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 2) =
          (∑ t ∈ Finset.range m, ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 2)) +
          ((m + 1 : ℕ) : ℝ)⁻¹ * g (m + 2) := Finset.sum_range_succ _ m
      have h2 : ∑ t ∈ Finset.range (m + 1), ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 1) =
          ((1 : ℕ) : ℝ)⁻¹ * g 1 +
          ∑ t ∈ Finset.range m, ((t + 2 : ℕ) : ℝ)⁻¹ * g (t + 2) := by
        rw [Finset.sum_range_succ']
        ring
      rw [h1, h2]
      have hdiff : ((∑ t ∈ Finset.range m, ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 2)) +
            ((m + 1 : ℕ) : ℝ)⁻¹ * g (m + 2)) -
          (((1 : ℕ) : ℝ)⁻¹ * g 1 + ∑ t ∈ Finset.range m, ((t + 2 : ℕ) : ℝ)⁻¹ * g (t + 2)) =
          (∑ t ∈ Finset.range m, (((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹) * g (t + 2)) +
          ((m + 1 : ℕ) : ℝ)⁻¹ * g (m + 2) - g 1 := by
        have hsub : ∑ t ∈ Finset.range m, (((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹) * g (t + 2) =
            ∑ t ∈ Finset.range m, ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 2) -
            ∑ t ∈ Finset.range m, ((t + 2 : ℕ) : ℝ)⁻¹ * g (t + 2) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp only [Nat.cast_one, inv_one, one_mul]
        linarith
      rw [hdiff]
      have htel : ∑ t ∈ Finset.range m, (((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹) =
          1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
        clear h1 h2 hdiff hM
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk]
          ring
      have hS0 : 0 ≤ ∑ t ∈ Finset.range m,
          (((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹) * g (t + 2) := by
        refine Finset.sum_nonneg fun t _ => mul_nonneg ?_ (hg0 _)
        have : (0 : ℝ) < (t + 1 : ℕ) := by positivity
        have : (t + 1 : ℕ) ≤ t + 2 := by omega
        exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by exact_mod_cast this))
      have hS1 : ∑ t ∈ Finset.range m,
          (((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹) * g (t + 2) ≤ 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
        calc ∑ t ∈ Finset.range m, (((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹) * g (t + 2)
            ≤ ∑ t ∈ Finset.range m, (((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹) * 1 := by
              refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hg1 _) ?_
              have : (t + 1 : ℕ) ≤ t + 2 := by omega
              exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by exact_mod_cast this))
          _ = 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by simp only [mul_one, htel]
      have hm0 : 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * g (m + 2) := mul_nonneg (by positivity) (hg0 _)
      have hm1 : ((m + 1 : ℕ) : ℝ)⁻¹ * g (m + 2) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
        simpa using mul_le_mul_of_nonneg_left (hg1 (m + 2)) (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹)
      have hg10 := hg0 1
      have hg11 := hg1 1
      rw [abs_le]
      constructor <;> linarith
  calc (Hsum M)⁻¹ * |∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 2) -
        ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ * g (t + 1)|
      ≤ (Hsum M)⁻¹ * 2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Hsum_pos hM).le)
    _ = 2 / Hsum M := by ring

lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have hprod := ih hs0 hs1
    nlinarith

lemma expD_scale_bound {d M : ℕ} (hd : 1 ≤ d) (hM : d < M) {g : ℕ → ℝ}
    (hg0 : ∀ D, 0 ≤ g D) (hg1 : ∀ D, g D ≤ 1) :
    |expD M (fun D => g (d * D)) - expD M g| ≤ (d : ℝ) / (M : ℝ) := by
  have hd0 : d ≠ 0 := by omega
  have hMpos : 0 < M := by omega
  let v : Fin M → ℕ := fun i => d.factorization (primeAt i.val)
  have hprod_d : ∏ i : Fin M, (primeAt i.val) ^ v i = d := by
    have hsub : d.primeFactors ⊆ Finset.univ.image (fun i : Fin M => primeAt i.val) := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ M := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hM.le
      obtain ⟨i, hi⟩ := exists_lt_primeAt hp_pr hp_le
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    have h1 : ∏ i : Fin M, (primeAt i.val) ^ v i =
        ∏ p ∈ Finset.univ.image (fun i : Fin M => primeAt i.val), p ^ d.factorization p := by
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext (primeAt_injective h))]
    rw [h1]
    have h2 : ∏ p ∈ Finset.univ.image (fun i : Fin M => primeAt i.val), p ^ d.factorization p =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      symm
      refine Finset.prod_subset hsub fun p _ hp => ?_
      have : d.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_contra hc
        push_neg at hc
        exact hp (Nat.mem_primeFactors.mpr ⟨hc.1, hc.2.1, hd0⟩)
      simp [this]
    rw [h2, ← Finsupp.prod_of_support_subset d.factorization (by simp [Nat.support_factorization])
      (fun p e => p ^ e) (fun p _ => by simp)]
    exact Nat.factorization_prod_pow_eq_self hd0
  have hv_sum_le : ∑ i : Fin M, v i ≤ d := by
    have hpow : 2 ^ (∑ i : Fin M, v i) ≤ d := by
      calc 2 ^ (∑ i : Fin M, v i)
          = ∏ i : Fin M, 2 ^ v i := Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
        _ ≤ ∏ i : Fin M, (primeAt i.val) ^ v i :=
            Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_left (primeAt_prime i.val).two_le _
        _ = d := hprod_d
    exact (Nat.lt_two_pow_self.le).trans hpow
  have hv_lt : ∀ i : Fin M, v i < M := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (hv_sum_le.trans_lt hM)
  let good : Finset (Fin M → Fin M) := Finset.univ.filter fun e => ∀ i, (e i).val + v i < M
  let good' : Finset (Fin M → Fin M) := Finset.univ.filter fun e => ∀ i, v i ≤ (e i).val
  have heq_good : ∑ e ∈ good, g (d * dilate M e) = ∑ e' ∈ good', g (dilate M e') := by
    refine Finset.sum_bij (fun e he i => ⟨(e i).val + v i, (Finset.mem_filter.mp he).2 i⟩) ?_ ?_ ?_ ?_
    · intro e _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Nat.le_add_left _ _⟩
    · intro e₁ _ e₂ _ h
      funext i
      have := congrArg Fin.val (congrFun h i)
      exact Fin.ext (by dsimp at this; omega)
    · intro e' he'
      have hge := (Finset.mem_filter.mp he').2
      refine ⟨fun i => ⟨(e' i).val - v i, by have := (e' i).isLt; omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
          dsimp; have := hge i; have := (e' i).isLt; omega⟩
      · funext i; exact Fin.ext (by dsimp; have := hge i; omega)
    · intro e _
      congr 1
      unfold dilate
      rw [← hprod_d, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, add_comm]
  have hcard_good : good.card = ∏ i : Fin M, (M - v i) := by
    let ebij : good ≃ (∀ i : Fin M, Fin (M - v i)) :=
      { toFun := fun ⟨e, he⟩ i => ⟨(e i).val, by have := (Finset.mem_filter.mp he).2 i; omega⟩
        invFun := fun f => ⟨fun i => ⟨(f i).val, lt_of_lt_of_le (f i).isLt (Nat.sub_le M (v i))⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
            have h1 := (f i).isLt; have h2 := hv_lt i; dsimp only; omega⟩⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext (funext fun i => Fin.ext rfl)
        right_inv := fun f => funext fun i => Fin.ext rfl }
    rw [← Fintype.card_coe, Fintype.card_congr ebij, Fintype.card_pi]
    simp
  have hcard_eq : good.card = good'.card := by
    have := Finset.card_bij (s := good) (t := good')
      (fun e he i => ⟨(e i).val + v i, (Finset.mem_filter.mp he).2 i⟩)
      (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Nat.le_add_left _ _⟩)
      (fun e₁ _ e₂ _ h => funext fun i => Fin.ext (by
        have := congrArg Fin.val (congrFun h i); dsimp at this; omega))
      (fun e' he' =>
        let hge := (Finset.mem_filter.mp he').2
        ⟨fun i => ⟨(e' i).val - v i, by have := (e' i).isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
            dsimp; have := hge i; have := (e' i).isLt; omega⟩,
          funext fun i => Fin.ext (by dsimp; have := hge i; omega)⟩)
    exact this
  have hsplit1 := (Finset.sum_sdiff (Finset.subset_univ good) (f := fun e => g (d * dilate M e))).symm
  have hsplit2 := (Finset.sum_sdiff (Finset.subset_univ good') (f := fun e => g (dilate M e))).symm
  have htot : (Finset.univ : Finset (Fin M → Fin M)).card = M ^ M := by
    simp [Fintype.card_fun, Fintype.card_fin]
  have hrem1_0 : 0 ≤ ∑ e ∈ Finset.univ \ good, g (d * dilate M e) :=
    Finset.sum_nonneg fun _ _ => hg0 _
  have hrem1_1 : ∑ e ∈ Finset.univ \ good, g (d * dilate M e) ≤ ((M ^ M - good.card : ℕ) : ℝ) := by
    calc ∑ e ∈ Finset.univ \ good, g (d * dilate M e)
        ≤ ∑ _e ∈ Finset.univ \ good, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hg1 _
      _ = ((Finset.univ \ good).card : ℝ) := by simp
      _ = ((M ^ M - good.card : ℕ) : ℝ) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ good), htot]
  have hrem2_0 : 0 ≤ ∑ e ∈ Finset.univ \ good', g (dilate M e) :=
    Finset.sum_nonneg fun _ _ => hg0 _
  have hrem2_1 : ∑ e ∈ Finset.univ \ good', g (dilate M e) ≤ ((M ^ M - good.card : ℕ) : ℝ) := by
    calc ∑ e ∈ Finset.univ \ good', g (dilate M e)
        ≤ ∑ _e ∈ Finset.univ \ good', (1 : ℝ) := Finset.sum_le_sum fun _ _ => hg1 _
      _ = ((Finset.univ \ good').card : ℝ) := by simp
      _ = ((M ^ M - good.card : ℕ) : ℝ) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ good'), htot, hcard_eq]
  have hcard_le : good.card ≤ M ^ M := by
    rw [← htot]; exact Finset.card_le_univ good
  have hratio : 1 - (good.card : ℝ) / ((M : ℝ) ^ M) ≤ (d : ℝ) / (M : ℝ) := by
    have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
    have h1 : (good.card : ℝ) / ((M : ℝ) ^ M) = ∏ i : Fin M, (1 - (v i : ℝ) / (M : ℝ)) := by
      rw [hcard_good, Nat.cast_prod,
        show ((M : ℝ) ^ M) = ∏ _i : Fin M, (M : ℝ) by simp,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.cast_sub (hv_lt i).le]
      field_simp
    rw [h1]
    have h2 := one_sub_sum_le_prod_one_sub Finset.univ (fun i : Fin M => (v i : ℝ) / (M : ℝ))
      (fun i _ => by positivity)
      (fun i _ => by rw [div_le_one hM0]; exact_mod_cast (hv_lt i).le)
    have h3 : ∑ i : Fin M, (v i : ℝ) / (M : ℝ) ≤ (d : ℝ) / (M : ℝ) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hv_sum_le) hM0.le
    linarith
  unfold expD
  rw [← mul_sub, hsplit1, hsplit2, heq_good]
  have hsub_eq : (∑ e ∈ Finset.univ \ good, g (d * dilate M e) + ∑ e ∈ good, g (d * dilate M e)) -
      (∑ e ∈ Finset.univ \ good', g (dilate M e) + ∑ e ∈ good', g (dilate M e)) =
      ∑ e ∈ Finset.univ \ good, g (d * dilate M e) -
      ∑ e ∈ Finset.univ \ good', g (dilate M e) := by
    rw [heq_good]; ring
  rw [show (∑ e ∈ Finset.univ \ good, g (d * dilate M e) + ∑ e' ∈ good', g (dilate M e')) -
      (∑ e ∈ Finset.univ \ good', g (dilate M e) + ∑ e' ∈ good', g (dilate M e')) =
      ∑ e ∈ Finset.univ \ good, g (d * dilate M e) -
      ∑ e ∈ Finset.univ \ good', g (dilate M e) by ring]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((M : ℝ) ^ M)⁻¹)]
  have habs : |∑ e ∈ Finset.univ \ good, g (d * dilate M e) -
      ∑ e ∈ Finset.univ \ good', g (dilate M e)| ≤ ((M ^ M - good.card : ℕ) : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  calc ((M : ℝ) ^ M)⁻¹ * |∑ e ∈ Finset.univ \ good, g (d * dilate M e) -
        ∑ e ∈ Finset.univ \ good', g (dilate M e)|
      ≤ ((M : ℝ) ^ M)⁻¹ * ((M ^ M - good.card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 1 - (good.card : ℝ) / ((M : ℝ) ^ M) := by
        rw [Nat.cast_sub hcard_le, Nat.cast_pow]
        have : (M : ℝ) ^ M ≠ 0 := by positivity
        field_simp
    _ ≤ (d : ℝ) / (M : ℝ) := hratio

lemma expN_scale_bound {d M : ℕ} (hd : 1 ≤ d) (hM : d ≤ M) {g : ℕ → ℝ}
    (hg0 : ∀ n, 0 ≤ g n) (hg1 : ∀ n, g n ≤ 1) :
    |(d : ℝ) * expN M (fun n => if d ∣ n then g (n / d) else 0) - expN M g| ≤
      (d : ℝ) / Hsum M := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hsum_eq : (d : ℝ) * ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ *
        (if d ∣ t + 1 then g ((t + 1) / d) else 0) =
      ∑ k ∈ Finset.range (M / d), ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1) := by
    rw [Finset.mul_sum]
    have hfilt : ∑ t ∈ Finset.range M, (d : ℝ) * (((t + 1 : ℕ) : ℝ)⁻¹ *
          (if d ∣ t + 1 then g ((t + 1) / d) else 0)) =
        ∑ t ∈ (Finset.range M).filter (fun t => d ∣ t + 1),
          (d : ℝ) * (((t + 1 : ℕ) : ℝ)⁻¹ * g ((t + 1) / d)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun k _ => d * (k + 1) - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      have hpos : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
      have hle : d * (k + 1) ≤ M := by
        calc d * (k + 1) ≤ d * (M / d) := Nat.mul_le_mul_left d hk'
          _ ≤ M := Nat.mul_div_le M d
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right d _
    · intro k₁ _ k₂ _ h
      have hpos1 : 1 ≤ d * (k₁ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k₁)
      have hpos2 : 1 ≤ d * (k₂ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k₂)
      have heq : d * (k₁ + 1) = d * (k₂ + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) heq
      omega
    · intro t ht
      obtain ⟨htM, k', hk'⟩ := Finset.mem_filter.mp ht
      have htM' := Finset.mem_range.mp htM
      have hk'pos : 1 ≤ k' := by
        by_contra hc; push_neg at hc
        interval_cases k'; simp at hk'
      refine ⟨k' - 1, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : k' ≤ M / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by
          rw [mul_comm, ← hk']; exact htM')
        omega
      · rw [Nat.sub_add_cancel hk'pos, ← hk']; omega
    · intro k _
      have hpos : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
      rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
      push_cast; field_simp
  unfold expN
  rw [show (d : ℝ) * ((Hsum M)⁻¹ * ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ *
        (if d ∣ t + 1 then g ((t + 1) / d) else 0)) =
      (Hsum M)⁻¹ * ((d : ℝ) * ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ *
        (if d ∣ t + 1 then g ((t + 1) / d) else 0)) by ring]
  rw [hsum_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Hsum_pos (by omega)).le)]
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun k => ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1)) (Nat.div_le_self M d)).symm
  rw [hsplit]
  have hsub : (∑ k ∈ Finset.range (M / d), ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1)) -
      (∑ k ∈ Finset.range (M / d), ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1) +
        ∑ k ∈ Finset.Ico (M / d) M, ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1)) =
      -(∑ k ∈ Finset.Ico (M / d) M, ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1)) := by ring
  rw [hsub, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hg0 _))]
  have htail : ∑ k ∈ Finset.Ico (M / d) M, ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1) ≤ (d : ℝ) := by
    calc ∑ k ∈ Finset.Ico (M / d) M, ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1)
        ≤ ∑ k ∈ Finset.Ico (M / d) M, ((k + 1 : ℕ) : ℝ)⁻¹ * 1 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hg1 _) (by positivity)
      _ = Hsum M - Hsum (M / d) := by
          unfold Hsum
          rw [← Finset.sum_range_add_sum_Ico _ (Nat.div_le_self M d)]
          simp
      _ ≤ (d : ℝ) := Hsum_sub_div_le hd hM
  calc (Hsum M)⁻¹ * ∑ k ∈ Finset.Ico (M / d) M, ((k + 1 : ℕ) : ℝ)⁻¹ * g (k + 1)
      ≤ (Hsum M)⁻¹ * (d : ℝ) :=
        mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr (Hsum_pos (by omega)).le)
    _ = (d : ℝ) / Hsum M := by ring

noncomputable def lawFin (s : ℕ → Bool) (M L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) : ℝ :=
  expD M (fun D => expN M (fun n =>
    if (∀ j : Fin L, s (D * (n + j.val)) = w j) ∧ ((n : ZMod Q) = r) then 1 else 0))

lemma lawFin_nonneg (s : ℕ → Bool) (M L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    0 ≤ lawFin s M L Q w r :=
  expD_nonneg fun _ => expN_nonneg fun _ => by split_ifs <;> norm_num

lemma lawFin_le_one (s : ℕ → Bool) {M : ℕ} (hM : 1 ≤ M) (L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    lawFin s M L Q w r ≤ 1 :=
  expD_le_one hM fun _ => expN_le_one hM fun _ => by split_ifs <;> norm_num

lemma lawFin_sum_eq_one (s : ℕ → Bool) {M : ℕ} (hM : 1 ≤ M) (L Q : ℕ) [NeZero Q] :
    ∑ w : Fin L → Bool, ∑ r : ZMod Q, lawFin s M L Q w r = 1 := by
  unfold lawFin expD expN
  simp_rw [← Finset.mul_sum]
  have h1 : ∀ D n : ℕ, ∑ w : Fin L → Bool, ∑ r : ZMod Q,
      (if (∀ j : Fin L, s (D * (n + j.val)) = w j) ∧ ((n : ZMod Q) = r) then (1 : ℝ) else 0) = 1 := by
    intro D n
    rw [Finset.sum_eq_single (fun j : Fin L => s (D * (n + j.val)))]
    · rw [Finset.sum_eq_single (n : ZMod Q)]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    · intro w _ hw
      refine Finset.sum_eq_zero fun r _ => ?_
      have : ¬ (∀ j : Fin L, s (D * (n + j.val)) = w j) := fun h => hw (funext fun j => (h j).symm)
      simp [this]
    · simp
  have hswap : ∑ w : Fin L → Bool, ∑ r : ZMod Q, ∑ e : Fin M → Fin M,
        ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ *
          (if (∀ j : Fin L, s (dilate M e * (t + 1 + j.val)) = w j) ∧
              (((t + 1 : ℕ) : ZMod Q) = r) then (1 : ℝ) else 0) =
      ∑ e : Fin M → Fin M, ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ := by
    calc ∑ w : Fin L → Bool, ∑ r : ZMod Q, ∑ e : Fin M → Fin M, ∑ t ∈ Finset.range M,
          ((t + 1 : ℕ) : ℝ)⁻¹ *
            (if (∀ j : Fin L, s (dilate M e * (t + 1 + j.val)) = w j) ∧
                (((t + 1 : ℕ) : ZMod Q) = r) then (1 : ℝ) else 0)
        = ∑ e : Fin M → Fin M, ∑ t ∈ Finset.range M, ∑ w : Fin L → Bool, ∑ r : ZMod Q,
          ((t + 1 : ℕ) : ℝ)⁻¹ *
            (if (∀ j : Fin L, s (dilate M e * (t + 1 + j.val)) = w j) ∧
                (((t + 1 : ℕ) : ZMod Q) = r) then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext r
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext r
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ e : Fin M → Fin M, ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun t _ => ?_
          simp_rw [← Finset.mul_sum, h1, mul_one]
  calc ((M : ℝ) ^ M)⁻¹ * ((Hsum M)⁻¹ * ∑ w : Fin L → Bool, ∑ r : ZMod Q,
          ∑ e : Fin M → Fin M, ∑ t ∈ Finset.range M, ((t + 1 : ℕ) : ℝ)⁻¹ *
            (if (∀ j : Fin L, s (dilate M e * (t + 1 + j.val)) = w j) ∧
                (((t + 1 : ℕ) : ZMod Q) = r) then (1 : ℝ) else 0))
      = ((M : ℝ) ^ M)⁻¹ * ((Hsum M)⁻¹ * ∑ _e : Fin M → Fin M, Hsum M) := by
        rw [hswap]; rfl
    _ = 1 := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
        have hM0 : (M : ℝ) ≠ 0 := by positivity
        have hH0 : Hsum M ≠ 0 := (Hsum_pos hM).ne'
        field_simp

lemma lawFin_snoc (s : ℕ → Bool) (M L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    ∑ b : Bool, lawFin s M (L + 1) Q (Fin.snoc w b) r = lawFin s M L Q w r := by
  unfold lawFin expD expN
  simp_rw [← Finset.mul_sum]
  congr 1; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  let b₀ := s (dilate M e * (t + 1 + L))
  rw [Finset.sum_eq_single b₀]
  · simp only [Fin.snoc]
    by_cases h : (∀ j : Fin L, s (dilate M e * (t + 1 + j.val)) = w j) ∧
        (((t + 1 : ℕ) : ZMod Q) = r)
    · rw [if_pos h, if_pos]
      refine ⟨fun j => ?_, h.2⟩
      by_cases hj : j.val < L
      · simp [hj, h.1 ⟨j.val, hj⟩, Fin.castLT]
      · have hjeq : j.val = L := by omega
        simp [hj, hjeq, b₀]
    · rw [if_neg h, if_neg]
      intro hc
      refine h ⟨fun j => ?_, hc.2⟩
      have := hc.1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      simp [j.isLt] at this
      exact this
  · intro b _ hb
    refine if_neg fun hc => hb ?_
    have := hc.1 ⟨L, Nat.lt_succ_self L⟩
    simp [Fin.snoc, b₀] at this
    exact this.symm
  · simp

lemma lawFin_cast (s : ℕ → Bool) (M L : ℕ) {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂]
    (hd : Q₁ ∣ Q₂) (w : Fin L → Bool) (r₁ : ZMod Q₁) :
    ∑ r₂ : ZMod Q₂, (if ZMod.castHom hd (ZMod Q₁) r₂ = r₁ then lawFin s M L Q₂ w r₂ else 0) =
      lawFin s M L Q₁ w r₁ := by
  unfold lawFin expD expN
  simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  rw [Finset.sum_eq_single ((t + 1 : ℕ) : ZMod Q₂)]
  · have hmap : ZMod.castHom hd (ZMod Q₁) ((t + 1 : ℕ) : ZMod Q₂) = ((t + 1 : ℕ) : ZMod Q₁) :=
      map_natCast _ _
    have hmap' : ((t : ZMod Q₂) + 1).cast = ((t : ZMod Q₁) + 1) := by
      have := hmap; simpa [Nat.cast_add, Nat.cast_one] using this
    by_cases h1 : ((t + 1 : ℕ) : ZMod Q₁) = r₁
    · have h1' : (t : ZMod Q₁) + 1 = r₁ := by simpa [Nat.cast_add, Nat.cast_one] using h1
      simp [hmap', h1']
    · have h1' : (t : ZMod Q₁) + 1 ≠ r₁ := by intro he; apply h1; simpa [Nat.cast_add, Nat.cast_one] using he
      simp [hmap', h1']
  · intro r₂ _ hr₂
    split_ifs with h1 h2
    · exact absurd h2.2.symm hr₂
    · rfl
    · rfl
  · simp

lemma lawFin_shift_bound (s : ℕ → Bool) {M : ℕ} (hM : 1 ≤ M) (L Q : ℕ)
    (w : Fin L → Bool) (r : ZMod Q) :
    |(∑ b : Bool, lawFin s M (L + 1) Q (Fin.cons b w) r) - lawFin s M L Q w (r + 1)| ≤
      2 / Hsum M := by
  have hlhs : ∑ b : Bool, lawFin s M (L + 1) Q (Fin.cons b w) r =
      expD M (fun D => expN M (fun n =>
        if (∀ j : Fin L, s (D * (n + 1 + j.val)) = w j) ∧ (((n + 1 : ℕ) : ZMod Q) = r + 1)
        then 1 else 0)) := by
    unfold lawFin expD expN
    simp_rw [← Finset.mul_sum]
    congr 1; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    let b₀ := s (dilate M e * (t + 1))
    rw [Finset.sum_eq_single b₀]
    · have hres : (((t + 1 : ℕ) : ZMod Q) = r) ↔ (((t + 1 + 1 : ℕ) : ZMod Q) = r + 1) := by
        push_cast; exact ⟨fun h => by rw [h], fun h => add_right_cancel h⟩
      by_cases h : (∀ j : Fin L, s (dilate M e * (t + 1 + 1 + j.val)) = w j) ∧
          (((t + 1 + 1 : ℕ) : ZMod Q) = r + 1)
      · rw [if_pos h, if_pos]
        refine ⟨fun j => ?_, hres.mpr h.2⟩
        refine Fin.cases ?_ ?_ j
        · simp [b₀]
        · intro j'
          simp only [Fin.cons_succ, Fin.val_succ]
          have := h.1 j'
          rwa [show t + 1 + (j'.val + 1) = t + 1 + 1 + j'.val by omega]
      · rw [if_neg h, if_neg]
        intro hc
        refine h ⟨fun j' => ?_, hres.mp hc.2⟩
        have := hc.1 j'.succ
        simp only [Fin.cons_succ, Fin.val_succ] at this
        rwa [show t + 1 + 1 + j'.val = t + 1 + (j'.val + 1) by omega]
    · intro b _ hb
      refine if_neg fun hc => hb ?_
      have := hc.1 0
      simp [b₀] at this
      exact this.symm
    · simp
  rw [hlhs]
  unfold lawFin expD
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((M : ℝ) ^ M)⁻¹)]
  calc ((M : ℝ) ^ M)⁻¹ * |∑ e : Fin M → Fin M,
        (expN M (fun n => if (∀ j : Fin L, s (dilate M e * (n + 1 + j.val)) = w j) ∧
            (((n + 1 : ℕ) : ZMod Q) = r + 1) then 1 else 0) -
          expN M (fun n => if (∀ j : Fin L, s (dilate M e * (n + j.val)) = w j) ∧
            ((n : ZMod Q) = r + 1) then 1 else 0))|
      ≤ ((M : ℝ) ^ M)⁻¹ * ∑ e : Fin M → Fin M,
        |expN M (fun n => if (∀ j : Fin L, s (dilate M e * (n + 1 + j.val)) = w j) ∧
            (((n + 1 : ℕ) : ZMod Q) = r + 1) then 1 else 0) -
          expN M (fun n => if (∀ j : Fin L, s (dilate M e * (n + j.val)) = w j) ∧
            ((n : ZMod Q) = r + 1) then 1 else 0)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((M : ℝ) ^ M)⁻¹ * ∑ _e : Fin M → Fin M, (2 / Hsum M) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
          expN_shift_bound hM
            (g := fun n => if (∀ j : Fin L, s (dilate M e * (n + j.val)) = w j) ∧
              ((n : ZMod Q) = r + 1) then 1 else 0)
            (fun _ => by split_ifs <;> norm_num)
            (fun _ => by split_ifs <;> norm_num)) (by positivity)
    _ = 2 / Hsum M := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]

lemma lawFin_scale_bound (s : ℕ → Bool) {d M : ℕ} (hd : 1 ≤ d) (hM : d < M)
    (L : ℕ) (w : Fin L → Bool) :
    |(d : ℝ) * ∑ w' : Fin (d * L) → Bool,
        (if (∀ j : Fin L, w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (by omega)⟩ = w j)
         then lawFin s M (d * L) d w' 0 else 0) -
      lawFin s M L 1 w 0| ≤ (d : ℝ) / Hsum M + (d : ℝ) / (M : ℝ) := by
  let g : ℕ → ℕ → ℝ := fun D m => if ∀ j : Fin L, s (D * (m + j.val)) = w j then 1 else 0
  have hsum_eq : ∑ w' : Fin (d * L) → Bool,
        (if (∀ j : Fin L, w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (by omega)⟩ = w j)
         then lawFin s M (d * L) d w' 0 else 0) =
      expD M (fun D => expN M (fun n => if d ∣ n then g (d * D) (n / d) else 0)) := by
    unfold lawFin expD expN
    simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter]
    let w₀ : Fin (d * L) → Bool := fun k => s (dilate M e * (t + 1 + k.val))
    rw [Finset.sum_eq_single w₀]
    · have hdvd : (((t + 1 : ℕ) : ZMod d) = 0) ↔ d ∣ (t + 1) := ZMod.natCast_eq_zero_iff _ _
      by_cases hdiv : d ∣ (t + 1)
      · rw [if_pos hdiv]
        have hcond_eq : (∀ j : Fin L, w₀ ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (by omega)⟩ = w j) ↔
            (∀ j : Fin L, s (d * dilate M e * ((t + 1) / d + j.val)) = w j) := by
          refine forall_congr' fun j => ?_
          have hmul : dilate M e * (t + 1 + d * j.val) = d * dilate M e * ((t + 1) / d + j.val) := by
            have := Nat.mul_div_cancel' hdiv
            calc dilate M e * (t + 1 + d * j.val)
                = dilate M e * (d * ((t + 1) / d) + d * j.val) := by rw [this]
              _ = d * dilate M e * ((t + 1) / d + j.val) := by ring
          simp [w₀, hmul]
        by_cases hw : ∀ j : Fin L, s (d * dilate M e * ((t + 1) / d + j.val)) = w j
        · simp [hcond_eq.mpr hw, hdvd.mpr hdiv, w₀, g, hw]
        · simp [mt hcond_eq.mp hw, g, hw]
      · simp only [hdiv, if_false]
        split_ifs with h1 h2
        · exact absurd (hdvd.mp h2.2) hdiv
        · rfl
        · rfl
    · intro w' _ hw'
      split_ifs with h1 h2
      · exact absurd (funext fun k => (h2.1 k).symm) hw'
      · rfl
      · rfl
    · simp
  rw [hsum_eq]
  have hrhs_eq : lawFin s M L 1 w 0 = expD M (fun D => expN M (g D)) := by
    unfold lawFin; congr 1; funext D; congr 1; funext n
    have : (n : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [g, this]
  rw [hrhs_eq]
  have h1 : |(d : ℝ) * expD M (fun D => expN M (fun n => if d ∣ n then g (d * D) (n / d) else 0)) -
      expD M (fun D => expN M (g (d * D)))| ≤ (d : ℝ) / Hsum M := by
    unfold expD
    rw [show (d : ℝ) * (((M : ℝ) ^ M)⁻¹ * ∑ e : Fin M → Fin M,
          expN M (fun n => if d ∣ n then g (d * dilate M e) (n / d) else 0)) =
        ((M : ℝ) ^ M)⁻¹ * ∑ e : Fin M → Fin M,
          (d : ℝ) * expN M (fun n => if d ∣ n then g (d * dilate M e) (n / d) else 0) by
        rw [← mul_assoc, mul_comm (d : ℝ), mul_assoc, Finset.mul_sum]]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((M : ℝ) ^ M)⁻¹)]
    calc ((M : ℝ) ^ M)⁻¹ * |∑ e : Fin M → Fin M,
          ((d : ℝ) * expN M (fun n => if d ∣ n then g (d * dilate M e) (n / d) else 0) -
            expN M (g (d * dilate M e)))|
        ≤ ((M : ℝ) ^ M)⁻¹ * ∑ e : Fin M → Fin M,
          |(d : ℝ) * expN M (fun n => if d ∣ n then g (d * dilate M e) (n / d) else 0) -
            expN M (g (d * dilate M e))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((M : ℝ) ^ M)⁻¹ * ∑ _e : Fin M → Fin M, ((d : ℝ) / Hsum M) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
            expN_scale_bound hd hM.le
              (fun _ => by dsimp [g]; split_ifs <;> norm_num)
              (fun _ => by dsimp [g]; split_ifs <;> norm_num)) (by positivity)
      _ = (d : ℝ) / Hsum M := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
  have h2 : |expD M (fun D => expN M (g (d * D))) - expD M (fun D => expN M (g D))| ≤
      (d : ℝ) / (M : ℝ) :=
    expD_scale_bound hd hM
      (fun _ => expN_nonneg fun _ => by dsimp [g]; split_ifs <;> norm_num)
      (fun _ => expN_le_one (by omega) fun _ => by dsimp [g]; split_ifs <;> norm_num)
  calc |(d : ℝ) * expD M (fun D => expN M (fun n => if d ∣ n then g (d * D) (n / d) else 0)) -
        expD M (fun D => expN M (g D))|
      = |((d : ℝ) * expD M (fun D => expN M (fun n => if d ∣ n then g (d * D) (n / d) else 0)) -
          expD M (fun D => expN M (g (d * D)))) +
        (expD M (fun D => expN M (g (d * D))) - expD M (fun D => expN M (g D)))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ (d : ℝ) / Hsum M + (d : ℝ) / (M : ℝ) := add_le_add h1 h2

/-! ### Ultrafilter limit -/

noncomputable def ultraN : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

lemma ultraN_le_atTop : (ultraN : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop

lemma exists_tendsto_ultraN_Icc {a : ℕ → ℝ} (ha : ∀ M, 1 ≤ M → a M ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Tendsto a ultraN (nhds x) := by
  obtain ⟨x, hx, hux⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map a ultraN)
    (by
      rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact ultraN_le_atTop (Filter.eventually_atTop.mpr ⟨1, ha⟩))
  exact ⟨x, hx, hux⟩

noncomputable def limU (a : ℕ → ℝ) : ℝ := limUnder ultraN a

lemma limU_spec {a : ℕ → ℝ} (ha : ∀ M, 1 ≤ M → a M ∈ Set.Icc (0 : ℝ) 1) :
    limU a ∈ Set.Icc (0 : ℝ) 1 ∧ Tendsto a ultraN (nhds (limU a)) := by
  obtain ⟨x, hx, htx⟩ := exists_tendsto_ultraN_Icc ha
  have heq : limU a = x := htx.limUnder_eq
  rw [heq]; exact ⟨hx, htx⟩

noncomputable def Plaw (s : ℕ → Bool) (L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) : ℝ :=
  limU (fun M => lawFin s M L Q w r)

lemma lawFin_tendsto (s : ℕ → Bool) (L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    Tendsto (fun M => lawFin s M L Q w r) ultraN (nhds (Plaw s L Q w r)) :=
  (limU_spec fun M hM => ⟨lawFin_nonneg s M L Q w r, lawFin_le_one s hM L Q w r⟩).2

lemma Plaw_nonneg (s : ℕ → Bool) (L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    0 ≤ Plaw s L Q w r :=
  (limU_spec fun M hM => ⟨lawFin_nonneg s M L Q w r, lawFin_le_one s hM L Q w r⟩).1.1

lemma Plaw_le_one (s : ℕ → Bool) (L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    Plaw s L Q w r ≤ 1 :=
  (limU_spec fun M hM => ⟨lawFin_nonneg s M L Q w r, lawFin_le_one s hM L Q w r⟩).1.2

lemma Plaw_sum_eq_one (s : ℕ → Bool) (L Q : ℕ) [NeZero Q] :
    ∑ w : Fin L → Bool, ∑ r : ZMod Q, Plaw s L Q w r = 1 := by
  have ht1 : Tendsto (fun M => ∑ w : Fin L → Bool, ∑ r : ZMod Q, lawFin s M L Q w r)
      ultraN (nhds (∑ w : Fin L → Bool, ∑ r : ZMod Q, Plaw s L Q w r)) :=
    tendsto_finset_sum _ fun w _ => tendsto_finset_sum _ fun r _ => lawFin_tendsto s L Q w r
  have ht2 : Tendsto (fun M => ∑ w : Fin L → Bool, ∑ r : ZMod Q, lawFin s M L Q w r)
      ultraN (nhds 1) :=
    tendsto_const_nhds.congr' (ultraN_le_atTop (eventually_atTop.mpr ⟨1, fun M hM =>
      (lawFin_sum_eq_one s hM L Q).symm⟩))
  exact tendsto_nhds_unique ht1 ht2

lemma Plaw_snoc (s : ℕ → Bool) (L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    ∑ b : Bool, Plaw s (L + 1) Q (Fin.snoc w b) r = Plaw s L Q w r := by
  have ht1 : Tendsto (fun M => ∑ b : Bool, lawFin s M (L + 1) Q (Fin.snoc w b) r)
      ultraN (nhds (∑ b : Bool, Plaw s (L + 1) Q (Fin.snoc w b) r)) :=
    tendsto_finset_sum _ fun b _ => lawFin_tendsto s (L + 1) Q (Fin.snoc w b) r
  have ht2 := (lawFin_tendsto s L Q w r).congr fun M => (lawFin_snoc s M L Q w r).symm
  exact tendsto_nhds_unique ht1 ht2

lemma Plaw_cast (s : ℕ → Bool) (L : ℕ) {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂]
    (hd : Q₁ ∣ Q₂) (w : Fin L → Bool) (r₁ : ZMod Q₁) :
    ∑ r₂ : ZMod Q₂, (if ZMod.castHom hd (ZMod Q₁) r₂ = r₁ then Plaw s L Q₂ w r₂ else 0) =
      Plaw s L Q₁ w r₁ := by
  have ht1 : Tendsto (fun M => ∑ r₂ : ZMod Q₂,
        (if ZMod.castHom hd (ZMod Q₁) r₂ = r₁ then lawFin s M L Q₂ w r₂ else 0))
      ultraN (nhds (∑ r₂ : ZMod Q₂,
        (if ZMod.castHom hd (ZMod Q₁) r₂ = r₁ then Plaw s L Q₂ w r₂ else 0))) :=
    tendsto_finset_sum _ fun r₂ _ => by
      split_ifs
      · exact lawFin_tendsto s L Q₂ w r₂
      · exact tendsto_const_nhds
  have ht2 := (lawFin_tendsto s L Q₁ w r₁).congr fun M => (lawFin_cast s M L hd w r₁).symm
  exact tendsto_nhds_unique ht1 ht2

lemma Plaw_shift (s : ℕ → Bool) (L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    ∑ b : Bool, Plaw s (L + 1) Q (Fin.cons b w) r = Plaw s L Q w (r + 1) := by
  have ht_diff : Tendsto (fun M =>
      |(∑ b : Bool, lawFin s M (L + 1) Q (Fin.cons b w) r) - lawFin s M L Q w (r + 1)|)
      ultraN (nhds |(∑ b : Bool, Plaw s (L + 1) Q (Fin.cons b w) r) - Plaw s L Q w (r + 1)|) :=
    ((tendsto_finset_sum _ fun b _ => lawFin_tendsto s (L + 1) Q (Fin.cons b w) r).sub
      (lawFin_tendsto s L Q w (r + 1))).abs
  have ht_rhs : Tendsto (fun M => 2 / Hsum M) ultraN (nhds 0) :=
    (tendsto_const_nhds.div_atTop Hsum_tendsto_atTop).mono_left ultraN_le_atTop
  have hle : |(∑ b : Bool, Plaw s (L + 1) Q (Fin.cons b w) r) - Plaw s L Q w (r + 1)| ≤ 0 :=
    le_of_tendsto_of_tendsto ht_diff ht_rhs
      (ultraN_le_atTop (eventually_atTop.mpr ⟨1, fun M hM => lawFin_shift_bound s hM L Q w r⟩))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

lemma Plaw_scale (s : ℕ → Bool) (d : ℕ) [NeZero d] (L : ℕ) (w : Fin L → Bool) :
    (d : ℝ) * ∑ w' : Fin (d * L) → Bool,
        (if (∀ j : Fin L, w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩ = w j)
         then Plaw s (d * L) d w' 0 else 0) = Plaw s L 1 w 0 := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (NeZero.pos d)
  have ht_diff : Tendsto (fun M => |(d : ℝ) * ∑ w' : Fin (d * L) → Bool,
        (if (∀ j : Fin L, w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩ = w j)
         then lawFin s M (d * L) d w' 0 else 0) - lawFin s M L 1 w 0|)
      ultraN (nhds |(d : ℝ) * ∑ w' : Fin (d * L) → Bool,
        (if (∀ j : Fin L, w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩ = w j)
         then Plaw s (d * L) d w' 0 else 0) - Plaw s L 1 w 0|) :=
    ((tendsto_const_nhds.mul (tendsto_finset_sum _ fun w' _ => by
      split_ifs
      · exact lawFin_tendsto s (d * L) d w' 0
      · exact tendsto_const_nhds)).sub (lawFin_tendsto s L 1 w 0)).abs
  have ht_rhs : Tendsto (fun M => (d : ℝ) / Hsum M + (d : ℝ) / (M : ℝ)) ultraN (nhds 0) := by
    have h1 : Tendsto (fun M => (d : ℝ) / Hsum M) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Hsum_tendsto_atTop
    have h2 : Tendsto (fun M : ℕ => (d : ℝ) / (M : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ) |> fun ht =>
        show Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop from ht)
    have h12 : Tendsto (fun M : ℕ => (d : ℝ) / Hsum M + (d : ℝ) / (M : ℝ)) atTop (nhds (0 + 0)) :=
      h1.add h2
    rw [add_zero] at h12
    exact h12.mono_left ultraN_le_atTop
  have hle := le_of_tendsto_of_tendsto ht_diff ht_rhs
    (ultraN_le_atTop (eventually_atTop.mpr ⟨d + 1, fun M hM => lawFin_scale_bound s hd (by omega) L w⟩))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-! Derived consistency and marginal uniformity -/

lemma Plaw_marg_res_shift (s : ℕ → Bool) (L Q : ℕ) [NeZero Q] (r : ZMod Q) :
    ∑ w : Fin L → Bool, Plaw s L Q w r = ∑ w : Fin L → Bool, Plaw s L Q w (r + 1) := by
  calc ∑ w : Fin L → Bool, Plaw s L Q w r
      = ∑ w : Fin L → Bool, ∑ b : Bool, Plaw s (L + 1) Q (Fin.snoc w b) r := by
        refine Finset.sum_congr rfl fun w _ => (Plaw_snoc s L Q w r).symm
    _ = ∑ w' : Fin (L + 1) → Bool, Plaw s (L + 1) Q w' r := by
        let e : ((Fin L → Bool) × Bool) ≃ (Fin (L + 1) → Bool) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun w' => (Fin.init w', w' ⟨L, Nat.lt_succ_self L⟩)
            left_inv := fun ⟨w, b⟩ => by
              ext i
              · simp [Fin.init_snoc]
              · exact Fin.snoc_last (α := fun _ => Bool) b w
            right_inv := fun w' => Fin.snoc_init_self w' }
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ w : Fin L → Bool, ∑ b : Bool, Plaw s (L + 1) Q (Fin.cons b w) r := by
        let e : ((Fin L → Bool) × Bool) ≃ (Fin (L + 1) → Bool) :=
          { toFun := fun p => Fin.cons p.2 p.1
            invFun := fun w' => (Fin.tail w', w' 0)
            left_inv := fun ⟨w, b⟩ => by
              ext i
              · simp [Fin.tail_cons]
              · simp
            right_inv := fun w' => Fin.cons_self_tail w' }
        symm
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ w : Fin L → Bool, Plaw s L Q w (r + 1) :=
        Finset.sum_congr rfl fun w _ => Plaw_shift s L Q w r

lemma Plaw_marg_res (s : ℕ → Bool) (L Q : ℕ) [NeZero Q] (r : ZMod Q) :
    ∑ w : Fin L → Bool, Plaw s L Q w r = (Q : ℝ)⁻¹ := by
  have hconst : ∀ k : ℕ, ∑ w : Fin L → Bool, Plaw s L Q w (0 : ZMod Q) =
      ∑ w : Fin L → Bool, Plaw s L Q w (k : ZMod Q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← Plaw_marg_res_shift, ih]
  have hall : ∀ r' : ZMod Q, ∑ w : Fin L → Bool, Plaw s L Q w r' =
      ∑ w : Fin L → Bool, Plaw s L Q w 0 := by
    intro r'
    have := hconst r'.val
    rw [ZMod.natCast_zmod_val] at this
    exact this.symm
  have hsum := Plaw_sum_eq_one s L Q
  rw [Finset.sum_comm] at hsum
  simp_rw [hall] at hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  rw [hall r]
  have hQ : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  exact eq_inv_of_mul_eq_one_right hsum

lemma Plaw_extend (s : ℕ → Bool) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (Q : ℕ) (w : Fin L₁ → Bool) (r : ZMod Q) :
    ∑ w' : Fin L₂ → Bool, (if (∀ j : Fin L₁, w' ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = w j)
      then Plaw s L₂ Q w' r else 0) = Plaw s L₁ Q w r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'
      refine if_neg fun hc => hw' (funext fun j => hc j)
    · simp
  | succ k ih =>
    let e : ((Fin (L₁ + k) → Bool) × Bool) ≃ (Fin (L₁ + (k + 1)) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun w' => (Fin.init w', w' ⟨L₁ + k, Nat.lt_succ_self _⟩)
        left_inv := fun ⟨w₁, b⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · exact Fin.snoc_last (α := fun _ => Bool) b w₁
        right_inv := fun w' => Fin.snoc_init_self w' }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hstep : ∀ w₁ : Fin (L₁ + k) → Bool,
        ∑ b : Bool, (if (∀ j : Fin L₁, Fin.snoc (α := fun _ => Bool) w₁ b ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ = w j)
          then Plaw s (L₁ + k + 1) Q (Fin.snoc (α := fun _ => Bool) w₁ b) r else 0) =
        if (∀ j : Fin L₁, w₁ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_right L₁ k)⟩ = w j)
          then Plaw s (L₁ + k) Q w₁ r else 0 := by
      intro w₁
      have hc : ∀ b : Bool, (∀ j : Fin L₁, Fin.snoc (α := fun _ => Bool) w₁ b ⟨j.val, by omega⟩ = w j) ↔
          (∀ j : Fin L₁, w₁ ⟨j.val, by omega⟩ = w j) := by
        intro b; refine forall_congr' fun j => ?_
        have hlt : j.val < L₁ + k := by omega
        simp [Fin.snoc, hlt]
      simp_rw [hc]
      split_ifs
      · exact Plaw_snoc s (L₁ + k) Q w₁ r
      · simp
    rw [show ∑ w₁ : Fin (L₁ + k) → Bool, ∑ b : Bool,
          (if (∀ j : Fin L₁, (e (w₁, b)) ⟨j.val, by omega⟩ = w j)
           then Plaw s (L₁ + (k + 1)) Q (e (w₁, b)) r else 0) =
        ∑ w₁ : Fin (L₁ + k) → Bool,
          (if (∀ j : Fin L₁, w₁ ⟨j.val, by omega⟩ = w j)
           then Plaw s (L₁ + k) Q w₁ r else 0) from
      Finset.sum_congr rfl fun w₁ _ => hstep w₁]
    exact ih (Nat.le_add_right L₁ k)

lemma Plaw_shift_add (s : ℕ → Bool) (k L Q : ℕ) (w : Fin L → Bool) (r : ZMod Q) :
    ∑ w' : Fin (k + L) → Bool, (if (∀ j : Fin L, w' ⟨k + j.val, by omega⟩ = w j)
      then Plaw s (k + L) Q w' r else 0) = Plaw s L Q w (r + k) := by
  induction k generalizing r with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    let e0 : (Fin (0 + L) → Bool) ≃ (Fin L → Bool) :=
      { toFun := fun w' j => w' ⟨j.val, by omega⟩
        invFun := fun w' j => w' ⟨j.val, by omega⟩
        left_inv := fun _ => funext fun _ => rfl
        right_inv := fun _ => funext fun _ => rfl }
    have hPe : ∀ w' : Fin (0 + L) → Bool, Plaw s (0 + L) Q w' r = Plaw s L Q (e0 w') r := by
      intro w'; unfold Plaw limU; congr 1; funext M; unfold lawFin
      congr 1; funext D; congr 1; funext n; congr 1; apply propext
      refine and_congr_left fun _ => ⟨fun h k => h ⟨k.val, by omega⟩, fun h k => h ⟨k.val, by omega⟩⟩
    rw [show ∑ w' : Fin (0 + L) → Bool, (if (∀ j : Fin L, w' ⟨0 + j.val, by omega⟩ = w j)
          then Plaw s (0 + L) Q w' r else 0) =
        ∑ w' : Fin (0 + L) → Bool, (if e0 w' = w then Plaw s L Q (e0 w') r else 0) from
      Finset.sum_congr rfl fun w' _ => by
        rw [hPe]; congr 1; apply propext
        exact ⟨fun h => funext fun j => by simpa [e0] using h j,
               fun h j => by simpa [e0] using congrFun h j⟩]
    rw [Fintype.sum_equiv e0 _ (fun w'' => if w'' = w then Plaw s L Q w'' r else 0) (fun _ => rfl)]
    simp
  | succ k ih =>
    let e : (Bool × (Fin (k + L) → Bool)) ≃ (Fin (k + 1 + L) → Bool) :=
      { toFun := fun p i => Fin.cons (α := fun _ => Bool) p.1 p.2 ⟨i.val, by have := i.isLt; omega⟩
        invFun := fun w' => (w' ⟨0, by omega⟩, fun i => w' ⟨i.val + 1, by have := i.isLt; omega⟩)
        left_inv := fun ⟨b, w₁⟩ => by
          apply Prod.ext
          · change Fin.cons (α := fun _ => Bool) b w₁ 0 = b; simp
          · funext i; change Fin.cons (α := fun _ => Bool) b w₁ i.succ = w₁ i; simp
        right_inv := fun w' => by
          funext i
          cases h0 : i.val with
          | zero =>
            have heqi : i = ⟨0, by omega⟩ := Fin.ext h0
            rw [heqi]
            change Fin.cons (α := fun _ => Bool) (w' ⟨0, by omega⟩)
              (fun j : Fin (k + L) => w' ⟨j.val + 1, by have := j.isLt; omega⟩) 0 = w' ⟨0, by omega⟩
            exact Fin.cons_zero _ _
          | succ m =>
            have hm : m < k + L := by have := i.isLt; omega
            have heqi : i = ⟨m + 1, by omega⟩ := Fin.ext h0
            rw [heqi]
            change Fin.cons (α := fun _ => Bool) (w' ⟨0, by omega⟩)
              (fun j : Fin (k + L) => w' ⟨j.val + 1, by have := j.isLt; omega⟩) (Fin.succ ⟨m, hm⟩) =
              w' ⟨m + 1, by omega⟩
            exact Fin.cons_succ _ _ _ }
    have hsplit : ∑ w' : Fin (k + 1 + L) → Bool,
          (if (∀ j : Fin L, w' ⟨k + 1 + j.val, by omega⟩ = w j)
           then Plaw s (k + 1 + L) Q w' r else 0) =
        ∑ w₁ : Fin (k + L) → Bool,
          (if (∀ j : Fin L, w₁ ⟨k + j.val, by omega⟩ = w j)
           then Plaw s (k + L) Q w₁ (r + 1) else 0) := by
      have heq_sum := Fintype.sum_equiv e (fun p =>
          if (∀ j : Fin L, (e p) ⟨k + 1 + j.val, by omega⟩ = w j)
          then Plaw s (k + 1 + L) Q (e p) r else 0)
        (fun w' =>
          if (∀ j : Fin L, w' ⟨k + 1 + j.val, by omega⟩ = w j)
          then Plaw s (k + 1 + L) Q w' r else 0) (fun _ => rfl)
      rw [← heq_sum, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      have hc : ∀ b : Bool, (∀ j : Fin L, (e (b, w₁)) ⟨k + 1 + j.val, by omega⟩ = w j) ↔
          (∀ j : Fin L, w₁ ⟨k + j.val, by omega⟩ = w j) := by
        intro b; refine forall_congr' fun j => ?_
        have : e (b, w₁) ⟨k + 1 + j.val, by omega⟩ = w₁ ⟨k + j.val, by omega⟩ := by
          simp [e, Fin.cons, show k + 1 + j.val = (k + j.val) + 1 by omega]
        rw [this]
      simp_rw [hc]
      split_ifs
      · have hcast : ∀ b : Bool, Plaw s (k + 1 + L) Q (e (b, w₁)) r =
            Plaw s (k + L + 1) Q (Fin.cons b w₁) r := by
          intro b
          unfold Plaw limU
          congr 1; funext M
          unfold lawFin
          congr 1; funext D; congr 1; funext n
          congr 1; apply propext
          refine and_congr_left fun _ => ?_
          constructor
          · intro h j
            have := h ⟨j.val, by omega⟩
            simpa [e] using this
          · intro h j
            have := h ⟨j.val, by omega⟩
            simpa [e] using this
        simp_rw [hcast]
        exact Plaw_shift s (k + L) Q w₁ r
      · simp
    rw [hsplit, ih (r + 1)]
    push_cast; ring_nf

lemma Plaw_expect_shift_add (s : ℕ → Bool) (k L Q : ℕ) (F : (Fin L → Bool) → ℝ) (r : ZMod Q) :
    ∑ w' : Fin (k + L) → Bool, Plaw s (k + L) Q w' r * F (fun j => w' ⟨k + j.val, by omega⟩) =
      ∑ w : Fin L → Bool, Plaw s L Q w (r + k) * F w := by
  calc ∑ w' : Fin (k + L) → Bool, Plaw s (k + L) Q w' r * F (fun j => w' ⟨k + j.val, by omega⟩)
      = ∑ w' : Fin (k + L) → Bool, ∑ w : Fin L → Bool,
          (if (∀ j : Fin L, w' ⟨k + j.val, by omega⟩ = w j)
           then Plaw s (k + L) Q w' r * F w else 0) := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_eq_single (fun j => w' ⟨k + j.val, by omega⟩)]
        · simp
        · intro w _ hw; exact if_neg fun hc => hw (funext fun j => (hc j).symm)
        · simp
    _ = ∑ w : Fin L → Bool, (∑ w' : Fin (k + L) → Bool,
          (if (∀ j : Fin L, w' ⟨k + j.val, by omega⟩ = w j)
           then Plaw s (k + L) Q w' r else 0)) * F w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w' _ => by split_ifs <;> ring
    _ = ∑ w : Fin L → Bool, Plaw s L Q w (r + k) * F w := by
        refine Finset.sum_congr rfl fun w _ => by rw [Plaw_shift_add]

lemma Plaw_expect_extend (s : ℕ → Bool) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (Q : ℕ)
    (F : (Fin L₁ → Bool) → ℝ) (r : ZMod Q) :
    ∑ w' : Fin L₂ → Bool, Plaw s L₂ Q w' r * F (fun j => w' ⟨j.val, lt_of_lt_of_le j.isLt h⟩) =
      ∑ w : Fin L₁ → Bool, Plaw s L₁ Q w r * F w := by
  calc ∑ w' : Fin L₂ → Bool, Plaw s L₂ Q w' r * F (fun j => w' ⟨j.val, lt_of_lt_of_le j.isLt h⟩)
      = ∑ w' : Fin L₂ → Bool, ∑ w : Fin L₁ → Bool,
          (if (∀ j : Fin L₁, w' ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = w j)
           then Plaw s L₂ Q w' r * F w else 0) := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_eq_single (fun j => w' ⟨j.val, lt_of_lt_of_le j.isLt h⟩)]
        · simp
        · intro w _ hw; exact if_neg fun hc => hw (funext fun j => (hc j).symm)
        · simp
    _ = ∑ w : Fin L₁ → Bool, (∑ w' : Fin L₂ → Bool,
          (if (∀ j : Fin L₁, w' ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = w j)
           then Plaw s L₂ Q w' r else 0)) * F w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w' _ => by split_ifs <;> ring
    _ = ∑ w : Fin L₁ → Bool, Plaw s L₁ Q w r * F w := by
        refine Finset.sum_congr rfl fun w _ => by rw [Plaw_extend s h]

lemma Plaw_expect_scale (s : ℕ → Bool) (d : ℕ) [NeZero d] (L : ℕ) (F : (Fin L → Bool) → ℝ) :
    (d : ℝ) * ∑ w' : Fin (d * L) → Bool,
        Plaw s (d * L) d w' 0 * F (fun j => w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩) =
      ∑ w : Fin L → Bool, Plaw s L 1 w 0 * F w := by
  calc (d : ℝ) * ∑ w' : Fin (d * L) → Bool,
          Plaw s (d * L) d w' 0 * F (fun j => w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩)
      = ∑ w : Fin L → Bool, ((d : ℝ) * ∑ w' : Fin (d * L) → Bool,
          (if (∀ j : Fin L, w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩ = w j)
           then Plaw s (d * L) d w' 0 else 0)) * F w := by
        rw [Finset.mul_sum]
        have h1 : ∀ w' : Fin (d * L) → Bool,
            Plaw s (d * L) d w' 0 * F (fun j => w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩) =
            ∑ w : Fin L → Bool,
              (if (∀ j : Fin L, w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩ = w j)
               then Plaw s (d * L) d w' 0 * F w else 0) := by
          intro w'
          rw [Finset.sum_eq_single (fun j => w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos d)⟩)]
          · simp
          · intro w _ hw; exact if_neg fun hc => hw (funext fun j => (hc j).symm)
          · simp
        simp_rw [h1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w' _ => by split_ifs <;> ring
    _ = ∑ w : Fin L → Bool, Plaw s L 1 w 0 * F w := by
        refine Finset.sum_congr rfl fun w _ => by rw [Plaw_scale s d L w]

lemma Plaw_expect_cast (s : ℕ → Bool) (L : ℕ) {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂]
    (hd : Q₁ ∣ Q₂) (F : (Fin L → Bool) → ZMod Q₁ → ℝ) :
    ∑ w : Fin L → Bool, ∑ r₂ : ZMod Q₂, Plaw s L Q₂ w r₂ * F w (ZMod.castHom hd (ZMod Q₁) r₂) =
      ∑ w : Fin L → Bool, ∑ r₁ : ZMod Q₁, Plaw s L Q₁ w r₁ * F w r₁ := by
  refine Finset.sum_congr rfl fun w _ => ?_
  calc ∑ r₂ : ZMod Q₂, Plaw s L Q₂ w r₂ * F w (ZMod.castHom hd (ZMod Q₁) r₂)
      = ∑ r₂ : ZMod Q₂, ∑ r₁ : ZMod Q₁,
          (if ZMod.castHom hd (ZMod Q₁) r₂ = r₁ then Plaw s L Q₂ w r₂ * F w r₁ else 0) := by
        refine Finset.sum_congr rfl fun r₂ _ => by
          rw [Finset.sum_eq_single (ZMod.castHom hd (ZMod Q₁) r₂)]
          · simp
          · intro r₁ _ hr₁; exact if_neg (Ne.symm hr₁)
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ r₁ : ZMod Q₁, (∑ r₂ : ZMod Q₂,
          (if ZMod.castHom hd (ZMod Q₁) r₂ = r₁ then Plaw s L Q₂ w r₂ else 0)) * F w r₁ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₂ _ => by split_ifs <;> ring
    _ = ∑ r₁ : ZMod Q₁, Plaw s L Q₁ w r₁ * F w r₁ := by
        refine Finset.sum_congr rfl fun r₁ _ => by rw [Plaw_cast s L hd w r₁]

lemma Plaw_expect_sub_eq_one (s : ℕ → Bool) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (Q : ℕ) [NeZero Q]
    (F : (Fin L₁ → Bool) → ZMod Q → ℝ) :
    ∑ w' : Fin L₂ → Bool, ∑ r : ZMod Q,
        Plaw s L₂ Q w' r * F (fun j => w' ⟨j.val, lt_of_lt_of_le j.isLt h⟩) r =
      ∑ w : Fin L₁ → Bool, ∑ r : ZMod Q, Plaw s L₁ Q w r * F w r := by
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Plaw_expect_extend s h Q (fun w => F w r) r

lemma Plaw_expect_res_one (s : ℕ → Bool) (L : ℕ) {Q : ℕ} [NeZero Q] (F : (Fin L → Bool) → ℝ) :
    ∑ w : Fin L → Bool, ∑ r : ZMod Q, Plaw s L Q w r * F w =
      ∑ w : Fin L → Bool, Plaw s L 1 w 0 * F w := by
  have := Plaw_expect_cast s L (one_dvd Q) (fun w _ => F w)
  have h1 : ∀ w : Fin L → Bool, ∑ r₁ : ZMod 1, Plaw s L 1 w r₁ * F w = Plaw s L 1 w 0 * F w := by
    intro w
    rw [Fintype.sum_eq_single (0 : ZMod 1)]
    intro r₁ hr₁; exact absurd (Subsingleton.elim r₁ 0) hr₁
  simp_rw [h1] at this
  exact this

/-! ### Correlation function -/

noncomputable def corrNat (s : ℕ → Bool) (h : ℕ) : ℝ :=
  ∑ w : Fin (h + 1) → Bool, Plaw s (h + 1) 1 w 0 * (bval (w 0) * bval (w ⟨h, Nat.lt_succ_self h⟩))

noncomputable def corr (s : ℕ → Bool) (h : ℤ) : ℝ := corrNat s h.natAbs

lemma corr_neg (s : ℕ → Bool) (h : ℤ) : corr s (-h) = corr s h := by
  simp [corr]

lemma corr_zero (s : ℕ → Bool) : corr s 0 = 1 := by
  simp only [corr, Int.natAbs_zero, corrNat]
  have h1 : ∀ w : Fin 1 → Bool, bval (w 0) * bval (w ⟨0, Nat.lt_succ_self 0⟩) = 1 := by
    intro w; change bval (w 0) * bval (w 0) = 1; rw [← sq, bval_sq]
  simp_rw [h1, mul_one]
  have h1s : ∀ w : Fin 1 → Bool, ∑ r : ZMod 1, Plaw s 1 1 w r = Plaw s 1 1 w 0 := fun w =>
    Fintype.sum_eq_single (0 : ZMod 1) fun r hr => absurd (Subsingleton.elim r 0) hr
  have hs := Plaw_sum_eq_one s 1 1
  simp_rw [h1s] at hs; exact hs

lemma abs_corr_le_one (s : ℕ → Bool) (h : ℤ) : |corr s h| ≤ 1 := by
  unfold corr corrNat
  calc |∑ w : Fin (h.natAbs + 1) → Bool,
        Plaw s (h.natAbs + 1) 1 w 0 * (bval (w 0) * bval (w ⟨h.natAbs, Nat.lt_succ_self _⟩))|
      ≤ ∑ w : Fin (h.natAbs + 1) → Bool,
        |Plaw s (h.natAbs + 1) 1 w 0 * (bval (w 0) * bval (w ⟨h.natAbs, Nat.lt_succ_self _⟩))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w : Fin (h.natAbs + 1) → Bool, Plaw s (h.natAbs + 1) 1 w 0 := by
        refine Finset.sum_congr rfl fun w _ => by
          rw [abs_mul, abs_of_nonneg (Plaw_nonneg _ _ _ _ _), abs_bval_mul, mul_one]
    _ = 1 := by
        have h1s : ∀ w : Fin (h.natAbs + 1) → Bool,
            ∑ r : ZMod 1, Plaw s (h.natAbs + 1) 1 w r = Plaw s (h.natAbs + 1) 1 w 0 := fun w =>
          Fintype.sum_eq_single (0 : ZMod 1) fun r hr => absurd (Subsingleton.elim r 0) hr
        have hs := Plaw_sum_eq_one s (h.natAbs + 1) 1
        simp_rw [h1s] at hs; exact hs

lemma Plaw_expect_pair_le (s : ℕ → Bool) {L i j : ℕ} (hi : i < L) (hj : j < L) (hij : i ≤ j) :
    ∑ w : Fin L → Bool, Plaw s L 1 w 0 * (bval (w ⟨i, hi⟩) * bval (w ⟨j, hj⟩)) =
      corrNat s (j - i) := by
  have h1 : ∑ w : Fin L → Bool, Plaw s L 1 w 0 * (bval (w ⟨i, hi⟩) * bval (w ⟨j, hj⟩)) =
      ∑ w : Fin (j + 1) → Bool, Plaw s (j + 1) 1 w 0 *
        (bval (w ⟨i, by omega⟩) * bval (w ⟨j, Nat.lt_succ_self j⟩)) := by
    exact Plaw_expect_extend s (Nat.succ_le_of_lt hj) 1
      (fun w => bval (w ⟨i, by omega⟩) * bval (w ⟨j, Nat.lt_succ_self j⟩)) 0
  rw [h1]
  have h2 : ∑ w : Fin (j + 1) → Bool, Plaw s (j + 1) 1 w 0 *
        (bval (w ⟨i, by omega⟩) * bval (w ⟨j, Nat.lt_succ_self j⟩)) =
      ∑ w : Fin (i + (j - i + 1)) → Bool, Plaw s (i + (j - i + 1)) 1 w 0 *
        (bval (w ⟨i + 0, by omega⟩) * bval (w ⟨i + (j - i), by omega⟩)) := by
    let e : (Fin (i + (j - i + 1)) → Bool) ≃ (Fin (j + 1) → Bool) :=
      { toFun := fun w k => w ⟨k.val, by have := k.isLt; omega⟩
        invFun := fun w k => w ⟨k.val, by have := k.isLt; omega⟩
        left_inv := fun _ => funext fun _ => rfl
        right_inv := fun _ => funext fun _ => rfl }
    symm
    refine Fintype.sum_equiv e _ _ fun w => ?_
    have hP : Plaw s (i + (j - i + 1)) 1 w 0 = Plaw s (j + 1) 1 (e w) 0 := by
      unfold Plaw limU; congr 1; funext M; unfold lawFin
      congr 1; funext D; congr 1; funext n; congr 1; apply propext
      refine and_congr_left fun _ => ⟨fun h k => h ⟨k.val, by omega⟩, fun h k => h ⟨k.val, by omega⟩⟩
    rw [hP]
    have heq_idx : (⟨i + (j - i), by omega⟩ : Fin (i + (j - i + 1))) = ⟨j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [e, Equiv.coe_fn_mk, Nat.add_zero, heq_idx]
  rw [h2]
  have h3 := Plaw_expect_shift_add s i (j - i + 1) 1
    (fun w => bval (w 0) * bval (w ⟨j - i, Nat.lt_succ_self _⟩)) 0
  have hz : (0 : ZMod 1) + (i : ZMod 1) = 0 := Subsingleton.elim _ _
  rw [hz] at h3
  exact h3

lemma Plaw_expect_pair (s : ℕ → Bool) {L : ℕ} (i j : Fin L) :
    ∑ w : Fin L → Bool, Plaw s L 1 w 0 * (bval (w i) * bval (w j)) =
      corr s ((i.val : ℤ) - (j.val : ℤ)) := by
  by_cases h : i.val ≤ j.val
  · rw [Plaw_expect_pair_le s i.isLt j.isLt h]
    unfold corr
    congr 1; omega
  · push_neg at h
    have : ∀ w : Fin L → Bool, bval (w i) * bval (w j) = bval (w j) * bval (w i) :=
      fun w => mul_comm _ _
    simp_rw [this]
    rw [Plaw_expect_pair_le s j.isLt i.isLt h.le]
    unfold corr
    congr 1; omega

lemma Plaw_expect_pair_scaled (s : ℕ → Bool) (p : ℕ) [NeZero p] (h : ℕ) {L : ℕ}
    (hL : p * (h + 1) ≤ L) :
    ∑ w : Fin L → Bool, ∑ r : ZMod p,
        Plaw s L p w r * (bval (w ⟨(-r).val, lt_of_lt_of_le ((-r).val_lt) (by
          calc p ≤ p * (h + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos h)
            _ ≤ L := hL)⟩) *
          bval (w ⟨(-r).val + p * h, by
            have := (-r).val_lt; nlinarith⟩)) =
      corrNat s h := by
  have h1 : ∀ r : ZMod p,
      ∑ w : Fin L → Bool, Plaw s L p w r *
          (bval (w ⟨(-r).val, lt_of_lt_of_le ((-r).val_lt) (by
              calc p ≤ p * (h + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos h)
                _ ≤ L := hL)⟩) *
            bval (w ⟨(-r).val + p * h, by have := (-r).val_lt; nlinarith⟩)) =
        (p : ℝ)⁻¹ * corrNat s h := by
    intro r
    let i := (-r).val
    have hi : i < p := (-r).val_lt
    have hlen' : i + (p * h + 1) ≤ L := by nlinarith
    have hext := Plaw_expect_extend s hlen' p
      (fun w => bval (w ⟨i + 0, by omega⟩) * bval (w ⟨i + p * h, by omega⟩)) r
    simp only [Nat.add_zero] at hext
    have hext2 := Plaw_expect_shift_add s i (p * h + 1) p
      (fun w => bval (w 0) * bval (w ⟨p * h, by omega⟩)) r
    have hri : r + (i : ZMod p) = 0 := by
      change r + ((-r).val : ZMod p) = 0
      rw [ZMod.natCast_zmod_val, add_neg_cancel]
    rw [hri] at hext2
    -- Wait: to apply Plaw_scale, we need length p * (h + 1), which is ≤ L!
    have hlen_sc : p * (h + 1) ≤ L := hL
    -- Extend from p*h+1 to p*(h+1) at residue 0!
    have hstep_up := Plaw_expect_extend s (show p * h + 1 ≤ p * (h + 1) by nlinarith) p
      (fun w => bval (w 0) * bval (w ⟨p * h, by omega⟩)) 0
    have hsc := Plaw_expect_scale s p (h + 1)
      (fun w => bval (w 0) * bval (w ⟨h, Nat.lt_succ_self h⟩))
    have hsc' : ∑ w' : Fin (p * (h + 1)) → Bool, Plaw s (p * (h + 1)) p w' 0 *
          (bval (w' 0) * bval (w' ⟨p * h, by nlinarith⟩)) = (p : ℝ)⁻¹ * corrNat s h := by
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have := congrArg (fun x => (p : ℝ)⁻¹ * x) hsc
      simp only [← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
      simpa [mul_assoc, corrNat] using this
    calc ∑ w : Fin L → Bool, Plaw s L p w r *
            (bval (w ⟨i, by nlinarith⟩) * bval (w ⟨i + p * h, by nlinarith⟩))
        = ∑ w : Fin (i + (p * h + 1)) → Bool, Plaw s (i + (p * h + 1)) p w r *
            (bval (w ⟨i + 0, by omega⟩) * bval (w ⟨i + p * h, by omega⟩)) := hext
      _ = ∑ w : Fin (p * h + 1) → Bool, Plaw s (p * h + 1) p w 0 *
            (bval (w 0) * bval (w ⟨p * h, by omega⟩)) := hext2
      _ = ∑ w : Fin (p * (h + 1)) → Bool, Plaw s (p * (h + 1)) p w 0 *
            (bval (w 0) * bval (w ⟨p * h, by nlinarith⟩)) := hstep_up.symm
      _ = (p : ℝ)⁻¹ * corrNat s h := hsc'
  rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)), one_mul]

/-! ### Part 2: Finite entropy, Pinsker, and Lemma 3 -/

lemma binary_pinsker_aux {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {a : ℝ} (ha : b ≤ a) (ha1 : a < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  let g : ℝ → ℝ := fun x =>
    x * Real.log (x / b) + (1 - x) * Real.log ((1 - x) / (1 - b)) - 2 * (x - b) ^ 2
  let g' : ℝ → ℝ := fun x =>
    Real.log (x / b) - Real.log ((1 - x) / (1 - b)) - 4 * (x - b)
  let g'' : ℝ → ℝ := fun x => 1 / x + 1 / (1 - x) - 4
  have hg_deriv : ∀ x ∈ Set.Icc b a, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hb0 hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2, ha1]
    have h1 : HasDerivAt (fun t => t * Real.log (t / b)) (Real.log (x / b) + 1) x := by
      have hd1 : HasDerivAt (fun t => t / b) (1 / b) x := (hasDerivAt_id x).div_const b
      have hd2 : HasDerivAt (fun t => Real.log (t / b)) ((1 / b) / (x / b)) x :=
        hd1.log (div_pos hx0 hb0).ne'
      refine ((hasDerivAt_id x).mul hd2).congr_deriv ?_
      change 1 * Real.log (x / b) + x * (1 / b / (x / b)) = Real.log (x / b) + 1
      have := hb0.ne'; have := hx0.ne'; field_simp
    have h2 : HasDerivAt (fun t => (1 - t) * Real.log ((1 - t) / (1 - b)))
        (-Real.log ((1 - x) / (1 - b)) - 1) x := by
      have hd0 : HasDerivAt (fun t => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun t => (1 - t) / (1 - b)) ((-1) / (1 - b)) x :=
        hd0.div_const (1 - b)
      have hd2 : HasDerivAt (fun t => Real.log ((1 - t) / (1 - b)))
          (((-1) / (1 - b)) / ((1 - x) / (1 - b))) x :=
        hd1.log (div_pos hx1 (by linarith)).ne'
      exact (hd0.mul hd2).congr_deriv (by
        have : 1 - b ≠ 0 := by linarith
        have := hx1.ne'; field_simp; ring)
    have h3 : HasDerivAt (fun t => 2 * (t - b) ^ 2) (4 * (x - b)) x := by
      have hd0 : HasDerivAt (fun t => t - b) 1 x := (hasDerivAt_id x).sub_const b
      exact ((hd0.pow 2).const_mul 2).congr_deriv (by ring)
    exact ((h1.add h2).sub h3).congr_deriv (by dsimp only [g']; ring)
  have hg'_deriv : ∀ x ∈ Set.Icc b a, HasDerivAt g' (g'' x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hb0 hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2, ha1]
    have h1 : HasDerivAt (fun t => Real.log (t / b)) (1 / x) x :=
      (((hasDerivAt_id x).div_const b).log (div_pos hx0 hb0).ne').congr_deriv (by
        change 1 / b / (x / b) = 1 / x
        have := hb0.ne'; have := hx0.ne'; field_simp)
    have h2 : HasDerivAt (fun t => Real.log ((1 - t) / (1 - b))) (-(1 / (1 - x))) x := by
      have hd0 : HasDerivAt (fun t => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      refine ((hd0.div_const (1 - b)).log (div_pos hx1 (by linarith)).ne').congr_deriv ?_
      have : 1 - b ≠ 0 := by linarith
      have := hx1.ne'; field_simp
    have h3 : HasDerivAt (fun t => 4 * (t - b)) 4 x :=
      (((hasDerivAt_id x).sub_const b).const_mul 4).congr_deriv (by ring)
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp only [g'']; ring)
  have hg'_mono : MonotoneOn g' (Set.Icc b a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc b a) ?_ ?_ ?_
    · exact fun x hx => (hg'_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg'_deriv x hx').deriv]
      dsimp [g'']
      have hx0 : 0 < x := lt_of_lt_of_le hb0 hx'.1
      have hx1 : 0 < 1 - x := by linarith [hx'.2, ha1]
      rw [show 1 / x + 1 / (1 - x) - 4 = (2 * x - 1) ^ 2 / (x * (1 - x)) by field_simp; ring]
      positivity
  have hg'_nonneg : ∀ x ∈ Set.Icc b a, 0 ≤ g' x := by
    intro x hx
    have hb0' : g' b = 0 := by simp [g', div_self hb0.ne', div_self (show 1 - b ≠ 0 by linarith)]
    rw [← hb0']
    exact hg'_mono ⟨le_rfl, ha⟩ hx hx.1
  have hg_mono : MonotoneOn g (Set.Icc b a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc b a) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      exact hg'_nonneg x hx'
  have hgb : g b = 0 := by simp [g, div_self hb0.ne', div_self (show 1 - b ≠ 0 by linarith)]
  have := hg_mono ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
  rw [hgb] at this
  dsimp [g] at this; linarith

lemma binary_pinsker_one {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    2 * (1 - b) ^ 2 ≤ -Real.log b := by
  let h : ℝ → ℝ := fun x => -Real.log x - 2 * (1 - x) ^ 2
  have hh_deriv : ∀ x ∈ Set.Icc b 1, HasDerivAt h (-(1 / x) + 4 * (1 - x)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hb0 hx.1
    have h1 : HasDerivAt (fun t => -Real.log t) (-(1 / x)) x :=
      (Real.hasDerivAt_log hx0.ne').neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => 2 * (1 - t) ^ 2) (-4 * (1 - x)) x := by
      have hd0 : HasDerivAt (fun t => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact ((hd0.pow 2).const_mul 2).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hh_anti : AntitoneOn h (Set.Icc b 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc b 1) ?_ ?_ ?_
    · exact fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hh_deriv x hx').deriv]
      have hx0 : 0 < x := lt_of_lt_of_le hb0 hx'.1
      rw [show -(1 / x) + 4 * (1 - x) = -((2 * x - 1) ^ 2 / x) by field_simp; ring]
      exact neg_nonpos.mpr (by positivity)
  have h1 : h 1 = 0 := by simp [h]
  have := hh_anti ⟨le_rfl, hb1⟩ ⟨hb1, le_rfl⟩ hb1
  rw [h1] at this; dsimp [h] at this; linarith

lemma binary_pinsker {a b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (ha : b ≤ a) (ha1 : a ≤ 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  by_cases hba : a = 1
  · subst hba
    have := binary_pinsker_one hb0 hb1
    simp only [one_div, Real.log_inv, one_mul, sub_self, zero_mul, add_zero]
    linarith
  · have ha1' : a < 1 := lt_of_le_of_ne ha1 hba
    have hb1' : b < 1 := lt_of_le_of_lt ha ha1'
    exact binary_pinsker_aux hb0 hb1' ha ha1'

lemma log_sum_ineq {α : Type*} (S : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hac : ∀ x ∈ S, q x = 0 → p x = 0) (hQ : 0 < ∑ x ∈ S, q x) :
    (∑ x ∈ S, p x) * Real.log ((∑ x ∈ S, p x) / (∑ x ∈ S, q x)) ≤
      ∑ x ∈ S, p x * Real.log (p x / q x) := by
  let Q := ∑ x ∈ S, q x
  let T := S.filter fun x => 0 < q x
  have hQT : ∑ x ∈ T, q x = Q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (hq x hx)).symm
  have hPT : ∑ x ∈ T, p x = ∑ x ∈ S, p x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · rfl
    · exact (hac x hx (le_antisymm (not_lt.mp h) (hq x hx))).symm
  have hsumT : ∑ x ∈ T, p x * Real.log (p x / q x) = ∑ x ∈ S, p x * Real.log (p x / q x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · rfl
    · simp [hac x hx (le_antisymm (not_lt.mp h) (hq x hx))]
  rw [← hPT, ← hsumT]
  change (∑ x ∈ T, p x) * Real.log ((∑ x ∈ T, p x) / Q) ≤ ∑ x ∈ T, p x * Real.log (p x / q x)
  have hw_nonneg : ∀ x ∈ T, 0 ≤ q x / Q := fun x hx => div_nonneg (hq x (Finset.mem_filter.mp hx).1) hQ.le
  have hw_sum : ∑ x ∈ T, q x / Q = 1 := by rw [← Finset.sum_div, hQT, div_self hQ.ne']
  have ht_mem : ∀ x ∈ T, p x / q x ∈ Set.Ici (0 : ℝ) := fun x hx =>
    div_nonneg (hp x (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2.le
  have hj := Real.convexOn_mul_log.map_sum_le hw_nonneg hw_sum ht_mem
  have hlhs : ∑ x ∈ T, q x / Q * (p x / q x) = (∑ x ∈ T, p x) / Q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hqx : q x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
    field_simp
  have hrhs : ∑ x ∈ T, q x / Q * (p x / q x * Real.log (p x / q x)) =
      (∑ x ∈ T, p x * Real.log (p x / q x)) / Q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hqx : q x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
    field_simp
  simp only [smul_eq_mul] at hj
  rw [hlhs, hrhs] at hj
  change (∑ x ∈ T, p x) * Real.log ((∑ x ∈ T, p x) / Q) ≤ ∑ x ∈ T, p x * Real.log (p x / q x)
  have := mul_le_mul_of_nonneg_right hj hQ.le
  calc (∑ x ∈ T, p x) * Real.log ((∑ x ∈ T, p x) / Q)
      = ((∑ x ∈ T, p x) / Q * Real.log ((∑ x ∈ T, p x) / Q)) * Q := by
          rw [mul_right_comm, div_mul_cancel₀ _ hQ.ne']
    _ ≤ (∑ x ∈ T, p x * Real.log (p x / q x)) / Q * Q := this
    _ = ∑ x ∈ T, p x * Real.log (p x / q x) := div_mul_cancel₀ _ hQ.ne'

noncomputable def KL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

lemma KL_nonneg {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hac : ∀ x, q x = 0 → p x = 0) :
    0 ≤ KL p q := by
  have := log_sum_ineq Finset.univ p q (fun x _ => hp x) (fun x _ => hq x)
    (fun x _ => hac x) (by rw [hq1]; norm_num)
  simp only [hp1, hq1, div_one, Real.log_one, mul_zero] at this
  exact this

lemma pinsker {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hac : ∀ x, q x = 0 → p x = 0) :
    (∑ x, |p x - q x|) ^ 2 ≤ 2 * KL p q := by
  let A := Finset.univ.filter fun x => q x ≤ p x
  let a := ∑ x ∈ A, p x
  let b := ∑ x ∈ A, q x
  have h1a : ∑ x ∈ Aᶜ, p x = 1 - a := by
    have := Finset.sum_add_sum_compl A p; linarith
  have h1b : ∑ x ∈ Aᶜ, q x = 1 - b := by
    have := Finset.sum_add_sum_compl A q; linarith
  have htv : ∑ x, |p x - q x| = 2 * (a - b) := by
    rw [← Finset.sum_add_sum_compl A (fun x => |p x - q x|)]
    have hA : ∑ x ∈ A, |p x - q x| = a - b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    have hAc : ∑ x ∈ Aᶜ, |p x - q x| = (1 - b) - (1 - a) := by
      rw [← h1b, ← h1a, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have : p x < q x := not_le.mp fun hle => (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      rw [abs_of_neg (sub_neg.mpr this)]; ring
    rw [hA, hAc]; ring
  have hba : b ≤ a := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑ x ∈ Aᶜ, p x := Finset.sum_nonneg fun x _ => hp x
    linarith
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hq x
  have hb1 : b ≤ 1 := by linarith
  by_cases hbz : b = 0
  · have hqA : ∀ x ∈ A, q x = 0 := fun x hx =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hq y)).mp hbz x hx
    have ha0 : a = 0 := Finset.sum_eq_zero fun x hx => hac x (hqA x hx)
    rw [htv, ha0, hbz]; simp [KL_nonneg p q hp hp1 hq hq1 hac]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    have hKL_split : KL p q = (∑ x ∈ A, p x * Real.log (p x / q x)) +
        (∑ x ∈ Aᶜ, p x * Real.log (p x / q x)) := (Finset.sum_add_sum_compl A _).symm
    have hpartA : a * Real.log (a / b) ≤ ∑ x ∈ A, p x * Real.log (p x / q x) :=
      log_sum_ineq A p q (fun x _ => hp x) (fun x _ => hq x) (fun x _ => hac x) hb_pos
    have hpartAc : (1 - a) * Real.log ((1 - a) / (1 - b)) ≤
        ∑ x ∈ Aᶜ, p x * Real.log (p x / q x) := by
      by_cases hb_one : b = 1
      · have ha_one : a = 1 := le_antisymm ha1 (by linarith)
        rw [ha_one, hb_one, sub_self, zero_mul]
        refine Finset.sum_nonneg fun x hx => ?_
        have hq0 : q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hq y)).mp
          (by rw [h1b, hb_one, sub_self]) x hx
        simp [hac x hq0]
      · have h1b_pos : 0 < 1 - b := sub_pos.mpr (lt_of_le_of_ne hb1 hb_one)
        have := log_sum_ineq Aᶜ p q (fun x _ => hp x) (fun x _ => hq x) (fun x _ => hac x)
          (by rw [h1b]; exact h1b_pos)
        rwa [h1a, h1b] at this
    rw [htv, hKL_split]
    have hbp := binary_pinsker hb_pos hb1 hba ha1
    linarith

lemma expect_diff_sq_le_two_KL {α : Type*} [Fintype α] (p q F : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hac : ∀ x, q x = 0 → p x = 0)
    (hF : ∀ x, |F x| ≤ 1) :
    (∑ x, p x * F x - ∑ x, q x * F x) ^ 2 ≤ 2 * KL p q := by
  have h1 : |∑ x, p x * F x - ∑ x, q x * F x| ≤ ∑ x, |p x - q x| := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ x, (p x * F x - q x * F x)|
        ≤ ∑ x, |p x * F x - q x * F x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |p x - q x| * |F x| := Finset.sum_congr rfl fun x _ => by rw [← sub_mul, abs_mul]
      _ ≤ ∑ x, |p x - q x| * 1 := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
      _ = ∑ x, |p x - q x| := by simp
  have h2 : (∑ x, p x * F x - ∑ x, q x * F x) ^ 2 ≤ (∑ x, |p x - q x|) ^ 2 := by
    rw [← sq_abs (∑ x, p x * F x - ∑ x, q x * F x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact h2.trans (pinsker p q hp hp1 hq hq1 hac)

noncomputable def ent {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (p x)

lemma ent_nonneg {α : Type*} [Fintype α] (p : α → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) :
    0 ≤ ent p :=
  Finset.sum_nonneg fun x _ => Real.negMulLog_nonneg (hp0 x) (hp1 x)

lemma ent_le_log_card {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    ent p ≤ Real.log (Fintype.card α) := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hkl := KL_nonneg p (fun _ => ((Fintype.card α : ℝ)⁻¹)) hp0 hp1
    (fun _ => by positivity) (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    (fun x hx => absurd hx (inv_ne_zero hc.ne'))
  have heq : KL p (fun _ => ((Fintype.card α : ℝ)⁻¹)) = Real.log (Fintype.card α) - ent p := by
    unfold KL ent
    have h1 : ∀ x, p x * Real.log (p x / (Fintype.card α : ℝ)⁻¹) =
        p x * Real.log (Fintype.card α) - Real.negMulLog (p x) := by
      intro x
      by_cases hpx : p x = 0
      · simp [hpx, Real.negMulLog_def]
      · rw [div_inv_eq_mul, Real.log_mul hpx hc.ne', Real.negMulLog_def]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  linarith

lemma ent_uniform {α : Type*} [Fintype α] [Nonempty α] :
    ent (fun _ : α => (Fintype.card α : ℝ)⁻¹) = Real.log (Fintype.card α) := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  unfold ent
  simp [Real.negMulLog_def, Finset.sum_const, nsmul_eq_mul]

lemma ent_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    ent (fun x => p (e x)) = ent p :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

noncomputable def entCond {α β : Type*} [Fintype α] [Fintype β] (p : α → β → ℝ) : ℝ :=
  ent (fun z : α × β => p z.1 z.2) - ent (fun y : β => ∑ x : α, p x y)

noncomputable def MI {α β : Type*} [Fintype α] [Fintype β] (p : α → β → ℝ) : ℝ :=
  ent (fun x : α => ∑ y : β, p x y) + ent (fun y : β => ∑ x : α, p x y) -
    ent (fun z : α × β => p z.1 z.2)

lemma MI_eq_KL {α β : Type*} [Fintype α] [Fintype β] (p : α → β → ℝ)
    (hp0 : ∀ x y, 0 ≤ p x y) :
    MI p = KL (fun z : α × β => p z.1 z.2)
      (fun z : α × β => (∑ y, p z.1 y) * (∑ x, p x z.2)) := by
  unfold MI KL ent
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : α, Real.negMulLog (∑ y, p x y) =
      ∑ y, -p x y * Real.log (∑ y', p x y') := fun x => by
    simp only [Real.negMulLog_def, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have h2 : ∑ y : β, Real.negMulLog (∑ x, p x y) =
      ∑ x : α, ∑ y : β, -p x y * Real.log (∑ x', p x' y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Real.negMulLog_def, ← Finset.sum_mul, Finset.sum_neg_distrib]
  simp_rw [h1, h2]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hpxy : p x y = 0
  · simp [hpxy, Real.negMulLog_def]
  · have hpos : 0 < p x y := lt_of_le_of_ne (hp0 x y) (Ne.symm hpxy)
    have hpx : 0 < ∑ y', p x y' :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun y' _ => hp0 x y') (Finset.mem_univ y))
    have hpy : 0 < ∑ x', p x' y :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hp0 x' y) (Finset.mem_univ x))
    rw [Real.negMulLog_def, Real.log_div hpos.ne' (mul_pos hpx hpy).ne',
      Real.log_mul hpx.ne' hpy.ne']
    ring

lemma entCond_nonneg {α β : Type*} [Fintype α] [Fintype β] (p : α → β → ℝ)
    (hp0 : ∀ x y, 0 ≤ p x y) (hp1 : ∑ x, ∑ y, p x y = 1) :
    0 ≤ entCond p := by
  unfold entCond ent
  rw [Fintype.sum_prod_type]
  have hle : ∀ y : β, Real.negMulLog (∑ x, p x y) ≤ ∑ x, Real.negMulLog (p x y) := by
    intro y
    have hpy0 : 0 ≤ ∑ x, p x y := Finset.sum_nonneg fun x _ => hp0 x y
    have hpy1 : ∑ x, p x y ≤ 1 := by
      have := Finset.single_le_sum (f := fun y' => ∑ x, p x y')
        (fun y' _ => Finset.sum_nonneg fun x _ => hp0 x y') (Finset.mem_univ y)
      rw [Finset.sum_comm] at hp1; linarith
    calc Real.negMulLog (∑ x, p x y)
        = -(∑ x, p x y) * Real.log (∑ x, p x y) := by simp only [Real.negMulLog_def]
      _ = ∑ x, -p x y * Real.log (∑ x', p x' y) := by rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      _ ≤ ∑ x, Real.negMulLog (p x y) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hpxy : p x y = 0
          · simp [hpxy, Real.negMulLog_def]
          · have hpos : 0 < p x y := lt_of_le_of_ne (hp0 x y) (Ne.symm hpxy)
            have hle' : p x y ≤ ∑ x', p x' y :=
              Finset.single_le_sum (fun x' _ => hp0 x' y) (Finset.mem_univ x)
            rw [Real.negMulLog_def]
            nlinarith [Real.log_le_log hpos hle']
  rw [Finset.sum_comm]
  linarith [Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hle y]

lemma entCond_le_ent_fst {α β : Type*} [Fintype α] [Fintype β] (p : α → β → ℝ)
    (hp0 : ∀ x y, 0 ≤ p x y) (hp1 : ∑ x, ∑ y, p x y = 1) :
    entCond p ≤ ent (fun x => ∑ y, p x y) := by
  have hmi : 0 ≤ MI p := by
    rw [MI_eq_KL p hp0]
    refine KL_nonneg _ _ (fun z => hp0 z.1 z.2) ?_ (fun z => mul_nonneg
      (Finset.sum_nonneg fun y _ => hp0 z.1 y) (Finset.sum_nonneg fun x _ => hp0 x z.2)) ?_ ?_
    · rw [Fintype.sum_prod_type]; exact hp1
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hy1 : ∑ y, ∑ x, p x y = 1 := by rw [Finset.sum_comm]; exact hp1
      simp_rw [hy1, mul_one]; exact hp1
    · intro z hz
      have hpos := hp0 z.1 z.2
      rcases mul_eq_zero.mp hz with hx | hy
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hp0 z.1 y).mp hx z.2 (Finset.mem_univ _)
        exact this
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hp0 x z.2).mp hy z.1 (Finset.mem_univ _)
        exact this
  unfold entCond MI at *; linarith

lemma cmi_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (p : α → β → γ → ℝ)
    (hp0 : ∀ x y z, 0 ≤ p x y z) (hp1 : ∑ x, ∑ y, ∑ z, p x y z = 1) :
    0 ≤ ent (fun q : α × β => ∑ z, p q.1 q.2 z) + ent (fun q : α × γ => ∑ y, p q.1 y q.2) -
      ent (fun q : α × β × γ => p q.1 q.2.1 q.2.2) - ent (fun x : α => ∑ y, ∑ z, p x y z) := by
  let pX : α → ℝ := fun x => ∑ y, ∑ z, p x y z
  let pXY : α → β → ℝ := fun x y => ∑ z, p x y z
  let pXZ : α → γ → ℝ := fun x z => ∑ y, p x y z
  have h1 : ent (fun q : α × β => pXY q.1 q.2) =
      ∑ x, ∑ y, ∑ z, -p x y z * Real.log (pXY x y) := by
    unfold ent; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Real.negMulLog_def, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have h2 : ent (fun q : α × γ => pXZ q.1 q.2) =
      ∑ x, ∑ y, ∑ z, -p x y z * Real.log (pXZ x z) := by
    unfold ent; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Real.negMulLog_def, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have h3 : ent (fun q : α × β × γ => p q.1 q.2.1 q.2.2) =
      ∑ x, ∑ y, ∑ z, -p x y z * Real.log (p x y z) := by
    unfold ent; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]; rfl
  have h4 : ent pX = ∑ x, ∑ y, ∑ z, -p x y z * Real.log (pX x) := by
    unfold ent
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.negMulLog_def]
    simp_rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    rfl
  have hsum : ent (fun q : α × β => pXY q.1 q.2) + ent (fun q : α × γ => pXZ q.1 q.2) -
      ent (fun q : α × β × γ => p q.1 q.2.1 q.2.2) - ent pX =
      ∑ x, ∑ y, ∑ z, p x y z * (-Real.log (pXY x y * pXZ x z / (p x y z * pX x))) := by
    rw [h1, h2, h3, h4]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    by_cases hpz : p x y z = 0
    · simp [hpz]
    · have hpz_pos : 0 < p x y z := lt_of_le_of_ne (hp0 x y z) (Ne.symm hpz)
      have hpXY_pos : 0 < pXY x y :=
        lt_of_lt_of_le hpz_pos (Finset.single_le_sum (fun z' _ => hp0 x y z') (Finset.mem_univ z))
      have hpXZ_pos : 0 < pXZ x z :=
        lt_of_lt_of_le hpz_pos (Finset.single_le_sum (fun y' _ => hp0 x y' z) (Finset.mem_univ y))
      have hpX_pos : 0 < pX x :=
        lt_of_lt_of_le hpXY_pos (Finset.single_le_sum (fun y' _ =>
          Finset.sum_nonneg fun z' _ => hp0 x y' z') (Finset.mem_univ y))
      rw [Real.log_div (mul_pos hpXY_pos hpXZ_pos).ne' (mul_pos hpz_pos hpX_pos).ne',
        Real.log_mul hpXY_pos.ne' hpXZ_pos.ne', Real.log_mul hpz_pos.ne' hpX_pos.ne']
      ring
  change 0 ≤ ent (fun q : α × β => pXY q.1 q.2) + ent (fun q : α × γ => pXZ q.1 q.2) -
      ent (fun q : α × β × γ => p q.1 q.2.1 q.2.2) - ent pX
  rw [hsum]
  have hterm : ∀ x y z, p x y z * (1 - pXY x y * pXZ x z / (p x y z * pX x)) ≤
      p x y z * (-Real.log (pXY x y * pXZ x z / (p x y z * pX x))) := by
    intro x y z
    by_cases hpz : p x y z = 0
    · simp [hpz]
    · have hpz_pos : 0 < p x y z := lt_of_le_of_ne (hp0 x y z) (Ne.symm hpz)
      have hpXY_pos : 0 < pXY x y :=
        lt_of_lt_of_le hpz_pos (Finset.single_le_sum (fun z' _ => hp0 x y z') (Finset.mem_univ z))
      have hpXZ_pos : 0 < pXZ x z :=
        lt_of_lt_of_le hpz_pos (Finset.single_le_sum (fun y' _ => hp0 x y' z) (Finset.mem_univ y))
      have hpX_pos : 0 < pX x :=
        lt_of_lt_of_le hpXY_pos (Finset.single_le_sum (fun y' _ =>
          Finset.sum_nonneg fun z' _ => hp0 x y' z') (Finset.mem_univ y))
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hpXY_pos hpXZ_pos) (mul_pos hpz_pos hpX_pos))
      nlinarith
  have hlow : ∑ x, ∑ y, ∑ z, p x y z * (1 - pXY x y * pXZ x z / (p x y z * pX x)) ≥ 0 := by
    have hsplit : ∀ x, ∑ y, ∑ z, p x y z * (1 - pXY x y * pXZ x z / (p x y z * pX x)) =
        pX x - ∑ y, ∑ z, p x y z * (pXY x y * pXZ x z / (p x y z * pX x)) := by
      intro x
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; rfl
    have hbound : ∀ x, ∑ y, ∑ z, p x y z * (pXY x y * pXZ x z / (p x y z * pX x)) ≤ pX x := by
      intro x
      by_cases hpx : pX x = 0
      · have hall0 : ∀ y z, p x y z = 0 := fun y z => by
          have hy0 : pXY x y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ =>
            Finset.sum_nonneg fun z' _ => hp0 x y' z').mp hpx y (Finset.mem_univ y)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => hp0 x y z').mp hy0 z (Finset.mem_univ z)
        simp [hall0, hpx]
      · have hpx_pos : 0 < pX x := lt_of_le_of_ne
          (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => hp0 x y z) (Ne.symm hpx)
        calc ∑ y, ∑ z, p x y z * (pXY x y * pXZ x z / (p x y z * pX x))
            ≤ ∑ y, ∑ z, pXY x y * pXZ x z / pX x := by
              refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
              by_cases hpz : p x y z = 0
              · rw [hpz, zero_mul]
                exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun z' _ => hp0 x y z')
                  (Finset.sum_nonneg fun y' _ => hp0 x y' z)) hpx_pos.le
              · have heq : p x y z * (pXY x y * pXZ x z / (p x y z * pX x)) =
                    pXY x y * pXZ x z / pX x := by field_simp [hpz, hpx]
                exact heq.le
          _ = (∑ y, pXY x y) * (∑ z, pXZ x z) / pX x := by
              simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = pX x := by
              have h1' : ∑ y, pXY x y = pX x := rfl
              have h2' : ∑ z, pXZ x z = pX x := Finset.sum_comm
              rw [h1', h2']; field_simp [hpx]
    refine Finset.sum_nonneg fun x _ => by rw [hsplit x]; linarith [hbound x]
  exact hlow.trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun z _ => hterm x y z)

lemma ent_Plaw_res_eq_log (s : ℕ → Bool) (L Q : ℕ) [NeZero Q] :
    ent (fun r : ZMod Q => ∑ w : Fin L → Bool, Plaw s L Q w r) = Real.log Q := by
  simp_rw [Plaw_marg_res]
  have := ent_uniform (α := ZMod Q)
  rwa [ZMod.card] at this

lemma MI_Plaw_le_entCond_sub (s : ℕ → Bool) (L Q p : ℕ) [NeZero Q] [NeZero p]
    (hcop : Nat.Coprime Q p) :
    MI (Plaw s L p) ≤ entCond (Plaw s L Q) - entCond (Plaw s L (Q * p)) := by
  let crt := ZMod.chineseRemainder hcop
  let q3 : (Fin L → Bool) → ZMod Q → ZMod p → ℝ :=
    fun w rQ rp => Plaw s L (Q * p) w (crt.symm (rQ, rp))
  have hq3_nonneg : ∀ w rQ rp, 0 ≤ q3 w rQ rp := fun w rQ rp => Plaw_nonneg _ _ _ _ _
  have hq3_sum : ∑ w, ∑ rQ, ∑ rp, q3 w rQ rp = 1 := by
    have : ∀ w, ∑ rQ : ZMod Q, ∑ rp : ZMod p, q3 w rQ rp =
        ∑ r : ZMod (Q * p), Plaw s L (Q * p) w r := fun w => by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_equiv crt.symm.toEquiv (fun _ => by simp) (fun _ _ => rfl)
    simp_rw [this]
    exact Plaw_sum_eq_one s L (Q * p)
  have hcrt_fst : ∀ r : ZMod (Q * p),
      ZMod.castHom (dvd_mul_right Q p) (ZMod Q) r = (crt r).1 := fun r => by
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast]; simp
  have hcrt_snd : ∀ r : ZMod (Q * p),
      ZMod.castHom (dvd_mul_left p Q) (ZMod p) r = (crt r).2 := fun r => by
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast]; simp
  have hq3_Q : ∀ w rQ, ∑ rp : ZMod p, q3 w rQ rp = Plaw s L Q w rQ := by
    intro w rQ
    rw [← Plaw_cast s L (dvd_mul_right Q p) w rQ]
    rw [← Finset.sum_equiv crt.symm.toEquiv (s := Finset.univ) (t := Finset.univ)
      (f := fun z => if ZMod.castHom (dvd_mul_right Q p) (ZMod Q) (crt.symm z) = rQ
        then Plaw s L (Q * p) w (crt.symm z) else 0)
      (g := fun r => if ZMod.castHom (dvd_mul_right Q p) (ZMod Q) r = rQ
        then Plaw s L (Q * p) w r else 0) (fun _ => by simp) (fun _ _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single rQ]
    · refine Finset.sum_congr rfl fun rp _ => ?_
      have heq : ZMod.castHom (dvd_mul_right Q p) (ZMod Q) (crt.symm (rQ, rp)) = rQ := by
        rw [hcrt_fst, crt.apply_symm_apply]
      simp [heq, q3]
    · intro rQ' _ hrQ'
      refine Finset.sum_eq_zero fun rp _ => ?_
      have heq : ZMod.castHom (dvd_mul_right Q p) (ZMod Q) (crt.symm (rQ', rp)) = rQ' := by
        rw [hcrt_fst, crt.apply_symm_apply]
      simp [heq, hrQ']
    · simp
  have hq3_p : ∀ w rp, ∑ rQ : ZMod Q, q3 w rQ rp = Plaw s L p w rp := by
    intro w rp
    rw [← Plaw_cast s L (dvd_mul_left p Q) w rp]
    rw [← Finset.sum_equiv crt.symm.toEquiv (s := Finset.univ) (t := Finset.univ)
      (f := fun z => if ZMod.castHom (dvd_mul_left p Q) (ZMod p) (crt.symm z) = rp
        then Plaw s L (Q * p) w (crt.symm z) else 0)
      (g := fun r => if ZMod.castHom (dvd_mul_left p Q) (ZMod p) r = rp
        then Plaw s L (Q * p) w r else 0) (fun _ => by simp) (fun _ _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single rp]
    · refine Finset.sum_congr rfl fun rQ _ => ?_
      have heq : ZMod.castHom (dvd_mul_left p Q) (ZMod p) (crt.symm (rQ, rp)) = rp := by
        rw [hcrt_snd, crt.apply_symm_apply]
      simp [heq, q3]
    · intro rp' _ hrp'
      refine Finset.sum_eq_zero fun rQ _ => ?_
      have heq : ZMod.castHom (dvd_mul_left p Q) (ZMod p) (crt.symm (rQ, rp')) = rp' := by
        rw [hcrt_snd, crt.apply_symm_apply]
      simp [heq, hrp']
    · simp
  have hq3_W : ∀ w, ∑ rQ : ZMod Q, ∑ rp : ZMod p, q3 w rQ rp = ∑ rp : ZMod p, Plaw s L p w rp :=
    fun w => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun rp _ => hq3_p w rp
  have hent_eq : ent (fun z : (Fin L → Bool) × ZMod (Q * p) => Plaw s L (Q * p) z.1 z.2) =
      ent (fun z : (Fin L → Bool) × ZMod Q × ZMod p => q3 z.1 z.2.1 z.2.2) := by
    let e : ((Fin L → Bool) × ZMod Q × ZMod p) ≃ ((Fin L → Bool) × ZMod (Q * p)) :=
      Equiv.prodCongr (Equiv.refl _) crt.symm.toEquiv
    exact (ent_equiv e (fun z : (Fin L → Bool) × ZMod (Q * p) => Plaw s L (Q * p) z.1 z.2)).symm
  have hlog : Real.log ((Q * p : ℕ) : ℝ) = Real.log Q + Real.log p := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne Q))
      (Nat.cast_ne_zero.mpr (NeZero.ne p))]
  have hcmi := cmi_nonneg q3 hq3_nonneg hq3_sum
  have he1 : ent (fun q : (Fin L → Bool) × ZMod Q => ∑ rp, q3 q.1 q.2 rp) =
      ent (fun q : (Fin L → Bool) × ZMod Q => Plaw s L Q q.1 q.2) :=
    congrArg ent (funext fun q => hq3_Q q.1 q.2)
  have he2 : ent (fun q : (Fin L → Bool) × ZMod p => ∑ rQ, q3 q.1 rQ q.2) =
      ent (fun q : (Fin L → Bool) × ZMod p => Plaw s L p q.1 q.2) :=
    congrArg ent (funext fun q => hq3_p q.1 q.2)
  have heW : ent (fun w : Fin L → Bool => ∑ rQ, ∑ rp, q3 w rQ rp) =
      ent (fun w : Fin L → Bool => ∑ rp : ZMod p, Plaw s L p w rp) :=
    congrArg ent (funext hq3_W)
  rw [he1, he2, heW] at hcmi
  unfold MI entCond
  rw [ent_Plaw_res_eq_log s L p, ent_Plaw_res_eq_log s L Q, ent_Plaw_res_eq_log s L (Q * p),
    hent_eq, hlog]
  linarith

lemma entCond_Plaw_mono_Q (s : ℕ → Bool) (L Q p : ℕ) [NeZero Q] [NeZero p]
    (hcop : Nat.Coprime Q p) :
    entCond (Plaw s L (Q * p)) ≤ entCond (Plaw s L Q) := by
  have hmi : 0 ≤ MI (Plaw s L p) := by
    rw [MI_eq_KL _ (Plaw_nonneg s L p)]
    refine KL_nonneg _ _ (fun z => Plaw_nonneg _ _ _ _ _) ?_
      (fun z => mul_nonneg (Finset.sum_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _)) ?_ ?_
    · rw [Fintype.sum_prod_type]; exact Plaw_sum_eq_one s L p
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hy1 : ∑ y : ZMod p, ∑ x : Fin L → Bool, Plaw s L p x y = 1 := by
        rw [Finset.sum_comm]; exact Plaw_sum_eq_one s L p
      simp_rw [hy1, mul_one]; exact Plaw_sum_eq_one s L p
    · intro z hz
      rcases mul_eq_zero.mp hz with hx | hy
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _).mp hx z.2 (Finset.mem_univ _)
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _).mp hy z.1 (Finset.mem_univ _)
  linarith [MI_Plaw_le_entCond_sub s L Q p hcop]

lemma entCond_Plaw_double (s : ℕ → Bool) (L Q : ℕ) [NeZero Q] :
    entCond (Plaw s (2 * L) Q) ≤ 2 * entCond (Plaw s L Q) := by
  let e : ((Fin L → Bool) × (Fin L → Bool)) ≃ (Fin (2 * L) → Bool) :=
    { toFun := fun ⟨w₁, w₂⟩ j => if h : j.val < L then w₁ ⟨j.val, h⟩ else w₂ ⟨j.val - L, by have := j.isLt; omega⟩
      invFun := fun w => (fun j => w ⟨j.val, by have := j.isLt; omega⟩, fun j => w ⟨L + j.val, by have := j.isLt; omega⟩)
      left_inv := fun ⟨w₁, w₂⟩ => by
        ext j
        · simp [j.isLt]
        · simp [show ¬ L + j.val < L by omega]
      right_inv := fun w => by
        funext j; dsimp
        split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega) }
  let q3 : ZMod Q → (Fin L → Bool) → (Fin L → Bool) → ℝ :=
    fun r w₁ w₂ => Plaw s (2 * L) Q (e (w₁, w₂)) r
  have hq3_nonneg : ∀ r w₁ w₂, 0 ≤ q3 r w₁ w₂ := fun _ _ _ => Plaw_nonneg _ _ _ _ _
  have hq3_sum : ∑ r, ∑ w₁, ∑ w₂, q3 r w₁ w₂ = 1 := by
    rw [Finset.sum_comm]
    have h1 : ∀ w₁ : Fin L → Bool, ∑ r : ZMod Q, ∑ w₂ : Fin L → Bool, q3 r w₁ w₂ =
        ∑ w₂ : Fin L → Bool, ∑ r : ZMod Q, q3 r w₁ w₂ := fun _ => Finset.sum_comm
    simp_rw [h1]
    rw [← Fintype.sum_prod_type']
    calc ∑ z : (Fin L → Bool) × (Fin L → Bool), ∑ r : ZMod Q, Plaw s (2 * L) Q (e z) r
        = ∑ w : Fin (2 * L) → Bool, ∑ r : ZMod Q, Plaw s (2 * L) Q w r :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 1 := Plaw_sum_eq_one s (2 * L) Q
  have hq3_1 : ∀ r w₁, ∑ w₂ : Fin L → Bool, q3 r w₁ w₂ = Plaw s L Q w₁ r := by
    intro r w₁
    rw [← Plaw_extend s (show L ≤ 2 * L by omega) Q w₁ r]
    symm
    rw [← Fintype.sum_equiv e
      (fun z => if (∀ j : Fin L, (e z) ⟨j.val, by have := j.isLt; omega⟩ = w₁ j)
        then Plaw s (2 * L) Q (e z) r else 0)
      (fun w => if (∀ j : Fin L, w ⟨j.val, by have := j.isLt; omega⟩ = w₁ j)
        then Plaw s (2 * L) Q w r else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w₁]
    · refine Finset.sum_congr rfl fun w₂ _ => ?_
      have hc : ∀ j : Fin L, e (w₁, w₂) ⟨j.val, by have := j.isLt; omega⟩ = w₁ j := fun j => by
        dsimp [e]; exact dif_pos j.isLt
      simp [hc, q3]
    · intro w₁' _ hw₁'
      refine Finset.sum_eq_zero fun w₂ _ => if_neg fun hc => hw₁' (funext fun j => by
        have := hc j; dsimp [e] at this; rwa [dif_pos j.isLt] at this)
    · simp
  have hq3_2 : ∀ r w₂, ∑ w₁ : Fin L → Bool, q3 r w₁ w₂ = Plaw s L Q w₂ (r + L) := by
    intro r w₂
    have heq_sum := Plaw_shift_add s L L Q w₂ r
    have hL2 : L + L = 2 * L := by omega
    let e2 : (Fin (2 * L) → Bool) ≃ (Fin (L + L) → Bool) :=
      { toFun := fun w j => w ⟨j.val, by have := j.isLt; omega⟩
        invFun := fun w j => w ⟨j.val, by have := j.isLt; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hmatch : ∑ w : Fin (2 * L) → Bool,
          (if (∀ j : Fin L, w ⟨L + j.val, by have := j.isLt; omega⟩ = w₂ j) then Plaw s (2 * L) Q w r else 0) =
        Plaw s L Q w₂ (r + L) := by
      rw [← heq_sum]
      refine Fintype.sum_equiv e2 _ _ fun w => ?_
      have hP : Plaw s (2 * L) Q w r = Plaw s (L + L) Q (e2 w) r := by
        unfold Plaw limU; congr 1; funext M; unfold lawFin
        congr 1; funext D; congr 1; funext n; congr 1; apply propext
        refine and_congr_left fun _ => ⟨fun h j => h ⟨j.val, by have := j.isLt; omega⟩,
          fun h j => h ⟨j.val, by have := j.isLt; omega⟩⟩
      simp [e2, hP]
    rw [← hmatch]
    symm
    rw [← Fintype.sum_equiv e
      (fun z => if (∀ j : Fin L, (e z) ⟨L + j.val, by have := j.isLt; omega⟩ = w₂ j)
        then Plaw s (2 * L) Q (e z) r else 0)
      (fun w => if (∀ j : Fin L, w ⟨L + j.val, by have := j.isLt; omega⟩ = w₂ j)
        then Plaw s (2 * L) Q w r else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single w₂]
    · refine Finset.sum_congr rfl fun w₁ _ => ?_
      have hc : ∀ j : Fin L, e (w₁, w₂) ⟨L + j.val, by have := j.isLt; omega⟩ = w₂ j := fun j => by
        dsimp [e]; rw [dif_neg (by omega)]; congr 1
        apply Fin.ext; change L + j.val - L = j.val; omega
      simp [hc, q3]
    · intro w₂' _ hw₂'
      refine Finset.sum_eq_zero fun w₁ _ => if_neg fun hc => hw₂' (funext fun j => by
        have := hc j; dsimp [e] at this; rw [dif_neg (by omega)] at this
        simpa [show L + j.val - L = j.val by omega] using this)
    · simp
  have hq3_R : ∀ r : ZMod Q, ∑ w₁, ∑ w₂, q3 r w₁ w₂ = (Q : ℝ)⁻¹ := fun r => by
    simp_rw [hq3_1]; exact Plaw_marg_res s L Q r
  have hent_2L : ent (fun z : ZMod Q × (Fin L → Bool) × (Fin L → Bool) => q3 z.1 z.2.1 z.2.2) =
      ent (fun z : (Fin (2 * L) → Bool) × ZMod Q => Plaw s (2 * L) Q z.1 z.2) := by
    let eb : (ZMod Q × (Fin L → Bool) × (Fin L → Bool)) ≃ ((Fin (2 * L) → Bool) × ZMod Q) :=
      (Equiv.prodComm _ _).trans (Equiv.prodCongr e (Equiv.refl _))
    exact ent_equiv eb (fun z : (Fin (2 * L) → Bool) × ZMod Q => Plaw s (2 * L) Q z.1 z.2)
  have hent_2 : ent (fun q : ZMod Q × (Fin L → Bool) => Plaw s L Q q.2 (q.1 + L)) =
      ent (fun q : (Fin L → Bool) × ZMod Q => Plaw s L Q q.1 q.2) := by
    let es : (ZMod Q × (Fin L → Bool)) ≃ ((Fin L → Bool) × ZMod Q) :=
      (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (L : ZMod Q)))
    exact ent_equiv es (fun q : (Fin L → Bool) × ZMod Q => Plaw s L Q q.1 q.2)
  have hent_1 : ent (fun q : ZMod Q × (Fin L → Bool) => Plaw s L Q q.2 q.1) =
      ent (fun q : (Fin L → Bool) × ZMod Q => Plaw s L Q q.1 q.2) :=
    ent_equiv (Equiv.prodComm _ _) (fun q : (Fin L → Bool) × ZMod Q => Plaw s L Q q.1 q.2)
  have hent_R : ent (fun _ : ZMod Q => (Q : ℝ)⁻¹) = Real.log Q := by
    have := ent_uniform (α := ZMod Q)
    rwa [ZMod.card] at this
  have hcmi := cmi_nonneg q3 hq3_nonneg hq3_sum
  have he1 : ent (fun q : ZMod Q × (Fin L → Bool) => ∑ w₂, q3 q.1 q.2 w₂) =
      ent (fun q : ZMod Q × (Fin L → Bool) => Plaw s L Q q.2 q.1) :=
    congrArg ent (funext fun q => hq3_1 q.1 q.2)
  have he2 : ent (fun q : ZMod Q × (Fin L → Bool) => ∑ w₁, q3 q.1 w₁ q.2) =
      ent (fun q : ZMod Q × (Fin L → Bool) => Plaw s L Q q.2 (q.1 + L)) :=
    congrArg ent (funext fun q => hq3_2 q.1 q.2)
  have heR : ent (fun r : ZMod Q => ∑ w₁, ∑ w₂, q3 r w₁ w₂) =
      ent (fun _ : ZMod Q => (Q : ℝ)⁻¹) :=
    congrArg ent (funext hq3_R)
  rw [he1, he2, heR, hent_2L, hent_1, hent_2, hent_R] at hcmi
  unfold entCond
  rw [ent_Plaw_res_eq_log s (2 * L) Q, ent_Plaw_res_eq_log s L Q]
  linarith

lemma entCond_Plaw_nonneg (s : ℕ → Bool) (L Q : ℕ) [NeZero Q] :
    0 ≤ entCond (Plaw s L Q) :=
  entCond_nonneg _ (Plaw_nonneg s L Q) (Plaw_sum_eq_one s L Q)

lemma entCond_Plaw_le (s : ℕ → Bool) (L Q : ℕ) [NeZero Q] :
    entCond (Plaw s L Q) ≤ (L : ℝ) * Real.log 2 := by
  calc entCond (Plaw s L Q)
      ≤ ent (fun w : Fin L → Bool => ∑ r : ZMod Q, Plaw s L Q w r) :=
        entCond_le_ent_fst _ (Plaw_nonneg s L Q) (Plaw_sum_eq_one s L Q)
    _ ≤ Real.log (Fintype.card (Fin L → Bool)) :=
        ent_le_log_card _ (fun _ => Finset.sum_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _)
          (Plaw_sum_eq_one s L Q)
    _ = (L : ℝ) * Real.log 2 := by
        simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Real.log_pow]

lemma prime_pair_MI_bound (s : ℕ → Bool) {h p L : ℕ} [NeZero p]
    (hL : p * (h + 1) ≤ L) :
    (corr s h - corr s (p * h)) ^ 2 ≤ 2 * MI (Plaw s L p) := by
  let Pj : ((Fin L → Bool) × ZMod p) → ℝ := fun z => Plaw s L p z.1 z.2
  let Qj : ((Fin L → Bool) × ZMod p) → ℝ :=
    fun z => (∑ r : ZMod p, Plaw s L p z.1 r) * (∑ w : Fin L → Bool, Plaw s L p w z.2)
  let F : ((Fin L → Bool) × ZMod p) → ℝ := fun z =>
    bval (z.1 ⟨(-z.2).val, lt_of_lt_of_le (-z.2).val_lt (by
        calc p ≤ p * (h + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos h)
          _ ≤ L := hL)⟩) *
    bval (z.1 ⟨(-z.2).val + p * h, by have := (-z.2).val_lt; nlinarith⟩)
  have hEP : ∑ z, Pj z * F z = corr s h := by
    rw [Fintype.sum_prod_type]
    have := Plaw_expect_pair_scaled s p h hL
    simpa [Pj, F, corr] using this
  have hEQ : ∑ z, Qj z * F z = corr s (p * h) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ r : ZMod p, ∑ w : Fin L → Bool, Qj (w, r) * F (w, r) =
        (p : ℝ)⁻¹ * corr s (p * h) := by
      intro r
      have hW : ∀ w : Fin L → Bool, ∑ r' : ZMod p, Plaw s L p w r' = Plaw s L 1 w 0 :=
        fun w => by
          have := Plaw_cast s L (one_dvd p) w 0
          simpa [show ∀ r' : ZMod p, ZMod.castHom (one_dvd p) (ZMod 1) r' = 0 from
            fun _ => Subsingleton.elim _ _] using this
      simp_rw [Qj, hW, Plaw_marg_res]
      have hpull : ∑ w : Fin L → Bool, Plaw s L 1 w 0 * (p : ℝ)⁻¹ * F (w, r) =
          (p : ℝ)⁻¹ * ∑ w : Fin L → Bool, Plaw s L 1 w 0 * F (w, r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]
      congr 1
      have hp := Plaw_expect_pair s
        (⟨(-r).val, lt_of_lt_of_le (-r).val_lt (by
          calc p ≤ p * (h + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos h)
            _ ≤ L := hL)⟩ : Fin L)
        (⟨(-r).val + p * h, by have := (-r).val_lt; nlinarith⟩ : Fin L)
      rw [hp]
      have : (((-r).val : ℤ) - ((-r).val + p * h : ℕ)) = -((p * h : ℕ) : ℤ) := by push_cast; ring
      rw [this, corr_neg]
      simp [corr]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)), one_mul]
  have hkl := expect_diff_sq_le_two_KL Pj Qj F
    (fun z => Plaw_nonneg _ _ _ _ _)
    (by dsimp only [Pj]; rw [Fintype.sum_prod_type]; exact Plaw_sum_eq_one s L p)
    (fun z => mul_nonneg (Finset.sum_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _))
    (by dsimp only [Qj]; rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        have hy1 : ∑ y : ZMod p, ∑ x : Fin L → Bool, Plaw s L p x y = 1 := by
          rw [Finset.sum_comm]; exact Plaw_sum_eq_one s L p
        simp_rw [hy1, mul_one]; exact Plaw_sum_eq_one s L p)
    (fun z hz => by
      rcases mul_eq_zero.mp hz with hx | hy
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _).mp hx z.2 (Finset.mem_univ _)
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Plaw_nonneg _ _ _ _ _).mp hy z.1 (Finset.mem_univ _))
    (fun z => (abs_bval_mul _ _).le)
  rw [hEP, hEQ] at hkl
  rwa [MI_eq_KL _ (Plaw_nonneg s L p)]

noncomputable def entCondN (s : ℕ → Bool) (L Q : ℕ) : ℝ :=
  if h : Q = 0 then 0 else haveI : NeZero Q := ⟨h⟩; entCond (Plaw s L Q)

noncomputable def MIN (s : ℕ → Bool) (L p : ℕ) : ℝ :=
  if h : p = 0 then 0 else haveI : NeZero p := ⟨h⟩; MI (Plaw s L p)

lemma entCondN_of_neZero (s : ℕ → Bool) (L Q : ℕ) [NeZero Q] :
    entCondN s L Q = entCond (Plaw s L Q) := by
  simp [entCondN, NeZero.ne Q]

lemma MIN_of_neZero (s : ℕ → Bool) (L p : ℕ) [NeZero p] :
    MIN s L p = MI (Plaw s L p) := by
  simp [MIN, NeZero.ne p]

noncomputable def primeProdLT (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range n).filter Nat.Prime, p

lemma primeProdLT_pos (n : ℕ) : 0 < primeProdLT n :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

lemma primeProdLT_neZero (n : ℕ) : NeZero (primeProdLT n) :=
  ⟨(primeProdLT_pos n).ne'⟩

lemma lemma3_prime_corr (s : ℕ → Bool) {h : ℕ} (hh : 1 ≤ h) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (corr s (p * h) - corr s h) ^ 2 / (p : ℝ) ≤ 4 * (h + 1 : ℝ) * Real.log 2 := by
  let K := S.sup id + 1
  have hS_lt : ∀ p ∈ S, p < 2 ^ K := fun p hp => by
    have h1 : p ≤ S.sup id := Finset.le_sup (f := id) hp
    have h2 : S.sup id + 1 < 2 ^ (S.sup id + 1) := Nat.lt_two_pow_self
    change p < 2 ^ (S.sup id + 1); omega
  let Lfn : ℕ → ℕ := fun k => (h + 1) * 2 ^ (k + 1)
  let Qfn : ℕ → ℕ := fun k => primeProdLT (2 ^ k)
  let bfn : ℕ → ℝ := fun k => entCondN s (Lfn k) (Qfn k) / (Lfn k : ℝ)
  have hblock : ∀ k : ℕ,
      ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        (corr s (p * h) - corr s h) ^ 2 / (p : ℝ) ≤
      4 * (h + 1 : ℝ) * (bfn k - bfn (k + 1)) := by
    intro k
    let Bk := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
    have hstep_sum : ∀ (T : Finset ℕ) (Q₀ : ℕ), 0 < Q₀ →
        (∀ p ∈ T, p.Prime ∧ Nat.Coprime Q₀ p) →
        (∀ p ∈ T, p * (h + 1) ≤ Lfn k) →
        ∑ p ∈ T, MIN s (Lfn k) p ≤
          entCondN s (Lfn k) Q₀ - entCondN s (Lfn k) (Q₀ * ∏ p ∈ T, p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro Q₀ _ _ _; simp
      | @insert p T hp ih =>
        intro Q₀ hQ₀ hT hTle
        have hp_pr : p.Prime := (hT p (Finset.mem_insert_self p T)).1
        have hp_cop : Nat.Coprime Q₀ p := (hT p (Finset.mem_insert_self p T)).2
        haveI : NeZero Q₀ := ⟨hQ₀.ne'⟩
        haveI : NeZero p := ⟨hp_pr.ne_zero⟩
        haveI : NeZero (Q₀ * p) := ⟨Nat.mul_ne_zero hQ₀.ne' hp_pr.ne_zero⟩
        have hT' : ∀ q ∈ T, q.Prime ∧ Nat.Coprime (Q₀ * p) q := by
          intro q hq
          have ⟨hq_pr, hq_cop⟩ := hT q (Finset.mem_insert_of_mem hq)
          exact ⟨hq_pr, Nat.Coprime.mul_left hq_cop
            ((Nat.coprime_primes hp_pr hq_pr).mpr fun heq => hp (heq ▸ hq))⟩
        have hstep1 : MIN s (Lfn k) p ≤ entCondN s (Lfn k) Q₀ - entCondN s (Lfn k) (Q₀ * p) := by
          rw [MIN_of_neZero, entCondN_of_neZero, entCondN_of_neZero]
          exact MI_Plaw_le_entCond_sub s (Lfn k) Q₀ p hp_cop
        have hstep2 := ih (Q₀ * p) (Nat.mul_pos hQ₀ hp_pr.pos) hT'
          (fun q hq => hTle q (Finset.mem_insert_of_mem hq))
        rw [Finset.sum_insert hp, Finset.prod_insert hp,
          show Q₀ * (p * ∏ q ∈ T, q) = (Q₀ * p) * ∏ q ∈ T, q by ring]
        linarith
    haveI : NeZero (Qfn k) := primeProdLT_neZero (2 ^ k)
    haveI : NeZero (Qfn (k + 1)) := primeProdLT_neZero (2 ^ (k + 1))
    have hQeq : Qfn (k + 1) = Qfn k * ∏ p ∈ Bk, p := by
      dsimp [Qfn, primeProdLT, Bk]
      have hdisj : Disjoint ((Finset.range (2 ^ k)).filter Nat.Prime)
          ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
        omega
      rw [← Finset.prod_union hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      constructor
      · intro ⟨hx, hp⟩; by_cases hlt : x < 2 ^ k
        · exact Or.inl ⟨hlt, hp⟩
        · exact Or.inr ⟨⟨by omega, hx⟩, hp⟩
      · rintro (⟨hlt, hp⟩ | ⟨⟨_, hx⟩, hp⟩)
        · exact ⟨lt_of_lt_of_le hlt hle, hp⟩
        · exact ⟨hx, hp⟩
    have hcop_Bk : ∀ p ∈ Bk, p.Prime ∧ Nat.Coprime (Qfn k) p := by
      intro p hp
      obtain ⟨hIco, hp_pr⟩ := Finset.mem_filter.mp hp
      refine ⟨hp_pr, ?_⟩
      dsimp [Qfn, primeProdLT]
      refine Nat.Coprime.prod_left fun q hq => ?_
      obtain ⟨hq_lt, hq_pr⟩ := Finset.mem_filter.mp hq
      exact (Nat.coprime_primes hq_pr hp_pr).mpr fun heq => by
        have := Finset.mem_range.mp hq_lt
        have := (Finset.mem_Ico.mp hIco).1
        omega
    have hL_Bk : ∀ p ∈ Bk, p * (h + 1) ≤ Lfn k := fun p hp => by
      have hp_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
      dsimp [Lfn]; nlinarith
    have hMI_sum : ∑ p ∈ Bk, MIN s (Lfn k) p ≤
        entCondN s (Lfn k) (Qfn k) - entCondN s (Lfn k) (Qfn (k + 1)) := by
      have := hstep_sum Bk (Qfn k) (primeProdLT_pos (2 ^ k)) hcop_Bk hL_Bk
      rwa [← hQeq] at this
    have hdbl : entCondN s (Lfn (k + 1)) (Qfn (k + 1)) ≤
        2 * entCondN s (Lfn k) (Qfn (k + 1)) := by
      rw [entCondN_of_neZero, entCondN_of_neZero]
      have heq : Lfn (k + 1) = 2 * Lfn k := by dsimp [Lfn]; rw [pow_succ]; ring
      have h := entCond_Plaw_double s (Lfn k) (Qfn (k + 1))
      convert h using 1
      have : ∀ {a b : ℕ}, a = b → entCond (Plaw s a (Qfn (k + 1))) = entCond (Plaw s b (Qfn (k + 1))) := by
        intro a b hab; subst hab; rfl
      exact this heq
    have hLk_pos : (0 : ℝ) < (Lfn k : ℝ) := by dsimp [Lfn]; positivity
    have hMI_bound : ∑ p ∈ Bk, MIN s (Lfn k) p ≤ (Lfn k : ℝ) * (bfn k - bfn (k + 1)) := by
      have hb_diff : (Lfn k : ℝ) * (bfn k - bfn (k + 1)) =
          entCondN s (Lfn k) (Qfn k) - entCondN s (Lfn (k + 1)) (Qfn (k + 1)) / 2 := by
        dsimp [bfn]
        have heq : (Lfn (k + 1) : ℝ) = 2 * (Lfn k : ℝ) := by
          have : Lfn (k + 1) = 2 * Lfn k := by dsimp [Lfn]; rw [pow_succ]; ring
          exact_mod_cast this
        rw [heq]; field_simp [hLk_pos.ne']
      rw [hb_diff]; linarith
    calc ∑ p ∈ Bk, (corr s (p * h) - corr s h) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ Bk, (2 * MIN s (Lfn k) p) / ((2 ^ k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2
          haveI : NeZero p := ⟨hp_pr.ne_zero⟩
          have h2k_le : (2 ^ k : ℕ) ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          have hpair : (corr s h - corr s (p * h)) ^ 2 ≤ 2 * MIN s (Lfn k) p := by
            rw [MIN_of_neZero]; exact prime_pair_MI_bound s (p := p) (hL_Bk p hp)
          rw [show (corr s (p * h) - corr s h) ^ 2 = (corr s h - corr s (p * h)) ^ 2 by ring]
          have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
          have hp_ge : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2k_le
          calc (corr s h - corr s (p * h)) ^ 2 / (p : ℝ)
              ≤ (corr s h - corr s (p * h)) ^ 2 / ((2 ^ k : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (sq_nonneg _) h2k_pos hp_ge
            _ ≤ (2 * MIN s (Lfn k) p) / ((2 ^ k : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hpair h2k_pos.le
      _ = (2 / ((2 ^ k : ℕ) : ℝ)) * ∑ p ∈ Bk, MIN s (Lfn k) p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 / ((2 ^ k : ℕ) : ℝ)) * ((Lfn k : ℝ) * (bfn k - bfn (k + 1))) :=
          mul_le_mul_of_nonneg_left hMI_bound (by positivity)
      _ = 4 * (h + 1 : ℝ) * (bfn k - bfn (k + 1)) := by
          dsimp [Lfn]; push_cast [pow_succ]
          have : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp; ring
  have hS_sub : S ⊆ (Finset.range K).biUnion
      (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    have hp_pr := hS p hp
    have hp_lt := hS_lt p hp
    have hp_pos : 1 ≤ p := hp_pr.one_lt.le
    let k := Nat.log 2 p
    have hk_le : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hk_K : k < K := by
      by_contra hc; push Not at hc
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hc
      omega
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_K,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk_le, hk_lt⟩, hp_pr⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have ⟨ha1, ha2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hxa).1
    have ⟨hb1, hb2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hxb).1
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hlt)
      omega
    · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hgt)
      omega
  have htel : ∑ k ∈ Finset.range K, (bfn k - bfn (k + 1)) = bfn 0 - bfn K := by
    clear hS_sub hblock hS_lt
    induction K with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hb0 : bfn 0 ≤ Real.log 2 := by
    haveI : NeZero (Qfn 0) := primeProdLT_neZero 1
    have hL0 : (0 : ℝ) < (Lfn 0 : ℝ) := by dsimp [Lfn]; positivity
    dsimp [bfn]
    rw [entCondN_of_neZero, div_le_iff₀ hL0, mul_comm]
    exact entCond_Plaw_le s (Lfn 0) (Qfn 0)
  have hbK : 0 ≤ bfn K := by
    haveI : NeZero (Qfn K) := primeProdLT_neZero (2 ^ K)
    dsimp [bfn]
    rw [entCondN_of_neZero]
    exact div_nonneg (entCond_Plaw_nonneg s (Lfn K) (Qfn K)) (by dsimp [Lfn]; positivity)
  calc ∑ p ∈ S, (corr s (p * h) - corr s h) ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ (Finset.range K).biUnion
          (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime),
          (corr s (p * h) - corr s h) ^ 2 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
    _ = ∑ k ∈ Finset.range K, ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          (corr s (p * h) - corr s h) ^ 2 / (p : ℝ) := Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range K, 4 * (h + 1 : ℝ) * (bfn k - bfn (k + 1)) :=
        Finset.sum_le_sum fun k _ => hblock k
    _ = 4 * (h + 1 : ℝ) * (bfn 0 - bfn K) := by rw [← Finset.mul_sum, htel]
    _ ≤ 4 * (h + 1 : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma prime_corr_exc_sum (s : ℕ → Bool) {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ε < |corr s (p * h) - corr s h|) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 4 * (h + 1 : ℝ) * Real.log 2 / ε ^ 2 := by
  have h1 := lemma3_prime_corr s hh S (fun p hp => (hS p hp).1)
  have h2 : ε ^ 2 * ∑ p ∈ S, (p : ℝ)⁻¹ ≤ ∑ p ∈ S, (corr s (p * h) - corr s h) ^ 2 / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hsq : ε ^ 2 ≤ (corr s (p * h) - corr s h) ^ 2 := by
      rw [← sq_abs (corr s (p * h) - corr s h)]
      exact pow_le_pow_left₀ hε.le (hS p hp).2.le 2
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  rw [le_div_iff₀ (pow_pos hε 2)]
  linarith

/-! ### Part 3: Spectral measure on `AddCircle 1`, atom structure, and Appendix A -/

open MeasureTheory Complex
open scoped Real

abbrev Tcircle : Type := AddCircle (1 : ℝ)

instance instFactPosOne : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

lemma fourier_one_coe (n : ℤ) (x : ℝ) :
    @fourier 1 n (x : Tcircle) = Complex.exp (2 * π * Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]; simp [div_one]

lemma fourier_one_star (n : ℤ) (x : Tcircle) :
    star (@fourier 1 n x) = @fourier 1 (-n) x := by
  exact (fourier_neg (T := 1) (n := n) (x := x)).symm

lemma fourier_one_conj (n : ℤ) (x : Tcircle) :
    starRingEnd ℂ (@fourier 1 n x) = @fourier 1 (-n) x :=
  fourier_one_star n x

lemma fourier_one_norm (n : ℤ) (x : Tcircle) : ‖@fourier 1 n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

lemma fourier_one_nat_smul (n : ℤ) (d : ℕ) (x : Tcircle) :
    @fourier 1 n (d • x) = @fourier 1 ((d : ℤ) * n) x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, fourier_one_coe, fourier_one_coe]
    congr 1; push_cast; ring

lemma fourier_one_sub (n : ℤ) (x y : Tcircle) :
    @fourier 1 n (x - y) = @fourier 1 n x * @fourier 1 (-n) y := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      rw [← QuotientAddGroup.mk_sub, fourier_one_coe, fourier_one_coe, fourier_one_coe,
        ← Complex.exp_add]
      congr 1; push_cast; ring

lemma fourier_one_pow (k : ℕ) (x : Tcircle) :
    @fourier 1 (k : ℤ) x = (@fourier 1 1 x) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]

lemma fourier_one_eq_one_iff (x : Tcircle) : @fourier 1 1 x = 1 ↔ x = 0 := by
  constructor
  · intro h
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [fourier_one_coe, Int.cast_one, mul_one, Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero ?_ Complex.I_ne_zero
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * π).ne'
      have hrc : (r : ℂ) = (k : ℂ) := by
        have h' : (2 * π * Complex.I : ℂ) * (r : ℂ) = (2 * π * Complex.I : ℂ) * (k : ℂ) := by
          linear_combination hk
        exact mul_left_cancel₀ h2piI h'
      have hr : r = (k : ℝ) := by exact_mod_cast hrc
      rw [hr]
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨k, by simp⟩
  · intro h; subst h; exact fourier_eval_zero 1

lemma integral_fourier_haar (n : ℤ) :
    ∫ x : Tcircle, @fourier 1 n x ∂AddCircle.haarAddCircle = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [fourier_zero]
  · simp only [if_neg hn]
    have h := fourierCoeff_eq_intervalIntegral (T := 1) (fun _ => (1 : ℂ)) (-n) 0
    simp only [fourierCoeff, neg_neg, smul_eq_mul, mul_one, zero_add, div_one, one_smul] at h
    rw [h]
    have heq : ∀ x : ℝ, @fourier 1 n x = Complex.exp ((2 * π * Complex.I * (n : ℂ)) * (x : ℂ)) :=
      fun x => by rw [fourier_one_coe]
    simp_rw [heq]
    have hcne : (2 * π * Complex.I * (n : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * π).ne'
    rw [integral_exp_mul_complex hcne]
    have h1 : Complex.exp (2 * π * Complex.I * (n : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, show (2 * π * Complex.I * (n : ℂ)) = (n : ℂ) * (2 * π * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [mul_one] at h1
    simp [h1]

lemma sum_fourier_geom_bound (y : Tcircle) (h : ℕ) :
    ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) y‖ ≤ (h : ℝ) := by
  calc ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) y‖
      ≤ ∑ j ∈ Finset.range h, ‖@fourier 1 (j : ℤ) y‖ := norm_sum_le _ _
    _ = (h : ℝ) := by
        simp only [fourier_one_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

lemma sum_fourier_geom_inv_bound {y : Tcircle} (hy : y ≠ 0) (h : ℕ) :
    ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) y‖ ≤ 2 / ‖@fourier 1 1 y - 1‖ := by
  let z := @fourier 1 1 y
  have hzne : z ≠ 1 := fun heq => hy ((fourier_one_eq_one_iff y).mp heq)
  have hznorm : ‖z‖ = 1 := fourier_one_norm 1 y
  have hpow : ∀ j : ℕ, @fourier 1 (j : ℤ) y = z ^ j := fun j => fourier_one_pow j y
  simp_rw [hpow]
  rw [geom_sum_eq hzne, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z ^ h - 1‖ ≤ ‖z ^ h‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hznorm, one_pow, norm_one]; norm_num

lemma sum_fourier_rat (q : ℕ) (hq : 1 ≤ q) (m : ℤ) :
    ∑ a ∈ Finset.range q, @fourier 1 m (((a : ℝ) / (q : ℝ)) : Tcircle) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  let ζ : ℂ := @fourier 1 m (((1 : ℝ) / (q : ℝ)) : Tcircle)
  have hζ_def : ζ = @fourier 1 m (((1 : ℝ) / (q : ℝ)) : Tcircle) := rfl
  have hpow : ∀ a : ℕ, @fourier 1 m (((a : ℝ) / (q : ℝ)) : Tcircle) = ζ ^ a := fun a => by
    rw [hζ_def, fourier_one_coe, fourier_one_coe, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  have hζq : ζ ^ q = 1 := by
    rw [hζ_def, fourier_one_coe, ← Complex.exp_nat_mul]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [show (q : ℂ) * (2 * π * Complex.I * (m : ℂ) * (1 / (q : ℂ))) =
        (m : ℂ) * (2 * π * Complex.I) by field_simp,
      Complex.exp_int_mul_two_pi_mul_I]
  by_cases hd : (q : ℤ) ∣ m
  · obtain ⟨k, rfl⟩ := hd
    have hζ1 : ζ = 1 := by
      rw [hζ_def, fourier_one_coe]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      rw [show (2 * π * Complex.I * ((q : ℂ) * (k : ℂ)) * (1 / (q : ℂ))) =
          (k : ℂ) * (2 * π * Complex.I) by field_simp,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1, Finset.sum_const]
  · simp only [if_neg hd]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, fourier_one_coe, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      push_cast at hk
      have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero ?_ Complex.I_ne_zero
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * π).ne'
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h' : (2 * π * Complex.I : ℂ) * ((m : ℂ) / (q : ℂ)) = (2 * π * Complex.I : ℂ) * (k : ℂ) := by
        linear_combination hk
      have h'' : (m : ℂ) / (q : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI h'
      have hmul : (m : ℂ) = (((q : ℤ) * k : ℤ) : ℂ) := by
        have h'm : (m : ℂ) = (k : ℂ) * (q : ℂ) := (div_eq_iff hq0).mp h''
        push_cast; rw [h'm]; ring
      exact hd ⟨k, Int.cast_injective hmul⟩
    rw [geom_sum_eq hζne, hζq, sub_self, zero_div]

/-! ### Fejér measures and weak* limit via Banach-Alaoglu + Riesz-Markov-Kakutani -/

noncomputable def fejerDensity (s : ℕ → Bool) (L : ℕ) (x : Tcircle) : ℝ :=
  (L : ℝ)⁻¹ * ∑ w : Fin L → Bool, Plaw s L 1 w 0 *
    ‖∑ j : Fin L, (bval (w j) : ℂ) * @fourier 1 (j.val : ℤ) x‖ ^ 2

lemma fejerDensity_nonneg (s : ℕ → Bool) (L : ℕ) (x : Tcircle) : 0 ≤ fejerDensity s L x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Plaw_nonneg _ _ _ _ _) (sq_nonneg _))

lemma fejerDensity_cont (s : ℕ → Bool) (L : ℕ) : Continuous (fejerDensity s L) := by
  unfold fejerDensity
  refine continuous_const.mul (continuous_finset_sum _ fun w _ => continuous_const.mul ?_)
  refine (continuous_norm.comp (continuous_finset_sum _ fun j _ => ?_)).pow 2
  exact continuous_const.mul (map_continuous (fourier (j.val : ℤ)))

lemma fejerDensity_cast_eq (s : ℕ → Bool) (L : ℕ) (x : Tcircle) :
    (fejerDensity s L x : ℂ) = (L : ℝ)⁻¹ *
      ∑ i : Fin L, ∑ j : Fin L, (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
        @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x := by
  let S : ℂ := ∑ i : Fin L, ∑ j : Fin L, (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
    @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x
  have hS_real : star S = S := by
    have hS_def : S = ∑ i : Fin L, ∑ j : Fin L, (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
      @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x := rfl
    rw [hS_def]
    simp only [star_sum, star_mul', fourier_one_star, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : (j.val : ℤ) - (i.val : ℤ) = -((i.val : ℤ) - (j.val : ℤ)) := by ring
    have h2 : corr s ((j.val : ℤ) - (i.val : ℤ)) = corr s ((i.val : ℤ) - (j.val : ℤ)) := by
      rw [h1, corr_neg]
    rw [h2, h1, neg_neg, mul_comm]
  have hS_eq_re : (S.re : ℂ) = S := by
    have him : S.im = 0 := by
      have := congrArg Complex.im hS_real
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext rfl him.symm
  have hre : fejerDensity s L x = (L : ℝ)⁻¹ * S.re := by
    unfold fejerDensity; congr 1
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hterm : ∀ w : Fin L → Bool,
        ‖∑ j : Fin L, (bval (w j) : ℂ) * @fourier 1 (j.val : ℤ) x‖ ^ 2 =
        (∑ i : Fin L, ∑ j : Fin L, (bval (w i) * bval (w j) : ℂ) *
          @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x).re := by
      intro w
      rw [hnorm_sq]
      congr 1
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, fourier_one_conj,
        show (i.val : ℤ) - (j.val : ℤ) = (i.val : ℤ) + -(j.val : ℤ) by ring, fourier_add]
      ring
    simp_rw [hterm]
    have hpull : ∀ (w : Fin L → Bool),
        Plaw s L 1 w 0 * (∑ i : Fin L, ∑ j : Fin L,
          (bval (w i) * bval (w j) : ℂ) * @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x).re =
        (∑ i : Fin L, ∑ j : Fin L,
          ((Plaw s L 1 w 0 * (bval (w i) * bval (w j)) : ℝ) : ℂ) *
            @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x).re := by
      intro w
      rw [← Complex.re_ofReal_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    simp_rw [hpull]
    rw [← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hpair := Plaw_expect_pair s i j
    rw [← Complex.ofReal_sum, hpair]
  rw [hre, Complex.ofReal_mul, hS_eq_re]

noncomputable def fejerMeas (s : ℕ → Bool) (L : ℕ) : Measure Tcircle :=
  AddCircle.haarAddCircle.withDensity (fun x => ENNReal.ofReal (fejerDensity s L x))

lemma integral_fejerMeas (s : ℕ → Bool) (L : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : Tcircle → E) :
    ∫ x, φ x ∂(fejerMeas s L) = ∫ x, fejerDensity s L x • φ x ∂AddCircle.haarAddCircle := by
  unfold fejerMeas
  rw [integral_withDensity_eq_integral_toReal_smul
    (fejerDensity_cont s L).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (fejerDensity_nonneg s L x)]

lemma card_fin_diff_eq (L : ℕ) (n : ℤ) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter
      (fun p => (p.1.val : ℤ) - (p.2.val : ℤ) + n = 0)).card = L - n.natAbs := by
  let S := (Finset.univ : Finset (Fin L × Fin L)).filter
    (fun p => (p.1.val : ℤ) - (p.2.val : ℤ) + n = 0)
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    simp only [Int.natAbs_natCast]
    have heq : S.card = (Finset.range (L - n)).card := by
      refine Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        have hp2 := p.2.isLt
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        exact ⟨(⟨i, by omega⟩, ⟨i + n, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by push_cast; omega⟩, rfl⟩
    rw [heq, Finset.card_range]
  · push Not at hn
    let m := n.natAbs
    have hm : n = -(m : ℤ) := by omega
    rw [hm]
    have heq : S.card = (Finset.range (L - m)).card := by
      refine Finset.card_bij (fun p _ => p.2.val) ?_ ?_ ?_
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        have hp1 := p.1.isLt
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq)
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨(⟨j + m, by omega⟩, ⟨j, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by push_cast; omega⟩, rfl⟩
    have hS_eq : (Finset.univ : Finset (Fin L × Fin L)).filter
        (fun p => (p.1.val : ℤ) - (p.2.val : ℤ) + -(m : ℤ) = 0) = S := by
      ext p; simp [S, hm]
    rw [show ((Finset.univ : Finset (Fin L × Fin L)).filter
          (fun p => (p.1.val : ℤ) - (p.2.val : ℤ) + -(m : ℤ) = 0)).card = S.card from
        congrArg Finset.card hS_eq,
      heq, Finset.card_range, Int.natAbs_neg, Int.natAbs_natCast]

lemma integral_fourier_fejerMeas (s : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) (n : ℤ) :
    ∫ x : Tcircle, @fourier 1 n x ∂(fejerMeas s L) =
      ((((L - n.natAbs : ℕ) : ℝ) / (L : ℝ) * corr s n : ℝ) : ℂ) := by
  rw [integral_fejerMeas]
  have hfn : ∀ x : Tcircle, fejerDensity s L x • @fourier 1 n x =
      (L : ℝ)⁻¹ * ∑ i : Fin L, ∑ j : Fin L, (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
        @fourier 1 ((i.val : ℤ) - (j.val : ℤ) + n) x := by
    intro x
    rw [Complex.real_smul, fejerDensity_cast_eq, mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [fourier_add, mul_assoc]
  have hfn_eq : (fun x : Tcircle => fejerDensity s L x • @fourier 1 n x) = fun x =>
      (L : ℝ)⁻¹ * ∑ i : Fin L, ∑ j : Fin L, (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
        @fourier 1 ((i.val : ℤ) - (j.val : ℤ) + n) x := funext hfn
  rw [hfn_eq, integral_const_mul]
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin L)),
      Integrable (fun x : Tcircle => ∑ j : Fin L, (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
        @fourier 1 ((i.val : ℤ) - (j.val : ℤ) + n) x) AddCircle.haarAddCircle := fun i _ =>
    (continuous_finsetSum _ fun j _ => continuous_const.mul (map_continuous _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ hint_i]
  have hinner : ∀ i : Fin L,
      ∫ x : Tcircle, ∑ j : Fin L, (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
        @fourier 1 ((i.val : ℤ) - (j.val : ℤ) + n) x ∂AddCircle.haarAddCircle =
      ∑ j : Fin L, if (i.val : ℤ) - (j.val : ℤ) + n = 0 then (corr s n : ℂ) else 0 := by
    intro i
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin L)),
        Integrable (fun x : Tcircle => (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
          @fourier 1 ((i.val : ℤ) - (j.val : ℤ) + n) x) AddCircle.haarAddCircle := fun j _ =>
      (continuous_const.mul (map_continuous _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ hint_j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_fourier_haar]
    by_cases h0 : (i.val : ℤ) - (j.val : ℤ) + n = 0
    · have : (i.val : ℤ) - (j.val : ℤ) = -n := by omega
      simp [h0, this, corr_neg]
    · simp [h0]
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_fin_diff_eq]
  push_cast
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

lemma fejerMeas_isProb (s : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) :
    IsProbabilityMeasure (fejerMeas s L) := by
  constructor
  have h := integral_fourier_fejerMeas s hL 0
  simp only [fourier_zero, Int.natAbs_zero, Nat.sub_zero, corr_zero, mul_one] at h
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  rw [div_self hL0, Complex.ofReal_one] at h
  rw [integral_const, Complex.real_smul, mul_one, Measure.real_def] at h
  have hr : ((fejerMeas s L) Set.univ).toReal = 1 := by exact_mod_cast h
  have hfin : (fejerMeas s L) Set.univ ≠ ⊤ := by
    intro htop
    have : ((fejerMeas s L) Set.univ).toReal = 0 := by rw [htop]; simp
    linarith
  exact (ENNReal.toReal_eq_one_iff _).mp hr

lemma integral_real_abs_le_norm (μ : Measure Tcircle) [IsProbabilityMeasure μ]
    (φ : C(Tcircle, ℝ)) : |∫ x, φ x ∂μ| ≤ ‖φ‖ := by
  calc |∫ x, φ x ∂μ|
      ≤ ∫ x, |φ x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, ‖φ‖ ∂μ := by
        refine integral_mono (φ.continuous.abs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun x => ?_
        exact ContinuousMap.norm_coe_le_norm φ x
    _ = ‖φ‖ := by simp

noncomputable def fejerDual (s : ℕ → Bool) (L : ℕ) : StrongDual ℝ C(Tcircle, ℝ) :=
  if hL : 1 ≤ L then
    haveI : IsProbabilityMeasure (fejerMeas s L) := fejerMeas_isProb s hL
    LinearMap.mkContinuous
      { toFun := fun φ => ∫ x, φ x ∂(fejerMeas s L)
        map_add' := fun φ ψ => integral_add
          (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c φ => by simpa using integral_smul c (φ : Tcircle → ℝ) }
      1 (fun φ => by simpa [Real.norm_eq_abs] using integral_real_abs_le_norm (fejerMeas s L) φ)
  else 0

lemma fejerDual_apply (s : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) (φ : C(Tcircle, ℝ)) :
    fejerDual s L φ = ∫ x, φ x ∂(fejerMeas s L) := by
  simp [fejerDual, hL]

lemma fejerDual_norm_le_one (s : ℕ → Bool) {L : ℕ} (hL : 1 ≤ L) :
    ‖fejerDual s L‖ ≤ 1 := by
  haveI : IsProbabilityMeasure (fejerMeas s L) := fejerMeas_isProb s hL
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
  rw [fejerDual_apply s hL, one_mul, Real.norm_eq_abs]
  exact integral_real_abs_le_norm (fejerMeas s L) φ

lemma exists_specMeasure (s : ℕ → Bool) :
    ∃ (μ : Measure Tcircle), μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ) := by
  have hcomp := WeakDual.isCompact_polar ℝ (Metric.closedBall_mem_nhds (0 : C(Tcircle, ℝ)) zero_lt_one)
  let F : ℕ → WeakDual ℝ C(Tcircle, ℝ) := fun L => StrongDual.toWeakDual (fejerDual s L)
  have hmem_ball : ∀ᶠ L in (ultraN : Filter ℕ),
      F L ∈ WeakDual.polar ℝ (Metric.closedBall (0 : C(Tcircle, ℝ)) 1) :=
    ultraN_le_atTop (eventually_atTop.mpr ⟨1, fun L hL => by
      rw [WeakDual.polar_def]
      intro φ hφ
      have hφ1 : ‖φ‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hφ
      haveI : IsProbabilityMeasure (fejerMeas s L) := fejerMeas_isProb s hL
      change ‖fejerDual s L φ‖ ≤ 1
      rw [fejerDual_apply s hL, Real.norm_eq_abs]
      exact (integral_real_abs_le_norm (fejerMeas s L) φ).trans hφ1⟩)
  obtain ⟨Λ, _, htx⟩ := hcomp.ultrafilter_le_nhds (ultraN.map F) (by
    rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact hmem_ball)
  have ht_eval : ∀ φ : C(Tcircle, ℝ),
      Tendsto (fun L => fejerDual s L φ) ultraN (nhds (Λ φ)) := fun φ =>
    (WeakDual.eval_continuous φ).continuousAt.tendsto.comp htx
  let Λp : CompactlySupportedContinuousMap Tcircle ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun g => Λ ⟨g.toFun, g.continuous⟩
      map_add' := fun g₁ g₂ => Λ.map_add ⟨g₁.toFun, g₁.continuous⟩ ⟨g₂.toFun, g₂.continuous⟩
      map_smul' := fun c g => Λ.map_smul c ⟨g.toFun, g.continuous⟩
      monotone' := fun g₁ g₂ hle => by
        refine le_of_tendsto_of_tendsto (ht_eval ⟨g₁.toFun, g₁.continuous⟩)
          (ht_eval ⟨g₂.toFun, g₂.continuous⟩) ?_
        refine ultraN_le_atTop (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
        haveI : IsProbabilityMeasure (fejerMeas s L) := fejerMeas_isProb s hL
        change fejerDual s L ⟨g₁.toFun, g₁.continuous⟩ ≤ fejerDual s L ⟨g₂.toFun, g₂.continuous⟩
        rw [fejerDual_apply s hL, fejerDual_apply s hL]
        exact integral_mono
          (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hle }
  let μ : Measure Tcircle := RealRMK.rieszMeasure Λp
  haveI : μ.Regular := inferInstance
  haveI : IsFiniteMeasure μ := inferInstance
  have hint_eq : ∀ φ : C(Tcircle, ℝ), ∫ x, φ x ∂μ = Λ φ := fun φ => by
    let g : CompactlySupportedContinuousMap Tcircle ℝ :=
      ⟨φ, HasCompactSupport.of_compactSpace _⟩
    exact RealRMK.integral_rieszMeasure Λp g
  have hint_tendsto : ∀ φ : C(Tcircle, ℝ),
      Tendsto (fun L => ∫ x, φ x ∂(fejerMeas s L)) ultraN (nhds (∫ x, φ x ∂μ)) := fun φ => by
    rw [hint_eq]
    exact (ht_eval φ).congr' (ultraN_le_atTop (eventually_atTop.mpr ⟨1, fun L hL =>
      fejerDual_apply s hL φ⟩))
  have hf_eq : ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ) := by
    intro n
    let φre : C(Tcircle, ℝ) := ⟨fun x => (@fourier 1 n x).re,
      Complex.continuous_re.comp (map_continuous _)⟩
    let φim : C(Tcircle, ℝ) := ⟨fun x => (@fourier 1 n x).im,
      Complex.continuous_im.comp (map_continuous _)⟩
    have hcoeff_t : Tendsto (fun L : ℕ => ((L - n.natAbs : ℕ) : ℝ) / (L : ℝ))
        atTop (nhds 1) := by
      have h1 : Tendsto (fun L : ℕ => 1 - (n.natAbs : ℝ) / (L : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [sub_zero] at h1
      refine h1.congr' (eventually_atTop.mpr ⟨n.natAbs + 1, fun L hL => ?_⟩)
      dsimp only
      rw [Nat.cast_sub (by omega : n.natAbs ≤ L)]
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hre_t : Tendsto (fun L => ∫ x, φre x ∂(fejerMeas s L)) ultraN (nhds (corr s n)) := by
      have hlim := (hcoeff_t.mono_left ultraN_le_atTop).mul_const (corr s n)
      rw [one_mul] at hlim
      refine hlim.congr' (ultraN_le_atTop (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩))
      haveI : IsProbabilityMeasure (fejerMeas s L) := fejerMeas_isProb s hL
      have h := congrArg Complex.re (integral_fourier_fejerMeas s hL n)
      simp only [Complex.ofReal_re] at h
      have hre_int := integral_re
        ((map_continuous (@fourier 1 n)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := fejerMeas s L))
      change ∫ x, (@fourier 1 n x).re ∂(fejerMeas s L) = _ at hre_int
      exact (hre_int.trans h).symm
    have him_t : Tendsto (fun L => ∫ x, φim x ∂(fejerMeas s L)) ultraN (nhds 0) := by
      refine tendsto_const_nhds.congr' (ultraN_le_atTop (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩))
      haveI : IsProbabilityMeasure (fejerMeas s L) := fejerMeas_isProb s hL
      have h := congrArg Complex.im (integral_fourier_fejerMeas s hL n)
      simp only [Complex.ofReal_im] at h
      have him_int := integral_im
        ((map_continuous (@fourier 1 n)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := fejerMeas s L))
      change ∫ x, (@fourier 1 n x).im ∂(fejerMeas s L) = _ at him_int
      exact (him_int.trans h).symm
    have hre_eq : ∫ x, φre x ∂μ = corr s n := tendsto_nhds_unique (hint_tendsto φre) hre_t
    have him_eq : ∫ x, φim x ∂μ = 0 := tendsto_nhds_unique (hint_tendsto φim) him_t
    have hint_f : Integrable (fun x : Tcircle => @fourier 1 n x) μ :=
      (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact Complex.ext ((integral_re hint_f).symm.trans hre_eq)
      ((integral_im hint_f).symm.trans him_eq)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have h := hf_eq 0
    simp only [fourier_zero, corr_zero, Complex.ofReal_one, integral_const, Complex.real_smul,
      mul_one, Measure.real_def] at h
    have hr : (μ Set.univ).toReal = 1 := by exact_mod_cast h
    exact (ENNReal.toReal_eq_one_iff _).mp hr
  exact ⟨μ, inferInstance, hprob, hf_eq⟩

/-! ### Weak convergence, uniqueness, and singleton lower semicontinuity -/

lemma weak_tendsto_of_fourier {ι : Type*} {F : Filter ι}
    (ν : ι → Measure Tcircle) (μ : Measure Tcircle)
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, Tendsto (fun i => ∫ x, @fourier 1 n x ∂(ν i)) F
      (nhds (∫ x, @fourier 1 n x ∂μ)))
    (φ : C(Tcircle, ℂ)) :
    Tendsto (fun i => ∫ x, φ x ∂(ν i)) F (nhds (∫ x, φ x ∂μ)) := by
  have hspan : ∀ ψ ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      Tendsto (fun i => ∫ x, ψ x ∂(ν i)) F (nhds (∫ x, ψ x ∂μ)) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      exact hF n
    | zero =>
      exact tendsto_const_nhds.congr fun _ => by simp
    | add f g _ _ ihf ihg =>
      have hf_i : ∀ i, Integrable (f : Tcircle → ℂ) (ν i) := fun _ =>
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg_i : ∀ i, Integrable (g : Tcircle → ℂ) (ν i) := fun _ =>
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hf_m : Integrable (f : Tcircle → ℂ) μ :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg_m : Integrable (g : Tcircle → ℂ) μ :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h := ihf.add ihg
      rw [← integral_add hf_m hg_m] at h
      exact h.congr fun i => (integral_add (hf_i i) (hg_i i)).symm
    | smul c f _ ihf =>
      have h := ihf.const_mul c
      rw [← integral_const_mul] at h
      exact h.congr fun i => (integral_const_mul c _).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : φ ∈ closure ((Submodule.span ℂ (Set.range (@fourier 1)) :
      Submodule ℂ C(Tcircle, ℂ)) : Set C(Tcircle, ℂ)) := by
    change φ ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨ψ, hψ_mem, hdist⟩ := hmem (ε / 3) (by linarith)
  have hψ_t := Metric.tendsto_nhds.mp (hspan ψ hψ_mem) (ε / 3) (by linarith)
  filter_upwards [hψ_t] with i hi
  have hbound : ∀ (ρ : Measure Tcircle) [IsProbabilityMeasure ρ],
      dist (∫ x, φ x ∂ρ) (∫ x, ψ x ∂ρ) ≤ dist φ ψ := by
    intro ρ _
    rw [dist_eq_norm, ← integral_sub
      (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ x, (φ x - ψ x) ∂ρ‖
        ≤ ∫ x, ‖φ x - ψ x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, ‖φ - ψ‖ ∂ρ := integral_mono
          ((φ - ψ).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (fun x => ContinuousMap.norm_coe_le_norm (φ - ψ) x)
      _ = dist φ ψ := by simp [dist_eq_norm]
  calc dist (∫ x, φ x ∂(ν i)) (∫ x, φ x ∂μ)
      ≤ dist (∫ x, φ x ∂(ν i)) (∫ x, ψ x ∂(ν i)) +
        dist (∫ x, ψ x ∂(ν i)) (∫ x, ψ x ∂μ) +
        dist (∫ x, ψ x ∂μ) (∫ x, φ x ∂μ) := by
          linarith [dist_triangle (∫ x, φ x ∂(ν i)) (∫ x, ψ x ∂(ν i)) (∫ x, φ x ∂μ),
                    dist_triangle (∫ x, ψ x ∂(ν i)) (∫ x, ψ x ∂μ) (∫ x, φ x ∂μ)]
    _ ≤ dist φ ψ + dist (∫ x, ψ x ∂(ν i)) (∫ x, ψ x ∂μ) + dist φ ψ := by
          have := hbound (ν i)
          have := hbound μ
          rw [dist_comm (∫ x, ψ x ∂μ)]
          linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

lemma measure_eq_of_fourier_eq (μ ν : Measure Tcircle)
    [μ.Regular] [ν.Regular] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hF : ∀ n : ℤ, ∫ x, @fourier 1 n x ∂μ = ∫ x, @fourier 1 n x ∂ν) : μ = ν := by
  have hspan : ∀ ψ ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      ∫ x, ψ x ∂μ = ∫ x, ψ x ∂ν := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem g hg => obtain ⟨n, rfl⟩ := hg; exact hF n
    | zero => simp
    | add f g _ _ ihf ihg =>
      change ∫ x, (f x + g x) ∂μ = ∫ x, (f x + g x) ∂ν
      rw [integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        ihf, ihg]
    | smul c f _ ihf =>
      change ∫ x, (c • f x) ∂μ = ∫ x, (c • f x) ∂ν
      rw [integral_smul, integral_smul, ihf]
  have hC : ∀ φ : C(Tcircle, ℂ), ∫ x, φ x ∂μ = ∫ x, φ x ∂ν := by
    intro φ
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
    rw [zero_add]
    have hmem : φ ∈ closure ((Submodule.span ℂ (Set.range (@fourier 1)) :
        Submodule ℂ C(Tcircle, ℂ)) : Set C(Tcircle, ℂ)) := by
      change φ ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure
      rw [span_fourier_closure_eq_top]; trivial
    rw [Metric.mem_closure_iff] at hmem
    let M : ℝ := (μ Set.univ).toReal + (ν Set.univ).toReal + 1
    have hMpos : 0 < M := by positivity
    obtain ⟨ψ, hψ_mem, hdist⟩ := hmem (ε / M) (div_pos hε hMpos)
    have hbd : ∀ (ρ : Measure Tcircle) [IsFiniteMeasure ρ],
        ‖∫ x, φ x ∂ρ - ∫ x, ψ x ∂ρ‖ ≤ (ρ Set.univ).toReal * dist φ ψ := by
      intro ρ _
      rw [← integral_sub
        (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      calc ‖∫ x, (φ x - ψ x) ∂ρ‖
          ≤ ∫ x, ‖φ x - ψ x‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, ‖φ - ψ‖ ∂ρ := integral_mono
            ((φ - ψ).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) (fun x => ContinuousMap.norm_coe_le_norm (φ - ψ) x)
        _ = (ρ Set.univ).toReal * dist φ ψ := by simp [dist_eq_norm, Measure.real_def]
    have htri : ‖∫ x, φ x ∂μ - ∫ x, φ x ∂ν‖ ≤
        ‖∫ x, φ x ∂μ - ∫ x, ψ x ∂μ‖ + ‖∫ x, φ x ∂ν - ∫ x, ψ x ∂ν‖ := by
      rw [← norm_neg (∫ x, φ x ∂ν - ∫ x, ψ x ∂ν)]
      have heq : (∫ x, φ x ∂μ - ∫ x, φ x ∂ν) =
          (∫ x, φ x ∂μ - ∫ x, ψ x ∂μ) + -(∫ x, φ x ∂ν - ∫ x, ψ x ∂ν) := by
        rw [hspan ψ hψ_mem]; ring
      rw [heq]; exact norm_add_le _ _
    have h1 := hbd μ
    have h2 := hbd ν
    have hle : ‖∫ x, φ x ∂μ - ∫ x, φ x ∂ν‖ ≤ M * (ε / M) := by
      calc ‖∫ x, φ x ∂μ - ∫ x, φ x ∂ν‖
          ≤ ((μ Set.univ).toReal + (ν Set.univ).toReal) * dist φ ψ := by linarith
        _ ≤ M * (ε / M) := mul_le_mul (by linarith) hdist.le dist_nonneg hMpos.le
    rw [mul_div_cancel₀ ε hMpos.ne'] at hle
    exact hle
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
  let φ : C(Tcircle, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have h := congrArg Complex.re (hC φ)
  have hre_μ : (∫ x, φ x ∂μ).re = ∫ x, g x ∂μ := by
    have hr := integral_re (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := μ))
    exact hr.symm
  have hre_ν : (∫ x, φ x ∂ν).re = ∫ x, g x ∂ν := by
    have hr := integral_re (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := ν))
    exact hr.symm
  rwa [hre_μ, hre_ν] at h

lemma singleton_le_of_weak_tendsto (ν : ℕ → Measure Tcircle) (μ : Measure Tcircle)
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, Tendsto (fun i => ∫ x, @fourier 1 n x ∂(ν i)) atTop
      (nhds (∫ x, @fourier 1 n x ∂μ)))
    (t : Tcircle) {α : ℝ} (hα : ∀ i, α ≤ ((ν i) {t}).toReal) :
    α ≤ (μ {t}).toReal := by
  let φ : ℕ → C(Tcircle, ℝ) := fun k =>
    ⟨fun x => max 0 (1 - ((k + 1 : ℕ) : ℝ) * dist x t),
      continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))⟩
  have hφ_nonneg : ∀ k x, 0 ≤ φ k x := fun k x => le_max_left _ _
  have hφ_le_one : ∀ k x, φ k x ≤ 1 := fun k x =>
    max_le zero_le_one (sub_le_self 1 (by positivity))
  have hφ_t : ∀ k, φ k t = 1 := fun k => by simp [φ]
  have hφ_int_le : ∀ k, α ≤ ∫ x, φ k x ∂μ := by
    intro k
    have htC := weak_tendsto_of_fourier ν μ hF
      ⟨fun x => (φ k x : ℂ), Complex.continuous_ofReal.comp (φ k).continuous⟩
    have htR : Tendsto (fun i => ∫ x, φ k x ∂(ν i)) atTop (nhds (∫ x, φ k x ∂μ)) := by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp htC
      have hμ : (∫ x, ((φ k x : ℝ) : ℂ) ∂μ).re = ∫ x, φ k x ∂μ := by
        exact (integral_re ((Complex.continuous_ofReal.comp (φ k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := μ))).symm
      have hν : ∀ i, (∫ x, ((φ k x : ℝ) : ℂ) ∂(ν i)).re = ∫ x, φ k x ∂(ν i) := fun i =>
        (integral_re ((Complex.continuous_ofReal.comp (φ k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := ν i))).symm
      change Tendsto (fun i => (∫ x, ((φ k x : ℝ) : ℂ) ∂(ν i)).re) atTop
        (nhds (∫ x, ((φ k x : ℝ) : ℂ) ∂μ).re) at hre
      simp_rw [hν, hμ] at hre
      exact hre
    refine ge_of_tendsto htR (Eventually.of_forall fun i => ?_)
    calc α ≤ ((ν i) {t}).toReal := hα i
      _ = ∫ x, ({t} : Set Tcircle).indicator (fun _ => (1 : ℝ)) x ∂(ν i) := by
          rw [show (fun _ : Tcircle => (1 : ℝ)) = 1 from rfl,
            integral_indicator_one (measurableSet_singleton t), Measure.real_def]
      _ ≤ ∫ x, φ k x ∂(ν i) := by
          refine integral_mono
            (integrable_indicator_iff (measurableSet_singleton t) |>.mpr integrableOn_const)
            ((φ k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun x => ?_
          by_cases hx : x = t
          · subst hx; simp [hφ_t]
          · simp [Set.indicator_of_notMem (by simp [hx] : x ∉ ({t} : Set Tcircle)), hφ_nonneg]
  have hlim : Tendsto (fun k => ∫ x, φ k x ∂μ) atTop
      (nhds (∫ x, ({t} : Set Tcircle).indicator (fun _ => (1 : ℝ)) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (φ k).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg k x)]; exact hφ_le_one k x)
      (ae_of_all _ fun x => ?_)
    by_cases hx : x = t
    · subst hx; simp [hφ_t]
    · simp only [Set.indicator_of_notMem (by simp [hx] : x ∉ ({t} : Set Tcircle))]
      have hd : 0 < dist x t := dist_pos.mpr hx
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / dist x t)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk => ?_⟩)
      symm
      apply max_eq_left
      have hk' : 1 / dist x t < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast Nat.le_succ_of_le hk)
      have : 1 < ((k + 1 : ℕ) : ℝ) * dist x t := (div_lt_iff₀ hd).mp hk'
      linarith
  have heq_t : ∫ x, ({t} : Set Tcircle).indicator (fun _ => (1 : ℝ)) x ∂μ = (μ {t}).toReal := by
    rw [show (fun _ : Tcircle => (1 : ℝ)) = 1 from rfl,
      integral_indicator_one (measurableSet_singleton t), Measure.real_def]
  rw [heq_t] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hφ_int_le)

/-! ### Lifting an atom and rational spectrum -/

def Tmul (d : ℕ) (x : Tcircle) : Tcircle := d • x

lemma Tmul_continuous (d : ℕ) : Continuous (Tmul d) := continuous_nsmul d

lemma Tmul_measurable (d : ℕ) : Measurable (Tmul d) := (Tmul_continuous d).measurable

lemma integral_fourier_map_Tmul (μ : Measure Tcircle) (d : ℕ) (n : ℤ) :
    ∫ x : Tcircle, @fourier 1 n x ∂(μ.map (Tmul d)) =
      ∫ x : Tcircle, @fourier 1 ((d : ℤ) * n) x ∂μ := by
  rw [integral_map (Tmul_measurable d).aemeasurable (map_continuous _).aestronglyMeasurable]
  simp_rw [Tmul, fourier_one_nat_smul]

lemma atom_lift (s : ℕ → Bool) (μ : Measure Tcircle) [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ))
    (d : ℕ) [NeZero d] (t : Tcircle) :
    (μ {t}).toReal ≤ (d : ℝ) * (μ (Tmul d ⁻¹' {t})).toReal := by
  have hd_pos : 0 < d := NeZero.pos d
  let g : ℕ → Tcircle → ℝ := fun L y =>
    ((L : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range L, @fourier 1 (j : ℤ) y‖ ^ 2
  have hg_nonneg : ∀ L y, 0 ≤ g L y := fun L y => mul_nonneg (by positivity) (sq_nonneg _)
  have hg_le_one : ∀ L y, 1 ≤ L → g L y ≤ 1 := fun L y hL => by
    dsimp [g]
    have hL0 : (0 : ℝ) < (L : ℝ) := by positivity
    have hbd := sum_fourier_geom_bound y L
    have hsq : ‖∑ j ∈ Finset.range L, @fourier 1 (j : ℤ) y‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    calc ((L : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range L, @fourier 1 (j : ℤ) y‖ ^ 2
        ≤ ((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_pos hL0 2).ne'
  have hg_tendsto : ∀ y : Tcircle,
      Tendsto (fun L => g L y) atTop (nhds (if y = 0 then 1 else 0)) := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp only [if_true]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
      change 1 = ((L : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range L, @fourier 1 (j : ℤ) (0 : Tcircle)‖ ^ 2
      have hsum : ∑ j ∈ Finset.range L, @fourier 1 (j : ℤ) (0 : Tcircle) = (L : ℂ) := by
        simp only [fourier_eval_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hsum, Complex.norm_natCast]
      have hL0 : (L : ℝ) ≠ 0 := by positivity
      field_simp
    · simp only [if_neg hy]
      have hbd := sum_fourier_geom_inv_bound hy
      have hlim : Tendsto (fun L : ℕ => ((2 / ‖@fourier 1 1 y - 1‖) ^ 2) / (L : ℝ) ^ 2)
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine squeeze_zero (fun L => hg_nonneg L y) (fun L => ?_) hlim
      dsimp [g]
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd L) 2) (sq_nonneg _)
  have hint_expand : ∀ (m : ℕ) (L : ℕ),
      ∫ x : Tcircle, g L (m • x - t) ∂μ =
      ((L : ℝ) ^ 2)⁻¹ * (∑ i : Fin L, ∑ j : Fin L,
        (corr s ((m : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) : ℂ) *
          @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re := by
    intro m L
    dsimp [g]
    have hpt : ∀ x : Tcircle,
        ‖∑ j ∈ Finset.range L, @fourier 1 (j : ℤ) (m • x - t)‖ ^ 2 =
        (∑ i : Fin L, ∑ j : Fin L,
          @fourier 1 ((m : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) x *
            @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re := by
      intro x
      rw [← Fin.sum_univ_eq_sum_range (fun j => @fourier 1 (j : ℤ) (m • x - t))]
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsq]; congr 1
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [fourier_one_star, fourier_one_sub, fourier_one_sub, fourier_one_nat_smul,
        fourier_one_nat_smul]
      rw [show @fourier 1 ((m : ℤ) * (i.val : ℤ)) x * @fourier 1 (-(i.val : ℤ)) t *
            (@fourier 1 ((m : ℤ) * -(j.val : ℤ)) x * @fourier 1 (-(-(j.val : ℤ))) t) =
          (@fourier 1 ((m : ℤ) * (i.val : ℤ)) x * @fourier 1 (-(m : ℤ) * (j.val : ℤ)) x) *
            (@fourier 1 (-(i.val : ℤ)) t * @fourier 1 (j.val : ℤ) t) by
          simp only [neg_neg, mul_neg, neg_mul]; ring]
      rw [← fourier_add, ← fourier_add]
      congr 2 <;> ring
    have hg_eq : (fun x : Tcircle => ((L : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range L, @fourier 1 (j : ℤ) (m • x - t)‖ ^ 2) = fun x =>
        ((L : ℝ) ^ 2)⁻¹ * (∑ i : Fin L, ∑ j : Fin L,
          @fourier 1 ((m : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) x *
            @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re := funext fun x => by
      rw [hpt x]
    change ∫ x : Tcircle, ((L : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range L, @fourier 1 (j : ℤ) (m • x - t)‖ ^ 2 ∂μ = _
    rw [hg_eq, integral_const_mul]; congr 1
    have h_int_ij : ∀ i j : Fin L, Integrable (fun x : Tcircle =>
        @fourier 1 ((m : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) x *
          @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t) μ := fun i j =>
      ((map_continuous (@fourier 1 ((m : ℤ) * ((i.val : ℤ) - (j.val : ℤ))))).mul
        (continuous_const (y := @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_int_i : ∀ i : Fin L, Integrable (fun x : Tcircle => ∑ j : Fin L,
        @fourier 1 ((m : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) x *
          @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t) μ := fun i =>
      integrable_finset_sum Finset.univ fun j _ => h_int_ij i j
    have hre : ∫ x : Tcircle, (∑ i : Fin L, ∑ j : Fin L,
          @fourier 1 ((m : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) x *
            @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re ∂μ =
        (∫ x : Tcircle, ∑ i : Fin L, ∑ j : Fin L,
          @fourier 1 ((m : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) x *
            @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t ∂μ).re :=
      integral_re (integrable_finset_sum Finset.univ fun i _ => h_int_i i)
    rw [hre]; congr 1
    rw [integral_finset_sum Finset.univ fun i _ => h_int_i i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum Finset.univ fun j _ => h_int_ij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, hF, fourier_apply]
  have hstep : ∀ L : ℕ, 1 ≤ L →
      ∫ x : Tcircle, g L (x - t) ∂μ ≤ (d : ℝ) * ∫ x : Tcircle, g L (d • x - t) ∂μ := by
    intro L _
    have h1 := hint_expand 1 L
    have hd := hint_expand d L
    simp only [one_smul, Nat.cast_one, one_mul] at h1
    rw [h1, hd]
    rw [show (d : ℝ) * (((L : ℝ) ^ 2)⁻¹ * (∑ i : Fin L, ∑ j : Fin L,
          (corr s ((d : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) : ℂ) *
            @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re) =
        ((L : ℝ) ^ 2)⁻¹ * ((d : ℝ) * (∑ i : Fin L, ∑ j : Fin L,
          (corr s ((d : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) : ℂ) *
            @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hL_eq : (∑ i : Fin L, ∑ j : Fin L,
          (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ) *
            @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re =
        ∑ w : Fin L → Bool, Plaw s L 1 w 0 *
          ‖∑ j : Fin L, (bval (w j) : ℂ) * @fourier 1 (-(j.val : ℤ)) t‖ ^ 2 := by
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hsub : ∀ w : Fin L → Bool,
          Plaw s L 1 w 0 * ‖∑ j : Fin L, (bval (w j) : ℂ) * @fourier 1 (-(j.val : ℤ)) t‖ ^ 2 =
          (∑ i : Fin L, ∑ j : Fin L,
            ((Plaw s L 1 w 0 * (bval (w i) * bval (w j)) : ℝ) : ℂ) *
              @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re := by
        intro w
        rw [hsq, ← Complex.re_ofReal_mul]; congr 1
        rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, fourier_one_conj, neg_neg,
          show (j.val : ℤ) - (i.val : ℤ) = -(i.val : ℤ) + (j.val : ℤ) by ring, fourier_add]
        push_cast; ring
      simp_rw [hsub]
      rw [← Complex.re_sum]; congr 1
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]; congr 1
      rw [← Complex.ofReal_sum, Plaw_expect_pair s i j]
    have hR_eq : (∑ i : Fin L, ∑ j : Fin L,
          (corr s ((d : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) : ℂ) *
            @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re =
        ∑ w' : Fin (d * L) → Bool, Plaw s (d * L) 1 w' 0 *
          ‖∑ j : Fin L, (bval (w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hd_pos⟩) : ℂ) *
            @fourier 1 (-(j.val : ℤ)) t‖ ^ 2 := by
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hsub : ∀ w' : Fin (d * L) → Bool,
          Plaw s (d * L) 1 w' 0 *
            ‖∑ j : Fin L, (bval (w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hd_pos⟩) : ℂ) *
              @fourier 1 (-(j.val : ℤ)) t‖ ^ 2 =
          (∑ i : Fin L, ∑ j : Fin L,
            ((Plaw s (d * L) 1 w' 0 *
              (bval (w' ⟨d * i.val, Nat.mul_lt_mul_of_pos_left i.isLt hd_pos⟩) *
               bval (w' ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hd_pos⟩)) : ℝ) : ℂ) *
              @fourier 1 ((j.val : ℤ) - (i.val : ℤ)) t).re := by
        intro w'
        rw [hsq, ← Complex.re_ofReal_mul]; congr 1
        rw [star_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, fourier_one_conj, neg_neg,
          show (j.val : ℤ) - (i.val : ℤ) = -(i.val : ℤ) + (j.val : ℤ) by ring, fourier_add]
        push_cast; ring
      simp_rw [hsub]
      rw [← Complex.re_sum]; congr 1
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]; congr 1
      rw [← Complex.ofReal_sum, Plaw_expect_pair s
        ⟨d * i.val, Nat.mul_lt_mul_of_pos_left i.isLt hd_pos⟩
        ⟨d * j.val, Nat.mul_lt_mul_of_pos_left j.isLt hd_pos⟩]
      congr 2; push_cast; ring
    rw [hL_eq, hR_eq]
    rw [← Plaw_expect_scale s d L (fun w =>
      ‖∑ j : Fin L, (bval (w j) : ℂ) * @fourier 1 (-(j.val : ℤ)) t‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w' _ => ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsum := Plaw_cast s (d * L) (one_dvd d) w' 0
    have h0 : (default : ZMod 1) = 0 := Subsingleton.elim _ _
    have hcast : ∀ r : ZMod d, ZMod.castHom (one_dvd d) (ZMod 1) r = 0 := fun _ => Subsingleton.elim _ _
    simp_rw [hcast, if_true] at hsum
    rw [← hsum]
    exact Finset.single_le_sum (fun r _ => Plaw_nonneg s (d * L) d w' r) (Finset.mem_univ (0 : ZMod d))
  have hlimL : Tendsto (fun L => ∫ x, g L (x - t) ∂μ) atTop (nhds (μ {t}).toReal) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
      (fun L => (continuous_const.mul ((continuous_finsetSum (Finset.range L) fun j _ =>
        map_continuous (@fourier 1 (j : ℤ))).comp (continuous_id.sub continuous_const) |>.norm.pow 2)).aestronglyMeasurable)
      (integrable_const _)
      (fun L => by
        by_cases hL : 1 ≤ L
        · exact ae_of_all μ fun x => by
            change ‖g L (x - t)‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg L _)]; exact hg_le_one L _ hL
        · exact ae_of_all μ fun x => by simp [show L = 0 by omega, g])
      (ae_of_all μ fun x => hg_tendsto (x - t))
    have heq : ∫ x : Tcircle, (if x - t = 0 then (1 : ℝ) else 0) ∂μ = (μ {t}).toReal := by
      have : (fun x : Tcircle => if x - t = 0 then (1 : ℝ) else 0) =
          ({t} : Set Tcircle).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x = t <;> simp [hx, sub_eq_zero]
      rw [this, show (fun _ : Tcircle => (1 : ℝ)) = 1 from rfl,
        integral_indicator_one (measurableSet_singleton t), Measure.real_def]
    rwa [heq] at h
  have hlimR : Tendsto (fun L => (d : ℝ) * ∫ x, g L (d • x - t) ∂μ) atTop
      (nhds ((d : ℝ) * (μ (Tmul d ⁻¹' {t})).toReal)) := by
    refine Tendsto.const_mul (d : ℝ) ?_
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
      (fun L => (continuous_const.mul ((continuous_finsetSum (Finset.range L) fun j _ =>
        map_continuous (@fourier 1 (j : ℤ))).comp ((continuous_nsmul d).sub continuous_const) |>.norm.pow 2)).aestronglyMeasurable)
      (integrable_const _)
      (fun L => by
        by_cases hL : 1 ≤ L
        · exact ae_of_all μ fun x => by
            change ‖g L (d • x - t)‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg L _)]; exact hg_le_one L _ hL
        · exact ae_of_all μ fun x => by simp [show L = 0 by omega, g])
      (ae_of_all μ fun x => hg_tendsto (d • x - t))
    have heq : ∫ x : Tcircle, (if d • x - t = 0 then (1 : ℝ) else 0) ∂μ = (μ (Tmul d ⁻¹' {t})).toReal := by
      have : (fun x : Tcircle => if d • x - t = 0 then (1 : ℝ) else 0) =
          (Tmul d ⁻¹' {t}).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : d • x = t <;> simp [Tmul, hx, sub_eq_zero]
      rw [this, show (fun _ : Tcircle => (1 : ℝ)) = 1 from rfl,
        integral_indicator_one ((Tmul_measurable d) (measurableSet_singleton t)), Measure.real_def]
    rwa [heq] at h
  exact le_of_tendsto_of_tendsto hlimL hlimR (eventually_atTop.mpr ⟨1, hstep⟩)

def IsRatT (t : Tcircle) : Prop := ∃ q : ℕ, 1 ≤ q ∧ q • t = 0

lemma isRatT_zero : IsRatT 0 := ⟨1, le_rfl, by simp⟩

lemma rat_preimg_disjoint {t : Tcircle} (ht : ¬ IsRatT t) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    Disjoint (Tmul d₁ ⁻¹' {t}) (Tmul d₂ ⁻¹' {t}) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : d₁ • x = t := hx₁
  have h2 : d₂ • x = t := hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (d₂ - d₁) • x = 0 := by
      have : (d₂ - d₁) • x + d₁ • x = d₂ • x := by rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
      rw [h1, h2] at this
      exact add_right_cancel (b := t) (by simpa using this)
    refine ht ⟨d₂ - d₁, by omega, ?_⟩
    rw [← h1, smul_comm, hsub, smul_zero]
  · have hsub : (d₁ - d₂) • x = 0 := by
      have : (d₁ - d₂) • x + d₂ • x = d₁ • x := by rw [← add_nsmul, Nat.sub_add_cancel hgt.le]
      rw [h1, h2] at this
      exact add_right_cancel (b := t) (by simpa using this)
    refine ht ⟨d₁ - d₂, by omega, ?_⟩
    rw [← h1, smul_comm, hsub, smul_zero]

lemma atom_irrational_eq_zero (s : ℕ → Bool) (μ : Measure Tcircle) [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ))
    {t : Tcircle} (ht : ¬ IsRatT t) : (μ {t}).toReal = 0 := by
  have hle : ∀ M : ℕ, (μ {t}).toReal * Hsum M ≤ 1 := by
    intro M
    calc (μ {t}).toReal * Hsum M
        = ∑ k ∈ Finset.range M, (μ {t}).toReal / ((k + 1 : ℕ) : ℝ) := by
          unfold Hsum; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ k ∈ Finset.range M, (μ (Tmul (k + 1) ⁻¹' {t})).toReal := by
          refine Finset.sum_le_sum fun k _ => ?_
          haveI : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
          have := atom_lift s μ hF (k + 1) t
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
          linarith
      _ = (μ (⋃ k ∈ Finset.range M, Tmul (k + 1) ⁻¹' {t})).toReal := by
          rw [measure_biUnion_finset]
          · rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
          · intro a _ b _ hab
            dsimp only [Function.onFun]
            exact rat_preimg_disjoint ht (Nat.succ_pos a) (Nat.succ_pos b) (by omega)
          · intro k _
            exact (Tmul_measurable (k + 1)) (measurableSet_singleton t)
      _ ≤ (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp
  by_contra hne
  have hpos : 0 < (μ {t}).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp Hsum_tendsto_atTop (2 / (μ {t}).toReal)
  have hM' : 2 / (μ {t}).toReal ≤ Hsum M := hM M le_rfl
  have hbig : 2 ≤ (μ {t}).toReal * Hsum M := by
    have := mul_le_mul_of_nonneg_left hM' hpos.le
    rwa [mul_div_cancel₀ 2 hpos.ne'] at this
  linarith [hle M]

noncomputable def ratSet (q : ℕ) : Finset Tcircle :=
  ((Finset.range q).filter (fun a => Nat.Coprime a q)).image
    (fun a : ℕ => (((a : ℝ) / (q : ℝ)) : Tcircle))

lemma addOrderOf_rat_mk {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    addOrderOf (((a : ℝ) / (q : ℝ)) : Tcircle) = q := by
  have hq0 : q ≠ 0 := by omega
  have hzero : q • (((a : ℝ) / (q : ℝ)) : Tcircle) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      show (q : ℝ) * ((a : ℝ) / (q : ℝ)) = (a : ℝ) by field_simp,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨a, by simp⟩
  have hdvd : ∀ m : ℕ, m • (((a : ℝ) / (q : ℝ)) : Tcircle) = 0 → q ∣ m := by
    intro m hm
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff] at hm
    obtain ⟨k, hk⟩ := hm
    simp only [zsmul_eq_mul, mul_one] at hk
    have hmul : (m : ℝ) * (a : ℝ) = (k : ℝ) * (q : ℝ) := by
      have : (q : ℝ) ≠ 0 := by positivity
      field_simp at hk; linarith
    have hint : (m * a : ℤ) = k * q := by exact_mod_cast hmul
    have hdvdZ : (q : ℤ) ∣ (m * a : ℤ) := ⟨k, by linarith⟩
    have hdvdN : q ∣ m * a := Int.ofNat_dvd.mp (by simpa using hdvdZ)
    exact hcop.symm.dvd_of_dvd_mul_right hdvdN
  exact Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero hzero)
    (hdvd _ (addOrderOf_nsmul_eq_zero _))

lemma mem_ratSet_iff {q : ℕ} (hq : 1 ≤ q) (t : Tcircle) :
    t ∈ ratSet q ↔ addOrderOf t = q := by
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact addOrderOf_rat_mk hq (Finset.mem_filter.mp ha).2
  · intro hord
    induction t using QuotientAddGroup.induction_on with
    | H r =>
      have hzero : q • (r : Tcircle) = 0 := hord ▸ addOrderOf_nsmul_eq_zero _
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff] at hzero
      obtain ⟨k, hk⟩ := hzero
      simp only [zsmul_eq_mul, mul_one] at hk
      let a : ℕ := (k % (q : ℤ)).toNat
      have ha_lt : a < q := by
        have h1 : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (by omega)
        have h2 : k % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos k (by omega)
        omega
      have heq_t : (r : Tcircle) = (((a : ℝ) / (q : ℝ)) : Tcircle) := by
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        have hr_eq : r = (k : ℝ) / (q : ℝ) := by field_simp; linarith
        have hk_eq : k = (a : ℤ) + (q : ℤ) * (k / (q : ℤ)) := by
          have := Int.emod_add_mul_ediv k q
          have hnn : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (by omega)
          omega
        rw [hr_eq, show (k : ℝ) / (q : ℝ) = (a : ℝ) / (q : ℝ) + ((k / (q : ℤ) : ℤ) : ℝ) by
          have : (k : ℝ) = (a : ℝ) + (q : ℝ) * ((k / (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hk_eq
          rw [this]; field_simp]
        rw [QuotientAddGroup.eq]
        refine ⟨-(k / (q : ℤ)), ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; ring
      rw [heq_t]
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ?_⟩, rfl⟩
      rw [heq_t] at hord
      let g := Nat.gcd a q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
      have hsub_zero : (q / g) • (((a : ℝ) / (q : ℝ)) : Tcircle) = 0 := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff]
        refine ⟨(a / g : ℕ), ?_⟩
        have ha_g : g ∣ a := Nat.gcd_dvd_left a q
        have hq_g : g ∣ q := Nat.gcd_dvd_right a q
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        have hg0 : (g : ℝ) ≠ 0 := by positivity
        simp only [zsmul_eq_mul, mul_one, Int.cast_natCast]
        have h1 : (q / g : ℕ) * a = q * (a / g : ℕ) := by
          calc (q / g) * a = (q / g) * (g * (a / g)) := by rw [Nat.mul_div_cancel' ha_g]
            _ = (g * (q / g)) * (a / g) := by ring
            _ = q * (a / g) := by rw [Nat.mul_div_cancel' hq_g]
        have h1r : ((q / g : ℕ) : ℝ) * (a : ℝ) = (q : ℝ) * ((a / g : ℕ) : ℝ) := by exact_mod_cast h1
        field_simp; linarith
      have hdvd : q ∣ q / g := by
        have h := addOrderOf_dvd_of_nsmul_eq_zero hsub_zero
        rwa [hord] at h
      have hle : q ≤ q / g := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a q)) hg_pos) hdvd
      have hg1 : g = 1 := by
        by_contra hne
        have : 2 ≤ g := by omega
        have : q / g < q := Nat.div_lt_self (by omega) (by omega)
        omega
      exact hg1

lemma ratSet_disjoint {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hne : q₁ ≠ q₂) :
    Disjoint (ratSet q₁) (ratSet q₂) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  have := (mem_ratSet_iff hq₁ t).mp h1
  have := (mem_ratSet_iff hq₂ t).mp h2
  omega

lemma isRatT_iff_exists_ratSet (t : Tcircle) :
    IsRatT t ↔ ∃ q : ℕ, 1 ≤ q ∧ t ∈ ratSet q := by
  constructor
  · intro ⟨q, hq, hqt⟩
    have hpos : 0 < addOrderOf t :=
      addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q, by omega, hqt⟩)
    exact ⟨addOrderOf t, hpos, (mem_ratSet_iff hpos t).mpr rfl⟩
  · intro ⟨q, hq, ht⟩
    exact ⟨q, hq, (mem_ratSet_iff hq t).mp ht ▸ addOrderOf_nsmul_eq_zero t⟩

lemma ratSet_one : ratSet 1 = {0} := by
  ext t; rw [mem_ratSet_iff le_rfl, Finset.mem_singleton]
  exact ⟨fun h => by simpa [h] using addOrderOf_nsmul_eq_zero t,
    fun h => by subst h; exact addOrderOf_zero⟩

lemma card_ratSet {q : ℕ} (hq : 1 ≤ q) : (ratSet q).card = Nat.totient q := by
  unfold ratSet
  rw [Finset.card_image_of_injOn]
  · rw [Nat.totient_eq_card_coprime]
    refine congrArg Finset.card ?_
    ext a; simp [Nat.coprime_comm]
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    rw [QuotientAddGroup.eq] at heq
    obtain ⟨k, hk⟩ := heq
    simp only [zsmul_eq_mul, mul_one] at hk
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hsub : (a₂ : ℝ) - (a₁ : ℝ) = (k : ℝ) * (q : ℝ) := by field_simp at hk; linarith
    have hint : (a₂ : ℤ) - (a₁ : ℤ) = k * q := by exact_mod_cast hsub
    have hk0 : k = 0 := by nlinarith
    subst hk0; simp at hint; omega

lemma ratSet_smul_mem {q m : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime m q)
    {t : Tcircle} (ht : t ∈ ratSet q) : m • t ∈ ratSet q := by
  rw [mem_ratSet_iff hq] at ht ⊢
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ((mem_ratSet_iff hq t).mpr ht)
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
    show (m : ℝ) * ((a : ℝ) / (q : ℝ)) = ((m * a : ℕ) : ℝ) / (q : ℝ) by push_cast; ring]
  exact addOrderOf_rat_mk hq (hcop.mul_left (Finset.mem_filter.mp ha).2)

noncomputable def atomW (μ : Measure Tcircle) (q : ℕ) : ℝ :=
  ∑ t ∈ ratSet q, (μ {t}).toReal

lemma atomW_nonneg (μ : Measure Tcircle) (q : ℕ) : 0 ≤ atomW μ q :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

lemma atomW_one (μ : Measure Tcircle) : atomW μ 1 = (μ {0}).toReal := by
  simp [atomW, ratSet_one]

lemma atomW_mul_ge (s : ℕ → Bool) (μ : Measure Tcircle) [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ))
    {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hpf : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ q) :
    atomW μ q / (d : ℝ) ≤ atomW μ (q * d) := by
  haveI : NeZero d := ⟨by omega⟩
  have hqd : 1 ≤ q * d := Nat.mul_pos hq hd
  have hpre_sub : ∀ t ∈ ratSet q, ∀ x : Tcircle, d • x = t → x ∈ ratSet (q * d) := by
    intro t ht x hdx
    rw [mem_ratSet_iff hqd]
    have ht_ord : addOrderOf t = q := (mem_ratSet_iff hq t).mp ht
    have hzero : (q * d) • x = 0 := by
      rw [mul_comm, mul_nsmul, hdx, ← ht_ord, addOrderOf_nsmul_eq_zero]
    have hdvd1 : addOrderOf x ∣ q * d := addOrderOf_dvd_of_nsmul_eq_zero hzero
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    have hacop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq] at hdx
      obtain ⟨k, hk⟩ := hdx
      simp only [zsmul_eq_mul, mul_one] at hk
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hmul : (a : ℝ) - (d : ℝ) * (q : ℝ) * r = (k : ℝ) * (q : ℝ) := by
        field_simp at hk; linarith
      let num : ℤ := (a : ℤ) - k * (q : ℤ)
      have hr_eq : r = (num : ℝ) / ((q * d : ℕ) : ℝ) := by
        push_cast [num]; field_simp; linarith
      let b : ℕ := (num % ((q * d : ℕ) : ℤ)).toNat
      have hnum_eq : num = (b : ℤ) + ((q * d : ℕ) : ℤ) * (num / ((q * d : ℕ) : ℤ)) := by
        have h1 := Int.emod_add_mul_ediv num (q * d)
        have h2 : 0 ≤ num % ((q * d : ℕ) : ℤ) := Int.emod_nonneg num (by positivity)
        have h3 : (b : ℤ) = num % ((q * d : ℕ) : ℤ) := Int.toNat_of_nonneg h2
        rw [h3]
        exact (Int.emod_add_mul_ediv num (q * d)).symm
      have hb_eq : (r : Tcircle) = (((b : ℝ) / ((q * d : ℕ) : ℝ)) : Tcircle) := by
        have hqd0 : ((q * d : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hr_eq, show (num : ℝ) / ((q * d : ℕ) : ℝ) =
            (b : ℝ) / ((q * d : ℕ) : ℝ) + ((num / ((q * d : ℕ) : ℤ) : ℤ) : ℝ) by
          have : (num : ℝ) = (b : ℝ) + ((q * d : ℕ) : ℝ) * ((num / ((q * d : ℕ) : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast hnum_eq
          rw [this]; field_simp]
        rw [QuotientAddGroup.eq]
        exact ⟨-(num / ((q * d : ℕ) : ℤ)), by simp [zsmul_eq_mul, Int.cast_neg]⟩
      have hbcop : Nat.Coprime b (q * d) := by
        by_contra hnc
        have hgcd : Nat.gcd b (q * d) ≠ 1 := hnc
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd
        have hpb : p ∣ b := hpdvd.trans (Nat.gcd_dvd_left b (q * d))
        have hpqd : p ∣ q * d := hpdvd.trans (Nat.gcd_dvd_right b (q * d))
        have hpq : p ∣ q := by
          rcases hp.dvd_mul.mp hpqd with h | h
          · exact h
          · exact hpf p hp h
        have hpnum : (p : ℤ) ∣ num := by
          rw [hnum_eq]
          exact dvd_add (Int.ofNat_dvd.mpr hpb) (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpqd) _)
        have hpa : (p : ℤ) ∣ (a : ℤ) := by
          have : (a : ℤ) = num + k * (q : ℤ) := by dsimp [num]; ring
          rw [this]
          exact dvd_add hpnum (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpq) _)
        have hpaN : p ∣ a := Int.ofNat_dvd.mp hpa
        exact hp.not_dvd_one (hacop ▸ Nat.dvd_gcd hpaN hpq)
      rw [hb_eq]
      exact addOrderOf_rat_mk hqd hbcop
  have hpre_fin : ∀ t ∈ ratSet q,
      (μ (Tmul d ⁻¹' {t})).toReal = ∑ x ∈ (ratSet (q * d)).filter (fun x => d • x = t), (μ {x}).toReal := by
    intro t ht
    have hset : Tmul d ⁻¹' {t} = (↑((ratSet (q * d)).filter (fun x => d • x = t)) : Set Tcircle) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter, Tmul]
      exact ⟨fun h => ⟨hpre_sub t ht x h, h⟩, fun h => h.2⟩
    rw [hset]
    have hbi : (↑((ratSet (q * d)).filter (fun x => d • x = t)) : Set Tcircle) =
        ⋃ x ∈ (ratSet (q * d)).filter (fun x => d • x = t), ({x} : Set Tcircle) := by
      ext x; simp
    rw [hbi, measure_biUnion_finset]
    · rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    · intro x _ y _ hxy
      dsimp only [Function.onFun]; exact Set.disjoint_singleton.mpr hxy
    · intro x _; exact measurableSet_singleton x
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
  calc atomW μ q = ∑ t ∈ ratSet q, (μ {t}).toReal := rfl
    _ ≤ ∑ t ∈ ratSet q, (d : ℝ) * (μ (Tmul d ⁻¹' {t})).toReal :=
        Finset.sum_le_sum fun t _ => atom_lift s μ hF d t
    _ = (d : ℝ) * ∑ t ∈ ratSet q,
          ∑ x ∈ (ratSet (q * d)).filter (fun x => d • x = t), (μ {x}).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => by rw [hpre_fin t ht]
    _ ≤ (d : ℝ) * ∑ x ∈ ratSet (q * d), (μ {x}).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hdisj : Set.PairwiseDisjoint (↑(ratSet q) : Set Tcircle)
            (fun t => (ratSet (q * d)).filter (fun x => d • x = t)) := by
          intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.sum_biUnion hdisj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
        intro x hx
        obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hxt).1
    _ = atomW μ (q * d) * (d : ℝ) := by unfold atomW; ring

/-! ### Uniformity on `ratSet q` without Dirichlet's theorem (Appendix A) -/

set_option maxHeartbeats 400000 in
lemma atom_uniform_step (s : ℕ → Bool) (μ : Measure Tcircle) [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ))
    {q : ℕ} (hq : 2 ≤ q) (u : ZMod q) (hu : IsUnit u) (t : Tcircle) (ht : t ∈ ratSet q)
    (hlt : (μ {u.val • t}).toReal < (μ {t}).toReal) :
    ∃ B : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ZMod q) = u) →
      ∑ p ∈ S, (p : ℝ)⁻¹ ≤ B := by
  by_contra hnb
  push Not at hnb
  have hpick : ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = u ∧
      ∀ h ∈ Finset.Icc 1 (i + 1), |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)| ≤ 1 / ((i + 1 : ℕ) : ℝ) := by
    intro i
    classical
    let ε : ℝ := 1 / ((i + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    let Bexc : ℝ := ∑ h ∈ Finset.Icc 1 (i + 1), 4 * ((h : ℝ) + 1) * Real.log 2 / ε ^ 2
    obtain ⟨S, hS, hSgt⟩ := hnb Bexc
    let Sbad : Finset ℕ := (Finset.Icc 1 (i + 1)).biUnion (fun h =>
      S.filter fun p : ℕ => ε < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|)
    have hbad_le : ∑ p ∈ Sbad, (p : ℝ)⁻¹ ≤ Bexc := by
      have hbiU : ∀ (A : Finset ℕ) (g : ℕ → Finset ℕ),
          ∑ p ∈ A.biUnion g, (p : ℝ)⁻¹ ≤ ∑ h ∈ A, ∑ p ∈ g h, (p : ℝ)⁻¹ := by
        intro A g
        induction A using Finset.induction_on with
        | empty => simp
        | @insert a A ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := g a) (s₂ := A.biUnion g) (f := fun p : ℕ => (p : ℝ)⁻¹)
          have hnn : 0 ≤ ∑ p ∈ g a ∩ A.biUnion g, (p : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
          linarith
      calc ∑ p ∈ Sbad, (p : ℝ)⁻¹
          ≤ ∑ h ∈ Finset.Icc 1 (i + 1),
              ∑ p ∈ S.filter (fun p : ℕ => ε < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|), (p : ℝ)⁻¹ :=
            hbiU _ _
        _ ≤ Bexc := Finset.sum_le_sum fun h hh =>
            prime_corr_exc_sum s (Finset.mem_Icc.mp hh).1 hε _ fun p hp =>
              ⟨(hS p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
    have hne : (S \ Sbad).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : S ⊆ Sbad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) hsub (fun _ _ _ => by positivity)
      linarith
    obtain ⟨p, hp⟩ := hne
    have ⟨hpS, hpnb⟩ := Finset.mem_sdiff.mp hp
    refine ⟨p, (hS p hpS).1, (hS p hpS).2, fun h hh => ?_⟩
    by_contra hgt; push Not at hgt
    exact hpnb (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨hpS, hgt⟩⟩)
  choose ℓ hℓ_pr hℓ_mod hℓ_corr using hpick
  have hconv : ∀ n : ℤ, Tendsto (fun i => ∫ x, @fourier 1 n x ∂(μ.map (Tmul (ℓ i))))
      atTop (nhds (∫ x, @fourier 1 n x ∂μ)) := by
    intro n
    simp_rw [integral_fourier_map_Tmul, hF]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨I, hI⟩ := exists_nat_gt (1 / δ)
      refine eventually_atTop.mpr ⟨max I n.natAbs, fun i hi => ?_⟩
      have h1 : n.natAbs ∈ Finset.Icc 1 (i + 1) :=
        Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn, by omega⟩
      have hbd := hℓ_corr i n.natAbs h1
      have heq_abs : |corr s ((ℓ i : ℤ) * n) - corr s n| =
          |corr s ((ℓ i : ℤ) * (n.natAbs : ℤ)) - corr s (n.natAbs : ℤ)| := by
        rcases Int.natAbs_eq n with hpos | hneg
        · rw [← hpos]
        · have hna : corr s n = corr s (n.natAbs : ℤ) := by
            conv_lhs => rw [hneg]
            rw [corr_neg]
          have h1m : corr s ((ℓ i : ℤ) * n) = corr s ((ℓ i : ℤ) * (n.natAbs : ℤ)) := by
            have heq_m : (ℓ i : ℤ) * n = -((ℓ i : ℤ) * (n.natAbs : ℤ)) := by
              calc (ℓ i : ℤ) * n = (ℓ i : ℤ) * (-(n.natAbs : ℤ)) := congrArg _ hneg
                _ = -((ℓ i : ℤ) * (n.natAbs : ℤ)) := by ring
            rw [heq_m, corr_neg]
          rw [h1m, hna]
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, heq_abs]
      calc |corr s ((ℓ i : ℤ) * (n.natAbs : ℤ)) - corr s (n.natAbs : ℤ)|
          ≤ 1 / ((i + 1 : ℕ) : ℝ) := hbd
        _ < δ := by
            have hI' : 1 / δ < ((i + 1 : ℕ) : ℝ) := lt_of_lt_of_le hI (by exact_mod_cast (by omega : I ≤ i + 1))
            exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (i + 1 : ℕ))).mpr
              (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hI')
  haveI : ∀ i, IsProbabilityMeasure (μ.map (Tmul (ℓ i))) := fun i =>
    Measure.isProbabilityMeasure_map (Tmul_measurable (ℓ i)).aemeasurable
  have hge := singleton_le_of_weak_tendsto (fun i => μ.map (Tmul (ℓ i))) μ hconv (u.val • t) (fun i => by
    have hsm : ℓ i • t = u.val • t := by
      have ht_ord : q • t = 0 := (mem_ratSet_iff (by omega) t).mp ht ▸ addOrderOf_nsmul_eq_zero t
      have hmod : ℓ i % q = u.val := by
        have := congrArg ZMod.val (hℓ_mod i)
        simpa [ZMod.val_natCast] using this
      conv_lhs => rw [show ℓ i = q * (ℓ i / q) + ℓ i % q from (Nat.div_add_mod _ _).symm]
      rw [add_nsmul, mul_nsmul, ht_ord, nsmul_zero, zero_add, hmod]
    have hsub : ({t} : Set Tcircle) ⊆ Tmul (ℓ i) ⁻¹' {u.val • t} := by
      intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; exact hsm
    rw [Measure.map_apply (Tmul_measurable (ℓ i)) (measurableSet_singleton _)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  linarith

lemma atom_uniform (s : ℕ → Bool) (μ : Measure Tcircle) [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ))
    {q : ℕ} (hq : 2 ≤ q) {t₁ t₂ : Tcircle} (h1 : t₁ ∈ ratSet q) (h2 : t₂ ∈ ratSet q) :
    (μ {t₁}).toReal = (μ {t₂}).toReal := by
  haveI : NeZero q := ⟨by omega⟩
  have hle_dir : ∀ {x y : Tcircle}, x ∈ ratSet q → y ∈ ratSet q →
      (μ {x}).toReal ≤ (μ {y}).toReal := by
    intro x y hx hy
    let Eq : Set ℕ := {p : ℕ | p.Prime ∧ ¬ p ∣ q ∧
      ∃ t ∈ ratSet q, (μ {p • t}).toReal < (μ {t}).toReal}
    let badU : Finset (ZMod q) := Finset.univ.filter fun u =>
      IsUnit u ∧ ∃ t ∈ ratSet q, (μ {u.val • t}).toReal < (μ {t}).toReal
    have hbad_bound : ∀ u ∈ badU, ∃ B : ℝ, ∀ S : Finset ℕ,
        (∀ p ∈ S, p.Prime ∧ (p : ZMod q) = u) → ∑ p ∈ S, (p : ℝ)⁻¹ ≤ B := by
      intro u hu
      obtain ⟨_, hunit, t, ht, hlt⟩ := Finset.mem_filter.mp hu
      exact atom_uniform_step s μ hF hq u hunit t ht hlt
    choose Bf hBf using fun u : badU => hbad_bound u.1 u.2
    let Btot : ℝ := ∑ u : badU, max (Bf u) 0
    have hEq_bound : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ Eq) → ∑ p ∈ S, (p : ℝ)⁻¹ ≤ Btot := by
      intro S hS
      have hsub : S ⊆ badU.biUnion (fun u => S.filter fun p => (p : ZMod q) = u) := by
        intro p hp
        obtain ⟨hp_pr, hp_ndvd, t, ht, hlt⟩ := hS p hp
        have hunit : IsUnit (p : ZMod q) :=
          (ZMod.isUnit_iff_coprime p q).mpr (hp_pr.coprime_iff_not_dvd.mpr hp_ndvd)
        have hsm : (p : ZMod q).val • t = p • t := by
          have ht_ord : q • t = 0 := (mem_ratSet_iff (by omega) t).mp ht ▸ addOrderOf_nsmul_eq_zero t
          rw [ZMod.val_natCast]
          conv_rhs => rw [show p = q * (p / q) + p % q from (Nat.div_add_mod _ _).symm]
          rw [add_nsmul, mul_nsmul, ht_ord, nsmul_zero, zero_add]
        refine Finset.mem_biUnion.mpr ⟨(p : ZMod q),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunit, t, ht, by rwa [hsm]⟩,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hdisj : Set.PairwiseDisjoint (↑badU : Set (ZMod q))
          (fun u => S.filter fun p : ℕ => (p : ZMod q) = u) := by
        intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc ∑ p ∈ S, (p : ℝ)⁻¹
          ≤ ∑ p ∈ badU.biUnion (fun u => S.filter fun p : ℕ => (p : ZMod q) = u), (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) hsub fun _ _ _ => by positivity
        _ = ∑ u ∈ badU, ∑ p ∈ S.filter (fun p : ℕ => (p : ZMod q) = u), (p : ℝ)⁻¹ :=
            Finset.sum_biUnion hdisj
        _ ≤ ∑ u ∈ badU, max (if h : u ∈ badU then Bf ⟨u, h⟩ else 0) 0 := by
            refine Finset.sum_le_sum fun u hu => ?_
            simp only [dif_pos hu]
            exact (hBf ⟨u, hu⟩ _ fun p hp =>
              ⟨(hS p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩).trans (le_max_left _ _)
        _ = Btot := by
            dsimp [Btot]; symm
            refine Finset.sum_bij (fun u _ => u.1) (fun u _ => u.2)
              (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
              (fun u _ => by simp [u.2])
    have htail : ∀ δ : ℝ, 0 < δ → ∃ y : ℕ, ∀ S : Finset ℕ,
        (∀ p ∈ S, p ∈ Eq ∧ y < p) → ∑ p ∈ S, (p : ℝ)⁻¹ < δ := by
      intro δ hδ
      let Vals : Set ℝ := {v | ∃ S : Finset ℕ, (∀ p ∈ S, p ∈ Eq) ∧ v = ∑ p ∈ S, (p : ℝ)⁻¹}
      have hne : Vals.Nonempty := ⟨0, ∅, by simp⟩
      have hbdd : BddAbove Vals := ⟨Btot, fun v ⟨S, hS, hv⟩ => hv ▸ hEq_bound S hS⟩
      obtain ⟨v, ⟨S₀, hS₀, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne (show sSup Vals - δ < sSup Vals by linarith)
      refine ⟨S₀.sup id, fun S hS => ?_⟩
      have hdisj : Disjoint S₀ S := Finset.disjoint_left.mpr fun p hp0 hp =>
        not_lt.mpr (Finset.le_sup (f := id) hp0) (hS p hp).2
      have hmem : (∑ p ∈ S₀ ∪ S, (p : ℝ)⁻¹) ∈ Vals :=
        ⟨S₀ ∪ S, fun p hp => (Finset.mem_union.mp hp).elim (hS₀ p) (fun h => (hS p h).1), rfl⟩
      have hle : (∑ p ∈ S₀, (p : ℝ)⁻¹) + ∑ p ∈ S, (p : ℝ)⁻¹ ≤ sSup Vals := by
        rw [← Finset.sum_union hdisj]; exact le_csSup hbdd hmem
      linarith
    obtain ⟨y0, hy_tail⟩ := htail (1 / 2) (by norm_num)
    let Psmall := (Finset.range (y0 + 1)).filter fun p => p ∈ Eq
    let Qs : ℕ := ∏ p ∈ Psmall, p
    have hQs_pos : 0 < Qs := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
    have hcop_qQs : Nat.Coprime q Qs :=
      Nat.Coprime.prod_right fun p hp =>
        ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2.2.1).symm
    obtain ⟨a₁, ha₁, hx_eq⟩ := Finset.mem_image.mp hx
    obtain ⟨a₂, ha₂, hy_eq⟩ := Finset.mem_image.mp hy
    have hcop₁ : Nat.Coprime a₁ q := (Finset.mem_filter.mp ha₁).2
    have hcop₂ : Nat.Coprime a₂ q := (Finset.mem_filter.mp ha₂).2
    let u₁ : (ZMod q)ˣ := (ZMod.isUnit_iff_coprime a₁ q).mpr hcop₁ |>.unit
    let a : ℕ := ((a₂ : ZMod q) * ((u₁⁻¹ : (ZMod q)ˣ) : ZMod q)).val
    have ha_mod : (a : ZMod q) * (a₁ : ZMod q) = (a₂ : ZMod q) := by
      dsimp [a]; rw [ZMod.natCast_zmod_val, mul_assoc]
      have : ((u₁⁻¹ : (ZMod q)ˣ) : ZMod q) * (a₁ : ZMod q) = 1 := Units.inv_mul u₁
      rw [this, mul_one]
    have ha_cop : Nat.Coprime a q := by
      rw [← ZMod.isUnit_iff_coprime]
      have hu2 : IsUnit (a₂ : ZMod q) := (ZMod.isUnit_iff_coprime a₂ q).mpr hcop₂
      rw [show (a : ZMod q) = (a₂ : ZMod q) * ((u₁⁻¹ : (ZMod q)ˣ) : ZMod q) by
        dsimp [a]; exact ZMod.natCast_zmod_val _]
      exact hu2.mul (Units.isUnit u₁⁻¹)
    let crt := Nat.chineseRemainder hcop_qQs a 1
    let Q := q * Qs
    have hQ_pos : 0 < Q := Nat.mul_pos (by omega) hQs_pos
    let A := crt.val + Q
    have hA_pos : 1 ≤ A := by omega
    have hA_q : A ≡ a [MOD q] := by
      have h1 : crt.val ≡ a [MOD q] := crt.property.1
      rw [Nat.ModEq] at h1 ⊢
      dsimp only [A, Q]; simp [Nat.add_mul_mod_self_left, h1]
    have hA_Qs : A ≡ 1 [MOD Qs] := by
      have h1 : crt.val ≡ 1 [MOD Qs] := crt.property.2
      rw [Nat.ModEq] at h1 ⊢
      have hAQ : A = crt.val + Qs * q := by dsimp only [A, Q]; ring
      rw [hAQ]; simp [Nat.add_mul_mod_self_left, h1]
    obtain ⟨y', hy'⟩ := htail (1 / (8 * (Q : ℝ))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * ((y' + 1 : ℕ) : ℝ) + (A : ℝ) / (Q : ℝ) + 1)
    have hN_pos : 1 ≤ N := by
      have hnn : (0 : ℝ) ≤ 8 * ((y' + 1 : ℕ) : ℝ) + (A : ℝ) / (Q : ℝ) := by positivity
      have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by linarith) hN
      exact_mod_cast this.le
    let Z := A + N * Q
    let Plarge := (Finset.Ioc y0 Z).filter fun p => p ∈ Eq
    let Pbig := (Finset.Ioc y' Z).filter fun p => p ∈ Eq
    have hPlarge_card : (Plarge.card : ℝ) ≤ ((y' + 1 : ℕ) : ℝ) + (Z : ℝ) / (8 * (Q : ℝ)) := by
      have hsub : Plarge ⊆ Finset.range (y' + 1) ∪ Pbig := by
        intro p hp
        obtain ⟨hIoc, hpE⟩ := Finset.mem_filter.mp hp
        by_cases h : p < y' + 1
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Ioc.mp hIoc).2⟩, hpE⟩)
      have hbig : (Pbig.card : ℝ) ≤ (Z : ℝ) / (8 * (Q : ℝ)) := by
        have hsum_lt := hy' Pbig (fun p hp => ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1⟩)
        have hlow : (Pbig.card : ℝ) / (Z : ℝ) ≤ ∑ p ∈ Pbig, (p : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, show (Pbig.card : ℝ) * (Z : ℝ)⁻¹ = ∑ _p ∈ Pbig, (Z : ℝ)⁻¹ by
            simp [Finset.sum_const, nsmul_eq_mul]]
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 := (Finset.mem_filter.mp hp).2.1.pos
          have hpZ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
          exact inv_anti₀ (by positivity) (by exact_mod_cast hpZ)
        have hZpos : (0 : ℝ) < (Z : ℝ) := by positivity
        have hmul := (div_le_iff₀ hZpos).mp (hlow.trans hsum_lt.le)
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (Q : ℝ))]
        have h1 : (Pbig.card : ℝ) * (8 * (Q : ℝ)) ≤ (1 / (8 * (Q : ℝ)) * (Z : ℝ)) * (8 * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
        have h8Q0 : (8 * (Q : ℝ)) ≠ 0 := by positivity
        rwa [mul_right_comm, one_div_mul_cancel h8Q0, one_mul] at h1
      calc (Plarge.card : ℝ)
          ≤ ((Finset.range (y' + 1) ∪ Pbig).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((Finset.range (y' + 1)).card : ℝ) + (Pbig.card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
        _ ≤ ((y' + 1 : ℕ) : ℝ) + (Z : ℝ) / (8 * (Q : ℝ)) := by rw [Finset.card_range]; linarith
    let badK := Plarge.biUnion fun p => (Finset.range N).filter fun k => p ∣ A + k * Q
    have hbadK_le : ∀ p ∈ Plarge, (((Finset.range N).filter fun k => p ∣ A + k * Q).card : ℝ) ≤
        (N : ℝ) / (p : ℝ) + 1 := by
      intro p hp
      obtain ⟨hIoc, hp_pr, hp_ndvd, _⟩ := Finset.mem_filter.mp hp
      have hp_pos : 0 < p := hp_pr.pos
      haveI : NeZero p := ⟨hp_pos.ne'⟩
      have hp_nQs : ¬ p ∣ Qs := by
        intro hdvd
        obtain ⟨p', hp', hpp'⟩ := (hp_pr.prime.dvd_finset_prod_iff id).mp hdvd
        have hle_y : p' ≤ y0 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp').1; omega
        have heq_p : p = p' := (Nat.prime_dvd_prime_iff_eq hp_pr (Finset.mem_filter.mp hp').2.1).mp hpp'
        have := (Finset.mem_Ioc.mp hIoc).1; omega
      have hcop_pQ : Nat.Coprime p Q :=
        Nat.Coprime.mul_right (hp_pr.coprime_iff_not_dvd.mpr hp_ndvd) (hp_pr.coprime_iff_not_dvd.mpr hp_nQs)
      let uQ : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime Q p).mpr hcop_pQ.symm).unit
      let k₀ : ℕ := (-(A : ZMod p) * (uQ⁻¹ : ZMod p)).val
      have huniq : ∀ k, p ∣ A + k * Q → k % p = k₀ % p := by
        intro k hk
        have hz : ((A + k * Q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
        push_cast at hz
        have hk_eq : (k : ZMod p) = -(A : ZMod p) * (uQ⁻¹ : ZMod p) := by
          have h1 : (k : ZMod p) * (uQ : ZMod p) = -(A : ZMod p) := by
            change (k : ZMod p) * (Q : ZMod p) = -(A : ZMod p)
            linear_combination hz
          calc (k : ZMod p) = (k : ZMod p) * (uQ : ZMod p) * (uQ⁻¹ : ZMod p) := by
                rw [mul_assoc]; simp
            _ = -(A : ZMod p) * (uQ⁻¹ : ZMod p) := by rw [h1]
        have hval := congrArg ZMod.val hk_eq
        simpa [k₀, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)] using hval
      let Fk := (Finset.range N).filter fun k => p ∣ A + k * Q
      have hcard_le : Fk.card ≤ N / p + 1 := by
        have hinj : ∀ k ∈ Fk, k / p < N / p + 1 := fun k hk => by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have := Nat.div_le_div_right (le_of_lt this) (c := p)
          omega
        calc Fk.card ≤ (Finset.range (N / p + 1)).card := by
              refine Finset.card_le_card_of_injOn (fun k => k / p)
                (fun k hk => Finset.mem_range.mpr (hinj k hk)) ?_
              intro k₁ hk₁ k₂ hk₂ hdiv
              have hm1 := huniq k₁ (Finset.mem_filter.mp hk₁).2
              have hm2 := huniq k₂ (Finset.mem_filter.mp hk₂).2
              have h1 := Nat.div_add_mod k₁ p
              have h2 := Nat.div_add_mod k₂ p
              dsimp only at hdiv
              rw [← h1, ← h2, hdiv, hm1, hm2]
          _ = N / p + 1 := Finset.card_range _
      calc (Fk.card : ℝ) ≤ ((N / p + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ ≤ (N : ℝ) / (p : ℝ) + 1 := by
            push_cast
            have : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < p)).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
            linarith
    have hbadK_lt : (badK.card : ℝ) < (N : ℝ) := by
      have hsum_plarge : ∑ p ∈ Plarge, (p : ℝ)⁻¹ < 1 / 2 :=
        hy_tail Plarge fun p hp => ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1⟩
      calc (badK.card : ℝ)
          ≤ ∑ p ∈ Plarge, (((Finset.range N).filter fun k => p ∣ A + k * Q).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Plarge, ((N : ℝ) / (p : ℝ) + 1) := Finset.sum_le_sum hbadK_le
        _ = (N : ℝ) * (∑ p ∈ Plarge, (p : ℝ)⁻¹) + (Plarge.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
            simp only [div_eq_mul_inv]
        _ < (N : ℝ) * (1 / 2) + (((y' + 1 : ℕ) : ℝ) + (Z : ℝ) / (8 * (Q : ℝ))) := by
            have := mul_lt_mul_of_pos_left hsum_plarge (by positivity : (0 : ℝ) < N)
            linarith
        _ = (5 / 8 : ℝ) * (N : ℝ) + ((y' + 1 : ℕ) : ℝ) + (A : ℝ) / (8 * (Q : ℝ)) := by
            dsimp [Z]; push_cast
            have hQ0 : (Q : ℝ) ≠ 0 := by positivity
            field_simp; ring
        _ < (N : ℝ) := by
            have hA8 : (A : ℝ) / (8 * (Q : ℝ)) = (A : ℝ) / (Q : ℝ) / 8 := by ring
            have hN' : 8 * ((y' + 1 : ℕ) : ℝ) + (A : ℝ) / (Q : ℝ) + 1 < (N : ℝ) := hN
            have hy'nn : (0 : ℝ) ≤ ((y' + 1 : ℕ) : ℝ) := by positivity
            have hAQnn : (0 : ℝ) ≤ (A : ℝ) / (Q : ℝ) := by positivity
            rw [hA8]; linarith
    have hgood : (Finset.range N \ badK).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have : (N : ℝ) ≤ (badK.card : ℝ) := by
        simpa [Finset.card_range] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
      linarith
    obtain ⟨k, hk⟩ := hgood
    have ⟨hkN, hknb⟩ := Finset.mem_sdiff.mp hk
    let m : ℕ := A + k * Q
    have hm_pos : 0 < m := by omega
    have hm_le_Z : m ≤ Z := by
      have := Finset.mem_range.mp hkN
      exact Nat.add_le_add_left (Nat.mul_le_mul_right Q (le_of_lt this)) A
    have hm_mod : m ≡ a [MOD q] := by
      rw [Nat.ModEq] at hA_q ⊢
      have : m = A + q * (k * Qs) := by dsimp [m, Q]; ring
      rw [this]; simp [Nat.add_mul_mod_self_left, hA_q]
    have hm_cop : Nat.Coprime m q := by
      rw [← ZMod.isUnit_iff_coprime]
      have : (m : ZMod q) = (a : ZMod q) := (ZMod.natCast_eq_natCast_iff m a q).mpr hm_mod
      rw [this]; exact (ZMod.isUnit_iff_coprime a q).mpr ha_cop
    have hm_noE : ∀ p ∈ m.primeFactorsList, p ∉ Eq := by
      intro p hp hpE
      have hp_pr := Nat.prime_of_mem_primeFactorsList hp
      have hp_dvd := Nat.dvd_of_mem_primeFactorsList hp
      by_cases hpy : p ≤ y0
      · have hp_Ps : p ∈ Psmall := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpE⟩
        have hp_Qs : p ∣ Qs := Finset.dvd_prod_of_mem id hp_Ps
        have h1 : m ≡ 1 [MOD Qs] := by
          rw [Nat.ModEq] at hA_Qs ⊢
          have : m = A + Qs * (k * q) := by dsimp [m, Q]; ring
          rw [this]; simp [Nat.add_mul_mod_self_left, hA_Qs]
        have : p ∣ 1 := by
          have := h1.of_dvd hp_Qs
          rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hp_dvd] at this
          exact Nat.dvd_of_mod_eq_zero this.symm
        exact hp_pr.not_dvd_one this
      · have hp_le_Z : p ≤ Z := (Nat.le_of_dvd hm_pos hp_dvd).trans hm_le_Z
        have hp_Pl : p ∈ Plarge := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp_le_Z⟩, hpE⟩
        exact hknb (Finset.mem_biUnion.mpr ⟨p, hp_Pl, Finset.mem_filter.mpr ⟨hkN, hp_dvd⟩⟩)
    have hsm_eq : m • x = y := by
      rw [← hx_eq, ← hy_eq, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
        show (m : ℝ) * ((a₁ : ℝ) / (q : ℝ)) = ((m * a₁ : ℕ) : ℝ) / (q : ℝ) by push_cast; ring,
        QuotientAddGroup.eq]
      have hz : ((m * a₁ : ℕ) : ZMod q) = (a₂ : ZMod q) := by
        push_cast
        have : (m : ZMod q) = (a : ZMod q) := (ZMod.natCast_eq_natCast_iff m a q).mpr hm_mod
        rw [this, ha_mod]
      have hdvd : (q : ℤ) ∣ (a₂ : ℤ) - ((m * a₁ : ℕ) : ℤ) := by
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((m * a₁ : ℕ) : ℤ) (a₂ : ℤ) q).mp (by simpa using hz)
        exact this
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      have hcr : (a₂ : ℝ) - ((m * a₁ : ℕ) : ℝ) = (q : ℝ) * (c : ℝ) := by exact_mod_cast hc
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      field_simp; linarith
    have hlist_ge : ∀ (l : List ℕ) (t : Tcircle),
        (∀ p ∈ l, p.Prime ∧ ¬ p ∣ q ∧ p ∉ Eq) → t ∈ ratSet q →
        (μ {t}).toReal ≤ (μ {l.prod • t}).toReal := by
      intro l
      induction l with
      | nil => intro t _ _; simp
      | cons p ps ih =>
        intro t hl ht
        obtain ⟨hp_pr, hp_ndvd, hp_nE⟩ := hl p (List.mem_cons_self ..)
        have hstep1 : (μ {t}).toReal ≤ (μ {p • t}).toReal := by
          by_contra hc; push Not at hc
          exact hp_nE ⟨hp_pr, hp_ndvd, t, ht, hc⟩
        have hpt_mem : p • t ∈ ratSet q :=
          ratSet_smul_mem (by omega) (hp_pr.coprime_iff_not_dvd.mpr hp_ndvd) ht
        have hstep2 := ih (p • t) (fun r hr => hl r (List.mem_cons_of_mem p hr)) hpt_mem
        have hsmul : (p * ps.prod) • t = ps.prod • (p • t) := by
          rw [mul_nsmul, ← mul_nsmul, mul_comm p ps.prod, mul_nsmul]
        rw [List.prod_cons, hsmul]
        exact hstep1.trans hstep2
    have hres := hlist_ge m.primeFactorsList x (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactorsList hp,
        fun hdvd => (Nat.prime_of_mem_primeFactorsList hp).not_dvd_one
          (hm_cop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactorsList hp) hdvd),
        hm_noE p hp⟩) hx
    rw [Nat.prod_primeFactorsList hm_pos.ne', hsm_eq] at hres
    exact hres
  exact le_antisymm (hle_dir h1 h2) (hle_dir h2 h1)

lemma atom_eq_div_totient (s : ℕ → Bool) (μ : Measure Tcircle) [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ))
    {q : ℕ} (hq : 2 ≤ q) {t : Tcircle} (ht : t ∈ ratSet q) :
    (μ {t}).toReal = atomW μ q / (Nat.totient q : ℝ) := by
  have hsum : atomW μ q = (Nat.totient q : ℝ) * (μ {t}).toReal := by
    unfold atomW
    calc ∑ t' ∈ ratSet q, (μ {t'}).toReal
        = ∑ _t' ∈ ratSet q, (μ {t}).toReal :=
          Finset.sum_congr rfl fun t' ht' => atom_uniform s μ hF hq ht' ht
      _ = (Nat.totient q : ℝ) * (μ {t}).toReal := by
          rw [Finset.sum_const, nsmul_eq_mul, card_ratSet (by omega)]
  have hphi : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  rw [hsum, mul_div_cancel_left₀ _ hphi.ne']

/-! ### Elementary prime-pair sieve and continuous part (Appendix A) -/

def nthRoot10 (X : ℕ) : ℕ :=
  ((Finset.range (X + 1)).filter fun r => r ^ 10 ≤ X).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos X), by simp⟩⟩

lemma nthRoot10_pow_le (X : ℕ) : nthRoot10 X ^ 10 ≤ X := by
  have hm := Finset.max'_mem ((Finset.range (X + 1)).filter fun r => r ^ 10 ≤ X)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos X), by simp⟩⟩
  exact (Finset.mem_filter.mp hm).2

lemma lt_nthRoot10_succ_pow (X : ℕ) : X < (nthRoot10 X + 1) ^ 10 := by
  by_contra hc; push Not at hc
  have hle_X : nthRoot10 X + 1 ≤ X := by
    have : nthRoot10 X + 1 ≤ (nthRoot10 X + 1) ^ 10 := Nat.le_self_pow (by norm_num) _
    exact this.trans hc
  have hmem : nthRoot10 X + 1 ∈ (Finset.range (X + 1)).filter fun r => r ^ 10 ≤ X :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
  have := Finset.le_max' _ _ hmem
  change nthRoot10 X + 1 ≤ nthRoot10 X at this
  omega

lemma nthRoot10_ge_two {X : ℕ} (hX : 1024 ≤ X) : 2 ≤ nthRoot10 X := by
  have hmem : 2 ∈ (Finset.range (X + 1)).filter fun r => r ^ 10 ≤ X :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num; omega⟩
  exact Finset.le_max' _ _ hmem

lemma log_sq_le_1600_nthRoot10 {X : ℕ} (hX : 1024 ≤ X) :
    (Real.log (X : ℝ)) ^ 2 ≤ 1600 * (nthRoot10 X : ℝ) := by
  let R := nthRoot10 X
  have hR : 2 ≤ R := nthRoot10_ge_two hX
  let u := Nat.sqrt R
  let t := Nat.sqrt u
  have hu_le : u ^ 2 ≤ R := by simpa [sq] using Nat.sqrt_le R
  have hR_lt : R < (u + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt R
  have ht_le : t ^ 2 ≤ u := by simpa [sq] using Nat.sqrt_le u
  have hu_lt : u < (t + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt u
  have hR1_le : R + 1 ≤ (t + 1) ^ 4 := by
    have h1 : u + 1 ≤ (t + 1) ^ 2 := hu_lt
    calc R + 1 ≤ (u + 1) ^ 2 := hR_lt
      _ ≤ ((t + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (t + 1) ^ 4 := by ring
  have hX_le : X ≤ (t + 1) ^ 40 := by
    calc X ≤ (R + 1) ^ 10 := (lt_nthRoot10_succ_pow X).le
      _ ≤ ((t + 1) ^ 4) ^ 10 := Nat.pow_le_pow_left hR1_le 10
      _ = (t + 1) ^ 40 := by ring
  have hlog : Real.log (X : ℝ) ≤ 40 * (t : ℝ) := by
    have h1 : Real.log (X : ℝ) ≤ Real.log (((t + 1 : ℕ) : ℝ) ^ 40) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hX_le)
    rw [Real.log_pow] at h1
    have h2 : Real.log ((t : ℝ) + 1) ≤ (t : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      linarith
    push_cast at h1; linarith
  have ht2_le_R : t ^ 2 ≤ R := by
    calc t ^ 2 ≤ u := ht_le
      _ ≤ u ^ 2 := Nat.le_self_pow (by norm_num) u
      _ ≤ R := hu_le
  calc (Real.log (X : ℝ)) ^ 2
      ≤ (40 * (t : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) hlog 2
    _ = 1600 * ((t ^ 2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 1600 * (R : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast ht2_le_R) (by norm_num)

noncomputable def sieveW (t : ℕ) : ℝ :=
  ∏ ℓ ∈ (2 * t).primeFactors, ((1 - (ℓ : ℝ)⁻¹) ^ 2)⁻¹

lemma sieveW_ge_one (t : ℕ) : 1 ≤ sieveW t := by
  unfold sieveW
  have h1 : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
      1 ≤ ∏ ℓ ∈ S, ((1 - (ℓ : ℝ)⁻¹) ^ 2)⁻¹ := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert ℓ S hℓ ih =>
      intro hSp
      rw [Finset.prod_insert hℓ]
      have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hSp ℓ (Finset.mem_insert_self ℓ S)).two_le
      have hpos : 0 < 1 - (ℓ : ℝ)⁻¹ := by
        have : (ℓ : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
        linarith
      have hle1 : (1 - (ℓ : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ ℓ)]
      have hf : 1 ≤ ((1 - (ℓ : ℝ)⁻¹) ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hpos 2)).mpr hle1
      have hih := ih fun r hr => hSp r (Finset.mem_insert_of_mem hr)
      nlinarith
  exact h1 _ fun _ h => Nat.prime_of_mem_primeFactors h

lemma sieveW_sq_eq (t : ℕ) (ht : 1 ≤ t) :
    sieveW t ^ 2 = 16 * ∏ ℓ ∈ t.primeFactors.erase 2, (1 + (((1 - (ℓ : ℝ)⁻¹) ^ 4)⁻¹ - 1)) := by
  unfold sieveW
  have hpf : (2 * t).primeFactors = insert 2 (t.primeFactors.erase 2) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro ⟨hp, hdvd, _⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · refine Or.inr ⟨hp2, hp, ?_, by omega⟩
        rcases hp.dvd_mul.mp hdvd with h2 | ht'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) hp2
        · exact ht'
    · rintro (rfl | ⟨_, hp, hdvd, _⟩)
      · exact ⟨Nat.prime_two, dvd_mul_right 2 t, by omega⟩
      · exact ⟨hp, dvd_mul_of_dvd_right hdvd 2, by omega⟩
  rw [hpf, Finset.prod_insert (Finset.notMem_erase 2 _), mul_pow]
  have h2 : ((1 - ((2 : ℕ) : ℝ)⁻¹) ^ 2)⁻¹ ^ 2 = 16 := by norm_num
  rw [h2, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [inv_pow, ← pow_mul]
  norm_num

lemma sieveW_sq_sum_le (X : ℕ) :
    ∑ t ∈ Finset.Icc 1 X, sieveW t ^ 2 ≤ 16 * Real.exp 21 * (X : ℝ) := by
  let cℓ : ℕ → ℝ := fun ℓ => ((1 - (ℓ : ℝ)⁻¹) ^ 4)⁻¹ - 1
  have hcℓ_nonneg : ∀ ℓ : ℕ, 3 ≤ ℓ → 0 ≤ cℓ ℓ := fun ℓ hℓ => by
    dsimp [cℓ]
    have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hp : 0 < 1 - (ℓ : ℝ)⁻¹ := by
      have : (ℓ : ℝ)⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hℓr
      linarith
    have hle1 : (1 - (ℓ : ℝ)⁻¹) ^ 4 ≤ 1 := by
      have : 1 - (ℓ : ℝ)⁻¹ ≤ 1 := sub_le_self 1 (by positivity)
      exact pow_le_one₀ hp.le this
    linarith [one_le_inv₀ (pow_pos hp 4) |>.mpr hle1]
  have hcℓ_le : ∀ ℓ : ℕ, 3 ≤ ℓ → cℓ ℓ / (ℓ : ℝ) ≤ 21 / ((ℓ : ℝ) ^ 2) := fun ℓ hℓ => by
    dsimp [cℓ]
    have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hℓpos : 0 < (ℓ : ℝ) := by linarith
    have hm1 : 0 < (ℓ : ℝ) - 1 := by linarith
    have hrat : ((1 - (ℓ : ℝ)⁻¹) ^ 4)⁻¹ - 1 =
        ((ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 1) ^ 4) / ((ℓ : ℝ) - 1) ^ 4 := by
      have h1 : 1 - (ℓ : ℝ)⁻¹ = ((ℓ : ℝ) - 1) / (ℓ : ℝ) := by field_simp
      rw [h1, div_pow, inv_div]; field_simp
    rw [hrat]
    have hnum : (ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 1) ^ 4 ≤ 4 * (ℓ : ℝ) ^ 3 := by
      have : (ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 1) ^ 4 = 4 * (ℓ : ℝ) ^ 3 - 6 * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ) - 1 := by ring
      rw [this]; nlinarith
    have hden : ((2 : ℝ) / 3 * (ℓ : ℝ)) ^ 4 ≤ ((ℓ : ℝ) - 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hbd : ((ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 1) ^ 4) / ((ℓ : ℝ) - 1) ^ 4 ≤ 21 / (ℓ : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hm1 4) hℓpos]
      nlinarith
    calc ((ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 1) ^ 4) / ((ℓ : ℝ) - 1) ^ 4 / (ℓ : ℝ)
        ≤ (21 / (ℓ : ℝ)) / (ℓ : ℝ) := div_le_div_of_nonneg_right hbd hℓpos.le
      _ = 21 / (ℓ : ℝ) ^ 2 := by ring
  let oddP := (Finset.Icc 3 X).filter Nat.Prime
  have hterm_le : ∀ t ∈ Finset.Icc 1 X, sieveW t ^ 2 =
      16 * ∑ T ∈ (t.primeFactors.erase 2).powerset, ∏ ℓ ∈ T, cℓ ℓ := by
    intro t ht
    rw [sieveW_sq_eq t (Finset.mem_Icc.mp ht).1]
    congr 1
    simpa [cℓ] using Finset.prod_one_add (t.primeFactors.erase 2) (f := cℓ)
  calc ∑ t ∈ Finset.Icc 1 X, sieveW t ^ 2
      = 16 * ∑ t ∈ Finset.Icc 1 X, ∑ T ∈ oddP.powerset,
          if (∏ ℓ ∈ T, ℓ) ∣ t then ∏ ℓ ∈ T, cℓ ℓ else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
        rw [hterm_le t ht]; congr 1
        have hsub : t.primeFactors.erase 2 ⊆ oddP := by
          intro ℓ hℓ
          obtain ⟨hℓ2, hℓp⟩ := Finset.mem_erase.mp hℓ
          have hℓpr := Nat.prime_of_mem_primeFactors hℓp
          have hℓle : ℓ ≤ X := (Nat.le_of_dvd (Finset.mem_Icc.mp ht).1
            (Nat.dvd_of_mem_primeFactors hℓp)).trans (Finset.mem_Icc.mp ht).2
          have hℓge3 : 3 ≤ ℓ := by have := hℓpr.two_le; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓge3, hℓle⟩, hℓpr⟩
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext T
        simp only [Finset.mem_powerset, Finset.mem_filter]
        constructor
        · intro hT
          refine ⟨hT.trans hsub, ?_⟩
          have hprod_dvd : ∀ U : Finset ℕ, (∀ ℓ ∈ U, ℓ ∣ t ∧ ℓ.Prime) → (∏ ℓ ∈ U, ℓ) ∣ t := by
            intro U; induction U using Finset.induction_on with
            | empty => intro _; simp
            | @insert p U hp ihU =>
              intro hU
              rw [Finset.prod_insert hp]
              have hpp := (hU p (Finset.mem_insert_self p U)).2
              have hcop : Nat.Coprime p (∏ r ∈ U, r) :=
                Nat.Coprime.prod_right fun r hr =>
                  (Nat.coprime_primes hpp (hU r (Finset.mem_insert_of_mem hr)).2).mpr fun heq => hp (heq ▸ hr)
              exact hcop.mul_dvd_of_dvd_of_dvd (hU p (Finset.mem_insert_self p U)).1
                (ihU fun r hr => hU r (Finset.mem_insert_of_mem hr))
          exact hprod_dvd T fun ℓ hℓ =>
            ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hT hℓ)),
             (Finset.mem_filter.mp (hsub (hT hℓ))).2⟩
        · intro ⟨hTsub, hTdvd⟩ ℓ hℓ
          have hℓo := hTsub hℓ
          have hℓpr := (Finset.mem_filter.mp hℓo).2
          have hℓge3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓo).1).1
          have hℓt : ℓ ∣ t := (Finset.dvd_prod_of_mem id hℓ).trans hTdvd
          exact Finset.mem_erase.mpr ⟨by omega,
            Nat.mem_primeFactors.mpr ⟨hℓpr, hℓt, by have := (Finset.mem_Icc.mp ht).1; omega⟩⟩
    _ = 16 * ∑ T ∈ oddP.powerset, (∏ ℓ ∈ T, cℓ ℓ) *
          (((Finset.Icc 1 X).filter fun t => (∏ ℓ ∈ T, ℓ) ∣ t).card : ℝ) := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 16 * ∑ T ∈ oddP.powerset, (∏ ℓ ∈ T, cℓ ℓ) * ((X : ℝ) / ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T hT => ?_) (by norm_num)
        have hTpos : 0 < ∏ ℓ ∈ T, ℓ := Finset.prod_pos fun ℓ hℓ =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hℓ)).2.pos
        have hc_nonneg : 0 ≤ ∏ ℓ ∈ T, cℓ ℓ := Finset.prod_nonneg fun ℓ hℓ =>
          hcℓ_nonneg ℓ (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hℓ)).1).1
        refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
        have hcard_le : ((Finset.Icc 1 X).filter fun t => (∏ ℓ ∈ T, ℓ) ∣ t).card ≤ X / (∏ ℓ ∈ T, ℓ) := by
          calc ((Finset.Icc 1 X).filter fun t => (∏ ℓ ∈ T, ℓ) ∣ t).card
              ≤ (Finset.range (X / (∏ ℓ ∈ T, ℓ))).card := by
                refine Finset.card_le_card_of_injOn (fun t => t / (∏ ℓ ∈ T, ℓ) - 1)
                  (fun t ht => by
                    obtain ⟨htI, hdvd⟩ := Finset.mem_filter.mp ht
                    have ⟨ht1, htX⟩ := Finset.mem_Icc.mp htI
                    have hq_pos : 1 ≤ t / (∏ ℓ ∈ T, ℓ) := Nat.div_pos (Nat.le_of_dvd ht1 hdvd) hTpos
                    have hq_le : t / (∏ ℓ ∈ T, ℓ) ≤ X / (∏ ℓ ∈ T, ℓ) := Nat.div_le_div_right htX
                    exact Finset.mem_range.mpr (by dsimp only; omega))
                  (fun t₁ ht₁ t₂ ht₂ heq => by
                    obtain ⟨ht1I, h1d⟩ := Finset.mem_filter.mp ht₁
                    obtain ⟨ht2I, h2d⟩ := Finset.mem_filter.mp ht₂
                    have hq1 : 1 ≤ t₁ / (∏ ℓ ∈ T, ℓ) := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp ht1I).1 h1d) hTpos
                    have hq2 : 1 ≤ t₂ / (∏ ℓ ∈ T, ℓ) := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp ht2I).1 h2d) hTpos
                    dsimp only at heq
                    have hdiv_eq : t₁ / (∏ ℓ ∈ T, ℓ) = t₂ / (∏ ℓ ∈ T, ℓ) := by omega
                    rw [← Nat.mul_div_cancel' h1d, ← Nat.mul_div_cancel' h2d, hdiv_eq])
            _ = X / (∏ ℓ ∈ T, ℓ) := Finset.card_range _
        calc (((Finset.Icc 1 X).filter fun t => (∏ ℓ ∈ T, ℓ) ∣ t).card : ℝ)
            ≤ ((X / (∏ ℓ ∈ T, ℓ) : ℕ) : ℝ) := by exact_mod_cast hcard_le
          _ ≤ (X : ℝ) / ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < (∏ ℓ ∈ T, ℓ : ℕ))).mpr
                (by exact_mod_cast Nat.div_mul_le_self X _)
    _ = 16 * (X : ℝ) * ∏ ℓ ∈ oddP, (1 + cℓ ℓ / (ℓ : ℝ)) := by
        rw [Finset.prod_one_add, mul_assoc]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_div_distrib, Nat.cast_prod]; ring
    _ ≤ 16 * (X : ℝ) * ∏ ℓ ∈ oddP, Real.exp (cℓ ℓ / (ℓ : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun ℓ hℓ => by
          have := hcℓ_nonneg ℓ (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
          positivity) (fun ℓ _ => Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _))) (by positivity)
    _ = 16 * (X : ℝ) * Real.exp (∑ ℓ ∈ oddP, cℓ ℓ / (ℓ : ℝ)) := by rw [← Real.exp_sum]
    _ ≤ 16 * (X : ℝ) * Real.exp 21 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsum_inv_sq : ∑ n ∈ Finset.Icc 2 X, ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
          have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m,
              (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) = 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
            intro m; induction m with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih]; ring
          calc ∑ n ∈ Finset.Icc 2 X, ((n : ℝ) ^ 2)⁻¹
              ≤ ∑ n ∈ Finset.Icc 2 X, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
                have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                have hnr : (0 : ℝ) < (n : ℝ) := by positivity
                rw [show ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ = ((n - 1 : ℕ) : ℝ)⁻¹ * (n : ℝ)⁻¹ by
                  have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
                  field_simp; linarith]
                rw [sq, mul_inv]
                exact mul_le_mul_of_nonneg_right
                  (inv_anti₀ hn1 (by exact_mod_cast Nat.sub_le n 1)) (by positivity)
            _ = ∑ k ∈ Finset.range (X - 1), (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) := by
                refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
                · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega)
                · intro n₁ h1 n₂ h2 heq
                  have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
                · intro k hk; have := Finset.mem_range.mp hk
                  exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro n hn; have := (Finset.mem_Icc.mp hn).1
                  congr 2 <;> exact_mod_cast (by omega : _ = _)
            _ = 1 - ((X - 1 + 1 : ℕ) : ℝ)⁻¹ := htel (X - 1)
            _ ≤ 1 := sub_le_self 1 (by positivity)
        calc ∑ ℓ ∈ oddP, cℓ ℓ / (ℓ : ℝ)
            ≤ ∑ ℓ ∈ oddP, 21 / ((ℓ : ℝ) ^ 2) :=
              Finset.sum_le_sum fun ℓ hℓ => hcℓ_le ℓ (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
          _ = 21 * ∑ ℓ ∈ oddP, ((ℓ : ℝ) ^ 2)⁻¹ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 21 * ∑ n ∈ Finset.Icc 2 X, ((n : ℝ) ^ 2)⁻¹ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by norm_num)
              intro ℓ hℓ
              have ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
              exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          _ ≤ 21 := by linarith
    _ = 16 * Real.exp 21 * (X : ℝ) := by ring

lemma harm_coprime_step (Y Q ℓ : ℕ) (hℓ : ℓ.Prime) :
    (1 - (ℓ : ℝ)⁻¹) *
      (∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a Q), (a : ℝ)⁻¹) ≤
    ∑ a ∈ (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a (Q * ℓ)), (a : ℝ)⁻¹ := by
  let S₁ := (Finset.Icc 1 Y).filter fun a => Nat.Coprime a Q
  have hpart : S₁.filter (fun a => ¬ ℓ ∣ a) =
      (Finset.Icc 1 Y).filter (fun a => Nat.Coprime a (Q * ℓ)) := by
    ext a; simp only [S₁, Finset.mem_filter]
    constructor
    · intro ⟨⟨haI, hQ⟩, hnd⟩
      exact ⟨haI, Nat.Coprime.mul_right hQ (hℓ.coprime_iff_not_dvd.mpr hnd).symm⟩
    · intro ⟨haI, hQℓ⟩
      refine ⟨⟨haI, hQℓ.coprime_mul_right_right⟩, fun hdvd => ?_⟩
      exact hℓ.not_dvd_one (hQℓ.coprime_mul_left_right ▸ Nat.dvd_gcd hdvd (dvd_refl ℓ))
  have hsplit : ∑ a ∈ S₁, (a : ℝ)⁻¹ =
      (∑ a ∈ S₁.filter (fun a => ¬ ℓ ∣ a), (a : ℝ)⁻¹) +
      (∑ a ∈ S₁.filter (fun a => ℓ ∣ a), (a : ℝ)⁻¹) := by
    rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not S₁ (fun a => ℓ ∣ a) _).symm
  have hmul_le : ∑ a ∈ S₁.filter (fun a => ℓ ∣ a), (a : ℝ)⁻¹ ≤
      (ℓ : ℝ)⁻¹ * ∑ a ∈ S₁, (a : ℝ)⁻¹ := by
    by_cases hℓQ : ℓ ∣ Q
    · have hemp : S₁.filter (fun a => ℓ ∣ a) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        obtain ⟨haS, hdiv⟩ := Finset.mem_filter.mp ha
        exact hℓ.not_dvd_one ((Finset.mem_filter.mp haS).2 ▸ Nat.dvd_gcd hdiv hℓQ)
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hℓ_cop : Nat.Coprime ℓ Q := hℓ.coprime_iff_not_dvd.mpr hℓQ
      rw [Finset.mul_sum]
      calc ∑ a ∈ S₁.filter (fun a => ℓ ∣ a), (a : ℝ)⁻¹
          = ∑ b ∈ S₁.filter (fun b => ℓ * b ≤ Y), ((ℓ * b : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_bij (fun a _ => a / ℓ) ?_ ?_ ?_ ?_
            · intro a ha
              obtain ⟨haS, hdiv⟩ := Finset.mem_filter.mp ha
              obtain ⟨haI, hQ⟩ := Finset.mem_filter.mp haS
              have ⟨ha1, haY⟩ := Finset.mem_Icc.mp haI
              have hb1 : 1 ≤ a / ℓ := Nat.div_pos (Nat.le_of_dvd ha1 hdiv) hℓ.pos
              have hmul : ℓ * (a / ℓ) = a := Nat.mul_div_cancel' hdiv
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, ?_⟩, ?_⟩, by omega⟩
              · calc a / ℓ ≤ ℓ * (a / ℓ) := Nat.le_mul_of_pos_left _ hℓ.pos
                  _ ≤ Y := by omega
              · have hQ' : (ℓ * (a / ℓ)).Coprime Q := hmul.symm ▸ hQ
                exact hQ'.coprime_mul_left
            · intro a₁ h1 a₂ h2 heq
              have d1 := (Finset.mem_filter.mp h1).2
              have d2 := (Finset.mem_filter.mp h2).2
              rw [← Nat.mul_div_cancel' d1, ← Nat.mul_div_cancel' d2, heq]
            · intro b hb
              obtain ⟨hbS, hle⟩ := Finset.mem_filter.mp hb
              obtain ⟨hbI, hQ⟩ := Finset.mem_filter.mp hbS
              refine ⟨ℓ * b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hℓ.pos (Finset.mem_Icc.mp hbI).1, hle⟩, ?_⟩,
                dvd_mul_right ℓ b⟩, Nat.mul_div_cancel_left b hℓ.pos⟩
              exact hℓ_cop.mul_left hQ
            · intro a ha
              rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]
        _ ≤ ∑ b ∈ S₁, (ℓ : ℝ)⁻¹ * (b : ℝ)⁻¹ := by
            have : ∀ b : ℕ, ((ℓ * b : ℕ) : ℝ)⁻¹ = (ℓ : ℝ)⁻¹ * (b : ℝ)⁻¹ := fun b => by
              push_cast; rw [mul_inv]
            simp_rw [this]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  rw [← hpart]; linarith

lemma crt_sum_primes (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (h : ℕ → ℕ → ℝ) (hper : ∀ ℓ ∈ S, ∀ a b : ℕ, a % ℓ = b % ℓ → h ℓ a = h ℓ b) :
    ∑ m ∈ Finset.range (∏ ℓ ∈ S, ℓ), ∏ ℓ ∈ S, h ℓ m =
      ∏ ℓ ∈ S, ∑ m ∈ Finset.range ℓ, h ℓ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT_pr : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => hS ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime p (∏ ℓ ∈ T, ℓ) :=
      Nat.Coprime.prod_right fun ℓ hℓ =>
        (Nat.coprime_primes hp_pr (hT_pr ℓ hℓ)).mpr fun heq => hp (heq ▸ hℓ)
    let P := ∏ ℓ ∈ T, ℓ
    have hP_pos : 0 < P := Finset.prod_pos fun ℓ hℓ => (hT_pr ℓ hℓ).pos
    haveI : NeZero p := ⟨hp_pr.ne_zero⟩
    haveI : NeZero P := ⟨hP_pos.ne'⟩
    let crt := ZMod.chineseRemainder hcop
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    calc ∑ m ∈ Finset.range (p * P), ∏ ℓ ∈ insert p T, h ℓ m
        = ∑ z : ZMod (p * P), h p z.val * ∏ ℓ ∈ T, h ℓ z.val := by
          refine Finset.sum_bij (fun m _ => (m : ZMod (p * P)))
            (fun _ _ => Finset.mem_univ _)
            (fun m₁ hm₁ m₂ hm₂ heq => by
              have h1 := Finset.mem_range.mp hm₁
              have h2 := Finset.mem_range.mp hm₂
              have := congrArg ZMod.val heq
              simpa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this)
            (fun z _ => ⟨z.val, Finset.mem_range.mpr z.val_lt, ZMod.natCast_zmod_val z⟩)
            (fun m hm => by
              rw [Finset.prod_insert hp, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)])
      _ = ∑ q : ZMod p × ZMod P, h p q.1.val * ∏ ℓ ∈ T, h ℓ q.2.val := by
          refine Finset.sum_equiv crt.toEquiv (fun _ => by simp) fun z _ => ?_
          have hmap : crt (z.val : ZMod (p * P)) = ((z.val : ZMod p), (z.val : ZMod P)) :=
            map_natCast crt z.val
          have h1 : (crt z).1.val = z.val % p := by
            have heq : (crt z).1 = (z.val : ZMod p) :=
              congrArg Prod.fst ((congrArg crt (ZMod.natCast_zmod_val z)).symm.trans hmap)
            rw [heq, ZMod.val_natCast]
          have h2 : (crt z).2.val = z.val % P := by
            have heq : (crt z).2 = (z.val : ZMod P) :=
              congrArg Prod.snd ((congrArg crt (ZMod.natCast_zmod_val z)).symm.trans hmap)
            rw [heq, ZMod.val_natCast]
          congr 1
          · exact hper p (Finset.mem_insert_self p T) z.val (crt z).1.val
              (by rw [h1, Nat.mod_mod])
          · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
            exact hper ℓ (Finset.mem_insert_of_mem hℓ) z.val (crt z).2.val
              (by rw [h2, Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem (fun x => x) hℓ)])
      _ = (∑ a : ZMod p, h p a.val) * (∑ b : ZMod P, ∏ ℓ ∈ T, h ℓ b.val) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by dsimp only; rw [← Finset.mul_sum]
      _ = (∑ m ∈ Finset.range p, h p m) * (∑ m ∈ Finset.range P, ∏ ℓ ∈ T, h ℓ m) := by
          congr 1
          · refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr a.val_lt)
              (fun _ _ _ _ h => ZMod.val_injective p h)
              (fun m hm => ⟨(m : ZMod p), Finset.mem_univ _, by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]⟩)
              (fun _ _ => rfl)
          · refine Finset.sum_bij (fun b _ => b.val) (fun b _ => Finset.mem_range.mpr b.val_lt)
              (fun _ _ _ _ h => ZMod.val_injective P h)
              (fun m hm => ⟨(m : ZMod P), Finset.mem_univ _, by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]⟩)
              (fun _ _ => rfl)
      _ = (∑ m ∈ Finset.range p, h p m) * ∏ ℓ ∈ T, ∑ m ∈ Finset.range ℓ, h ℓ m := by
          rw [ih hT_pr (fun ℓ hℓ => hper ℓ (Finset.mem_insert_of_mem hℓ))]

private lemma finset_prod_dvd_of_primes {S : Finset ℕ} {q : ℕ}
    (hpr : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ q) : (∏ p ∈ S, p) ∣ q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hpr a (Finset.mem_insert_self a T)
    have hTpr : ∀ p ∈ T, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hap (hTpr p hp)).mpr fun h => ha (h ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a T))
      (ih hTpr (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma finset_squarefree_prod_primes {S : Finset ℕ}
    (hpr : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [squarefree_one]
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hpr a (Finset.mem_insert_self a T)
    have hTpr : ∀ p ∈ T, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hap (hTpr p hp)).mpr fun h => ha (h ▸ hp)
    exact (Nat.squarefree_mul hcop).mpr ⟨hap.squarefree, ih hTpr⟩

set_option maxHeartbeats 400000 in
private lemma sieve_group_bound (t r d : ℕ) (hd_pos : 1 ≤ d) (hd_cop : Nat.Coprime d (2 * t)) :
    ∑ p ∈ (((Finset.Icc 1 r).filter fun a => Nat.Coprime a (2 * t)) ×ˢ
            ((Finset.Icc 1 r).filter fun a => Nat.Coprime a (2 * t))).filter
            (fun p => (∏ ℓ ∈ (p.1 * p.2).primeFactors, ℓ) = d),
      ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ ≤ ∏ ℓ ∈ d.primeFactors, (2 / ((ℓ : ℝ) - 2)) := by
  let Ar := (Finset.Icc 1 r).filter fun a => Nat.Coprime a (2 * t)
  let rad : ℕ → ℕ := fun n => ∏ ℓ ∈ n.primeFactors, ℓ
  let gℓ : ℕ → ℝ := fun ℓ => 2 / ((ℓ : ℝ) - 2)
  let P := d.primeFactors
  let Qset : Finset (ℕ × ℕ) := (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).erase (0, 0)
  have hlocal : ∀ ℓ ∈ P, ∑ q ∈ Qset, ((ℓ : ℝ)⁻¹) ^ (q.1 + q.2) ≤ gℓ ℓ := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hnd : ¬ ℓ ∣ 2 * t := fun hdv =>
      hℓp.not_dvd_one (hd_cop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hℓ) hdv)
    have hℓ3 : 3 ≤ ℓ := by
      have := hℓp.two_le; by_contra hc; interval_cases ℓ; exact hnd (dvd_mul_right 2 t)
    have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
    have hq_lt : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom : ∑ i ∈ Finset.range (r + 1), ((ℓ : ℝ)⁻¹) ^ i ≤ (1 - (ℓ : ℝ)⁻¹)⁻¹ := by
      rw [geom_sum_eq hq_lt.ne]
      have h1pos : 0 < 1 - (ℓ : ℝ)⁻¹ := sub_pos.mpr hq_lt
      have heq_f : (((ℓ : ℝ)⁻¹) ^ (r + 1) - 1) / ((ℓ : ℝ)⁻¹ - 1) =
          (1 - ((ℓ : ℝ)⁻¹) ^ (r + 1)) / (1 - (ℓ : ℝ)⁻¹) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr hq_lt.ne) (sub_ne_zero.mpr hq_lt.ne')]; ring
      rw [heq_f, div_le_iff₀ h1pos, inv_mul_cancel₀ h1pos.ne']
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹) (r + 1)]
    have hsplit : ∑ q ∈ Qset, ((ℓ : ℝ)⁻¹) ^ (q.1 + q.2) =
        (∑ i ∈ Finset.range (r + 1), ((ℓ : ℝ)⁻¹) ^ i) ^ 2 - 1 := by
      have hmem0 : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1) :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos r), Finset.mem_range.mpr (Nat.succ_pos r)⟩
      have hsum_all := Finset.add_sum_erase (Finset.range (r + 1) ×ˢ Finset.range (r + 1))
        (fun q : ℕ × ℕ => ((ℓ : ℝ)⁻¹) ^ (q.1 + q.2)) hmem0
      have hprod : ∑ q ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1), ((ℓ : ℝ)⁻¹) ^ (q.1 + q.2) =
          (∑ i ∈ Finset.range (r + 1), ((ℓ : ℝ)⁻¹) ^ i) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
      simp only [add_zero, pow_zero] at hsum_all
      dsimp only [Qset]; linarith
    rw [hsplit]
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeom 2
    calc (∑ i ∈ Finset.range (r + 1), ((ℓ : ℝ)⁻¹) ^ i) ^ 2 - 1
        ≤ ((1 - (ℓ : ℝ)⁻¹)⁻¹) ^ 2 - 1 := by linarith
      _ ≤ gℓ ℓ := by
          dsimp only [gℓ]
          have h1 : 1 - (ℓ : ℝ)⁻¹ = ((ℓ : ℝ) - 1) / (ℓ : ℝ) := by field_simp
          rw [h1, inv_div, div_pow]
          have hm1 : 0 < (ℓ : ℝ) - 1 := by linarith
          have hm2 : 0 < (ℓ : ℝ) - 2 := by linarith
          rw [show (ℓ : ℝ) ^ 2 / ((ℓ : ℝ) - 1) ^ 2 - 1 = (2 * (ℓ : ℝ) - 1) / ((ℓ : ℝ) - 1) ^ 2 by
            field_simp; ring]
          rw [div_le_div_iff₀ (pow_pos hm1 2) hm2]
          have hdiff : 2 * ((ℓ : ℝ) - 1) ^ 2 - (2 * (ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) = (ℓ : ℝ) := by ring
          linarith
  have hfac_eq : ∀ n : ℕ, 0 < n → n.primeFactors ⊆ P →
      n = ∏ ℓ ∈ P, ℓ ^ n.factorization ℓ := by
    intro n hn hsub
    calc n = n.factorization.prod (fun p e => p ^ e) := (Nat.prod_factorization_pow_eq_self hn.ne').symm
      _ = ∏ ℓ ∈ P, ℓ ^ n.factorization ℓ :=
          Finsupp.prod_of_support_subset _ (by simpa [Nat.support_factorization] using hsub)
            _ (fun _ _ => by simp)
  have hpf_sub : ∀ a b : ℕ, 0 < a → 0 < b → rad (a * b) = d → a.primeFactors ⊆ P := by
    intro a b ha hb hrad ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓab : ℓ ∈ (a * b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓp, dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hℓ) b,
        (Nat.mul_pos ha hb).ne'⟩
    exact Nat.mem_primeFactors.mpr ⟨hℓp, hrad ▸ Finset.dvd_prod_of_mem id hℓab, by omega⟩
  let S := (Ar ×ˢ Ar).filter fun p => rad (p.1 * p.2) = d
  let enc : ℕ × ℕ → (∀ _ℓ : P, ℕ × ℕ) := fun p ℓ => (p.1.factorization ℓ.1, p.2.factorization ℓ.1)
  have hcard_map : ∀ p ∈ S, enc p ∈ Fintype.piFinset (fun _ : P => Qset) := by
    intro ⟨a, b⟩ hp
    obtain ⟨hab, hrad⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have har := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hbr := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    rw [Fintype.mem_piFinset]
    intro ⟨ℓ, hℓP⟩
    have hℓp := Nat.prime_of_mem_primeFactors hℓP
    have hℓab : ℓ ∈ (a * b).primeFactors := by
      have h1 : ℓ ∣ rad (a * b) := hrad ▸ Nat.dvd_of_mem_primeFactors hℓP
      have h2 : rad (a * b) ∣ a * b := Nat.prod_primeFactors_dvd _
      exact Nat.mem_primeFactors.mpr ⟨hℓp, h1.trans h2, (Nat.mul_pos ha1 hb1).ne'⟩
    have hpos : 1 ≤ a.factorization ℓ + b.factorization ℓ := by
      have := Nat.Prime.factorization_pos_of_dvd hℓp (Nat.mul_pos ha1 hb1).ne'
        (Nat.dvd_of_mem_primeFactors hℓab)
      rwa [Nat.factorization_mul (by omega : a ≠ 0) (by omega : b ≠ 0), Finsupp.add_apply] at this
    have hfa : a.factorization ℓ ≤ r := by
      have : 2 ^ a.factorization ℓ ≤ a :=
        (Nat.pow_le_pow_left hℓp.two_le _).trans (Nat.le_of_dvd ha1 (Nat.ordProj_dvd a ℓ))
      exact (Nat.lt_two_pow_self.le.trans this).trans har
    have hfb : b.factorization ℓ ≤ r := by
      have : 2 ^ b.factorization ℓ ≤ b :=
        (Nat.pow_le_pow_left hℓp.two_le _).trans (Nat.le_of_dvd hb1 (Nat.ordProj_dvd b ℓ))
      exact (Nat.lt_two_pow_self.le.trans this).trans hbr
    dsimp only [enc, Qset]
    exact Finset.mem_erase.mpr ⟨fun heq => by
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2; omega,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  have hinj : Set.InjOn enc (S : Set (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    obtain ⟨h1ab, h1r⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2ab, h2r⟩ := Finset.mem_filter.mp h2
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1ab).1).1).1
    have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1ab).2).1).1
    have ha2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2ab).1).1).1
    have hb2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2ab).2).1).1
    have ha_eq : a₁ = a₂ := by
      rw [hfac_eq a₁ ha1 (hpf_sub a₁ b₁ ha1 hb1 h1r), hfac_eq a₂ ha2 (hpf_sub a₂ b₂ ha2 hb2 h2r)]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have := congrArg Prod.fst (congrFun heq ⟨ℓ, hℓ⟩); dsimp only [enc] at this; rw [this]
    have hb_eq : b₁ = b₂ := by
      rw [hfac_eq b₁ hb1 (hpf_sub b₁ a₁ hb1 ha1 (by rwa [mul_comm])),
        hfac_eq b₂ hb2 (hpf_sub b₂ a₂ hb2 ha2 (by rwa [mul_comm]))]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have := congrArg Prod.snd (congrFun heq ⟨ℓ, hℓ⟩); dsimp only [enc] at this; rw [this]
    exact Prod.ext ha_eq hb_eq
  have hval : ∀ p ∈ S, ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ = ∏ ℓ : P, ((ℓ.1 : ℝ)⁻¹) ^ ((enc p ℓ).1 + (enc p ℓ).2) := by
    intro ⟨a, b⟩ hp
    obtain ⟨hab, hrad⟩ := Finset.mem_filter.mp hp
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).1).1
    have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hab).2).1).1
    have ha_f := hfac_eq a ha1 (hpf_sub a b ha1 hb1 hrad)
    have hb_f := hfac_eq b hb1 (hpf_sub b a hb1 ha1 (by rwa [mul_comm]))
    have hab_eq : (a : ℝ) * (b : ℝ) = ∏ ℓ : P, ((ℓ.1 : ℝ)) ^ (a.factorization ℓ.1 + b.factorization ℓ.1) := by
      conv_lhs => rw [ha_f, hb_f]
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_coe_sort P,
        ← Finset.prod_coe_sort P, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ _ => by rw [pow_add]; push_cast; rfl
    rw [hab_eq, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun ℓ _ => by dsimp only [enc]; rw [inv_pow]
  calc ∑ p ∈ S, ((p.1 : ℝ) * (p.2 : ℝ))⁻¹
      = ∑ p ∈ S, ∏ ℓ : P, ((ℓ.1 : ℝ)⁻¹) ^ ((enc p ℓ).1 + (enc p ℓ).2) := Finset.sum_congr rfl hval
    _ = ∑ α ∈ S.image enc, ∏ ℓ : P, ((ℓ.1 : ℝ)⁻¹) ^ ((α ℓ).1 + (α ℓ).2) :=
        (Finset.sum_image (f := fun α : ∀ _ : P, ℕ × ℕ => ∏ ℓ : P, ((ℓ.1 : ℝ)⁻¹) ^ ((α ℓ).1 + (α ℓ).2)) hinj).symm
    _ ≤ ∑ α ∈ Fintype.piFinset (fun _ : P => Qset), ∏ ℓ : P, ((ℓ.1 : ℝ)⁻¹) ^ ((α ℓ).1 + (α ℓ).2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun α hα => let ⟨p, hp, hpe⟩ := Finset.mem_image.mp hα; hpe ▸ hcard_map p hp)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∏ ℓ : P, ∑ q ∈ Qset, ((ℓ.1 : ℝ)⁻¹) ^ (q.1 + q.2) :=
        (Finset.prod_univ_sum (fun _ : P => Qset) (fun ℓ q => ((ℓ.1 : ℝ)⁻¹) ^ (q.1 + q.2))).symm
    _ ≤ ∏ ℓ : P, gℓ ℓ.1 :=
        Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (fun ℓ _ => hlocal ℓ.1 ℓ.2)
    _ = ∏ ℓ ∈ P, gℓ ℓ := Finset.prod_coe_sort P gℓ

set_option maxHeartbeats 250000 in
lemma prime_pair_sieve_bound {X t : ℕ} (hX : 1024 ≤ X) (ht1 : 1 ≤ t) (htX : t ≤ X) :
    (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + t).Prime ∧ m + t ≤ X).card : ℝ) ≤
      5200 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 := by
  let R := nthRoot10 X
  have hR2 : 2 ≤ R := nthRoot10_ge_two hX
  have hR10 : R ^ 10 ≤ X := nthRoot10_pow_le X
  let Dt := (Finset.Icc 1 R).filter fun d => Squarefree d ∧ Nat.Coprime d (2 * t)
  let fℓ : ℕ → ℕ → ℝ := fun ℓ m => if ℓ ∣ m * (m + t) then -1 else 2 / ((ℓ : ℝ) - 2)
  let gℓ : ℕ → ℝ := fun ℓ => 2 / ((ℓ : ℝ) - 2)
  let fd : ℕ → ℕ → ℝ := fun d m => ∏ ℓ ∈ d.primeFactors, fℓ ℓ m
  let gd : ℕ → ℝ := fun d => ∏ ℓ ∈ d.primeFactors, gℓ ℓ
  let G : ℝ := ∑ d ∈ Dt, gd d
  have h1Dt : 1 ∈ Dt := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one, Nat.coprime_one_left _⟩
  have hgd_nonneg : ∀ d ∈ Dt, 0 ≤ gd d := fun d hd =>
    Finset.prod_nonneg fun ℓ hℓ => by
      have hℓp := Nat.prime_of_mem_primeFactors hℓ
      have hnd : ¬ ℓ ∣ 2 * t := fun hdv =>
        hℓp.not_dvd_one ((Finset.mem_filter.mp hd).2.2 ▸
          Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hℓ) hdv)
      have hℓ3 : 3 ≤ ℓ := by
        have := hℓp.two_le; by_contra hc; interval_cases ℓ; exact hnd (dvd_mul_right 2 t)
      dsimp [gℓ]; exact div_nonneg (by norm_num) (by linarith [show (3 : ℝ) ≤ ℓ by exact_mod_cast hℓ3])
  have hG_ge_one : 1 ≤ G := by
    have : gd 1 = 1 := by simp [gd]
    rw [← this]
    exact Finset.single_le_sum hgd_nonneg h1Dt
  have hfd_abs_le : ∀ d ∈ Dt, ∀ m : ℕ, |fd d m| ≤ (d : ℝ) := by
    intro d hd m
    have hdsq := (Finset.mem_filter.mp hd).2.1
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hprod_eq : ∏ ℓ ∈ d.primeFactors, ℓ = d := by
      have h1 : ∀ ℓ ∈ d.primeFactors, d.factorization ℓ = 1 := fun ℓ hℓ => by
        have hℓp := Nat.prime_of_mem_primeFactors hℓ
        have hge : 1 ≤ d.factorization ℓ :=
          Nat.Prime.factorization_pos_of_dvd hℓp hd_pos.ne' (Nat.dvd_of_mem_primeFactors hℓ)
        have hle : d.factorization ℓ ≤ 1 := by
          by_contra hc; push Not at hc
          have h2 : ℓ * ℓ ∣ d := by
            rw [← sq]
            exact (Nat.pow_dvd_pow ℓ hc).trans (Nat.ordProj_dvd d ℓ)
          exact hℓp.not_isUnit (hdsq ℓ h2)
        omega
      calc ∏ ℓ ∈ d.primeFactors, ℓ
          = ∏ ℓ ∈ d.primeFactors, ℓ ^ d.factorization ℓ :=
            Finset.prod_congr rfl fun ℓ hℓ => by rw [h1 ℓ hℓ, pow_one]
        _ = d.factorization.prod (fun p e => p ^ e) := by
            rw [Finsupp.prod_of_support_subset _ (Nat.support_factorization d).le _ (fun _ _ => by simp)]
        _ = d := Nat.prod_factorization_pow_eq_self hd_pos.ne'
    dsimp [fd]
    rw [Finset.abs_prod]
    calc ∏ ℓ ∈ d.primeFactors, |fℓ ℓ m|
        ≤ ∏ ℓ ∈ d.primeFactors, (ℓ : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun ℓ hℓ => ?_
          have hℓp := Nat.prime_of_mem_primeFactors hℓ
          have hnd : ¬ ℓ ∣ 2 * t := fun hdv =>
            hℓp.not_dvd_one ((Finset.mem_filter.mp hd).2.2 ▸
              Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hℓ) hdv)
          have hℓ3 : 3 ≤ ℓ := by
            have := hℓp.two_le; by_contra hc; interval_cases ℓ; exact hnd (dvd_mul_right 2 t)
          have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
          dsimp [fℓ]; split_ifs
          · norm_num; linarith
          · rw [abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
            rw [div_le_iff₀ (by linarith)]
            linarith [mul_le_mul_of_nonneg_right hℓr (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) - 2)]
      _ = (d : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hprod_eq
  have hfℓ_mean : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ 2 * t →
      ∑ m ∈ Finset.range ℓ, fℓ ℓ m = 0 := by
    intro ℓ hℓ hnd
    have hℓ3 : 3 ≤ ℓ := by
      have := hℓ.two_le; by_contra hc; interval_cases ℓ; exact hnd (dvd_mul_right 2 t)
    have hnt : ¬ ℓ ∣ t := fun h => hnd (dvd_mul_of_dvd_right h 2)
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let r2 : ℕ := (-(t : ZMod ℓ)).val
    have hr2_lt : r2 < ℓ := (-(t : ZMod ℓ)).val_lt
    have hr2_ne0 : r2 ≠ 0 := by
      intro h0
      have : (-(t : ZMod ℓ)) = 0 := by
        have := congrArg (fun x : ℕ => (x : ZMod ℓ)) h0
        simpa [r2, ZMod.natCast_zmod_val] using this
      exact hnt ((ZMod.natCast_eq_zero_iff t ℓ).mp (neg_eq_zero.mp this))
    let bad := ({0, r2} : Finset ℕ)
    have hbad_sub : bad ⊆ Finset.range ℓ := by
      intro m hm; rcases Finset.mem_insert.mp hm with rfl | hm2
      · exact Finset.mem_range.mpr hℓ.pos
      · rw [Finset.mem_singleton.mp hm2]; exact Finset.mem_range.mpr hr2_lt
    have hbad_card : bad.card = 2 := Finset.card_pair hr2_ne0.symm
    have hiff : ∀ m ∈ Finset.range ℓ, ℓ ∣ m * (m + t) ↔ m ∈ bad := by
      intro m hm
      have hm_lt := Finset.mem_range.mp hm
      constructor
      · intro hdvd
        rcases hℓ.dvd_mul.mp hdvd with h1 | h2
        · have : m = 0 := Nat.eq_zero_of_dvd_of_lt h1 hm_lt
          exact this ▸ Finset.mem_insert_self 0 _
        · have hz : ((m + t : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
          push_cast at hz
          have hm_eq : (m : ZMod ℓ) = -(t : ZMod ℓ) := eq_neg_of_add_eq_zero_left hz
          have : m = r2 := by
            have := congrArg ZMod.val hm_eq
            simpa [r2, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt] using this
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr this)
      · intro hmb; rcases Finset.mem_insert.mp hmb with rfl | hm2
        · simp
        · rw [Finset.mem_singleton.mp hm2]
          refine dvd_mul_of_dvd_right ?_ _
          refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
          push_cast; simp [r2, ZMod.natCast_zmod_val]
    rw [← Finset.sum_sdiff hbad_sub]
    have h1 : ∑ m ∈ bad, fℓ ℓ m = -2 := by
      calc ∑ m ∈ bad, fℓ ℓ m = ∑ _m ∈ bad, (-1 : ℝ) :=
            Finset.sum_congr rfl fun m hm => by dsimp [fℓ]; rw [if_pos ((hiff m (hbad_sub hm)).mpr hm)]
        _ = -2 := by rw [Finset.sum_const, hbad_card]; norm_num
    have h2 : ∑ m ∈ Finset.range ℓ \ bad, fℓ ℓ m = 2 := by
      calc ∑ m ∈ Finset.range ℓ \ bad, fℓ ℓ m
          = ∑ _m ∈ Finset.range ℓ \ bad, (2 / ((ℓ : ℝ) - 2)) :=
            Finset.sum_congr rfl fun m hm => by
              have ⟨hmR, hnb⟩ := Finset.mem_sdiff.mp hm
              dsimp [fℓ]; rw [if_neg (mt (hiff m hmR).mp hnb)]
        _ = ((ℓ - 2 : ℕ) : ℝ) * (2 / ((ℓ : ℝ) - 2)) := by
            rw [Finset.sum_const, Finset.card_sdiff_of_subset hbad_sub, Finset.card_range,
              hbad_card, nsmul_eq_mul]
        _ = 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ ℓ), Nat.cast_ofNat]
            have : (ℓ : ℝ) - 2 ≠ 0 := by
              have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
              linarith
            field_simp
    linarith
  have hfℓ_sq_mean : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ 2 * t →
      ∑ m ∈ Finset.range ℓ, (fℓ ℓ m) ^ 2 = (ℓ : ℝ) * gℓ ℓ := by
    intro ℓ hℓ hnd
    have hℓ3 : 3 ≤ ℓ := by
      have := hℓ.two_le; by_contra hc; interval_cases ℓ; exact hnd (dvd_mul_right 2 t)
    have hnt : ¬ ℓ ∣ t := fun h => hnd (dvd_mul_of_dvd_right h 2)
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let r2 : ℕ := (-(t : ZMod ℓ)).val
    have hr2_lt : r2 < ℓ := (-(t : ZMod ℓ)).val_lt
    have hr2_ne0 : r2 ≠ 0 := by
      intro h0
      have : (-(t : ZMod ℓ)) = 0 := by
        have := congrArg (fun x : ℕ => (x : ZMod ℓ)) h0
        simpa [r2, ZMod.natCast_zmod_val] using this
      exact hnt ((ZMod.natCast_eq_zero_iff t ℓ).mp (neg_eq_zero.mp this))
    let bad := ({0, r2} : Finset ℕ)
    have hbad_sub : bad ⊆ Finset.range ℓ := by
      intro m hm; rcases Finset.mem_insert.mp hm with rfl | hm2
      · exact Finset.mem_range.mpr hℓ.pos
      · rw [Finset.mem_singleton.mp hm2]; exact Finset.mem_range.mpr hr2_lt
    have hbad_card : bad.card = 2 := Finset.card_pair hr2_ne0.symm
    have hiff : ∀ m ∈ Finset.range ℓ, ℓ ∣ m * (m + t) ↔ m ∈ bad := by
      intro m hm
      have hm_lt := Finset.mem_range.mp hm
      constructor
      · intro hdvd
        rcases hℓ.dvd_mul.mp hdvd with h1 | h2
        · exact (Nat.eq_zero_of_dvd_of_lt h1 hm_lt) ▸ Finset.mem_insert_self 0 _
        · have hz : ((m + t : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
          push_cast at hz
          have : m = r2 := by
            have := congrArg ZMod.val (eq_neg_of_add_eq_zero_left hz)
            simpa [r2, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt] using this
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr this)
      · intro hmb; rcases Finset.mem_insert.mp hmb with rfl | hm2
        · simp
        · rw [Finset.mem_singleton.mp hm2]
          refine dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp ?_) _
          push_cast; simp [r2, ZMod.natCast_zmod_val]
    rw [← Finset.sum_sdiff hbad_sub]
    have h1 : ∑ m ∈ bad, (fℓ ℓ m) ^ 2 = 2 := by
      calc ∑ m ∈ bad, (fℓ ℓ m) ^ 2 = ∑ _m ∈ bad, (1 : ℝ) :=
            Finset.sum_congr rfl fun m hm => by dsimp [fℓ]; rw [if_pos ((hiff m (hbad_sub hm)).mpr hm)]; norm_num
        _ = 2 := by rw [Finset.sum_const, hbad_card]; norm_num
    have h2 : ∑ m ∈ Finset.range ℓ \ bad, (fℓ ℓ m) ^ 2 = ((ℓ - 2 : ℕ) : ℝ) * (2 / ((ℓ : ℝ) - 2)) ^ 2 := by
      calc ∑ m ∈ Finset.range ℓ \ bad, (fℓ ℓ m) ^ 2
          = ∑ _m ∈ Finset.range ℓ \ bad, (2 / ((ℓ : ℝ) - 2)) ^ 2 :=
            Finset.sum_congr rfl fun m hm => by
              have ⟨hmR, hnb⟩ := Finset.mem_sdiff.mp hm
              dsimp [fℓ]; rw [if_neg (mt (hiff m hmR).mp hnb)]
        _ = ((ℓ - 2 : ℕ) : ℝ) * (2 / ((ℓ : ℝ) - 2)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_sdiff_of_subset hbad_sub, Finset.card_range,
              hbad_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega : 2 ≤ ℓ)]
    dsimp [gℓ]
    have : (ℓ : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
      linarith
    field_simp; ring
  have hcorr_X : ∀ d ∈ Dt, ∀ e ∈ Dt,
      ∑ m ∈ Finset.Icc 1 X, fd d m * fd e m ≤
        (X : ℝ) * (if d = e then gd d else 0) + 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2 := by
    intro d hd e he
    let S := d.primeFactors ∪ e.primeFactors
    let L := ∏ ℓ ∈ S, ℓ
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ =>
      (Finset.mem_union.mp hℓ).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    have hS_nd : ∀ ℓ ∈ S, ¬ ℓ ∣ 2 * t := fun ℓ hℓ hdv => by
      rcases Finset.mem_union.mp hℓ with h1 | h2
      · exact (Nat.prime_of_mem_primeFactors h1).not_dvd_one
          ((Finset.mem_filter.mp hd).2.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) hdv)
      · exact (Nat.prime_of_mem_primeFactors h2).not_dvd_one
          ((Finset.mem_filter.mp he).2.2 ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h2) hdv)
    have hL_pos : 0 < L := Finset.prod_pos fun ℓ hℓ => (hS_pr ℓ hℓ).pos
    have hL_le : L ≤ d * e := by
      calc L ≤ (∏ ℓ ∈ d.primeFactors, ℓ) * (∏ ℓ ∈ e.primeFactors, ℓ) := by
            have := Finset.prod_union_inter (s₁ := d.primeFactors) (s₂ := e.primeFactors) (f := id)
            have hge1 : 1 ≤ ∏ ℓ ∈ d.primeFactors ∩ e.primeFactors, ℓ :=
              Finset.one_le_prod' fun ℓ hℓ => (hS_pr ℓ (Finset.mem_union_left _ (Finset.mem_inter.mp hℓ).1)).pos
            calc L ≤ L * (∏ ℓ ∈ d.primeFactors ∩ e.primeFactors, ℓ) := Nat.le_mul_of_pos_right _ hge1
              _ = (∏ ℓ ∈ d.primeFactors, ℓ) * (∏ ℓ ∈ e.primeFactors, ℓ) := this
        _ ≤ d * e := Nat.mul_le_mul (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
              (Nat.prod_primeFactors_dvd d))
            (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
              (Nat.prod_primeFactors_dvd e))
    let hpair : ℕ → ℕ → ℝ := fun ℓ m =>
      (if ℓ ∈ d.primeFactors then fℓ ℓ m else 1) * (if ℓ ∈ e.primeFactors then fℓ ℓ m else 1)
    have hprod_pair : ∀ m : ℕ, fd d m * fd e m = ∏ ℓ ∈ S, hpair ℓ m := fun m => by
      dsimp [fd, hpair]
      rw [Finset.prod_mul_distrib]
      congr 1
      · symm; rw [← Finset.prod_filter]; refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext ℓ; simp only [S, Finset.mem_filter, Finset.mem_union]; tauto
      · symm; rw [← Finset.prod_filter]; refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext ℓ; simp only [S, Finset.mem_filter, Finset.mem_union]; tauto
    have hper_pair : ∀ ℓ ∈ S, ∀ a b : ℕ, a % ℓ = b % ℓ → hpair ℓ a = hpair ℓ b := by
      intro ℓ _ a b hab
      have hdv : ℓ ∣ a * (a + t) ↔ ℓ ∣ b * (b + t) := by
        simp only [Nat.dvd_iff_mod_eq_zero]
        rw [Nat.mul_mod, Nat.add_mod a t ℓ, hab, ← Nat.add_mod b t ℓ, ← Nat.mul_mod]
      dsimp [hpair, fℓ]; simp_rw [hdv]
    have hper_L : ∀ m : ℕ, fd d (m + L) * fd e (m + L) = fd d m * fd e m := fun m => by
      rw [hprod_pair, hprod_pair]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      refine hper_pair ℓ hℓ (m + L) m ?_
      have hℓL : ℓ ∣ L := Finset.dvd_prod_of_mem id hℓ
      simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hℓL]
    have hsum_L : ∑ m ∈ Finset.range L, fd d m * fd e m =
        (L : ℝ) * (if d = e then gd d else 0) := by
      simp_rw [hprod_pair]
      rw [crt_sum_primes S hS_pr hpair hper_pair]
      by_cases hde : d = e
      · subst hde
        simp only [if_true]
        have hS_eq : S = d.primeFactors := by simp [S]
        rw [show (L : ℝ) = ∏ ℓ ∈ S, (ℓ : ℝ) by dsimp [L]; push_cast; rfl,
          show gd d = ∏ ℓ ∈ S, gℓ ℓ by rw [hS_eq], ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        have hℓd : ℓ ∈ d.primeFactors := hS_eq ▸ hℓ
        have : ∀ m, hpair ℓ m = (fℓ ℓ m) ^ 2 := fun m => by simp only [hpair, hℓd, if_true, sq]
        simp_rw [this]
        exact hfℓ_sq_mean ℓ (hS_pr ℓ hℓ) (hS_nd ℓ hℓ)
      · simp only [if_neg hde, mul_zero]
        have hne_pf : d.primeFactors ≠ e.primeFactors := by
          intro heq
          have hd_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have he_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
          have hfact : ∀ x : ℕ, 0 < x → Squarefree x → ∏ ℓ ∈ x.primeFactors, ℓ = x := by
            intro x hx hsq
            have h1 : ∀ ℓ ∈ x.primeFactors, x.factorization ℓ = 1 := fun ℓ hℓ => by
              have hℓp := Nat.prime_of_mem_primeFactors hℓ
              have hge := Nat.Prime.factorization_pos_of_dvd hℓp hx.ne' (Nat.dvd_of_mem_primeFactors hℓ)
              have hle : x.factorization ℓ ≤ 1 := by
                by_contra hc; push Not at hc
                exact hℓp.not_isUnit (hsq ℓ (by rw [← sq]; exact (Nat.pow_dvd_pow ℓ hc).trans (Nat.ordProj_dvd x ℓ)))
              omega
            calc ∏ ℓ ∈ x.primeFactors, ℓ
                = ∏ ℓ ∈ x.primeFactors, ℓ ^ x.factorization ℓ :=
                  Finset.prod_congr rfl fun ℓ hℓ => by rw [h1 ℓ hℓ, pow_one]
              _ = x.factorization.prod (fun p e => p ^ e) := by
                  rw [Finsupp.prod_of_support_subset _ (Nat.support_factorization x).le _ (fun _ _ => by simp)]
              _ = x := Nat.prod_factorization_pow_eq_self hx.ne'
          exact hde ((hfact d hd_pos (Finset.mem_filter.mp hd).2.1).symm.trans
            (by rw [heq]; exact hfact e he_pos (Finset.mem_filter.mp he).2.1))
        obtain ⟨ℓ, hℓS, hsym⟩ : ∃ ℓ ∈ S, (ℓ ∈ d.primeFactors ∧ ℓ ∉ e.primeFactors) ∨
            (ℓ ∉ d.primeFactors ∧ ℓ ∈ e.primeFactors) := by
          by_contra hc; push Not at hc
          apply hne_pf; ext ℓ
          constructor
          · intro h1; exact (hc ℓ (Finset.mem_union_left _ h1)).1 h1
          · intro h2; by_contra h1; exact (hc ℓ (Finset.mem_union_right _ h2)).2 h1 h2
        refine Finset.prod_eq_zero hℓS ?_
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : ∀ m, hpair ℓ m = fℓ ℓ m := fun m => by simp only [hpair, h1, h2, if_true, if_false, mul_one]
          simp_rw [this]; exact hfℓ_mean ℓ (hS_pr ℓ hℓS) (hS_nd ℓ hℓS)
        · have : ∀ m, hpair ℓ m = fℓ ℓ m := fun m => by simp only [hpair, h1, h2, if_true, if_false, one_mul]
          simp_rw [this]; exact hfℓ_mean ℓ (hS_pr ℓ hℓS) (hS_nd ℓ hℓS)
    have hshift_sum : ∀ a : ℕ, ∑ m ∈ Finset.Ico a (a + L), fd d m * fd e m =
        (L : ℝ) * (if d = e then gd d else 0) := by
      intro a
      induction a with
      | zero => simpa using hsum_L
      | succ a ih =>
        have h1 := Finset.sum_Ico_succ_top (a := a + 1) (b := a + L) (by omega)
          (f := fun m => fd d m * fd e m)
        have h2 := Finset.sum_Ico_eq_sum_range (f := fun m => fd d m * fd e m) a (a + L)
        have h3 := Finset.sum_eq_sum_Ico_succ_bot (a := a) (b := a + L) (by omega)
          (f := fun m => fd d m * fd e m)
        have heq_t := hper_L a
        rw [show a + 1 + L = a + L + 1 by omega]
        linarith
    have hblock_sum : ∀ q : ℕ, ∑ m ∈ Finset.Ico 1 (1 + q * L), fd d m * fd e m =
        ((q * L : ℕ) : ℝ) * (if d = e then gd d else 0) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have hsplit := (Finset.sum_Ico_consecutive (f := fun m => fd d m * fd e m)
          (m := 1) (n := 1 + q * L) (k := 1 + (q + 1) * L)
          (Nat.le_add_right 1 _) (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.le_succ q)) 1)).symm
        rw [hsplit, ih, show 1 + (q + 1) * L = (1 + q * L) + L by ring, hshift_sum]
        push_cast; ring
    have hsplitX : Finset.Icc 1 X = Finset.Ico 1 (1 + (X / L) * L) ∪
        Finset.Ico (1 + (X / L) * L) (X + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      have := Nat.div_mul_le_self X L
      omega
    have hdisjX : Disjoint (Finset.Ico 1 (1 + (X / L) * L))
        (Finset.Ico (1 + (X / L) * L) (X + 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
    have hrem_bd : ∑ m ∈ Finset.Ico (1 + (X / L) * L) (X + 1), fd d m * fd e m ≤
        (L : ℝ) * (d : ℝ) * (e : ℝ) := by
      have hcard : (Finset.Ico (1 + (X / L) * L) (X + 1)).card ≤ L := by
        simp only [Nat.card_Ico]
        have h1 := Nat.div_add_mod X L
        have h2 := Nat.mod_lt X hL_pos
        have h3 : X / L * L = L * (X / L) := Nat.mul_comm _ _
        omega
      calc ∑ m ∈ Finset.Ico (1 + (X / L) * L) (X + 1), fd d m * fd e m
          ≤ ∑ _m ∈ Finset.Ico (1 + (X / L) * L) (X + 1), ((d : ℝ) * (e : ℝ)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have h1 := (abs_le.mp (hfd_abs_le d hd m)).2
            have h2 := (abs_le.mp (hfd_abs_le e he m)).2
            have h1' := (abs_le.mp (hfd_abs_le d hd m)).1
            have h2' := (abs_le.mp (hfd_abs_le e he m)).1
            calc fd d m * fd e m ≤ |fd d m * fd e m| := le_abs_self _
              _ = |fd d m| * |fd e m| := abs_mul _ _
              _ ≤ (d : ℝ) * (e : ℝ) := mul_le_mul (hfd_abs_le d hd m) (hfd_abs_le e he m) (abs_nonneg _) (by positivity)
        _ = ((Finset.Ico (1 + (X / L) * L) (X + 1)).card : ℝ) * ((d : ℝ) * (e : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (d : ℝ) * (e : ℝ) := by
            have hcR : ((Finset.Ico (1 + X / L * L) (X + 1)).card : ℝ) ≤ (L : ℝ) := by
              exact_mod_cast hcard
            have := mul_le_mul_of_nonneg_right hcR (by positivity : (0 : ℝ) ≤ (d : ℝ) * (e : ℝ))
            linarith
    have hmain_bd : ((X / L * L : ℕ) : ℝ) * (if d = e then gd d else 0) ≤
        (X : ℝ) * (if d = e then gd d else 0) := by
      refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self X L) ?_
      split_ifs with hde
      · exact hgd_nonneg d hd
      · exact le_rfl
    rw [hsplitX, Finset.sum_union hdisjX, hblock_sum]
    have hLde : (L : ℝ) * (d : ℝ) * (e : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2 := by
      have h1 : (L : ℝ) ≤ (d : ℝ) * (e : ℝ) := by exact_mod_cast hL_le
      have h2 : (L : ℝ) * ((d : ℝ) * (e : ℝ)) ≤ ((d : ℝ) * (e : ℝ)) * ((d : ℝ) * (e : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hnn : 0 ≤ (d : ℝ) ^ 2 * (e : ℝ) ^ 2 := by positivity
      linarith [show (L : ℝ) * (d : ℝ) * (e : ℝ) = (L : ℝ) * ((d : ℝ) * (e : ℝ)) by ring,
        show ((d : ℝ) * (e : ℝ)) * ((d : ℝ) * (e : ℝ)) = (d : ℝ) ^ 2 * (e : ℝ) ^ 2 by ring]
    linarith
  have hsq_sum : ∑ m ∈ Finset.Icc 1 X, (∑ d ∈ Dt, fd d m) ^ 2 ≤
      (X : ℝ) * G + 2 * (R : ℝ) ^ 6 := by
    have hexp : ∀ m, (∑ d ∈ Dt, fd d m) ^ 2 = ∑ d ∈ Dt, ∑ e ∈ Dt, fd d m * fd e m := fun m => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ d ∈ Dt, ∑ m ∈ Finset.Icc 1 X, ∑ e ∈ Dt, fd d m * fd e m
        = ∑ d ∈ Dt, ∑ e ∈ Dt, ∑ m ∈ Finset.Icc 1 X, fd d m * fd e m :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ d ∈ Dt, ∑ e ∈ Dt,
            ((X : ℝ) * (if d = e then gd d else 0) + 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hcorr_X d hd e he
      _ = (X : ℝ) * G + 2 * (∑ d ∈ Dt, (d : ℝ) ^ 2) ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => by simp [hd]
          · calc ∑ d ∈ Dt, ∑ e ∈ Dt, 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2
                = 2 * ∑ d ∈ Dt, ∑ e ∈ Dt, (d : ℝ) ^ 2 * (e : ℝ) ^ 2 := by
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              _ = 2 * (∑ d ∈ Dt, (d : ℝ) ^ 2) ^ 2 := by
                  congr 1; rw [sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      _ ≤ (X : ℝ) * G + 2 * (R : ℝ) ^ 6 := by
          have hcard : Dt.card ≤ R := by
            calc Dt.card ≤ (Finset.Icc 1 R).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = R := by simp
          have hdsq : ∑ d ∈ Dt, (d : ℝ) ^ 2 ≤ (R : ℝ) ^ 3 := by
            calc ∑ d ∈ Dt, (d : ℝ) ^ 2
                ≤ ∑ _d ∈ Dt, (R : ℝ) ^ 2 := Finset.sum_le_sum fun d hd =>
                  pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2) 2
              _ = (Dt.card : ℝ) * (R : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (R : ℝ) * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
              _ = (R : ℝ) ^ 3 := by ring
          have hsq_dt := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hdsq 2
          linarith [show ((R : ℝ) ^ 3) ^ 2 = (R : ℝ) ^ 6 by ring]
  have hG_lb : (Real.log (X : ℝ)) ^ 2 / (400 * sieveW t) ≤ G := by
    let r := Nat.sqrt R
    have hr_sq : r ^ 2 ≤ R := by simpa [sq] using Nat.sqrt_le R
    have hR_lt : R < (r + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt R
    let Ar := (Finset.Icc 1 r).filter fun a => Nat.Coprime a (2 * t)
    have hSr_ge : (∏ ℓ ∈ (2 * t).primeFactors, (1 - (ℓ : ℝ)⁻¹)) * Hsum r ≤ ∑ a ∈ Ar, (a : ℝ)⁻¹ := by
      have hind : ∀ (T : Finset ℕ) (Q : ℕ), (∀ ℓ ∈ T, ℓ.Prime) →
          (∏ ℓ ∈ T, (1 - (ℓ : ℝ)⁻¹)) *
            (∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a Q), (a : ℝ)⁻¹) ≤
          ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a (Q * ∏ ℓ ∈ T, ℓ)), (a : ℝ)⁻¹ := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro Q _; simp
        | @insert ℓ T hℓ ih =>
          intro Q hT
          rw [Finset.prod_insert hℓ, Finset.prod_insert hℓ,
            show Q * (ℓ * ∏ p ∈ T, p) = (Q * ℓ) * ∏ p ∈ T, p by ring, mul_comm (1 - (ℓ : ℝ)⁻¹), mul_assoc]
          have h1 := harm_coprime_step r Q ℓ (hT ℓ (Finset.mem_insert_self ℓ T))
          have hpos : 0 ≤ ∏ p ∈ T, (1 - (p : ℝ)⁻¹) := Finset.prod_nonneg fun p hp => by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT p (Finset.mem_insert_of_mem hp)).two_le
            have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) this
            linarith
          exact (mul_le_mul_of_nonneg_left h1 hpos).trans (ih (Q * ℓ) fun p hp => hT p (Finset.mem_insert_of_mem hp))
      have h := hind (2 * t).primeFactors 1 (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      rw [one_mul] at h
      have h1_sum : ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a 1), (a : ℝ)⁻¹ = Hsum r := by
        unfold Hsum
        have : (Finset.Icc 1 r).filter (fun a => Nat.Coprime a 1) = Finset.Icc 1 r := by
          ext a; simp
        rw [this]
        refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
        · intro a ha; have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
        · intro a₁ h1 a₂ h2 heq; have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
        · intro k hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
        · intro a ha; have := (Finset.mem_Icc.mp ha).1; congr 1; exact_mod_cast (Nat.sub_add_cancel this).symm
      rw [h1_sum] at h
      refine h.trans (le_of_eq (by
        congr 1; ext a; simp only [Ar, Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        constructor
        · intro hc; rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hp_pf : p ∈ (2 * t).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), by omega⟩
          exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd (hpd.trans (Nat.gcd_dvd_left _ _))
            (Finset.dvd_prod_of_mem id hp_pf))
        · intro hc; exact Nat.Coprime.prod_right fun p hp =>
            (hp |> fun h => hc.coprime_dvd_right (Nat.dvd_of_mem_primeFactors h))))
    have hlog_r : Real.log (X : ℝ) ≤ 20 * Real.log ((r + 1 : ℕ) : ℝ) := by
      have hX_le : X ≤ (r + 1) ^ 20 := by
        calc X ≤ (R + 1) ^ 10 := (lt_nthRoot10_succ_pow X).le
          _ ≤ ((r + 1) ^ 2) ^ 10 := Nat.pow_le_pow_left hR_lt 10
          _ = (r + 1) ^ 20 := by ring
      have hX_leR : (X : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 20 := by exact_mod_cast hX_le
      have h := Real.log_le_log (by positivity : (0 : ℝ) < X) hX_leR
      rw [Real.log_pow] at h; simpa only [Nat.cast_ofNat] using h
    have hprod_pos : 0 < ∏ ℓ ∈ (2 * t).primeFactors, (1 - (ℓ : ℝ)⁻¹) :=
      Finset.prod_pos fun ℓ hℓ => by
        have : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le
        have : (ℓ : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) this
        linarith
    have hSr_sq : (Real.log (X : ℝ)) ^ 2 / (400 * sieveW t) ≤ (∑ a ∈ Ar, (a : ℝ)⁻¹) ^ 2 := by
      have h1 : (∏ ℓ ∈ (2 * t).primeFactors, (1 - (ℓ : ℝ)⁻¹)) * (Real.log (X : ℝ) / 20) ≤
          ∑ a ∈ Ar, (a : ℝ)⁻¹ := by
        refine (mul_le_mul_of_nonneg_left ?_ hprod_pos.le).trans hSr_ge
        exact (by linarith : Real.log (X : ℝ) / 20 ≤ Real.log ((r + 1 : ℕ) : ℝ)).trans (Hsum_ge_log_succ r)
      have hsq := pow_le_pow_left₀ (mul_nonneg hprod_pos.le
        (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) (by norm_num))) h1 2
      have hW_inv : (∏ ℓ ∈ (2 * t).primeFactors, (1 - (ℓ : ℝ)⁻¹)) ^ 2 = (sieveW t)⁻¹ := by
        unfold sieveW; rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ => (inv_inv _).symm
      rw [mul_pow, hW_inv, div_pow] at hsq
      calc (Real.log (X : ℝ)) ^ 2 / (400 * sieveW t)
          = (sieveW t)⁻¹ * ((Real.log (X : ℝ)) ^ 2 / 20 ^ 2) := by ring
        _ ≤ (∑ a ∈ Ar, (a : ℝ)⁻¹) ^ 2 := hsq
    have hG_ge_Sr_sq : (∑ a ∈ Ar, (a : ℝ)⁻¹) ^ 2 ≤ G := by
      let rad : ℕ → ℕ := fun n => ∏ ℓ ∈ n.primeFactors, ℓ
      have hrad_mem : ∀ p ∈ Ar ×ˢ Ar, rad (p.1 * p.2) ∈ Dt := by
        intro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨haI, haC⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbI, hbC⟩ := Finset.mem_filter.mp hb
        have hpos : 0 < a * b := Nat.mul_pos (Finset.mem_Icc.mp haI).1 (Finset.mem_Icc.mp hbI).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.prod_pos fun ℓ hℓ =>
            (Nat.prime_of_mem_primeFactors hℓ).pos, ?_⟩, ?_, ?_⟩
        · calc rad (a * b) ≤ a * b := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _)
            _ ≤ r * r := Nat.mul_le_mul (Finset.mem_Icc.mp haI).2 (Finset.mem_Icc.mp hbI).2
            _ = r ^ 2 := by ring
            _ ≤ R := hr_sq
        · exact finset_squarefree_prod_primes fun x hx => Nat.prime_of_mem_primeFactors hx
        · exact Nat.Coprime.prod_left fun ℓ hℓ =>
            (haC.mul_left hbC).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hℓ)
      have hgroup : ∀ d ∈ Dt, ∑ p ∈ (Ar ×ˢ Ar).filter (fun p => rad (p.1 * p.2) = d),
          ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ ≤ gd d := fun d hd =>
        sieve_group_bound t r d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          (Finset.mem_filter.mp hd).2.2
      calc (∑ a ∈ Ar, (a : ℝ)⁻¹) ^ 2
          = ∑ p ∈ Ar ×ˢ Ar, ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ := by
            rw [sq, Finset.sum_mul, Finset.sum_product]
            refine Finset.sum_congr rfl fun a _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [mul_inv]
        _ = ∑ d ∈ Dt, ∑ p ∈ (Ar ×ˢ Ar).filter (fun p => rad (p.1 * p.2) = d),
              ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ := by
            symm
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨rad (p.1 * p.2), hrad_mem p hp, hp, rfl⟩⟩
            · intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro p h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ d ∈ Dt, gd d := Finset.sum_le_sum hgroup
    exact hSr_sq.trans hG_ge_Sr_sq
  let Pset := (Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + t).Prime ∧ m + t ≤ X
  let Pbig := Pset.filter fun m => R < m
  have hPsmall : ((Pset \ Pbig).card : ℝ) ≤ (R : ℝ) := by
    have hsub : Pset \ Pbig ⊆ Finset.Icc 1 R := by
      intro m hm
      obtain ⟨hmP, hmnb⟩ := Finset.mem_sdiff.mp hm
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmP).1).1
      have hle : m ≤ R := by
        by_contra hc; push Not at hc
        exact hmnb (Finset.mem_filter.mpr ⟨hmP, hc⟩)
      exact Finset.mem_Icc.mpr ⟨h1, hle⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hPbig : (Pbig.card : ℝ) * G ^ 2 ≤ ∑ m ∈ Finset.Icc 1 X, (∑ d ∈ Dt, fd d m) ^ 2 := by
    calc (Pbig.card : ℝ) * G ^ 2
        = ∑ _m ∈ Pbig, G ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ m ∈ Pbig, (∑ d ∈ Dt, fd d m) ^ 2 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          obtain ⟨hmP, hmR⟩ := Finset.mem_filter.mp hm
          obtain ⟨_, hm_pr, hmt_pr, _⟩ := Finset.mem_filter.mp hmP
          congr 1; refine Finset.sum_congr rfl fun d hd => ?_
          refine Finset.prod_congr rfl fun ℓ hℓ => ?_
          have hℓp := Nat.prime_of_mem_primeFactors hℓ
          have hℓR : ℓ ≤ R := (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            (Nat.dvd_of_mem_primeFactors hℓ)).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
          have hnd : ¬ ℓ ∣ m * (m + t) := by
            intro hdv
            rcases hℓp.dvd_mul.mp hdv with h1 | h2
            · have := (Nat.prime_dvd_prime_iff_eq hℓp hm_pr).mp h1; omega
            · have := (Nat.prime_dvd_prime_iff_eq hℓp hmt_pr).mp h2; omega
          dsimp [fℓ, gℓ]; rw [if_neg hnd]
      _ ≤ ∑ m ∈ Finset.Icc 1 X, (∑ d ∈ Dt, fd d m) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun m hm =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1) (fun _ _ _ => sq_nonneg _)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog_sq := log_sq_le_1600_nthRoot10 hX
  have hW1 : 1 ≤ sieveW t := sieveW_ge_one t
  have hR6_le : (R : ℝ) ^ 6 * (Real.log (X : ℝ)) ^ 2 ≤ 1600 * (X : ℝ) := by
    have hR7 : R ^ 7 ≤ X := (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by norm_num : 7 ≤ 10)).trans hR10
    calc (R : ℝ) ^ 6 * (Real.log (X : ℝ)) ^ 2
        ≤ (R : ℝ) ^ 6 * (1600 * (R : ℝ)) := mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = 1600 * ((R ^ 7 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 1600 * (X : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hR7) (by norm_num)
  have hR_le : (R : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ 1600 * (X : ℝ) := by
    have hR2X : R ^ 2 ≤ X := (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by norm_num : 2 ≤ 10)).trans hR10
    calc (R : ℝ) * (Real.log (X : ℝ)) ^ 2
        ≤ (R : ℝ) * (1600 * (R : ℝ)) := mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = 1600 * ((R ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 1600 * (X : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hR2X) (by norm_num)
  have hPbig_bd : (Pbig.card : ℝ) ≤ (X : ℝ) / G + 2 * (R : ℝ) ^ 6 := by
    have h1_le_G2 : 1 ≤ G ^ 2 := by
      have := mul_le_mul hG_ge_one hG_ge_one zero_le_one (by linarith : 0 ≤ G)
      linarith [show G * G = G ^ 2 by ring]
    have h1 : (Pbig.card : ℝ) ≤ ((X : ℝ) * G + 2 * (R : ℝ) ^ 6) / G ^ 2 := by
      rw [le_div_iff₀ (pow_pos (by linarith : 0 < G) 2)]
      exact hPbig.trans hsq_sum
    have h2 : (X : ℝ) * G / G ^ 2 = (X : ℝ) / G := by
      have : G ≠ 0 := by linarith
      field_simp
    have h3 : 2 * (R : ℝ) ^ 6 / G ^ 2 ≤ 2 * (R : ℝ) ^ 6 :=
      div_le_self (by positivity) h1_le_G2
    rw [add_div, h2] at h1; linarith
  have hXG_bd : (X : ℝ) / G ≤ 400 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by linarith) (pow_pos hlog_pos 2)]
    have hmul1 : (Real.log (X : ℝ)) ^ 2 ≤ G * (400 * sieveW t) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 400 * sieveW t)).mp hG_lb
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by positivity : (0 : ℝ) ≤ (X : ℝ))
    linarith [show (X : ℝ) * (G * (400 * sieveW t)) = 400 * (X : ℝ) * sieveW t * G by ring]
  have hcard_eq : (Pset.card : ℝ) = ((Pset \ Pbig).card : ℝ) + (Pbig.card : ℝ) := by
    have hsub : Pbig ⊆ Pset := Finset.filter_subset _ _
    exact_mod_cast (by rw [Finset.card_sdiff_of_subset hsub]; exact (Nat.sub_add_cancel (Finset.card_le_card hsub)).symm)
  rw [hcard_eq]
  have hR_div : (R : ℝ) ≤ 1600 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 2)]
    have h1 := mul_le_mul_of_nonneg_left hW1 (by positivity : (0 : ℝ) ≤ 1600 * (X : ℝ))
    linarith
  have hR6_div : 2 * (R : ℝ) ^ 6 ≤ 3200 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 2)]
    have h1 := mul_le_mul_of_nonneg_left hW1 (by positivity : (0 : ℝ) ≤ 3200 * (X : ℝ))
    linarith
  have htot : (R : ℝ) + 400 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 + 2 * (R : ℝ) ^ 6 ≤
      5200 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 := by
    rw [show (5200 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2) =
      1600 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 +
      400 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 +
      3200 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2 by ring]
    linarith
  linarith

/-! ### Chebyshev lower bound, Abel summation, and vanishing continuous Fourier modes -/

lemma chebyshev_pi_lb {n : ℕ} (hn : 100 ≤ n) :
    (n : ℝ) / (4 * Real.log (n : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_n1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 0.3 * (n : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.log ((n + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
      have hs : (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
      conv_lhs => rw [← hs]
      rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    have h3 : 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 0.3 * (n : ℝ) := by
      have hsq : (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (0.3 * (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hnr : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; nlinarith
      nlinarith [Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)]
    linarith
  have hpi := Chebyshev.pi_ge n
  have hnum : (n : ℝ) / 4 ≤ (n : ℝ) * Real.log 2 - Real.log ((n + 1 : ℕ) : ℝ) := by
    have hnr : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc (n : ℝ) / (4 * Real.log (n : ℝ))
      = ((n : ℝ) / 4) / Real.log (n : ℝ) := by ring
    _ ≤ ((n : ℝ) * Real.log 2 - Real.log ((n + 1 : ℕ) : ℝ)) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hnum hlog_pos.le
    _ ≤ (Nat.primeCounting n : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hpi

lemma primes_Icc_card_eq (n : ℕ) :
    ((Finset.Icc 1 n).filter Nat.Prime).card = Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · intro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
  · intro ⟨h1, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩

lemma abel_sum_Icc {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℕ → E) {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ((n : ℝ)⁻¹) • a n =
      ((X : ℝ)⁻¹) • (∑ k ∈ Finset.Icc 1 X, a k) +
      ∑ n ∈ Finset.Icc 1 (X - 1), (((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) • (∑ k ∈ Finset.Icc 1 n, a k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hX
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (m + 1 + 1 - 1) = insert (m + 1) (Finset.Icc 1 (m + 1 - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm1 : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
    have hnm2 : m + 1 ∉ Finset.Icc 1 (m + 1 - 1) := by simp
    rw [h1, Finset.sum_insert hnm1, h2, Finset.sum_insert hnm2, Finset.sum_insert hnm1,
      ih (by omega : 1 ≤ m + 1)]
    simp only [smul_add, sub_smul]
    abel

lemma prime_inv_sum_tendsto :
    Tendsto (fun X : ℕ => ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹) atTop atTop := by
  have hlog_step : ∀ n : ℕ, 2 ≤ n →
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
        ((n : ℝ) * Real.log (n : ℝ))⁻¹ := by
    intro n hn
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    rw [← Real.log_div hln1.ne' hln.ne']
    calc Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ))
        ≤ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hln1 hln)
      _ = (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by field_simp
      _ ≤ (n : ℝ)⁻¹ / Real.log (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hln.le
          rw [← Real.log_div (by positivity : (0 : ℝ) < (n + 1 : ℕ)).ne' (by positivity : (0 : ℝ) < n).ne']
          calc Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
              ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
            _ = (n : ℝ)⁻¹ := by push_cast; field_simp; ring
      _ = ((n : ℝ) * Real.log (n : ℝ))⁻¹ := by rw [div_eq_mul_inv, mul_inv]
  have htel : ∀ M : ℕ, 100 ≤ M →
      Real.log (Real.log ((M : ℕ) : ℝ)) - Real.log (Real.log (100 : ℝ)) ≤
        ∑ n ∈ Finset.Ico 100 M, ((n : ℝ) * Real.log (n : ℝ))⁻¹ := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have := hlog_step m (by omega)
      linarith
  have hge : ∀ X : ℕ, 101 ≤ X →
      (1 / 8 : ℝ) * (Real.log (Real.log (X : ℝ)) - Real.log (Real.log (100 : ℝ))) ≤
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹ := by
    intro X hX
    have hab := abel_sum_Icc (fun n : ℕ => if n.Prime then (1 : ℝ) else 0) (by omega : 1 ≤ X)
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hab
    have hcard_eq : ∀ n : ℕ, ((Finset.Icc 1 n).filter Nat.Prime).card = Nat.primeCounting n := primes_Icc_card_eq
    have hlow1 : ∑ n ∈ Finset.Ico 100 X,
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.primeCounting n : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹ := by
      rw [hab]
      have hterm0 : 0 ≤ (X : ℝ)⁻¹ * (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) := by positivity
      have hsub : Finset.Ico 100 X ⊆ Finset.Icc 1 (X - 1) := by
        intro n hn; have := Finset.mem_Ico.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum_nn : ∀ n ∈ Finset.Icc 1 (X - 1),
          0 ≤ ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) := by
        intro n hn
        have hn1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
        refine mul_nonneg (sub_nonneg.mpr (inv_anti₀ hn1 (by exact_mod_cast Nat.le_succ n))) (by positivity)
      calc ∑ n ∈ Finset.Ico 100 X, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.primeCounting n : ℝ)
          = ∑ n ∈ Finset.Ico 100 X, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) *
              (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) := by
            refine Finset.sum_congr rfl fun n _ => by rw [hcard_eq]
        _ ≤ ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) *
              (((Finset.Icc 1 n).filter Nat.Prime).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => hsum_nn n hn
        _ ≤ _ := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact le_add_of_nonneg_left (by positivity)
    have hlow2 : (1 / 8 : ℝ) * ∑ n ∈ Finset.Ico 100 X, ((n : ℝ) * Real.log (n : ℝ))⁻¹ ≤
        ∑ n ∈ Finset.Ico 100 X, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.primeCounting n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn100 : 100 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnr : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hdiff_ge : (2 * (n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
        rw [show (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ by
          push_cast; field_simp; ring]
        refine inv_anti₀ (by positivity) ?_
        push_cast; nlinarith
      calc (1 / 8 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))⁻¹
          = (2 * (n : ℝ) ^ 2)⁻¹ * ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
            field_simp; ring
        _ ≤ ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.primeCounting n : ℝ) :=
            mul_le_mul hdiff_ge (chebyshev_pi_lb hn100) (by positivity) (by
              exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ n)))
    exact (mul_le_mul_of_nonneg_left (htel X (by omega)) (by norm_num)).trans (hlow2.trans hlow1)
  rw [tendsto_atTop_atTop]
  intro B
  have hloglog : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hloglog (8 * B + Real.log (Real.log 100))
  refine ⟨max M 101, fun X hX => ?_⟩
  have h1 := hge X (le_of_max_le_right hX)
  have h2 := hM X (le_of_max_le_left hX)
  linarith

lemma nu_fourier_eq_zero (s : ℕ → Bool) (μ : Measure Tcircle) [IsProbabilityMeasure μ]
    (hF : ∀ n : ℤ, ∫ x : Tcircle, @fourier 1 n x ∂μ = (corr s n : ℂ))
    {h : ℕ} (hh : 1 ≤ h) :
    ∫ x : Tcircle, @fourier 1 (h : ℤ) x ∂(μ.restrict {t : Tcircle | IsRatT t}ᶜ) = 0 := by
  let ratAll : Set Tcircle := {t : Tcircle | IsRatT t}
  have hrat_count : ratAll.Countable := by
    have heq : ratAll = ⋃ q : ℕ, if 1 ≤ q then (ratSet q : Set Tcircle) else ∅ := by
      ext t; simp only [ratAll, Set.mem_setOf_eq, Set.mem_iUnion, isRatT_iff_exists_ratSet]
      constructor
      · intro ⟨q, hq, ht⟩; exact ⟨q, by simp [hq, ht]⟩
      · intro ⟨q, hq⟩; by_cases h1 : 1 ≤ q
        · simp [h1] at hq; exact ⟨q, h1, hq⟩
        · simp [h1] at hq
    rw [heq]
    exact Set.countable_iUnion fun q => by
      split_ifs
      · exact Finset.countable_toSet _
      · exact Set.countable_empty
  have hrat_meas : MeasurableSet ratAll := hrat_count.measurableSet
  let μr : Measure Tcircle := μ.restrict ratAll
  let ν : Measure Tcircle := μ.restrict ratAllᶜ
  haveI : IsFiniteMeasure μr := inferInstance
  haveI : IsFiniteMeasure ν := inferInstance
  have hμ_split : μ = μr + ν := (Measure.restrict_add_restrict_compl hrat_meas).symm
  have hν_noatom : ∀ t : Tcircle, ν {t} = 0 := by
    intro t
    by_cases ht : t ∈ ratAll
    · dsimp [ν]
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      have : ({t} : Set Tcircle) ∩ ratAllᶜ = ∅ := by ext x; simp [ht]
      rw [this, measure_empty]
    · have h0 := atom_irrational_eq_zero s μ hF ht
      have hμ0 : μ {t} = 0 := by
        have := (ENNReal.toReal_eq_zero_iff (μ {t})).mp h0
        exact this.resolve_right (measure_ne_top μ _)
      exact le_antisymm ((Measure.restrict_le_self {t}).trans_eq hμ0) (by simp)
  have hμr_tendsto : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ p : ℕ, p.Prime → Q < p →
      ‖∫ x : Tcircle, @fourier 1 ((p * h : ℕ) : ℤ) x ∂μr -
        ∫ x : Tcircle, @fourier 1 (h : ℤ) x ∂μr‖ ≤ ε := by
    intro ε hε
    let U : ℕ → Set Tcircle := fun Q => ⋃ q ∈ Finset.Icc 1 Q, (ratSet q : Set Tcircle)
    have hU_mono : Monotone U := fun a b hab x hx => by
      obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨q, Finset.Icc_subset_Icc_right hab hq, hxq⟩
    have hU_union : ⋃ Q : ℕ, U Q = ratAll := by
      ext t; simp only [U, ratAll, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_coe,
        Set.mem_setOf_eq, isRatT_iff_exists_ratSet]
      exact ⟨fun ⟨_, q, ⟨h1, _⟩, ht⟩ => ⟨q, h1, ht⟩, fun ⟨q, h1, ht⟩ => ⟨q, q, ⟨h1, le_rfl⟩, ht⟩⟩
    have ht_meas : Tendsto (fun Q => (μr (U Q)).toReal) atTop (nhds (μr ratAll).toReal) := by
      rw [← hU_union]
      have h1 := tendsto_measure_iUnion_atTop (μ := μr) hU_mono
      exact (ENNReal.continuousAt_toReal (measure_ne_top μr _)).tendsto.comp h1
    have htail := Metric.tendsto_nhds.mp ht_meas (ε / 2) (by linarith)
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp htail
    refine ⟨Q, fun p hp hQp => ?_⟩
    have hU_sub : U Q ⊆ ratAll := fun t ht => by
      rw [← hU_union]; exact Set.mem_iUnion.mpr ⟨Q, ht⟩
    have hU_meas : MeasurableSet (U Q) :=
      Finset.measurableSet_biUnion _ fun _ _ => Finset.measurableSet _
    have hU_eq : ∫ x in U Q, @fourier 1 ((p * h : ℕ) : ℤ) x ∂μr =
        ∫ x in U Q, @fourier 1 (h : ℤ) x ∂μr := by
      have hfin : ∀ (m : ℤ), ∫ x in U Q, @fourier 1 m x ∂μr =
          ∑ q ∈ Finset.Icc 1 Q, ∑ t ∈ ratSet q, (μ {t}).toReal • @fourier 1 m t := by
        intro m
        have hdisj_q : Set.PairwiseDisjoint (↑(Finset.Icc 1 Q) : Set ℕ)
            (fun q => (ratSet q : Set Tcircle)) := fun q1 h1 q2 h2 hne =>
          Finset.disjoint_coe.mpr (ratSet_disjoint (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1 hne)
        have hi : Integrable (fun x : Tcircle => @fourier 1 m x) μr :=
          (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [show U Q = ⋃ q ∈ Finset.Icc 1 Q, (ratSet q : Set Tcircle) from rfl,
          integral_biUnion_finset (Finset.Icc 1 Q) (fun q _ => Finset.measurableSet _) hdisj_q
            (fun _ _ => hi.integrableOn)]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [show (ratSet q : Set Tcircle) = ⋃ t ∈ ratSet q, ({t} : Set Tcircle) by ext x; simp,
          integral_biUnion_finset (ratSet q) (fun t _ => measurableSet_singleton t)
            (fun t1 _ t2 _ hne => Set.disjoint_singleton.mpr hne)
            (fun _ _ => hi.integrableOn)]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [integral_singleton, Measure.real_def]
        have ht_rat : t ∈ ratAll :=
          (isRatT_iff_exists_ratSet t).mpr ⟨q, (Finset.mem_Icc.mp hq).1, ht⟩
        dsimp [μr]
        rw [Measure.restrict_apply (measurableSet_singleton t), Set.singleton_inter_of_mem ht_rat]
      rw [hfin, hfin]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
      have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hdvd => by
        have := Nat.le_of_dvd hq1 hdvd; omega
      by_cases hq2 : q = 1
      · subst hq2; simp [ratSet_one, fourier_eval_zero]
      · have hqge2 : 2 ≤ q := by omega
        have hbij : ∑ t ∈ ratSet q, (μ {t}).toReal • @fourier 1 ((p * h : ℕ) : ℤ) t =
            ∑ t ∈ ratSet q, (μ {p • t}).toReal • @fourier 1 (h : ℤ) (p • t) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have huni := atom_uniform s μ hF hqge2 ht (ratSet_smul_mem hq1 hcop ht)
          rw [huni]; congr 1
          rw [fourier_one_nat_smul, Nat.cast_mul]
        rw [hbij]
        refine Finset.sum_bij (fun t _ => p • t) (fun t ht => ratSet_smul_mem hq1 hcop ht)
          (fun t₁ ht₁ t₂ ht₂ heq => ?_) (fun t₂ ht₂ => ?_) (fun _ _ => rfl)
        · have hord1 := (mem_ratSet_iff hq1 t₁).mp ht₁
          have hord2 := (mem_ratSet_iff hq1 t₂).mp ht₂
          haveI : NeZero q := ⟨by omega⟩
          let up : (ZMod q)ˣ := ((ZMod.isUnit_iff_coprime p q).mpr hcop).unit
          let pinv : ℕ := (up⁻¹ : ZMod q).val
          have hmul : (pinv * p) % q = 1 % q := by
            have : ((pinv * p : ℕ) : ZMod q) = 1 := by
              push_cast; dsimp [pinv]; rw [ZMod.natCast_zmod_val]
              change (up⁻¹ : ZMod q) * (up : ZMod q) = 1; simp
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using this)
          have hsm : ∀ t ∈ ratSet q, (pinv * p) • t = t := fun t ht => by
            have hqt : q • t = 0 := (mem_ratSet_iff hq1 t).mp ht ▸ addOrderOf_nsmul_eq_zero t
            rw [show pinv * p = q * (pinv * p / q) + (pinv * p) % q from (Nat.div_add_mod _ _).symm,
              add_nsmul, mul_nsmul, hqt, nsmul_zero, zero_add, hmul,
              Nat.mod_eq_of_lt (by omega : 1 < q), one_nsmul]
          calc t₁ = (pinv * p) • t₁ := (hsm t₁ ht₁).symm
            _ = pinv • (p • t₁) := mul_nsmul' _ _ _
            _ = pinv • (p • t₂) := by rw [heq]
            _ = (pinv * p) • t₂ := (mul_nsmul' _ _ _).symm
            _ = t₂ := hsm t₂ ht₂
        · haveI : NeZero q := ⟨by omega⟩
          let up : (ZMod q)ˣ := ((ZMod.isUnit_iff_coprime p q).mpr hcop).unit
          let pinv : ℕ := ((up⁻¹ : (ZMod q)ˣ) : ZMod q).val
          have hcop_inv : Nat.Coprime pinv q := by
            rw [← ZMod.isUnit_iff_coprime]; dsimp only [pinv]; rw [ZMod.natCast_zmod_val]
            exact (up⁻¹ : (ZMod q)ˣ).isUnit
          refine ⟨pinv • t₂, ratSet_smul_mem hq1 hcop_inv ht₂, ?_⟩
          have hqt : q • t₂ = 0 := (mem_ratSet_iff hq1 t₂).mp ht₂ ▸ addOrderOf_nsmul_eq_zero t₂
          have hmul : (p * pinv) % q = 1 % q := by
            have : ((p * pinv : ℕ) : ZMod q) = 1 := by
              push_cast; dsimp only [pinv]; rw [ZMod.natCast_zmod_val]
              change (up : ZMod q) * ((up⁻¹ : (ZMod q)ˣ) : ZMod q) = 1; simp
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using this)
          rw [← mul_nsmul',
            show p * pinv = q * (p * pinv / q) + (p * pinv) % q from (Nat.div_add_mod _ _).symm,
            add_nsmul, mul_nsmul, hqt, nsmul_zero, zero_add, hmul, Nat.mod_eq_of_lt (by omega : 1 < q), one_nsmul]
    have hrem_bd : ∀ m : ℤ, ‖∫ x in ratAll \ U Q, @fourier 1 m x ∂μr‖ ≤ (μr ratAll).toReal - (μr (U Q)).toReal := by
      intro m
      calc ‖∫ x in ratAll \ U Q, @fourier 1 m x ∂μr‖
          ≤ ∫ x in ratAll \ U Q, ‖@fourier 1 m x‖ ∂μr := norm_integral_le_integral_norm _
        _ = (μr (ratAll \ U Q)).toReal := by
            simp_rw [fourier_one_norm]
            exact (setIntegral_const (1 : ℝ)).trans (by rw [smul_eq_mul, mul_one, Measure.real_def])
        _ = (μr ratAll).toReal - (μr (U Q)).toReal := by
            rw [measure_diff hU_sub hU_meas.nullMeasurableSet (measure_ne_top μr _),
              ENNReal.toReal_sub_of_le (measure_mono hU_sub) (measure_ne_top μr _)]
    have hsplit_int : ∀ m : ℤ, ∫ x, @fourier 1 m x ∂μr =
        (∫ x in U Q, @fourier 1 m x ∂μr) + (∫ x in ratAll \ U Q, @fourier 1 m x ∂μr) := by
      intro m
      have hi : Integrable (fun x : Tcircle => @fourier 1 m x) μr :=
        (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1 := setIntegral_union (s := U Q) (t := ratAll \ U Q) disjoint_sdiff_self_right
        (hrat_meas.diff hU_meas) hi.integrableOn hi.integrableOn
      rw [Set.union_diff_cancel hU_sub] at h1
      rw [← h1]
      have hcompl : μr ratAllᶜ = 0 := by
        dsimp [μr]; rw [Measure.restrict_apply hrat_meas.compl, Set.compl_inter_self, measure_empty]
      calc ∫ x : Tcircle, @fourier 1 m x ∂μr
          = ∫ x in Set.univ, @fourier 1 m x ∂μr := setIntegral_univ.symm
        _ = ∫ x in ratAll, @fourier 1 m x ∂μr :=
            MeasureTheory.setIntegral_congr_set (f := fun x : Tcircle => @fourier 1 m x)
              ((ae_eq_set (μ := μr)).mpr ⟨by
                have : (Set.univ \ ratAll : Set Tcircle) = ratAllᶜ := by ext x; simp
                rw [this]; exact hcompl, by
                have : (ratAll \ Set.univ : Set Tcircle) = ∅ := by ext x; simp
                rw [this, measure_empty]⟩)
    rw [hsplit_int ((p * h : ℕ) : ℤ), hsplit_int (h : ℤ), hU_eq, add_sub_add_left_eq_sub]
    have hdistQ := hQ Q le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (ENNReal.toReal_mono (measure_ne_top μr _) (measure_mono hU_sub)))] at hdistQ
    calc ‖(∫ x in ratAll \ U Q, @fourier 1 ((p * h : ℕ) : ℤ) x ∂μr) -
          (∫ x in ratAll \ U Q, @fourier 1 (h : ℤ) x ∂μr)‖
        ≤ ‖∫ x in ratAll \ U Q, @fourier 1 ((p * h : ℕ) : ℤ) x ∂μr‖ +
          ‖∫ x in ratAll \ U Q, @fourier 1 (h : ℤ) x ∂μr‖ := norm_sub_le _ _
      _ ≤ ((μr ratAll).toReal - (μr (U Q)).toReal) + ((μr ratAll).toReal - (μr (U Q)).toReal) :=
          add_le_add (hrem_bd _) (hrem_bd _)
      _ ≤ ε := by linarith
  -- Mean-square decay of (1/X) * ∑_{t=1}^X ‖ν̂(h*t)‖^2 → 0 by Fubini + DCT
  let νhat : ℤ → ℂ := fun m => ∫ x : Tcircle, @fourier 1 m x ∂ν
  have hmean_sq : Tendsto (fun X : ℕ => (X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2)
      atTop (nhds 0) := by
    have hprod_eq : ∀ X : ℕ, (X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2 =
        (∫ p : Tcircle × Tcircle,
          (X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2) ∂(ν.prod ν)).re := by
      intro X
      have hterm : ∀ t : ℕ, (‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2 : ℂ) =
          ∫ p : Tcircle × Tcircle, @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2) ∂(ν.prod ν) := by
        intro t
        have hsq : (‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2 : ℂ) =
            νhat ((h * t : ℕ) : ℤ) * star (νhat ((h * t : ℕ) : ℤ)) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [hsq]
        have hconj : star (νhat ((h * t : ℕ) : ℤ)) =
            ∫ y : Tcircle, @fourier 1 (-((h * t : ℕ) : ℤ)) y ∂ν := by
          change starRingEnd ℂ (∫ x : Tcircle, @fourier 1 ((h * t : ℕ) : ℤ) x ∂ν) = _
          rw [← integral_conj]
          refine integral_congr_ae (ae_of_all _ fun y => fourier_one_conj _ y)
        rw [hconj]
        have hprod := integral_prod_mul (μ := ν) (ν := ν)
          (fun x : Tcircle => @fourier 1 ((h * t : ℕ) : ℤ) x)
          (fun y : Tcircle => @fourier 1 (-((h * t : ℕ) : ℤ)) y)
        rw [← hprod]
        refine integral_congr_ae (ae_of_all _ fun p => (fourier_one_sub _ p.1 p.2).symm)
      have h1 : (((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2 : ℝ) : ℂ) =
          ∫ p : Tcircle × Tcircle,
            (((X : ℝ)⁻¹ : ℝ) : ℂ) * ∑ t ∈ Finset.Icc 1 X, @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2) ∂(ν.prod ν) := by
        rw [integral_const_mul]
        have hsum_int : ∫ p : Tcircle × Tcircle,
              ∑ t ∈ Finset.Icc 1 X, @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2) ∂(ν.prod ν) =
            ∑ t ∈ Finset.Icc 1 X, ∫ p : Tcircle × Tcircle,
              @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2) ∂(ν.prod ν) :=
          integral_finset_sum (Finset.Icc 1 X) fun t _ =>
            ((map_continuous (@fourier 1 ((h * t : ℕ) : ℤ))).comp (continuous_fst.sub continuous_snd)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [hsum_int, Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun t _ => ?_
        simpa only [Complex.ofReal_pow] using hterm t
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_re] at hre
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hre
    have hnull : (ν.prod ν) {p : Tcircle × Tcircle | h • (p.1 - p.2) = 0} = 0 := by
      have hmeas : MeasurableSet {p : Tcircle × Tcircle | h • (p.1 - p.2) = 0} :=
        isClosed_eq ((continuous_nsmul h).comp (continuous_fst.sub continuous_snd)) continuous_const
          |>.measurableSet
      rw [Measure.prod_apply hmeas]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas) |>.mpr (ae_of_all _ fun x => ?_)
      have hfin : (Prod.mk x ⁻¹' {p : Tcircle × Tcircle | h • (p.1 - p.2) = 0}).Finite := by
        have hsub : Prod.mk x ⁻¹' {p : Tcircle × Tcircle | h • (p.1 - p.2) = 0} ⊆
            ((Finset.range h).image fun j : ℕ =>
              x - (QuotientAddGroup.mk ((j : ℝ) / (h : ℝ)) : Tcircle) : Set Tcircle) := by
          intro y hy
          have h0 : h • (x - y) = 0 := hy
          induction hz : x - y using QuotientAddGroup.induction_on with
          | H r =>
            rw [hz, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff] at h0
            obtain ⟨k, hk⟩ := h0
            simp only [zsmul_eq_mul, mul_one] at hk
            let j := (k % (h : ℤ)).toNat
            have hj_lt : j < h := by
              have := Int.emod_nonneg k (by omega : (h : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < h)
              omega
            have hr_eq : (r : Tcircle) = (((j : ℝ) / (h : ℝ)) : Tcircle) := by
              have hh0 : (h : ℝ) ≠ 0 := by positivity
              have hk_eq : k = (j : ℤ) + (h : ℤ) * (k / (h : ℤ)) := by
                have := Int.emod_add_mul_ediv k h
                have := Int.emod_nonneg k (by omega : (h : ℤ) ≠ 0)
                omega
              have hre : r = (j : ℝ) / (h : ℝ) + ((k / (h : ℤ) : ℤ) : ℝ) := by
                have hkr : (k : ℝ) = (j : ℝ) + (h : ℝ) * ((k / (h : ℤ) : ℤ) : ℝ) := by
                  have h1 : (k : ℝ) = (((j : ℤ) + (h : ℤ) * (k / (h : ℤ)) : ℤ) : ℝ) := by
                    exact_mod_cast hk_eq
                  push_cast at h1; linarith
                field_simp; linarith
              rw [hre, QuotientAddGroup.eq]
              refine ⟨-(k / (h : ℤ)), ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; ring
            refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩)
            rw [← hr_eq, ← hz]; abel
        exact (Finset.finite_toSet _).subset hsub
      change ν (Prod.mk x ⁻¹' {p : Tcircle × Tcircle | h • (p.1 - p.2) = 0}) = 0
      rw [← Set.biUnion_of_singleton (Prod.mk x ⁻¹' {p : Tcircle × Tcircle | h • (p.1 - p.2) = 0})]
      exact (measure_biUnion_null_iff hfin.countable).mpr fun y _ => hν_noatom y
    have hlimC : Tendsto (fun X : ℕ => ∫ p : Tcircle × Tcircle,
        ((X : ℝ)⁻¹ : ℂ) * ∑ t ∈ Finset.Icc 1 X, @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2) ∂(ν.prod ν))
        atTop (nhds (∫ _p : Tcircle × Tcircle, (0 : ℂ) ∂(ν.prod ν))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun X => (continuous_const.mul (continuous_finset_sum _ fun t _ =>
          (map_continuous _).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
        (integrable_const _)
        (fun X => ae_of_all _ fun p => by
          by_cases hX0 : X = 0
          · subst hX0; simp
          · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
            calc (X : ℝ)⁻¹ * ‖∑ t ∈ Finset.Icc 1 X, @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2)‖
                ≤ (X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖@fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2)‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
              _ = (X : ℝ)⁻¹ * (X : ℝ) := by
                  simp only [fourier_one_norm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
              _ = 1 := inv_mul_cancel₀ (by positivity))
        (by
          filter_upwards [ae_iff.mpr (show (ν.prod ν) {p : Tcircle × Tcircle | ¬ h • (p.1 - p.2) ≠ 0} = 0 by
            simpa using hnull)] with p hp
          have hbd := sum_fourier_geom_inv_bound hp
          refine squeeze_zero_norm (fun X => ?_)
            (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := 2 / ‖@fourier 1 1 (h • (p.1 - p.2)) - 1‖))
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
          have hshift : ∑ t ∈ Finset.Icc 1 X, @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2) =
              @fourier 1 1 (h • (p.1 - p.2)) * ∑ j ∈ Finset.range X, @fourier 1 (j : ℤ) (h • (p.1 - p.2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun t _ => t - 1)
              (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
              (fun t₁ h1 t₂ h2 heq => by have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
              (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
              (fun t ht => by
                rw [fourier_one_nat_smul, fourier_one_nat_smul, ← fourier_add]
                congr 1; push_cast
                have ht1 := (Finset.mem_Icc.mp ht).1
                have : (1 + (t - 1 : ℕ) : ℕ) = t := by omega
                rw [show (h : ℤ) * 1 + (h : ℤ) * ((t - 1 : ℕ) : ℤ) = (h : ℤ) * ((1 + (t - 1 : ℕ) : ℕ) : ℤ) by push_cast; ring, this])
          rw [hshift, norm_mul, fourier_one_norm, one_mul, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hbd X) (by positivity))
    simp only [integral_zero] at hlimC
    have hlimR : Tendsto (fun X : ℕ => (∫ p : Tcircle × Tcircle,
        ((X : ℝ)⁻¹ : ℂ) * ∑ t ∈ Finset.Icc 1 X, @fourier 1 ((h * t : ℕ) : ℤ) (p.1 - p.2) ∂(ν.prod ν)).re)
        atTop (nhds 0) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hlimC)
    exact hlimR.congr fun X => by
      rw [hprod_eq X]; simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  -- By sieve + Cauchy-Schwarz + Chebyshev: A(X) / π(X) → 0
  let A : ℕ → ℂ := fun X => ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, νhat ((p * h : ℕ) : ℤ)
  have hA_o : Tendsto (fun X : ℕ => ‖A X‖ / (Nat.primeCounting X : ℝ)) atTop (nhds 0) := by
    have hsq_tendsto : Tendsto (fun X : ℕ => (‖A X‖ / (Nat.primeCounting X : ℝ)) ^ 2) atTop (nhds 0) := by
      have hbound : ∀ X : ℕ, 1024 ≤ X →
          (‖A X‖ / (Nat.primeCounting X : ℝ)) ^ 2 ≤
            (Nat.primeCounting X : ℝ)⁻¹ +
            2 * 5200 * 16 * Real.sqrt (16 * Real.exp 21) *
              Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) := by
        intro X hX
        let PX := (Finset.Icc 1 X).filter Nat.Prime
        have hpi_eq : (PX.card : ℝ) = (Nat.primeCounting X : ℝ) := by exact_mod_cast primes_Icc_card_eq X
        have hpi_pos : 0 < (Nat.primeCounting X : ℝ) := by
          have := chebyshev_pi_lb (by omega : 100 ≤ X)
          have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
          linarith [div_pos (by positivity : (0 : ℝ) < X) (by positivity : 0 < 4 * Real.log (X : ℝ))]
        have hcs1 : ‖A X‖ ^ 2 ≤ (ν Set.univ).toReal *
            ∫ x : Tcircle, ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖ ^ 2 ∂ν := by
          have hA_eq : A X = ∫ x : Tcircle, ∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x ∂ν := by
            change ∑ p ∈ PX, ∫ x : Tcircle, @fourier 1 ((p * h : ℕ) : ℤ) x ∂ν = _
            rw [integral_finsetSum PX fun p _ =>
              (map_continuous (@fourier 1 ((p * h : ℕ) : ℤ))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
          rw [hA_eq]
          let g : Tcircle → ℝ := fun x => ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖
          have hg_meas : Continuous g :=
            continuous_norm.comp (continuous_finset_sum _ fun _ _ => map_continuous _)
          have h1 : ‖∫ x, ∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x ∂ν‖ ≤ ∫ x, g x ∂ν :=
            norm_integral_le_integral_norm _
          have h2 : (∫ x, g x ∂ν) ^ 2 ≤ (ν Set.univ).toReal * ∫ x, g x ^ 2 ∂ν := by
            have hcs_var : ∀ c : ℝ, 0 ≤ ∫ x, (g x - c) ^ 2 ∂ν := fun c => integral_nonneg fun _ => sq_nonneg _
            by_cases hν0 : (ν Set.univ).toReal = 0
            · have hνz : ν = 0 := Measure.measure_univ_eq_zero.mp
                ((ENNReal.toReal_eq_zero_iff _).mp hν0 |>.resolve_right (measure_ne_top _ _))
              simp [hνz]
            · have hνpos : 0 < (ν Set.univ).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hν0)
              have hc := hcs_var ((∫ x, g x ∂ν) / (ν Set.univ).toReal)
              have hexp : ∫ x, (g x - (∫ y, g y ∂ν) / (ν Set.univ).toReal) ^ 2 ∂ν =
                  (∫ x, g x ^ 2 ∂ν) - (∫ x, g x ∂ν) ^ 2 / (ν Set.univ).toReal := by
                have hgi : Integrable g ν := hg_meas.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
                have hg2i : Integrable (fun x => g x ^ 2) ν :=
                  (hg_meas.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
                have hfn : (fun x => (g x - (∫ y, g y ∂ν) / (ν Set.univ).toReal) ^ 2) =
                    (fun x => (g x ^ 2 - (2 * ((∫ y, g y ∂ν) / (ν Set.univ).toReal)) * g x) +
                      ((∫ y, g y ∂ν) / (ν Set.univ).toReal) ^ 2) := by ext x; ring
                have hsub_i : Integrable (fun x => g x ^ 2 - (2 * ((∫ y, g y ∂ν) / (ν Set.univ).toReal)) * g x) ν :=
                  hg2i.sub (hgi.const_mul _)
                rw [hfn, integral_add hsub_i (integrable_const _),
                  integral_sub hg2i (hgi.const_mul _), integral_const_mul, integral_const, smul_eq_mul, Measure.real_def]
                field_simp; ring
              rw [hexp] at hc
              have := (div_le_iff₀ hνpos).mp (by linarith : (∫ x, g x ∂ν) ^ 2 / (ν Set.univ).toReal ≤ ∫ x, g x ^ 2 ∂ν)
              linarith
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
        have hν1 : (ν Set.univ).toReal ≤ 1 := by
          calc (ν Set.univ).toReal ≤ (μ Set.univ).toReal :=
                ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
            _ = 1 := by simp
        have hexp_int : ∫ x : Tcircle, ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖ ^ 2 ∂ν ≤
            (PX.card : ℝ) + 2 * ∑ t ∈ Finset.Icc 1 X,
              (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + t).Prime ∧ m + t ≤ X).card : ℝ) *
                ‖νhat ((h * t : ℕ) : ℤ)‖ := by
          have hpt : ∀ x : Tcircle, ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖ ^ 2 =
              (∑ p ∈ PX, ∑ q ∈ PX, @fourier 1 (((p * h : ℕ) : ℤ) - ((q * h : ℕ) : ℤ)) x).re := by
            intro x
            rw [show ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖ ^ 2 =
                ((∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x) *
                 star (∑ q ∈ PX, @fourier 1 ((q * h : ℕ) : ℤ) x)).re by
              rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
            congr 1; rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [fourier_one_star, ← fourier_add, ← sub_eq_add_neg]
          have hfn : (fun x : Tcircle => ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖ ^ 2) =
              fun x => (∑ p ∈ PX, ∑ q ∈ PX, @fourier 1 (((p * h : ℕ) : ℤ) - ((q * h : ℕ) : ℤ)) x).re := funext hpt
          rw [hfn]
          have hre_pull : ∫ x : Tcircle, (∑ p ∈ PX, ∑ q ∈ PX, @fourier 1 (((p * h : ℕ) : ℤ) - ((q * h : ℕ) : ℤ)) x).re ∂ν =
              (∫ x : Tcircle, ∑ p ∈ PX, ∑ q ∈ PX, @fourier 1 (((p * h : ℕ) : ℤ) - ((q * h : ℕ) : ℤ)) x ∂ν).re :=
            integral_re ((continuous_finsetSum PX fun p _ => continuous_finsetSum PX fun q _ =>
              map_continuous (@fourier 1 (((p * h : ℕ) : ℤ) - ((q * h : ℕ) : ℤ)))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          rw [hre_pull]
          rw [integral_finsetSum PX fun p _ => (continuous_finsetSum PX fun q _ =>
            map_continuous (@fourier 1 (((p * h : ℕ) : ℤ) - ((q * h : ℕ) : ℤ)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)]
          simp_rw [integral_finsetSum PX fun q _ =>
            (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
          have hre_le : (∑ p ∈ PX, ∑ q ∈ PX, νhat (((p * h : ℕ) : ℤ) - ((q * h : ℕ) : ℤ))).re ≤
              ∑ p ∈ PX, ∑ q ∈ PX, if p = q then (1 : ℝ) else ‖νhat (((h * (if q ≤ p then p - q else q - p) : ℕ) : ℤ))‖ := by
            rw [Complex.re_sum]
            refine Finset.sum_le_sum fun p _ => ?_
            rw [Complex.re_sum]; refine Finset.sum_le_sum fun q _ => ?_
            by_cases hpq : p = q
            · subst hpq; simp only [sub_self, if_true]
              change (∫ x : Tcircle, @fourier 1 0 x ∂ν).re ≤ 1
              simpa [fourier_zero, Measure.real_def] using hν1
            · simp only [if_neg hpq]
              refine (Complex.re_le_norm _).trans (le_of_eq ?_)
              by_cases hqp : q ≤ p
              · simp only [if_pos hqp]
                congr 2; push_cast [Nat.cast_sub hqp]; ring
              · simp only [if_neg hqp]
                have hstar : νhat (((p * h : ℕ) : ℤ) - ((q * h : ℕ) : ℤ)) =
                    star (νhat ((h * (q - p) : ℕ) : ℤ)) := by
                  change _ = starRingEnd ℂ (∫ x : Tcircle, @fourier 1 ((h * (q - p) : ℕ) : ℤ) x ∂ν)
                  rw [← integral_conj]
                  refine integral_congr_ae (ae_of_all _ fun x => ?_)
                  dsimp only
                  rw [fourier_one_conj]
                  congr 1; push_cast [Nat.cast_sub (by omega : p ≤ q)]; ring
                rw [hstar, norm_star]
          refine hre_le.trans ?_
          have hsplit_d : ∀ p ∈ PX, ∑ q ∈ PX,
                (if p = q then (1 : ℝ) else ‖νhat ((h * (if q ≤ p then p - q else q - p) : ℕ) : ℤ)‖) =
              1 + ∑ q ∈ PX.filter (· < p), ‖νhat ((h * (p - q) : ℕ) : ℤ)‖ +
                  ∑ q ∈ PX.filter (p < ·), ‖νhat ((h * (q - p) : ℕ) : ℤ)‖ := by
            intro p hp
            have h1 := (Finset.sum_filter_add_sum_filter_not PX (· = p)
              (fun q => if p = q then (1 : ℝ) else ‖νhat ((h * (if q ≤ p then p - q else q - p) : ℕ) : ℤ)‖)).symm
            rw [h1]
            have hdiag : ∑ q ∈ PX.filter (· = p),
                (if p = q then (1 : ℝ) else ‖νhat ((h * (if q ≤ p then p - q else q - p) : ℕ) : ℤ)‖) = 1 := by
              rw [show PX.filter (· = p) = {p} by
                ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hp, h⟩⟩]; simp
            rw [hdiag]
            have hne_split : PX.filter (fun q => ¬ q = p) = PX.filter (· < p) ∪ PX.filter (p < ·) := by
              ext q; simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · intro ⟨hq, hne⟩; exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨hq, h⟩) (fun h => Or.inr ⟨hq, h⟩)
              · rintro (⟨hq, h⟩ | ⟨hq, h⟩) <;> exact ⟨hq, by omega⟩
            have hdisj : Disjoint (PX.filter (· < p)) (PX.filter (p < ·)) := by
              rw [Finset.disjoint_left]; intro q h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
            rw [hne_split, Finset.sum_union hdisj, add_assoc]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun q hq => by
                have := (Finset.mem_filter.mp hq).2; simp [show p ≠ q by omega, this.le]
            · refine Finset.sum_congr rfl fun q hq => by
                have := (Finset.mem_filter.mp hq).2; simp [show p ≠ q by omega, show ¬ q ≤ p by omega]
          rw [Finset.sum_congr rfl hsplit_d]
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsym : ∑ p ∈ PX, ∑ q ∈ PX.filter (· < p), ‖νhat ((h * (p - q) : ℕ) : ℤ)‖ =
              ∑ p ∈ PX, ∑ q ∈ PX.filter (p < ·), ‖νhat ((h * (q - p) : ℕ) : ℤ)‖ := by
            calc ∑ p ∈ PX, ∑ q ∈ PX.filter (· < p), ‖νhat ((h * (p - q) : ℕ) : ℤ)‖
                = ∑ p ∈ PX, ∑ q ∈ PX, if q < p then ‖νhat ((h * (p - q) : ℕ) : ℤ)‖ else 0 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
              _ = ∑ q ∈ PX, ∑ p ∈ PX, if q < p then ‖νhat ((h * (p - q) : ℕ) : ℤ)‖ else 0 := Finset.sum_comm
              _ = ∑ q ∈ PX, ∑ p ∈ PX.filter (q < ·), ‖νhat ((h * (p - q) : ℕ) : ℤ)‖ :=
                  Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
          rw [add_assoc, hsym, ← two_mul]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          have hgrp : ∑ p ∈ PX, ∑ q ∈ PX.filter (p < ·), ‖νhat ((h * (q - p) : ℕ) : ℤ)‖ =
              ∑ t ∈ Finset.Icc 1 X,
                (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + t).Prime ∧ m + t ≤ X).card : ℝ) *
                  ‖νhat ((h * t : ℕ) : ℤ)‖ := by
            have h1 : ∀ p ∈ PX, ∑ q ∈ PX.filter (p < ·), ‖νhat ((h * (q - p) : ℕ) : ℤ)‖ =
                ∑ t ∈ Finset.Icc 1 X, if (p + t).Prime ∧ p + t ≤ X then ‖νhat ((h * t : ℕ) : ℤ)‖ else 0 := by
              intro p hp
              obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun q _ => q - p) ?_ ?_ ?_ ?_
              · intro q hq
                obtain ⟨hqP, hpq⟩ := Finset.mem_filter.mp hq
                obtain ⟨hqI, hq_pr⟩ := Finset.mem_filter.mp hqP
                have hqX := (Finset.mem_Icc.mp hqI).2
                have hp1 := (Finset.mem_Icc.mp hpI).1
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by omega⟩
                rwa [Nat.add_sub_cancel' hpq.le]
              · intro q₁ h1 q₂ h2 heq
                have p1 := (Finset.mem_filter.mp h1).2
                have p2 := (Finset.mem_filter.mp h2).2
                omega
              · intro t ht
                obtain ⟨htI, hpt_pr, hptX⟩ := Finset.mem_filter.mp ht
                have ht1 := (Finset.mem_Icc.mp htI).1
                have hp1 := (Finset.mem_Icc.mp hpI).1
                exact ⟨p + t, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hptX⟩, hpt_pr⟩, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1; exact_mod_cast (by
              congr 1; ext m; simp only [PX, Finset.mem_filter]
              tauto)
          exact hgrp.le
        have hsum_sieve : ∑ t ∈ Finset.Icc 1 X,
              (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + t).Prime ∧ m + t ≤ X).card : ℝ) *
                ‖νhat ((h * t : ℕ) : ℤ)‖ ≤
            5200 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 *
              Real.sqrt (16 * Real.exp 21) * (X : ℝ) *
              Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) := by
          have h1 : ∑ t ∈ Finset.Icc 1 X,
                (((Finset.Icc 1 X).filter fun m => m.Prime ∧ (m + t).Prime ∧ m + t ≤ X).card : ℝ) *
                  ‖νhat ((h * t : ℕ) : ℤ)‖ ≤
              (5200 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) *
                ∑ t ∈ Finset.Icc 1 X, sieveW t * ‖νhat ((h * t : ℕ) : ℤ)‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun t ht => ?_
            have hsb := prime_pair_sieve_bound hX (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
            calc _ ≤ (5200 * (X : ℝ) * sieveW t / (Real.log (X : ℝ)) ^ 2) * ‖νhat ((h * t : ℕ) : ℤ)‖ :=
                  mul_le_mul_of_nonneg_right hsb (norm_nonneg _)
              _ = _ := by ring
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 X) sieveW
            (fun t => ‖νhat ((h * t : ℕ) : ℤ)‖)
          have hW_sq := sieveW_sq_sum_le X
          have hsq1 : Real.sqrt (∑ t ∈ Finset.Icc 1 X, sieveW t ^ 2) ≤
              Real.sqrt (16 * Real.exp 21) * Real.sqrt (X : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]
            exact Real.sqrt_le_sqrt hW_sq
          have hsq2 : Real.sqrt (∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) =
              Real.sqrt (X : ℝ) * Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) := by
            rw [← Real.sqrt_mul (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          have hcs' : ∑ t ∈ Finset.Icc 1 X, sieveW t * ‖νhat ((h * t : ℕ) : ℤ)‖ ≤
              Real.sqrt (16 * Real.exp 21) * (X : ℝ) *
                Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) := by
            calc _ ≤ Real.sqrt (∑ t ∈ Finset.Icc 1 X, sieveW t ^ 2) *
                    Real.sqrt (∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) := hcs
              _ ≤ (Real.sqrt (16 * Real.exp 21) * Real.sqrt (X : ℝ)) *
                    (Real.sqrt (X : ℝ) * Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2)) :=
                  mul_le_mul hsq1 hsq2.le (Real.sqrt_nonneg _) (by positivity)
              _ = _ := by
                  have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (by positivity)
                  rw [show (Real.sqrt (16 * Real.exp 21) * Real.sqrt (X : ℝ)) *
                      (Real.sqrt (X : ℝ) * Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2)) =
                    Real.sqrt (16 * Real.exp 21) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) *
                      Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) by ring, hsqX]
          exact h1.trans (by
            have := mul_le_mul_of_nonneg_left hcs' (by positivity : (0 : ℝ) ≤ 5200 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
            linarith)
        have hcheb : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (Nat.primeCounting X : ℝ) :=
          chebyshev_pi_lb (by omega : 100 ≤ X)
        have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
        have hratio : ((X : ℝ) / Real.log (X : ℝ)) ^ 2 / (Nat.primeCounting X : ℝ) ^ 2 ≤ 16 := by
          have h1 : (X : ℝ) / Real.log (X : ℝ) ≤ 4 * (Nat.primeCounting X : ℝ) := by
            calc (X : ℝ) / Real.log (X : ℝ) = 4 * ((X : ℝ) / (4 * Real.log (X : ℝ))) := by ring
              _ ≤ 4 * (Nat.primeCounting X : ℝ) := mul_le_mul_of_nonneg_left hcheb (by norm_num)
          have hsq := pow_le_pow_left₀ (by positivity) h1 2
          rw [div_le_iff₀ (pow_pos hpi_pos 2)]; nlinarith
        have hstep1 : (‖A X‖ / (Nat.primeCounting X : ℝ)) ^ 2 ≤
            (∫ x : Tcircle, ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖ ^ 2 ∂ν) /
              (Nat.primeCounting X : ℝ) ^ 2 := by
          rw [div_pow]
          refine div_le_div_of_nonneg_right (hcs1.trans ?_) (sq_nonneg _)
          calc (ν Set.univ).toReal * ∫ x : Tcircle, ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖ ^ 2 ∂ν
              ≤ 1 * _ := mul_le_mul_of_nonneg_right hν1 (integral_nonneg fun _ => sq_nonneg _)
            _ = _ := one_mul _
        refine hstep1.trans ?_
        calc (∫ x : Tcircle, ‖∑ p ∈ PX, @fourier 1 ((p * h : ℕ) : ℤ) x‖ ^ 2 ∂ν) / (Nat.primeCounting X : ℝ) ^ 2
            ≤ ((Nat.primeCounting X : ℝ) + 2 * (5200 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 *
                Real.sqrt (16 * Real.exp 21) * (X : ℝ) *
                Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2))) /
              (Nat.primeCounting X : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              rw [← hpi_eq]; linarith
          _ = (Nat.primeCounting X : ℝ)⁻¹ +
              2 * 5200 * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 / (Nat.primeCounting X : ℝ) ^ 2 *
                Real.sqrt (16 * Real.exp 21) *
                Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) := by
              field_simp
          _ ≤ _ := by
              have hnn : 0 ≤ 2 * 5200 * Real.sqrt (16 * Real.exp 21) *
                  Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) := by positivity
              have hmul := mul_le_mul_of_nonneg_right hratio hnn
              linarith [show 2 * 5200 * ((X : ℝ) / Real.log (X : ℝ)) ^ 2 / (Nat.primeCounting X : ℝ) ^ 2 *
                  Real.sqrt (16 * Real.exp 21) *
                  Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) =
                ((X : ℝ) / Real.log (X : ℝ)) ^ 2 / (Nat.primeCounting X : ℝ) ^ 2 *
                  (2 * 5200 * Real.sqrt (16 * Real.exp 21) *
                  Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2)) by ring,
                show 2 * 5200 * 16 * Real.sqrt (16 * Real.exp 21) *
                  Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2) =
                16 * (2 * 5200 * Real.sqrt (16 * Real.exp 21) *
                  Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2)) by ring]
      have hpi_inf : Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ)) atTop atTop := by
        have hg : Tendsto (fun X : ℕ => (X : ℝ) / (4 * Real.log (X : ℝ))) atTop atTop := by
          have : ∀ X : ℕ, 100 ≤ X → Real.sqrt (X : ℝ) / 8 ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by
            intro X hX
            have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
            have hlog_le : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
              have h1 : Real.log (X : ℝ) = 2 * Real.log (Real.sqrt (X : ℝ)) := by
                have hs : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) := Real.sq_sqrt (by positivity)
                conv_lhs => rw [← hs]
                rw [Real.log_pow]; push_cast; ring
              have h2 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) :=
                (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))).trans (by linarith)
              linarith
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt (by positivity)
            nlinarith
          have hsq_inf : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ) / 8) atTop atTop :=
            (tendsto_atTop_atTop.mpr fun C => by
              obtain ⟨M, hM⟩ := exists_nat_gt ((8 * max C 0) ^ 2)
              refine ⟨M, fun X hX => ?_⟩
              have h1 : (8 * max C 0) ^ 2 ≤ (X : ℝ) := hM.le.trans (by exact_mod_cast hX)
              have h2 : 8 * max C 0 ≤ Real.sqrt (X : ℝ) := by
                rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * max C 0)]; exact Real.sqrt_le_sqrt h1
              linarith [le_max_left C 0])
          exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨100, this⟩) hsq_inf
        exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨100, fun X hX => chebyshev_pi_lb hX⟩) hg
      have hrhs_t : Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ)⁻¹ +
          2 * 5200 * 16 * Real.sqrt (16 * Real.exp 21) *
            Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hpi_inf
        have h2 : Tendsto (fun X : ℕ => Real.sqrt ((X : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 X, ‖νhat ((h * t : ℕ) : ℤ)‖ ^ 2))
            atTop (nhds 0) := by
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.continuousAt.tendsto.comp hmean_sq)
        simpa using h1.add (h2.const_mul (2 * 5200 * 16 * Real.sqrt (16 * Real.exp 21)))
      exact squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
        (eventually_atTop.mpr ⟨1024, hbound⟩) hrhs_t
    have hsqrt_t : Tendsto (fun X : ℕ => Real.sqrt ((‖A X‖ / (Nat.primeCounting X : ℝ)) ^ 2)) atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
    exact hsqrt_t.congr fun X => Real.sqrt_sq (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
  -- Combine Lemma 3, μr_tendsto, and Abel summation to show ‖ν̂(h)‖ ≤ ε for all ε > 0
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ‖νhat (h : ℤ)‖ ≤ ε := by
    intro ε hε
    obtain ⟨Q, hQ⟩ := hμr_tendsto (ε / 4) (by linarith)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hA_o (ε / 4) (by linarith))
    let Bexc : ℝ := 4 * ((h : ℝ) + 1) * Real.log 2 / (ε / 4) ^ 2
    let C1 : ℝ := ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (p : ℝ)⁻¹
    let C2 : ℝ := ∑ n ∈ Finset.Icc 1 N0, ‖A n‖
    have hsum_div := prime_inv_sum_tendsto
    have hfinal : ∀ X : ℕ, max N0 1 ≤ X →
        ‖νhat (h : ℤ)‖ * (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹) ≤
          2 * (C1 + Bexc) + (ε / 2) * (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹) +
          ((ε / 4) * (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹) +
            ∑ n ∈ Finset.Icc 1 (min N0 (X - 1)), ‖A n‖) := by
      intro X hX
      let PX := (Finset.Icc 1 X).filter Nat.Prime
      have hdiff_tri : ‖νhat (h : ℤ)‖ * (∑ p ∈ PX, (p : ℝ)⁻¹) ≤
          ‖∑ p ∈ PX, ((p : ℝ)⁻¹) • (νhat ((p * h : ℕ) : ℤ) - νhat (h : ℤ))‖ +
          ‖∑ p ∈ PX, ((p : ℝ)⁻¹) • νhat ((p * h : ℕ) : ℤ)‖ := by
        have hrew : (∑ p ∈ PX, ((p : ℝ)⁻¹) • νhat (h : ℤ)) =
            (∑ p ∈ PX, ((p : ℝ)⁻¹) • νhat ((p * h : ℕ) : ℤ)) -
            (∑ p ∈ PX, ((p : ℝ)⁻¹) • (νhat ((p * h : ℕ) : ℤ) - νhat (h : ℤ))) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by simp [smul_sub]
        have hnorm_l : ‖∑ p ∈ PX, ((p : ℝ)⁻¹) • νhat (h : ℤ)‖ =
            ‖νhat (h : ℤ)‖ * (∑ p ∈ PX, (p : ℝ)⁻¹) := by
          rw [← Finset.sum_smul, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity), mul_comm]
        rw [← hnorm_l, hrew]
        linarith [norm_sub_le (∑ p ∈ PX, ((p : ℝ)⁻¹) • νhat ((p * h : ℕ) : ℤ))
          (∑ p ∈ PX, ((p : ℝ)⁻¹) • (νhat ((p * h : ℕ) : ℤ) - νhat (h : ℤ)))]
      have hpart1 : ‖∑ p ∈ PX, ((p : ℝ)⁻¹) • (νhat ((p * h : ℕ) : ℤ) - νhat (h : ℤ))‖ ≤
          2 * (C1 + Bexc) + (ε / 2) * (∑ p ∈ PX, (p : ℝ)⁻¹) := by
        let Pbad := PX.filter fun p => p ≤ Q ∨ ε / 4 < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|
        have hPbad_sum : ∑ p ∈ Pbad, (p : ℝ)⁻¹ ≤ C1 + Bexc := by
          have hsub : Pbad ⊆ (Finset.Icc 1 Q).filter Nat.Prime ∪
              PX.filter (fun p => ε / 4 < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|) := by
            intro p hp
            obtain ⟨hpP, hc⟩ := Finset.mem_filter.mp hp
            rcases hc with hle | hgt
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1, hle⟩,
                  (Finset.mem_filter.mp hpP).2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, hgt⟩)
          calc ∑ p ∈ Pbad, (p : ℝ)⁻¹
              ≤ ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime ∪
                  PX.filter (fun p => ε / 4 < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|), (p : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ ∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (p : ℝ)⁻¹ +
                ∑ p ∈ PX.filter (fun p : ℕ => ε / 4 < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|), (p : ℝ)⁻¹ := by
                let S1 : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
                let S2 : Finset ℕ := PX.filter fun p : ℕ => ε / 4 < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|
                have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun p : ℕ => (p : ℝ)⁻¹)
                have hnn : 0 ≤ ∑ p ∈ S1 ∩ S2, (p : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
                exact (le_add_of_nonneg_right hnn).trans_eq hu
            _ ≤ C1 + Bexc := by
                dsimp only [C1, Bexc]
                refine add_le_add le_rfl ?_
                have hε4 : 0 < ε / 4 := by linarith
                exact prime_corr_exc_sum s hh hε4
                  (PX.filter fun p : ℕ => ε / 4 < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|)
                  fun p hp => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
                    by simpa only [Nat.cast_mul] using (Finset.mem_filter.mp hp).2⟩
        have hνhat_bd : ∀ m : ℤ, ‖νhat m‖ ≤ 1 := fun m => by
          calc ‖∫ x : Tcircle, @fourier 1 m x ∂ν‖
              ≤ ∫ x : Tcircle, ‖@fourier 1 m x‖ ∂ν := norm_integral_le_integral_norm _
            _ = (ν Set.univ).toReal := by simp_rw [fourier_one_norm]; rw [integral_const, smul_eq_mul, mul_one, Measure.real_def]
            _ ≤ (μ Set.univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
            _ = 1 := by simp
        calc ‖∑ p ∈ PX, ((p : ℝ)⁻¹) • (νhat ((p * h : ℕ) : ℤ) - νhat (h : ℤ))‖
            ≤ ∑ p ∈ PX, (p : ℝ)⁻¹ * ‖νhat ((p * h : ℕ) : ℤ) - νhat (h : ℤ)‖ :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
          _ = (∑ p ∈ Pbad, (p : ℝ)⁻¹ * ‖νhat ((p * h : ℕ) : ℤ) - νhat (h : ℤ)‖) +
              (∑ p ∈ PX \ Pbad, (p : ℝ)⁻¹ * ‖νhat ((p * h : ℕ) : ℤ) - νhat (h : ℤ)‖) := by
              exact (Finset.sum_sdiff (s₁ := Pbad) (s₂ := PX) (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
          _ ≤ (∑ p ∈ Pbad, (p : ℝ)⁻¹ * 2) + (∑ p ∈ PX \ Pbad, (p : ℝ)⁻¹ * (ε / 2)) := by
              refine add_le_add (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (by linarith [hνhat_bd ((p * h : ℕ) : ℤ), hνhat_bd (h : ℤ)])) (by positivity))
                (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (by positivity))
              obtain ⟨hpP, hnpb⟩ := Finset.mem_sdiff.mp hp
              have hnot : ¬ (p ≤ Q ∨ ε / 4 < |corr s ((p : ℤ) * (h : ℤ)) - corr s (h : ℤ)|) :=
                fun hc => hnpb (Finset.mem_filter.mpr ⟨hpP, hc⟩)
              push Not at hnot
              have hμ_eq : ∀ m : ℤ, νhat m = (corr s m : ℂ) - ∫ x : Tcircle, @fourier 1 m x ∂μr := by
                intro m
                have htot := hF m
                rw [hμ_split, integral_add_measure
                  ((map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                  ((map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at htot
                change (∫ x : Tcircle, @fourier 1 m x ∂ν) = _
                exact eq_sub_of_add_eq' htot
              rw [hμ_eq, hμ_eq]
              have hμr_b := hQ p (Finset.mem_filter.mp hpP).2 hnot.1
              have hcorr_b : ‖(corr s ((p * h : ℕ) : ℤ) : ℂ) - (corr s (h : ℤ) : ℂ)‖ ≤ ε / 4 := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; simpa using hnot.2
              calc ‖((corr s ((p * h : ℕ) : ℤ) : ℂ) - ∫ x, @fourier 1 ((p * h : ℕ) : ℤ) x ∂μr) -
                    ((corr s (h : ℤ) : ℂ) - ∫ x, @fourier 1 (h : ℤ) x ∂μr)‖
                  = ‖((corr s ((p * h : ℕ) : ℤ) : ℂ) - (corr s (h : ℤ) : ℂ)) -
                    ((∫ x, @fourier 1 ((p * h : ℕ) : ℤ) x ∂μr) - (∫ x, @fourier 1 (h : ℤ) x ∂μr))‖ := by ring_nf
                _ ≤ ‖(corr s ((p * h : ℕ) : ℤ) : ℂ) - (corr s (h : ℤ) : ℂ)‖ +
                    ‖(∫ x, @fourier 1 ((p * h : ℕ) : ℤ) x ∂μr) - (∫ x, @fourier 1 (h : ℤ) x ∂μr)‖ := norm_sub_le _ _
                _ ≤ ε / 2 := by linarith
          _ ≤ 2 * (C1 + Bexc) + (ε / 2) * (∑ p ∈ PX, (p : ℝ)⁻¹) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              have hle_tot : ∑ p ∈ PX \ Pbad, (p : ℝ)⁻¹ ≤ ∑ p ∈ PX, (p : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
              nlinarith
      have hpart2 : ‖∑ p ∈ PX, ((p : ℝ)⁻¹) • νhat ((p * h : ℕ) : ℤ)‖ ≤
          (ε / 4) * (∑ p ∈ PX, (p : ℝ)⁻¹) + ∑ n ∈ Finset.Icc 1 (min N0 (X - 1)), ‖A n‖ := by
        have habA := abel_sum_Icc (fun n : ℕ => if n.Prime then νhat ((n * h : ℕ) : ℤ) else 0) (le_of_max_le_right hX)
        have hab1 := abel_sum_Icc (fun n : ℕ => if n.Prime then (1 : ℝ) else 0) (le_of_max_le_right hX)
        have hAeq : ∀ n, ∑ k ∈ Finset.Icc 1 n, (if k.Prime then νhat ((k * h : ℕ) : ℤ) else 0) = A n := by
          intro n; dsimp [A]; rw [Finset.sum_filter]
        have hPeq : ∀ n, ∑ k ∈ Finset.Icc 1 n, (if k.Prime then (1 : ℝ) else 0) = (Nat.primeCounting n : ℝ) := by
          intro n; rw [← primes_Icc_card_eq n, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hLA : ∑ n ∈ Finset.Icc 1 X, ((n : ℝ)⁻¹) • (if n.Prime then νhat ((n * h : ℕ) : ℤ) else 0) =
            ∑ p ∈ PX, ((p : ℝ)⁻¹) • νhat ((p * h : ℕ) : ℤ) := by
          dsimp [PX]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
        have hL1 : ∑ n ∈ Finset.Icc 1 X, ((n : ℝ)⁻¹) • (if n.Prime then (1 : ℝ) else 0) =
            ∑ p ∈ PX, (p : ℝ)⁻¹ := by
          dsimp [PX]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
        rw [hLA] at habA; simp_rw [hAeq] at habA
        rw [hL1] at hab1; simp_rw [hPeq, smul_eq_mul] at hab1
        have hAn_le : ∀ n : ℕ, N0 ≤ n → ‖A n‖ ≤ (ε / 4) * (Nat.primeCounting n : ℝ) := by
          intro n hn
          have h := hN0 n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))] at h
          by_cases hp0 : Nat.primeCounting n = 0
          · have hAe : A n = 0 := by
              dsimp [A]; rw [show (Finset.Icc 1 n).filter Nat.Prime = ∅ from
                Finset.card_eq_zero.mp (by rw [primes_Icc_card_eq, hp0])]; simp
            simp [hAe, hp0]
          · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0))).mp h.le
        rw [habA, hab1]
        calc ‖((X : ℝ)⁻¹) • A X + ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) • A n‖
            ≤ (X : ℝ)⁻¹ * ‖A X‖ + ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * ‖A n‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              · refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn => ?_)
                have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
                  (inv_anti₀ hn_pos (by exact_mod_cast Nat.le_succ n)))]
          _ ≤ (X : ℝ)⁻¹ * ((ε / 4) * (Nat.primeCounting X : ℝ)) +
              (∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * ((ε / 4) * (Nat.primeCounting n : ℝ)) +
               ∑ n ∈ Finset.Icc 1 (min N0 (X - 1)), ‖A n‖) := by
              refine add_le_add (mul_le_mul_of_nonneg_left (hAn_le X (le_of_max_le_left hX)) (by positivity)) ?_
              have hsplit : Finset.Icc 1 (X - 1) = Finset.Icc 1 (min N0 (X - 1)) ∪
                  (Finset.Icc 1 (X - 1) \ Finset.Icc 1 (min N0 (X - 1))) :=
                (Finset.union_sdiff_of_subset (Finset.Icc_subset_Icc_right (min_le_right _ _))).symm
              rw [hsplit, Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union disjoint_sdiff_self_right]
              have hs1 : ∑ n ∈ Finset.Icc 1 (min N0 (X - 1)), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * ‖A n‖ ≤
                  ∑ n ∈ Finset.Icc 1 (min N0 (X - 1)), ‖A n‖ := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
                have hcoeff_le : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
                  have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
                  linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ by positivity]
                calc _ ≤ 1 * ‖A n‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
                  _ = _ := one_mul _
              have hs2 : ∑ n ∈ Finset.Icc 1 (X - 1) \ Finset.Icc 1 (min N0 (X - 1)),
                    ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * ‖A n‖ ≤
                  ∑ n ∈ Finset.Icc 1 (X - 1) \ Finset.Icc 1 (min N0 (X - 1)),
                    ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * ((ε / 4) * (Nat.primeCounting n : ℝ)) := by
                refine Finset.sum_le_sum fun n hn => ?_
                obtain ⟨hI, hnb⟩ := Finset.mem_sdiff.mp hn
                have hN_le : N0 ≤ n := by
                  by_contra hc; push Not at hc
                  exact hnb (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, le_min hc.le (Finset.mem_Icc.mp hI).2⟩)
                have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hI).1
                exact mul_le_mul_of_nonneg_left (hAn_le n hN_le)
                  (sub_nonneg.mpr (inv_anti₀ hn_pos (by exact_mod_cast Nat.le_succ n)))
              have hnn_rest : 0 ≤ ∑ n ∈ Finset.Icc 1 (min N0 (X - 1)),
                  ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * ((ε / 4) * (Nat.primeCounting n : ℝ)) :=
                Finset.sum_nonneg fun n hn => mul_nonneg
                  (sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)
                    (by exact_mod_cast Nat.le_succ n))) (by positivity)
              linarith
          _ = (ε / 4) * ((X : ℝ)⁻¹ * (Nat.primeCounting X : ℝ) +
                ∑ n ∈ Finset.Icc 1 (X - 1), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.primeCounting n : ℝ)) +
              ∑ n ∈ Finset.Icc 1 (min N0 (X - 1)), ‖A n‖ := by
              rw [mul_add, Finset.mul_sum]
              have hs_rw : ∑ n ∈ Finset.Icc 1 (X - 1),
                    ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * (ε / 4 * (Nat.primeCounting n : ℝ)) =
                  ∑ n ∈ Finset.Icc 1 (X - 1),
                    ε / 4 * (((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.primeCounting n : ℝ)) :=
                Finset.sum_congr rfl fun _ _ => by ring
              rw [hs_rw]; ring
      linarith
    have hD_le : ∀ X : ℕ, max N0 1 ≤ X →
        ∑ n ∈ Finset.Icc 1 (min N0 (X - 1)), ‖A n‖ ≤ C2 := fun X _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_left _ _))
        (fun _ _ _ => norm_nonneg _)
    obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hsum_div (max 1 (4 * (2 * (C1 + Bexc) + C2) / ε))
    let X := max M (max N0 1)
    have hSX : max 1 (4 * (2 * (C1 + Bexc) + C2) / ε) ≤
        ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹ := hM X (le_max_left _ _)
    have hSpos : 0 < ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹ :=
      lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hSX)
    have h1 := hfinal X (le_max_right _ _)
    have h2 := hD_le X (le_max_right _ _)
    have h3 : 2 * (C1 + Bexc) + C2 ≤ (ε / 4) * ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (p : ℝ)⁻¹ := by
      have := (le_max_right _ _).trans hSX
      have := (div_le_iff₀ hε).mp this
      linarith
    nlinarith
  have hzero : ‖νhat (h : ℤ)‖ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hnorm_le ε hε) (norm_nonneg _)
  exact norm_eq_zero.mp hzero

/-! ### Part 4: Periodic averages, Möbius inversion, and unbounded discrepancy -/

noncomputable def Bavg (H q : ℕ) : ℝ :=
  (H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
    (Nat.totient q : ℝ)⁻¹ * ∑ t ∈ ratSet q, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2

lemma Bavg_nonneg (H q : ℕ) : 0 ≤ Bavg H q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma Bavg_ge_half_self {H q : ℕ} (hq : 2 ≤ q) (hHq : 2 * q ≤ H) :
    Bavg q q / 2 ≤ Bavg H q := by
  let g : ℕ → ℝ := fun h =>
    (Nat.totient q : ℝ)⁻¹ * ∑ t ∈ ratSet q, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2
  have hg_nn : ∀ h, 0 ≤ g h := fun h => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hg_per : ∀ h, g (h + q) = g h := by
    intro h; dsimp [g]; congr 1; refine Finset.sum_congr rfl fun t ht => ?_
    congr 1; congr 1
    have hzero : ∑ j ∈ Finset.range q, @fourier 1 ((h + j : ℕ) : ℤ) t = 0 := by
      have h1 : ∀ j ∈ Finset.range q, @fourier 1 ((h + j : ℕ) : ℤ) t =
          @fourier 1 (h : ℤ) t * (@fourier 1 1 t) ^ j := fun j _ => by
        rw [Nat.cast_add, fourier_add, fourier_one_pow, fourier_one_pow]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have hne : @fourier 1 1 t ≠ 1 := by
        intro heq
        have ht0 := (fourier_one_eq_one_iff t).mp heq
        have hord := (mem_ratSet_iff (by omega : 1 ≤ q) t).mp ht
        rw [ht0, addOrderOf_zero] at hord; omega
      have hpow : (@fourier 1 1 t) ^ q = 1 := by
        rw [← fourier_one_pow, fourier_apply]
        have hqt : q • t = 0 := (mem_ratSet_iff (by omega : 1 ≤ q) t).mp ht ▸ addOrderOf_nsmul_eq_zero t
        have : (q : ℤ) • t = 0 := by simpa using hqt
        rw [this, fourier_zero']
      rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]
    have hsplit_s : ∑ j ∈ Finset.range (h + q), @fourier 1 (j : ℤ) t =
        (∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t) +
        (∑ j ∈ Finset.range q, @fourier 1 ((h + j : ℕ) : ℤ) t) := Finset.sum_range_add _ h q
    change ∑ j ∈ Finset.range (h + q), @fourier 1 (j : ℤ) t = ∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t
    rw [hsplit_s, hzero, add_zero]
  have hblk : ∀ m : ℕ, ∑ h ∈ Finset.Icc 1 (m * q), g h = (m : ℝ) * ∑ h ∈ Finset.Icc 1 q, g h := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 ((m + 1) * q) = Finset.Icc 1 (m * q) ∪ Finset.Ico (m * q + 1) ((m + 1) * q + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
        constructor
        · intro ⟨h1, h2⟩; by_cases hk : k ≤ m * q
          · exact Or.inl ⟨h1, hk⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
      have hdisj : Disjoint (Finset.Icc 1 (m * q)) (Finset.Ico (m * q + 1) ((m + 1) * q + 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj, ih]
      have htail : ∑ h ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), g h = ∑ h ∈ Finset.Icc 1 q, g h := by
        have hper_m : ∀ h k : ℕ, g (h + k * q) = g h := by
          intro h k; induction k with
          | zero => simp
          | succ k ihk => rw [show h + (k + 1) * q = (h + k * q) + q by ring, hg_per, ihk]
        refine Finset.sum_bij (fun h _ => h - m * q) ?_ ?_ ?_ ?_
        · intro h hh; have := Finset.mem_Ico.mp hh; exact Finset.mem_Icc.mpr ⟨by omega, by
            have hle : h ≤ m * q + q := by linarith [this.2]
            omega⟩
        · intro h1 hh1 h2 hh2 heq
          have := (Finset.mem_Ico.mp hh1).1; have := (Finset.mem_Ico.mp hh2).1; omega
        · intro k hk; have := Finset.mem_Icc.mp hk
          exact ⟨k + m * q, Finset.mem_Ico.mpr ⟨by omega, by linarith [this.2]⟩, by omega⟩
        · intro h hh
          have hge : m * q ≤ h := by have := (Finset.mem_Ico.mp hh).1; omega
          conv_lhs => rw [← Nat.sub_add_cancel hge]
          exact hper_m (h - m * q) m
      rw [htail]; push_cast; ring
  have hS_ge : ((H / q : ℕ) : ℝ) * ((q : ℝ) * Bavg q q) ≤ (H : ℝ) * Bavg H q := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlhs : (q : ℝ) * Bavg q q = ∑ h ∈ Finset.Icc 1 q, g h := by
      unfold Bavg; change (q : ℝ) * ((q : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 q, g h) = _
      rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
    have hrhs : (H : ℝ) * Bavg H q = ∑ h ∈ Finset.Icc 1 H, g h := by
      unfold Bavg; change (H : ℝ) * ((H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, g h) = _
      rw [← mul_assoc, mul_inv_cancel₀ hH0, one_mul]
    rw [hlhs, hrhs, ← hblk (H / q)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.div_mul_le_self H q)) (fun h _ _ => hg_nn h)
  have hmul_ge : (H : ℝ) / 2 ≤ ((H / q : ℕ) : ℝ) * (q : ℝ) := by
    have h1 := Nat.div_add_mod H q
    have h2 := Nat.mod_lt H (by omega : 0 < q)
    have h3 : H / q * q = q * (H / q) := Nat.mul_comm _ _
    have h4 : 1 ≤ H / q := Nat.div_pos (by omega) (by omega)
    have hN : H ≤ 2 * (H / q * q) := by nlinarith
    have hR : (H : ℝ) ≤ 2 * (((H / q : ℕ) : ℝ) * (q : ℝ)) := by exact_mod_cast hN
    linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith [Bavg_nonneg q q]

lemma Bavg_self_ge_div_six {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) / 6 ≤ Bavg q q := by
  let F : ℕ → ℝ := fun r => if r = 1 then 1 else 6 * (Nat.totient r : ℝ) * Bavg r r
  have hsum_F : ∀ n : ℕ, 0 < n → ∑ r ∈ n.divisors, F r = (n : ℝ) ^ 2 := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1; simp [F]
    · have h1_mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
      rw [← Finset.add_sum_erase n.divisors F h1_mem]
      have hF1 : F 1 = 1 := by simp [F]
      rw [hF1]
      have horth : ∀ h : ℕ, 1 ≤ h → h ≤ n →
          ∑ a ∈ Finset.range n, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) (((a : ℝ) / (n : ℝ)) : Tcircle)‖ ^ 2 =
            (n : ℝ) * (h : ℝ) := by
        intro h _ hhn
        have hpt : ∀ a : ℕ, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) (((a : ℝ) / (n : ℝ)) : Tcircle)‖ ^ 2 =
            (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, @fourier 1 ((i : ℤ) - (j : ℤ)) (((a : ℝ) / (n : ℝ)) : Tcircle)).re := by
          intro a
          rw [show ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) (((a : ℝ) / (n : ℝ)) : Tcircle)‖ ^ 2 =
              ((∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) (((a : ℝ) / (n : ℝ)) : Tcircle)) *
               star (∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) (((a : ℝ) / (n : ℝ)) : Tcircle))).re by
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
          congr 1; rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [fourier_one_star, ← fourier_add, ← sub_eq_add_neg]
        simp_rw [hpt, ← Complex.re_sum]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range h)]
        have hinner : ∀ i ∈ Finset.range h, ∀ j ∈ Finset.range h,
            ∑ a ∈ Finset.range n, @fourier 1 ((i : ℤ) - (j : ℤ)) (((a : ℝ) / (n : ℝ)) : Tcircle) =
              if i = j then (n : ℂ) else 0 := by
          intro i hi j hj
          rw [sum_fourier_rat n hn]
          have hi' := Finset.mem_range.mp hi
          have hj' := Finset.mem_range.mp hj
          by_cases hij : i = j
          · subst hij; simp
          · simp only [if_neg hij]
            refine if_neg fun ⟨k, hk⟩ => hij ?_
            have h1 : |(i : ℤ) - (j : ℤ)| < (n : ℤ) := by rw [abs_lt]; constructor <;> omega
            rw [hk, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ n)] at h1
            have hk0 : k = 0 := by nlinarith
            subst hk0; simp at hk; omega
        have hsum_c : (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
              ∑ a ∈ Finset.range n, @fourier 1 ((i : ℤ) - (j : ℤ)) (((a : ℝ) / (n : ℝ)) : Tcircle)) =
            ((n : ℝ) * (h : ℝ) : ℂ) := by
          calc _ = ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, (if i = j then (n : ℂ) else 0) :=
                Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hinner i hi j hj
            _ = ∑ i ∈ Finset.range h, (n : ℂ) := Finset.sum_congr rfl fun i hi => by simp [hi]
            _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsum_c]; simp
      have htot_sum : ∑ r ∈ n.divisors.erase 1, (Nat.totient r : ℝ) * Bavg r r =
          ((n : ℝ) ^ 2 - 1) / 6 := by
        have hbij_n : ∀ h : ℕ, ∑ r ∈ n.divisors, ∑ t ∈ ratSet r,
              ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2 =
            ∑ a ∈ Finset.range n, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) (((a : ℝ) / (n : ℝ)) : Tcircle)‖ ^ 2 := by
          intro h
          have hdisj : Set.PairwiseDisjoint (↑n.divisors : Set ℕ) ratSet := fun r1 h1 r2 h2 hne =>
            ratSet_disjoint (Nat.pos_of_mem_divisors h1) (Nat.pos_of_mem_divisors h2) hne
          rw [← Finset.sum_biUnion hdisj]
          symm
          refine Finset.sum_bij (fun a _ => (((a : ℝ) / (n : ℝ)) : Tcircle)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro a ha
            let t : Tcircle := (((a : ℝ) / (n : ℝ)) : Tcircle)
            have hnt : n • t = 0 := by
              dsimp [t]; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
                show (n : ℝ) * ((a : ℝ) / (n : ℝ)) = (a : ℝ) by field_simp,
                QuotientAddGroup.eq_zero_iff]
              exact ⟨a, by simp⟩
            have hord_dvd : addOrderOf t ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hnt
            have hord_pos : 0 < addOrderOf t :=
              addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hnt⟩)
            exact Finset.mem_biUnion.mpr ⟨addOrderOf t, Nat.mem_divisors.mpr ⟨hord_dvd, hn.ne'⟩,
              (mem_ratSet_iff hord_pos t).mpr rfl⟩
          · intro a1 h1 a2 h2 heq
            have ha1 := Finset.mem_range.mp h1
            have ha2 := Finset.mem_range.mp h2
            rw [QuotientAddGroup.eq] at heq
            obtain ⟨k, hk⟩ := heq
            simp only [zsmul_eq_mul, mul_one] at hk
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            have : (a2 : ℝ) - (a1 : ℝ) = (k : ℝ) * (n : ℝ) := by field_simp at hk; linarith
            have hint : (a2 : ℤ) - (a1 : ℤ) = k * n := by exact_mod_cast this
            have hk0 : k = 0 := by nlinarith
            subst hk0; simp at hint; omega
          · intro t ht
            obtain ⟨r, hr, htr⟩ := Finset.mem_biUnion.mp ht
            have hr_dvd := Nat.dvd_of_mem_divisors hr
            have hr_pos := Nat.pos_of_mem_divisors hr
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp htr
            have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
            let a := b * (n / r)
            have ha_lt : a < n := by
              calc b * (n / r) < r * (n / r) := Nat.mul_lt_mul_of_pos_right hb_lt (Nat.div_pos (Nat.le_of_dvd hn hr_dvd) hr_pos)
                _ = n := Nat.mul_div_cancel' hr_dvd
            refine ⟨a, Finset.mem_range.mpr ha_lt, ?_⟩
            congr 1; dsimp [a]
            have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            have hmul : (r : ℝ) * ((n / r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hr_dvd
            have : (a : ℝ) / (n : ℝ) = ((b : ℕ) : ℝ) / (r : ℝ) := by
              rw [show (a : ℝ) = (b : ℝ) * ((n / r : ℕ) : ℝ) by dsimp [a]; push_cast; rfl]
              field_simp; rw [← hmul]; ring
            exact this
        let perSum : ℕ → ℝ := fun r =>
          (n : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 n, ∑ t ∈ ratSet r,
            ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2
        have hper_r : ∀ r ∈ n.divisors.erase 1, (Nat.totient r : ℝ) * Bavg r r = perSum r := by
          intro r hr
          have hr1 : r ≠ 1 := (Finset.mem_erase.mp hr).1
          have hr_div := (Finset.mem_erase.mp hr).2
          have hr_pos := Nat.pos_of_mem_divisors hr_div
          have hr_dvd := Nat.dvd_of_mem_divisors hr_div
          have hr2 : 2 ≤ r := by omega
          let f_t : ℕ → ℝ := fun h => ∑ t ∈ ratSet r, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2
          have hf_per : ∀ h, f_t (h + r) = f_t h := by
            intro h; dsimp [f_t]; refine Finset.sum_congr rfl fun t ht => ?_
            congr 1; congr 1
            have hzero : ∑ j ∈ Finset.range r, @fourier 1 ((h + j : ℕ) : ℤ) t = 0 := by
              have h1 : ∀ j ∈ Finset.range r, @fourier 1 ((h + j : ℕ) : ℤ) t =
                  @fourier 1 (h : ℤ) t * (@fourier 1 1 t) ^ j := fun j _ => by
                rw [Nat.cast_add, fourier_add, fourier_one_pow, fourier_one_pow]
              rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
              have hne : @fourier 1 1 t ≠ 1 := fun heq => by
                have hord := (mem_ratSet_iff hr_pos t).mp ht
                rw [(fourier_one_eq_one_iff t).mp heq, addOrderOf_zero] at hord; omega
              have hpow : (@fourier 1 1 t) ^ r = 1 := by
                rw [← fourier_one_pow, fourier_apply]
                have hrt : r • t = 0 := (mem_ratSet_iff hr_pos t).mp ht ▸ addOrderOf_nsmul_eq_zero t
                rw [show (r : ℤ) • t = 0 by simpa using hrt, fourier_zero']
              rw [geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]
            have hsp_s : ∑ j ∈ Finset.range (h + r), @fourier 1 (j : ℤ) t =
                (∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t) +
                (∑ j ∈ Finset.range r, @fourier 1 ((h + j : ℕ) : ℤ) t) := Finset.sum_range_add _ h r
            change ∑ j ∈ Finset.range (h + r), @fourier 1 (j : ℤ) t = ∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t
            rw [hsp_s, hzero, add_zero]
          have hblk : ∀ m : ℕ, ∑ h ∈ Finset.Icc 1 (m * r), f_t h = (m : ℝ) * ∑ h ∈ Finset.Icc 1 r, f_t h := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              have hsp : Finset.Icc 1 ((m + 1) * r) = Finset.Icc 1 (m * r) ∪ Finset.Ico (m * r + 1) ((m + 1) * r + 1) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
                constructor
                · intro ⟨h1, h2⟩; by_cases hk : k ≤ m * r
                  · exact Or.inl ⟨h1, hk⟩
                  · exact Or.inr ⟨by omega, by omega⟩
                · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
              have hdj : Disjoint (Finset.Icc 1 (m * r)) (Finset.Ico (m * r + 1) ((m + 1) * r + 1)) := by
                rw [Finset.disjoint_left]; intro k h1 h2
                have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
              rw [hsp, Finset.sum_union hdj, ih]
              have hpm : ∀ h k : ℕ, f_t (h + k * r) = f_t h := by
                intro h k; induction k with
                | zero => simp
                | succ k ihk => rw [show h + (k + 1) * r = (h + k * r) + r by ring, hf_per, ihk]
              have htail : ∑ h ∈ Finset.Ico (m * r + 1) ((m + 1) * r + 1), f_t h = ∑ h ∈ Finset.Icc 1 r, f_t h :=
                Finset.sum_bij (fun h _ => h - m * r)
                  (fun h hh => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hh).1; omega,
                    by have hlt := (Finset.mem_Ico.mp hh).2; rw [Nat.succ_mul] at hlt; omega⟩)
                  (fun h1 hh1 h2 hh2 heq => by
                    have := (Finset.mem_Ico.mp hh1).1; have := (Finset.mem_Ico.mp hh2).1; omega)
                  (fun k hk => ⟨k + m * r, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
                    by have h2 := (Finset.mem_Icc.mp hk).2; rw [Nat.succ_mul]; omega⟩, by omega⟩)
                  (fun h hh => by
                    have hge : m * r ≤ h := by have := (Finset.mem_Ico.mp hh).1; omega
                    conv_lhs => rw [← Nat.sub_add_cancel hge]
                    exact hpm (h - m * r) m)
              rw [htail]; push_cast; ring
          have hBn := hblk (n / r)
          rw [Nat.div_mul_cancel hr_dvd] at hBn
          have hphi0 : (Nat.totient r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hr_pos).ne'
          have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          have hm_eq : ((n / r : ℕ) : ℝ) * (r : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hr_dvd
          unfold Bavg
          change (Nat.totient r : ℝ) * ((r : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 r, (Nat.totient r : ℝ)⁻¹ * f_t h) =
            (n : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 n, f_t h
          rw [← Finset.mul_sum, hBn]
          have h1 : (Nat.totient r : ℝ) * ((r : ℝ)⁻¹ * ((Nat.totient r : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 r, f_t h)) =
              (r : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 r, f_t h := by
            field_simp [hphi0, hr0]
          rw [h1, ← hm_eq, mul_inv, mul_comm ((n / r : ℕ) : ℝ)⁻¹ (r : ℝ)⁻¹, mul_assoc,
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hn hr_dvd) hr_pos).ne')]
        have hsum_all : ∑ r ∈ n.divisors, perSum r =
            (n : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 n, (n : ℝ) * (h : ℝ) := by
          dsimp only [perSum]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun h hh => ?_
          rw [hbij_n h]
          exact horth h (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2
        have hlin : ∑ h ∈ Finset.Icc 1 n, (h : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
          have : 2 * ∑ h ∈ Finset.Icc 1 n, h = n * (n + 1) := by
            clear hsum_all hper_r perSum hbij_n horth hF1 h1_mem hn1 hn F
            induction n with
            | zero => simp
            | succ k ih =>
              rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp), mul_add, ih]; ring
          have hR : (2 : ℝ) * ∑ h ∈ Finset.Icc 1 n, (h : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
            simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) this
          push_cast at hR; linarith
        have hsq : ∑ h ∈ Finset.Icc 1 n, (h : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
          have : 6 * ∑ h ∈ Finset.Icc 1 n, h ^ 2 = n * (n + 1) * (2 * n + 1) := by
            clear hsum_all hper_r perSum hbij_n hlin horth hF1 h1_mem hn1 hn F
            induction n with
            | zero => simp
            | succ k ih =>
              rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp), mul_add, ih]; ring
          have hR : (6 : ℝ) * ∑ h ∈ Finset.Icc 1 n, (h : ℝ) ^ 2 = ((n * (n + 1) * (2 * n + 1) : ℕ) : ℝ) := by
            simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast (R := ℝ)) this
          push_cast at hR; linarith
        have hsum_er : ∑ r ∈ n.divisors.erase 1, (Nat.totient r : ℝ) * Bavg r r =
            (n : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 n, ((n : ℝ) * (h : ℝ) - (h : ℝ) ^ 2) := by
          rw [Finset.sum_congr rfl hper_r]
          rw [← Finset.sum_erase_add n.divisors perSum h1_mem] at hsum_all
          have h1v : perSum 1 = (n : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 n, (h : ℝ) ^ 2 := by
            dsimp only [perSum]; congr 1
            exact Finset.sum_congr rfl fun h _ => by
              simp only [ratSet_one, Finset.sum_singleton, fourier_eval_zero,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
          rw [h1v] at hsum_all
          rw [Finset.sum_sub_distrib, mul_sub]
          linarith
        rw [hsum_er, Finset.sum_sub_distrib, ← Finset.mul_sum, hlin, hsq]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have heq_sum : ∑ r ∈ n.divisors.erase 1, F r =
          6 * ∑ r ∈ n.divisors.erase 1, (Nat.totient r : ℝ) * Bavg r r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => by
          have hr1 : r ≠ 1 := (Finset.mem_erase.mp hr).1
          simp [F, hr1]; ring
      rw [heq_sum, htot_sum]; ring
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum_F) q (by omega)
  have hFq : F q = 6 * (Nat.totient q : ℝ) * Bavg q q := by simp [F, show q ≠ 1 by omega]
  rw [hFq] at hinv
  have hmob : ∑ x ∈ q.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ) ^ 2 =
      (q : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) := by
    have h1 : ∑ x ∈ q.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ) ^ 2 =
        (q : ℝ) ^ 2 * ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x.1)
        (fun x hx => Nat.fst_mem_divisors_of_mem_antidiagonal hx)
        (fun x1 h1 x2 h2 heq => by
          have e1 := (Nat.mem_divisorsAntidiagonal.mp h1).1
          have e2 := (Nat.mem_divisorsAntidiagonal.mp h2).1
          have hd0 : 0 < x1.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal h1)
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hd0 (by rw [e1, heq, e2])))
        (fun d hd => ⟨(d, q / d), Nat.mem_divisorsAntidiagonal.mpr
          ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), (by omega : q ≠ 0)⟩, rfl⟩)
        (fun x hx => by
          have hm : (x.1 : ℝ) * (x.2 : ℝ) = (q : ℝ) := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1
          have h0 : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors
            (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).ne'
          have hm2 : (x.1 : ℝ) ^ 2 * (x.2 : ℝ) ^ 2 = (q : ℝ) ^ 2 := by rw [← mul_pow, hm]
          rw [mul_div_assoc', eq_div_iff (pow_ne_zero 2 h0)]
          calc (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ) ^ 2 * (x.1 : ℝ) ^ 2
              = (ArithmeticFunction.moebius x.1 : ℝ) * ((x.1 : ℝ) ^ 2 * (x.2 : ℝ) ^ 2) := by ring
            _ = (q : ℝ) ^ 2 * (ArithmeticFunction.moebius x.1 : ℝ) := by rw [hm2]; ring)
    rw [h1]; congr 1
    have hprod_rw : ∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) =
        ∏ p ∈ q.primeFactors, (1 + (-(((p : ℝ) ^ 2)⁻¹))) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hprod_rw, Finset.prod_one_add]
    have hsq_only : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) =
        ∑ d ∈ q.divisors.filter Squarefree, (ArithmeticFunction.moebius d : ℝ) / ((d : ℝ) ^ 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hsq
      · rfl
      · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    rw [hsq_only]
    symm
    refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
    · intro T hT
      have hTpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
      have hTdvd : (∏ p ∈ T, p) ∣ q :=
        finset_prod_dvd_of_primes hTpr fun p hp =>
          Nat.dvd_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
      have hTsq : Squarefree (∏ p ∈ T, p) :=
        finset_squarefree_prod_primes hTpr
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hTdvd, by omega⟩, hTsq⟩
    · intro T1 hT1 T2 hT2 heq
      ext p; constructor <;> intro hp
      · have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT1 hp)
        obtain ⟨p', hp', hpp'⟩ := (hpp.prime.dvd_finset_prod_iff id).mp (heq ▸ Finset.dvd_prod_of_mem id hp)
        exact ((Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT2 hp'))).mp hpp') ▸ hp'
      · have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT2 hp)
        obtain ⟨p', hp', hpp'⟩ := (hpp.prime.dvd_finset_prod_iff id).mp (heq.symm ▸ Finset.dvd_prod_of_mem id hp)
        exact ((Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT1 hp'))).mp hpp') ▸ hp'
    · intro d hd
      obtain ⟨hdd, hsq⟩ := Finset.mem_filter.mp hd
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr fun p hp =>
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hdd), by omega⟩, ?_⟩
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hdd
      have h1 : ∀ p ∈ d.primeFactors, d.factorization p = 1 := fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hge := Nat.Prime.factorization_pos_of_dvd hpp hd0.ne' (Nat.dvd_of_mem_primeFactors hp)
        have hle : d.factorization p ≤ 1 := by
          by_contra hc; push Not at hc
          exact hpp.not_isUnit (hsq p (by rw [← sq]; exact (Nat.pow_dvd_pow p hc).trans (Nat.ordProj_dvd d p)))
        omega
      calc ∏ p ∈ d.primeFactors, p = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [h1 p hp, pow_one]
        _ = d.factorization.prod (fun p e => p ^ e) :=
            (Finsupp.prod_of_support_subset _ (Nat.support_factorization d).le _ (fun _ _ => by simp)).symm
        _ = d := Nat.prod_factorization_pow_eq_self hd0.ne'
    · intro T hT
      have hTpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
      have hμT : (ArithmeticFunction.moebius (∏ p ∈ T, p) : ℝ) = ∏ _p ∈ T, (-1 : ℝ) := by
        have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
            ArithmeticFunction.moebius (∏ p ∈ S, p) = ∏ _p ∈ S, (-1 : ℤ) := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | @insert p S hp ih =>
            intro hSp
            have hpp := hSp p (Finset.mem_insert_self p S)
            have hcop : Nat.Coprime p (∏ r ∈ S, r) :=
              Nat.Coprime.prod_right fun r hr =>
                (Nat.coprime_primes hpp (hSp r (Finset.mem_insert_of_mem hr))).mpr fun heq => hp (heq ▸ hr)
            rw [Finset.prod_insert hp, Finset.prod_insert hp,
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime hpp, ih (fun r hr => hSp r (Finset.mem_insert_of_mem hr))]
        exact_mod_cast hind T hTpr
      rw [hμT, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun _ _ => by ring
  have hphi : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hQ := Nat.totient_eq_mul_prod_factors q
    have hR : ((Nat.totient q : ℚ) : ℝ) = (((q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹)) : ℚ) :=
      congrArg (Rat.cast (K := ℝ)) hQ
    simpa [Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hR
  have hfac : ∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) =
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by ring
  have hprod_ge : 1 ≤ ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) := by
    have hind : ∀ S : Finset ℕ, 1 ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert p S hp ih =>
        rw [Finset.prod_insert hp]
        have h1 : 1 ≤ 1 + (p : ℝ)⁻¹ := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
        nlinarith
    exact hind q.primeFactors
  have hphi_pos : 0 < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have h6 : 6 * (Nat.totient q : ℝ) * Bavg q q =
      (q : ℝ) * (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) := by
    rw [← hinv, hmob, hfac, hphi]; ring
  have hmul : (q : ℝ) * (Nat.totient q : ℝ) ≤ (q : ℝ) * (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) :=
    le_mul_of_one_le_right (by positivity) hprod_ge
  nlinarith

theorem erdos_67_core (f : ℕ → ({-1, 1} : Finset ℝ)) (C : ℝ) (hC : 0 < C) :
    ∃ d ≥ 1, ∃ m ≥ 1, C < |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1| := by
  by_contra hbdd
  push Not at hbdd
  let s : ℕ → Bool := fun n => decide ((f n).1 = 1)
  have hbval_eq : ∀ n : ℕ, bval (s n) = (f n).1 := by
    intro n
    have hmem : (f n).1 = -1 ∨ (f n).1 = 1 := by
      rcases Finset.mem_insert.mp (f n).2 with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    rcases hmem with h | h
    · simp only [s, bval, h, decide_eq_false (by norm_num : (-1 : ℝ) ≠ 1)]; rfl
    · simp only [s, bval, h, decide_true]; rfl
  have hblock_bd : ∀ d n h : ℕ, 1 ≤ d → 1 ≤ n → 1 ≤ h →
      (∑ j ∈ Finset.range h, bval (s (d * (n + j)))) ^ 2 ≤ 4 * C ^ 2 := by
    intro d n h hd hn hh
    have habs : |∑ j ∈ Finset.range h, bval (s (d * (n + j)))| ≤ 2 * C := by
      simp_rw [hbval_eq]
      have hshift : ∑ j ∈ Finset.range h, (f (d * (n + j))).1 =
          ∑ k ∈ Finset.Icc n (n + h - 1), (f (k * d)).1 := by
        refine Finset.sum_bij (fun j _ => n + j)
          (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ heq => by omega)
          (fun k hk => ⟨k - n, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by
            have := Finset.mem_Icc.mp hk; omega⟩)
          (fun j _ => by congr 1; ring)
      rw [hshift]
      by_cases hn1 : n = 1
      · subst hn1
        have := hbdd d hd (1 + h - 1) (by omega)
        linarith
      · have hsplit : Finset.Icc 1 (n + h - 1) = Finset.Icc 1 (n - 1) ∪ Finset.Icc n (n + h - 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (n - 1)) (Finset.Icc n (n + h - 1)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        have hsum_eq : ∑ k ∈ Finset.Icc n (n + h - 1), (f (k * d)).1 =
            (∑ k ∈ Finset.Icc 1 (n + h - 1), (f (k * d)).1) -
            (∑ k ∈ Finset.Icc 1 (n - 1), (f (k * d)).1) := by
          rw [hsplit, Finset.sum_union hdisj]; ring
        rw [hsum_eq]
        exact (abs_sub _ _).trans (by linarith [hbdd d hd (n + h - 1) (by omega), hbdd d hd (n - 1) (by omega)])
    rw [← sq_abs]
    calc |∑ j ∈ Finset.range h, bval (s (d * (n + j)))| ^ 2
        ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 4 * C ^ 2 := by ring
  obtain ⟨μ, hμ_reg, hμ_prob, hF⟩ := exists_specMeasure s
  haveI : μ.Regular := hμ_reg
  haveI : IsProbabilityMeasure μ := hμ_prob
  have hV_le : ∀ h : ℕ, 1 ≤ h →
      ∫ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μ ≤ 4 * C ^ 2 := by
    intro h hh
    have hexp : ∫ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μ =
        ∑ w : Fin h → Bool, Plaw s h 1 w 0 * (∑ j : Fin h, bval (w j)) ^ 2 := by
      have hpt : ∀ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 =
          (∑ i : Fin h, ∑ j : Fin h, @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x).re := by
        intro x
        rw [← Fin.sum_univ_eq_sum_range (fun j => @fourier 1 (j : ℤ) x),
          show ‖∑ j : Fin h, @fourier 1 (j.val : ℤ) x‖ ^ 2 =
            ((∑ j : Fin h, @fourier 1 (j.val : ℤ) x) *
             star (∑ j : Fin h, @fourier 1 (j.val : ℤ) x)).re by
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
        congr 1; rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [fourier_one_star, ← fourier_add, ← sub_eq_add_neg]
      have hfn : (fun x : Tcircle => ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2) =
          fun x => (∑ i : Fin h, ∑ j : Fin h, @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x).re := funext hpt
      have hcont_sum : Integrable (fun x : Tcircle => ∑ i : Fin h, ∑ j : Fin h,
          @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x) μ :=
        (continuous_finsetSum Finset.univ fun _ _ => continuous_finsetSum Finset.univ fun _ _ =>
          map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hfn]
      have hre_pull : ∫ x : Tcircle, (∑ i : Fin h, ∑ j : Fin h, @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x).re ∂μ =
          (∫ x : Tcircle, ∑ i : Fin h, ∑ j : Fin h, @fourier 1 ((i.val : ℤ) - (j.val : ℤ)) x ∂μ).re :=
        integral_re hcont_sum
      rw [hre_pull]
      rw [integral_finsetSum Finset.univ fun _ _ => (continuous_finsetSum Finset.univ fun _ _ =>
        map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      simp_rw [integral_finsetSum Finset.univ fun _ _ =>
        (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), hF]
      have hre : (∑ i : Fin h, ∑ j : Fin h, (corr s ((i.val : ℤ) - (j.val : ℤ)) : ℂ)).re =
          ∑ i : Fin h, ∑ j : Fin h, corr s ((i.val : ℤ) - (j.val : ℤ)) := by
        simp [Complex.re_sum]
      rw [hre]
      simp_rw [← Plaw_expect_pair s]
      calc ∑ i : Fin h, ∑ j : Fin h, ∑ w : Fin h → Bool, Plaw s h 1 w 0 * (bval (w i) * bval (w j))
          = ∑ i : Fin h, ∑ w : Fin h → Bool, ∑ j : Fin h, Plaw s h 1 w 0 * (bval (w i) * bval (w j)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w : Fin h → Bool, ∑ i : Fin h, ∑ j : Fin h, Plaw s h 1 w 0 * (bval (w i) * bval (w j)) :=
            Finset.sum_comm
        _ = ∑ w : Fin h → Bool, Plaw s h 1 w 0 * ∑ i : Fin h, ∑ j : Fin h, bval (w i) * bval (w j) :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ w : Fin h → Bool, Plaw s h 1 w 0 * (∑ j : Fin h, bval (w j)) ^ 2 := by
            refine Finset.sum_congr rfl fun w _ => by
              congr 1; rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hexp]
    have hlaw_bd : ∀ w : Fin h → Bool, Plaw s h 1 w 0 ≠ 0 → (∑ j : Fin h, bval (w j)) ^ 2 ≤ 4 * C ^ 2 := by
      intro w hne
      by_contra hgt; push Not at hgt
      have hzero : ∀ M : ℕ, 1 ≤ M → lawFin s M h 1 w 0 = 0 := by
        intro M hM
        unfold lawFin expD expN
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
        refine mul_eq_zero_of_right _ (if_neg fun ⟨hw, _⟩ => ?_)
        have hsum_eq : ∑ j : Fin h, bval (w j) = ∑ j ∈ Finset.range h, bval (s (dilate M e * (t + 1 + j))) :=
          Finset.sum_bij (fun j _ => j.val)
            (fun j _ => Finset.mem_range.mpr j.isLt)
            (fun j₁ _ j₂ _ heq => Fin.ext heq)
            (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
            (fun j _ => by rw [(hw j).symm])
        have hbd := hblock_bd (dilate M e) (t + 1) h (dilate_pos M e) (Nat.succ_pos t) hh
        rw [← hsum_eq] at hbd; linarith
      have hlim0 : Tendsto (fun M => lawFin s M h 1 w 0) ultraN (nhds 0) :=
        tendsto_const_nhds.congr' (ultraN_le_atTop (eventually_atTop.mpr ⟨1, fun M hM => (hzero M hM).symm⟩))
      exact hne (tendsto_nhds_unique (lawFin_tendsto s h 1 w 0) hlim0)
    calc ∑ w : Fin h → Bool, Plaw s h 1 w 0 * (∑ j : Fin h, bval (w j)) ^ 2
        ≤ ∑ w : Fin h → Bool, Plaw s h 1 w 0 * (4 * C ^ 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hw : Plaw s h 1 w 0 = 0
          · simp [hw]
          · exact mul_le_mul_of_nonneg_left (hlaw_bd w hw) (Plaw_nonneg _ _ _ _ _)
      _ = (∑ w : Fin h → Bool, Plaw s h 1 w 0) * (4 * C ^ 2) := by rw [← Finset.sum_mul]
      _ = 4 * C ^ 2 := by
          have h1s : ∀ w : Fin h → Bool, ∑ r : ZMod 1, Plaw s h 1 w r = Plaw s h 1 w 0 := fun w =>
            Fintype.sum_eq_single (0 : ZMod 1) fun r hr => absurd (Subsingleton.elim r 0) hr
          have hs := Plaw_sum_eq_one s h 1
          simp_rw [h1s] at hs; rw [hs, one_mul]
  let ratAll : Set Tcircle := {t : Tcircle | IsRatT t}
  let μr : Measure Tcircle := μ.restrict ratAll
  let ν : Measure Tcircle := μ.restrict ratAllᶜ
  have hrat_meas : MeasurableSet ratAll := by
    have : ratAll = ⋃ q : ℕ, if 1 ≤ q then (ratSet q : Set Tcircle) else ∅ := by
      ext t; simp only [ratAll, Set.mem_setOf_eq, Set.mem_iUnion, isRatT_iff_exists_ratSet]
      exact ⟨fun ⟨q, hq, ht⟩ => ⟨q, by simp [hq, ht]⟩, fun ⟨q, h⟩ => by
        by_cases h1 : 1 ≤ q
        · simp [h1] at h; exact ⟨q, h1, h⟩
        · simp [h1] at h⟩
    rw [this]
    exact (Set.countable_iUnion fun q => by
      split_ifs
      · exact Finset.countable_toSet _
      · exact Set.countable_empty).measurableSet
  have hν_eq_haar : ν = (ν Set.univ) • AddCircle.haarAddCircle := by
    haveI : ν.Regular := inferInstance
    haveI : IsFiniteMeasure ((ν Set.univ) • (AddCircle.haarAddCircle : Measure Tcircle)) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul,
            show (AddCircle.haarAddCircle : Measure Tcircle) Set.univ = 1 from measure_univ, mul_one]
          exact measure_lt_top ν Set.univ⟩
    haveI : ((ν Set.univ) • (AddCircle.haarAddCircle : Measure Tcircle)).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    refine measure_eq_of_fourier_eq _ _ fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [fourier_zero, integral_const, smul_eq_mul, Measure.real_def]
    · rw [integral_smul_measure, integral_fourier_haar, if_neg hn, smul_zero]
      rcases Int.natAbs_eq n with hpos | hneg
      · rw [hpos]; exact nu_fourier_eq_zero s μ hF (Int.natAbs_pos.mpr hn)
      · rw [hneg]
        have h1 := nu_fourier_eq_zero s μ hF (Int.natAbs_pos.mpr hn)
        have hstar : ∫ x : Tcircle, @fourier 1 (-(n.natAbs : ℤ)) x ∂ν =
            star (∫ x : Tcircle, @fourier 1 (n.natAbs : ℤ) x ∂ν) := by
          rw [Complex.star_def, ← integral_conj]
          exact integral_congr_ae (ae_of_all _ fun x => (fourier_one_conj _ x).symm)
        rw [hstar, h1, star_zero]
  let α : ℝ := (ν Set.univ).toReal
  have hVavg_le : ∀ H : ℕ, 1 ≤ H →
      (H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, ∫ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μ ≤
        4 * C ^ 2 := by
    intro H hH
    calc (H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, ∫ x, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μ
        ≤ (H : ℝ)⁻¹ * ∑ _h ∈ Finset.Icc 1 H, (4 * C ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => hV_le h (Finset.mem_Icc.mp hh).1) (by positivity)
      _ = 4 * C ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]
  have hVavg_ge : ∀ H : ℕ, 1 ≤ H → ∀ S : Finset ℕ, (∀ q ∈ S, 2 ≤ q) →
      α * ((H : ℝ) + 1) / 2 + atomW μ 1 * ((H : ℝ) + 1) * (2 * (H : ℝ) + 1) / 6 +
        ∑ q ∈ S, atomW μ q * Bavg H q ≤
      (H : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 H, ∫ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μ := by
    intro H hH1 S hS
    by_cases hH0 : H = 0
    · omega
    · have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
      have hterm : ∀ h ∈ Finset.Icc 1 H,
          α * (h : ℝ) + atomW μ 1 * (h : ℝ) ^ 2 +
            ∑ q ∈ S, (atomW μ q / (Nat.totient q : ℝ)) *
              ∑ t ∈ ratSet q, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2 ≤
          ∫ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μ := by
        intro h _
        have hcont_g : Continuous (fun x : Tcircle => ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2) :=
          (continuous_norm.comp (continuous_finset_sum _ fun _ _ => map_continuous _)).pow 2
        have hsplit := integral_add_measure (μ := μr) (ν := ν)
          (hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [← (Measure.restrict_add_restrict_compl hrat_meas).symm] at hsplit
        rw [hsplit]
        have hν_val : ∫ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂ν = α * (h : ℝ) := by
          rw [hν_eq_haar, integral_smul_measure, smul_eq_mul]; congr 1
          have hpt : ∀ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 =
              (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, @fourier 1 ((i : ℤ) - (j : ℤ)) x).re := by
            intro x
            rw [show ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 =
                ((∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x) *
                 star (∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x)).re by
              rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
            congr 1; rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [fourier_one_star, ← fourier_add, ← sub_eq_add_neg]
          have hfn : (fun x : Tcircle => ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2) =
              fun x => (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, @fourier 1 ((i : ℤ) - (j : ℤ)) x).re := funext hpt
          have hcont_sum : Integrable (fun x : Tcircle => ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
              @fourier 1 ((i : ℤ) - (j : ℤ)) x) AddCircle.haarAddCircle :=
            (continuous_finsetSum (Finset.range h) fun _ _ => continuous_finsetSum (Finset.range h) fun _ _ =>
              map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [hfn]
          have hre_pull : ∫ x : Tcircle, (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
                @fourier 1 ((i : ℤ) - (j : ℤ)) x).re ∂AddCircle.haarAddCircle =
              (∫ x : Tcircle, ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
                @fourier 1 ((i : ℤ) - (j : ℤ)) x ∂AddCircle.haarAddCircle).re :=
            integral_re hcont_sum
          rw [hre_pull]
          rw [integral_finsetSum (Finset.range h) fun _ _ => (continuous_finsetSum (Finset.range h) fun _ _ =>
            map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
          simp_rw [integral_finsetSum (Finset.range h) fun _ _ =>
            (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
            integral_fourier_haar]
          have : ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
              (if (i : ℤ) - (j : ℤ) = 0 then (1 : ℂ) else 0) = (h : ℂ) := by
            calc _ = ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, (if i = j then (1 : ℂ) else 0) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                    by_cases hij : i = j <;> simp [hij, sub_eq_zero]
              _ = ∑ _i ∈ Finset.range h, (1 : ℂ) := Finset.sum_congr rfl fun i hi => by simp [hi]
              _ = (h : ℂ) := by simp
          rw [this]; simp
        have hμr_ge : atomW μ 1 * (h : ℝ) ^ 2 +
              ∑ q ∈ S, (atomW μ q / (Nat.totient q : ℝ)) *
                ∑ t ∈ ratSet q, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2 ≤
            ∫ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μr := by
          let U : Finset Tcircle := insert 0 (S.biUnion ratSet)
          have h0_nm : (0 : Tcircle) ∉ S.biUnion ratSet := by
            intro hmem; obtain ⟨q, hqS, h0q⟩ := Finset.mem_biUnion.mp hmem
            have hq2 := hS q hqS
            have := (mem_ratSet_iff (by omega : 1 ≤ q) 0).mp h0q
            rw [addOrderOf_zero] at this; omega
          have hdisj : Set.PairwiseDisjoint (↑S : Set ℕ) ratSet := fun q1 h1 q2 h2 hne =>
            ratSet_disjoint (by have := hS q1 h1; omega) (by have := hS q2 h2; omega) hne
          have hU_eq : ∑ t ∈ U, (μ {t}).toReal * ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2 =
              atomW μ 1 * (h : ℝ) ^ 2 +
                ∑ q ∈ S, (atomW μ q / (Nat.totient q : ℝ)) *
                  ∑ t ∈ ratSet q, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2 := by
            rw [Finset.sum_insert h0_nm, Finset.sum_biUnion hdisj]
            congr 1
            · rw [atomW_one]; simp [fourier_eval_zero]
            · refine Finset.sum_congr rfl fun q hq => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t ht => by
                rw [atom_eq_div_totient s μ hF (hS q hq) ht]
          rw [← hU_eq]
          calc ∑ t ∈ U, (μ {t}).toReal * ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2
              = ∫ x in (U : Set Tcircle), ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μr := by
                have : (U : Set Tcircle) = ⋃ t ∈ U, ({t} : Set Tcircle) := by ext x; simp
                rw [this, integral_biUnion_finset]
                · refine Finset.sum_congr rfl fun t ht => ?_
                  rw [integral_singleton, smul_eq_mul]; congr 1
                  have ht_rat : t ∈ ratAll := by
                    rcases Finset.mem_insert.mp ht with rfl | hb
                    · exact isRatT_zero
                    · obtain ⟨q, hq, htq⟩ := Finset.mem_biUnion.mp hb
                      exact (isRatT_iff_exists_ratSet t).mpr ⟨q, by have := hS q hq; omega, htq⟩
                  dsimp [μr]
                  rw [Measure.real_def, Measure.restrict_apply (measurableSet_singleton t),
                    Set.singleton_inter_of_mem ht_rat]
                · intro x _; exact measurableSet_singleton x
                · intro x _ y _ hxy; dsimp only [Function.onFun]; exact Set.disjoint_singleton.mpr hxy
                · intro _ _; exact (hcont_g.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)).integrableOn
            _ ≤ ∫ x : Tcircle, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) x‖ ^ 2 ∂μr :=
                setIntegral_le_integral (hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                  (ae_of_all _ fun _ => sq_nonneg _)
        linarith
      have hlin : ∑ h ∈ Finset.Icc 1 H, (h : ℝ) = (H : ℝ) * ((H : ℝ) + 1) / 2 := by
        have : 2 * ∑ h ∈ Finset.Icc 1 H, h = H * (H + 1) := by
          clear hterm hVavg_le hV_le hF hH0 hHpos hH1 S hS
          induction H with
          | zero => simp
          | succ k ih =>
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), mul_add, ih]; ring
        have hR : (2 : ℝ) * ∑ h ∈ Finset.Icc 1 H, (h : ℝ) = ((H * (H + 1) : ℕ) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) this
        push_cast at hR; linarith
      have hsq : ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ 2 = (H : ℝ) * ((H : ℝ) + 1) * (2 * (H : ℝ) + 1) / 6 := by
        have : 6 * ∑ h ∈ Finset.Icc 1 H, h ^ 2 = H * (H + 1) * (2 * H + 1) := by
          clear hterm hlin hVavg_le hV_le hF hH0 hHpos hH1 S hS
          induction H with
          | zero => simp
          | succ k ih =>
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), mul_add, ih]; ring
        have hR : (6 : ℝ) * ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ 2 = ((H * (H + 1) * (2 * H + 1) : ℕ) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast (R := ℝ)) this
        push_cast at hR; linarith
      have hsum_le := Finset.sum_le_sum hterm
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (H : ℝ)⁻¹)
      refine le_trans ?_ hmul
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlin, hsq]
      rw [Finset.sum_comm (s := Finset.Icc 1 H) (t := S)]
      have heq_B : (H : ℝ)⁻¹ * ∑ q ∈ S, ∑ h ∈ Finset.Icc 1 H,
            (atomW μ q / (Nat.totient q : ℝ)) *
              ∑ t ∈ ratSet q, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2 =
          ∑ q ∈ S, atomW μ q * Bavg H q := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        unfold Bavg; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      have heq_tot : (H : ℝ)⁻¹ * (α * ((H : ℝ) * ((H : ℝ) + 1) / 2) +
            atomW μ 1 * ((H : ℝ) * ((H : ℝ) + 1) * (2 * (H : ℝ) + 1) / 6) +
            ∑ q ∈ S, ∑ h ∈ Finset.Icc 1 H, (atomW μ q / (Nat.totient q : ℝ)) *
              ∑ t ∈ ratSet q, ‖∑ j ∈ Finset.range h, @fourier 1 (j : ℤ) t‖ ^ 2) =
          α * ((H : ℝ) + 1) / 2 + atomW μ 1 * ((H : ℝ) + 1) * (2 * (H : ℝ) + 1) / 6 +
            ∑ q ∈ S, atomW μ q * Bavg H q := by
        rw [mul_add, mul_add, heq_B]; field_simp
      exact heq_tot.symm.le
  by_cases hα : 0 < α
  · obtain ⟨H, hH⟩ := exists_nat_gt (8 * C ^ 2 / α)
    have h1 := hVavg_ge (max H 1) (le_max_right _ _) ∅ (by simp)
    have h2 := hVavg_le (max H 1) (le_max_right _ _)
    simp only [Finset.sum_empty, add_zero] at h1
    have hH1 : 8 * C ^ 2 / α < ((max H 1 : ℕ) : ℝ) := hH.trans_le (by exact_mod_cast le_max_left H 1)
    have := (div_lt_iff₀ hα).mp hH1
    have hw1_nn : 0 ≤ atomW μ 1 * (((max H 1 : ℕ) : ℝ) + 1) * (2 * ((max H 1 : ℕ) : ℝ) + 1) / 6 := by
      have := atomW_nonneg μ 1; positivity
    nlinarith
  · push Not at hα
    have hα0 : α = 0 := le_antisymm hα ENNReal.toReal_nonneg
    by_cases hw1 : 0 < atomW μ 1
    · obtain ⟨H, hH⟩ := exists_nat_gt (24 * C ^ 2 / atomW μ 1)
      have h1 := hVavg_ge (max H 1) (le_max_right _ _) ∅ (by simp)
      have h2 := hVavg_le (max H 1) (le_max_right _ _)
      simp only [hα0, zero_mul, zero_div, zero_add, Finset.sum_empty, add_zero] at h1
      have hH1 : 24 * C ^ 2 / atomW μ 1 < ((max H 1 : ℕ) : ℝ) :=
        hH.trans_le (by exact_mod_cast le_max_left H 1)
      have := (div_lt_iff₀ hw1).mp hH1
      nlinarith
    · push Not at hw1
      have hw10 : atomW μ 1 = 0 := le_antisymm hw1 (atomW_nonneg μ 1)
      have hex_q : ∃ q : ℕ, 2 ≤ q ∧ 0 < atomW μ q := by
        by_contra hnone; push Not at hnone
        have hμr_zero : μr Set.univ = 0 := by
          have hunion : ratAll = ⋃ q : ℕ, if 1 ≤ q then (ratSet q : Set Tcircle) else ∅ := by
            ext t; simp only [ratAll, Set.mem_setOf_eq, Set.mem_iUnion, isRatT_iff_exists_ratSet]
            exact ⟨fun ⟨q, hq, ht⟩ => ⟨q, by simp [hq, ht]⟩, fun ⟨q, h⟩ => by
              by_cases h1 : 1 ≤ q
              · simp [h1] at h; exact ⟨q, h1, h⟩
              · simp [h1] at h⟩
          dsimp [μr]
          rw [Measure.restrict_apply_univ, hunion]
          refine (measure_iUnion_null_iff).mpr fun q => ?_
          split_ifs with hq1
          · have hq0 : atomW μ q = 0 := by
              by_cases hq2 : 2 ≤ q
              · exact le_antisymm (hnone q hq2) (atomW_nonneg μ q)
              · have : q = 1 := by omega
                rw [this, hw10]
            have hsum_z : ∀ t ∈ ratSet q, (μ {t}).toReal = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).mp hq0
            rw [show (ratSet q : Set Tcircle) = ⋃ t ∈ ratSet q, ({t} : Set Tcircle) by ext x; simp]
            exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun t ht =>
              ((ENNReal.toReal_eq_zero_iff _).mp (hsum_z t ht)).resolve_right (measure_ne_top μ _)
          · exact measure_empty
        have hν_zero : ν Set.univ = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hα0).resolve_right (measure_ne_top ν _)
        have h1 : μ Set.univ = 0 := by
          have := (Measure.restrict_add_restrict_compl hrat_meas (μ := μ)).symm
          have h := congrArg (fun ρ : Measure Tcircle => ρ Set.univ) this
          simpa [μr, ν, hμr_zero, hν_zero] using h
        have hprob1 : μ Set.univ = 1 := measure_univ
        rw [hprob1] at h1; exact one_ne_zero h1
      obtain ⟨q, hq2, hqw⟩ := hex_q
      obtain ⟨K, hK⟩ := exists_nat_gt (48 * C ^ 2 / ((q : ℝ) * atomW μ q))
      let H : ℕ := 2 * q ^ K
      let S : Finset ℕ := (Finset.range K).image fun j => q ^ (j + 1)
      have hS_ge2 : ∀ r ∈ S, 2 ≤ r := by
        intro r hr; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        calc 2 ≤ q := hq2
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 := hVavg_ge H (by have : 1 ≤ q ^ K := Nat.one_le_pow _ _ (by omega); omega) S hS_ge2
      have h2 := hVavg_le H (by have : 1 ≤ q ^ K := Nat.one_le_pow _ _ (by omega); omega)
      simp only [hα0, hw10, zero_mul, zero_div, zero_add] at h1
      have hS_sum : (K : ℝ) * ((q : ℝ) * atomW μ q / 12) ≤ ∑ r ∈ S, atomW μ r * Bavg H r := by
        have hinj : Set.InjOn (fun j : ℕ => q ^ (j + 1)) (Finset.range K : Set ℕ) := by
          intro a _ b _ heq
          have := Nat.pow_right_injective (by omega : 2 ≤ q) heq
          omega
        rw [Finset.sum_image hinj]
        calc (K : ℝ) * ((q : ℝ) * atomW μ q / 12)
            = ∑ _j ∈ Finset.range K, ((q : ℝ) * atomW μ q / 12) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range K, atomW μ (q ^ (j + 1)) * Bavg H (q ^ (j + 1)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjK := Finset.mem_range.mp hj
              have hwl : atomW μ q / ((q ^ j : ℕ) : ℝ) ≤ atomW μ (q ^ (j + 1)) := by
                have := atomW_mul_ge s μ hF (by omega : 1 ≤ q) (Nat.one_le_pow j q (by omega))
                  (fun p hp hdvd => hp.dvd_of_dvd_pow hdvd)
                rwa [show q * q ^ j = q ^ (j + 1) by rw [pow_succ']] at this
              have hqj2 : 2 ≤ q ^ (j + 1) := hS_ge2 _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
              have hqH : 2 * q ^ (j + 1) ≤ H := by
                dsimp [H]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
              have hBl : ((q ^ (j + 1) : ℕ) : ℝ) / 12 ≤ Bavg H (q ^ (j + 1)) := by
                have h1 := Bavg_self_ge_div_six hqj2
                have h2 := Bavg_ge_half_self hqj2 hqH
                linarith
              calc (q : ℝ) * atomW μ q / 12
                  = (atomW μ q / ((q ^ j : ℕ) : ℝ)) * (((q ^ (j + 1) : ℕ) : ℝ) / 12) := by
                    push_cast [pow_succ]
                    have hqj0 : (q : ℝ) ^ j ≠ 0 := by positivity
                    field_simp
                _ ≤ atomW μ (q ^ (j + 1)) * Bavg H (q ^ (j + 1)) :=
                    mul_le_mul hwl hBl (by positivity) (atomW_nonneg _ _)
      have hbig : 4 * C ^ 2 < (K : ℝ) * ((q : ℝ) * atomW μ q / 12) := by
        have hpos : 0 < (q : ℝ) * atomW μ q := by positivity
        have := (div_lt_iff₀ hpos).mp hK
        linarith
      linarith

end Erdos67Proof

theorem OMA.solution : type_of% @Erdos67.erdos_67 := by
  intro f C hC
  exact Erdos67Proof.erdos_67_core f C hC
