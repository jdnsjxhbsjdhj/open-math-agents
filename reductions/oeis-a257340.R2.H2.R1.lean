import OMAReductions.R_oeis_a257340_R2

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156461
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b08a0a249e40b869bec05deb0e3e2ef84ad6c767/proofs/oeis-a257339.R1.H2.lean
-- Credit: @survexman for the reduction, @Cameron-Lyons for the spiral index
-- used to prove position injectivity below.

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/250902
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372764
-- Adapted from the eight-neighbor estimate. None of its declarations
-- are imported here.

open Finset OMA.S_oeis_a257340

namespace OMA.R_oeis_a257340_R2_H2_R1

/-- The remaining finite set of prime pairs. The cutoff is deliberately
coarse. The larger prime of any missing pair lies strictly below K. -/
def H1 : Prop :=
  let C := ⌈Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
  let K : ℕ := 2000 * (64 * (4*(1+64*C)+2000)^6)
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → q < K → ∃ i, p ∣ a i ∧ q ∣ a i

/-- A local closure property of three labels. The primes present in
at least two of the three must appear together in a single label.
No condition on other primes, multiplicities or the witness index. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ i j k, ∃ l, ∀ p : ℕ, p.Prime →
      ((p ∣ a i ∧ p ∣ a j) ∨ (p ∣ a j ∧ p ∣ a k) ∨ (p ∣ a k ∧ p ∣ a i)) → p ∣ a l

/-- Injection gives the same bound as counting all multiples in an interval. -/
lemma mult_count {s : Finset ℕ} {a : ℕ → ℕ} (inj : Function.Injective a) (X d : ℕ)
    (h : ∀ i ∈ s, 0 < a i ∧ a i ≤ X ∧ d ∣ a i) : s.card ≤ X / d := by
  rw [← Nat.card_multiples']
  exact card_le_card_of_injOn a (fun i hi => by
    obtain ⟨pos,le,dv⟩ := h i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pos.ne',dv⟩) inj.injOn

lemma cover_count {s : Finset ℕ} {ι : Type} (F : ι → Finset ℕ) (I : Finset ι)
    (h : ∀ n ∈ s, ∃ i ∈ I, n ∈ F i) : s.card ≤ ∑ i ∈ I, (F i).card :=
  (card_le_card (show s ⊆ I.biUnion F from fun n hn => mem_biUnion.mpr (h n hn))).trans
    card_biUnion_le

/-- At least a quarter of the numbers up to X are squarefree.
Use 1/4 for the first square and telescope the rest. -/
lemma many_squarefree (X : ℕ) :
    (X : ℝ) / 4 ≤ ((Icc 1 X).filter Squarefree).card := by
  classical
  let f := fun i : ℕ => if i = 0 then (3:ℝ)/4 else 1/((i:ℝ)+1)
  have diff (i : ℕ) : (1 : ℝ)/((i:ℝ)+2)^2 ≤ f i - f (i+1) := by
    by_cases zero : i = 0
    · subst i; norm_num [f]
    simp only [f,if_neg zero,if_neg (Nat.succ_ne_zero i),Nat.cast_add,Nat.cast_one]
    rw [show (i:ℝ)+1+1 = i+2 by ring]
    have hi : 0 ≤ (i:ℝ) := by positivity
    field_simp
    nlinarith
  let F := fun i : ℕ => (Icc 1 X).filter fun n => (i+2)*(i+2) ∣ n
  let B := (Icc 1 X).filter fun n => ¬Squarefree n
  have cover : B.card ≤ ∑ i ∈ range X, (F i).card := by
    apply cover_count
    intro n hn
    obtain ⟨loc,bad⟩ := mem_filter.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨p,hp,dvd⟩ := bad
    obtain ⟨pos,le⟩ := mem_Icc.mp loc
    have pn := Nat.le_of_dvd pos ((Nat.dvd_mul_right p p).trans dvd)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
    exact ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨loc,dvd⟩⟩
  have upper : (B.card : ℝ) ≤ X*((3:ℝ)/4) := by
    calc
      _ ≤ ∑ i ∈ range X, ((F i).card : ℝ) := by exact_mod_cast cover
      _ ≤ ∑ i ∈ range X, X*(f i - f (i+1)) := by
        refine sum_le_sum fun i _ => ?_
        have bd : (F i).card ≤ X/((i+2)*(i+2)) := by
          apply mult_count (a := id) Function.injective_id
          intro n hn
          obtain ⟨loc,dv⟩ := mem_filter.mp hn
          exact ⟨(mem_Icc.mp loc).1,(mem_Icc.mp loc).2,dv⟩
        calc
          _ ≤ ((X/((i+2)*(i+2)) : ℕ) : ℝ) := by exact_mod_cast bd
          _ ≤ (X:ℝ) / (↑((i+2)*(i+2) : ℕ) : ℝ) := Nat.cast_div_le
          _ = X*(1/((i:ℝ)+2)^2) := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (diff i) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,sum_range_sub']
        have fx : 0 ≤ f X := by unfold f; split <;> positivity
        exact mul_le_mul_of_nonneg_left (by rw [show f 0 = 3/4 by norm_num [f]]; linarith)
          (by positivity)
  have tot : ((Icc 1 X).filter Squarefree).card + B.card = X := by
    unfold B
    rw [card_filter_add_card_filter_not,Nat.card_Icc];omega
  have r : (((Icc 1 X).filter Squarefree).card : ℝ) + B.card = X := by exact_mod_cast tot
  linarith

/-- Average a finite Euler product by expanding over subsets of prime
divisors. Each subset contributes only on multiples of its product. -/
lemma product_average {s : Finset ℕ} {a : ℕ → ℕ} (inj : Function.Injective a) (X : ℕ)
    (h : ∀ i ∈ s, 0 < a i ∧ a i ≤ X) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∑ i ∈ s, ∏ p ∈ (a i).primeFactors, (1 + w p) ≤
      (X:ℝ) * ∏ p ∈ Nat.primesLE X, (1 + w p / p) := by
  classical
  let P := (Nat.primesLE X).powerset
  let D := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ∏ p ∈ t, w p
  have nonneg (t : Finset ℕ) : 0 ≤ W t := prod_nonneg (fun p _ => hw p)
  have local_sum (i : ℕ) (hi : i ∈ s) :
      ∏ p ∈ (a i).primeFactors, (1 + w p) ≤
      ∑ t ∈ P, if D t ∣ a i then W t else 0 := by
    have sub : (a i).primeFactors ⊆ Nat.primesLE X := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (h i hi).1
        (Nat.dvd_of_mem_primeFactors hp)).trans (h i hi).2,Nat.prime_of_mem_primeFactors hp⟩
    rw [prod_one_add]
    calc
      _ = ∑ t ∈ (a i).primeFactors.powerset, if D t ∣ a i then W t else 0 := by
        apply sum_congr rfl
        intro t ht
        have d : D t ∣ a i := (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht)).trans
          (Nat.prod_primeFactors_dvd _)
        rw [if_pos d]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr sub) ?_
        intro t _ _
        split <;> [exact nonneg _; exact le_rfl]
  calc
    _ ≤ ∑ i ∈ s, ∑ t ∈ P, if D t ∣ a i then W t else 0 := sum_le_sum local_sum
    _ = ∑ t ∈ P, ∑ i ∈ s, if D t ∣ a i then W t else 0 := sum_comm
    _ ≤ ∑ t ∈ P, (X:ℝ) * ∏ p ∈ t, (w p / p) := by
      refine sum_le_sum fun t _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,prod_div_distrib]
      have b := mult_count (s := s.filter fun i => D t ∣ a i) inj X (D t) (by
        intro i hi
        obtain ⟨loc,d⟩ := mem_filter.mp hi
        exact ⟨(h i loc).1,(h i loc).2,d⟩)
      have cnt : (((s.filter fun i => D t ∣ a i).card) : ℝ) ≤ (X:ℝ)/(D t : ℝ) :=
        (Nat.cast_le.mpr b).trans Nat.cast_div_le
      rw [← Nat.cast_prod,← mul_div_assoc,← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right cnt (nonneg t)
    _ = _ := by rw [← mul_sum,prod_one_add]

lemma binomial_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1+x)^k ≤ 1 + 3^k*x := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have b := one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := k)
    have bx := mul_le_mul_of_nonneg_right b hx
    have sq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx1 hx)
      (show (0:ℝ) ≤ 3^k by positivity)
    exact (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+x)).trans (by nlinarith)

/-- All fixed moments of the weight have a linear summatory bound.
The Euler factors cost O(p^(-3/2)), so even the sum over integers converges. -/
theorem moments (k C : ℕ)
    (hC : Real.exp (3^k * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2)) ≤ C) :
    ∀ (a : ℕ → ℕ) (_ : Function.Injective a) (s : Finset ℕ) (X : ℕ),
      (∀ i ∈ s, 0 < a i ∧ a i ≤ X) →
      ∑ i ∈ s, (∏ p ∈ (a i).primeFactors, (1 + (Real.sqrt p)⁻¹))^k ≤ (X:ℝ)*C := by
  let g := fun n : ℕ => (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2)
  have conv : Summable g := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  intro a inj s X h
  let w := fun p : ℕ => (3:ℝ)^k * (Real.sqrt p)⁻¹
  have nn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  calc
    _ ≤ ∑ i ∈ s, ∏ p ∈ (a i).primeFactors, (1 + w p) := by
      refine sum_le_sum fun i _ => ?_
      rw [← prod_pow]
      refine prod_le_prod (fun p _ => by positivity) ?_
      intro p hp
      have bp : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have sp : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt bp
      exact binomial_bound _ (by positivity) (inv_le_one_of_one_le₀ sp) _
    _ ≤ _ := (product_average inj X h w nn).trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ hC
      have small : ∑ p ∈ Nat.primesLE X, w p / p ≤ 3^k * ∑' n, g n := by
        calc
          _ = 3^k * ∑ p ∈ Nat.primesLE X, g p := by
            rw [mul_sum]
            refine sum_congr rfl (fun p hp => ?_)
            have pos : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
            unfold w g
            rw [Real.sqrt_eq_rpow,show (3:ℝ)/2 = 1/2+1 by norm_num,
              Real.rpow_add pos,Real.rpow_one]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (conv.sum_le_tsum _ (fun _ _ => by unfold g; positivity)) (by positivity)
      refine le_trans ?_ (Real.exp_le_exp.mpr small)
      rw [Real.exp_sum]
      refine prod_le_prod (fun p _ => add_nonneg zero_le_one
        (div_nonneg (nn p) (by positivity))) fun p _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _)

/-- Pull out exactly the prime factors that meet S. For a squarefree
number, the complementary divisor avoids S. -/
lemma split_trial {m : ℕ} (hm : Squarefree m) (S : Finset ℕ) :
    ∃ t ∈ S.powerset, (∏ p ∈ t, p) ∣ m ∧
      Disjoint (m / ∏ p ∈ t, p).primeFactors S := by
  let t := m.primeFactors ∩ S
  have sub : t ⊆ m.primeFactors := inter_subset_left
  have eq : (∏ p ∈ m.primeFactors \ t, p) * ∏ p ∈ t, p = m :=
    (prod_sdiff sub).trans (Nat.prod_primeFactors_of_squarefree hm)
  have pd : 0 < ∏ p ∈ t, p := prod_pos (fun p hp =>
    (Nat.prime_of_mem_primeFactors (sub hp)).pos)
  refine ⟨t,mem_powerset.mpr inter_subset_right,⟨_,(mul_comm _ _).trans eq |>.symm⟩,?_⟩
  have div : m / (∏ p ∈ t, p) = ∏ p ∈ m.primeFactors \ t, p := by
    exact Nat.div_eq_of_eq_mul_left pd eq.symm
  rw [div,Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)]
  exact disjoint_left.mpr fun p h g => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,g⟩)

lemma group_bound (X : ℕ) (A : Finset ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, 0 < p) :
    (((Icc 1 X).filter fun m => (∏ p ∈ t, p) ∣ m ∧ m / (∏ p ∈ t, p) ∈ A).card : ℝ)
      ≤ Real.sqrt ((X:ℝ)*A.card) * ∏ p ∈ t, (Real.sqrt p)⁻¹ := by
  let d := ∏ p ∈ t, p
  let B := (Icc 1 X).filter fun m => d ∣ m ∧ m / d ∈ A
  have small : B.card ≤ A.card := by
    apply card_le_card_of_injOn (fun m => m/d) (fun m hm => (mem_filter.mp hm).2.2)
    intro u hu v hv h
    change u/d = v/d at h
    exact (Nat.div_mul_cancel (mem_filter.mp hu).2.1).symm.trans
      ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hv).2.1))
  have few : B.card ≤ X/d := mult_count (a := id) Function.injective_id X d (by
    intro m hm
    obtain ⟨loc,dv,_⟩ := mem_filter.mp hm
    exact ⟨(mem_Icc.mp loc).1,(mem_Icc.mp loc).2,dv⟩)
  have pos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from prod_pos ht)
  have count : (B.card:ℝ) * d ≤ X := by
    exact_mod_cast (Nat.mul_le_mul_right d few).trans (Nat.div_mul_le_self X d)
  rw [prod_inv_distrib,← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p),← Nat.cast_prod]
  change (B.card:ℝ) ≤ Real.sqrt ((X:ℝ)*A.card) * (Real.sqrt d)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr pos),
    Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt pos.le]
  have c : (B.card:ℝ) ≤ A.card := by exact_mod_cast small
  calc
    _ = ((B.card:ℝ)*d)*B.card := by ring
    _ ≤ _ := mul_le_mul count c (by positivity) (by positivity)

/-- In a pool up to Y, if the only labels avoiding the forbidden primes
are in A, then Y is controlled by the cardinality of A and an Euler product. -/
lemma pool_bound (Y : ℕ) (A S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p)
    (used : ∀ x : ℕ, 0 < x → x ≤ Y → Disjoint x.primeFactors S → x ∈ A) :
    (Y:ℝ) / 4 ≤ Real.sqrt ((Y:ℝ)*A.card) * ∏ p ∈ S, (1 + (Real.sqrt p)⁻¹) := by
  let d := fun t : Finset ℕ => ∏ p ∈ t, p
  let F := fun t : Finset ℕ => (Icc 1 Y).filter fun m => d t ∣ m ∧ m / d t ∈ A
  have cover : ((Icc 1 Y).filter Squarefree).card ≤ ∑ t ∈ S.powerset, (F t).card := by
    apply cover_count
    intro m h
    obtain ⟨loc,hm⟩ := mem_filter.mp h
    obtain ⟨t,ht,dv,out⟩ := split_trial hm S
    obtain ⟨pos,le⟩ := mem_Icc.mp loc
    refine ⟨t,ht,mem_filter.mpr ⟨loc,dv,used _ ?_ ((Nat.div_le_self _ _).trans le) out⟩⟩
    exact Nat.div_pos (Nat.le_of_dvd pos dv) (prod_pos fun p hp => hS p (mem_powerset.mp ht hp))
  rw [prod_one_add,mul_sum]
  exact (many_squarefree Y).trans ((show (((Icc 1 Y).filter Squarefree).card : ℝ) ≤
    ∑ t ∈ S.powerset, ((F t).card : ℝ) by exact_mod_cast cover).trans
      (sum_le_sum (fun t ht => group_bound Y A t (fun p hp => hS p (mem_powerset.mp ht hp)))))

/-- Recover the index from the coordinates. This calculation is from
@Cameron-Lyons's merged prime-power proof, with its index made local. -/
lemma pos_inj : Function.Injective position := by
  let idxZ (x y : ℤ) : ℤ :=
    let r : ℤ := max |x| |y|
    if r = 0 then 0
    else if x = r ∧ y < r then (2 * r - 1) ^ 2 + (r - 1 - y)
    else if y = -r ∧ x < r then (2 * r - 1) ^ 2 + 2 * r - 1 + (r - x)
    else if x = -r ∧ -r < y then (2 * r - 1) ^ 2 + 4 * r - 1 + (y + r)
    else (2 * r - 1) ^ 2 + 6 * r - 1 + (x + r)

  have idxZ_next (x y : ℤ) :
      idxZ (nextPosition x y).1 (nextPosition x y).2 = idxZ x y + 1 := by
    unfold nextPosition idxZ
    by_cases h1 : 0 < x ∧ -x < y ∧ y < x
    · rw [if_pos h1]
      have hr1 : max |x| |y| = x := by
        rw [abs_of_pos h1.1, max_eq_left]
        rw [abs_le]
        omega
      have hr2 : max |x| |y - 1| = x := by
        rw [abs_of_pos h1.1, max_eq_left]
        rw [abs_le]
        omega
      dsimp only
      rw [hr1, hr2]
      split_ifs <;> omega
    · rw [if_neg h1]
      by_cases h2 : y < 0 ∧ y < x ∧ x ≤ -y
      · rw [if_pos h2]
        have hr1 : max |x| |y| = -y := by
          rw [abs_of_neg h2.1, max_eq_right]
          rw [abs_le]
          omega
        have hr2 : max |x - 1| |y| = -y := by
          rw [abs_of_neg h2.1, max_eq_right]
          rw [abs_le]
          omega
        dsimp only
        rw [hr1, hr2]
        split_ifs <;> omega
      · rw [if_neg h2]
        by_cases h3 : x < 0 ∧ x ≤ y ∧ y < -x
        · rw [if_pos h3]
          have hr1 : max |x| |y| = -x := by
            rw [abs_of_neg h3.1, max_eq_left]
            rw [abs_le]
            omega
          have hr2 : max |x| |y + 1| = -x := by
            rw [abs_of_neg h3.1, max_eq_left]
            rw [abs_le]
            omega
          dsimp only
          rw [hr1, hr2]
          split_ifs <;> omega
        · rw [if_neg h3]
          by_cases h0 : x = 0 ∧ y = 0
          · rcases h0 with ⟨rfl, rfl⟩
            norm_num
          · have hypos : 0 < y := by
              by_contra hy
              push Not at hy
              by_cases hx0 : 0 < x
              · by_cases hxy : y = -x
                · exact h2 ⟨by omega, by omega, by omega⟩
                · by_cases hlt : -x < y
                  · exact h1 ⟨hx0, hlt, by omega⟩
                  · exact h2 ⟨by omega, by omega, by omega⟩
              · by_cases hxneg : x < 0
                · by_cases hxy : x ≤ y
                  · exact h3 ⟨hxneg, hxy, by omega⟩
                  · exact h2 ⟨by omega, by omega, by omega⟩
                · have hx0' : x = 0 := by omega
                  have hyneg : y < 0 := by omega
                  exact h2 ⟨hyneg, by omega, by omega⟩
            have hxy_le : -y ≤ x ∧ x ≤ y := by
              constructor
              · by_contra hlt
                exact h3 ⟨by omega, by omega, by omega⟩
              · by_contra hgt
                exact h1 ⟨by omega, by omega, by omega⟩
            have hr1 : max |x| |y| = y := by
              rw [abs_of_pos hypos, max_eq_right]
              rw [abs_le]
              omega
            by_cases hcorner : x = y
            · subst hcorner
              have hr2 : max |x + 1| |x| = x + 1 := by
                rw [abs_of_pos (by omega : 0 < x + 1), abs_of_pos hypos, max_eq_left (by omega)]
              dsimp only
              rw [hr1, hr2]
              split_ifs <;> first | (exfalso; omega) | nlinarith
            · have hr2 : max |x + 1| |y| = y := by
                rw [abs_of_pos hypos, max_eq_right]
                rw [abs_le]
                omega
              dsimp only
              rw [hr1, hr2]
              split_ifs <;> omega

  have idxZ_position (n : ℕ) :
      idxZ (position n).1 (position n).2 = (n : ℤ) := by
    induction n with
    | zero =>
      simp [position, idxZ]
    | succ n ih =>
      change idxZ (nextPosition (position n).1 (position n).2).1
        (nextPosition (position n).1 (position n).2).2 = (n + 1 : ℕ)
      rw [idxZ_next, ih]
      push_cast
      ring
  intro i j eq
  have e := idxZ_position i
  rw [eq,idxZ_position j] at e
  exact_mod_cast e.symm

open scoped Classical

lemma adj_symm {u v : ℤ × ℤ} (h : Adjacent u v) : Adjacent v u := by
  unfold Adjacent at *
  omega

lemma consecutive (i : ℕ) : Adjacent (position i) (position (i+1)) := by
  change Adjacent (position i) (nextPosition (position i).1 (position i).2)
  unfold nextPosition
  split_ifs <;> simp only [Adjacent] <;> omega

lemma degree (i : ℕ) (s : Finset ℕ)
    (h : ∀ j ∈ s, Adjacent (position j) (position i)) : s.card ≤ 4 := by
  let x := (position i).1
  let y := (position i).2
  let sites : Finset (ℤ × ℤ) := {(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
  have size : sites.card ≤ 4 := by
    unfold sites
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  apply le_trans _ size
  apply card_le_card_of_injOn position _ pos_inj.injOn
  intro j hj
  change position j ∈ sites
  have a := h j hj
  unfold Adjacent at a
  simp only [sites,x,y,mem_insert,mem_singleton,Prod.ext_iff]
  omega

lemma indegree (i : ℕ) (s : Finset ℕ)
    (h : ∀ j ∈ s, j < i ∧ Adjacent (position j) (position i)) : s.card ≤ 3 := by
  have out : i+1 ∉ s := fun hi => by have := (h _ hi).1; omega
  have total := degree i (insert (i+1) s) (by
    intro j hj
    rcases mem_insert.mp hj with rfl|hs
    · exact adj_symm (consecutive i)
    · exact (h j hs).2)
  rw [card_insert_of_notMem out] at total
  omega

lemma outdegree {i : ℕ} (pos : 0 < i) (s : Finset ℕ)
    (h : ∀ j ∈ s, i < j ∧ Adjacent (position i) (position j)) : s.card ≤ 3 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' pos
  have out : u ∉ s := fun hu => by have := (h _ hu).1; omega
  have total := degree (u+1) (insert u s) (by
    intro j hj
    rcases mem_insert.mp hj with rfl|hs
    · exact consecutive _
    · exact adj_symm (h j hs).2)
  rw [card_insert_of_notMem out] at total
  omega

lemma blocks (s t : Finset ℕ)
    (h : ∀ i ∈ s, ∃ j ∈ t, 0 < j ∧ j < i ∧ Adjacent (position j) (position i)) :
    s.card ≤ 3*t.card := by
  let F := fun j => s.filter fun i => 0 < j ∧ j < i ∧ Adjacent (position j) (position i)
  calc
    _ ≤ ∑ j ∈ t, (F j).card := by
      apply cover_count
      intro i hi
      obtain ⟨j,hj,info⟩ := h i hi
      exact ⟨j,hj,mem_filter.mpr ⟨hi,info⟩⟩
    _ ≤ ∑ _j ∈ t, 3 := by
      refine sum_le_sum (fun j _ => ?_)
      by_cases hj : 0 < j
      · exact outdegree hj (F j) (fun _ hi => (mem_filter.mp hi).2.2)
      · simp [F,hj]
    _ = _ := by simp [mul_comm]

lemma touches (s t : Finset ℕ)
    (h : ∀ i ∈ s, ∃ j ∈ t, Adjacent (position j) (position i)) :
    s.card ≤ 4*t.card := by
  let F := fun j => s.filter fun i => Adjacent (position i) (position j)
  calc
    _ ≤ ∑ j ∈ t, (F j).card := by
      apply cover_count
      intro i hi
      obtain ⟨j,hj,adj⟩ := h i hi
      exact ⟨j,hj,mem_filter.mpr ⟨hi,adj_symm adj⟩⟩
    _ ≤ ∑ _j ∈ t, 4 := sum_le_sum (fun j _ => degree j (F j)
      (fun _ hi => (mem_filter.mp hi).2))
    _ = _ := by simp [mul_comm]

lemma union_weight (s : Finset ℕ) (f : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p, 1 ≤ w p) :
    ∏ p ∈ s.biUnion f, w p ≤ ∏ j ∈ s, ∏ p ∈ f j, w p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [biUnion_insert,prod_insert hj]
    have nn (u : Finset ℕ) : 1 ≤ ∏ p ∈ u, w p := one_le_prod (fun p _ => hw p)
    calc
      _ ≤ (∏ p ∈ f j ∪ s.biUnion f, w p) * ∏ p ∈ f j ∩ s.biUnion f, w p :=
        le_mul_of_one_le_right (zero_le_one.trans (nn _)) (nn _)
      _ = (∏ p ∈ f j, w p) * ∏ p ∈ s.biUnion f, w p := prod_union_inter
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (zero_le_one.trans (nn _))

section Spiral

variable {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))

include a0 greedy in
lemma positive (n : ℕ) : 0 < a n := by
  cases n with
  | zero => omega
  | succ n => exact (greedy _ (by omega : 0 < n+1)).1.1

/- A large label at a cell clear for m requires an earlier neighbor
with a large weight, relative to the number L of available earlier
multiples. Trial x now tests the placement of m*x. -/
include a0 greedy in
lemma heavy_multiple {n L t m : ℕ} (npos : 0 < n) (hL : 0 < L) (ht : 1 ≤ t)
    (hm : 0 < m) (clear : ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime m (a j))
    (few : ((range n).filter fun i => m ∣ a i).card ≤ L) (large : m*(64*t^6*L) < a n) :
    ∃ j < n, Adjacent (position j) (position n) ∧
      (t:ℝ) < ∏ p ∈ (a j).primeFactors, (1 + (Real.sqrt p)⁻¹) := by
  let Y := 64*t^6*L
  have y1 : 1 ≤ Y := by unfold Y; exact Nat.succ_le_of_lt (by positivity)
  let J := (range n).filter fun j => Adjacent (position j) (position n)
  let S := J.biUnion fun j => (a j).primeFactors
  let A := ((range n).filter fun i => m ∣ a i).image fun i => a i / m
  have hS (p : ℕ) (hp : p ∈ S) : 0 < p := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact (Nat.prime_of_mem_primeFactors hj).pos
  have used (x : ℕ) (hx : 0 < x) (xY : x ≤ Y) (out : Disjoint x.primeFactors S) :
      x ∈ A := by
    by_contra missing
    have ok : Eligible a n (m*x) := by
      refine ⟨Nat.mul_pos hm hx,?_,?_⟩
      · intro j hj eq
        apply missing
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,
          by rw [eq];exact Nat.dvd_mul_right _ _⟩,by rw [eq,Nat.mul_div_cancel_left _ hm]⟩
      intro j hj adj
      apply (clear j hj adj).mul_left
      apply (Nat.disjoint_primeFactors hx.ne' (positive a0 greedy j).ne').mp
      exact disjoint_left.mpr fun p px pj => disjoint_left.mp out px
        (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,adj⟩,pj⟩)
    exact large.not_ge (((greedy n npos).2 ok).trans (Nat.mul_le_mul_left m xY))
  have pool := pool_bound Y A S hS used
  by_contra! small
  have size : J.card ≤ 3 := indegree n J fun _ hj =>
    ⟨mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  have t1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have cost : ∏ p ∈ S, (1 + (Real.sqrt p)⁻¹) ≤ (t:ℝ)^3 := by
    refine (union_weight J (fun j => (a j).primeFactors)
      (fun p => 1+(Real.sqrt p)⁻¹) (fun p => le_add_of_nonneg_right (by positivity))).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ t1 size)
    rw [← prod_const]
    apply prod_le_prod
    · exact fun j hj => prod_nonneg (fun _ _ => by positivity)
    · intro j hj
      obtain ⟨lt,adj⟩ := mem_filter.mp hj
      exact small j (mem_range.mp lt) adj
  have aN : (A.card:ℝ) ≤ L := by
    exact_mod_cast (show A.card ≤ L from card_image_le.trans few)
  have bd := pool.trans (mul_le_mul (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left aN (by positivity : 0 ≤ (Y:ℝ)))) cost
    (prod_nonneg fun _ _ => by positivity) (by positivity))
  have sq := pow_le_pow_left₀ (by positivity) bd 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at sq
  have yy : (Y:ℝ) = 64*(t:ℝ)^6*L := by unfold Y; push_cast; try rfl
  have ypos : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y from y1)
  rw [show (Y:ℝ)*L*((t:ℝ)^3)^2 = (Y:ℝ)^2/64 by rw [yy];ring] at sq
  nlinarith

include a0 greedy in
lemma heavy_neighbor {n N t : ℕ} (hn : n < N) (ht : 1 ≤ t)
    (large : 64*t^6*N < a n) :
    ∃ j < n, Adjacent (position j) (position n) ∧
      (t:ℝ) < ∏ p ∈ (a j).primeFactors, (1 + (Real.sqrt p)⁻¹) := by
  have Npos : 0 < N := by omega
  have npos : 0 < n := by
    by_contra! z
    have e : n = 0 := by omega
    have : 0 < 64*t^6*N := by positivity
    rw [e,a0] at large
    omega
  apply heavy_multiple a0 greedy npos Npos ht (m := 1) (by decide)
  · exact fun _ _ _ => Nat.coprime_one_left _
  · exact (card_filter_le _ _).trans ((card_range n).le.trans hn.le)
  · simpa only [one_mul] using large

end Spiral

/-- A uniform tail bound. Beyond a fixed threshold in t, at most N/t
of the first N labels exceed 64 t^6 N, and at most 2N/t have
weight greater than t. No surjectivity is assumed. -/
theorem tails (C : ℕ)
    (hC : Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2)) ≤ C) :
    ∀ a : ℕ → ℕ, a 0 = 1 →
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
      ∀ N t : ℕ, 4*(1+64*C) ≤ t →
        t * ((range N).filter fun i => 64*t^6*N < a i).card ≤ N ∧
        t * ((range N).filter fun i => (t:ℝ) <
          ∏ p ∈ (a i).primeFactors, (1 + (Real.sqrt p)⁻¹)).card ≤ 2*N := by
  have moment := moments 14 C hC
  intro a a0 greedy N
  let W := fun i => ∏ p ∈ (a i).primeFactors, (1 + (Real.sqrt p)⁻¹)
  let B := fun t : ℕ => (range N).filter fun i => 64*t^6*N < a i
  let M := (range N).sup a
  have estimate (t : ℕ) (tp : 0 < t) :
      let X := 64*(t^2)^6*N
      let H := (range N).filter fun i => a i ≤ X ∧ (t:ℝ) < W i
      t^2*H.card ≤ 64*C*N := by
    intro X H
    have upper : ∑ i ∈ H, (W i)^14 ≤ (X:ℝ)*C :=
      moment a (OMA.R_oeis_a257340_R2.greedy_injective a greedy) H X
        (fun i hi => ⟨positive a0 greedy i,(mem_filter.mp hi).2.1⟩)
    have lower : (t:ℝ)^14 * H.card ≤ ∑ i ∈ H, W i ^ 14 := by
      rw [mul_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity)
        (mem_filter.mp hi).2.2.le _
    have nat : t^14 * H.card ≤ X*C := by exact_mod_cast lower.trans upper
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^12 by positivity)
    calc
      _ = t^14 * H.card := by ring
      _ ≤ X*C := nat
      _ = _ := by unfold X;ring
  have step (t : ℕ) (ht : 4*(1+64*C) ≤ t) (higher : t^2 * (B (t^2)).card ≤ N) :
      t * (B t).card ≤ N := by
    have tp : 0 < t := by omega
    let X := 64*(t^2)^6*N
    let H := (range N).filter fun i => a i ≤ X ∧ (t:ℝ) < W i
    have est : t^2 * H.card ≤ 64 * C * N := estimate t tp
    have covered : (B t).card ≤ 4 * (H ∪ B (t^2)).card := by
      apply touches
      intro i hi
      obtain ⟨ii,large⟩ := mem_filter.mp hi
      obtain ⟨j,ji,adj,hj⟩ := heavy_neighbor a0 greedy (mem_range.mp ii) tp large
      have jN := mem_range.mpr (ji.trans (mem_range.mp ii))
      refine ⟨j,mem_union.mpr ?_,adj⟩
      rcases le_or_gt (a j) X with le|lt
      · exact Or.inl (mem_filter.mpr ⟨jN,le,hj⟩)
      · exact Or.inr (mem_filter.mpr ⟨jN,lt⟩)
    apply Nat.le_of_mul_le_mul_left _ tp
    calc
      _ ≤ t * (t * (4 * (H.card + (B (t^2)).card))) := by
        gcongr
        exact covered.trans (Nat.mul_le_mul_left _ (card_union_le _ _))
      _ = 4 * (t^2*H.card + t^2*(B (t^2)).card) := by ring
      _ ≤ 4 * (64*C*N + N) := Nat.mul_le_mul_left 4 (Nat.add_le_add est higher)
      _ = 4*(1+64*C)*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right N ht
  have descend (k t : ℕ) (lo : 4*(1+64*C) ≤ t) (bound : M < t+k) :
      t * (B t).card ≤ N := by
    induction k generalizing t with
    | zero =>
      have emp : B t = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨loc,big⟩ := mem_filter.mp hi
        have ai : a i ≤ M := le_sup (f := a) loc
        have pos : 1 ≤ N := by have := mem_range.mp loc;omega
        have b : t ≤ 64*t^6*N :=
          (Nat.le_self_pow (by decide : 6 ≠ 0) t).trans
            ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans (Nat.le_mul_of_pos_right _ pos))
        omega
      simp [emp]
    | succ k ih =>
      have high : t+1 ≤ t^2 := by nlinarith [show 2 ≤ t by omega]
      exact step t lo (ih (t^2) (by omega) (by omega))
  intro t ht
  have bound := descend (M+1) t ht (by omega)
  refine ⟨bound,?_⟩
  let H := (range N).filter fun i => a i ≤ 64*(t^2)^6*N ∧ (t:ℝ) < W i
  let A := (range N).filter fun i => (t:ℝ) < W i
  have cover : A.card ≤ H.card + (B t).card := by
    refine le_trans (card_le_card ?_) (card_union_le H (B t))
    intro i hi
    obtain ⟨loc,heavy⟩ := mem_filter.mp hi
    rcases le_or_gt (a i) (64*t^6*N) with le|gt
    · have lt : t ≤ t^2 := Nat.le_self_pow (by decide) _
      exact mem_union_left _ (mem_filter.mpr ⟨loc,le.trans (by gcongr),heavy⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨loc,gt⟩)
  have tp : 0 < t := by omega
  have hc : t*H.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ tp
    rw [← mul_assoc,← sq]
    exact (estimate t tp).trans (Nat.mul_le_mul_right _ (by omega : 64*C ≤ t))
  change t*A.card ≤ 2*N
  have cnt := Nat.mul_le_mul_left t cover
  rw [mul_add] at cnt
  omega

lemma sparse_count {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {C N : ℕ} (tail : 2000 * ((range N).filter fun i => C*N < a i).card ≤ N)
    (D : Finset ℕ) (small : (2000:ℝ)*C*(∑ q ∈ D, (q:ℝ)⁻¹) ≤ 1) :
    1000 * ((range N).filter fun i => ∃ q ∈ D, q ∣ a i).card ≤ N := by
  let G := (range N).filter fun i => ∃ q ∈ D, q ∣ a i
  let B := (range N).filter fun i => C*N < a i
  let F := fun q : ℕ => (range N).filter fun i => a i ≤ C*N ∧ q ∣ a i
  have cover : (G \ B).card ≤ ∑ q ∈ D, (F q).card := by
    apply cover_count
    intro i hi
    obtain ⟨inG,low⟩ := mem_sdiff.mp hi
    obtain ⟨loc,q,hq,d⟩ := mem_filter.mp inG
    exact ⟨q,hq,mem_filter.mpr ⟨loc,le_of_not_gt (fun lt => low (mem_filter.mpr ⟨loc,lt⟩)),d⟩⟩
  have total : ((G \ B).card:ℝ) ≤ (C:ℝ)*N*∑ q ∈ D, (q:ℝ)⁻¹ := by
    rw [mul_sum]
    refine le_trans (b := ∑ q ∈ D, ((F q).card:ℝ)) (by exact_mod_cast cover) ?_
    refine sum_le_sum (fun q _ => ?_)
    have bd := mult_count (s := F q) (OMA.R_oeis_a257340_R2.greedy_injective a greedy) (C*N) q
      (fun i hi => ⟨positive a0 greedy i,(mem_filter.mp hi).2⟩)
    rw [← div_eq_mul_inv,← Nat.cast_mul]
    exact (Nat.cast_le.mpr bd).trans Nat.cast_div_le
  have lim : (2000:ℝ)*(G \ B).card ≤ N := by
    nlinarith only [total,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) N)]
  have lim' : 2000*(G \ B).card ≤ N := by exact_mod_cast lim
  have sub := card_le_card (show G ⊆ G \ B ∪ B by
    intro i hi
    by_cases bi : i ∈ B
    · exact mem_union_right _ bi
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,bi⟩))
  have cnt := sub.trans (card_union_le _ _)
  change 2000 * B.card ≤ N at tail
  change 1000 * G.card ≤ N
  omega

/-- Write F for the unblocked positions, P for labels divisible by p,
and D for labels hit by the other prime factors of m. Each position
outside F has an earlier neighbor in P or D. A position in P but
outside F must have an earlier neighbor in D. -/
lemma balance {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {m : ℕ} (hm : 0 < m) (p : ℕ) (hp : p.Prime) (N : ℕ) :
    let F := (range N).filter fun i => ∀ j < i,
      Adjacent (position j) (position i) → Nat.Coprime m (a j)
    let D := (range N).filter fun i => ∃ q ∈ m.primeFactors.erase p, q ∣ a i
    N ≤ F.card + 3*(F.filter fun i => p ∣ a i).card + 12*D.card := by
  intro F D
  let P := (range N).filter fun i => p ∣ a i
  have obstruction (i : ℕ) (loc : i ∈ range N) (bad : i ∉ F) :
      ∃ j : ℕ, 0 < j ∧ j < i ∧ Adjacent (position j) (position i) ∧
        (j ∈ D ∨ (j ∈ P ∧ ¬p ∣ a i)) := by
    simp only [F,mem_filter,loc,true_and] at bad
    push Not at bad
    obtain ⟨j,lt,adj,nc⟩ := bad
    obtain ⟨q,hq,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    have nz : 0 < j := by
      by_contra! z
      have : j = 0 := by omega
      rw [this,a0] at e
      exact hq.not_dvd_one e
    have jN := mem_range.mpr (lt.trans (mem_range.mp loc))
    refine ⟨j,nz,lt,adj,?_⟩
    by_cases eq : q = p
    · subst q
      exact Or.inr ⟨mem_filter.mpr ⟨jN,e⟩,fun hit =>
        Nat.not_coprime_of_dvd_of_dvd hp.one_lt hit e
          ((greedy i (by omega)).1.2.2 j lt adj)⟩
    exact Or.inl (mem_filter.mpr ⟨jN,q,mem_erase.mpr ⟨eq,hq.mem_primeFactors d hm.ne'⟩,e⟩)
  have all : (range N \ F).card ≤ 3*(D ∪ P).card := by
    apply blocks
    intro i hi
    obtain ⟨loc,bad⟩ := mem_sdiff.mp hi
    obtain ⟨j,pos,lt,adj,hit⟩ := obstruction i loc bad
    exact ⟨j,mem_union.mpr (hit.imp_right And.left),pos,lt,adj⟩
  have rest : (P \ F).card ≤ 3*D.card := by
    apply blocks
    intro i hi
    obtain ⟨inP,bad⟩ := mem_sdiff.mp hi
    obtain ⟨loc,di⟩ := mem_filter.mp inP
    obtain ⟨j,pos,lt,adj,hit⟩ := obstruction i loc bad
    exact ⟨j,hit.resolve_right (fun h => h.2 di),pos,lt,adj⟩
  have nc := card_sdiff_add_card_eq_card (show F ⊆ range N from filter_subset _ _)
  rw [card_range] at nc
  have pc : P.card ≤ (P \ F).card + (F.filter fun i => p ∣ a i).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i hi
    by_cases free : i ∈ F
    · exact mem_union_right _ (mem_filter.mpr ⟨free,(mem_filter.mp hi).2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,free⟩)
  have u := card_union_le D P
  omega

/-- For every prefix a fixed positive fraction of the cells have
no earlier neighbor in conflict with m. Moreover m must already be
placed within the first 3m cells. Both statements allow one exceptional
prime and unrestricted exponents. -/
theorem abundance {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let K : ℕ := 2000 * (64 * (4*(1+64*C)+2000)^6)
    ∀ m p : ℕ, 0 < m → p.Prime →
      (K:ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 →
      (∀ N : ℕ, N ≤ 5 * ((range N).filter fun i => ∀ j < i,
        Adjacent (position j) (position i) → Nat.Coprime m (a j)).card) ∧
      ∃ i < 3*m, a i = m := by
  intro C K m p hm hp small
  let t := 4*(1+64*C)+2000
  let R := 64*t^6
  let F := fun N => (range N).filter fun i => ∀ j < i,
    Adjacent (position j) (position i) → Nat.Coprime m (a j)
  have b (N : ℕ) :
      988*N ≤ 1000*(F N).card + 3000*((F N).filter fun i => p ∣ a i).card := by
    have late : 2000 * ((range N).filter fun i => R*N < a i).card ≤ N :=
      (Nat.mul_le_mul_right _ (show 2000 ≤ t by unfold t;omega)).trans
        (tails C (Nat.le_ceil _) a a0 greedy N t (by unfold t;omega)).1
    have lim := sparse_count a0 greedy late (m.primeFactors.erase p) (by
      change ((2000*R:ℕ):ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 at small
      push_cast at small
      exact small)
    have cnt := balance a0 greedy hm p hp N
    dsimp only at cnt
    dsimp only [F]
    omega
  constructor
  · intro N
    have le := card_filter_le (F N) (fun i => p ∣ a i)
    have n := b N
    change N ≤ 5*(F N).card
    omega
  · by_contra! miss
    have upper (i : ℕ) (hi : i ∈ F (3*m)) : a i ≤ m := by
      by_cases ip : 0 < i
      · obtain ⟨loc,fr⟩ := mem_filter.mp hi
        exact (greedy i ip).2 ⟨hm,fun j hj => miss j (hj.trans (mem_range.mp loc)),fr⟩
      have z : i = 0 := by omega
      rw [z,a0]
      exact hm
    have inj := OMA.R_oeis_a257340_R2.greedy_injective a greedy
    have count := mult_count (s := F (3*m)) inj m 1 (fun i hi =>
      ⟨positive a0 greedy i,upper i hi,one_dvd _⟩)
    rw [Nat.div_one] at count
    have pc := mult_count (s := (F (3*m)).filter fun i => p ∣ a i) inj m p (fun i hi =>
      ⟨positive a0 greedy i,upper i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    have bound := (Nat.mul_le_mul_left (m/p) hp.two_le).trans (Nat.div_mul_le_self m p)
    have cnt := b (3*m)
    omega

/-- Multiples even have positive lower density. In the same regime, each
prefix of length N ≥ 3m contains at least
N / (6*m*64*t^6) multiples. -/
theorem frequency {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let t := 4*(1+64*C)+2000
    let K : ℕ := 2000 * (64 * t^6)
    ∀ m p : ℕ, 0 < m → p.Prime →
      (K:ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 →
      ∀ N : ℕ, 3*m ≤ N →
        N ≤ 6 * (m * (64*t^6*((range N).filter fun i => m ∣ a i).card)) := by
  intro C t K m p hm hp small N len
  let L := ((range N).filter fun i => m ∣ a i).card
  let X := m*(64*t^6*L)
  let F := (range N).filter fun i => ∀ j < i,
    Adjacent (position j) (position i) → Nat.Coprime m (a j)
  let A := F.filter fun i => a i ≤ X
  let H := (range N).filter fun i => (t:ℝ) <
    ∏ p ∈ (a i).primeFactors, (1 + (Real.sqrt p)⁻¹)
  obtain ⟨many,i,early,eq⟩ := abundance a0 greedy m p hm hp small
  have hL : 0 < L :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (early.trans_le len),by rw [eq]⟩⟩
  have tp : 2000 ≤ t := by unfold t;omega
  have xp : 0 < X := by unfold X; positivity
  have cover : (F \ A).card ≤ 4*H.card := by
    apply touches
    intro n h
    obtain ⟨fr,out⟩ := mem_sdiff.mp h
    obtain ⟨loc,ok⟩ := mem_filter.mp fr
    have large : X < a n := lt_of_not_ge fun e => out (mem_filter.mpr ⟨fr,e⟩)
    have npos : 0 < n := by
      by_contra! z
      have e : n = 0 := by omega
      rw [e,a0] at large
      omega
    have few : ((range n).filter fun i => m ∣ a i).card ≤ L :=
      card_le_card (filter_subset_filter _ (range_mono (mem_range.mp loc).le))
    obtain ⟨j,lt,adj,heavy⟩ :=
      heavy_multiple a0 greedy npos hL (by omega : 1 ≤ t) hm ok few large
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt.trans (mem_range.mp loc)),heavy⟩,adj⟩
  have hH : 2000*H.card ≤ 2*N :=
    (Nat.mul_le_mul_right _ tp).trans
      (tails C (Nat.le_ceil _) a a0 greedy N t (by unfold t;omega)).2
  have hA := mult_count (s := A) (OMA.R_oeis_a257340_R2.greedy_injective a greedy)
    X 1 (fun i hi => ⟨positive a0 greedy i,(mem_filter.mp hi).2,one_dvd _⟩)
  rw [Nat.div_one] at hA
  have hF : N ≤ 5*F.card := many N
  have split := card_sdiff_add_card_eq_card (show A ⊆ F from filter_subset _ _)
  change N ≤ 6*X
  omega

/-- Only finitely many edges can be absent from the graph in which
two primes are joined if they divide a common label. -/
theorem large_pair {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let K : ℕ := 2000 * (64 * (4*(1+64*C)+2000)^6)
    ∀ p q : ℕ, p.Prime → q.Prime → K ≤ q → ∃ i < 3*(p*q), a i = p*q := by
  intro C K p q hp hq big
  refine (abundance a0 greedy (p*q) p (Nat.mul_pos hp.pos hq.pos) hp ?_).2
  change (K:ℝ) * (∑ r ∈ (p*q).primeFactors.erase p, (r:ℝ)⁻¹) ≤ 1
  have sub : (p*q).primeFactors.erase p ⊆ {q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors]
    intro r hr
    obtain ⟨ne,inU⟩ := mem_erase.mp hr
    exact (mem_union.mp inU).resolve_left (mt mem_singleton.mp ne)
  have b := sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => (r:ℝ)⁻¹) sub
    (fun _ _ _ => by positivity)
  rw [sum_singleton] at b
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (K:ℝ))).trans ?_
  rw [← div_eq_mul_inv,div_le_one (by exact_mod_cast hq.pos : 0 < (q:ℝ))]
  exact_mod_cast big

lemma pairs (h : H1) {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    ∃ i, p ∣ a i ∧ q ∣ a i := by
  let C := ⌈Real.exp (3^14 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
  let K : ℕ := 2000 * (64 * (4*(1+64*C)+2000)^6)
  have ordered (u v : ℕ) (hu : u.Prime) (hv : v.Prime) (lt : u < v) :
      ∃ i, u ∣ a i ∧ v ∣ a i := by
    rcases lt_or_ge v K with small|big
    · exact h a a0 greedy u v hu hv lt small
    obtain ⟨i,_,eq⟩ := large_pair a0 greedy u v hu hv big
    exact ⟨i,by rw [eq];exact Nat.dvd_mul_right _ _,by rw [eq];exact Nat.dvd_mul_left _ _⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ordered p q hp hq lt
  obtain ⟨i,x,y⟩ := ordered q p hq hp gt
  exact ⟨i,y,x⟩

/-- A family closed under the majority operation realizes every clique.
Use three smaller sets obtained by deleting three different elements. -/
lemma together (left : H1) (right : H2) {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) (size : 2 ≤ S.card) :
    ∃ n, ∀ p ∈ S, p ∣ a n := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le size with eq|big
    · obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp eq.symm
      obtain ⟨i,di,dj⟩ := pairs left a0 greedy (pr p (by simp)) (pr q (by simp)) ne
      refine ⟨i,?_⟩
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact di
      · exact dj
    obtain ⟨p,q,r,mp,mq,mr,pq,pr',qr⟩ := two_lt_card_iff.mp big
    have smaller (u : ℕ) (hu : u ∈ S) :
        ∃ n, ∀ t ∈ S.erase u, t ∣ a n :=
      ih _ (erase_ssubset hu) (fun t ht => pr t (mem_erase.mp ht).2)
        (by rw [card_erase_of_mem hu];omega)
    obtain ⟨i,oi⟩ := smaller p mp
    obtain ⟨j,oj⟩ := smaller q mq
    obtain ⟨k,ok⟩ := smaller r mr
    obtain ⟨l,maj⟩ := right a a0 greedy i j k
    refine ⟨l,fun t ht => maj t (pr t ht) ?_⟩
    by_cases tp : t = p
    · subst t
      exact Or.inr (Or.inl ⟨oj p (mem_erase.mpr ⟨pq,mp⟩),ok p (mem_erase.mpr ⟨pr',mp⟩)⟩)
    by_cases tq : t = q
    · subst t
      exact Or.inr (Or.inr ⟨ok q (mem_erase.mpr ⟨qr,mq⟩),oi q (mem_erase.mpr ⟨tp,mq⟩)⟩)
    exact Or.inl ⟨oi t (mem_erase.mpr ⟨tp,ht⟩),oj t (mem_erase.mpr ⟨tq,ht⟩)⟩

theorem main : H1 → H2 → OMA.R_oeis_a257340_R2.H2 := by
  intro left right a a0 greedy m hm _ N
  let B := (range (N+1)).sup a
  obtain ⟨u,bu,pu⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨v,uv,pv⟩ := Nat.exists_infinite_primes (u+1)
  let S := insert v (insert u m.primeFactors)
  have base : m.primeFactors ⊆ S :=
    (subset_insert u _).trans (subset_insert v _)
  have pr (r : ℕ) (h : r ∈ S) : r.Prime := by
    rcases mem_insert.mp h with rfl|hx
    · exact pv
    rcases mem_insert.mp hx with rfl|hx
    · exact pu
    exact Nat.prime_of_mem_primeFactors hx
  have two : 2 ≤ S.card :=
    one_lt_card_iff.mpr ⟨u,v,by simp [S],by simp [S],by omega⟩
  obtain ⟨n,hit⟩ := together left right a0 greedy S pr two
  have large := Nat.le_of_dvd (positive a0 greedy n) (hit u (by simp [S]))
  have late : N < n := by
    by_contra! before
    have bound : a n ≤ B := le_sup (f := a) (mem_range.mpr (show n < N+1 by omega))
    omega
  refine ⟨n,late.le,?_⟩
  intro j hj adj
  by_contra bad
  obtain ⟨p,hp,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    (hit p (base (hp.mem_primeFactors d (by omega)))) e ((greedy n (by omega)).1.2.2 j hj adj)

-- The coverage argument in the reverse direction is from the parent
-- reduction by @survexman, applied to the given greedy spiral.
lemma multiple (h : OMA.R_oeis_a257340_R2.H2) {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (v : ℕ) (hv : 0 < v) : ∃ n, v ∣ a n := by
  suffices ∃ n, a n = v by
    obtain ⟨n,eq⟩ := this
    exact ⟨n,by rw [eq]⟩
  by_cases hv1 : v = 1
  · exact ⟨0, by rw [a0,hv1]⟩
  by_cases hpp : IsPrimePow v
  · obtain ⟨p,k,hp,_,rfl⟩ := hpp
    exact OMA.R_oeis_a257340_R2.prime_pow_appears a a0 greedy p k (Nat.prime_iff.mpr hp)
  by_contra! hne
  have hcore := h a a0 greedy v (by omega) hpp
  refine OMA.R_oeis_a257340_R2.missing_bound a greedy v hv hne
    {n | 0 < n ∧ ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime v (a j)}
    (Set.infinite_of_forall_exists_gt (fun m => ?_)) (fun n hn => hn)
  obtain ⟨n, hn, hfree⟩ := hcore (m + 1)
  exact ⟨n, ⟨by omega, hfree⟩, by omega⟩

theorem necessary (h : OMA.R_oeis_a257340_R2.H2) : H1 ∧ H2 := by
  constructor
  · unfold H1
    intro C K a a0 greedy p q hp hq _ _
    obtain ⟨i,d⟩ := multiple h a0 greedy (p*q) (Nat.mul_pos hp.pos hq.pos)
    exact ⟨i,(Nat.dvd_mul_right _ _).trans d,(Nat.dvd_mul_left _ _).trans d⟩
  · intro a a0 greedy i j k
    have pos := positive a0 greedy
    obtain ⟨l,d⟩ := multiple h a0 greedy (a i*a j*a k)
      (Nat.mul_pos (Nat.mul_pos (pos i) (pos j)) (pos k))
    refine ⟨l,?_⟩
    intro p pr hp
    apply dvd_trans _ d
    rw [pr.dvd_mul,pr.dvd_mul]
    tauto

end OMA.R_oeis_a257340_R2_H2_R1
