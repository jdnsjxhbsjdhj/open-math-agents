import OMAReductions.R_oeis_a257339_R1

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156461
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b08a0a249e40b869bec05deb0e3e2ef84ad6c767/proofs/oeis-a257339.R1.H2.lean
-- Credit: @survexman for the reduction, @Cameron-Lyons for the spiral index
-- used to prove position injectivity below.

-- Credit: @TehCoesy for the simultaneous-divisibility observation
-- in the desk notes on this step, used in prior.

/-!
# Prime pairs in the greedy eight-neighbor spiral

There is an absolute K such that m occurs among the first 10m cells
if, after omitting one arbitrary prime, the sum of reciprocals of
the distinct prime factors of m is at most 1/K (deadline).
In particular, only finitely many pairs of distinct primes could
fail to occur together. The cutoff here is theoretical.

The uniform estimate tail_bound uses the weight
W(y) = ∏_{p prime dividing y} (1 + 1/√p). Each fixed moment has a
linear summatory bound over integers. A trial pool of squarefree
labels shows that an excessively large value needs an earlier
neighbor of large weight. Charge to at most eight neighbors and use
the 34th moment up to the next cutoff. Descending from t² to t
bounds the number of large labels without a pointwise growth assumption.

The remaining conditions ask for a finite set of prime pairs and a
closure rule for triples of labels. Both are also necessary.
-/

open Finset OMA.S_oeis_a257339

namespace OMA.R_oeis_a257339_R1_H1_R1

/-- The remaining finite set of prime pairs. The cutoff is deliberately
coarse. The larger prime of any missing pair lies strictly below K. -/
def H1 : Prop :=
  let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
  let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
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

lemma degree (i : ℕ) (s : Finset ℕ)
    (h : ∀ j ∈ s, Adjacent (position j) (position i)) : s.card ≤ 8 := by
  let x := (position i).1
  let y := (position i).2
  let box := Icc (x-1) (x+1) ×ˢ Icc (y-1) (y+1)
  have size : box.card = 9 := by
    rw [show box = Icc (x-1) (x+1) ×ˢ Icc (y-1) (y+1) from rfl,
      card_product,Int.card_Icc,Int.card_Icc]
    rw [show x+1+1-(x-1) = 3 by omega,show y+1+1-(y-1) = 3 by omega]
    rfl
  have nei : i ∉ s := fun hi => by simpa [Adjacent] using h i hi
  have all : (insert i s).card ≤ box.card := by
    apply card_le_card_of_injOn position _ pos_inj.injOn
    intro j hj
    change position j ∈ Icc (x-1) (x+1) ×ˢ Icc (y-1) (y+1)
    rw [mem_product,mem_Icc,mem_Icc]
    dsimp [x,y]
    rcases mem_insert.mp hj with rfl|hs
    · omega
    · have a := h j hs
      unfold Adjacent at a
      omega
  rw [card_insert_of_notMem nei,size] at all
  omega

lemma touches (s t : Finset ℕ)
    (h : ∀ i ∈ s, ∃ j ∈ t, Adjacent (position j) (position i)) :
    s.card ≤ 8*t.card := by
  let F := fun j => s.filter fun i => Adjacent (position i) (position j)
  calc
    _ ≤ ∑ j ∈ t, (F j).card := by
      apply cover_count
      intro i hi
      obtain ⟨j,hj,adj⟩ := h i hi
      exact ⟨j,hj,mem_filter.mpr ⟨hi,adj_symm adj⟩⟩
    _ ≤ ∑ _j ∈ t, 8 := sum_le_sum (fun j _ => degree j (F j)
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

include greedy in
lemma injective : Function.Injective a := by
  intro i j h
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((greedy j (by omega)).1.2.1 i lt h)
  · exact eq
  · exact False.elim ((greedy i (by omega)).1.2.1 j gt h.symm)

include a0 greedy in
lemma positive (n : ℕ) : 0 < a n := by
  cases n with
  | zero => omega
  | succ n => exact (greedy _ (by omega : 0 < n+1)).1.1

/- A large label requires an earlier neighbor with a large weight. -/
include a0 greedy in
lemma heavy_neighbor {n N t : ℕ} (hn : n < N) (ht : 1 ≤ t)
    (large : 64*t^16*N < a n) :
    ∃ j < n, Adjacent (position j) (position n) ∧
      (t:ℝ) < ∏ p ∈ (a j).primeFactors, (1 + (Real.sqrt p)⁻¹) := by
  let Y := 64*t^16*N
  have Npos : 0 < N := by omega
  have y1 : 1 ≤ Y := by unfold Y; exact Nat.succ_le_of_lt (by positivity)
  have npos : 0 < n := by
    by_contra! z
    have e : n = 0 := by omega
    have := (show Y < a n from large)
    rw [e,a0] at this
    omega
  let J := (range n).filter fun j => Adjacent (position j) (position n)
  let S := J.biUnion fun j => (a j).primeFactors
  let A := (range n).image a
  have hS (p : ℕ) (hp : p ∈ S) : 0 < p := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact (Nat.prime_of_mem_primeFactors hj).pos
  have used (x : ℕ) (hx : 0 < x) (xY : x ≤ Y) (out : Disjoint x.primeFactors S) :
      x ∈ A := by
    by_contra missing
    have ok : Eligible a n x := by
      refine ⟨hx,fun j hj eq => missing (mem_image.mpr ⟨j,mem_range.mpr hj,eq⟩),?_⟩
      intro j hj adj
      apply (Nat.disjoint_primeFactors hx.ne' (positive a0 greedy j).ne').mp
      exact disjoint_left.mpr fun p px pj => disjoint_left.mp out px
        (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,adj⟩,pj⟩)
    exact large.not_ge (((greedy n npos).2 ok).trans xY)
  have pool := pool_bound Y A S hS used
  by_contra! small
  have size : J.card ≤ 8 := degree n J fun _ hj => (mem_filter.mp hj).2
  have t1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have cost : ∏ p ∈ S, (1 + (Real.sqrt p)⁻¹) ≤ (t:ℝ)^8 := by
    refine (union_weight J (fun j => (a j).primeFactors)
      (fun p => 1+(Real.sqrt p)⁻¹) (fun p => le_add_of_nonneg_right (by positivity))).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ t1 size)
    rw [← prod_const]
    apply prod_le_prod
    · exact fun j hj => prod_nonneg (fun _ _ => by positivity)
    · intro j hj
      obtain ⟨lt,adj⟩ := mem_filter.mp hj
      exact small j (mem_range.mp lt) adj
  have aN : (A.card:ℝ) ≤ N := by
    exact_mod_cast (show A.card ≤ N from card_image_le.trans ((card_range n).le.trans hn.le))
  have bd := pool.trans (mul_le_mul (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left aN (by positivity : 0 ≤ (Y:ℝ)))) cost
    (prod_nonneg fun _ _ => by positivity) (by positivity))
  have sq := pow_le_pow_left₀ (by positivity) bd 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at sq
  have yy : (Y:ℝ) = 64*(t:ℝ)^16*N := by unfold Y; push_cast; try rfl
  have ypos : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y from y1)
  rw [show (Y:ℝ)*N*((t:ℝ)^8)^2 = (Y:ℝ)^2/64 by rw [yy];ring] at sq
  nlinarith

end Spiral

/-- A uniform tail bound. Beyond a fixed threshold in t, at most N/t
of the first N labels exceed 64 t^16 N. No surjectivity is assumed. -/
theorem tail_bound (C : ℕ)
    (hC : Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2)) ≤ C) :
    ∀ a : ℕ → ℕ, a 0 = 1 →
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
      ∀ N t : ℕ, 8*(1+64*C) ≤ t →
        t * ((range N).filter fun i => 64*t^16*N < a i).card ≤ N := by
  have moment := moments 34 C hC
  intro a a0 greedy N
  let W := fun i => ∏ p ∈ (a i).primeFactors, (1 + (Real.sqrt p)⁻¹)
  let B := fun t : ℕ => (range N).filter fun i => 64*t^16*N < a i
  let M := (range N).sup a
  have step (t : ℕ) (ht : 8*(1+64*C) ≤ t) (higher : t^2 * (B (t^2)).card ≤ N) :
      t * (B t).card ≤ N := by
    have tp : 0 < t := by omega
    let X := 64*(t^2)^16*N
    let H := (range N).filter fun i => a i ≤ X ∧ (t:ℝ) < W i
    have est : t^2 * H.card ≤ 64 * C * N := by
      have upper : ∑ i ∈ H, (W i)^34 ≤ (X:ℝ)*C :=
        moment a (injective greedy) H X
          (fun i hi => ⟨positive a0 greedy i,(mem_filter.mp hi).2.1⟩)
      have lower : (t:ℝ)^34 * H.card ≤ ∑ i ∈ H, W i ^ 34 := by
        rw [mul_comm,← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity)
          (mem_filter.mp hi).2.2.le _
      have nat : t^34 * H.card ≤ X*C := by exact_mod_cast lower.trans upper
      apply Nat.le_of_mul_le_mul_left _ (show 0 < t^32 by positivity)
      calc
        _ = t^34 * H.card := by ring
        _ ≤ X*C := nat
        _ = _ := by unfold X;ring
    have covered : (B t).card ≤ 8 * (H ∪ B (t^2)).card := by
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
      _ ≤ t * (t * (8 * (H.card + (B (t^2)).card))) := by
        gcongr
        exact covered.trans (Nat.mul_le_mul_left _ (card_union_le _ _))
      _ = 8 * (t^2*H.card + t^2*(B (t^2)).card) := by ring
      _ ≤ 8 * (64*C*N + N) := Nat.mul_le_mul_left 8 (Nat.add_le_add est higher)
      _ = 8*(1+64*C)*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right N ht
  have descend (k t : ℕ) (lo : 8*(1+64*C) ≤ t) (bound : M < t+k) :
      t * (B t).card ≤ N := by
    induction k generalizing t with
    | zero =>
      have emp : B t = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨loc,big⟩ := mem_filter.mp hi
        have ai : a i ≤ M := le_sup (f := a) loc
        have pos : 1 ≤ N := by have := mem_range.mp loc;omega
        have b : t ≤ 64*t^16*N :=
          (Nat.le_self_pow (by decide : 16 ≠ 0) t).trans
            ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans (Nat.le_mul_of_pos_right _ pos))
        omega
      simp [emp]
    | succ k ih =>
      have high : t+1 ≤ t^2 := by nlinarith [show 2 ≤ t by omega]
      exact step t lo (ih (t^2) (by omega) (by omega))
  intro t ht
  exact descend (M+1) t ht (by omega)

/-- If m is missing, at least one cell in nine is unblocked by p.
Every such cell either has a small label, or is blocked by a different
prime factor of m. -/
lemma obstruction {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {m : ℕ} (hm : 0 < m) (p : ℕ) (hp : p.Prime) (N : ℕ)
    (miss : ∀ i < N, a i ≠ m) :
    N ≤ 9 * (m + 8 * ((range N).filter fun i =>
      ∃ q ∈ m.primeFactors.erase p, q ∣ a i).card) := by
  let F := (range N).filter fun i => ∀ j < i,
    Adjacent (position j) (position i) → ¬p ∣ a j
  let G := (range N).filter fun i => ∃ q ∈ m.primeFactors.erase p, q ∣ a i
  have good (j : ℕ) (hj : j < N) (d : p ∣ a j) : j ∈ F := by
    refine mem_filter.mpr ⟨mem_range.mpr hj,?_⟩
    intro k hk adj dv
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt d dv
      ((greedy j (by omega)).1.2.2 k hk adj)
  have outside : (range N \ F).card ≤ 8 * F.card := by
    apply touches
    intro i hi
    obtain ⟨loc,bad⟩ := mem_sdiff.mp hi
    simp only [F,mem_filter,loc,true_and] at bad
    push Not at bad
    obtain ⟨j,lt,adj,d⟩ := bad
    exact ⟨j,good j (lt.trans (mem_range.mp loc)) d,adj⟩
  have total : N ≤ 9 * F.card := by
    have e := card_sdiff_add_card_eq_card (show F ⊆ range N from filter_subset _ _)
    rw [card_range] at e
    omega
  let L := F.filter fun i => a i ≤ m
  have count : L.card ≤ m := by
    have h := mult_count (s := L) (injective greedy) m 1 (fun i hi =>
      ⟨positive a0 greedy i,(mem_filter.mp hi).2,one_dvd _⟩)
    simpa using h
  have blocked : (F \ L).card ≤ 8 * G.card := by
    apply touches
    intro i hi
    obtain ⟨free,big⟩ := mem_sdiff.mp hi
    obtain ⟨loc,clear⟩ := mem_filter.mp free
    have high : m < a i := lt_of_not_ge fun le => big (mem_filter.mpr ⟨free,le⟩)
    have ip : 0 < i := by
      by_contra! bad
      have : i = 0 := by omega
      rw [this,a0] at high
      omega
    have no : ¬(∀ j < i, Adjacent (position j) (position i) → m.Coprime (a j)) := by
      intro cop
      exact high.not_ge ((greedy i ip).2
        ⟨hm,fun j lt => miss j (lt.trans (mem_range.mp loc)),cop⟩)
    push Not at no
    obtain ⟨j,lt,adj,bad⟩ := no
    obtain ⟨q,pr,dm,dj⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have ne : q ≠ p := fun eq => clear j lt adj (eq ▸ dj)
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt.trans (mem_range.mp loc)),
      q,mem_erase.mpr ⟨ne,pr.mem_primeFactors dm hm.ne'⟩,dj⟩,adj⟩
  have e := card_sdiff_add_card_eq_card (show L ⊆ F from filter_subset _ _)
  exact total.trans (Nat.mul_le_mul_left 9 (show F.card ≤ m+8*G.card by omega))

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
    have bd := mult_count (s := F q) (injective greedy) (C*N) q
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

/-- Apart from one arbitrary prime, it suffices that the reciprocal
sum over distinct prime divisors be small. The deadline is uniform in
all exponents and in the exceptional prime. -/
theorem deadline (B : ℕ) (hB : Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2)) ≤ B) :
    let K : ℕ := 2000 * (64 * (8*(1+64*B)+2000)^16)
    ∀ a : ℕ → ℕ, a 0 = 1 →
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
      ∀ m p : ℕ, 0 < m → p.Prime →
      (K:ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 →
      ∃ i < 10*m, a i = m := by
  let T := 8*(1+64*B)
  have hT := tail_bound B hB
  let t := T+2000
  let C := 64*t^16
  intro K a a0 greedy m p hm hp small
  change ((2000*C:ℕ):ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 at small
  push_cast at small
  by_contra! missing
  have h := obstruction a0 greedy hm p hp (10*m) missing
  have late : 2000 * ((range (10*m)).filter fun i => C*(10*m) < a i).card ≤ 10*m :=
    (Nat.mul_le_mul_right _ (show 2000 ≤ t by unfold t;omega)).trans
      (hT a a0 greedy _ t (by unfold t T;omega))
  have b := sparse_count a0 greedy late (m.primeFactors.erase p) small
  omega

/-- Only finitely many edges can be absent from the graph in which
two primes are joined if they divide a common label. -/
theorem large_pair {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
    ∀ p q : ℕ, p.Prime → q.Prime → K ≤ q → ∃ i < 10*(p*q), a i = p*q := by
  intro C K p q hp hq big
  apply deadline C (Nat.le_ceil _) a a0 greedy (p*q) p (Nat.mul_pos hp.pos hq.pos) hp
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
  let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
  let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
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

/-- A multiple of the radical of m which is larger than m can be
placed only after m itself. Compare the simultaneous-divisibility
observation of @TehCoesy on this step. -/
lemma prior {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {m n : ℕ} (hm : 0 < m) (big : m < a n)
    (all : ∀ p ∈ m.primeFactors, p ∣ a n) : ∃ i < n, a i = m := by
  by_contra! missing
  have pos : 0 < n := by
    by_contra! z
    have : n = 0 := by omega
    rw [this,a0] at big
    omega
  apply big.not_ge
  apply (greedy n pos).2
  refine ⟨hm,missing,?_⟩
  intro j hj adj
  by_contra bad
  obtain ⟨p,pr,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact Nat.not_coprime_of_dvd_of_dvd pr.one_lt (all p (pr.mem_primeFactors d hm.ne')) e
    ((greedy n pos).1.2.2 j hj adj)

theorem main : H1 → H2 → OMA.R_oeis_a257339_R1.H1 := by
  intro left right a a0 greedy m size
  have hm : 0 < m := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z] at size
    simp at size
  obtain ⟨q,big,pr⟩ := Nat.exists_infinite_primes (m+1)
  have sub : m.primeFactors ⊆ insert q m.primeFactors := subset_insert _ _
  obtain ⟨n,all⟩ := together left right a0 greedy (insert q m.primeFactors)
    (fun p hp => (mem_insert.mp hp).elim (fun eq => eq.symm ▸ pr) Nat.prime_of_mem_primeFactors)
    (size.trans (card_le_card sub))
  have qn := Nat.le_of_dvd (positive a0 greedy n) (all q (mem_insert_self _ _))
  obtain ⟨i,_,eq⟩ := prior a0 greedy hm (show m < a n by omega) (fun p hp => all p (sub hp))
  exact ⟨i,eq⟩

lemma multiple (h : OMA.R_oeis_a257339_R1.H1) {a : ℕ → ℕ} (a0 : a 0 = 1)
    (greedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (y : ℕ) (hy : 0 < y) : ∃ n, y ∣ a n := by
  have nz : 6*y ≠ 0 := by positivity
  have plenty : 2 ≤ (6*y).primeFactors.card := by
    apply one_lt_card_iff.mpr
    exact ⟨2,3,Nat.mem_primeFactors.mpr ⟨by decide,
      dvd_mul_of_dvd_left (by decide : 2 ∣ 6) y,nz⟩,Nat.mem_primeFactors.mpr ⟨by decide,
      dvd_mul_of_dvd_left (by decide : 3 ∣ 6) y,nz⟩,by decide⟩
  obtain ⟨n,eq⟩ := h a a0 greedy _ plenty
  exact ⟨n,eq.symm ▸ Nat.dvd_mul_left y 6⟩

theorem necessary (h : OMA.R_oeis_a257339_R1.H1) : H1 ∧ H2 := by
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

end OMA.R_oeis_a257339_R1_H1_R1
