import OMAReductions.R_oeis_a257330_R2

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/300642
-- Credit: @science-prince for the parent reduction, including greedy
-- injectivity and the squarefree product and radical arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d759ab3b5eb692f23abd56a87f1004656cf2478a/reductions/oeis-a257338.R1.lean
-- Credit: @sturdy4days for the run and corner formulas for four arms.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372764
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372905
-- The counting argument adapts the one-arm estimates. No pending
-- submission is imported here.

open Finset OMA.S_oeis_a257330

namespace OMA.R_oeis_a257330_R2_H1_R1

/-- Do the remaining finitely many pairs of odd primes occur
together? The cutoff here is deliberately very large. -/
def H1 : Prop :=
  let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
  let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
  ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q → q < K → ∃ i, p ∣ a i ∧ q ∣ a i

/-- Can the odd primes dividing at least two of any three labels
be found together on a single label? -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ i j k, ∃ l, ∀ p : ℕ, p.Prime → 3 ≤ p →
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

set_option maxHeartbeats 800000 in
/-- On the ring indexed by t, each arm occupies a different side,
including exactly one corner. The ring, side and offset determine
the index, even on the central square. -/
lemma geometry : Function.Injective position ∧
    ∀ n : ℕ,
      let t : ℤ := ↑((n/4).sqrt)
      (-t-1 ≤ (position n).1 ∧ (position n).1 ≤ t ∧
       -t-1 ≤ (position n).2 ∧ (position n).2 ≤ t) := by
  let move (t s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
    match t%4 with
    | 0 => (p.1+s,p.2)
    | 1 => (p.1,p.2-s)
    | 2 => (p.1-s,p.2)
    | _ => (p.1,p.2+s)

  have cases_four (n : ℕ) : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega

  have run (t s : ℕ) (hs : s≤2*t+1) :
      basePosition (t^2+s) = move t s (basePosition (t^2)) := by
    induction s with
    | zero => rcases cases_four t with h|h|h|h <;> simp [move,h]
    | succ s ih =>
      have sq := Nat.sqrt_add_eq' t (show s≤t+t by omega)
      rw [←Nat.add_assoc,basePosition,ih (by omega),sq]
      rcases cases_four t with h|h|h|h <;> simp [h,move] <;> omega

  let corner (t : ℕ) : ℤ × ℤ :=
    match t%4 with
    | 0 => (-(t:ℤ),t)
    | 1 => (t,(t:ℤ)-1)
    | 2 => ((t:ℤ)-1,-(t:ℤ)-1)
    | _ => (-(t:ℤ)-1,-(t:ℤ))

  have base_square (t : ℕ) : basePosition (t^2) = corner t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show (t+1)^2 = t^2+(2*t+1) by ring,run t _ (by omega),ih]
      have step : (t+1)%4 = (t%4+1)%4 := by omega
      rcases cases_four t with h|h|h|h <;> simp [move,corner,step,h] <;> omega

  let place (t s d : ℕ) : ℤ × ℤ :=
    match d%4 with
    | 0 => ((s:ℤ)-t,t)
    | 1 => (t,(t:ℤ)-s-1)
    | 2 => ((t:ℤ)-s-1,-(t:ℤ)-1)
    | _ => (-(t:ℤ)-1,(s:ℤ)-t)
  let ringNo (n : ℕ) := (n/4).sqrt
  let offset (n : ℕ) := n/4 - (ringNo n)^2
  have hsum (n : ℕ) : (ringNo n)^2 + offset n = n/4 :=
    Nat.add_sub_of_le (Nat.sqrt_le' _)
  have size (n : ℕ) : offset n ≤ 2*ringNo n := by
    have upper : n/4 < (ringNo n+1)^2 := Nat.lt_succ_sqrt' _
    rw [show (ringNo n+1)^2=(ringNo n)^2+2*ringNo n+1 by ring] at upper
    have := hsum n
    omega
  have formula (n : ℕ) :
      position n = place (ringNo n) (offset n) (ringNo n+n) := by
    let t := ringNo n
    let s := offset n
    have hs : s ≤ 2*t := size n
    have val : basePosition (n/4) = move t s (corner t) := by
      rw [← hsum n,run _ _ (by have := size n;omega),base_square]
    change position n = place t s (t+n)
    have plus : (t+n)%4 = (t%4+n%4)%4 := Nat.add_mod _ _ _
    rcases cases_four t with ht|ht|ht|ht <;>
      rcases cases_four n with hn|hn|hn|hn <;>
      simp [position,val,move,corner,place,plus,ht,hn] <;> omega
  have unique (t s d u v e : ℕ) (hs : s ≤ 2*t) (hv : v ≤ 2*u)
      (h : place t s d = place u v e) : t = u ∧ s = v ∧ d%4 = e%4 := by
    rcases cases_four d with hd|hd|hd|hd <;>
      rcases cases_four e with he|he|he|he <;>
      simp [place,hd,he] at h ⊢ <;> omega
  constructor
  · intro i j eq
    rw [formula,formula] at eq
    obtain ⟨a,b,c⟩ := unique _ _ _ _ _ _ (size i) (size j) eq
    have e := hsum i
    rw [a,b,hsum] at e
    omega
  · intro n t
    have b := size n
    have ht : t = ↑(ringNo n) := rfl
    rw [formula]
    rcases cases_four (ringNo n+n) with e|e|e|e <;> simp [place,e] <;> omega

lemma pos_inj : Function.Injective position := geometry.1

open scoped Classical

lemma adj_symm {u v : ℤ × ℤ} (h : Adjacent u v) : Adjacent v u := by
  exact ⟨h.1.symm,by have := h.2.1;omega,by have := h.2.2;omega⟩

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

variable {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))

include ha in
lemma greedy_gt_one : ∀ n : ℕ, 1 < a n := by
  intro n
  by_cases hn4 : 4 ≤ n
  · exact (ha.2.2.2.2 n hn4).1.1
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [ha.1]; omega
    · rw [ha.2.1]; omega
    · rw [ha.2.2.1]; omega
    · rw [ha.2.2.2.1]; omega

include ha in
lemma greedy_injective : Function.Injective a := by
  obtain ⟨h0, h1, h2, h3, hleast⟩ := ha
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hj4 : 4 ≤ j
    · exact (hleast j hj4).1.2.1 i hlt hij
    · have : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2 ∨ j = 3) := by omega
      rcases this with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> omega
  · by_cases hi4 : 4 ≤ i
    · exact (hleast i hi4).1.2.1 j hgt hij.symm
    · have : (j = 0 ∨ j = 1 ∨ j = 2) ∧ (i = 1 ∨ i = 2 ∨ i = 3) := by omega
      rcases this with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> omega

include ha in
lemma positive (n : ℕ) : 0 < a n :=
  Nat.lt_trans Nat.zero_lt_one (greedy_gt_one ha n)

include ha in
lemma seed_bound {n : ℕ} (h : n < 4) : a n ≤ 7 := by
  obtain ⟨h0,h1,h2,h3,_⟩ := ha
  interval_cases n <;> omega

include ha in
lemma adjacent_coprime {i j : ℕ} (lt : j < i) (adj : Adjacent (position j) (position i)) :
    Nat.Coprime (a i) (a j) := by
  by_cases hi : 4 ≤ i
  · exact (ha.2.2.2.2 i hi).1.2.2 j lt adj
  obtain ⟨h0,h1,h2,h3,_⟩ := ha
  have hj : j < 4 := by omega
  interval_cases i <;> interval_cases j <;>
    first | omega | (simp only [h0,h1,h2,h3];decide)

/- A large label at a cell clear for m requires an earlier neighbor
with a large weight, relative to the number L of available earlier
multiples. Trial x now tests the placement of m*x. -/
include ha in
lemma heavy_multiple {n L t m : ℕ} (npos : 4 ≤ n) (hL : 0 < L) (ht : 1 ≤ t)
    (hm : 0 < m) (clear : ∀ j < n, Adjacent (position j) (position n) → Nat.Coprime m (a j))
    (few : ((range n).filter fun i => m ∣ a i).card ≤ L) (large : m*(64*t^16*L) < a n) :
    ∃ j < n, Adjacent (position j) (position n) ∧
      (t:ℝ) < ∏ p ∈ (a j).primeFactors, (1 + (Real.sqrt p)⁻¹) := by
  let Y := 64*t^16*L
  have y1 : 1 ≤ Y := by unfold Y; exact Nat.succ_le_of_lt (by positivity)
  let J := (range n).filter fun j => Adjacent (position j) (position n)
  let S := J.biUnion fun j => (a j).primeFactors
  let D := ((range n).filter fun i => m ∣ a i).image fun i => a i / m
  let A := insert 1 D
  have hS (p : ℕ) (hp : p ∈ S) : 0 < p := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact (Nat.prime_of_mem_primeFactors hj).pos
  have used (x : ℕ) (hx : 0 < x) (xY : x ≤ Y) (out : Disjoint x.primeFactors S) :
      x ∈ A := by
    by_cases tiny : m*x = 1
    · have : x = 1 := by have := Nat.le_mul_of_pos_left x hm; omega
      rw [this];exact mem_insert_self _ _
    by_contra missing
    have ok : Eligible a n (m*x) := by
      refine ⟨by have := Nat.mul_pos hm hx; omega,?_,?_⟩
      · intro j hj eq
        apply missing
        apply mem_insert_of_mem
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,
          by rw [eq];exact Nat.dvd_mul_right _ _⟩,by rw [eq,Nat.mul_div_cancel_left _ hm]⟩
      intro j hj adj
      apply (clear j hj adj).mul_left
      apply (Nat.disjoint_primeFactors hx.ne' (positive ha j).ne').mp
      exact disjoint_left.mpr fun p px pj => disjoint_left.mp out px
        (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,adj⟩,pj⟩)
    exact large.not_ge (((ha.2.2.2.2 n npos).2 ok).trans (Nat.mul_le_mul_left m xY))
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
  have aN : (A.card:ℝ) ≤ 2*L := by
    have fewD : D.card ≤ L := card_image_le.trans few
    have b : A.card ≤ D.card+1 := card_insert_le _ _
    exact_mod_cast (show A.card ≤ 2*L from by omega)
  have bd := pool.trans (mul_le_mul (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left aN (by positivity : 0 ≤ (Y:ℝ)))) cost
    (prod_nonneg fun _ _ => by positivity) (by positivity))
  have sq := pow_le_pow_left₀ (by positivity) bd 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at sq
  have yy : (Y:ℝ) = 64*(t:ℝ)^16*L := by unfold Y; push_cast; try rfl
  have ypos : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y from y1)
  rw [show (Y:ℝ)*(2*L)*((t:ℝ)^8)^2 = (Y:ℝ)^2/32 by rw [yy];ring] at sq
  nlinarith

include ha in
lemma heavy_neighbor {n N t : ℕ} (hn : n < N) (ht : 1 ≤ t)
    (large : 64*t^16*N < a n) :
    ∃ j < n, Adjacent (position j) (position n) ∧
      (t:ℝ) < ∏ p ∈ (a j).primeFactors, (1 + (Real.sqrt p)⁻¹) := by
  have Npos : 0 < N := by omega
  have npos : 4 ≤ n := by
    by_contra! z
    have : 1 ≤ t^16*N := by exact Nat.succ_le_of_lt (by positivity)
    have bound := seed_bound ha z
    rw [mul_assoc] at large
    omega
  apply heavy_multiple ha npos Npos ht (m := 1) (by decide)
  · exact fun _ _ _ => Nat.coprime_one_left _
  · exact (card_filter_le _ _).trans ((card_range n).le.trans hn.le)
  · simpa only [one_mul] using large

end Spiral

/-- A uniform tail bound. Beyond a fixed threshold in t, at most N/t
of the first N labels exceed 64 t^16 N, and at most 2N/t have
weight greater than t. No surjectivity is assumed. -/
theorem tails (C : ℕ)
    (hC : Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2)) ≤ C) :
    ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
      ∀ N t : ℕ, 8*(1+64*C) ≤ t →
        t * ((range N).filter fun i => 64*t^16*N < a i).card ≤ N ∧
        t * ((range N).filter fun i => (t:ℝ) <
          ∏ p ∈ (a i).primeFactors, (1 + (Real.sqrt p)⁻¹)).card ≤ 2*N := by
  have moment := moments 34 C hC
  intro a ha N
  let W := fun i => ∏ p ∈ (a i).primeFactors, (1 + (Real.sqrt p)⁻¹)
  let B := fun t : ℕ => (range N).filter fun i => 64*t^16*N < a i
  let M := (range N).sup a
  have estimate (t : ℕ) (tp : 0 < t) :
      let X := 64*(t^2)^16*N
      let H := (range N).filter fun i => a i ≤ X ∧ (t:ℝ) < W i
      t^2*H.card ≤ 64*C*N := by
    intro X H
    have upper : ∑ i ∈ H, (W i)^34 ≤ (X:ℝ)*C :=
      moment a (greedy_injective ha) H X
        (fun i hi => ⟨positive ha i,(mem_filter.mp hi).2.1⟩)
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
  have step (t : ℕ) (ht : 8*(1+64*C) ≤ t) (higher : t^2 * (B (t^2)).card ≤ N) :
      t * (B t).card ≤ N := by
    have tp : 0 < t := by omega
    let X := 64*(t^2)^16*N
    let H := (range N).filter fun i => a i ≤ X ∧ (t:ℝ) < W i
    have est : t^2 * H.card ≤ 64 * C * N := estimate t tp
    have covered : (B t).card ≤ 8 * (H ∪ B (t^2)).card := by
      apply touches
      intro i hi
      obtain ⟨ii,large⟩ := mem_filter.mp hi
      obtain ⟨j,ji,adj,hj⟩ := heavy_neighbor ha (mem_range.mp ii) tp large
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
  have bound := descend (M+1) t ht (by omega)
  refine ⟨bound,?_⟩
  let H := (range N).filter fun i => a i ≤ 64*(t^2)^16*N ∧ (t:ℝ) < W i
  let A := (range N).filter fun i => (t:ℝ) < W i
  have cover : A.card ≤ H.card + (B t).card := by
    refine le_trans (card_le_card ?_) (card_union_le H (B t))
    intro i hi
    obtain ⟨loc,heavy⟩ := mem_filter.mp hi
    rcases le_or_gt (a i) (64*t^16*N) with le|gt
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

/-- Each two by two block contains at most one multiple of p, including
in a partially completed ring. -/
theorem packing {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (N p : ℕ) (hp : 1 < p) :
    let t := (N/4).sqrt
    ((range N).filter fun i => p ∣ a i).card ≤ (t+1)^2 := by
  intro t
  let tile := fun i : ℕ => (((position i).1+t+1)/2,((position i).2+t+1)/2)
  let box := Icc (0:ℤ) (t:ℤ) ×ˢ Icc (0:ℤ) (t:ℤ)
  have size : box.card = (t+1)^2 := by
    simp [box,Int.card_Icc,sq]
  rw [← size]
  apply card_le_card_of_injOn tile
  · intro i hi
    have le : (i/4).sqrt ≤ t :=
      Nat.sqrt_le_sqrt (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le)
    have b := geometry.2 i
    change -(↑((i/4).sqrt):ℤ)-1 ≤ (position i).1 ∧ (position i).1 ≤ ↑((i/4).sqrt) ∧
      -(↑((i/4).sqrt):ℤ)-1 ≤ (position i).2 ∧ (position i).2 ≤ ↑((i/4).sqrt) at b
    change tile i ∈ box
    simp only [tile,box,mem_product,mem_Icc]
    omega
  · intro i hi j hj eq
    obtain ⟨_,di⟩ := mem_filter.mp hi
    obtain ⟨_,dj⟩ := mem_filter.mp hj
    by_contra ne
    have diff : position i ≠ position j := fun h => ne (pos_inj h)
    have adj : Adjacent (position i) (position j) := by
      simp only [tile,Prod.mk.injEq] at eq
      exact ⟨diff,by omega,by omega⟩
    have bad := Nat.not_coprime_of_dvd_of_dvd hp di dj
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact bad (adjacent_coprime ha lt adj).symm
    exact bad (adjacent_coprime ha gt (adj_symm adj))

lemma even_count {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) (N : ℕ) :
    64*((range N).filter fun i => 2 ∣ a i).card ≤ 17*N+1088 := by
  let t := (N/4).sqrt
  have h : t^2 ≤ N/4 := Nat.sqrt_le' _
  have base : 4*t^2 ≤ N := by omega
  have bound : (32:ℤ)*t ≤ (t:ℤ)^2+256 := by nlinarith [sq_nonneg ((t:ℤ)-16)]
  have aux : 32*t ≤ t^2+256 := by exact_mod_cast bound
  apply le_trans (Nat.mul_le_mul_left _ (packing ha N 2 (by decide)))
  change 64*(t+1)^2 ≤ 17*N+1088
  nlinarith only [base,aux]

lemma sparse_count {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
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
    have bd := mult_count (s := F q) (greedy_injective ha) (C*N) q
      (fun i hi => ⟨positive ha i,(mem_filter.mp hi).2⟩)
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

lemma odd_count {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) (N m : ℕ) :
    ((range N).filter fun i => ¬2 ∣ a i ∧ a i ≤ m).card ≤ (m+1)/2 := by
  rw [← card_range ((m+1)/2)]
  apply card_le_card_of_injOn (fun i => a i / 2)
  · intro i hi
    obtain ⟨_,odd,le⟩ := mem_filter.mp hi
    exact mem_range.mpr (show a i / 2 < (m+1)/2 by omega)
  · intro i hi j hj eq
    change a i / 2 = a j / 2 at eq
    have u := (mem_filter.mp hi).2.1
    have v := (mem_filter.mp hj).2.1
    exact greedy_injective ha (by omega)

/-- A prime has index at most two thirds of its value plus a square-root error.
The first label at least p is p itself, so every preceding odd label
is counted below p. The even labels satisfy the block estimate. -/
theorem prime_index {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (p : ℕ) (hp : p.Prime) :
    ∃ n, a n = p ∧ (∀ i < n, a i < p) ∧ 3*n ≤ 2*p + 4*p.sqrt + 4 := by
  have ex : ∃ n, p ≤ a n := by
    by_contra! all
    have cnt : (range (p+1)).card ≤ p / 1 :=
      mult_count (greedy_injective ha) p 1 (fun i _ => ⟨positive ha i,(all i).le,one_dvd _⟩)
    rw [card_range,Nat.div_one] at cnt
    omega
  let n := Nat.find ex
  have big : p ≤ a n := Nat.find_spec ex
  have before (i : ℕ) (lt : i < n) : a i < p :=
    lt_of_not_ge (Nat.find_min ex lt)
  have hi : a n ≤ p := by
    by_cases late : 4 ≤ n
    · apply (ha.2.2.2.2 n late).2
      refine ⟨hp.one_lt,fun i h => (before i h).ne,?_⟩
      intro i lt _
      exact hp.coprime_iff_not_dvd.mpr (fun d =>
        (before i lt).not_ge (Nat.le_of_dvd (positive ha i) d))
    obtain ⟨h0,h1,h2,h3,_⟩ := ha
    have p2 := hp.two_le
    have p4 : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
    have p6 : p ≠ 6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hp)
    have b0 : 0 < n → 2 < p := fun h => h0 ▸ before 0 h
    have b1 : 1 < n → 3 < p := fun h => h1 ▸ before 1 h
    have b2 : 2 < n → 5 < p := fun h => h2 ▸ before 2 h
    interval_cases n <;> omega
  refine ⟨n,le_antisymm hi big,before,?_⟩
  have lim : (range n).card ≤ p / 1 := mult_count (greedy_injective ha) p 1
    (fun i hi => ⟨positive ha i,(before i (mem_range.mp hi)).le,one_dvd _⟩)
  rw [card_range,Nat.div_one] at lim
  let E := (range n).filter fun i => 2 ∣ a i
  let O := (range n).filter fun i => ¬2 ∣ a i ∧ a i ≤ p-1
  have cover : range n ⊆ E ∪ O := by
    intro i hi
    by_cases di : 2 ∣ a i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,di⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,di,by have := before i (mem_range.mp hi);omega⟩)
  have cnt := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at cnt
  have hO : O.card ≤ (p-1+1)/2 := odd_count ha n (p-1)
  let t := (n/4).sqrt
  have hE : E.card ≤ (t+1)^2 := packing ha n 2 (by decide)
  have ht : t^2 ≤ n/4 := Nat.sqrt_le' _
  have nt : 4*t^2 ≤ n := by omega
  have tp : 2*t ≤ p.sqrt := by
    apply Nat.le_sqrt'.mpr
    rw [mul_pow]
    exact nt.trans lim
  have pos := hp.pos
  rw [show (t+1)^2 = t^2+2*t+1 by ring] at hE
  omega

/-- If every prime factor contributes to the reciprocal bound,
packing the even labels gives an index below 70 percent of m. -/
theorem early {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
    ∀ m : ℕ, 2500 ≤ m →
      (K:ℝ) * (∑ q ∈ m.primeFactors, (q:ℝ)⁻¹) ≤ 1 →
      ∃ i : ℕ, 10*i < 7*m ∧ a i = m := by
  intro C K m big small
  let t := 8*(1+64*C)+2000
  let R := 64*t^16
  let N := 7*m / 10
  let D := (range N).filter fun i => ∃ p ∈ m.primeFactors, p ∣ a i
  have heavy : 2000*((range N).filter fun i => R*N < a i).card ≤ N :=
    (Nat.mul_le_mul_right _ (show 2000 ≤ t by unfold t;omega)).trans
      (tails C (Nat.le_ceil _) a ha N t (by unfold t;omega)).1
  have hD : 1000*D.card ≤ N := sparse_count ha heavy m.primeFactors (by
    change ((2000*R:ℕ):ℝ) * (∑ q ∈ m.primeFactors, (q:ℝ)⁻¹) ≤ 1 at small
    push_cast at small
    exact small)
  by_contra! miss
  let E := (range N).filter fun i => 2 ∣ a i
  let O := (range N).filter fun i => ¬2 ∣ a i ∧ a i ≤ m
  let B := (range N).filter fun i => m < a i
  have hE : 64*E.card ≤ 17*N+1088 := even_count ha N
  have hO : O.card ≤ (m+1)/2 := by
    exact odd_count ha N m
  have hB : B.card ≤ 8*D.card := by
    apply touches
    intro i hi
    obtain ⟨loc,large⟩ := mem_filter.mp hi
    have late : 4 ≤ i := by
      by_contra! old
      have := seed_bound ha old
      omega
    have bad : ¬Eligible a i m :=
      fun ok => large.not_ge ((ha.2.2.2.2 i late).2 ok)
    have no (j : ℕ) (hj : j < i) : a j ≠ m := by
      have : i < 7*m / 10 := mem_range.mp loc
      exact miss j (by omega)
    have blocked : ¬∀ j < i, Adjacent (position j) (position i) → Nat.Coprime m (a j) :=
      fun free => bad ⟨by omega,no,free⟩
    push Not at blocked
    obtain ⟨j,lt,adj,nc⟩ := blocked
    obtain ⟨p,hp,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt.trans (mem_range.mp loc)),p,
      hp.mem_primeFactors d (by omega),e⟩,adj⟩
  have cover : range N ⊆ E ∪ O ∪ B := by
    intro i hi
    rcases le_or_gt (a i) m with le|lt
    · by_cases di : 2 ∣ a i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,di⟩))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,di,le⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi,lt⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at count
  have u := card_union_le E O
  have eq : N = 7*m/10 := rfl
  omega

/-- Average reciprocal mass of divisors above B. The first sum
inside the proof counts all divisors, including composite ones. -/
lemma large_divisors (X B : ℕ) (hb : 0 < B) :
    ∑ n ∈ Icc 1 X, (∑ p ∈ n.primeFactors \ range (B+1), (p:ℝ)⁻¹) ≤ (X:ℝ)/B := by
  let d := fun i : ℕ => B+i+1
  let T := Icc 1 X
  let f := fun i : ℕ => 1 / ((B:ℝ)+i)
  have cmp (n : ℕ) (hn : n ∈ T) :
      (∑ p ∈ n.primeFactors \ range (B+1), (p:ℝ)⁻¹) ≤
        ∑ i ∈ range X, if d i ∣ n then (d i:ℝ)⁻¹ else 0 := by
    rw [← sum_filter,← sum_image (f := fun p : ℕ => (p:ℝ)⁻¹) (g := d)
      (by intro i _ j _ eq; unfold d at eq; omega)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
    intro p hp
    obtain ⟨pf,high⟩ := mem_sdiff.mp hp
    rw [mem_range] at high
    have dv := Nat.dvd_of_mem_primeFactors pf
    obtain ⟨pos,le⟩ := mem_Icc.mp hn
    have pn := Nat.le_of_dvd pos dv
    have eq : d (p-B-1) = p := by unfold d;omega
    exact mem_image.mpr ⟨p-B-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [eq];exact dv⟩,eq⟩
  have diag (i : ℕ) :
      (∑ n ∈ T, if d i ∣ n then (d i:ℝ)⁻¹ else 0) ≤ (X:ℝ)*(f i - f (i+1)) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have lim : ((T.filter fun n => d i ∣ n).card:ℝ) ≤ (X:ℝ)/d i := by
      refine le_trans (b := ((X/d i:ℕ):ℝ)) ?_ Nat.cast_div_le
      exact_mod_cast mult_count (a := id) Function.injective_id X (d i)
        (s := T.filter fun n => d i ∣ n) (fun n hn =>
          ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_Icc.mp (mem_filter.mp hn).1).2,
            (mem_filter.mp hn).2⟩)
    refine le_trans (mul_le_mul_of_nonneg_right lim (by positivity : 0 ≤ (d i:ℝ)⁻¹)) ?_
    unfold d f
    push_cast
    rw [show (B:ℝ) + (i+1) = B+i+1 by ring]
    field_simp
    nlinarith
  refine (sum_le_sum cmp).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => diag i)).trans ?_
  rw [← mul_sum,sum_range_sub',div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have zero : f 0 = (B:ℝ)⁻¹ := by simp [f]
  exact (sub_le_self _ (by unfold f; positivity : 0 ≤ f X)).trans_eq zero

lemma many_trials (X B K : ℕ) (hb : 0 < B) (hk : 8*K ≤ B) :
    X ≤ 8*((Icc 1 X).filter fun n => Squarefree n ∧
      (K:ℝ)*(∑ p ∈ n.primeFactors \ range (B+1), (p:ℝ)⁻¹) ≤ 1).card := by
  let w := fun n : ℕ => ∑ p ∈ n.primeFactors \ range (B+1), (p:ℝ)⁻¹
  let T := Icc 1 X
  let G := T.filter fun n => Squarefree n ∧ (K:ℝ)*w n ≤ 1
  let E := T.filter fun n => 1 < (K:ℝ)*w n
  have bound : (E.card:ℝ) ≤ (X:ℝ)/8 := by
    calc
      _ = ∑ _n ∈ E, (1:ℝ) := by simp
      _ ≤ ∑ n ∈ E, (K:ℝ)*w n := sum_le_sum fun n hn => (mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ T, (K:ℝ)*w n := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun n _ _ => by unfold w;positivity
      _ ≤ K*((X:ℝ)/B) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (large_divisors X B hb) (by positivity)
      _ ≤ _ := by
        have hk' : (8:ℝ)*K ≤ B := by exact_mod_cast hk
        rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (B:ℝ))]
        nlinarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) X)]
  have cover : T.filter Squarefree ⊆ G ∪ E := by
    intro n hn
    obtain ⟨loc,sf⟩ := mem_filter.mp hn
    rcases le_or_gt ((K:ℝ)*w n) 1 with lo|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨loc,sf,lo⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨loc,hi⟩)
  have total : (X:ℝ)/4 ≤ (G.card:ℝ)+E.card :=
    (many_squarefree X).trans (by exact_mod_cast (card_le_card cover).trans (card_union_le _ _))
  change X ≤ 8*G.card
  exact_mod_cast (show (X:ℝ) ≤ 8*G.card by linarith)

/-- A positive proportion of all numbers up to X are odd squarefree
values that occur by index 0.7 times their own value. We may also
exclude any fixed initial segment of the primes. -/
theorem early_squarefree {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) (L : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ X : ℕ, X ≤ D*(1+((Icc 2 X).filter fun m =>
      Odd m ∧ Squarefree m ∧ (∀ p ∈ m.primeFactors, L < p) ∧
      ∃ i : ℕ, 10*i < 7*m ∧ a i = m).card) := by
  let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
  let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
  let B := 2500 + L + 8*K
  let S := Icc 1 B
  refine ⟨8*S.powerset.card,by simp,?_⟩
  intro X
  let G := (Icc 1 X).filter fun n => Squarefree n ∧
    (K:ℝ)*(∑ p ∈ n.primeFactors \ range (B+1), (p:ℝ)⁻¹) ≤ 1
  let A := (Icc 2 X).filter fun m =>
    Odd m ∧ Squarefree m ∧ (∀ p ∈ m.primeFactors, L < p) ∧
    ∃ i : ℕ, 10*i < 7*m ∧ a i = m
  let d := fun t : Finset ℕ => ∏ p ∈ t, p
  let F := fun t : Finset ℕ =>
    (Icc 1 X).filter fun n => d t ∣ n ∧ n / d t ∈ insert 1 A
  have cover : G.card ≤ ∑ t ∈ S.powerset, (F t).card := by
    apply cover_count
    intro n hn
    obtain ⟨loc,sf,small⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := mem_Icc.mp loc
    obtain ⟨t,ht,dv,out⟩ := split_trial sf S
    refine ⟨t,ht,mem_filter.mpr ⟨loc,dv,?_⟩⟩
    let m := n / d t
    have fac : m ∣ n := ⟨d t,(Nat.div_mul_cancel dv).symm⟩
    have dp : 0 < d t := prod_pos fun p hp => (mem_Icc.mp (mem_powerset.mp ht hp)).1
    have mp : 0 < m := Nat.div_pos (Nat.le_of_dvd pos dv) dp
    change m ∈ insert 1 A
    by_cases unit : m = 1
    · exact mem_insert.mpr (.inl unit)
    have large (p : ℕ) (h : p ∈ m.primeFactors) : B < p := by
      by_contra! bad
      exact disjoint_left.mp out h
        (mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos,bad⟩)
    have mt : 2500 ≤ m := by
      have pp := Nat.minFac_prime unit
      have u := large _ (pp.mem_primeFactors (Nat.minFac_dvd m) mp.ne')
      have b := Nat.le_of_dvd mp (Nat.minFac_dvd m)
      unfold B at u
      omega
    have odd : Odd m := by
      by_contra bad
      have ev := Nat.not_odd_iff_even.mp bad
      have d2 : 2 ∣ m := even_iff_two_dvd.mp ev
      have u := large 2 (Nat.prime_two.mem_primeFactors d2 mp.ne')
      unfold B at u
      omega
    have inc : m.primeFactors ⊆ n.primeFactors \ range (B+1) := by
      intro p hp
      have dv' := (Nat.dvd_of_mem_primeFactors hp).trans fac
      exact mem_sdiff.mpr ⟨(Nat.prime_of_mem_primeFactors hp).mem_primeFactors dv' (by omega),
        by have := large p hp;rw [mem_range];omega⟩
    have sum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹)
      inc (fun p _ _ => by positivity)
    apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(Nat.div_le_self n (d t)).trans le⟩,odd,
      Squarefree.squarefree_of_dvd fac sf,
      fun p hp => by have := large p hp;unfold B at this;omega,
      early ha m mt ((mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ (K:ℝ))).trans small)⟩
  have count (t : Finset ℕ) : (F t).card ≤ 1+A.card := by
    have lim : (insert 1 A).card ≤ 1+A.card :=
      (card_insert_le _ _).trans (by omega)
    refine le_trans (card_le_card_of_injOn (fun n => n/d t)
      (fun n hn => (mem_filter.mp hn).2.2) ?_) lim
    intro i hi j hj eq
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2.1).symm.trans
      ((congrArg (fun x => x*d t) eq).trans (Nat.div_mul_cancel (mem_filter.mp hj).2.1))
  have lb : X ≤ 8*G.card := many_trials X B K (by unfold B;omega) (by unfold B;omega)
  calc
    _ ≤ 8*G.card := lb
    _ ≤ 8*(∑ t ∈ S.powerset, (1+A.card)) :=
      Nat.mul_le_mul_left 8 (cover.trans (sum_le_sum fun t _ => count t))
    _ = _ := by rw [sum_const,smul_eq_mul,mul_assoc]

/-- Write F for the unblocked positions, P for labels divisible by p,
and D for labels hit by the other prime factors of m. Each position
outside F has an earlier neighbor in P or D. A position in P but
outside F must have an earlier neighbor in D. -/
lemma balance {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {m : ℕ} (hm : 0 < m) (p : ℕ) (hp : p.Prime) (N : ℕ) :
    let F := (range N).filter fun i => ∀ j < i,
      Adjacent (position j) (position i) → Nat.Coprime m (a j)
    let D := (range N).filter fun i => ∃ q ∈ m.primeFactors.erase p, q ∣ a i
    N ≤ F.card + 8*(F.filter fun i => p ∣ a i).card + 72*D.card := by
  intro F D
  let P := (range N).filter fun i => p ∣ a i
  have obstruction (i : ℕ) (loc : i ∈ range N) (bad : i ∉ F) :
      ∃ j : ℕ, j < i ∧ Adjacent (position j) (position i) ∧
        (j ∈ D ∨ (j ∈ P ∧ ¬p ∣ a i)) := by
    simp only [F,mem_filter,loc,true_and] at bad
    push Not at bad
    obtain ⟨j,lt,adj,nc⟩ := bad
    obtain ⟨q,hq,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    have jN := mem_range.mpr (lt.trans (mem_range.mp loc))
    refine ⟨j,lt,adj,?_⟩
    by_cases eq : q = p
    · subst q
      exact Or.inr ⟨mem_filter.mpr ⟨jN,e⟩,fun hit =>
        Nat.not_coprime_of_dvd_of_dvd hp.one_lt hit e
          (adjacent_coprime ha lt adj)⟩
    exact Or.inl (mem_filter.mpr ⟨jN,q,mem_erase.mpr ⟨eq,hq.mem_primeFactors d hm.ne'⟩,e⟩)
  have all : (range N \ F).card ≤ 8*(D ∪ P).card := by
    apply touches
    intro i hi
    obtain ⟨loc,bad⟩ := mem_sdiff.mp hi
    obtain ⟨j,_,adj,hit⟩ := obstruction i loc bad
    exact ⟨j,mem_union.mpr (hit.imp_right And.left),adj⟩
  have rest : (P \ F).card ≤ 8*D.card := by
    apply touches
    intro i hi
    obtain ⟨inP,bad⟩ := mem_sdiff.mp hi
    obtain ⟨loc,di⟩ := mem_filter.mp inP
    obtain ⟨j,_,adj,hit⟩ := obstruction i loc bad
    exact ⟨j,hit.resolve_right (fun h => h.2 di),adj⟩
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
placed once 928N exceeds 1000m + 8000⌊m/p⌋. Both statements allow
one exceptional prime and unrestricted exponents. -/
theorem abundance {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
    ∀ m p : ℕ, 7 ≤ m → p.Prime →
      (K:ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 →
      (∀ N : ℕ, N ≤ 10 * ((range N).filter fun i => ∀ j < i,
        Adjacent (position j) (position i) → Nat.Coprime m (a j)).card) ∧
      ∀ N : ℕ, 1000*m+8000*(m/p) < 928*N → ∃ i < N, a i = m := by
  intro C K m p hm hp small
  let t := 8*(1+64*C)+2000
  let R := 64*t^16
  let F := fun N => (range N).filter fun i => ∀ j < i,
    Adjacent (position j) (position i) → Nat.Coprime m (a j)
  have b (N : ℕ) :
      928*N ≤ 1000*(F N).card + 8000*((F N).filter fun i => p ∣ a i).card := by
    have late : 2000 * ((range N).filter fun i => R*N < a i).card ≤ N :=
      (Nat.mul_le_mul_right _ (show 2000 ≤ t by unfold t;omega)).trans
        (tails C (Nat.le_ceil _) a ha N t (by unfold t;omega)).1
    have lim := sparse_count ha late (m.primeFactors.erase p) (by
      change ((2000*R:ℕ):ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 at small
      push_cast at small
      exact small)
    have cnt := balance ha (by omega : 0 < m) p hp N
    dsimp only at cnt
    dsimp only [F]
    omega
  constructor
  · intro N
    have le := card_filter_le (F N) (fun i => p ∣ a i)
    have n := b N
    change N ≤ 10*(F N).card
    omega
  · intro N len
    by_contra! miss
    have upper (i : ℕ) (hi : i ∈ F N) : a i ≤ m := by
      by_cases ip : 4 ≤ i
      · obtain ⟨loc,fr⟩ := mem_filter.mp hi
        exact (ha.2.2.2.2 i ip).2 ⟨by omega,fun j hj => miss j (hj.trans (mem_range.mp loc)),fr⟩
      exact (seed_bound ha (by omega : i < 4)).trans hm
    have inj := greedy_injective ha
    have count := mult_count (s := F N) inj m 1 (fun i hi =>
      ⟨positive ha i,upper i hi,one_dvd _⟩)
    rw [Nat.div_one] at count
    have pc := mult_count (s := (F N).filter fun i => p ∣ a i) inj m p (fun i hi =>
      ⟨positive ha i,upper i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    have cnt := b N
    omega

/-- The first 4m cells suffice for any odd prime exception. When
this prime is at least 11 the first 2m cells already suffice. -/
theorem deadline {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
    ∀ m p : ℕ, 1 < m → Odd m → p.Prime → 3 ≤ p →
      (K:ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 →
      (∃ i < 4*m, a i = m) ∧ (11 ≤ p → ∃ i < 2*m, a i = m) := by
  intro C K m p hm odd hp op small
  by_cases large : 7 ≤ m
  · have est := (abundance ha m p large hp small).2
    constructor
    · have b := (Nat.mul_le_mul_left (m/p) op).trans (Nat.div_mul_le_self m p)
      exact est _ (by omega)
    · intro h
      have b := (Nat.mul_le_mul_left (m/p) h).trans (Nat.div_mul_le_self m p)
      exact est _ (by omega)
  obtain ⟨k,hk⟩ := odd
  rcases (show m = 3 ∨ m = 5 by omega) with rfl|rfl
  · exact ⟨⟨1,by decide,ha.2.1⟩,fun _ => ⟨1,by decide,ha.2.1⟩⟩
  · exact ⟨⟨2,by decide,ha.2.2.1⟩,fun _ => ⟨2,by decide,ha.2.2.1⟩⟩

/-- Multiples even have positive lower density. In the same regime, each
prefix of length N ≥ 4m contains at least
N / (11*m*64*t^16) multiples. -/
theorem frequency {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let t := 8*(1+64*C)+2000
    let K : ℕ := 2000 * (64 * t^16)
    ∀ m p : ℕ, 7 ≤ m → p.Prime → 3 ≤ p →
      (K:ℝ) * (∑ q ∈ m.primeFactors.erase p, (q:ℝ)⁻¹) ≤ 1 →
      ∀ N : ℕ, 4*m ≤ N →
        N ≤ 11 * (m * (64*t^16*((range N).filter fun i => m ∣ a i).card)) := by
  intro C t K m p hm hp op small N len
  let L := ((range N).filter fun i => m ∣ a i).card
  let X := m*(64*t^16*L)
  let F := (range N).filter fun i => ∀ j < i,
    Adjacent (position j) (position i) → Nat.Coprime m (a j)
  let A := F.filter fun i => a i ≤ X
  let H := (range N).filter fun i => (t:ℝ) <
    ∏ p ∈ (a i).primeFactors, (1 + (Real.sqrt p)⁻¹)
  obtain ⟨many,est⟩ := abundance ha m p hm hp small
  have b := (Nat.mul_le_mul_left (m/p) op).trans (Nat.div_mul_le_self m p)
  obtain ⟨i,early,eq⟩ := est N (by omega)
  have hL : 0 < L :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr early,by rw [eq]⟩⟩
  have tp : 2000 ≤ t := by unfold t;omega
  have xp : 7 ≤ X :=
    hm.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have cover : (F \ A).card ≤ 8*H.card := by
    apply touches
    intro n h
    obtain ⟨fr,out⟩ := mem_sdiff.mp h
    obtain ⟨loc,ok⟩ := mem_filter.mp fr
    have large : X < a n := lt_of_not_ge fun e => out (mem_filter.mpr ⟨fr,e⟩)
    have npos : 4 ≤ n := by
      by_contra! z
      have := seed_bound ha z
      omega
    have few : ((range n).filter fun i => m ∣ a i).card ≤ L :=
      card_le_card (filter_subset_filter _ (range_mono (mem_range.mp loc).le))
    obtain ⟨j,lt,adj,heavy⟩ :=
      heavy_multiple ha npos hL (by omega : 1 ≤ t) (by omega : 0 < m) ok few large
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt.trans (mem_range.mp loc)),heavy⟩,adj⟩
  have hH : 2000*H.card ≤ 2*N :=
    (Nat.mul_le_mul_right _ tp).trans
      (tails C (Nat.le_ceil _) a ha N t (by unfold t;omega)).2
  have hA := mult_count (s := A) (greedy_injective ha)
    X 1 (fun i hi => ⟨positive ha i,(mem_filter.mp hi).2,one_dvd _⟩)
  rw [Nat.div_one] at hA
  have hF : N ≤ 10*F.card := many N
  have split := card_sdiff_add_card_eq_card (show A ⊆ F from filter_subset _ _)
  change N ≤ 11*X
  omega

/-- Only finitely many edges can be absent from the graph in which
two odd primes are joined if they divide a common label. -/
theorem large_pair {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
    let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
    ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q → K ≤ q →
      ∃ i < 4*(p*q), a i = p*q := by
  intro C K p q hp hq op lt big
  have hm := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)
  have odd := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  refine (deadline ha (p*q) p hm odd hp op ?_).1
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

lemma pairs (h : H1) {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (op : 3 ≤ p) (oq : 3 ≤ q) (ne : p ≠ q) :
    ∃ i, p ∣ a i ∧ q ∣ a i := by
  let C := ⌈Real.exp (3^34 * ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ ((3:ℝ)/2))⌉₊
  let K : ℕ := 2000 * (64 * (8*(1+64*C)+2000)^16)
  have ordered (u v : ℕ) (hu : u.Prime) (hv : v.Prime) (ou : 3 ≤ u) (lt : u < v) :
      ∃ i, u ∣ a i ∧ v ∣ a i := by
    rcases lt_or_ge v K with small|big
    · exact h a ha u v hu hv ou lt small
    obtain ⟨i,_,eq⟩ := large_pair ha u v hu hv ou lt big
    exact ⟨i,by rw [eq];exact Nat.dvd_mul_right _ _,by rw [eq];exact Nat.dvd_mul_left _ _⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ordered p q hp hq op lt
  obtain ⟨i,x,y⟩ := ordered q p hq hp oq gt
  exact ⟨i,y,x⟩

/-- A family closed under the majority operation realizes every clique.
Use three smaller sets obtained by deleting three different elements. -/
lemma together (left : H1) (right : H2) {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (size : 2 ≤ S.card) :
    ∃ n, ∀ p ∈ S, p ∣ a n := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le size with eq|big
    · obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp eq.symm
      obtain ⟨hp,op⟩ := pr p (by simp)
      obtain ⟨hq,oq⟩ := pr q (by simp)
      obtain ⟨i,di,dj⟩ := pairs left ha hp hq op oq ne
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
    obtain ⟨l,maj⟩ := right a ha i j k
    refine ⟨l,fun t ht => maj t (pr t ht).1 (pr t ht).2 ?_⟩
    by_cases tp : t = p
    · subst t
      exact Or.inr (Or.inl ⟨oj p (mem_erase.mpr ⟨pq,mp⟩),ok p (mem_erase.mpr ⟨pr',mp⟩)⟩)
    by_cases tq : t = q
    · subst t
      exact Or.inr (Or.inr ⟨ok q (mem_erase.mpr ⟨qr,mq⟩),oi q (mem_erase.mpr ⟨tp,mq⟩)⟩)
    exact Or.inl ⟨oi t (mem_erase.mpr ⟨tp,ht⟩),oj t (mem_erase.mpr ⟨tq,ht⟩)⟩

/-- The two conditions even imply coverage of odd integers with
arbitrary exponents. Attach two primes above the seed labels and
above m to ensure a large, noninitial witness. -/
theorem odd_values (left : H1) (right : H2) {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (m : ℕ) (hm : 1 < m) (odd : Odd m) : ∃ i, a i = m := by
  obtain ⟨u,bu,pu⟩ := Nat.exists_infinite_primes (m+8)
  obtain ⟨v,uv,pv⟩ := Nat.exists_infinite_primes (u+1)
  let S := insert v (insert u m.primeFactors)
  have base : m.primeFactors ⊆ S :=
    (subset_insert u _).trans (subset_insert v _)
  have pr (r : ℕ) (h : r ∈ S) : r.Prime ∧ 3 ≤ r := by
    rcases mem_insert.mp h with rfl|hx
    · exact ⟨pv,by omega⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨pu,by omega⟩
    have prime := Nat.prime_of_mem_primeFactors hx
    refine ⟨prime,?_⟩
    by_contra! lt
    have := prime.two_le
    have d : 2 ∣ m := (show r = 2 by omega) ▸ Nat.dvd_of_mem_primeFactors hx
    obtain ⟨t,ht⟩ := odd
    omega
  have two : 2 ≤ S.card :=
    one_lt_card_iff.mpr ⟨u,v,by simp [S],by simp [S],by omega⟩
  obtain ⟨n,hit⟩ := together left right ha S pr two
  have large := Nat.le_of_dvd (positive ha n) (hit u (by simp [S]))
  have late : 4 ≤ n := by
    by_contra! early
    have := seed_bound ha early
    omega
  by_contra! absent
  apply (show m < a n by omega).not_ge
  apply (ha.2.2.2.2 n late).2
  refine ⟨hm,fun i _ => absent i,?_⟩
  intro j hj adj
  by_contra bad
  obtain ⟨p,hp,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    (hit p (base (hp.mem_primeFactors d (by omega)))) e (adjacent_coprime ha hj adj)

theorem main : H1 → H2 → OMA.R_oeis_a257330_R2.H1 := by
  intro left right a h0 h1 h2 h3 greedy m hm odd _
  exact odd_values left right ⟨h0,h1,h2,h3,greedy⟩ m hm odd

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hs_prime q hq
      have hpq : p ≠ q := fun h => hp (h ▸ hq)
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        hpq ((hq_prime.eq_one_or_self_of_dvd p hdvd).resolve_left hp_prime.ne_one)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

lemma odd_product (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    obtain ⟨prime,large⟩ := hS p (mem_insert_self _ _)
    exact (prime.odd_of_ne_two (by omega)).mul (ih fun q hq => hS q (mem_insert_of_mem hq))

lemma realize_odd_set (h : OMA.R_oeis_a257330_R2.H1) {a : ℕ → ℕ} (ha : a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) : ∃ i, ∀ p ∈ S, p ∣ a i := by
  rcases eq_empty_or_nonempty S with rfl|⟨q,hq⟩
  · exact ⟨0,by simp⟩
  let m := ∏ p ∈ S, p
  have pos : 0 < m := prod_pos fun p hp => (hS p hp).1.pos
  have gt : 1 < m := (hS q hq).1.one_lt.trans_le
    (Nat.le_of_dvd pos (dvd_prod_of_mem (fun i => i) hq))
  obtain ⟨i,e⟩ := h a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 m gt
    (odd_product S hS) (squarefree_prod_primes S fun p hp => (hS p hp).1)
  exact ⟨i,fun p hp => by rw [e];exact dvd_prod_of_mem (fun i => i) hp⟩

theorem necessary (h : OMA.R_oeis_a257330_R2.H1) : H1 ∧ H2 := by
  constructor
  · unfold H1
    intro C K a ha p q hp hq op lt _
    obtain ⟨i,w⟩ := realize_odd_set h ha {p,q} (by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact ⟨hp,op⟩
      · exact ⟨hq,by omega⟩)
    exact ⟨i,w p (by simp),w q (by simp)⟩
  · intro a ha i j k
    let x := a i * a j * a k
    have pos : 0 < x := Nat.mul_pos (Nat.mul_pos (positive ha i) (positive ha j)) (positive ha k)
    obtain ⟨l,w⟩ := realize_odd_set h ha (x.primeFactors.erase 2) (by
      intro p hp
      obtain ⟨ne,mem⟩ := mem_erase.mp hp
      have pr := Nat.prime_of_mem_primeFactors mem
      exact ⟨pr,by have := pr.two_le;omega⟩)
    refine ⟨l,?_⟩
    intro p hp op hit
    refine w p (mem_erase.mpr ⟨by omega,hp.mem_primeFactors ?_ pos.ne'⟩)
    unfold x
    rw [hp.dvd_mul,hp.dvd_mul]
    tauto

end OMA.R_oeis_a257330_R2_H1_R1
