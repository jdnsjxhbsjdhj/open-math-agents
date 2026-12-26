import OMAStatements.S_oeis_a288993
import Mathlib

/-!
# A288993 via sparse translates and a three-carry certificate

The two overlap tests concern only pairs of translates of the individual
symbols of A288991. Their finite sets of shifts can be unrelated. A second
moment bound controls each symbol frequency from above, giving both sides
of the limiting density. Independently a 27-state transducer proves the
position bounds 3n ≤ a(n) ≤ 11n/2 for every positive n.
-/
-- Credit: @erubboli
namespace OMA.R_oeis_a288993_R2
open OMA.S_oeis_a288993 Filter Finset

/-- Arbitrarily large finite families of shifts with low pairwise overlap of ones. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ S : Finset ℕ, k ≤ S.card ∧
  ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (∑ t ∈ range n, (A (t+i+1) : ℝ) * A (t+j+1)) ≤ (((5-Real.sqrt 17)/4)^2 + ε) * n

/-- The corresponding independent packing test for zeros. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ S : Finset ℕ, k ≤ S.card ∧
  ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (∑ t ∈ range n, (1-(A (t+i+1) : ℝ)) * (1-(A (t+j+1) : ℝ))) ≤
      ((1-(5-Real.sqrt 17)/4)^2 + ε) * n

lemma pair (x y : ℕ) (t : List ℕ) : step (x :: y :: t) = step [x,y] ++ step t := by
  simp [step]

/-- An incomplete final pair is retained, not sent through the pair map yet. -/
lemma splitStep (l r : List ℕ) : step (l ++ r) = step l ++ step (l.drop (2*(l.length/2)) ++ r) := by
  match l with
  | [] => rfl
  | [x] => simp [step]
  | x :: y :: t =>
    rw [List.length_cons,List.length_cons,
        show 2*((t.length+1+1)/2) = 2*(t.length/2)+1+1 by omega]
    simp only [List.cons_append,List.drop_succ_cons]
    rw [pair x y (t ++ r),pair x y t,splitStep t r,List.append_assoc]

/- Charge two per letter against eleven per one. The same transitions
certify the opposite inequality by charging three per one against one
per letter. Only three unfinished pairs, each empty, 0, or 1, are needed.
The credit method is inspired by the six-stage argument of @Qwert-ly. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/reductions/oeis-a288993.R1.H2.R1.lean#L175-L342 (via LTS Wiki)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma bounds_four (l : List ℕ) (i : ℕ) :
    let u := ((step^[4]) l).take i
    2*u.length ≤ 7 + 11*u.sum ∧ 3*u.sum ≤ u.length := by
  let carry := fun z : Fin 3 => if z.val = 0 then ([] : List ℕ) else [z.val-1]
  let tail := fun u : List ℕ => u.drop (2*(u.length/2))
  let code := fun u : List ℕ => if (tail u).isEmpty then (0 : Fin 3) else
    if (tail u).headD 0 = 0 then 1 else 2
  let credit := fun (p q r : Fin 3) =>
    [7,4,10,10,4,10,4,4,10,7,4,10,10,4,10,4,4,10,13,4,10,13,4,10,4,4,13].getD
      (9*p.val+3*q.val+r.val) 0
  let run := fun (p q r : Fin 3) (w : List ℕ) =>
    step (carry r ++ step (carry q ++ step (carry p ++ w)))
  let good := fun (d : ℕ) (u : List ℕ) => 2*u.length ≤ d + 11*u.sum ∧ 3*u.sum ≤ u.length
  let check := fun (p q r : Fin 3) (b : List ℕ) =>
    let x := carry p ++ b
    let y := carry q ++ step x
    let z := carry r ++ step y
    let w := step z
    tail x = carry (code x) ∧ tail y = carry (code y) ∧ tail z = carry (code z) ∧
      2*w.length + credit (code x) (code y) (code z) ≤ credit p q r + 11*w.sum ∧
      (∀ i : Fin (w.length+1), good (credit p q r) (w.take i.val))
  have cert : ∀ p q r : Fin 3, check p q r [0,0,1,0] ∧ check p q r [0,0,1] ∧
      check p q r [0,0,0] ∧ check p q r [] := by
    unfold check good credit code tail carry
    decide +kernel
  have checkBlock (p q r : Fin 3) (a b : ℕ) : check p q r (step [a,b]) := by
    obtain ⟨h,g,f,e⟩ := cert p q r
    rcases a with _|_|a <;> rcases b with _|_|b <;> first | exact h | exact g | exact f | exact e
  have advance (p q r : Fin 3) (b t : List ℕ) (hc : check p q r b)
      (rest : ∀ (p' q' r' : Fin 3) (j : ℕ), good (credit p' q' r') ((run p' q' r' t).take j))
      (j : ℕ) : good (credit p q r) ((run p q r (b ++ t)).take j) := by
    let x := carry p ++ b
    let y := carry q ++ step x
    let z := carry r ++ step y
    obtain ⟨ex,ey,ez,cost,prefixes⟩ := hc
    have split : run p q r (b ++ t) = step z ++ run (code x) (code y) (code z) t := by
      unfold run
      rw [← List.append_assoc,splitStep x t,← List.append_assoc,splitStep y,
          ← List.append_assoc,splitStep z]
      change step z ++ step (tail z ++ step (tail y ++ step (tail x ++ t))) = _
      rw [ex,ey,ez]
    rw [split]
    by_cases short : j ≤ (step z).length
    · rw [List.take_append_of_le_length short]
      exact prefixes ⟨j,by exact Nat.lt_succ_of_le short⟩
    rw [List.take_append,List.take_of_length_le (by omega : (step z).length ≤ j)]
    have whole : good (credit p q r) (step z) := by
      have h := prefixes ⟨(step z).length, Nat.lt_succ_self _⟩
      change good _ ((step z).take (step z).length) at h
      simpa using h
    have h := rest (code x) (code y) (code z) (j - (step z).length)
    change 2*(step z).length + credit (code x) (code y) (code z) ≤ credit p q r + 11*(step z).sum at cost
    unfold good at h whole ⊢
    rw [List.length_append,List.sum_append]
    omega
  have empty (p : Fin 3) : step (carry p) = [] := by unfold carry; split <;> rfl
  have all (w : List ℕ) : ∀ (p q r : Fin 3) (j : ℕ),
      good (credit p q r) ((run p q r (step w)).take j) := by
    induction w using List.twoStepInduction with
    | nil => intro p q r j; simp [good,run,step,empty]
    | singleton a => intro p q r j; simp [good,run,step,empty]
    | cons_cons a b w ih _ =>
      intro p q r j
      rw [pair]
      exact advance p q r _ _ (checkBlock p q r a b) ih j
  exact all l 0 0 0 i

-- Prefix stabilization and counting adapted from @Qwert-ly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/reductions/oeis-a288993.R1.H2.R1.lean#L28-L142 (via LTS Wiki)
lemma step_chain (l : List ℕ) (p : ℕ) (hp : p ≤ 1) :
    List.IsChain (fun a b => a+b ≤ 1) (p :: step l) := by
  induction l using List.twoStepInduction generalizing p with
  | nil => simp [step]
  | singleton => simp [step]
  | cons_cons x y t ih _ =>
    rw [pair]
    rcases x with _|_|x <;> rcases y with _|_|y <;>
      simp [step,List.isChain_cons_cons,hp,ih 0 (by decide),ih 1 (by decide),ih p hp]

lemma growth (l : List ℕ) (h : List.IsChain (fun a b => a+b ≤ 1) l) :
    3*(l.length/2) ≤ (step l).length := by
  induction l using List.twoStepInduction with
  | nil => simp [step]
  | singleton => simp [step]
  | cons_cons x y t ih _ =>
    have xy : x+y ≤ 1 := (List.isChain_cons_cons.mp h).1
    have g := ih h.tail.tail
    rw [pair,List.length_append,List.length_cons,List.length_cons]
    rcases (show (x=0 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) by omega) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [step] <;> omega

lemma stabilized (n k : ℕ) (hn : n ≤ k) :
    ((step^[k] [0,0]).take n).length = n ∧
    ((step^[k] [0,0]).take n).sum = ∑ i ∈ range n, A (i+1) := by
  let W := fun k => step^[k] [0,0]
  have next (j : ℕ) : W (j+1) = step (W j) := Function.iterate_succ_apply' _ _ _
  have long (j : ℕ) : j+2 ≤ (W j).length := by
    induction j with
    | zero => decide
    | succ j ih =>
      have good : List.IsChain (fun a b => a+b ≤ 1) (W j) := by
        cases j with
        | zero => simp [W,List.isChain_cons_cons]
        | succ j => rw [next]; exact (step_chain _ 0 (by decide)).tail
      rw [next]
      have g := growth _ good
      by_cases h : j=1
      · subst j; decide
      omega
  have nested (j : ℕ) : ∃ r, W (j+1) = W j ++ r := by
    induction j with
    | zero => exact ⟨[1,0],rfl⟩
    | succ j ih =>
      obtain ⟨r,hr⟩ := ih
      rw [next (j+1),hr,splitStep,← next j,hr]
      exact ⟨_,rfl⟩
  have later (i : ℕ) (hi : i ≤ k) : ∃ r, W k = W i ++ r := by
    clear hn
    induction k,hi using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ j _ ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := nested j
      exact ⟨u++v,by rw [hv,hu,List.append_assoc]⟩
  change ((W k).take n).length = n ∧ ((W k).take n).sum = _
  refine ⟨by rw [List.length_take,min_eq_left (by have := long k; omega)],?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨r,hr⟩ := later (n+1) hn
    have li : n < (W (n+1)).length := by have := long (n+1); omega
    have same : (W k)[n]? = some (A (n+1)) := by
      change (W k)[n]? = some ((W (n+1)).getD (n+1-1) 0)
      rw [hr,List.getElem?_append_left li,Nat.add_sub_cancel,
          List.getD_eq_getElem _ _ li,List.getElem?_eq_getElem li]
    rw [List.take_add_one,same,List.sum_append,ih (by omega),sum_range_succ]
    simp

lemma counts (n : ℕ) :
    2*n ≤ 7+11*(∑ i ∈ range n, A (i+1)) ∧ 3*(∑ i ∈ range n, A (i+1)) ≤ n := by
  have q := bounds_four (step^[n] [0,0]) n
  obtain ⟨len,sum⟩ := stabilized n (4+n) (by omega)
  rw [Function.iterate_add_apply] at len sum
  simpa only [len,sum] using q

lemma bit (n : ℕ) : A (n+1) ≤ 1 := by
  have c := step_chain (step^[n] [0,0]) 0 (by decide)
  have b : ∀ x ∈ 0 :: step (step^[n] [0,0]), x ≤ 1 := by
    generalize step (step^[n] [0,0]) = l at c ⊢
    suffices q : ∀ p : ℕ, p ≤ 1 → List.IsChain (fun a b => a+b ≤ 1) (p::l) →
        ∀ x ∈ p :: l, x ≤ 1 from q _ (by decide) c
    clear c
    induction l with
    | nil => simp
    | cons y l ih =>
      intro p hp hc x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · exact hp
      obtain ⟨h,hc'⟩ := List.isChain_cons_cons.mp hc
      exact ih y (by omega) hc' x mem
  unfold A
  rw [Function.iterate_succ_apply',Nat.add_sub_cancel]
  by_cases h : n < (step (step^[n] [0,0])).length
  · rw [List.getD_eq_getElem _ _ h]
    exact b _ (List.mem_cons_of_mem _ (List.getElem_mem h))
  · simp [List.getD,List.getElem?_eq_none (by omega : (step (step^[n] [0,0])).length ≤ n)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/reductions/oeis-a288993.R1.H2.R1.lean#L344-L378 (via LTS Wiki)
lemma at_one (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range (a n), A (i+1)) = n ∧ 3*n ≤ a n ∧ 2*a n ≤ 11*n := by
  let hit := fun k : ℕ => 0 < k ∧ A k = 1
  have total (k : ℕ) : Nat.count hit (k+1) = ∑ i ∈ range k, A (i+1) := by
    induction k with
    | zero => simp [Nat.count_one,hit]
    | succ k ih =>
      rw [Nat.count_succ,ih,sum_range_succ]
      have := bit k
      simp only [hit, Nat.succ_pos, true_and]
      split <;> omega
  have inf : (Set.ofPred hit).Infinite := by
    intro finite
    let k := 11*finite.toFinset.card + 8
    have h := Nat.count_le_card finite (k+1)
    rw [total] at h
    have g := (counts k).1
    unfold k at h g
    omega
  have h : hit (a n) := Nat.nth_mem_of_infinite inf (n-1)
  have c : Nat.count hit (a n) = n-1 := Nat.count_nth_of_infinite inf (n-1)
  have s : (∑ i ∈ range (a n), A (i+1)) = n := by
    rw [← total,Nat.count_succ,if_pos h,c]; omega
  have g := (counts (a n-1)).1
  rw [← total,Nat.sub_add_cancel h.1,c] at g
  have e := (counts (a n)).2
  rw [s] at e
  exact ⟨s,e,by omega⟩

/-- A sparse second moment bound. The n positions are sampled with
one copy per translate. The diagonal cost is at most |S| n. -/
lemma second_moment (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (S : Finset ℕ) (n : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (overlap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ t ∈ range n, f (t+i) * f (t+j)) ≤ b*n) :
    (∑ t ∈ range n, (∑ i ∈ S, f (t+i))^2) ≤ (S.card:ℝ)^2 * b * n + S.card*n := by
  have one (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      (∑ t ∈ range n, f (t+i)*f (t+j)) ≤ b*n + if i=j then (n:ℝ) else 0 := by
    by_cases eq : i=j
    · subst j
      rw [if_pos rfl]
      have h : (∑ t ∈ range n, f (t+i)*f (t+i)) ≤ ∑ _t ∈ range n, (1:ℝ) := by
        apply sum_le_sum
        intro t _
        exact (mul_le_mul (hf _).2 (hf _).2 (hf _).1 zero_le_one).trans_eq (one_mul _)
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · simpa only [if_neg eq,add_zero] using overlap i hi j hj eq
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ t ∈ range n, f (t+i)*f (t+j) := by
      simp_rw [sq,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (b*n + if i=j then (n:ℝ) else 0) :=
      sum_le_sum fun i hi => sum_le_sum (one i hi)
    _ = _ := by
      have row (i : ℕ) (hi : i ∈ S) :
          (∑ j ∈ S, (b*n + if i=j then (n:ℝ) else 0)) = (S.card:ℝ)*(b*n) + n := by
        rw [sum_add_distrib,sum_ite_eq,if_pos hi,sum_const,nsmul_eq_mul]
      rw [sum_congr rfl row,sum_const,nsmul_eq_mul]
      ring

lemma packing_upper (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (d : ℝ) (hd : 0 < d)
    (pack : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ S : Finset ℕ, k ≤ S.card ∧
      ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        (∑ t ∈ range n, f (t+i) * f (t+j)) ≤ (d^2 + ε) * n)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ t ∈ range n, f t) ≤ (d+ε)*n := by
  let η := d*ε/2
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (1/η)
  obtain ⟨S,size,hS⟩ := pack η hp k
  let M : ℝ := S.card
  have big : 1 < M*η := (div_lt_iff₀ hp).mp (hk.trans_le (by unfold M; exact_mod_cast size))
  have hm : 0 < M := pos_of_mul_pos_left (by linarith : 0 < M*η) hp.le
  let C : ℝ := ∑ i ∈ S, (i:ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/ε)
  filter_upwards [hS,eventually_ge_atTop N] with n overlap hn
  have bound : 2*C ≤ n*ε := ((div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hn))).le
  let F := ∑ t ∈ range n, f t
  let g := fun t : ℕ => ∑ i ∈ S, f (t+i)
  have low : M*(F-C) ≤ ∑ t ∈ range n, g t := by
    have single (i : ℕ) (hi : i ∈ S) : F-C ≤ ∑ t ∈ range n, f (t+i) := by
      have head : (∑ t ∈ range i, f t) ≤ (i:ℝ) := by
        simpa using (sum_le_sum (s := range i) fun t _ => (hf t).2)
      have pre : F ≤ ∑ t ∈ range (i+n), f t :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun t _ _ => (hf t).1)
      rw [sum_range_add] at pre
      have cost : (i:ℝ) ≤ C := single_le_sum (f := fun i : ℕ => (i:ℝ)) (fun _ _ => by positivity) hi
      simp_rw [Nat.add_comm _ i]
      linarith
    have h := sum_le_sum single
    rw [sum_const,nsmul_eq_mul,sum_comm] at h
    exact h
  have high : (∑ t ∈ range n, (g t)^2) ≤ M^2 * (d^2+η) * n + M*n :=
    second_moment f hf S n _ (by positivity) overlap
  have compare : 2*d*M*(∑ t ∈ range n, g t) - (n:ℝ)*(d*M)^2 ≤ ∑ t ∈ range n, (g t)^2 := by
    have h : (∑ t ∈ range n, (2*d*M*g t - (d*M)^2)) ≤ ∑ t ∈ range n, (g t)^2 :=
      sum_le_sum fun t _ => by nlinarith [sq_nonneg (g t - d*M)]
    rwa [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at h
  have edge := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ d*M^2)
  have diag := mul_le_mul_of_nonneg_right big.le (by positivity : 0 ≤ M*(n:ℝ))
  have first := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*d*M)
  change F ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d*M^2)
  unfold η at high diag
  linarith only [edge,diag,first,high,compare]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288993.main := by
  intro ones zeros
  let d := (5-Real.sqrt 17)/4
  let m := (5+Real.sqrt 17)/2
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have pos := Real.sqrt_nonneg 17
  have lo : 4.56 ≤ m := by unfold m; nlinarith
  have hi : m < 4.57 := by unfold m; nlinarith
  have dm : d*m = 1 := by unfold d m; nlinarith
  have hd : 1/5 < d := by unfold d; unfold m at hi; linarith
  have hd' : 0 < 1-d := by unfold d; unfold m at lo; linarith
  have band (n : ℕ) (hn : 1 ≤ n) : (3:ℝ)*n ≤ a n ∧ 2*(a n:ℝ) ≤ 11*n := by
    exact_mod_cast (at_one n hn).2
  refine ⟨m,lo,hi,?_,?_⟩
  · have bit' (t : ℕ) : (A (t+1) : ℝ) ≤ 1 := by exact_mod_cast bit t
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have h1 := packing_upper (fun t => (A (t+1):ℝ)) (fun t => ⟨by positivity,bit' t⟩)
      d (by linarith) ones (ε/40) (by positivity)
    have h0 := packing_upper (fun t => 1-(A (t+1):ℝ))
      (fun t => ⟨sub_nonneg.mpr (bit' t),sub_le_self _ (by positivity)⟩)
      (1-d) hd' zeros (ε/40) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h1.and h0)
    refine ⟨N+1,fun n hn => ?_⟩
    have positive : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨sum,size,_⟩ := at_one n (by omega)
    have cnt : (∑ t ∈ range (a n), (A (t+1):ℝ)) = n := by exact_mod_cast sum
    obtain ⟨u,v⟩ := hN (a n) (by omega)
    rw [cnt] at u
    rw [sum_sub_distrib,cnt,sum_const,card_range,nsmul_eq_mul,mul_one] at v
    have ratio := (band n (by omega)).2
    have e1 := mul_le_mul_of_nonneg_left ratio hε.le
    have e2 := mul_lt_mul_of_pos_right hd (mul_pos positive hε)
    rw [Real.dist_eq,div_sub' positive.ne',abs_div,abs_of_pos positive,div_lt_iff₀ positive]
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ d)
    rw [← abs_of_pos (show 0 < d by linarith),← abs_mul,abs_lt]
    rw [abs_of_pos (show 0 < d by linarith)]
    constructor <;> linarith only [u,v,e1,e2,congrArg (fun z : ℝ => (n:ℝ)*z) dm]
  · intro n hn
    have positive : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨x,y⟩ := band n hn
    have low : (3:ℝ) ≤ (a n:ℝ)/n := (le_div_iff₀ positive).mpr x
    have high : (a n:ℝ)/n ≤ 5.5 := (div_le_iff₀ positive).mpr (by linarith)
    constructor <;> linarith

end OMA.R_oeis_a288993_R2
