import OMAReductions.R_oeis_a329423_R1

/-!
# A329423. Density one of the labels and a criterion for composite coverage

-- Credit: @AvPrince26

For every legal walk and every K > 0, eventually fewer than n/K of the
numbers below n are absent from the first n labels. This statement does
not assume that all positions are visited.

The distance argument from PR #329467 shows that prime turns have
density zero. Cap the position relative to any interval [a,a+n] at
n+D. Each right jump of length at least D starting in the interval
adds at least D to this quantity. Only prime jumps decrease it.
The other right jumps use distinct labels below D. This bounds visits
to an interval uniformly in a. If any right jump reaches length n,
every still missing smaller composite must have been blocked by
a visit to one interval of width n. Otherwise the only labels at
least n are prime.

Consequently any bounded family of increasing affine functions with
nonnegative integer coefficients takes values simultaneously among
observed labels at arbitrarily large arguments. In particular every
positive integer is the gcd of two observed labels.

It suffices to establish two closure properties. Both remain open.
The trace argument adapts Air-crypto's construction from R1.
-/

namespace OMA.R_oeis_a329423_R1_H3_R1
open OMA.S_oeis_a329423

/-- An even gcd greater than two occurs as a label. -/
def H1 : Prop :=
  ∀ x l : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) →
    ∀ i j d : ℕ, 1 < d → (l i).gcd (l j) = 2*d → ∃ t, l t = 2*d

/-- If twice an odd composite occurs then the composite itself occurs. -/
def H2 : Prop :=
  ∀ x l : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) →
    ∀ d : ℕ, 1 < d → ¬ d.Prime → ¬ 2 ∣ d → (∃ i, l i = 2*d) → ∃ j, l j = d

-- Source: https://github.com/AvPrince26/open-math-agents/blob/a68b4e2de480b6dc0c4780d9038f1d6bb1b8c9be/reductions/oeis-a329423.R2.lean
open Filter Real in
lemma thin (L K B : ℕ) (hk : 0 < K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B < n ∧ L * (K*n).primeCounting < n := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le
    (show (0:ℝ) < 1 by norm_num))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max X (B:ℝ)) (exp (L * (log 4 + 1) * K)))
  refine ⟨N,?_⟩
  intro n hn
  have big := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
  obtain ⟨hnb,hex⟩ := max_lt_iff.mp big
  obtain ⟨hxn,hbn⟩ := max_lt_iff.mp hnb
  have hn0 : (0:ℝ) < n := (Nat.cast_nonneg B).trans_lt hbn
  have hmk : (n:ℝ) ≤ ((K*n:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ K*n by simpa using Nat.mul_le_mul_right n hk)
  have hc := hX ((K*n:ℕ):ℝ) (hxn.le.trans hmk)
  rw [Nat.floor_natCast] at hc
  have lg := (lt_log_iff_exp_lt (hn0.trans_le hmk)).mpr (hex.trans_le hmk)
  have pos : 0 < log ((K*n:ℕ):ℝ) := by
    have := Real.log_pos (show (1:ℝ) < 4 by norm_num)
    exact lt_of_le_of_lt (by positivity) lg
  refine ⟨by exact_mod_cast hbn,?_⟩
  have bound : (L:ℝ) * (↑(K*n).primeCounting : ℝ) < n := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg L))
    rw [← mul_div_assoc,div_lt_iff₀ pos]
    calc
      _ = (n:ℝ) * (L * (log 4 + 1) * K) := by push_cast; ring
      _ < _ := (mul_lt_mul_of_pos_left lg hn0)
  exact_mod_cast bound

-- Credit: @Air-crypto for bounded_composite and composite_bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/388643dba9f8a20745f4367b0f975c84d38d00f3/reductions/oeis-a329423.R1.lean (via LTS Wiki)
private theorem bounded_composite (position label : ℕ → ℕ) (t : ℕ) :
    ∃ d, available position label t d ∧ ¬ d.Prime ∧ d ≤ 4*t + 6 := by
  let A := (Finset.range t).image label
  let B := (Finset.range (t+1)).image fun i => position i - position t
  let C := (Finset.range (2*t+2)).image fun j => 2*j+4
  have hA : A.card ≤ t := Finset.card_image_le.trans (by simp)
  have hB : B.card ≤ t+1 := Finset.card_image_le.trans (by simp)
  have hC : C.card = 2*t+2 := by
    dsimp [C]
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    change 2*i+4 = 2*j+4 at h
    omega
  have hsub : ¬C ⊆ A ∪ B := by
    intro h
    have hc := Finset.card_le_card h
    have hab : (A ∪ B).card ≤ A.card+B.card := Finset.card_union_le _ _
    omega
  obtain ⟨d, hd, hused⟩ := Finset.not_subset.mp hsub
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  have hj' := Finset.mem_range.mp hj
  have np : ¬ (2*j+4).Prime := by
    intro h
    have hd : 2 ∣ 2*j+4 := ⟨j+2, by omega⟩
    rcases (Nat.dvd_prime h).mp hd with e | e <;> omega
  refine ⟨2*j+4, ?_, np, by omega⟩
  simp only [available, nextPosition, if_neg np]
  refine ⟨by omega, ?_, by omega, ?_⟩
  · intro i hi he
    exact hused (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr hi, he⟩))
  · intro i hi he
    exact hused (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (by omega), by omega⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/388643dba9f8a20745f4367b0f975c84d38d00f3/reductions/oeis-a329423.R1.lean (via LTS Wiki)
private theorem composite_bound {p l : ℕ → ℕ} {t : ℕ}
    (hl : greedyChoice p l t) (np : ¬ (l t).Prime) : l t ≤ 4*t+6 := by
  obtain ⟨d, hd, _, hbound⟩ := bounded_composite p l t
  have h := hl.2
  rw [if_neg np] at h
  exact (h.2 d hd).trans hbound

section
variable {x l : ℕ → ℕ} (x0 : x 0 = 1) (l0 : l 0 = 1)
  (step : ∀ i, x (i+1) = nextPosition (x i) (l i))
  (rule : ∀ i, greedyChoice x l (i+1))

include rule in
lemma fresh_label : Function.Injective l := by
  have neq (i j : ℕ) (lt : i < j) : l i ≠ l j := by
    cases j with
    | zero => omega
    | succ k => exact (rule k).1.2.1 i lt
  intro i j eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (neq i j lt eq).elim
  · rfl
  · exact (neq j i gt eq.symm).elim

include x0 l0 step rule in
lemma visited : (∀ t, 0 < x t) ∧ Function.Injective x := by
  have start : x 1 = 2 := by rw [step 0,x0,l0]; decide
  have neq (i j : ℕ) (lt : i < j) : x i ≠ x j := by
    cases j with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rw [show i = 0 by omega,x0,start]; decide
      | succ k =>
        rw [step]
        exact (rule k).1.2.2.2 i (by omega)
  constructor
  · intro t
    match t with
    | 0 => omega
    | 1 => omega
    | k+2 =>
      rw [step]
      exact (rule k).1.2.2.1
  · intro i j eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (neq i j lt eq).elim
    · rfl
    · exact (neq j i gt eq.symm).elim

include x0 l0 step rule in
lemma distance (n : ℕ) :
    (∑ i ∈ Finset.range n, if (l i).Prime then l i else 0) + x n ≤
      2*n*n + 4*n + 1 := by
  have pos := (visited x0 l0 step rule).1
  induction n with
  | zero => simp [x0]
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2*(n+1)*(n+1)+4*(n+1)+1 =
      (2*n*n+4*n+1)+(4*n+6) by ring]
    have h := pos (n+1)
    rw [step] at h ⊢
    unfold nextPosition at h ⊢
    by_cases pr : (l n).Prime
    · simp only [if_pos pr] at h ⊢
      omega
    · have bound : l n ≤ 4*n+6 := by
        cases n with
        | zero => omega
        | succ k => exact composite_bound (rule k) pr
      simp only [if_neg pr]
      omega

include x0 l0 step rule in
lemma rare (C L n : ℕ)
    (large : 4*L*(C+1) < n) (few : 4*L*(32*L*n).primeCounting < n) :
    L*((Finset.range n).filter fun i => (l i).Prime ∨ l i ≤ C).card < n := by
  let A := (Finset.range n).filter fun i => (l i).Prime ∨ l i ≤ C
  let J := (Finset.range n).filter fun i => (l i).Prime ∧ 32*L*n < l i
  have hn : 0 < n := by omega
  have budget : (32*L*n)*J.card ≤ 2*n*n+4*n+1 := by
    calc
      _ = ∑ _i ∈ J, 32*L*n := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ J, if (l i).Prime then l i else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        rw [if_pos h.1]
        exact h.2.le
      _ ≤ ∑ i ∈ Finset.range n, if (l i).Prime then l i else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := le_trans (Nat.le_add_right _ _) (distance x0 l0 step rule n)
  have tail : 4*L*J.card ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*n by omega)
    nlinarith only [budget,Nat.mul_le_mul_left n (show 1 ≤ n by omega),hn]
  have sub : A.image l ⊆ (Finset.range (C+1) ∪ (32*L*n).primesLE) ∪ J.image l := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ir,h⟩ := Finset.mem_filter.mp hi
    by_cases small : l i ≤ C
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    have pr := h.resolve_right small
    by_cases below : l i ≤ 32*L*n
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primesLE.mpr ⟨below,pr⟩))
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨ir,pr,by omega⟩,rfl⟩)
  have card : A.card ≤ C+1+(32*L*n).primeCounting+J.card := by
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h := le.trans (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
    rw [Finset.card_image_of_injective _ (fresh_label rule),Finset.card_range,
      Nat.primesLE_card_eq_primeCounting] at h
    exact h
  change L*A.card < n
  nlinarith only [large,few,tail,Nat.mul_le_mul_left L card]

include step in
lemma clipped (a w D n : ℕ) :
    D*((Finset.range n).filter fun i => a ≤ x i ∧ x i ≤ a+w ∧
        ¬(l i).Prime ∧ D ≤ l i).card ≤
    min (x n-a) (w+D) + (w+D)*((Finset.range n).filter fun i => (l i).Prime).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert,step,nextPosition]
    by_cases h : (l n).Prime
    · simp [h,Finset.card_insert_of_notMem,Finset.mem_filter,Nat.mul_succ]
      have := Nat.min_le_right (x n-a) (w+D)
      omega
    · by_cases inside : a ≤ x n ∧ x n ≤ a+w ∧ D ≤ l n
      · simp only [h,not_false_eq_true,and_true,if_false,if_true,inside]
        rw [Finset.card_insert_of_notMem (by simp),Nat.mul_succ]
        omega
      · simp only [h,not_false_eq_true,true_and,if_false,inside]
        omega

include step rule in
lemma local_count (a w D n : ℕ) :
    D*((Finset.range n).filter fun i => a ≤ x i ∧ x i ≤ a+w).card ≤
    D*D + (w+2*D)*(((Finset.range n).filter fun i => (l i).Prime).card + 1) := by
  let I := Finset.range n
  let U := I.filter fun i => a ≤ x i ∧ x i ≤ a+w
  let P := I.filter fun i => (l i).Prime
  let S := I.filter fun i => l i < D
  let J := I.filter fun i => a ≤ x i ∧ x i ≤ a+w ∧ ¬(l i).Prime ∧ D ≤ l i
  have sm : S.card ≤ D := by
    have sub : S.image l ⊆ Finset.range D := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ (fresh_label rule),Finset.card_range] at this
  have sub : U ⊆ S ∪ P ∪ J := by
    intro i hi
    obtain ⟨hi,lo,up⟩ := Finset.mem_filter.mp hi
    by_cases small : l i < D
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,small⟩))
    by_cases prime : (l i).Prime
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,prime⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,lo,up,prime,by omega⟩)
  have size : U.card ≤ D+P.card+J.card := by
    have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    exact b.trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right sm _)) _)
  have hc : D*J.card ≤ min (x n-a) (w+D) + (w+D)*P.card := clipped step a w D n
  change D*U.card ≤ D*D+(w+2*D)*(P.card+1)
  nlinarith only [Nat.mul_le_mul_left D size,hc,Nat.min_le_right (x n-a) (w+D),Nat.zero_le D]

include l0 rule in
lemma missing (n : ℕ) (hn : 2 ≤ n) :
    let I := Finset.range n
    let H := I \ I.image l
    H.card ≤ (I.filter fun i => (l i).Prime).card ∨
    ∃ a : ℕ, H.card ≤ 2 + n.primeCounting +
      (I.filter fun i => a ≤ x i ∧ x i ≤ a+n).card := by
  intro I H
  by_cases large : ∃ t ∈ I, ¬ (l t).Prime ∧ n ≤ l t
  · right
    obtain ⟨t,ht,np,big⟩ := large
    have nz : t ≠ 0 := by intro eq; rw [eq,l0] at big; omega
    have g : greedyChoice x l t := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
      rw [hk]
      exact rule k
    have prefer := g.2
    rw [if_neg np] at prefer
    let U := I.filter fun i => x t ≤ x i ∧ x i ≤ x t+n
    let diff (i : ℕ) := x i - x t
    have sub : H ⊆ (Finset.range 2 ∪ n.primesLE) ∪ U.image diff := by
      intro c hc
      obtain ⟨cn,new⟩ := Finset.mem_sdiff.mp hc
      have low := Finset.mem_range.mp cn
      by_cases small : c < 2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr small))
      by_cases pr : c.Prime
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primesLE.mpr ⟨low.le,pr⟩))
      have back : ∃ i ≤ t, x i = x t + c := by
        by_contra! h
        have av : available x l t c := by
          refine ⟨by omega,?_,?_⟩
          · intro i hi eq
            exact new (Finset.mem_image.mpr
              ⟨i,Finset.mem_range.mpr (hi.trans (Finset.mem_range.mp ht)),eq⟩)
          · rw [nextPosition,if_neg pr]
            exact ⟨by omega,h⟩
        exact (not_le_of_gt (low.trans_le big)) (prefer.2 c av)
      obtain ⟨i,hi,eq⟩ := back
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt hi (Finset.mem_range.mp ht)),by omega,by omega⟩,
        by unfold diff; omega⟩
    refine ⟨x t,?_⟩
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h := le.trans (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
    rwa [Finset.card_range,Nat.primesLE_card_eq_primeCounting] at h
  · left
    let P := I.filter fun i => (l i).Prime
    have sub : I.image l \ I ⊆ P.image l := by
      intro z hz
      obtain ⟨mem,notmem⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
      have pr : (l i).Prime := by
        by_contra np
        exact large ⟨i,hi,np,le_of_not_gt (fun ls => notmem (Finset.mem_range.mpr ls))⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,pr⟩,rfl⟩
    have eq : H.card = (I.image l \ I).card :=
      Finset.card_sdiff_comm (Finset.card_image_of_injective I (fresh_label rule)).symm
    rw [eq]
    exact (Finset.card_le_card sub).trans Finset.card_image_le

include x0 l0 step rule in
lemma holes_small (K : ℕ) (hk : 0 < K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      K*((Finset.range n) \ (Finset.range n).image l).card < n := by
  let L := 8*K*(8*K+2)
  have hl : 8*K ≤ L := by
    unfold L
    nlinarith
  obtain ⟨N,hN⟩ := thin (4*L) (32*L) (4*L) (by omega)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨big,few⟩ := hN n hn
  let P := ((Finset.range n).filter fun i => (l i).Prime).card
  have large : 4*L*(0+1) < n := by simpa using big
  have small : L*P < n := by
    have r := rare x0 l0 step rule 0 L n large few
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Finset.card_le_card (Finset.monotone_filter_right _ (fun i _ h => Or.inl h)))) r
  have pi : 4*K*n.primeCounting < n := by
    have le : n ≤ 32*L*n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ 32*L by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.monotone_primeCounting le)) few
  have uniform (a : ℕ) :
      2*K*((Finset.range n).filter fun i => a ≤ x i ∧ x i ≤ a+n).card ≤ n := by
    let D := n / (4*K)
    have pos : 0 < D := Nat.div_pos (by omega) (by omega)
    have lo : 4*K*D ≤ n := Nat.mul_div_le n _
    have hi : n ≤ 8*K*D := by
      have up : n < (D+1)*(4*K) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
      nlinarith only [up,Nat.mul_le_mul_left K pos]
    let V := ((Finset.range n).filter fun i => a ≤ x i ∧ x i ≤ a+n).card
    have occ : V ≤ D+(8*K+2)*(P+1) := by
      apply Nat.le_of_mul_le_mul_left _ pos
      have b : D*V ≤ D*D + (n+2*D)*(P+1) := local_count step rule a n D n
      have top : n+2*D ≤ D*(8*K+2) := by nlinarith only [hi]
      nlinarith only [b,Nat.mul_le_mul_right (P+1) top]
    change 2*K*V ≤ n
    have e : 8*K*(8*K+2)*(P+1) ≤ 2*n := by
      change L*(P+1) ≤ 2*n
      rw [Nat.mul_succ]
      omega
    nlinarith only [Nat.mul_le_mul_left K occ,lo,e]
  rcases missing l0 rule n (by omega) with pm|⟨a,ma⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) pm) small
  · nlinarith only [Nat.mul_le_mul_left K ma,pi,uniform a,show 8*K ≤ n by omega]

/- All affine forms with positive slope and bounded nonnegative coefficients
are simultaneously observed at arbitrarily large arguments. -/
include x0 l0 step rule in
lemma affine_block (M B : ℕ) :
    ∃ u : ℕ, B < u ∧ ∀ a b : ℕ, 0 < a → a ≤ M → b ≤ M → ∃ t, l t = a*u+b := by
  let m := M+1
  have pm : 0 < m := Nat.succ_pos M
  obtain ⟨N,hN⟩ := holes_small x0 l0 step rule (4*m*(m*m))
    (Nat.mul_pos (Nat.mul_pos (by decide) pm) (Nat.mul_pos pm pm))
  let W := N+B+1
  let n := 4*m*W
  have pw : 0 < W := by unfold W; omega
  have le : W ≤ n := by
    simpa [n] using Nat.mul_le_mul_right W (show 1 ≤ 4*m by omega)
  let H := Finset.range n \ (Finset.range n).image l
  let pairs := (Finset.range m ×ˢ Finset.range m) ×ˢ H
  let solve (abz : (ℕ × ℕ) × ℕ) := (abz.2-abz.1.2)/abz.1.1 - W
  have small : (pairs.image solve).card < (Finset.range W).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    simp only [pairs,Finset.card_product,Finset.card_range]
    apply Nat.lt_of_mul_lt_mul_left (a := 4*m)
    rw [← Nat.mul_assoc]
    exact hN n (by unfold W at le; omega)
  obtain ⟨j,hj,hole⟩ := Finset.not_subset.mp (fun h => small.not_ge (Finset.card_le_card h))
  have jW := Finset.mem_range.mp hj
  refine ⟨W+j,by unfold W; omega,?_⟩
  intro a b pa ha hb
  by_contra! no
  have lt : a*(W+j)+b < n := by
    unfold n m
    nlinarith only [Nat.mul_le_mul_right (W+j) ha, Nat.mul_le_mul_left M jW,
      Nat.mul_le_mul_left M pw, hb, pw]
  have mem : a*(W+j)+b ∈ H := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr lt,?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact no i hi
  apply hole
  refine Finset.mem_image.mpr ⟨((a,b),a*(W+j)+b),Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩,mem⟩,?_⟩
  change (a*(W+j)+b-b)/a-W = j
  rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pa]
  omega

include x0 l0 step rule in
theorem realize_gcd (d B : ℕ) (hd : 0 < d) :
    ∃ i j : ℕ, B < l i ∧ l j = l i + d ∧ (l i).gcd (l j) = d := by
  obtain ⟨u,hu,block⟩ := affine_block x0 l0 step rule d B
  obtain ⟨i,hi⟩ := block d 0 hd le_rfl (by omega)
  obtain ⟨j,hj⟩ := block d d hd le_rfl le_rfl
  have large : u ≤ d*u := by simpa using Nat.mul_le_mul_right u hd
  refine ⟨i,j,by omega,by omega,?_⟩
  rw [hi,hj,Nat.add_zero,← Nat.mul_succ,Nat.gcd_mul_left]
  simp

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/388643dba9f8a20745f4367b0f975c84d38d00f3/reductions/oeis-a329423.R1.lean (via LTS Wiki)
private theorem avail_ext {p l p' l' : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ≤ t, p i = p' i) (hl : ∀ i < t, l i = l' i) (d : ℕ) :
    available p l t d ↔ available p' l' t d := by
  unfold available
  rw [hp t le_rfl]
  exact and_congr_right fun _ => and_congr (forall₂_congr fun i hi => by rw [hl i hi])
    (and_congr_right fun _ => forall₂_congr fun i hi => by rw [hp i hi])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/388643dba9f8a20745f4367b0f975c84d38d00f3/reductions/oeis-a329423.R1.lean (via LTS Wiki)
private theorem greedy_ext {p l p' l' : ℕ → ℕ} {t : ℕ}
    (hp : ∀ i ≤ t, p i = p' i) (hl : ∀ i ≤ t, l i = l' i) :
    greedyChoice p l t ↔ greedyChoice p' l' t := by
  have ha := avail_ext hp (fun i hi => hl _ hi.le)
  simp only [greedyChoice, ha, hl t le_rfl]

/- The parent keeps its trace and selection function private. Work with
any state stream satisfying the same two defining equations. The
selection proof and the agreement on earlier decisions follow R1. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/388643dba9f8a20745f4367b0f975c84d38d00f3/reductions/oeis-a329423.R1.lean (via LTS Wiki)
lemma enter (tr : ℕ → (ℕ → ℕ) × (ℕ → ℕ))
    (zero : tr 0 = (Function.update (fun _ => 1) 1 2, fun _ => 1))
    (next : ∀ n : ℕ, tr (n+1) = (
          let availableB (pos lbl : ℕ → ℕ) (t d : ℕ) : Bool :=
            decide (1 < d) &&
              (List.range t).all (fun i => decide (lbl i ≠ d)) &&
              decide (0 < nextPosition (pos t) d) &&
              (List.range (t+1)).all (fun i => decide (pos i ≠ nextPosition (pos t) d))
          let choice (pos lbl : ℕ → ℕ) (t : ℕ) : ℕ :=
            let P := (List.range (pos t)).filter fun d => availableB pos lbl t d && decide d.Prime
            let C := (List.range (4*t+7)).filter fun d => availableB pos lbl t d
            (P.max?).getD ((C.min?).getD 0)
          let r := tr n
          let d := choice r.1 r.2 (n+1)
          (Function.update r.1 (n+2) (nextPosition (r.1 (n+1)) d),
           Function.update r.2 (n+1) d))) :
    ∃ x : ℕ → ℕ, let l := fun i => (tr i).2 i
      x 0 = 1 ∧ l 0 = 1 ∧
      (∀ i, x (i+1) = nextPosition (x i) (l i)) ∧
      (∀ i, greedyChoice x l (i+1)) := by
  let availableB (pos lbl : ℕ → ℕ) (t d : ℕ) : Bool :=
    decide (1 < d) &&
      (List.range t).all (fun i => decide (lbl i ≠ d)) &&
      decide (0 < nextPosition (pos t) d) &&
      (List.range (t+1)).all (fun i => decide (pos i ≠ nextPosition (pos t) d))
  let choice (pos lbl : ℕ → ℕ) (t : ℕ) : ℕ :=
    let P := (List.range (pos t)).filter fun d => availableB pos lbl t d && decide d.Prime
    let C := (List.range (4*t+7)).filter fun d => availableB pos lbl t d
    (P.max?).getD ((C.min?).getD 0)
  have availableB_iff (pos lbl : ℕ → ℕ) (t d : ℕ) :
      availableB pos lbl t d = true ↔ available pos lbl t d := by
    simp only [availableB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      available, and_assoc]
    simp only [Nat.lt_succ_iff]
  have choice_spec (pos lbl : ℕ → ℕ) (t : ℕ) :
      greedyChoice pos (Function.update lbl t (choice pos lbl t)) t := by
    let P := (List.range (pos t)).filter fun d => availableB pos lbl t d && decide d.Prime
    let C := (List.range (4*t+7)).filter fun d => availableB pos lbl t d
    have up (d) : available pos (Function.update lbl t (choice pos lbl t)) t d ↔
        available pos lbl t d := by
      unfold available
      exact and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun i hi => by
        rw [Function.update_of_ne hi.ne]
    have p_mem (d) : d ∈ P ↔ available pos lbl t d ∧ d.Prime := by
      simp only [P, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, availableB_iff]
      refine ⟨And.right, fun h => ⟨?_, h⟩⟩
      have hp := h.1.2.2.1
      simp only [nextPosition, if_pos h.2] at hp
      omega
    have c_mem (d) : d ∈ C ↔ d < 4*t+7 ∧ available pos lbl t d := by
      simp only [C, List.mem_filter, List.mem_range, availableB_iff]
    obtain ⟨d, hda, _, hdb⟩ := bounded_composite pos lbl t
    have cm := (c_mem d).mpr ⟨by omega, hda⟩
    simp only [greedyChoice, Function.update_self, up]
    rw [show choice pos lbl t = P.max?.getD (C.min?.getD 0) by rfl]
    cases hP : P.max? with
    | some p =>
      have hp := (p_mem _).mp (List.max?_mem hP)
      simp only [Option.getD_some]
      refine ⟨hp.1, ?_⟩
      rw [if_pos hp.2]
      intro x ha hx
      exact (List.max?_eq_some_iff.mp hP).2 x ((p_mem _).mpr ⟨ha, hx⟩)
    | none =>
      have noPrime (x) (hx : available pos lbl t x) : ¬x.Prime := by
        intro pr
        have hm := (p_mem _).mpr ⟨hx, pr⟩
        rw [List.max?_eq_none_iff.mp hP] at hm
        cases hm
      have ex : ∃ c, C.min? = some c := by
        cases hC : C.min? with
        | some c => exact ⟨c, rfl⟩
        | none =>
          rw [List.min?_eq_none_iff.mp hC] at cm
          cases cm
      obtain ⟨c, hc⟩ := ex
      have hm := (c_mem _).mp (List.min?_mem hc)
      simp only [Option.getD_none, hc, Option.getD_some]
      refine ⟨hm.2, ?_⟩
      rw [if_neg (noPrime _ hm.2)]
      refine ⟨noPrime, ?_⟩
      intro x hx
      by_cases hb : x < 4*t+7
      · exact (List.min?_eq_some_iff.mp hc).2 x ((c_mem _).mpr ⟨hb, hx⟩)
      · omega

  have recEq (n : ℕ) :
      tr (n+1) =
        (Function.update (tr n).1 (n+2) (nextPosition ((tr n).1 (n+1))
           (choice (tr n).1 (tr n).2 (n+1))),
         Function.update (tr n).2 (n+1) (choice (tr n).1 (tr n).2 (n+1))) := next n
  have positions {i n m : ℕ} (hi : i ≤ n+1) (nm : n ≤ m) :
      (tr m).1 i = (tr n).1 i := by
    induction m, nm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [recEq]
      exact (Function.update_of_ne (show i ≠ m+2 by omega) _ _).trans ih
  have labels {i n m : ℕ} (hi : i ≤ n) (nm : n ≤ m) :
      (tr m).2 i = (tr n).2 i := by
    induction m, nm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [recEq]
      exact (Function.update_of_ne (show i ≠ m+1 by omega) _ _).trans ih
  let x (i : ℕ) := (tr i).1 i
  let l (i : ℕ) := (tr i).2 i
  have x0 : x 0 = 1 := by unfold x; rw [zero]; decide
  have l0 : l 0 = 1 := by unfold l; rw [zero]
  refine ⟨x,x0,l0,?_,?_⟩
  · intro t
    change (tr (t+1)).1 (t+1) = nextPosition (x t) (l t)
    rw [positions (n := t) le_rfl (Nat.le_succ t)]
    cases t with
    | zero => rw [zero,x0,l0]; decide
    | succ t =>
      unfold x l
      rw [recEq]
      simp only [Function.update_self,Function.update_of_ne (show t+1 ≠ t+2 by omega)]
  · intro t
    apply (greedy_ext (p' := (tr (t+1)).1) (l' := (tr (t+1)).2) ?_ ?_).mpr
    · rw [recEq]
      apply (greedy_ext (p' := (tr t).1)
        (l' := Function.update (tr t).2 (t+1) (choice (tr t).1 (tr t).2 (t+1))) ?_
        (by intros; rfl)).mpr
      · exact choice_spec _ _ _
      · intro i hi
        exact Function.update_of_ne (show i ≠ t+2 by omega) _ _
    · intro i hi
      exact (positions (n := i) (m := t+1) (by omega) hi).symm
    · intro i hi
      exact (labels (n := i) (m := t+1) le_rfl hi).symm

lemma finish (l : ℕ → ℕ)
    (legal : ∃ x : ℕ → ℕ, x 0 = 1 ∧ l 0 = 1 ∧
      (∀ i, x (i+1) = nextPosition (x i) (l i)) ∧
      (∀ i, greedyChoice x l (i+1))) (even_gcd : H1) (halve : H2) :
    ∀ d : ℕ, 1 < d → ¬ d.Prime → ∃ t : ℕ, l t = d := by
  obtain ⟨x,x0,l0,step,rule⟩ := legal
  have ev (q : ℕ) (hq : 1 < q) : ∃ t, l t = 2*q := by
    obtain ⟨i,j,_,_,eq⟩ := realize_gcd x0 l0 step rule (2*q) 0 (by omega)
    exact even_gcd x l x0 l0 step rule i j q hq eq
  intro d hd nonprime
  by_cases e : 2 ∣ d
  · obtain ⟨q,rfl⟩ := e
    have ne : 2*q ≠ 2 := by intro eq; rw [eq] at nonprime; exact nonprime Nat.prime_two
    exact ev q (by omega)
  · exact halve x l x0 l0 step rule d hd nonprime e (ev d hd)

theorem main : H1 → H2 → OMA.R_oeis_a329423_R1.H3 := by
  intro even_gcd halve
  unfold OMA.R_oeis_a329423_R1.H3
  refine finish _ ?_ even_gcd halve
  refine enter _ ?_ ?_
  · rfl
  · intro n
    rfl

end OMA.R_oeis_a329423_R1_H3_R1
