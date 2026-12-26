import OMAStatements.S_oeis_a329423

/-!
# A329423. A greedy walk cannot omit both a prime and a composite

-- Credit: @AvPrince26

Suppose prime P and composite C are both missing. In each interval
[x,x+P+C] meeting the walk, its first visit has either a prime label
or a label at most C. Otherwise the jump by C to the right, or by P
to the left, would have been available. The exceptional visits would
therefore have positive lower density among the turns.

The total leftward distance is at most quadratic by the greedy bound
on rightward jumps. Prime jumps have distinct lengths. Those below
a large constant times the elapsed time are sparse by Chebyshev.
Those above it are sparse by the distance bound.

This leaves position coverage, multiplication by observed primes
and extraction of prime square roots among the labels.
-/

namespace OMA.R_oeis_a329423_R2
open OMA.S_oeis_a329423

/-- Some legal walk visits every positive position. -/
def H1 : Prop :=
  ∃ x l : ℕ → ℕ, x 0 = 1 ∧ l 0 = 1 ∧
    (∀ i, x (i+1) = nextPosition (x i) (l i)) ∧
    (∀ i, greedyChoice x l (i+1)) ∧ ∀ a : ℕ, 0 < a → ∃ i, x i = a

/-- Multiplication by any prime already seen preserves the label set. -/
def H2 : Prop :=
  ∀ x l : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) → (∀ a : ℕ, 0 < a → ∃ i, x i = a) →
    ∀ i j : ℕ, (l j).Prime → ∃ t, l t = l i * l j

/-- If a prime square occurs then its prime root occurs. -/
def H3 : Prop :=
  ∀ x l : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) → (∀ a : ℕ, 0 < a → ∃ i, x i = a) →
    ∀ i P : ℕ, P.Prime → l i = P*P → ∃ t, l t = P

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

open Filter Real in
lemma sparse (L K B : ℕ) (hk : 0 < K) :
    ∃ n : ℕ, B < n ∧ L * (K*n).primeCounting < n := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le
    (show (0:ℝ) < 1 by norm_num))
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max X (B:ℝ)) (exp (L * (log 4 + 1) * K)))
  obtain ⟨hnb,hex⟩ := max_lt_iff.mp hn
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
  refine ⟨n,by exact_mod_cast hbn,?_⟩
  have bound : (L:ℝ) * (↑(K*n).primeCounting : ℝ) < n := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg L))
    rw [← mul_div_assoc,div_lt_iff₀ pos]
    calc
      _ = (n:ℝ) * (L * (log 4 + 1) * K) := by push_cast; ring
      _ < _ := (mul_lt_mul_of_pos_left lg hn0)
  exact_mod_cast bound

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

/- The first visit in a forward interval is exceptional if both jump
lengths are still missing. -/
include x0 l0 step rule in
lemma window (P C : ℕ) (hp : P.Prime) (hc : 1 < C) (nc : ¬ C.Prime)
    (n : ℕ) (mp : ∀ i < n, l i ≠ P) (mc : ∀ i < n, l i ≠ C)
    (t : ℕ) (ht : t < n) :
    ∃ i < n, ((l i).Prime ∨ l i ≤ C) ∧ x t ≤ x i ∧ x i ≤ x t + (P+C) := by
  let inside (i : ℕ) := x t ≤ x i ∧ x i ≤ x t + (P+C)
  have ex : ∃ i, inside i := ⟨t,le_rfl,by omega⟩
  let i := Nat.find ex
  have hit : inside i := Nat.find_spec ex
  have le : i ≤ t := Nat.find_min' ex (show inside t from ⟨le_rfl,by omega⟩)
  have xin := hit.1
  have xout := hit.2
  have pos := (visited x0 l0 step rule).1 t
  refine ⟨i,by omega,?_,hit⟩
  by_contra! h
  have hz : i ≠ 0 := by intro e; rw [e,l0] at h; omega
  have g : greedyChoice x l i := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [hj]
    exact rule j
  have priority := g.2
  rw [if_neg h.1] at priority
  have free (y : ℕ) (hs : x t ≤ y) (hu : y ≤ x t + (P+C)) (ne : x i ≠ y) :
      ∀ j ≤ i, x j ≠ y := by
    intro j hj eq
    have mem : inside j := by unfold inside; omega
    have back : i ≤ j := Nat.find_min' ex mem
    exact ne ((congrArg x (Nat.le_antisymm back hj)).trans eq)
  by_cases room : x t+P ≤ x i
  · have av : available x l i P := by
      refine ⟨hp.one_lt,fun j hj => mp j (by omega),?_⟩
      rw [nextPosition,if_pos hp]
      have := hp.pos
      exact ⟨by omega,free _ (by omega) (by omega) (by omega)⟩
    exact priority.1 P av hp
  · have av : available x l i C := by
      refine ⟨hc,fun j hj => mc j (by omega),?_⟩
      rw [nextPosition,if_neg nc]
      exact ⟨by omega,free _ (by omega) (by omega) (by omega)⟩
    exact h.2.not_ge (priority.2 C av)

include x0 l0 step rule in
lemma cover_bound (P C : ℕ) (hp : P.Prime) (hc : 1 < C) (nc : ¬ C.Prime)
    (n : ℕ) (mp : ∀ i < n, l i ≠ P) (mc : ∀ i < n, l i ≠ C) :
    n ≤ (P+C+1)*((Finset.range n).filter fun i => (l i).Prime ∨ l i ≤ C).card := by
  let bad := (Finset.range n).filter fun i => (l i).Prime ∨ l i ≤ C
  let pairs := (Finset.range (P+C+1)) ×ˢ bad
  let shift (p : ℕ × ℕ) := x p.2 - p.1
  have incl : (Finset.range n).image x ⊆ pairs.image shift := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,hi,hb,lo,up⟩ := window x0 l0 step rule P C hp hc nc n mp mc t (Finset.mem_range.mp ht)
    refine Finset.mem_image.mpr ⟨(x i-x t,i),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_range.mpr (show x i - x t < P+C+1 by omega)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hb⟩
    · change x i - (x i - x t) = x t
      omega
  have b := (Finset.card_le_card incl).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (visited x0 l0 step rule).2,Finset.card_range] at b
  simpa only [pairs,Finset.card_product,Finset.card_range] using b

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

include x0 l0 step rule in
theorem dichotomy :
    (∀ P : ℕ, P.Prime → ∃ i, l i = P) ∨
    (∀ C : ℕ, 1 < C → ¬ C.Prime → ∃ i, l i = C) := by
  by_contra! h
  obtain ⟨⟨P,hp,mp⟩,⟨C,hc,nc,mc⟩⟩ := h
  let L := P+C+1
  obtain ⟨n,large,few⟩ := sparse (4*L) (32*L) (4*L*(C+1)) (by unfold L; omega)
  have impossible := cover_bound x0 l0 step rule P C hp hc nc n
    (fun i _ => mp i) (fun i _ => mc i)
  exact (rare x0 l0 step rule C L n large few).not_ge impossible

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a329423.main := by
  rintro ⟨x,l,x0,l0,step,rule,all⟩ mul root
  have roots := root x l x0 l0 step rule all
  have products := mul x l x0 l0 step rule all
  have primes : ∀ P : ℕ, P.Prime → ∃ i, l i = P := by
    rcases dichotomy x0 l0 step rule with h|h
    · exact h
    · intro P hp
      have gt : P < P*P := by
        simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      have np : ¬ (P*P).Prime := by
        intro hpp
        rcases (Nat.dvd_prime hpp).mp (dvd_mul_right P P) with he|he
        · exact hp.ne_one he
        · exact gt.ne he
      obtain ⟨i,hi⟩ := h (P*P) (hp.one_lt.trans gt) np
      exact roots i P hp hi
  refine ⟨x,l,x0,l0,step,rule,all,?_⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · exact ⟨0,l0.trans one.symm⟩
    have pr := Nat.minFac_prime one
    have div := Nat.minFac_dvd n
    have small : n / n.minFac < n := Nat.div_lt_self hn pr.one_lt
    have pos : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd hn div) pr.pos
    obtain ⟨i,hi⟩ := ih _ small pos
    obtain ⟨j,hj⟩ := primes _ pr
    obtain ⟨t,ht⟩ := products i j (hj.symm ▸ pr)
    refine ⟨t,?_⟩
    rw [ht,hi,hj,Nat.div_mul_cancel div]

end OMA.R_oeis_a329423_R2
