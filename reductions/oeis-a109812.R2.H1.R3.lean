import OMAReductions.R_oeis_a109812_R2

-- Reduction oeis-a109812.R2.H1.R3 of step oeis-a109812.R2.H1
-- Credit: @a458312

/-!
# A109812. A local test on three successive complementary-pair counts

At the arrival of 2^k let D be the prefix strictly before the record,
including a zero at time zero. Let S(j) count ordered pairs from D
whose low j bits are complementary. These are positive for j ≤ k.
Put r(j) = S(j+1)/S(j).

H1 bounds r(j) above by both 1/2 and 2^(-2·2^j/(5|D|)). The proof
is by tracking match counts within arbitrary unions of dyadic blocks,
between the whole prefix and one such union, and over the whole prefix
(see desk notes 3124477 and 3124796). H1 has been checked separately.

The open input H2 is the local inequality r(j)^3 ≤ C r(j+1)^2, omitting
any fixed number L of terminal levels. This is a question about a
single prefix. It involves neither a hitting-time comparison between
two records nor a prescribed lower bound for the mass in a high band.

The proof below obtains a starting ratio at least 1/16 at width
comparable to |D|. Under H2, minus log r plus log C can grow by at
most a factor 3/2 per level. Under H1 its lower bound doubles. Only
boundedly many further levels are possible, proving the linear bound.

References: Leroy Quet and David Broadhurst, https://oeis.org/A109812.
Record indices: https://oeis.org/A305370. The parent reduction is due
to @JohannesDav. The complementary-pair method builds on @koganei,
@Qwert-ly and @destroy314.
-/

namespace OMA.R_oeis_a109812_R2_H1_R3
open OMA.S_oeis_a109812 Finset

/-- A starting width comparable to a quarter of the sample size.
The upper count halves at each bit. The lower count is supplied by
the greedy choices. -/
private lemma seed {N : ℕ} (hN : 0 < N) (S : ℕ → ℕ)
    (zero : S 0 ≤ N^2) (half : ∀ j, 2*S (j+1) ≤ S j)
    (low : ∀ j, N ≤ 2^j + S j) :
    ∃ j : ℕ, 2^j ≤ N ∧ N ≤ 8*2^j ∧ (0 < S (j+1) → S j ≤ 16*S (j+1)) := by
  have up (j : ℕ) : 2^j * S j ≤ N^2 := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (half j)).trans ih
  by_cases hn : N < 4
  · exact ⟨0,by simp;omega,by simp;omega,fun h => by nlinarith⟩
  have hj : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  let j := Nat.log 2 N - 2
  have he : j+2 = Nat.log 2 N := by unfold j;omega
  have h1 : 4 * 2^j ≤ N := by
    have := Nat.pow_log_le_self 2 hN.ne'
    rw [←he,pow_add] at this
    norm_num at this
    omega
  have h2 : N ≤ 8 * 2^j := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    rw [←he, Nat.succ_eq_add_one, Nat.add_assoc, pow_add] at this
    norm_num at this
    omega
  refine ⟨j,by omega,h2,fun _ => ?_⟩
  have h3 := low (j+1)
  rw [pow_succ] at h3
  have h4 : S j ≤ 8*N := by
    apply Nat.le_of_mul_le_mul_left (c:=2^j) _ (by positivity)
    exact (up j).trans (by nlinarith only [Nat.mul_le_mul_right N h2])
  omega

private lemma local_log {u v w C : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hc : 1 ≤ C) (h : v^5 ≤ C*u^3*w^2) :
    2*(Real.log v - Real.log w + Real.log C) ≤
      3*(Real.log u - Real.log v + Real.log C) := by
  have hp : 0 < (C:ℝ) := by exact_mod_cast hc
  have hl := Real.log_le_log (by positivity : 0 < (v:ℝ)^5)
    (by exact_mod_cast h : (v:ℝ)^5 ≤ (C:ℝ)*u^3*w^2)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  linarith only [hl]

/-- A local loss grows by at most 3/2 after adding log C. The geometric
upper estimate forces it to grow as 2 to the power of the level. -/
private lemma bounded_levels {N k L C T : ℕ} (hn : 0 < N) (hc : 1 ≤ C)
    (hT : 20 * (Real.log 16 + Real.log C) / Real.log 2 < (4/3:ℝ)^T)
    (S : ℕ → ℕ) (zero : S 0 ≤ N^2)
    (low : ∀ j, N ≤ 2^j + S j) (pos : ∀ j ≤ k, 0 < S j)
    (high : ∀ j : ℕ, 2 * S (j+1) ≤ S j ∧
      (0 < S (j+1) → 2 * (2:ℝ)^j * Real.log 2 ≤
        5 * (N:ℝ) * (Real.log (S j) - Real.log (S (j+1)))))
    (localBound : ∀ j : ℕ, j+L+2 ≤ k → S (j+1)^5 ≤ C * S j^3 * S (j+2)^2) :
    2^k ≤ 2^(T+L) * N := by
  obtain ⟨j,hj,hN,hs⟩ := seed hn S zero (fun j => (high j).1) low
  by_cases hk : k ≤ j+(T+L)
  · calc
      _ ≤ 2^(j+(T+L)) := Nat.pow_le_pow_right (by decide) hk
      _ = 2^(T+L)*2^j := by rw [pow_add,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  exfalso
  have lc := Real.log_nonneg (by exact_mod_cast hc : (1:ℝ) ≤ C)
  let d := fun r : ℕ => Real.log (S r) - Real.log (S (r+1)) + Real.log C
  have bound (t : ℕ) (ht : t ≤ T) :
      d (j+t) ≤ (3/2:ℝ)^t * (Real.log 16 + Real.log C) := by
    induction t with
    | zero =>
      have hp := pos j (by omega)
      have hq := pos (j+1) (by omega)
      have hle := Real.log_le_log (by positivity : 0 < (S j:ℝ))
        (by exact_mod_cast hs hq : (S j:ℝ) ≤ 16 * S (j+1))
      rw [Real.log_mul (by norm_num) (by positivity)] at hle
      dsimp [d]
      linarith only [hle]
    | succ t ih =>
      have h : 2*d (j+t+1) ≤ 3*d (j+t) :=
        local_log (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega)) hc
          (localBound (j+t) (by omega))
      rw [Nat.add_succ,pow_succ]
      linarith only [h,ih (by omega)]
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hd : (2:ℝ)^T * Real.log 2 ≤ 20 * d (j+T) := by
    have h := (high (j+T)).2 (pos _ (by omega))
    rw [pow_add] at h
    have hN' : (N:ℝ) ≤ 8 * 2^j := by exact_mod_cast hN
    apply le_of_mul_le_mul_left _ hn'
    unfold d
    linarith only [h,mul_le_mul_of_nonneg_right hN' (by positivity : 0 ≤ (2:ℝ)^T * Real.log 2),
      mul_nonneg hn'.le lc]
  rw [div_lt_iff₀ l2] at hT
  have hg := mul_lt_mul_of_pos_left hT (by positivity : 0 < (3/2:ℝ)^T)
  rw [←mul_assoc _ ((4/3:ℝ)^T),←mul_pow,show (3/2:ℝ)*(4/3)=2 by norm_num] at hg
  linarith only [hg,hd,bound T le_rfl]

-- The two indexing lemmas follow @vavo using @JohannesDav's indexed_last.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a109812.R2.H1.R2.H2.R1.lean (via LTS Wiki)
open OMA.R_oeis_a109812_R2 in
private lemma extend (n : ℕ) : terms (n+1) = terms n ++ [a (n+2)] := by
  rw [← indexed_last (n+1)]
  rw [terms]
  simp

open OMA.R_oeis_a109812_R2 in
private lemma next_value (n : ℕ) : a (n+2) =
    sInf {m : ℕ | 1 ≤ m ∧ m ∉ terms n ∧ m &&& a (n+1) = 0} := by
  have he := extend n
  rw [terms,indexed_last] at he
  exact (List.singleton_inj.mp (List.append_cancel_left he)).symm

private lemma index_mem {x : ℕ} (n : ℕ) :
    x ∈ terms n ↔ ∃ i ≤ n, a (i+1) = x := by
  induction n with
  | zero =>
    simp [terms,show a 1 = 1 by rfl,eq_comm]
  | succ n ih =>
    rw [extend,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,hi,he⟩|rfl)
      · exact ⟨i,by omega,he⟩
      · exact ⟨n+1,le_rfl,rfl⟩
    · rintro ⟨i,hi,he⟩
      rcases lt_or_eq_of_le hi with hl|rfl
      · exact Or.inl ⟨i,by omega,he⟩
      · exact Or.inr he.symm

-- The power-of-two availability argument and the complementary
-- witness are adapted from @destroy314's A109812Tail.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a109812.R2.H1.R2.H1.lean (via LTS Wiki)
private lemma walk_order (V : ℕ → ℕ) (h0 : V 0 = 0) (hv : ∀ i, V (i+1) = a (i+1)) :
    Function.Injective V ∧
    ∀ i w : ℕ, w < V (i+1) → w &&& V i = 0 → ∃ t ≤ i, V t = w := by
  have chosen (n : ℕ) :
      1 ≤ a (n+2) ∧ a (n+2) ∉ terms n ∧ a (n+2) &&& a (n+1) = 0 := by
    let m := max (terms n).sum (a (n+1))
    have hg : m < 2^m := Nat.lt_two_pow_self
    have hu : (terms n).sum ≤ m := le_max_left _ _
    have hl : a (n+1) ≤ m := le_max_right _ _
    rw [next_value]
    refine Nat.sInf_mem (s:={w : ℕ | 1 ≤ w ∧ w ∉ terms n ∧ w &&& a (n+1) = 0})
      ⟨2^m,Nat.one_le_two_pow,fun h => ?_,?_⟩
    · have := List.le_sum_of_mem h
      omega
    · rw [Nat.two_pow_and,Nat.testBit_eq_false_of_lt (hl.trans_lt hg)]
      simp
  have h1 : V 1 = 1 := (hv 0).trans rfl
  have nev {i j : ℕ} (hi : i < j) : V i ≠ V j := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => rw [show i=0 by omega,h0,h1];decide
      | succ j =>
        rw [hv]
        obtain ⟨hp,hn,_⟩ := chosen j
        cases i with
        | zero => rw [h0];exact (show 0 < a (j+2) from hp).ne
        | succ i =>
          rw [hv]
          exact fun e => hn ((index_mem j).mpr ⟨i,by omega,e⟩)
  constructor
  · intro i j he
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (nev lt he).elim
    · exact eq
    · exact (nev gt he.symm).elim
  · intro i w hl hd
    by_cases hw : w = 0
    · exact ⟨0,Nat.zero_le _,h0.trans hw.symm⟩
    cases i with
    | zero => rw [h1] at hl;omega
    | succ i =>
      rw [hv,next_value] at hl
      rw [hv] at hd
      have hm : w ∈ terms i := by
        by_contra miss
        exact hl.not_ge (Nat.sInf_le (s:={m : ℕ | 1 ≤ m ∧ m ∉ terms i ∧ m &&& a (i+1)=0})
          ⟨by omega,miss,hd⟩)
      obtain ⟨t,ht,he⟩ := (index_mem i).mp hm
      exact ⟨t+1,by omega,(hv t).trans he⟩

/-- An output crossing a threshold supplies a complementary pair. In
particular, near the sample size there are still many such pairs. -/
private lemma pair_floor (V : ℕ → ℕ) (n k : ℕ)
    (inj : Function.Injective V)
    (gr : ∀ i w : ℕ, w < V (i+1) → w &&& V i = 0 → ∃ t ≤ i, V t = w)
    (hk : V (n+1) = 2^k) (j : ℕ) :
    let D := (range (n+1)).image V
    let S := ((D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val).card
    n+1 ≤ 2^j + S ∧ (j ≤ k → 0 < S) := by
  let D := (range (n+1)).image V
  let pairs := (D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val
  let I := (range (n+1)).filter fun i => 2^j ≤ V (i+1)
  let J := (range (n+1)).filter fun i => V (i+1) < 2^j
  have small : J.card ≤ 2^j := by
    rw [← card_range (2^j)]
    refine card_le_card_of_injOn (fun i => V (i+1)) (fun i h => mem_range.mpr (mem_filter.mp h).2) ?_
    intro x _ y _ he
    exact Nat.succ.inj (inj he)
  let w (x : ℕ) := 2^j - (x % 2^j + 1)
  have he (x i : ℕ) :
      (w x).testBit i = (decide (i<j) && ! x.testBit i) := by
    rw [show w x = 2^j-(x%2^j+1) by rfl,
      Nat.testBit_two_pow_sub_succ (Nat.mod_lt x (by positivity : 0 < 2^j)),
      Nat.testBit_mod_two_pow]
    by_cases hj : i < j <;> simp [hj]
  have wide : I.card ≤ pairs.card := by
    apply card_le_card_of_injOn (fun i => (V i,w (V i)))
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      have hn := mem_range.mp hi
      have hl : w (V i) < V (i+1) := by
        have hp : 0 < 2^j := by positivity
        unfold w;omega
      have hd : w (V i) &&& V i = 0 := by
        apply Nat.eq_of_testBit_eq
        intro a
        rw [Nat.testBit_and,he]
        cases (V i).testBit a <;> simp
      obtain ⟨t,ht,heq⟩ := gr i _ hl hd
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem V hi,mem_image.mpr
        ⟨t,mem_range.mpr (by omega),heq⟩⟩,?_⟩
      intro q
      simp only [he]
      cases (V i).testBit q.val <;> simp [q.isLt]
    · intro x _ y _ hxy
      exact inj (congrArg Prod.fst hxy)
  change n+1 ≤ 2^j + pairs.card ∧ (j ≤ k → 0 < pairs.card)
  constructor
  · have cov : range (n+1) ⊆ J ∪ I := by
      intro i hi
      exact mem_union.mpr ((lt_or_ge (V (i+1)) (2^j)).imp
        (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have h := (card_le_card cov).trans ((card_union_le J I).trans (Nat.add_le_add small wide))
    simpa using h
  · intro hj
    have h : n ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Nat.pow_le_pow_right (by decide : 0<2) hj).trans_eq hk.symm⟩
    exact (card_pos.mpr ⟨n,h⟩).trans_le wide

/-- Upper bound on the fraction of complementary pairs surviving one
more bit. The first estimate also applies when the count vanishes. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let V := fun i : ℕ => if i = 0 then 0 else a i
    let D := (range (n+1)).image V
    let S := fun j : ℕ =>
      ((D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val).card
    ∀ j : ℕ, 2 * S (j+1) ≤ S j ∧
      (0 < S (j+1) → 2 * (2:ℝ)^j * Real.log 2 ≤
        5 * ((n:ℝ)+1) * (Real.log (S j) - Real.log (S (j+1))))

/-- A local regularity test for three consecutive pair counts. A fixed
number of terminal levels can be omitted. -/
def H2 : Prop :=
  ∃ L C : ℕ, 1 ≤ C ∧ ∀ n k : ℕ, a (n+1) = 2^k →
    let V := fun i : ℕ => if i = 0 then 0 else a i
    let D := (range (n+1)).image V
    let S := fun j : ℕ =>
      ((D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val).card
    ∀ j : ℕ, j+L+2 ≤ k → S (j+1)^5 ≤ C * S j^3 * S (j+2)^2

theorem main : H1 → H2 → OMA.R_oeis_a109812_R2.H1 := by
  rintro h1 ⟨L,C,hc,h2⟩
  obtain ⟨T,ht⟩ := pow_unbounded_of_one_lt
    (20 * (Real.log 16 + Real.log C) / Real.log 2) (by norm_num : (1:ℝ) < 4/3)
  refine ⟨2^(T+L),?_⟩
  intro k m h
  obtain ⟨n,hn,he⟩ := (index_mem m).mp h
  have bound : 2^k ≤ 2^(T+L)*(n+1) := by
    let V := fun i : ℕ => if i = 0 then 0 else a i
    let D := (range (n+1)).image V
    let S := fun j : ℕ =>
      ((D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val).card
    have hV : ∀ i, V (i+1) = a (i+1) := by intro i;simp [V]
    obtain ⟨inj,gr⟩ := walk_order V rfl hV
    have hp (j : ℕ) : n+1 ≤ 2^j + S j ∧ (j ≤ k → 0 < S j) :=
      pair_floor V n k inj gr ((hV n).trans he) j
    have h0 : S 0 ≤ (n+1)^2 := by
      have hd : D.card = n+1 := by unfold D;rw [card_image_of_injective _ inj,card_range]
      have hh : S 0 ≤ (D ×ˢ D).card := card_le_card (filter_subset _ _)
      rwa [card_product,hd,←pow_two] at hh
    refine bounded_levels (Nat.succ_pos n) hc ht S h0 (fun j => (hp j).1)
      (fun j => (hp j).2) ?_ (h2 n k he)
    rw [Nat.cast_add,Nat.cast_one]
    exact h1 n
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hn))

end OMA.R_oeis_a109812_R2_H1_R3
