import OMAReductions.R_oeis_a399908_R2

-- Credit: @GTXFerrari
-- Source: https://oeis.org/A399908
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/273173

/-!
# A short local test for the midpoint in A399908

Let f be the initial term and k the target in R2.H3. Say a cut i
is clean when the first i entries after f are 1,...,i in some order.
This file gives two sufficient conditions, both still open.

H1 is one inequality before the last quarter. Start with the largest
label after f through h = floor(k/2), and charge only the positive
part of the displacement of each subsequent label up to b.
If all cuts in [h,b] were dirty the running maximum would exceed
the index at every cut. It could then grow by at most each charge.
Thus the inequality forces a clean cut somewhere in this interval.

H2 concerns only the earlier rows once f is known. At any possible
clean cut i the sum f+T(i) has to be free. Starting there, test at
most eight small labels relative to i. Each tested sum is a translate
of f+T(i+j+1) by an offset determined by the local word alone.
The next clean cut need not be known in advance.

The transfer uses the greedy rule to force each short word. Its
length is positive and it cannot pass k, so the last clean cut is k.
Credit to @brennanmceachran for the midpoint and the take_move lemma
in R2 and to @rongou for the triangular sum lemmas used there.
Desk note 3164705 by @vika527 flagged the difficulty of controlling
the possibly large initial sum surplus.
-/

open Finset OMA.S_oeis_a399908 OMA.R_oeis_a399908_R2

namespace OMA.R_oeis_a399908_R2_H3_R1

/-- A single aggregate bound on the early labels. Natural subtraction
charges nothing for a label below its column index. -/
def H1 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a →
  ∀ r, 40 ≤ a r 0 → ∀ k, a r 0 + 22 ≤ 2*k+4 → 2*k+4 ≤ a r 0 + 23 →
  let h := k/2
  let b := k - (k-h)/2
  (Icc 1 h).sup (a r) + (∑ j ∈ Ioc h b, (a r j - j)) ≤ b

/-- A local pattern condition for sums of the earlier rows. The word p
has at most eight letters. The value c at step j has to be the smallest
unused positive letter which avoids a forbidden sum. -/
def H2 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a →
  ∀ r, 40 ≤ a r 0 → ∀ k, a r 0 + 22 ≤ 2*k+4 → 2*k+4 ≤ a r 0 + 23 →
  let f := a r 0
  let B := fun n : ℕ => ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j
  ∀ i, k/2 ≤ i → i < k → ¬ B (f + (i+1).choose 2) →
    ∃ d, 0 < d ∧ d ≤ 8 ∧ i+d ≤ k ∧ ∃ p : ℕ → ℕ, ∀ j < d,
      let z := f + (i+1).choose 2 + (∑ t ∈ range j, (i+p t)) + i
      p j ≤ d ∧ IsLeast {c : ℕ | 0 < c ∧ (∀ t < j, p t ≠ c) ∧ ¬ B (z+c)} (p j)


/-- The maximum cannot keep up its lead on the whole interval.
This argument works for an arbitrary sequence of natural numbers. -/
lemma catch_up (u : ℕ → ℕ) {h b : ℕ} (hb : h ≤ b)
    (cap : (Icc 1 h).sup u + (∑ j ∈ Ioc h b, (u j - j)) ≤ b) :
    ∃ i, h ≤ i ∧ i ≤ b ∧ ∀ j, 0 < j → j ≤ i → u j ≤ i := by
  by_contra! bad
  have bound (i : ℕ) (lo : h ≤ i) (hi : i ≤ b) :
      (Icc 1 i).sup u ≤ (Icc 1 h).sup u + ∑ j ∈ Ioc h i, (u j - j) := by
    induction i,lo using Nat.le_induction with
    | base => exact Nat.le_add_right _ _
    | succ i lo ih =>
      obtain ⟨t,ht,ti,tbig⟩ := bad i lo (by omega)
      have dom : u t ≤ (Icc 1 i).sup u := le_sup (f:=u) (mem_Icc.mpr ⟨ht,ti⟩)
      have prev := ih (by omega)
      rw [sum_Ioc_succ_top lo]
      rw [Finset.sup_le_iff]
      intro j hj
      obtain ⟨jp,jl⟩ := mem_Icc.mp hj
      by_cases e : j = i+1
      · subst j; omega
      have le : u j ≤ (Icc 1 i).sup u := le_sup (f:=u) (mem_Icc.mpr ⟨jp,by omega⟩)
      omega
  obtain ⟨j,jp,jb,large⟩ := bad b hb le_rfl
  exact large.not_ge ((le_sup (f:=u) (mem_Icc.mpr ⟨jp,jb⟩)).trans ((bound b hb le_rfl).trans cap))


section
variable {a : ℕ → ℕ → ℕ} {r : ℕ} (g : greedy a)

/- The index bound alone gives exact coverage and sum. -/
include g in
lemma clean_sum {i : ℕ} (clean : ∀ j, 0 < j → j ≤ i → a r j ≤ i) :
    partialSum a r (i+1) = a r 0 + (i+1).choose 2 ∧
    ∀ v, (∃ j < i+1, a r j = v) ↔ (0 < v ∧ v ≤ i) ∨ v = a r 0 := by
  let u := fun j => a r (j+1)
  have inj : Function.Injective u := fun _ _ e => Nat.succ.inj (injective_row g r e)
  have all : (range i).image u = Icc 1 i := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_Icc.mpr ⟨(g r (j+1)).1.1,clean _ (Nat.succ_pos _) (mem_range.mp hj)⟩
    · rw [card_image_of_injective _ inj,card_range,Nat.card_Icc]; omega
  constructor
  · have eq := sum_interval i
    rw [← all, sum_image inj.injOn] at eq
    rw [partialSum,sum_range_succ',Nat.add_comm]
    exact congrArg (a r 0 + ·) eq
  · intro v
    constructor
    · rintro ⟨j,hj,rfl⟩
      by_cases z : j=0
      · exact Or.inr (by rw [z])
      exact Or.inl ⟨(g r j).1.1,clean j (by omega) (by omega)⟩
    · rintro (hv | rfl)
      · have mem : v ∈ (range i).image u := by rw [all]; exact mem_Icc.mpr hv
        obtain ⟨j,hj,e⟩ := mem_image.mp mem
        exact ⟨j+1,Nat.succ_lt_succ (mem_range.mp hj),e⟩
      · exact ⟨0,Nat.succ_pos _,rfl⟩
end


/-- Lift a short test on the forbidden sums to actual entries.
There is no need to assume the local word is a permutation. -/
lemma lift_block {a : ℕ → ℕ → ℕ} {r i d : ℕ} {B : ℕ → Prop}
    (g : greedy a) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j)
    (clean : ∀ j, 0 < j → j ≤ i → a r j ≤ i)
    (below : i+d < a r 0) (p : ℕ → ℕ)
    (test : ∀ j < d,
      let z := a r 0 + (i+1).choose 2 + (∑ t ∈ range j, (i+p t)) + i
      p j ≤ d ∧ IsLeast {c : ℕ | 0 < c ∧ (∀ t < j, p t ≠ c) ∧ ¬ B (z+c)} (p j)) :
    ∀ j, 0 < j → j ≤ i+d → a r j ≤ i+d := by
  obtain ⟨total,seen⟩ := clean_sum g clean
  have trail (j : ℕ) (jd : j ≤ d) :
      partialSum a r (i+1+j) = a r 0 + (i+1).choose 2 + (∑ t ∈ range j, (i+p t)) ∧
      ∀ t < j, a r (i+1+t) = i + p t := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      obtain ⟨sum,matchp⟩ := ih (by omega)
      obtain ⟨bd,allow,minimal⟩ := test j jd
      have pos : 0 < p j := allow.1
      have step : a r (i+1+j) = i+p j := by
        apply take_move g hb (by omega)
        · rintro ⟨l,hl,e⟩
          by_cases old : l < i+1
          · rcases (seen _).mp ⟨l,old,e⟩ with h|h <;> omega
          · have t : l-(i+1) < j := by omega
            have u := matchp _ t
            rw [Nat.add_sub_of_le (by omega : i+1 ≤ l)] at u
            exact allow.2.1 _ t (by omega)
        · rw [sum,← Nat.add_assoc]
          exact allow.2.2
        · intro m mp small
          by_cases low : m ≤ i
          · obtain ⟨l,hl,e⟩ := (seen m).mpr (.inl ⟨mp,low⟩)
            exact .inl ⟨l,by omega,e⟩
          by_cases used : ∃ t < j, p t = m-i
          · obtain ⟨t,ht,e⟩ := used
            exact .inl ⟨i+1+t,by omega,by rw [matchp t ht]; omega⟩
          right
          by_contra free
          have le := minimal (a:=m-i) ⟨by omega,
            fun t ht e => used ⟨t,ht,e⟩,by
              rw [Nat.add_assoc,Nat.add_sub_of_le (by omega : i ≤ m),← sum]
              exact free⟩
          omega
      refine ⟨?_,?_⟩
      · rw [← Nat.add_assoc,sum_step,step,sum,sum_range_succ,Nat.add_assoc]
      · intro t ht
        by_cases h : t = j
        · exact h.symm ▸ step
        exact matchp t (by omega)
  intro j jp jl
  by_cases small : j ≤ i
  · exact (clean j jp small).trans (Nat.le_add_right ..)
  have t : j-(i+1) < d := by omega
  have u := (trail d le_rfl).2 _ t
  rw [Nat.add_sub_of_le (by omega : i+1 ≤ j)] at u
  have bd := (test _ t).1
  omega


theorem main : H1 → H2 → OMA.R_oeis_a399908_R2.H3 := by
  classical
  intro early localTest a g r fr k kl ku
  let h := k/2
  let b := k - (k-h)/2
  let B := fun n : ℕ => ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j
  let good := fun i : ℕ => ∀ j, 0 < j → j ≤ i → a r j ≤ i
  obtain ⟨c,ch,cb,base⟩ := catch_up (a r) (h:=h) (b:=b)
    (by unfold b h; omega) (early a g r fr k kl ku)
  have ck : c ≤ k := cb.trans (Nat.sub_le ..)
  let i := Nat.findGreatest good k
  have ci : c ≤ i := Nat.le_findGreatest (P:=good) ck base
  have ik : i ≤ k := Nat.findGreatest_le k
  have clean : good i := Nat.findGreatest_spec (P:=good) ck base
  obtain ⟨total,cover⟩ := clean_sum g clean
  suffices eq : i=k by
    rw [← eq,Nat.add_comm _ (a r 0)]
    exact ⟨total,cover⟩
  by_contra ne
  have free : ¬ B (a r 0 + (i+1).choose 2) := by
    rintro ⟨s,sr,j,hj,e⟩
    apply (g r i).1.2.2 s sr j hj
    rw [← sum_step,total,e]
  obtain ⟨d,dp,_,dk,p,word⟩ :=
    localTest a g r fr k kl ku i (ch.trans ci) (lt_of_le_of_ne ik ne) free
  have next : good (i+d) :=
    lift_block (B:=B) g (fun _ => Iff.rfl) clean (by omega) p word
  have : i+d ≤ i := Nat.le_findGreatest (P:=good) dk next
  omega

end OMA.R_oeis_a399908_R2_H3_R1
