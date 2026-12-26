import OMAReductions.R_oeis_a275489_R1_H2_R1

namespace OddCover
open Finset

/- Start with modulus 1. At each stage multiply the current period D by
one prime p and choose one of the p possible extensions of a residue.
For moduli supported on 3,5,7,11,13 reserve one extension per stage for
the corresponding pure prime power. Each remaining mixed constraint
has conditional weight at most the product of 1/(p-1) over missing
digits. Beyond 13, avoid the newly completed moduli directly.

The proof checks the weight transitions themselves. It does not assume
a formula for the distribution of the forbidden residue classes. -/

private abbrev budget : ℕ := 6370099200
private abbrev m (i : ℕ) := 2*i+3

-- Product of p-1 over prime digits of a divisor of 213050462625.
private def denom (u : ℕ) : ℕ :=
  (if 243 ∣ u then 32 else if 81 ∣ u then 16 else if 27 ∣ u then 8 else if 9 ∣ u then 4 else if 3 ∣ u then 2 else 1) *
  (if 125 ∣ u then 64 else if 25 ∣ u then 16 else if 5 ∣ u then 4 else 1) *
  (if 343 ∣ u then 216 else if 49 ∣ u then 36 else if 7 ∣ u then 6 else 1) *
  (if 121 ∣ u then 100 else if 11 ∣ u then 10 else 1) *
  (if 169 ∣ u then 144 else if 13 ∣ u then 12 else 1)

private def weight (D i : ℕ) : ℕ :=
  let a := m i
  if a ∣ D then budget
  else if a ∣ 213050462625 ∧ ¬ (a ∣ 243 ∨ a ∣ 125 ∨ a ∣ 343 ∨ a ∣ 121 ∨ a ∣ 169)
    then budget / denom (a / D.gcd a)
  else 0

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

private theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

private abbrev keep (p : ℕ) := if p ≤ 13 then p-1 else 1

-- A large jump requires avoiding the child where this constraint hits.
private def charge (D p i : ℕ) : ℕ :=
  if keep p * weight D i < weight (D*p) i then 1 else 0

private abbrev Valid (D p : ℕ) : Prop :=
  (2 ≤ p ∧ p.minFac = p) ∧
  total (charge D p) 301 + keep p ≤ p ∧
  ∀ i : Fin 301, weight D i.val < weight (D*p) i.val →
    ¬ Nat.gcd (D*p) (m i.val) ∣ D

private def verify (D : ℕ) : List ℕ → Bool
  | [] => decide (∀ i : Fin 301, m i.val ∣ D)
  | p::ps => decide (Valid D p) && verify (D*p) ps

private def schedule : List ℕ :=
  [3,3,3,3,3,5,5,5,7,7,7,11,11,13,13,17,17,19,19,23,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem initial : total (weight 1) 301 < budget := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem checked : verify 1 schedule = true := by decide +kernel

private abbrev hit (r : ℕ → ℤ) (D : ℕ) (x : ℤ) (i : ℕ) : Prop :=
  ((D.gcd (m i) : ℕ) : ℤ) ∣ x - r i

private def fee (r : ℕ → ℤ) (D : ℕ) (x : ℤ) (i : ℕ) : ℕ :=
  if hit r D x i then weight D i else 0

private def child (D : ℕ) (x : ℤ) (j : ℕ) : ℤ := x + (D:ℤ) * j

private theorem inherited {r : ℕ → ℤ} {D p i j : ℕ} {x : ℤ}
    (h : hit r (D*p) (child D x j) i) : hit r D x i := by
  have h₁ : D.gcd (m i) ∣ (D*p).gcd (m i) :=
    Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) p) (Nat.gcd_dvd_right _ _)
  have h₂ := dvd_trans (Int.natCast_dvd_natCast.mpr h₁) h
  have h₃ := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left D (m i))) (j:ℤ)
  unfold hit
  rw [show x-r i = child D x j - r i - (D:ℤ)*j by unfold child; ring]
  exact dvd_sub h₂ h₃

-- A modulus whose weight increases sees the new digit. Two distinct
-- hits would force the new gcd to divide D itself by coprimality.
private theorem thin {r : ℕ → ℤ} {D p i : ℕ} {x : ℤ} {S : Finset ℕ}
    (hp : p.Prime) (hs : S ⊆ range p) (hv : ¬ (D*p).gcd (m i) ∣ D) :
    (S.filter (fun j => hit r (D*p) (child D x j) i)).card ≤ 1 := by
  let g := (D*p).gcd (m i)
  have sep (a b : ℕ) (ha : a < p) (hab : b < a)
      (xa : hit r (D*p) (child D x a) i)
      (xb : hit r (D*p) (child D x b) i) : False := by
    have hg : g ∣ D*(a-b) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul, Nat.cast_sub hab.le]
      rw [show (D:ℤ) * (a-b) =
          (child D x a - r i) - (child D x b - r i) by unfold child; ring]
      exact dvd_sub xa xb
    have co := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (show 0 < a-b by omega) (by omega))
    have hh := Nat.dvd_gcd (show g ∣ D*p from Nat.gcd_dvd_left _ _) hg
    rw [Nat.gcd_mul_left,co.gcd_eq_one,mul_one] at hh
    exact hv hh
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
  rcases lt_trichotomy a b with h|h|h
  · exact (sep b a (mem_range.mp (hs h₃)) h h₄ h₂).elim
  · exact h
  · exact (sep a b (mem_range.mp (hs h₁)) h h₂ h₄).elim

private theorem extend (r : ℕ → ℤ) (D p : ℕ) (x : ℤ)
    (h : Valid D p) (hx : (∑ i ∈ range 301, fee r D x i) < budget) :
    ∃ j < p, (∑ i ∈ range 301, fee r (D*p) (child D x j) i) < budget := by
  obtain ⟨pr,hc,hv⟩ := h
  have hp := Nat.prime_def_minFac.mpr pr
  have hk : 1 ≤ keep p := by
    have := hp.two_le
    unfold keep
    split <;> omega
  rw [total_eq] at hc
  let bad (i : ℕ) := if keep p * weight D i < weight (D*p) i then
    (range p).filter fun j => hit r (D*p) (child D x j) i else ∅
  let B := (range 301).biUnion bad
  let S := range p \ B
  have count : B.card ≤ ∑ i ∈ range 301, charge D p i := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro i hi
    dsimp only [bad, charge]
    split
    · rename_i he
      have inc := lt_of_le_of_lt (Nat.le_mul_of_pos_left (weight D i) hk) he
      exact thin hp (Finset.Subset.refl _) (hv ⟨i,mem_range.mp hi⟩ inc)
    · simp
  have sub : S ⊆ range p := sdiff_subset
  have many : keep p ≤ S.card := by
    have hB : B ⊆ range p := by
      intro j hj
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
      dsimp only [bad] at hi
      split at hi
      · exact (mem_filter.mp hi).1
      · simp at hi
    dsimp only [S]
    rw [card_sdiff_of_subset hB,card_range]
    omega
  have avg (i : ℕ) (hi : i ∈ range 301) :
      (∑ j ∈ S, fee r (D*p) (child D x j) i) ≤ S.card * fee r D x i := by
    by_cases ih : hit r D x i
    swap
    · have no (j : ℕ) : ¬hit r (D*p) (child D x j) i := fun hj => ih (inherited hj)
      simp only [fee,if_neg (no _),if_neg ih,sum_const_zero,mul_zero,le_refl]
    let F := S.filter fun j => hit r (D*p) (child D x j) i
    simp only [fee,if_pos ih]
    rw [← sum_filter,sum_const,smul_eq_mul]
    change F.card * weight (D*p) i ≤ S.card * weight D i
    by_cases inc : weight D i < weight (D*p) i
    swap
    · exact Nat.mul_le_mul (card_filter_le _ _) (le_of_not_gt inc)
    by_cases he : keep p * weight D i < weight (D*p) i
    · have zero : F = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hs,hj'⟩ := mem_filter.mp hj
        refine (mem_sdiff.mp hs).2 (mem_biUnion.mpr ⟨i,hi,?_⟩)
        dsimp only [bad]
        rw [if_pos he]
        exact mem_filter.mpr ⟨sub hs,hj'⟩
      simp [zero]
    · have one : F.card ≤ 1 := thin hp sub (hv ⟨i,mem_range.mp hi⟩ inc)
      exact (Nat.mul_le_mul_right _ one).trans (by
        rw [one_mul]
        exact (le_of_not_gt he).trans (Nat.mul_le_mul_right _ many))
  by_contra! no
  have contra : S.card * budget ≤ S.card * (∑ i ∈ range 301, fee r D x i) := by
    calc
      _ = ∑ _j ∈ S, budget := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ j ∈ S, ∑ i ∈ range 301, fee r (D*p) (child D x j) i :=
        sum_le_sum fun j hj => no j (mem_range.mp (sub hj))
      _ ≤ _ := by
        rw [sum_comm,Finset.mul_sum]
        exact sum_le_sum avg
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < S.card))) contra

-- Stay in the interval starting at s. After the last digit every
-- modulus divides the period, so any hit would cost the entire budget.
private theorem walk (r : ℕ → ℤ) (s : ℤ) (ps : List ℕ) (D : ℕ) (x : ℤ)
    (hc : verify D ps = true) (hl : s ≤ x) (hu : x < s+D)
    (hx : (∑ i ∈ range 301, fee r D x i) < budget) :
    ∃ y : ℤ, s ≤ y ∧ y < s + ((D*ps.prod : ℕ) : ℤ) ∧
      ∀ i < 301, ¬ (m i : ℤ) ∣ y - r i := by
  induction ps generalizing D x with
  | nil =>
    have hm : ∀ i : Fin 301, m i.val ∣ D := by simpa only [verify,decide_eq_true_eq] using hc
    refine ⟨x,hl,by simpa using hu,?_⟩
    intro i hi ha
    have hd : m i ∣ D := hm ⟨i,hi⟩
    have hit' : hit r D x i :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) ha
    have big : fee r D x i = budget := by
      rw [fee, if_pos hit']
      simp only [weight,if_pos hd]
    have le : fee r D x i ≤ ∑ k ∈ range 301, fee r D x k :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  | cons p ps ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨j,hj,he⟩ := extend r D p x hc.1 hx
    have lo : s ≤ child D x j := by
      unfold child
      exact hl.trans (le_add_of_nonneg_right (by positivity))
    have up : child D x j < s + ((D*p : ℕ) : ℤ) := by
      have hj' : (j : ℤ)+1 ≤ p := by omega
      unfold child
      push_cast
      linarith only [hu, mul_le_mul_of_nonneg_left hj' (Int.natCast_nonneg D)]
    rw [List.prod_cons,← mul_assoc]
    exact ih (D*p) _ hc.2 lo up he

theorem bound (ps : List ℕ) (hps : verify 1 ps = true) : OMA.R_oeis_a275489_R1_H2_R1.H1 := by
  intro n _ hn
  refine ⟨ps.prod, ?_⟩
  rintro L ⟨r,s,cover⟩
  by_contra! large
  let a : ℕ → ℤ := fun i => if h : i < n then r ⟨i,h⟩ else 0
  have hx : (∑ i ∈ range 301, fee a 1 s i) < budget := by
    apply lt_of_le_of_lt _ initial
    rw [total_eq]
    apply sum_le_sum
    intro i _
    unfold fee
    split <;> simp
  obtain ⟨y,lo,up,avoid⟩ := walk a s ps 1 s hps le_rfl (by simp) hx
  rw [one_mul] at up
  obtain ⟨i,hitI⟩ := cover y (mem_Ico.mpr ⟨lo,by omega⟩)
  apply avoid i.val (by omega)
  have e : a i.val = r i := by simp [a,i.isLt]
  rw [e]
  simpa [m] using hitI.symm.dvd

theorem result : OMA.R_oeis_a275489_R1_H2_R1.H1 := bound schedule checked

end OddCover

theorem OMA.solution : OMA.R_oeis_a275489_R1_H2_R1.H1 := OddCover.result
