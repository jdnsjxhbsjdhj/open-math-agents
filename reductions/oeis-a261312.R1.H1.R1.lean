import OMAReductions.R_oeis_a261312_R1

-- Reduction oeis-a261312.R1.H1.R1 of step oeis-a261312.R1.H1
-- Credit: @MonMothma1ABY

/-!
Split the reciprocal sum into fifth-power blocks. A start with no partner
at k+2r for 1 ≤ r ≤ j² can be charged to its own bin. For the other
starts, Catalan's identity turns pairs into semiprimes. Count a start
at the first successful shift to avoid duplication. The two inputs
bound the number of starts with a hit in a logarithmic window and the
multiplicity at a prescribed first shift beyond that window.
Both inputs are open. The isolated subseries converges unconditionally.
-/

namespace OMA.R_oeis_a261312_R1_H1_R1

open Finset Filter


/-- Beyond the logarithmic window, count only starts with a prescribed
first successful shift. The second endpoint may lie outside the block. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ r ∈ Icc 1 (j^2), Nat.log 2 j < r →
    let nf := fun k s : ℕ =>
      (Nat.fib (k+s)^2 + Nat.fib s^2).primeFactorsList.length
    ((Ico (j^5) ((j+1)^5)).filter fun k =>
      Odd k ∧ nf k r = 2 ∧ ((Ico 1 r).filter fun s => nf k s = 2) = ∅).card ≤ j

/-- In the logarithmic window count the union, regardless of multiplicity. -/
def H2 : Prop :=
  ∀ᶠ j : ℕ in atTop,
    ((Icc 1 (Nat.log 2 j)).biUnion fun r =>
      (Ico (j^5) ((j+1)^5)).filter fun k =>
        Odd k ∧ (Nat.fib (k+r)^2 + Nat.fib r^2).primeFactorsList.length = 2).card ≤ j^3

/-- Catalan's Fibonacci identity for an odd lower index. -/
lemma odd_catalan (k r : ℕ) (hk : Odd k) :
    Nat.fib (k+r)^2 + Nat.fib r^2 = Nat.fib k * Nat.fib (k+2*r) := by
  -- Advancing both Fibonacci pairs changes the sign of their determinant.
  have det (j : ℕ) :
      ((Nat.fib (j+1) : ℤ) * Nat.fib (j+r) - (Nat.fib j : ℤ) * Nat.fib (j+r+1))^2 =
        (Nat.fib r : ℤ)^2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show j.succ + r = j + r + 1 by omega]
      change ((Nat.fib (j+2) : ℤ) * Nat.fib (j+r+1) -
        (Nat.fib (j+1) : ℤ) * Nat.fib (j+r+2))^2 = _
      rw [Nat.fib_add_two, Nat.fib_add_two, Nat.cast_add, Nat.cast_add, ← ih]
      ring
  obtain ⟨m, rfl⟩ := hk
  rw [show 2*m+1+r = m + (m+r) + 1 by omega, Nat.fib_add m (m+r),
    show 2*m+1+2*r = 2*(m+r)+1 by omega, Nat.fib_two_mul_add_one m,
    Nat.fib_two_mul_add_one (m+r)]
  zify
  rw [← det m]
  ring


lemma block_summable (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (h : ∀ᶠ j : ℕ in Filter.atTop,
      (∑ k ∈ Finset.Ico (j^5) ((j+1)^5), f k) ≤ 33 / (j:ℝ)^2) : Summable f := by
  let g := fun j : ℕ ↦ ∑ k ∈ Ico (j^5) ((j+1)^5), f k
  have hg : ∀ j, 0 ≤ g j := fun _ ↦ sum_nonneg fun k _ ↦ hf k
  have hs : Summable g := by
    have hp := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (33 : ℝ)
    refine hp.of_norm_bounded_eventually_nat ?_
    filter_upwards [h] with j hj
    rw [Real.norm_of_nonneg (hg j), ← mul_div_assoc, mul_one]
    exact hj
  have blocks (n : ℕ) : ∑ j ∈ range n, g j = ∑ k ∈ range (n^5), f k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      exact sum_range_add_sum_Ico f (Nat.pow_le_pow_left (Nat.le_succ n) 5)
  refine summable_of_sum_range_le (c := ∑' j, g j) hf fun n ↦ ?_
  calc
    _ ≤ ∑ k ∈ range (n^5), f k :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_self_pow (by decide) n))
        (fun k _ _ ↦ hf k)
    _ = ∑ j ∈ range n, g j := (blocks n).symm
    _ ≤ _ := hs.sum_le_tsum _ fun j _ ↦ hg j


lemma odd_index (k : ℕ) (hk : 5 ≤ k) (hp : (Nat.fib k).Prime) : Odd k := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨m, rfl⟩
  have hm : 3 ≤ m := by omega
  have lo : 2 ≤ Nat.fib m := (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono hm)
  have hi : Nat.fib m < Nat.fib (m+m) :=
    Nat.fib_strictMonoOn (show 2 ≤ m by omega) (show 2 ≤ m+m by omega) (by omega)
  rcases hp.eq_one_or_self_of_dvd _ (Nat.fib_dvd m (m+m) (dvd_add (dvd_refl _) (dvd_refl _))) with h|h <;> omega

lemma one_factor (n : ℕ) (hn : 1 < n) :
    n.primeFactorsList.length = 1 ↔ n.Prime := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp h
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp : p ∈ n.primeFactorsList)
    have hv := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    rw [hp, List.prod_singleton] at hv
    exact hv ▸ hpp
  · intro h
    simpa using congrArg List.length (h.primeFactorsList_pow 1)

/-- Each semiprime test of the quadratic expression detects a pair exactly. -/
lemma hit_iff (k r : ℕ) (hk : Odd k) (h3 : 3 ≤ k) :
    (Nat.fib (k+r)^2 + Nat.fib r^2).primeFactorsList.length = 2 ↔
      (Nat.fib k).Prime ∧ (Nat.fib (k+2*r)).Prime := by
  have h : 1 < Nat.fib k := (show 1 < Nat.fib 3 by decide).trans_le (Nat.fib_mono h3)
  have h' : 1 < Nat.fib (k+2*r) := h.trans_le (Nat.fib_mono (by omega))
  have h1 := (Nat.primeFactorsList_ne_nil _).mpr h
  have h2 := (Nat.primeFactorsList_ne_nil _).mpr h'
  have a := List.length_pos_iff.mpr h1
  have b := List.length_pos_iff.mpr h2
  rw [odd_catalan k r hk, (Nat.perm_primeFactorsList_mul (by omega : Nat.fib k ≠ 0)
    (by omega : Nat.fib (k+2*r) ≠ 0)).length_eq, List.length_append,
    ← one_factor _ h, ← one_factor _ h']
  omega


/-- A block fits into 31 j² bins of width j². Separated starts occupy distinct bins. -/
lemma packing (j : ℕ) (hj : 2 ≤ j) (s : Finset ℕ)
    (hs : s ⊆ Ico (j^5) ((j+1)^5))
    (hsep : ∀ k ∈ s, ∀ l ∈ s, k < l → k + j^2 ≤ l) : s.card ≤ 31*j^2 := by
  have hp : 0 < j^2 := by positivity
  have hlen : (j+1)^5 ≤ j^5 + (31*j^2)*j^2 := by
    have h1 : 1 ≤ j := by omega
    have h2 : j ≤ j^2 := Nat.le_self_pow (by decide) _
    have h3 : j^2 ≤ j^3 := Nat.pow_le_pow_right h1 (by decide)
    have h4 : j^3 ≤ j^4 := Nat.pow_le_pow_right h1 (by decide)
    linarith only [h1,h2,h3,h4]
  let bin := fun k : ℕ => (k-j^5) / j^2
  have sep (k : ℕ) (hk : k ∈ s) (l : ℕ) (hl : l ∈ s) (he : bin k = bin l) :
      ¬ k < l := by
    intro h
    have ha := (mem_Ico.mp (hs hk)).1
    have hb := hsep k hk l hl h
    have hc := Nat.lt_mul_div_succ (l-j^5) hp
    have hd := Nat.div_mul_le_self (k-j^5) (j^2)
    unfold bin at he
    rw [← he, Nat.mul_add, Nat.mul_one, Nat.mul_comm (j^2)] at hc
    omega
  apply le_trans _ (card_range (31*j^2)).le
  apply card_le_card_of_injOn bin
  · intro k hk
    obtain ⟨hlo,h⟩ := mem_Ico.mp (hs hk)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  · intro k hk l hl he
    exact le_antisymm (le_of_not_gt (sep l hl k hk he.symm)) (le_of_not_gt (sep k hk l hl he))

/-- Starts without any partner at a distance 2,4,...,2j² are sparse. -/
lemma isolated_count (j : ℕ) (hj : 2 ≤ j) (s : Finset ℕ)
    (hs : s ⊆ Ico (j^5) ((j+1)^5))
    (hp : ∀ k ∈ s, (Nat.fib k).Prime)
    (hn : ∀ k ∈ s, ∀ r ∈ Icc 1 (j^2), ¬ (Nat.fib (k+2*r)).Prime) :
    s.card ≤ 31*j^2 := by
  have big : 5 ≤ j^5 := (show 5 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left hj 5)
  have odd (k : ℕ) (hk : k ∈ s) : Odd k :=
    odd_index k (big.trans (mem_Ico.mp (hs hk)).1) (hp k hk)
  apply packing j hj s hs
  intro k hk l hl hkl
  by_contra! hnear
  obtain ⟨a, ha⟩ := odd k hk
  obtain ⟨b, hb⟩ := odd l hl
  have he : l = k+2*(b-a) := by omega
  exact hn k hk (b-a) (mem_Icc.mpr ⟨by omega, by omega⟩) (he ▸ hp l hl)


lemma first_count (j L : ℕ) (C : ℕ → Finset ℕ) (U : Finset ℕ)
    (h : ∀ r ∈ Icc 1 (j^2), L < r → (C r).card ≤ j)
    (hs : ∀ r ∈ Icc 1 L, C r ⊆ U) (hU : U.card ≤ j^3) :
    ((Icc 1 (j^2)).biUnion C).card ≤ 2 * j^3 := by
  let R := (Icc 1 (j^2)).filter fun r => L < r
  have hR : R.card ≤ j^2 := by
    apply le_trans (card_le_card (filter_subset _ _))
    simp
  have hbig : (R.biUnion C).card ≤ j^3 := by
    calc
      _ ≤ ∑ r ∈ R, (C r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ R, j := sum_le_sum fun r hr =>
        h r (mem_filter.mp hr).1 (mem_filter.mp hr).2
      _ = R.card * j := by rw [sum_const, smul_eq_mul]
      _ ≤ j^2 * j := Nat.mul_le_mul_right j hR
      _ = _ := by ring
  have sub : (Icc 1 (j^2)).biUnion C ⊆ U ∪ R.biUnion C := by
    intro k hk
    obtain ⟨r,hr,hk'⟩ := mem_biUnion.mp hk
    rcases le_or_gt r L with hle | hgt
    · exact mem_union_left _ (hs r (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, hle⟩) hk')
    · exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,hgt⟩,hk'⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- Combine short-window occupancy, the first-shift histogram and isolated starts. -/
lemma block_count (h₁ : H1) (h₂ : H2) :
    ∀ᶠ j : ℕ in atTop,
    ((Ico (j^5) ((j+1)^5)).filter fun k => (Nat.fib k).Prime).card ≤ 33*j^3 := by
  unfold H1 at h₁
  unfold H2 at h₂
  filter_upwards [h₁,h₂,eventually_ge_atTop 2] with j h₁j h₂j hj
  let I := Ico (j^5) ((j+1)^5)
  let R := Icc 1 (j^2)
  let S := I.filter fun k => (Nat.fib k).Prime
  let nf := fun k r : ℕ => (Nat.fib (k+r)^2 + Nat.fib r^2).primeFactorsList.length
  let C := fun r : ℕ => I.filter fun k =>
    Odd k ∧ nf k r = 2 ∧ ((Ico 1 r).filter fun s => nf k s = 2) = ∅
  let P := R.biUnion C
  have hP : P.card ≤ 2*j^3 := by
    refine first_count j (Nat.log 2 j) C _ h₁j ?_ h₂j
    intro r hr k hk
    obtain ⟨hI, ho, hhit, _⟩ := mem_filter.mp hk
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hI, ho, hhit⟩⟩
  have big : 5 ≤ j^5 := (show 5 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left hj 5)
  have hI : S ⊆ I := filter_subset _ _
  have odd (k : ℕ) (hk : k ∈ S) : Odd k :=
    odd_index k (big.trans (mem_Ico.mp (hI hk)).1) (mem_filter.mp hk).2
  have paired (k : ℕ) (hk : k ∈ S) (r : ℕ) (hr : r ∈ R) (hh : nf k r = 2) :
      k ∈ P := by
    let A := R.filter fun s => nf k s = 2
    have hA : A.Nonempty := ⟨r, mem_filter.mpr ⟨hr,hh⟩⟩
    let a := A.min' hA
    obtain ⟨ha,he⟩ := mem_filter.mp (show a ∈ A from min'_mem A hA)
    refine mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hI hk, odd k hk, he, ?_⟩⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs', hn⟩ := mem_filter.mp hs
    obtain ⟨hlo,hlt⟩ := mem_Ico.mp hs'
    have hsR := mem_Icc.mpr ⟨hlo,hlt.le.trans (mem_Icc.mp ha).2⟩
    exact hlt.not_ge (min'_le A s (mem_filter.mpr ⟨hsR,hn⟩))
  have hsep : (S \ P).card ≤ 31*j^2 := by
    have hprime (k : ℕ) (hk : k ∈ S) : (Nat.fib k).Prime := (mem_filter.mp hk).2
    refine isolated_count j hj _ (fun k hk => hI (mem_sdiff.mp hk).1)
      (fun k hk => hprime k (mem_sdiff.mp hk).1) ?_
    intro k hk r hr hh
    obtain ⟨hkS,hkP⟩ := mem_sdiff.mp hk
    have hk5 := big.trans (mem_Ico.mp (hI hkS)).1
    exact hkP (paired k hkS r hr ((hit_iff k r (odd k hkS) (by omega)).mpr
      ⟨(mem_filter.mp hkS).2, hh⟩))
  have hsub : S ⊆ (S \ P) ∪ P := by
    intro k hk
    by_cases hp : k ∈ P
    · exact mem_union_right _ hp
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,hp⟩)
  have h23 : j^2 ≤ j^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  change S.card ≤ 33*j^3
  omega


lemma from_count (S : ℕ → Prop) [DecidablePred S]
    (hc : ∀ᶠ j : ℕ in atTop, ((Ico (j^5) ((j+1)^5)).filter S).card ≤ 33*j^3) :
    Summable (fun k : ℕ => if S k then (1:ℝ)/k else 0) := by
  apply block_summable _ (by intro k; split <;> positivity)
  filter_upwards [hc, eventually_ge_atTop 1] with j hj hj1
  have hj0 : 0 < j := by omega
  let A := (Ico (j^5) ((j+1)^5)).filter S
  rw [← sum_filter]
  calc
    _ ≤ ∑ _k ∈ A, (1:ℝ)/(j:ℝ)^5 := by
      refine sum_le_sum fun k hk => ?_
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hk).1).1)
    _ = (A.card : ℝ) * (1 / (j:ℝ)^5) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (33*(j:ℝ)^3) * (1 / (j:ℝ)^5) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    _ = _ := by field_simp

/-- Unconditional convergence on the starts with no prime partner at
k+2r for any positive shift satisfying r⁵ ≤ k². -/
lemma isolated_sum (S : ℕ → Prop) [DecidablePred S]
    (hp : ∀ k, S k → (Nat.fib k).Prime)
    (hs : ∀ k, S k → ∀ r : ℕ, 1 ≤ r → r^5 ≤ k^2 → ¬ (Nat.fib (k+2*r)).Prime) :
    Summable (fun k : ℕ => if S k then (1:ℝ)/k else 0) := by
  apply from_count
  filter_upwards [eventually_ge_atTop 2] with j hj
  have h23 : j^2 ≤ j^3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine le_trans (isolated_count j hj _ (filter_subset _ _)
    (fun k hk => hp k (mem_filter.mp hk).2) ?_) (by omega)
  intro k hk r hr
  obtain ⟨hI,ht⟩ := mem_filter.mp hk
  apply hs k ht r (mem_Icc.mp hr).1
  calc
    r^5 ≤ (j^2)^5 := Nat.pow_le_pow_left (mem_Icc.mp hr).2 _
    _ = (j^5)^2 := by ring
    _ ≤ k^2 := Nat.pow_le_pow_left (mem_Ico.mp hI).1 _

theorem main : H1 → H2 → OMA.R_oeis_a261312_R1.H1 := by
  intro h₁ h₂
  exact from_count (fun k => (Nat.fib k).Prime) (block_count h₁ h₂)


end OMA.R_oeis_a261312_R1_H1_R1

