import OMAStatements.S_oeis_a350768

-- Credit: @amp2600
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93a5fc4eeb66844754f95b1c5691eb4a3b20d41c/proofs/oeis-a350768.R1.H1.lean
-- Credit: @mjkang-estrella for the prefix and emission calculation adapted below.

namespace OMA.R_oeis_a350768_R2

open OMA.S_oeis_a350768 Filter

/- Let A(j,t) count the labels that have made their j-th appearance
by prefix t+1. At times b(n) = floor(n^3/512), separate two questions.
H1 concerns the number of arrivals within a single stream.
H2 compares the progress of two different streams two blocks apart.
Neither assumes a bound on the number of times a label can occur. -/

def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
    ((terms (n^3/512)).toFinset.filter fun x => j ≤ (terms (n^3/512)).count x).card + B ≤
    ((terms ((n+1)^3/512)).toFinset.filter fun x => j ≤ (terms ((n+1)^3/512)).count x).card

def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ n : ℕ in atTop,
    ((terms ((n+2)^3/512)).toFinset.filter fun x => j+1 ≤ (terms ((n+2)^3/512)).count x).card ≤
    ((terms (n^3/512)).toFinset.filter fun x => j ≤ (terms (n^3/512)).count x).card

lemma monotone_arrivals (j s t : ℕ) (hst : s ≤ t) :
    ((terms s).toFinset.filter fun x => j ≤ (terms s).count x).card ≤
    ((terms t).toFinset.filter fun x => j ≤ (terms t).count x).card := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    apply ih.trans
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, List.mem_toFinset] at hx ⊢
    rw [terms, List.count_cons]
    exact ⟨List.mem_cons_of_mem _ hx.1, by omega⟩

lemma locate (N t : ℕ) (h : (N+1)^3/512 ≤ t) :
    ∃ n : ℕ, N ≤ n ∧ (n+1)^3/512 ≤ t ∧ t < (n+2)^3/512 := by
  have ex : ∃ k : ℕ, t < (k+1)^3/512 := by
    refine ⟨512*(t+1), ?_⟩
    have ht : 512*(t+1)+1 ≤ (512*(t+1)+1)^3 :=
      Nat.le_self_pow (by decide) _
    omega
  let k := Nat.find ex
  have hk : t < (k+1)^3/512 := Nat.find_spec ex
  have hkn : N < k := by
    by_contra! hn
    have hp : (k+1)^3/512 ≤ (N+1)^3/512 :=
      Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 3)
    omega
  refine ⟨k-1, by omega, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min ex (show k-1 < Nat.find ex by change k-1 < k; omega))
  · rwa [show k-1+2 = k+1 by omega]

lemma many_exact (h₁ : H1) (h₂ : H2) (j : ℕ) (hj : 0 < j) (B : ℕ) :
    ∀ᶠ t : ℕ in atTop, B ≤ ((terms t).toFinset.filter fun x => (terms t).count x = j).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h₁ j hj B).and (h₂ j hj))
  refine eventually_atTop.2 ⟨(N+1)^3/512, fun t ht => ?_⟩
  obtain ⟨n,hn,hl,hu⟩ := locate N t ht
  obtain ⟨ha,hb⟩ := hN n hn
  have hlow := ha.trans (monotone_arrivals j _ t hl)
  have hhigh := (monotone_arrivals (j+1) t _ hu.le).trans hb
  let S := (terms t).toFinset
  let c := fun x => (terms t).count x
  have hs : S.filter (fun x => j ≤ c x) ⊆
      (S.filter fun x => j+1 ≤ c x) ∪ (S.filter fun x => c x = j) := by
    intro x hx
    obtain ⟨hxS, hjx⟩ := Finset.mem_filter.mp hx
    rcases hjx.eq_or_lt with he | hlt
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS,he.symm⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS,hlt⟩)
  have hcard := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  dsimp only [S,c] at hcard
  omega

lemma prefix_len (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n h => simp [terms, h]

lemma emit_next (t : ℕ) : a (t + 2) = OMA.S_oeis_a350768.next (terms t) := by
  simp [a, terms, List.getD, prefix_len]

lemma emit (t : ℕ) :
    ∃ k : ℕ, 0 < k ∧ a (t+2) = k *
      ((terms t).toFinset.filter fun x => (terms t).count x = k).card := by
  let l := terms t
  let k := l.count (l.getD 0 0)
  have hmem : l.getD 0 0 ∈ l := by
    cases t <;> simp [l, terms, List.getD]
  refine ⟨k, List.count_pos_iff.mpr hmem, ?_⟩
  rw [emit_next]
  let keep : ℕ → Bool := fun x => decide (l.count x = k)
  change (l.filter keep).length = k * (l.toFinset.filter fun x => l.count x = k).card
  rw [← List.sum_toFinset_count_eq_length]
  have hs : (l.filter keep).toFinset = l.toFinset.filter fun x => l.count x = k := by
    ext x
    simp [keep]
  rw [← hs, mul_comm, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  rw [List.count_filter hx']
  exact of_decide_eq_true hx'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350768.main := by
  intro h₁ h₂ v hv
  have hlarge : ∀ᶠ t : ℕ in atTop, ∀ j ∈ Finset.range (v+1), 0 < j →
      v+1 ≤ ((terms t).toFinset.filter fun x => (terms t).count x = j).card := by
    rw [eventually_all_finset]
    intro j _
    by_cases hj : 0 < j
    · exact (many_exact h₁ h₂ j hj (v+1)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => False.elim (hj h))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hlarge
  apply (Finset.range (N+2)).finite_toSet.subset
  rintro n ⟨_,he⟩
  change n ∈ Finset.range (N+2)
  rw [Finset.mem_range]
  by_contra! hx
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  obtain ⟨k,hk,hout⟩ := emit t
  rw [show n = t+2 by omega, hout] at he
  let z := ((terms t).toFinset.filter fun x => (terms t).count x = k).card
  change k*z = v at he
  have hz : 0 < z := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at he
    omega
  have hkv := Nat.le_mul_of_pos_right k hz
  have hzv := Nat.le_mul_of_pos_left z hk
  have hb : v+1 ≤ z := hN t (by omega) k (Finset.mem_range.mpr (by omega)) hk
  omega

end OMA.R_oeis_a350768_R2

