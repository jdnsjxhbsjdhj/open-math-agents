import OMAStatements.S_oeis_a240697

/-!
# A240697 via two signed sums over sifted quadruples
-- Credit: @Geespe

For 2 ≤ p < n - 3 put q = 2n - 6 - p. Keep p if all four integers
p, p+6, q, q+6 are prime or have least prime factor greater than four
times their cube root. A surviving composite has just two prime factors
counted with multiplicity. Give a prime sign +1 and a composite sign -1.

H1 bounds the sum of the four signs from below. H2 bounds the sum of the
four products of three signs from below. For each tuple their sum is 8
if every entry is prime, -8 if every entry is composite and 0 otherwise.
Neither estimate requires a fourfold product of signs. The estimates are
unproved. The six indices set aside in both have explicit witnesses below.
-/

namespace OMA.R_oeis_a240697_R3

open OMA.S_oeis_a240697

private lemma extract {A : Finset ℕ} {F G : ℕ → ℤ}
    (h₁ : (A.card : ℤ) < 2 * ∑ p ∈ A, F p)
    (h₂ : -(A.card : ℤ) ≤ 2 * ∑ p ∈ A, G p) :
    ∃ p ∈ A, 0 < F p + G p := by
  by_contra! h
  have hn : (∑ p ∈ A, (F p + G p)) ≤ 0 := Finset.sum_nonpos h
  rw [Finset.sum_add_distrib] at hn
  omega

private lemma signs {a b c d : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (h : 0 < a + b + c + d + (a * b * (c + d) + (a + b) * c * d)) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num at *

private lemma ordered_gap {p q n : ℕ} (hp : p.Prime) (hp' : (p + 6).Prime)
    (hq : q.Prime) (hq' : (q + 6).Prime) (hlt : p < q) (hs : p + q + 6 = 2 * n) :
    ∃ d ≤ 6, IsGap n d := by
  by_cases h : p + 6 ≤ q
  · exact ⟨6, le_rfl, p, p+6, q, q+6, hp, hp', hq, hq', by omega, h, by omega,
      by omega, by omega, by omega⟩
  · exact ⟨q-p, by omega, p, q, p+6, q+6, hp, hq, hp', hq', hlt, by omega, by omega,
      by omega, by omega, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbf294432bbc691732bc9029273a71c713ea7c4f/reductions/oeis-a240697.R1.lean#L9-L24 (via LTS Wiki)
private theorem exists_small_gap (n : ℕ) (h : ∃ d ≤ 6, IsGap n d) :
    a n = 2 ∨ a n = 4 ∨ a n = 6 := by
  obtain ⟨d, hd, hg⟩ := h
  have hle : a n ≤ d := Nat.sInf_le (s := {x | IsGap n x}) hg
  have ha : IsGap n (a n) := Nat.sInf_mem (s := {x | IsGap n x}) ⟨d, hg⟩
  obtain ⟨p1, p2, p3, p4, hp1, hp2, _, hp4, h12, h23, h34, h14, _, hap⟩ := ha
  have h1 : p1 % 2 = 1 := by
    rcases hp1.eq_two_or_odd with h | h
    · rcases hp4.eq_two_or_odd with hf | hf <;> omega
    · exact h
  have h2 : p2 % 2 = 1 := by
    rcases hp2.eq_two_or_odd with h | h
    · have := hp1.two_le
      omega
    · exact h
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbf294432bbc691732bc9029273a71c713ea7c4f/reductions/oeis-a240697.R1.lean#L32-L42 (via LTS Wiki)
set_option maxRecDepth 10000 in
private theorem exceptional_gaps {n : ℕ} (hn : n ∈ ({5, 7, 8, 9, 10, 716} : Finset ℕ)) :
    ∃ d ≤ 6, IsGap n d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, 3, 5, 5, 7, by decide⟩
  · exact ⟨4, by decide, 3, 7, 7, 11, by decide⟩
  · exact ⟨2, by decide, 3, 5, 11, 13, by decide⟩
  · exact ⟨2, by decide, 5, 7, 11, 13, by decide⟩
  · exact ⟨4, by decide, 3, 7, 13, 17, by decide⟩
  · exact ⟨2, by decide, 3, 5, 1427, 1429, by decide⟩

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ listed → n ∉ ({5, 7, 8, 9, 10, 716} : Finset ℕ) →
    let r := fun k : ℕ => k.minFac ^ 3 > 64 * k ∨ (k ≤ 8 ∧ k.Prime)
    let s := fun k : ℕ => if k < k.minFac ^ 2 then (1 : ℤ) else -1
    let Q := fun p : ℕ => 2 * n - 6 - p
    let A := (Finset.Ico 2 (n - 3)).filter fun p =>
      r p ∧ r (p + 6) ∧ r (Q p) ∧ r (Q p + 6)
    (A.card : ℤ) < 2 * ∑ p ∈ A, (s p + s (p + 6) + s (Q p) + s (Q p + 6))

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ listed → n ∉ ({5, 7, 8, 9, 10, 716} : Finset ℕ) →
    let r := fun k : ℕ => k.minFac ^ 3 > 64 * k ∨ (k ≤ 8 ∧ k.Prime)
    let s := fun k : ℕ => if k < k.minFac ^ 2 then (1 : ℤ) else -1
    let Q := fun p : ℕ => 2 * n - 6 - p
    let A := (Finset.Ico 2 (n - 3)).filter fun p =>
      r p ∧ r (p + 6) ∧ r (Q p) ∧ r (Q p + 6)
    (-(A.card : ℤ)) ≤ 2 * ∑ p ∈ A,
      (s p * s (p + 6) * (s (Q p) + s (Q p + 6)) +
        (s p + s (p + 6)) * s (Q p) * s (Q p + 6))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240697.main := by
  intro h₁ h₂ n hn hu
  apply exists_small_gap
  by_cases he : n ∈ ({5, 7, 8, 9, 10, 716} : Finset ℕ)
  · exact exceptional_gaps he
  let s := fun k : ℕ => if k < k.minFac ^ 2 then (1 : ℤ) else -1
  let Q := fun p : ℕ => 2 * n - 6 - p
  have hs (k : ℕ) : s k = 1 ∨ s k = -1 := by unfold s; split <;> simp
  have pos (k : ℕ) (hk : 0 < k) (h : s k = 1) : k.Prime := by
    by_contra hc
    have hl := Nat.minFac_sq_le_self hk hc
    simp [s, not_lt.mpr hl] at h
  obtain ⟨p, hp, h⟩ := extract (h₁ n hn hu he) (h₂ n hn hu he)
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
  have hlt : p < Q p := by unfold Q; omega
  obtain ⟨ha, hb, hc, hd⟩ := signs (hs p) (hs (p + 6)) (hs (Q p)) (hs (Q p + 6)) h
  exact ordered_gap (pos p (by omega) ha) (pos (p+6) (by omega) hb)
    (pos (Q p) (by omega) hc) (pos (Q p+6) (by omega) hd) hlt (by unfold Q; omega)

end OMA.R_oeis_a240697_R3
