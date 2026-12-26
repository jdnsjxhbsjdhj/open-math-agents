import OMAReductions.R_arxiv_2511_05603_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2511_05603_R1_H2_R1

private theorem between_prime_endpoints (n : ℕ) (hn : 2 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ^ 2 ∧ (n + 1) ^ 2 ≤ q ∧
      (Finset.Ioo p q).filter Nat.Prime =
        (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime := by
  let p := Nat.findGreatest Nat.Prime (n ^ 2)
  have hex : ∃ q : ℕ, (n + 1) ^ 2 ≤ q ∧ q.Prime :=
    Nat.exists_infinite_primes _
  let q := Nat.find hex
  have htwo : 2 ≤ n ^ 2 := by nlinarith
  have hp : p.Prime := Nat.findGreatest_spec htwo Nat.prime_two
  have hpn : p < n ^ 2 :=
    lt_of_le_of_ne (Nat.findGreatest_le _) fun he => Nat.Prime.not_prime_pow le_rfl (he ▸ hp)
  have hq : (n + 1) ^ 2 ≤ q ∧ q.Prime := Nat.find_spec hex
  refine ⟨p, q, hp, hq.2, hpn, hq.1, ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hpr, hrq⟩, hr⟩
    refine ⟨⟨?_, ?_⟩, hr⟩
    · by_contra! h
      exact (not_le_of_gt hpr) (Nat.le_findGreatest h hr)
    · by_contra! h
      exact Nat.find_min hex hrq ⟨h, hr⟩
  · rintro ⟨⟨hl, hu⟩, hr⟩
    exact ⟨⟨hpn.trans hl, hu.trans_le hq.1⟩, hr⟩

/-- The finite range from 101 to 4096. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 4096 →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

/-- Prime endpoints with at most one prime strictly between them cannot
straddle two square boundaries once the right endpoint is at least 4098 squared. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → 4097 < q.sqrt →
    ((Finset.Ioo p q).filter Nat.Prime).card ≤ 1 → q.sqrt ≤ p.sqrt + 1

theorem main : H1 → H2 → OMA.R_arxiv_2511_05603_R1.H2 := by
  intro hfinite hgap n hn hsmall
  by_cases hlarge : n ≤ 4096
  · exact hfinite n hsmall hlarge
  · obtain ⟨p, q, hp, hq, hpn, hnq, hinterval⟩ :=
      between_prime_endpoints n (by omega)
    by_contra! hcount
    have hsqrtP : p.sqrt < n := Nat.sqrt_lt'.2 hpn
    have hsqrtQ : n + 1 ≤ q.sqrt := Nat.le_sqrt'.2 hnq
    have hpq : p < q := by nlinarith
    have hcard : ((Finset.Ioo p q).filter Nat.Prime).card ≤ 1 := by
      rw [hinterval]
      omega
    have := hgap p q hp hq hpq (by omega) hcard
    omega

/-- The endpoint bound also follows from the parent statement. -/
theorem endpoint_of_parent (hparent : OMA.R_arxiv_2511_05603_R1.H2) : H2 := by
  intro p q hp hq hpq hthreshold hcount
  by_contra! hspan
  let n := max 4097 (p.sqrt + 1)
  have hnl : 4097 ≤ n := le_max_left _ _
  have hnr : p.sqrt < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hnq : n < q.sqrt := max_lt hthreshold hspan
  have hleft : p < n ^ 2 := Nat.sqrt_lt'.1 hnr
  have hright : (n + 1) ^ 2 ≤ q := Nat.le_sqrt'.1 hnq
  have hsubset : (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime ⊆
      (Finset.Ioo p q).filter Nat.Prime := by
    intro r hr
    rcases Finset.mem_filter.1 hr with ⟨hr, hprime⟩
    rcases Finset.mem_Ioo.1 hr with ⟨hl, hu⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hleft.trans hl, hu.trans_le hright⟩, hprime⟩
  have := Finset.card_le_card hsubset
  have := hparent n (by omega) (by omega)
  omega

end OMA.R_arxiv_2511_05603_R1_H2_R1
