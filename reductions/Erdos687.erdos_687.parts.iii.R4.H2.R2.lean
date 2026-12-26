import OMAReductions.R_Erdos687_erdos_687_parts_iii_R4

open Filter

namespace OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R2

private lemma descend {a b t : ℕ} (hab : a ≤ b) (ht : t.Coprime (primorial b)) :
    t.Coprime (primorial a) := by
  by_contra h
  obtain ⟨p, hp, hd, ha⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, hp, hd, hp.dvd_primorial_iff.mpr ((hp.dvd_primorial_iff.mp ha).trans hab)⟩ ht

/- At the square-root cutoff the interval has length at least the cutoff
raised to 2 + 2ε. Thus H1 is in the classical lower linear sieve range,
with considerable slack compared with the expected order L / log x. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ b : ℕ,
    x ≤ Nat.sqrt x * ((Finset.Icc 1 ⌈(x : ℝ) ^ (1 + ε)⌉₊).filter
      (fun m ↦ (b + m).Coprime (primorial (Nat.sqrt x)))).card

/-- Local concentration problem. Provided there are at least x/n survivors,
the new primes in (n,2n] together hit at most half of them.
The condition on the input size avoids demanding a relative estimate
for arbitrarily sparse sets. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ b n : ℕ, b.Coprime (primorial x) →
    Nat.sqrt x ≤ n → n < x →
    let S := (Finset.Icc 1 ⌈(x : ℝ) ^ (1 + ε)⌉₊).filter
      (fun m ↦ (b + m).Coprime (primorial n))
    x ≤ n * S.card →
    2 * (S.filter (fun m ↦ ∃ p ∈ Finset.Ioc n (2 * n), Nat.Prime p ∧ p ∣ b + m)).card
      ≤ S.card

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R4.H2 := by
  intro h1 h2 ε hε
  filter_upwards [h1 ε hε, h2 ε hε, eventually_ge_atTop 1] with x hs hd hx
  intro b _ _ hb _ _
  let I := Finset.Icc 1 ⌈(x : ℝ) ^ (1 + ε)⌉₊
  let S := fun n : ℕ ↦ I.filter (fun m ↦ (b + m).Coprime (primorial n))
  have step (n : ℕ) (hn : Nat.sqrt x ≤ n) (hlt : n < x)
      (hc : x ≤ n * (S n).card) : x ≤ (2 * n) * (S (2 * n)).card := by
    let hit := fun m : ℕ ↦ ∃ p ∈ Finset.Ioc n (2 * n), Nat.Prime p ∧ p ∣ b + m
    have bound : 2 * ((S n).filter hit).card ≤ (S n).card := hd b n hb hn hlt hc
    have sub : (S n).filter (fun m ↦ ¬ hit m) ⊆ S (2 * n) := by
      intro m hm
      obtain ⟨hm, hmiss⟩ := Finset.mem_filter.mp hm
      obtain ⟨hi, hcop⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨hi, ?_⟩
      by_contra h
      obtain ⟨p, hp, hdiv, hle⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply hmiss
      refine ⟨p, Finset.mem_Ioc.mpr ⟨?_, hp.dvd_primorial_iff.mp hle⟩, hp, hdiv⟩
      by_contra! hpn
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp, hdiv, hp.dvd_primorial_iff.mpr hpn⟩ hcop
    have hsub := Finset.card_le_card sub
    have hsum := Finset.card_filter_add_card_filter_not (s := S n) hit
    have aux : (S n).card ≤ 2 * (S (2 * n)).card := by omega
    exact (hc.trans (Nat.mul_le_mul_left n aux)).trans_eq (by ring)
  suffices ∃ n : ℕ, x ≤ n ∧ x ≤ n * (S n).card by
    obtain ⟨n, hn, hc⟩ := this
    have pos : 0 < (S n).card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hx hc)
    obtain ⟨m, hm⟩ := Finset.card_pos.mp pos
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hm
    exact ⟨m, hi, descend hn hp⟩
  suffices ∀ k n : ℕ, x ≤ n + k → Nat.sqrt x ≤ n → x ≤ n * (S n).card →
      ∃ t : ℕ, x ≤ t ∧ x ≤ t * (S t).card from
    this x (Nat.sqrt x) (by omega) le_rfl (hs b)
  intro k
  induction k with
  | zero => exact fun n h _ hc ↦ ⟨n, by omega, hc⟩
  | succ k ih =>
    intro n h hn hc
    by_cases hnx : n < x
    · have hpos : 0 < n := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hx hc)
      exact ih (2 * n) (by omega) (by omega) (step n hn hnx hc)
    · exact ⟨n, by omega, hc⟩

end OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R2
