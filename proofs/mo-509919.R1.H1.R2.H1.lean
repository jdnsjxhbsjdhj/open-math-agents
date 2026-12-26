import OMAReductions.R_mo_509919_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509919_R1_H1_R2_H1

open OMA.S_mo_509919
open Div509

/-- The selected prefix of k smallest divisors of n as a Finset. -/
def prefSet (k n : ℕ) : Finset ℕ :=
  ((n.divisors.sort (· ≤ ·)).take k).toFinset

lemma prefSet_card {k n : ℕ} (hk : k ≤ n.divisors.card) :
    (prefSet k n).card = k := by
  unfold prefSet
  have hnd : ((n.divisors.sort (· ≤ ·)).take k).Nodup :=
    (Finset.sort_nodup _ _).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hk

lemma prefSet_sum {k n : ℕ} (hw : n = sumSqSmallestDivisors k n) :
    ∑ d ∈ prefSet k n, d^2 = n := by
  unfold prefSet
  have hnd : ((n.divisors.sort (· ≤ ·)).take k).Nodup :=
    (Finset.sort_nodup _ _).take
  exact (List.sum_toFinset _ hnd).trans hw.symm

lemma prefSet_dvd {k n d : ℕ} (hd : d ∈ prefSet k n) : d ∣ n :=
  dvd_of_mem_prefix (List.mem_toFinset.mp hd)

lemma prefSet_subset_divisors {k n : ℕ} (hn : n ≠ 0) :
    prefSet k n ⊆ n.divisors := by
  intro d hd
  exact Nat.mem_divisors.mpr ⟨prefSet_dvd hd, hn⟩

lemma prefSet_one {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : 1 ∈ prefSet k n :=
  List.mem_toFinset.mpr (one_mem_prefix hk hn)

lemma prefSet_down {k n x y : ℕ} (hn : n ≠ 0) (hx : x ∣ n) (hxy : x ≤ y)
    (hy : y ∈ prefSet k n) : x ∈ prefSet k n :=
  List.mem_toFinset.mpr (mem_prefix_of_dvd_le hn hx hxy (List.mem_toFinset.mp hy))

lemma prefSet_odd_prime {k n p : ℕ} (hn : Odd n) (hp : p.Prime) (hpn : p ∣ n)
    (hw : n = sumSqSmallestDivisors k n) : p ∈ prefSet k n :=
  List.mem_toFinset.mpr (odd_prime_in_prefix hn hp hpn hw)

lemma prefSet_sq_lt {k n d : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n.divisors.card)
    (hw : n = sumSqSmallestDivisors k n) (hd : d ∈ prefSet k n) : d^2 < n := by
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := Nat.eq_zero_of_le_zero h
    simp [h0] at hk
    omega
  have hsum := prefSet_sum hw
  have h1 : 1 ∈ prefSet k n := prefSet_one (by omega) hn
  by_cases hd1 : d = 1
  · subst hd1
    have hcard : 1 < (prefSet k n).card := by rw [prefSet_card hk]; omega
    obtain ⟨x, hx, hx1⟩ := Finset.exists_mem_ne hcard 1
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos (prefSet_dvd hx) hn
    have hsub : ({1, x} : Finset ℕ) ⊆ prefSet k n := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun z => z^2) hsub
    rw [Finset.sum_pair hx1.symm, hsum] at hle
    have : 2 ≤ x := by omega
    nlinarith
  · have hsub : ({1, d} : Finset ℕ) ⊆ prefSet k n := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun z => z^2) hsub
    rw [Finset.sum_pair (Ne.symm hd1), hsum] at hle
    omega

lemma two_mul_le_divisors_card {k n : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n.divisors.card)
    (hw : n = sumSqSmallestDivisors k n) : 2 * k ≤ n.divisors.card := by
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := Nat.eq_zero_of_le_zero h
    simp [h0] at hk
    omega
  let S := prefSet k n
  let T := S.image (fun d => n / d)
  have hSsub : S ⊆ n.divisors := prefSet_subset_divisors hn.ne'
  have hTsub : T ⊆ n.divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (prefSet_dvd hd), hn.ne'⟩
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨d, hdS, rfl⟩ := Finset.mem_image.mp hxT
    have h1 : d^2 < n := prefSet_sq_lt hk2 hk hw hdS
    have h2 : (n / d)^2 < n := prefSet_sq_lt hk2 hk hw hxS
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (prefSet_dvd hdS)
    have hsq : d^2 * (n / d)^2 = n^2 := by rw [← mul_pow, hmul]
    nlinarith
  have hinj : Set.InjOn (fun d => n / d) (S : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' (prefSet_dvd hd₁)
    have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' (prefSet_dvd hd₂)
    have hpos : 0 < n / d₁ := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at h1
      omega
    dsimp only at heq
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_right (heq ▸ hpos) (h1.trans h2.symm)
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
  have hUcard : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj
  have hle : (S ∪ T).card ≤ n.divisors.card := Finset.card_le_card (Finset.union_subset hSsub hTsub)
  rw [hUcard, hTcard, prefSet_card hk] at hle
  omega

lemma no_common_prime_in_pref {k n p : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n) (hw : n = sumSqSmallestDivisors k n)
    (hall : ∀ d ∈ prefSet k n, d = 1 ∨ p ∣ d) : False := by
  have h1 : 1 ∈ prefSet k n := prefSet_one hk hn
  have hsum : ∑ d ∈ prefSet k n, d^2 = n := prefSet_sum hw
  rw [← Finset.add_sum_erase _ _ h1, one_pow] at hsum
  have hdvd : p ∣ ∑ d ∈ (prefSet k n).erase 1, d^2 := by
    apply Finset.dvd_sum
    intro d hd
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
    have hpd : p ∣ d := (hall d hmem).resolve_left hne
    exact hpd.trans (dvd_pow_self d (by decide))
  have h1dvd : p ∣ 1 := (Nat.dvd_add_left hdvd).mp (hsum.symm ▸ hpn)
  exact hp.not_dvd_one h1dvd

lemma odd_card_of_odd {k n : ℕ} (hk : k ≤ n.divisors.card)
    (hw : n = sumSqSmallestDivisors k n) (hodd : Odd n) : Odd k := by
  have hsum : ∑ d ∈ prefSet k n, d^2 = n := prefSet_sum hw
  rw [← prefSet_card hk]
  have hodd_sum : Odd (∑ d ∈ prefSet k n, d^2) := hsum.symm ▸ hodd
  have h := (Finset.odd_sum_iff_odd_card_odd (s := prefSet k n) (fun d => d^2)).mp hodd_sum
  have hfil : (prefSet k n).filter (fun d => Odd (d^2)) = prefSet k n := by
    ext d
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hd
    have hdvd := prefSet_dvd hd
    obtain ⟨m, hm⟩ := hdvd
    exact (Nat.odd_mul.mp (hm ▸ hodd)).1.pow
  rw [hfil] at h
  exact h

lemma sq_mod_four_zmod (d : ℕ) : ((d^2 : ℕ) : ZMod 4) = if Odd d then 1 else 0 := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hno : ¬ Odd (m + m) := by rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul m)
    rw [if_neg hno]
    have h4 : 4 ∣ (m + m)^2 := ⟨m * m, by ring⟩
    exact (ZMod.natCast_eq_zero_iff _ 4).mpr h4
  · have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [if_pos ho]
    have hmod : (2 * m + 1)^2 ≡ 1 [MOD 4] := by
      have : (2 * m + 1)^2 = 4 * (m^2 + m) + 1 := by ring
      rw [this]
      simp [Nat.ModEq]
    exact (ZMod.natCast_eq_natCast_iff _ _ 4).mpr hmod

lemma odd_count_mod_four {k n : ℕ} (hw : n = sumSqSmallestDivisors k n) :
    ((prefSet k n).filter Odd).card ≡ n [MOD 4] := by
  have hsum : ∑ d ∈ prefSet k n, d^2 = n := prefSet_sum hw
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  have hc : ((n : ℕ) : ZMod 4) = ∑ d ∈ prefSet k n, ((d^2 : ℕ) : ZMod 4) := by
    conv_lhs => rw [← hsum]
    rw [Nat.cast_sum]
  rw [hc]
  simp only [sq_mod_four_zmod]
  rw [← Finset.sum_filter]
  simp

lemma prime_odd_of_three_le {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : Odd p :=
  hp.eq_two_or_odd'.resolve_left (by omega)

lemma two_lt_odd_prime {p : ℕ} (hp : p.Prime) (h : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le; omega

lemma two_mul_odd_mod_four {m : ℕ} (hm : Odd m) : (2 * m) % 4 = 2 := by
  obtain ⟨k, rfl⟩ := hm; omega

lemma four_mul_mod_four (m : ℕ) : (4 * m) % 4 = 0 := by omega

lemma card_le_3 (a b c : ℕ) : ({a, b, c} : Finset ℕ).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (by simp)) 1)

lemma card_le_5 (a b c d e : ℕ) : ({a, b, c, d, e} : Finset ℕ).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_le_3 c d e) 1)) 1)

-- Prime-power case: no solution has a single distinct prime factor
lemma no_prime_pow {k n p : ℕ} (hk : 0 < k) (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hw : n = sumSqSmallestDivisors k n)
    (honly : ∀ q ∈ n.primeFactorsList, q = p) : False := by
  apply no_common_prime_in_pref hk hn hp hpn hw
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hdvd := prefSet_dvd hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have hqmem : q ∈ n.primeFactorsList :=
      (Nat.mem_primeFactorsList hn.ne').mpr ⟨hqp, hqd.trans hdvd⟩
    rw [honly q hqmem] at hqd
    exact hqd

-- Helper: list of all divisors for small prime factorizations
lemma dvd_two_primes {a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (hd : d ∣ a * b) :
    d = 1 ∨ d = a ∨ d = b ∨ d = a * b := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime ha).mp hu with rfl | rfl <;>
    rcases (Nat.dvd_prime hb).mp hv with rfl | rfl <;> simp

lemma dvd_sq_prime {a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (hd : d ∣ a^2 * b) :
    d = 1 ∨ d = a ∨ d = a^2 ∨ d = b ∨ d = a * b ∨ d = a^2 * b := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow ha).mp hu
  rcases (Nat.dvd_prime hb).mp hv with rfl | rfl <;>
    interval_cases i <;> simp

lemma dvd_cube_prime {a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (hd : d ∣ a^3 * b) :
    d = 1 ∨ d = a ∨ d = a^2 ∨ d = a^3 ∨ d = b ∨ d = a * b ∨ d = a^2 * b ∨ d = a^3 * b := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow ha).mp hu
  rcases (Nat.dvd_prime hb).mp hv with rfl | rfl <;>
    interval_cases i <;> simp

lemma dvd_sq_sq {a b d : ℕ} (ha : a.Prime) (hb : b.Prime) (hd : d ∣ a^2 * b^2) :
    d = 1 ∨ d = a ∨ d = a^2 ∨ d = b ∨ d = a * b ∨ d = a^2 * b ∨
    d = b^2 ∨ d = a * b^2 ∨ d = a^2 * b^2 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow ha).mp hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hb).mp hv
  interval_cases i <;> interval_cases j <;> simp

lemma dvd_three_primes {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d ∣ a * b * c) :
    d = 1 ∨ d = a ∨ d = b ∨ d = c ∨ d = a * b ∨ d = a * c ∨ d = b * c ∨ d = a * b * c := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases dvd_two_primes ha hb hu with rfl | rfl | rfl | rfl <;>
    rcases (Nat.dvd_prime hc).mp hv with rfl | rfl <;> simp [mul_assoc]

lemma dvd_sq_two_primes {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : d ∣ p^2 * q * r) :
    d = 1 ∨ d = p ∨ d = p^2 ∨ d = q ∨ d = p * q ∨ d = p^2 * q ∨
    d = r ∨ d = p * r ∨ d = p^2 * r ∨ d = q * r ∨ d = p * q * r ∨ d = p^2 * q * r := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases dvd_sq_prime hp hq hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (Nat.dvd_prime hr).mp hv with rfl | rfl <;> simp [mul_assoc]

lemma dvd_four_primes {p q r s d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hd : d ∣ p * q * r * s) :
    d = 1 ∨ d = p ∨ d = q ∨ d = r ∨ d = s ∨
    d = p * q ∨ d = p * r ∨ d = p * s ∨ d = q * r ∨ d = q * s ∨ d = r * s ∨
    d = p * q * r ∨ d = p * q * s ∨ d = p * r * s ∨ d = q * r * s ∨ d = p * q * r * s := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases dvd_three_primes hp hq hr hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (Nat.dvd_prime hs).mp hv with rfl | rfl <;> simp [mul_assoc]

lemma card_divisors_le_of_list {n : ℕ} (L : List ℕ) (h : ∀ d, d ∣ n → d ∈ L) :
    n.divisors.card ≤ L.length := by
  have hsub : n.divisors ⊆ L.toFinset := by
    intro d hd
    exact List.mem_toFinset.mpr (h d (Nat.dvd_of_mem_divisors hd))
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le L)

-- Case Omega = 2: n = a * b with a < b
lemma case_ab {k a b : ℕ} (hk2 : 2 ≤ k) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hk : k ≤ (a * b).divisors.card) (hw : a * b = sumSqSmallestDivisors k (a * b)) : False := by
  have hn : 0 < a * b := Nat.mul_pos ha.pos hb.pos
  apply no_common_prime_in_pref (by omega) hn ha (dvd_mul_right a b) hw
  intro d hd
  have hlt := prefSet_sq_lt hk2 hk hw hd
  rcases dvd_two_primes ha hb (prefSet_dvd hd) with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (dvd_refl _)
  · nlinarith only [hlt, hab, ha.two_le]
  · nlinarith only [hlt, hn]

-- Case Omega = 3: n = a^2 * b with a < b
lemma case_a2b_lt {k a b : ℕ} (hk2 : 2 ≤ k) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hk : k ≤ (a^2 * b).divisors.card) (hw : a^2 * b = sumSqSmallestDivisors k (a^2 * b)) : False := by
  have hn : 0 < a^2 * b := Nat.mul_pos (pow_pos ha.pos 2) hb.pos
  by_cases hbS : b ∈ prefSet k (a^2 * b)
  · have hblt : b^2 < a^2 * b := prefSet_sq_lt hk2 hk hw hbS
    have hba2 : b < a^2 := by nlinarith [hb.pos]
    have hS : prefSet k (a^2 * b) = {1, a, b} := by
      ext d
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hd
        have hlt := prefSet_sq_lt hk2 hk hw hd
        rcases dvd_sq_prime ha hb (prefSet_dvd hd) with rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · nlinarith only [hlt, hba2, pow_pos ha.pos 2]
        · right; right; rfl
        · have hb1 : 1 < b := hb.one_lt
          rw [show (a * b)^2 = (a^2 * b) * b by ring] at hlt
          nlinarith only [hlt, hn, hb1]
        · nlinarith only [hlt, hn]
      · rintro (rfl | rfl | rfl)
        · exact prefSet_one (by omega) hn
        · exact prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) b) hab.le hbS
        · exact hbS
    have hsum := prefSet_sum hw
    rw [hS] at hsum
    have h1a : (1 : ℕ) ≠ a := ha.ne_one.symm
    have h1b : (1 : ℕ) ≠ b := hb.ne_one.symm
    have hab' : a ≠ b := hab.ne
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1a, h1b, hab',
      or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hsum
    have ha2 : 2 ≤ a := ha.two_le
    by_cases h2 : a = 2
    · subst h2; nlinarith
    · have ha3 : 3 ≤ a := by omega
      by_cases ht : b + 1 = a^2
      · nlinarith
      · have hb2 : b + 2 ≤ a^2 := by omega
        have hb2Z : (b : ℤ) + 2 ≤ (a : ℤ)^2 := by exact_mod_cast hb2
        have hsumZ : (1 : ℤ) + a^2 + b^2 = a^2 * b := by
          have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
          push_cast at hz; linarith
        have hmul : (0 : ℤ) ≤ ((a : ℤ)^2 - b - 2) * (b - 2) :=
          mul_nonneg (by linarith) (by omega)
        nlinarith only [hmul, hsumZ, ha3]
  · apply no_common_prime_in_pref (by omega) hn ha (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) b) hw
    intro d hd
    have hlt := prefSet_sq_lt hk2 hk hw hd
    rcases dvd_sq_prime ha hb (prefSet_dvd hd) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (dvd_refl _)
    · exact Or.inr (dvd_pow_self a (by decide))
    · exact False.elim (hbS hd)
    · exact Or.inr (dvd_mul_right a b)
    · exact Or.inr (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) b)

-- Case Omega = 3: n = a * b^2 with a < b
lemma case_ab2_lt {k a b : ℕ} (hk2 : 2 ≤ k) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hk : k ≤ (a * b^2).divisors.card) (hw : a * b^2 = sumSqSmallestDivisors k (a * b^2)) : False := by
  have hn : 0 < a * b^2 := Nat.mul_pos ha.pos (pow_pos hb.pos 2)
  have hsub : prefSet k (a * b^2) ⊆ {1, a, b} := by
    intro d hd
    have hlt := prefSet_sq_lt hk2 hk hw hd
    have hd' : d ∣ b^2 * a := by rw [mul_comm]; exact prefSet_dvd hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases dvd_sq_prime hb ha hd' with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · right; right; rfl
    · have hab2 : a < b^2 := by nlinarith only [hab, hb.two_le]
      nlinarith only [hlt, hab2, pow_pos hb.pos 2]
    · right; left; rfl
    · have ha1 : 1 < a := ha.one_lt
      rw [show (b * a)^2 = (a * b^2) * a by ring] at hlt
      nlinarith only [hlt, hn, ha1]
    · rw [mul_comm] at hlt
      nlinarith only [hlt, hn]
  have hsum := prefSet_sum hw
  have hle : a * b^2 ≤ ∑ d ∈ ({1, a, b} : Finset ℕ), d^2 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hsub
  have h1a : (1 : ℕ) ≠ a := ha.ne_one.symm
  have h1b : (1 : ℕ) ≠ b := hb.ne_one.symm
  have hab' : a ≠ b := hab.ne
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1a, h1b, hab',
    or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hle
  have ha2 : 2 ≤ a := ha.two_le
  have hleZ : (a : ℤ) * b^2 ≤ 1 + (a^2 + b^2) := by exact_mod_cast hle
  have h1 : ((a : ℤ) - 1) * (a + 1)^2 ≤ ((a : ℤ) - 1) * b^2 := by
    have : ((a : ℤ) + 1)^2 ≤ b^2 := by nlinarith only [hab, ha2]
    nlinarith only [this, ha2]
  have h2 : (1 : ℤ) + a^2 < (a - 1) * (a + 1)^2 := by
    have hdiff : ((a : ℤ) - 1) * (a + 1)^2 - (1 + a^2) = a^3 - a - 2 := by ring
    have ha2_ge : (4 : ℤ) ≤ a^2 := by nlinarith only [ha2]
    nlinarith only [hdiff, ha2, ha2_ge]
  linarith

-- Case Omega = 3: n = a * b * c with a < b < c
lemma case_abc {k a b c : ℕ} (hk2 : 2 ≤ k) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c)
    (hk : k ≤ (a * b * c).divisors.card) (hw : a * b * c = sumSqSmallestDivisors k (a * b * c)) :
    a * b * c = 130 := by
  have hn : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos
  have hcard_div : (a * b * c).divisors.card ≤ 8 := by
    apply card_divisors_le_of_list [1, a, b, c, a*b, a*c, b*c, a*b*c]
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact dvd_three_primes ha hb hc hd
  have hk4 : k ≤ 4 := by
    have := two_mul_le_divisors_card hk2 hk hw; omega
  by_cases ha2 : a = 2
  · subst ha2
    have hbo : Odd b := prime_odd_of_three_le hb (by omega)
    have hco : Odd c := prime_odd_of_three_le hc (by omega)
    have hmod : ((prefSet k (2 * b * c)).filter Odd).card ≡ 2 * b * c [MOD 4] :=
      odd_count_mod_four hw
    have h2bc4 : (2 * b * c) % 4 = 2 := by
      rw [mul_assoc]; exact two_mul_odd_mod_four (hbo.mul hco)
    have hodd_sub : (prefSet k (2 * b * c)).filter Odd ⊆ {1, b, c} := by
      intro d hd
      obtain ⟨hmem, hdo⟩ := Finset.mem_filter.mp hd
      have hlt := prefSet_sq_lt hk2 hk hw hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases dvd_three_primes ha hb hc (prefSet_dvd hmem) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · exact False.elim (Nat.not_odd_iff_even.mpr (by decide : Even 2) hdo)
      · right; left; rfl
      · right; right; rfl
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_two_mul b) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_two_mul c) hdo)
      · have h2bc : 2 < b * c := by nlinarith only [hab, hbc]
        nlinarith only [hlt, h2bc]
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [mul_assoc]; exact even_two_mul _) hdo)
    have hodd_le3 : ((prefSet k (2 * b * c)).filter Odd).card ≤ 3 :=
      (Finset.card_le_card hodd_sub).trans (card_le_3 1 b c)
    have hodd_eq2 : ((prefSet k (2 * b * c)).filter Odd).card = 2 := by
      change ((prefSet k (2 * b * c)).filter Odd).card % 4 = (2 * b * c) % 4 at hmod
      omega
    have hc_not : c ∉ prefSet k (2 * b * c) := by
      intro hcS
      have h1S : 1 ∈ prefSet k (2 * b * c) := prefSet_one (by omega) hn
      have hbS : b ∈ prefSet k (2 * b * c) :=
        prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_mul_left b 2) c) hbc.le hcS
      have h3sub : ({1, b, c} : Finset ℕ) ⊆ (prefSet k (2 * b * c)).filter Odd := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl | rfl
        · exact ⟨h1S, odd_one⟩
        · exact ⟨hbS, hbo⟩
        · exact ⟨hcS, hco⟩
      have h3card : ({1, b, c} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
      have := Finset.card_le_card h3sub
      omega
    have hSsub : prefSet k (2 * b * c) ⊆ {1, 2, b, 2 * b} := by
      intro d hd
      have hlt := prefSet_sq_lt hk2 hk hw hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases dvd_three_primes ha hb hc (prefSet_dvd hd) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · exact False.elim (hc_not hd)
      · right; right; right; rfl
      · exact False.elim (hc_not (prefSet_down hn.ne' (dvd_mul_left c (2 * b)) (by omega) hd))
      · have h2bc : 2 < b * c := by nlinarith only [hab, hbc]
        nlinarith only [hlt, h2bc]
      · nlinarith only [hlt, hn]
    have h2b_mem : 2 * b ∈ prefSet k (2 * b * c) := by
      by_contra h2b_not
      have hSsub3 : prefSet k (2 * b * c) ⊆ {1, 2, b} := by
        intro d hd
        have := hSsub hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exact False.elim (h2b_not hd)
      have hle : 2 * b * c ≤ ∑ d ∈ ({1, 2, b} : Finset ℕ), d^2 := by
        rw [← prefSet_sum hw]; exact Finset.sum_le_sum_of_subset hSsub3
      have h1b : (1 : ℕ) ≠ b := hb.ne_one.symm
      have h2b : (2 : ℕ) ≠ b := by omega
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1b, h2b,
        (by decide : (1 : ℕ) ≠ 2), or_self, not_false_eq_true, Finset.sum_singleton] at hle
      nlinarith [hb.two_le]
    have hSeq : prefSet k (2 * b * c) = {1, 2, b, 2 * b} := by
      apply Finset.Subset.antisymm hSsub
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prefSet_one (by omega) hn
      · exact prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_mul_right 2 b) c) (by omega) h2b_mem
      · exact prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_mul_left _ 2) c) (by omega) h2b_mem
      · exact h2b_mem
    have hsum := prefSet_sum hw
    rw [hSeq] at hsum
    have h12 : (1 : ℕ) ≠ 2 := by decide
    have h1b : (1 : ℕ) ≠ b := by omega
    have h12b : (1 : ℕ) ≠ 2 * b := by omega
    have h2b : (2 : ℕ) ≠ b := by omega
    have h22b : (2 : ℕ) ≠ 2 * b := by omega
    have hb2b : b ≠ 2 * b := by omega
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h1b, h12b, h2b,
      h22b, hb2b, or_self, not_false_eq_true, Finset.sum_singleton] at hsum
    have heq : 2 * b * c = 5 * (1 + b^2) := by linarith
    have hbdvd : b ∣ 5 * (1 + b^2) := ⟨2 * c, by linarith⟩
    have hb5 : b ∣ 5 := by
      rcases hb.dvd_mul.mp hbdvd with h | h
      · exact h
      · exfalso
        exact hb.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self b (by decide))).mp h)
    have hb_eq : b = 5 := (Nat.prime_dvd_prime_iff_eq hb (by decide : Nat.Prime 5)).mp hb5
    subst hb_eq
    omega
  · have hao : Odd a := prime_odd_of_three_le ha (two_lt_odd_prime ha ha2)
    have hbo : Odd b := prime_odd_of_three_le hb (by have := ha.two_le; omega)
    have hco : Odd c := prime_odd_of_three_le hc (by have := ha.two_le; omega)
    have hno : Odd (a * b * c) := (hao.mul hbo).mul hco
    have hodd_k : Odd k := odd_card_of_odd hk hw hno
    have h1S : 1 ∈ prefSet k (a * b * c) := prefSet_one (by omega) hn
    have haS : a ∈ prefSet k (a * b * c) :=
      prefSet_odd_prime hno ha (dvd_mul_of_dvd_left (dvd_mul_right a b) c) hw
    have hbS : b ∈ prefSet k (a * b * c) :=
      prefSet_odd_prime hno hb (dvd_mul_of_dvd_left (dvd_mul_left b a) c) hw
    have hcS : c ∈ prefSet k (a * b * c) :=
      prefSet_odd_prime hno hc (dvd_mul_left c (a * b)) hw
    have h4sub : ({1, a, b, c} : Finset ℕ) ⊆ prefSet k (a * b * c) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4card : ({1, a, b, c} : Finset ℕ).card = 4 := by
      have ha2 := ha.two_le
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp <;> omega
    have hkge4 : 4 ≤ k := by rw [← prefSet_card hk, ← h4card]; exact Finset.card_le_card h4sub
    have hk_eq : k = 4 := by omega
    subst hk_eq
    exact False.elim (Nat.not_odd_iff_even.mpr (by decide : Even 4) hodd_k)

-- Case Omega = 4, shape (3,1): n = a^3 * b with a < b
lemma case_a3b_lt {k a b : ℕ} (hk2 : 2 ≤ k) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hk : k ≤ (a^3 * b).divisors.card) (hw : a^3 * b = sumSqSmallestDivisors k (a^3 * b)) : False := by
  have hn : 0 < a^3 * b := Nat.mul_pos (pow_pos ha.pos 3) hb.pos
  by_cases hbS : b ∈ prefSet k (a^3 * b)
  · have hblt : b^2 < a^3 * b := prefSet_sq_lt hk2 hk hw hbS
    have hba3 : b < a^3 := by nlinarith [hb.pos]
    have hsub : prefSet k (a^3 * b) ⊆ {1, a, a^2, b} := by
      intro d hd
      have hlt := prefSet_sq_lt hk2 hk hw hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases dvd_cube_prime ha hb (prefSet_dvd hd) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · nlinarith only [hlt, hba3, pow_pos ha.pos 3]
      · right; right; right; rfl
      · have hgt : a^3 * b < (a * b)^2 := by
          have : a < b := hab
          rw [show (a * b)^2 = (a^2 * b) * b by ring, show a^3 * b = (a^2 * b) * a by ring]
          exact Nat.mul_lt_mul_of_pos_left this (Nat.mul_pos (pow_pos ha.pos 2) hb.pos)
        omega
      · have hab1 : 1 < a * b := by nlinarith only [ha.two_le, hb.two_le]
        rw [show (a^2 * b)^2 = (a^3 * b) * (a * b) by ring] at hlt
        nlinarith only [hlt, hn, hab1]
      · nlinarith only [hlt, hn]
    have h1S : 1 ∈ prefSet k (a^3 * b) := prefSet_one (by omega) hn
    have haS : a ∈ prefSet k (a^3 * b) :=
      prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) b) hab.le hbS
    by_cases ha2S : a^2 ∈ prefSet k (a^3 * b)
    · have hSeq : prefSet k (a^3 * b) = {1, a, a^2, b} := by
        apply Finset.Subset.antisymm hsub
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have ha2b' : a^2 ≠ b := by
        rintro rfl
        exact (Nat.not_prime_mul ha.one_lt.ne' ha.one_lt.ne') (by simpa [pow_two] using hb)
      have hsum := prefSet_sum hw
      rw [hSeq] at hsum
      have ha2 : 2 ≤ a := ha.two_le
      have h1a : (1 : ℕ) ≠ a := by omega
      have h1a2 : (1 : ℕ) ≠ a^2 := by nlinarith only [ha2]
      have h1b : (1 : ℕ) ≠ b := by omega
      have haa2 : a ≠ a^2 := by nlinarith only [ha2]
      have hab' : a ≠ b := hab.ne
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1a, h1a2, h1b,
        haa2, hab', ha2b', or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hsum
      have hsumZ : (1 : ℤ) + a^2 + a^4 = ((a : ℤ)^3 - b) * b := by
        have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
        push_cast at hz; linarith
      have hba3Z : (b : ℤ) < (a : ℤ)^3 := by exact_mod_cast hba3
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        norm_num at hsumZ
        nlinarith only [hsumZ, sq_nonneg ((b : ℤ) - 4)]
      · have ha3 : 3 ≤ a := by omega
        by_cases hr : a^3 ≤ b + a
        · have hrZ : (a : ℤ)^3 ≤ b + a := by exact_mod_cast hr
          have h1 : ((a : ℤ)^3 - b) * b < (a : ℤ) * a^3 := by
            have hle_a : (a : ℤ)^3 - b ≤ a := by linarith
            have hpos_t : (0 : ℤ) < (a : ℤ)^3 - b := by linarith
            have hpos_b : (0 : ℤ) < b := by omega
            nlinarith only [hle_a, hpos_t, hpos_b, hba3Z]
          have h2 : (a : ℤ) * a^3 = (a : ℤ)^4 := by ring
          nlinarith only [hsumZ, h1, h2, ha3]
        · have hr1 : b + (a + 1) ≤ a^3 := by omega
          have hr1Z : (b : ℤ) + (a + 1) ≤ (a : ℤ)^3 := by exact_mod_cast hr1
          have h1 : ((a : ℤ) + 1) * ((a : ℤ)^3 - (a + 1)) ≤ ((a : ℤ)^3 - b) * b := by
            have hfac : ((a : ℤ)^3 - b) * b - ((a : ℤ) + 1) * ((a : ℤ)^3 - (a + 1)) =
                ((a : ℤ)^3 - b - (a + 1)) * (b - (a + 1)) := by ring
            have hba1 : (a : ℤ) + 1 ≤ b := by omega
            have hmul : (0 : ℤ) ≤ ((a : ℤ)^3 - b - (a + 1)) * (b - (a + 1)) :=
              mul_nonneg (by linarith) (by linarith)
            linarith
          have h2 : (1 : ℤ) + a^2 + a^4 < (a + 1) * (a^3 - (a + 1)) := by
            have hdiff : (a + 1 : ℤ) * (a^3 - (a + 1)) - (1 + a^2 + a^4) =
                (a - 3) * (a^2 + a + 1) + 1 := by ring
            have hpos : (0 : ℤ) ≤ (a - 3) * (a^2 + a + 1) :=
              mul_nonneg (by omega) (by nlinarith only [ha3])
            linarith
          linarith
    · have hSeq : prefSet k (a^3 * b) = {1, a, b} := by
        apply Finset.Subset.antisymm
        · intro x hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · exact False.elim (ha2S hx)
          · right; right; rfl
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      have hba2 : b < a^2 := by
        by_contra! h
        exact ha2S (prefSet_down hn.ne' (dvd_mul_of_dvd_left ⟨a, by ring⟩ b) h hbS)
      have hsum := prefSet_sum hw
      rw [hSeq] at hsum
      have ha2 : 2 ≤ a := ha.two_le
      have h1a : (1 : ℕ) ≠ a := by omega
      have h1b : (1 : ℕ) ≠ b := by omega
      have hab' : a ≠ b := hab.ne
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1a, h1b, hab',
        or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hsum
      have hsumZ : (1 : ℤ) + a^2 = ((a : ℤ)^3 - b) * b := by
        have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
        push_cast at hz; linarith
      have hba2Z : (b : ℤ) < (a : ℤ)^2 := by exact_mod_cast hba2
      have h1 : (a : ℤ)^2 < (a : ℤ)^3 - b := by
        have : (2 : ℤ) * a^2 ≤ a^3 := by nlinarith only [ha2]
        linarith
      have h2 : (a : ℤ)^2 * b < ((a : ℤ)^3 - b) * b := by nlinarith only [h1, hb.pos]
      have h3 : (1 : ℤ) + a^2 < a^2 * b := by nlinarith only [ha2, hab]
      linarith
  · apply no_common_prime_in_pref (by omega) hn ha (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) b) hw
    intro d hd
    rcases dvd_cube_prime ha hb (prefSet_dvd hd) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (dvd_refl _)
    · exact Or.inr (dvd_pow_self a (by decide))
    · exact Or.inr (dvd_pow_self a (by decide))
    · exact False.elim (hbS hd)
    · exact Or.inr (dvd_mul_right a b)
    · exact Or.inr (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) b)
    · exact Or.inr (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) b)

-- Case Omega = 4, shape (1,3): n = a * b^3 with a < b
lemma case_ab3_lt {k a b : ℕ} (hk2 : 2 ≤ k) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hk : k ≤ (a * b^3).divisors.card) (hw : a * b^3 = sumSqSmallestDivisors k (a * b^3)) : False := by
  have hn : 0 < a * b^3 := Nat.mul_pos ha.pos (pow_pos hb.pos 3)
  have hsub : prefSet k (a * b^3) ⊆ {1, a, b, a * b} := by
    intro d hd
    have hlt := prefSet_sq_lt hk2 hk hw hd
    have hd' : d ∣ b^3 * a := by rw [mul_comm]; exact prefSet_dvd hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases dvd_cube_prime hb ha hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · right; right; left; rfl
    · have : a * b^3 < (b^2)^2 := by
        rw [show (b^2)^2 = b * b^3 by ring]
        exact Nat.mul_lt_mul_of_pos_right hab (pow_pos hb.pos 3)
      omega
    · have hab3 : a < b^3 := hab.trans_le (Nat.le_self_pow (by decide : 3 ≠ 0) b)
      nlinarith only [hlt, hab3, pow_pos hb.pos 3]
    · right; left; rfl
    · right; right; right; ring
    · have hab1 : 1 < a * b := by nlinarith only [ha.two_le, hb.two_le]
      rw [show (b^2 * a)^2 = (a * b^3) * (a * b) by ring] at hlt
      nlinarith only [hlt, hn, hab1]
    · rw [mul_comm] at hlt
      nlinarith only [hlt, hn]
  have hle : a * b^3 ≤ ∑ d ∈ ({1, a, b, a * b} : Finset ℕ), d^2 := by
    rw [← prefSet_sum hw]; exact Finset.sum_le_sum_of_subset hsub
  have ha2 : 2 ≤ a := ha.two_le
  have h1a : (1 : ℕ) ≠ a := by omega
  have h1b : (1 : ℕ) ≠ b := by omega
  have h1ab : (1 : ℕ) ≠ a * b := by nlinarith only [ha2, hab]
  have hab' : a ≠ b := hab.ne
  have haab : a ≠ a * b := by nlinarith only [ha2, hab]
  have hbab : b ≠ a * b := by nlinarith only [ha2, hab]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1a, h1b, h1ab,
    hab', haab, hbab, or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hle
  by_cases ha_eq2 : a = 2
  · subst ha_eq2
    have hb3 : 3 ≤ b := by omega
    have h1 : 6 * b^2 ≤ 2 * b^3 := by
      rw [show 2 * b^3 = (2 * b) * b^2 by ring]
      exact Nat.mul_le_mul_right (b^2) (by omega)
    nlinarith only [hle, h1, hb3]
  · have ha3 : 3 ≤ a := by omega
    have hb5 : a + 2 ≤ b := by
      have hao := prime_odd_of_three_le ha ha3
      have hbo := prime_odd_of_three_le hb (by omega)
      obtain ⟨ma, rfl⟩ := hao; obtain ⟨mb, rfl⟩ := hbo; omega
    have hab_ge : a^2 + 6 ≤ a * b := by nlinarith only [ha3, hb5]
    have h1 : (a^2 + 6) * b^2 ≤ a * b^3 := by
      rw [show a * b^3 = (a * b) * b^2 by ring]
      exact Nat.mul_le_mul_right (b^2) hab_ge
    have ha2b2 : a^2 < b^2 := by nlinarith only [ha3, hb5]
    nlinarith only [hle, h1, ha2b2, ha3, hb5]

-- Case Omega = 4, shape (2,2): n = a^2 * b^2 with a < b
lemma case_a2b2 {k a b : ℕ} (hk2 : 2 ≤ k) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hk : k ≤ (a^2 * b^2).divisors.card) (hw : a^2 * b^2 = sumSqSmallestDivisors k (a^2 * b^2)) : False := by
  have hn : 0 < a^2 * b^2 := Nat.mul_pos (pow_pos ha.pos 2) (pow_pos hb.pos 2)
  have hsub : prefSet k (a^2 * b^2) ⊆ {1, a, a^2, b} := by
    intro d hd
    have hlt := prefSet_sq_lt hk2 hk hw hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases dvd_sq_sq ha hb (prefSet_dvd hd) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
    · rw [mul_pow] at hlt; omega
    · have ha1 : 1 < a^2 := by nlinarith only [ha.two_le]
      rw [show (a^2 * b)^2 = (a^2 * b^2) * a^2 by ring] at hlt
      nlinarith only [hlt, hn, ha1]
    · have ha2b2 : a^2 < b^2 := by nlinarith only [hab, ha.two_le]
      nlinarith only [hlt, ha2b2, pow_pos hb.pos 2]
    · have hb1 : 1 < b^2 := by nlinarith only [hb.two_le]
      rw [show (a * b^2)^2 = (a^2 * b^2) * b^2 by ring] at hlt
      nlinarith only [hlt, hn, hb1]
    · nlinarith only [hlt, hn]
  by_cases hbS : b ∈ prefSet k (a^2 * b^2)
  · have h1S : 1 ∈ prefSet k (a^2 * b^2) := prefSet_one (by omega) hn
    have haS : a ∈ prefSet k (a^2 * b^2) :=
      prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) (b^2)) hab.le hbS
    have ha2 : 2 ≤ a := ha.two_le
    by_cases ha2S : a^2 ∈ prefSet k (a^2 * b^2)
    · have hSeq : prefSet k (a^2 * b^2) = {1, a, a^2, b} := by
        apply Finset.Subset.antisymm hsub
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have ha2b : a^2 ≠ b := by
        rintro rfl
        exact (Nat.not_prime_mul ha.one_lt.ne' ha.one_lt.ne') (by simpa [pow_two] using hb)
      have hsum := prefSet_sum hw
      rw [hSeq] at hsum
      have h1a : (1 : ℕ) ≠ a := by omega
      have h1a2 : (1 : ℕ) ≠ a^2 := by nlinarith
      have h1b : (1 : ℕ) ≠ b := by omega
      have haa2 : a ≠ a^2 := by nlinarith
      have hab' : a ≠ b := hab.ne
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1a, h1a2, h1b,
        haa2, hab', ha2b, or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hsum
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        have : 3 * b^2 = 21 := by linarith
        have : b^2 = 7 := by omega
        nlinarith
      · have ha3 : 3 ≤ a := by omega
        have hmul : b^2 * (a^2 - 1) = a^4 + a^2 + 1 := by
          have : b^2 * a^2 = b^2 + (a^4 + a^2 + 1) := by linarith
          zify [show 1 ≤ a^2 by nlinarith]
          nlinarith
        have hlo : (a^2 + 2) * (a^2 - 1) < a^4 + a^2 + 1 := by
          zify [show 1 ≤ a^2 by nlinarith]; nlinarith
        have hhi : a^4 + a^2 + 1 < (a^2 + 3) * (a^2 - 1) := by
          zify [show 1 ≤ a^2 by nlinarith]; nlinarith
        have h1 : a^2 + 2 < b^2 := by nlinarith [show 0 < a^2 - 1 by nlinarith]
        have h2 : b^2 < a^2 + 3 := by nlinarith [show 0 < a^2 - 1 by nlinarith]
        omega
    · have hSeq : prefSet k (a^2 * b^2) = {1, a, b} := by
        apply Finset.Subset.antisymm
        · intro x hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · exact False.elim (ha2S hx)
          · right; right; rfl
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      have hsum := prefSet_sum hw
      rw [hSeq] at hsum
      have h1a : (1 : ℕ) ≠ a := by omega
      have h1b : (1 : ℕ) ≠ b := by omega
      have hab' : a ≠ b := hab.ne
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1a, h1b, hab',
        or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hsum
      have ha2_ge : 4 ≤ a^2 := by nlinarith only [ha2]
      have hb2_ge : 9 ≤ b^2 := by nlinarith only [ha2, hab]
      nlinarith only [hsum, ha2_ge, hb2_ge]
  · apply no_common_prime_in_pref (by omega) hn ha (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) (b^2)) hw
    intro d hd
    have := hsub hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (dvd_refl _)
    · exact Or.inr (dvd_pow_self a (by decide))
    · exact False.elim (hbS hd)

-- Case Omega = 4, shape (2,1,1): n = p^2 * q * r with p, q, r distinct primes and q < r
lemma case_p2qr {k p q r : ℕ} (hk2 : 2 ≤ k) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q < r)
    (hk : k ≤ (p^2 * q * r).divisors.card) (hw : p^2 * q * r = sumSqSmallestDivisors k (p^2 * q * r)) :
    False := by
  have hn : 0 < p^2 * q * r := Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos 2) hq.pos) hr.pos
  have hcard_div : (p^2 * q * r).divisors.card ≤ 12 := by
    apply card_divisors_le_of_list [1, p, p^2, q, p*q, p^2*q, r, p*r, p^2*r, q*r, p*q*r, p^2*q*r]
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact dvd_sq_two_primes hp hq hr hd
  have hk6 : k ≤ 6 := by
    have := two_mul_le_divisors_card hk2 hk hw; omega
  -- Split by whether p = 2, q = 2, or all three are odd
  by_cases hp2 : p = 2
  · subst hp2
    have hq3 : 3 ≤ q := two_lt_odd_prime hq hpq.symm
    have hqo : Odd q := prime_odd_of_three_le hq hq3
    have hro : Odd r := prime_odd_of_three_le hr (by omega)
    have hmod := odd_count_mod_four hw
    have hdiv4 : (2^2 * q * r) % 4 = 0 := by
      rw [show 2^2 * q * r = 4 * (q * r) by ring]; exact four_mul_mod_four _
    have hodd_sub : (prefSet k (2^2 * q * r)).filter Odd ⊆ {1, q, r} := by
      intro d hd
      obtain ⟨hmem, hdo⟩ := Finset.mem_filter.mp hd
      have hlt := prefSet_sq_lt hk2 hk hw hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases dvd_sq_two_primes hp hq hr (prefSet_dvd hmem) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · exact False.elim (Nat.not_odd_iff_even.mpr (by decide : Even 2) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (by decide : Even (2^2)) hdo)
      · right; left; rfl
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_two_mul q) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [show 2^2 * q = 2 * (2 * q) by ring]; exact even_two_mul _) hdo)
      · right; right; rfl
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_two_mul r) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [show 2^2 * r = 2 * (2 * r) by ring]; exact even_two_mul _) hdo)
      · have hqr4 : 4 < q * r := by nlinarith only [hq3, hqr]
        nlinarith only [hlt, hqr4]
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [mul_assoc]; exact even_two_mul _) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [show 2^2 * q * r = 2 * (2 * q * r) by ring]; exact even_two_mul _) hdo)
    have hodd_le3 : ((prefSet k (2^2 * q * r)).filter Odd).card ≤ 3 :=
      (Finset.card_le_card hodd_sub).trans (card_le_3 1 q r)
    have hodd_pos : 0 < ((prefSet k (2^2 * q * r)).filter Odd).card :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨prefSet_one (by omega) hn, odd_one⟩⟩
    change ((prefSet k (2^2 * q * r)).filter Odd).card % 4 = (2^2 * q * r) % 4 at hmod
    omega
  · by_cases hq2 : q = 2
    · subst hq2
      have hp3 : 3 ≤ p := two_lt_odd_prime hp hp2
      have hr3 : 3 ≤ r := by omega
      have hpo : Odd p := prime_odd_of_three_le hp hp3
      have hro : Odd r := prime_odd_of_three_le hr hr3
      have hmod := odd_count_mod_four hw
      have h2mod4 : (p^2 * 2 * r) % 4 = 2 := by
        rw [show p^2 * 2 * r = 2 * (p^2 * r) by ring]; exact two_mul_odd_mod_four ((hpo.pow).mul hro)
      have hodd_sub : (prefSet k (p^2 * 2 * r)).filter Odd ⊆ {1, p, p^2, r, p * r} := by
        intro d hd
        obtain ⟨hmem, hdo⟩ := Finset.mem_filter.mp hd
        have hlt := prefSet_sq_lt hk2 hk hw hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases dvd_sq_two_primes hp hq hr (prefSet_dvd hmem) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · exact False.elim (Nat.not_odd_iff_even.mpr (by decide : Even 2) hdo)
        · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [mul_comm]; exact even_two_mul _) hdo)
        · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [mul_comm]; exact even_two_mul _) hdo)
        · right; right; right; left; rfl
        · right; right; right; right; rfl
        · have h2lt : 2 < p^2 * r := by nlinarith only [hp3, hr3]
          nlinarith only [hlt, h2lt]
        · exact False.elim (Nat.not_odd_iff_even.mpr (even_two_mul _) hdo)
        · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [show p * 2 * r = 2 * (p * r) by ring]; exact even_two_mul _) hdo)
        · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [show p^2 * 2 * r = 2 * (p^2 * r) by ring]; exact even_two_mul _) hdo)
      have hodd_le5 : ((prefSet k (p^2 * 2 * r)).filter Odd).card ≤ 5 :=
        (Finset.card_le_card hodd_sub).trans (card_le_5 1 p (p^2) r (p * r))
      have hodd_eq2 : ((prefSet k (p^2 * 2 * r)).filter Odd).card = 2 := by
        change ((prefSet k (p^2 * 2 * r)).filter Odd).card % 4 = (p^2 * 2 * r) % 4 at hmod
        omega
      -- Let a = min p r, b = max p r; then odd divisors in S are {1, a}
      have hmin_cases : ∀ a b : ℕ, a.Prime → b.Prime → 3 ≤ a → a < b →
          (a = p ∧ b = r ∨ a = r ∧ b = p) → False := by
        intro a b ha hb ha3 hab hcase
        have hao : Odd a := prime_odd_of_three_le ha ha3
        have hbo : Odd b := prime_odd_of_three_le hb (by omega)
        have ha_dvd : a ∣ p^2 * 2 * r := by
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) 2) b
          · exact dvd_mul_left a (b^2 * 2)
        have hb_not : b ∉ prefSet k (p^2 * 2 * r) := by
          intro hbS
          have h1S : 1 ∈ prefSet k (p^2 * 2 * r) := prefSet_one (by omega) hn
          have haS : a ∈ prefSet k (p^2 * 2 * r) := prefSet_down hn.ne' ha_dvd hab.le hbS
          have h3sub : ({1, a, b} : Finset ℕ) ⊆ (prefSet k (p^2 * 2 * r)).filter Odd := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [Finset.mem_filter]
            rcases hx with rfl | rfl | rfl
            · exact ⟨h1S, odd_one⟩
            · exact ⟨haS, hao⟩
            · exact ⟨hbS, hbo⟩
          have h3card : ({1, a, b} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
          have := Finset.card_le_card h3sub
          omega
        have ha2_not : a^2 ∉ prefSet k (p^2 * 2 * r) := by
          intro ha2S
          have h1S : 1 ∈ prefSet k (p^2 * 2 * r) := prefSet_one (by omega) hn
          have haS : a ∈ prefSet k (p^2 * 2 * r) := prefSet_down hn.ne' ha_dvd (by nlinarith) ha2S
          have h3sub : ({1, a, a^2} : Finset ℕ) ⊆ (prefSet k (p^2 * 2 * r)).filter Odd := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [Finset.mem_filter]
            rcases hx with rfl | rfl | rfl
            · exact ⟨h1S, odd_one⟩
            · exact ⟨haS, hao⟩
            · exact ⟨ha2S, hao.pow⟩
          have h3card : ({1, a, a^2} : Finset ℕ).card = 3 := by
            have ha2_gt : a < a^2 := by nlinarith only [ha3]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
          have := Finset.card_le_card h3sub
          omega
        have hSsub : prefSet k (p^2 * 2 * r) ⊆ {1, 2, a, 2 * a} := by
          intro d hd
          have hlt := prefSet_sq_lt hk2 hk hw hd
          have hbdvd : b ∣ p^2 * 2 * r := by
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact dvd_mul_left b (a^2 * 2)
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self b (by decide)) 2) a
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases dvd_sq_two_primes ha hq hb (prefSet_dvd hd) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · left; rfl
            · right; right; left; rfl
            · exact False.elim (ha2_not hd)
            · right; left; rfl
            · right; right; right; ring
            · exact False.elim (ha2_not (prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_mul_right (a^2) 2) b) (by nlinarith) hd))
            · exact False.elim (hb_not hd)
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (Nat.le_mul_of_pos_left b ha.pos) hd))
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (Nat.le_mul_of_pos_left b (pow_pos ha.pos 2)) hd))
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (Nat.le_mul_of_pos_left b (by decide)) hd))
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (Nat.le_mul_of_pos_left b (by positivity)) hd))
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (Nat.le_mul_of_pos_left b (by positivity)) hd))
          · rcases dvd_sq_two_primes hb hq ha (prefSet_dvd hd) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · left; rfl
            · exact False.elim (hb_not hd)
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (by nlinarith only [hb.pos]) hd))
            · right; left; rfl
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (Nat.le_mul_of_pos_right b (by decide)) hd))
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (by rw [pow_two, mul_assoc]; exact Nat.le_mul_of_pos_right b (by positivity)) hd))
            · right; right; left; rfl
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (Nat.le_mul_of_pos_right b ha.pos) hd))
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (by rw [pow_two, mul_assoc]; exact Nat.le_mul_of_pos_right b (by positivity)) hd))
            · right; right; right; rfl
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right b (by positivity)) hd))
            · exact False.elim (hb_not (prefSet_down hn.ne' hbdvd (by rw [pow_two, mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right b (by positivity)) hd))
        have hle : p^2 * 2 * r ≤ ∑ d ∈ ({1, 2, a, 2 * a} : Finset ℕ), d^2 := by
          rw [← prefSet_sum hw]; exact Finset.sum_le_sum_of_subset hSsub
        have h12 : (1 : ℕ) ≠ 2 := by decide
        have h1a : (1 : ℕ) ≠ a := by omega
        have h12a : (1 : ℕ) ≠ 2 * a := by omega
        have h2a : (2 : ℕ) ≠ a := by omega
        have h22a : (2 : ℕ) ≠ 2 * a := by omega
        have ha2a : a ≠ 2 * a := by omega
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h1a, h12a,
          h2a, h22a, ha2a, or_self, not_false_eq_true, Finset.sum_singleton] at hle
        have hb5 : 5 ≤ b := by obtain ⟨ma, rfl⟩ := hao; obtain ⟨mb, rfl⟩ := hbo; omega
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hbig : 10 * a^2 ≤ a^2 * 2 * b := by
            rw [show a^2 * 2 * b = (2 * b) * a^2 by ring]
            exact Nat.mul_le_mul_right (a^2) (by omega)
          nlinarith only [hle, hbig, ha3]
        · have hb2 : a^2 < b^2 := by nlinarith only [hab, ha3]
          have hbig : 6 * a^2 < b^2 * 2 * a := by
            have : 6 * a^2 < 6 * b^2 := by omega
            have : 6 * b^2 ≤ (2 * a) * b^2 := Nat.mul_le_mul_right (b^2) (by omega)
            linarith [show b^2 * 2 * a = (2 * a) * b^2 by ring]
          nlinarith only [hle, hbig, ha3]
      rcases lt_or_gt_of_ne hpr with hlt | hgt
      · exact hmin_cases p r hp hr hp3 hlt (Or.inl ⟨rfl, rfl⟩)
      · exact hmin_cases r p hr hp hr3 hgt (Or.inr ⟨rfl, rfl⟩)
    · -- All three primes p, q, r are odd!
      have hp3 : 3 ≤ p := two_lt_odd_prime hp hp2
      have hq3 : 3 ≤ q := two_lt_odd_prime hq hq2
      have hr3 : 3 ≤ r := by omega
      have hpo : Odd p := prime_odd_of_three_le hp hp3
      have hqo : Odd q := prime_odd_of_three_le hq hq3
      have hro : Odd r := prime_odd_of_three_le hr hr3
      have hno : Odd (p^2 * q * r) := ((hpo.pow).mul hqo).mul hro
      have hodd_k : Odd k := odd_card_of_odd hk hw hno
      have h1S : 1 ∈ prefSet k (p^2 * q * r) := prefSet_one (by omega) hn
      have hpS : p ∈ prefSet k (p^2 * q * r) :=
        prefSet_odd_prime hno hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) q) r) hw
      have hqS : q ∈ prefSet k (p^2 * q * r) :=
        prefSet_odd_prime hno hq (dvd_mul_of_dvd_left (dvd_mul_left q (p^2)) r) hw
      have hrS : r ∈ prefSet k (p^2 * q * r) :=
        prefSet_odd_prime hno hr (dvd_mul_left r (p^2 * q)) hw
      have h4sub : ({1, p, q, r} : Finset ℕ) ⊆ prefSet k (p^2 * q * r) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have h4card : ({1, p, q, r} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp <;> omega
      have hkge4 : 4 ≤ k := by rw [← prefSet_card hk, ← h4card]; exact Finset.card_le_card h4sub
      have hk5 : k = 5 := by
        obtain ⟨m, hm⟩ := hodd_k; omega
      have h5card : (prefSet k (p^2 * q * r)).card = 5 := by rw [prefSet_card hk, hk5]
      -- Find the unique 5th element x ∈ prefSet \ {1, p, q, r}
      have hdiff_card : (prefSet k (p^2 * q * r) \ {1, p, q, r}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h4sub, h5card, h4card]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hx_mem : x ∈ prefSet k (p^2 * q * r) \ {1, p, q, r} := by rw [hx_eq]; simp
      obtain ⟨hxS, hx_not4⟩ := Finset.mem_sdiff.mp hx_mem
      have hSeq : prefSet k (p^2 * q * r) = insert x {1, p, q, r} := by
        ext z
        by_cases hz4 : z ∈ ({1, p, q, r} : Finset ℕ)
        · simp [hz4, h4sub hz4]
        · constructor
          · intro hzS
            have : z ∈ prefSet k (p^2 * q * r) \ {1, p, q, r} := Finset.mem_sdiff.mpr ⟨hzS, hz4⟩
            rw [hx_eq, Finset.mem_singleton] at this
            simp [this]
          · intro hz
            simp only [Finset.mem_insert, hz4, or_false] at hz
            exact hz ▸ hxS
      have hsum := prefSet_sum hw
      rw [hSeq, Finset.sum_insert hx_not4] at hsum
      have h1p : (1 : ℕ) ≠ p := by omega
      have h1q : (1 : ℕ) ≠ q := by omega
      have h1r : (1 : ℕ) ≠ r := by omega
      have hqr' : q ≠ r := hqr.ne
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1p, h1q, h1r,
        hpq, hpr, hqr', or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hsum
      -- Every divisor y of p^2*q*r not in {1,p,q,r,x} is NOT in prefSet, so x < y and r < y!
      have hx_not_in : ∀ y, y ∣ p^2 * q * r → y ≠ 1 → y ≠ p → y ≠ q → y ≠ r → y ≠ x →
          x < y ∧ r < y := by
        intro y hyd y1 yp yq yr yx
        have hy_not : y ∉ prefSet k (p^2 * q * r) := by
          rw [hSeq]; simp [y1, yp, yq, yr, yx]
        refine ⟨?_, ?_⟩
        · by_contra! h
          exact hy_not (prefSet_down hn.ne' hyd h hxS)
        · by_contra! h
          exact hy_not (prefSet_down hn.ne' hyd h hrS)
      -- Identify x among the divisors of p^2 * q * r
      have hxdvd := prefSet_dvd hxS
      have hx1 : x ≠ 1 := fun h => hx_not4 (by simp [h])
      have hxp : x ≠ p := fun h => hx_not4 (by simp [h])
      have hxq : x ≠ q := fun h => hx_not4 (by simp [h])
      have hxr : x ≠ r := fun h => hx_not4 (by simp [h])
      have hlt_x := prefSet_sq_lt hk2 hk hw hxS
      have hcomp3 : ∀ u v w : ℕ, u.Prime → v.Prime → w.Prime → u * v ≠ w :=
        fun u v w hu hv hw h => Nat.not_prime_mul hu.one_lt.ne' hv.one_lt.ne' (h ▸ hw)
      have h_no_triple : x ≠ p^2 * q ∧ x ≠ p^2 * r ∧ x ≠ p * q * r ∧ x ≠ p^2 * q * r ∧ x ≠ p * r := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl
          have hlt1 : p * q < p^2 * q := by
            rw [show p^2 * q = p * (p * q) by ring]
            exact lt_mul_of_one_lt_left (Nat.mul_pos hp.pos hq.pos) hp.one_lt
          have h1 := (hx_not_in (p * q) (dvd_mul_of_dvd_left ⟨p, by ring⟩ r) (by nlinarith only [hp3, hq3])
            (by nlinarith only [hp3, hq3]) (by nlinarith only [hp3, hq3]) (hcomp3 p q r hp hq hr) hlt1.ne).1
          omega
        · rintro rfl
          have hlt1 : p * r < p^2 * r := by
            rw [show p^2 * r = p * (p * r) by ring]
            exact lt_mul_of_one_lt_left (Nat.mul_pos hp.pos hr.pos) hp.one_lt
          have h1 := (hx_not_in (p * r) ⟨p * q, by ring⟩ (by nlinarith only [hp3, hr3])
            (by nlinarith only [hp3, hr3]) (by nlinarith only [hp3, hqr, hr3]) (by nlinarith only [hp3, hr3]) hlt1.ne).1
          omega
        · rintro rfl
          have hlt1 : p * q < p * q * r := lt_mul_of_one_lt_right (Nat.mul_pos hp.pos hq.pos) hr.one_lt
          have h1 := (hx_not_in (p * q) (dvd_mul_of_dvd_left ⟨p, by ring⟩ r) (by nlinarith only [hp3, hq3])
            (by nlinarith only [hp3, hq3]) (by nlinarith only [hp3, hq3]) (hcomp3 p q r hp hq hr) hlt1.ne).1
          omega
        · rintro rfl; nlinarith only [hlt_x, hn]
        · rintro rfl
          have hlt1 : p * q < p * r := Nat.mul_lt_mul_of_pos_left hqr hp.pos
          have h1 := (hx_not_in (p * q) (dvd_mul_of_dvd_left ⟨p, by ring⟩ r) (by nlinarith only [hp3, hq3])
            (by nlinarith only [hp3, hq3]) (by nlinarith only [hp3, hq3]) (hcomp3 p q r hp hq hr) hlt1.ne).1
          omega
      rcases dvd_sq_two_primes hp hq hr hxdvd with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hx1 rfl
      · exact hxp rfl
      · -- x = p^2 (Survivor 2!)
        have hpq_lt : p^2 < p * q ∧ r < p * q :=
          hx_not_in (p * q) (dvd_mul_of_dvd_left ⟨p, by ring⟩ r) (by nlinarith only [hp3, hq3])
            (by nlinarith only [hp3, hq3]) (by nlinarith only [hp3, hq3]) (hcomp3 p q r hp hq hr)
            (by intro h; exact hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)))
        have hp_lt_q : p < q := by nlinarith only [hpq_lt.1, hp3]
        have hq_ge : p + 2 ≤ q := by
          obtain ⟨mp, rfl⟩ := hpo; obtain ⟨mq, rfl⟩ := hqo; omega
        have hr_ge : q + 2 ≤ r := by
          obtain ⟨mq, rfl⟩ := hqo; obtain ⟨mr, rfl⟩ := hro; omega
        have h1 : (r : ℤ)^2 < p * q * r := by
          have : (r : ℤ) < p * q := by exact_mod_cast hpq_lt.2
          nlinarith only [this, hr3]
        have h2 : (q : ℤ)^2 < q * r := by nlinarith only [hqr, hq3]
        have hqr_ge : ((p : ℤ) + 2) * (p + 4) ≤ q * r := by
          have hqZ : (p : ℤ) + 2 ≤ q := by exact_mod_cast hq_ge
          have hrZ : (p : ℤ) + 4 ≤ r := by omega
          nlinarith only [hqZ, hrZ, hp3]
        have h3 : ((p : ℤ)^2 - p - 1) * ((p + 2) * (p + 4)) ≤ ((p : ℤ)^2 - p - 1) * (q * r) := by
          have hpos : (0 : ℤ) ≤ p^2 - p - 1 := by nlinarith only [hp3]
          nlinarith only [hpos, hqr_ge]
        have h4 : (p : ℤ)^4 + p^2 + 1 < (p^2 - p - 1) * ((p + 2) * (p + 4)) := by
          have hdiff : ((p : ℤ)^2 - p - 1) * ((p + 2) * (p + 4)) - (p^4 + p^2 + 1) =
              5 * p^3 - 14 * p - 9 := by ring
          have h5p : (0 : ℤ) < 5 * p^3 - 14 * p - 9 := by
            have hp2_ge : (9 : ℤ) ≤ p^2 := by nlinarith only [hp3]
            nlinarith only [hp3, hp2_ge]
          linarith
        have hsumZ : (p : ℤ)^2 * q * r = (p : ℤ)^4 + 1 + p^2 + q^2 + r^2 := by
          have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
          push_cast at hz; linarith
        linarith
      · exact hxq rfl
      · -- x = p * q (Survivor 3!)
        have hp2_gt : p * q < p^2 ∧ r < p^2 :=
          hx_not_in (p^2) (dvd_mul_of_dvd_left (dvd_mul_right (p^2) q) r) (by nlinarith only [hp3])
            (by nlinarith only [hp3])
            (by intro h; exact hcomp3 p p q hp hp hq (by simpa [pow_two] using h))
            (by intro h; exact hcomp3 p p r hp hp hr (by simpa [pow_two] using h))
            (by intro h; exact hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)).symm)
        have hqr_gt : p * q < q * r ∧ r < q * r :=
          hx_not_in (q * r) ⟨p^2, by ring⟩ (by nlinarith only [hq3, hr3])
            (hcomp3 q r p hq hr hp)
            (by nlinarith only [hq3, hr3]) (by nlinarith only [hq3, hr3])
            (by intro h; exact hpr (Nat.eq_of_mul_eq_mul_right hq.pos (by linarith)))
        have hqp : q < p := by nlinarith only [hp2_gt.1, hp3]
        have hpr_lt : p < r := by nlinarith only [hqr_gt.1, hq3]
        have hp_ge : q + 2 ≤ p := by
          obtain ⟨mq, rfl⟩ := hqo; obtain ⟨mp, rfl⟩ := hpo; omega
        have hr_ge : p + 2 ≤ r := by
          obtain ⟨mp, rfl⟩ := hpo; obtain ⟨mr, rfl⟩ := hro; omega
        have hsumZ : (p : ℤ)^2 * q * r = (p : ℤ)^2 * q^2 + 1 + p^2 + q^2 + r^2 := by
          have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
          push_cast at hz; linarith
        have h1 : (p : ℤ)^2 * (q - 1) * r < (p : ℤ)^2 * q * r - r^2 := by
          have hrp2 : (r : ℤ) < p^2 := by exact_mod_cast hp2_gt.2
          nlinarith only [hrp2, hr3]
        have h2 : (p : ℤ)^2 * (q - 1) * (q + 4) ≤ (p : ℤ)^2 * (q - 1) * r := by
          have hrq4 : (q : ℤ) + 4 ≤ r := by omega
          have hpos : (0 : ℤ) ≤ p^2 * (q - 1) := by nlinarith only [hp3, hq3]
          nlinarith only [hrq4, hpos]
        have h3 : (p : ℤ)^2 * q^2 + 1 + p^2 + q^2 < (p : ℤ)^2 * (q - 1) * (q + 4) := by
          have hq2p2 : (q : ℤ)^2 < p^2 := by nlinarith only [hqp, hq3]
          have hdiff : (p : ℤ)^2 * (q - 1) * (q + 4) - (p^2 * q^2 + 2 * p^2 + 1) =
              p^2 * (3 * q - 6) - 1 := by ring
          have hpos : (0 : ℤ) < p^2 * (3 * q - 6) - 1 := by nlinarith only [hp3, hq3]
          linarith
        linarith
      · exact h_no_triple.1 rfl
      · exact hxr rfl
      · exact h_no_triple.2.2.2.2 rfl
      · exact h_no_triple.2.1 rfl
      · -- x = q * r (Survivor 4!)
        have hpq_gt : q * r < p * q ∧ r < p * q :=
          hx_not_in (p * q) (dvd_mul_of_dvd_left ⟨p, by ring⟩ r) (by nlinarith only [hp3, hq3])
            (by nlinarith only [hp3, hq3]) (by nlinarith only [hp3, hq3]) (hcomp3 p q r hp hq hr)
            (by intro h; exact hpr (Nat.eq_of_mul_eq_mul_right hq.pos (by linarith)).symm)
        have hrp : r < p := by nlinarith only [hpq_gt.1, hq3]
        have hr_ge : q + 2 ≤ r := by
          obtain ⟨mq, rfl⟩ := hqo; obtain ⟨mr, rfl⟩ := hro; omega
        have hsumZ : (p : ℤ)^2 * (q * r - 1) = (1 + q^2) * (1 + r^2) := by
          have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
          push_cast at hz; linarith
        have h1 : (r : ℤ)^2 * (q * r - 1) < (p : ℤ)^2 * (q * r - 1) := by
          have hqr1 : (0 : ℤ) < q * r - 1 := by nlinarith only [hq3, hr3]
          have hr2p2 : (r : ℤ)^2 < p^2 := by nlinarith only [hrp, hr3]
          nlinarith only [hqr1, hr2p2]
        have h2 : (1 + (q : ℤ)^2) * (1 + r^2) < (r : ℤ)^2 * (q * r - 1) := by
          have hdiff : (r : ℤ)^2 * (q * r - 1) - (1 + q^2) * (1 + r^2) =
              r^2 * (q * (r - q) - 2) - q^2 - 1 := by ring
          have hqrg : (4 : ℤ) ≤ q * (r - q) - 2 := by
            have : (2 : ℤ) ≤ r - q := by omega
            nlinarith only [hq3, this]
          have h4r2 : (4 : ℤ) * r^2 ≤ r^2 * (q * (r - q) - 2) := by nlinarith only [hqrg, hr3]
          have hq2r2 : (q : ℤ)^2 < r^2 := by nlinarith only [hqr, hq3]
          nlinarith only [hdiff, h4r2, hq2r2, hr3]
        linarith
      · exact h_no_triple.2.2.1 rfl
      · exact h_no_triple.2.2.2.1 rfl

-- Case Omega = 4, shape (1,1,1,1): n = p * q * r * s with p < q < r < s
lemma case_pqrs {k p q r s : ℕ} (hk2 : 2 ≤ k) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hk : k ≤ (p * q * r * s).divisors.card)
    (hw : p * q * r * s = sumSqSmallestDivisors k (p * q * r * s)) :
    3 ≤ p ∧ s < p * r ∧ p * q * r * s = (1 + p^2) * (1 + q^2 + r^2) + s^2 := by
  have hn : 0 < p * q * r * s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hs.pos
  have hcard_div : (p * q * r * s).divisors.card ≤ 16 := by
    apply card_divisors_le_of_list
      [1, p, q, r, s, p*q, p*r, p*s, q*r, q*s, r*s, p*q*r, p*q*s, p*r*s, q*r*s, p*q*r*s]
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact dvd_four_primes hp hq hr hs hd
  have hk8 : k ≤ 8 := by
    have := two_mul_le_divisors_card hk2 hk hw; omega
  by_cases hp2 : p = 2
  · exfalso
    subst hp2
    have hq3 : 3 ≤ q := by omega
    have hqo : Odd q := prime_odd_of_three_le hq hq3
    have hro : Odd r := prime_odd_of_three_le hr (by omega)
    have hso : Odd s := prime_odd_of_three_le hs (by omega)
    have hmod := odd_count_mod_four hw
    have h2mod4 : (2 * q * r * s) % 4 = 2 := by
      rw [mul_assoc, mul_assoc]; exact two_mul_odd_mod_four (hqo.mul (hro.mul hso))
    have hodd_sub : (prefSet k (2 * q * r * s)).filter Odd ⊆ {1, q, r, s, q * r} := by
      intro d hd
      obtain ⟨hmem, hdo⟩ := Finset.mem_filter.mp hd
      have hlt := prefSet_sq_lt hk2 hk hw hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases dvd_four_primes hp hq hr hs (prefSet_dvd hmem) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · exact False.elim (Nat.not_odd_iff_even.mpr (by decide : Even 2) hdo)
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_two_mul q) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_two_mul r) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (even_two_mul s) hdo)
      · right; right; right; right; rfl
      · have h2r : 2 * r < q * s := by nlinarith only [hq3, hrs]
        nlinarith only [hlt, h2r]
      · have h2q : 2 * q < r * s := by nlinarith only [hq3, hqr, hrs]
        nlinarith only [hlt, h2q]
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [mul_assoc]; exact even_two_mul _) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [mul_assoc]; exact even_two_mul _) hdo)
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [mul_assoc]; exact even_two_mul _) hdo)
      · have h2lt : 2 < q * r * s := by
          have : 2 < q * r := by nlinarith only [hq3, hqr]
          exact this.trans_le (Nat.le_mul_of_pos_right _ hs.pos)
        nlinarith only [hlt, h2lt]
      · exact False.elim (Nat.not_odd_iff_even.mpr (by rw [mul_assoc, mul_assoc]; exact even_two_mul _) hdo)
    have hodd_le5 : ((prefSet k (2 * q * r * s)).filter Odd).card ≤ 5 :=
      (Finset.card_le_card hodd_sub).trans (card_le_5 1 q r s (q * r))
    have hodd_eq2 : ((prefSet k (2 * q * r * s)).filter Odd).card = 2 := by
      change ((prefSet k (2 * q * r * s)).filter Odd).card % 4 = (2 * q * r * s) % 4 at hmod
      omega
    have hr_not : r ∉ prefSet k (2 * q * r * s) := by
      intro hrS
      have h1S : 1 ∈ prefSet k (2 * q * r * s) := prefSet_one (by omega) hn
      have hqS : q ∈ prefSet k (2 * q * r * s) :=
        prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left q 2) r) s) hqr.le hrS
      have h3sub : ({1, q, r} : Finset ℕ) ⊆ (prefSet k (2 * q * r * s)).filter Odd := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl | rfl
        · exact ⟨h1S, odd_one⟩
        · exact ⟨hqS, hqo⟩
        · exact ⟨hrS, hro⟩
      have h3card : ({1, q, r} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
      have := Finset.card_le_card h3sub
      omega
    have hSsub : prefSet k (2 * q * r * s) ⊆ {1, 2, q, 2 * q} := by
      intro d hd
      have hrdvd : r ∣ 2 * q * r * s := dvd_mul_of_dvd_left (dvd_mul_left r (2 * q)) s
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases dvd_four_primes hp hq hr hs (prefSet_dvd hd) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · exact False.elim (hr_not hd)
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd hrs.le hd))
      · right; right; right; rfl
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd (Nat.le_mul_of_pos_left r (by decide)) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd (hrs.le.trans (Nat.le_mul_of_pos_left s (by decide))) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd (Nat.le_mul_of_pos_left r hq.pos) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd (hrs.le.trans (Nat.le_mul_of_pos_left s hq.pos)) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd (Nat.le_mul_of_pos_right r hs.pos) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd (Nat.le_mul_of_pos_left r (by positivity)) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd (hrs.le.trans (Nat.le_mul_of_pos_left s (by positivity))) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd ((Nat.le_mul_of_pos_left r (by decide)).trans (Nat.le_mul_of_pos_right _ hs.pos)) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd ((Nat.le_mul_of_pos_left r hq.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hd))
      · exact False.elim (hr_not (prefSet_down hn.ne' hrdvd ((Nat.le_mul_of_pos_left r (by positivity)).trans (Nat.le_mul_of_pos_right _ hs.pos)) hd))
    have hle : 2 * q * r * s ≤ ∑ d ∈ ({1, 2, q, 2 * q} : Finset ℕ), d^2 := by
      rw [← prefSet_sum hw]; exact Finset.sum_le_sum_of_subset hSsub
    have h12 : (1 : ℕ) ≠ 2 := by decide
    have h1q : (1 : ℕ) ≠ q := by omega
    have h12q : (1 : ℕ) ≠ 2 * q := by omega
    have h2q : (2 : ℕ) ≠ q := by omega
    have h22q : (2 : ℕ) ≠ 2 * q := by omega
    have hq2q : q ≠ 2 * q := by omega
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h1q, h12q,
      h2q, h22q, hq2q, or_self, not_false_eq_true, Finset.sum_singleton] at hle
    have hrge : q + 2 ≤ r := by obtain ⟨mq, rfl⟩ := hqo; obtain ⟨mr, rfl⟩ := hro; omega
    have hsge : r + 2 ≤ s := by obtain ⟨mr, rfl⟩ := hro; obtain ⟨ms, rfl⟩ := hso; omega
    have hrs_gt : 3 * q < r * s := by nlinarith only [hq3, hrge, hsge]
    have hbig : 6 * q^2 < 2 * q * r * s := by
      have : 2 * q * (3 * q) < 2 * q * (r * s) := Nat.mul_lt_mul_of_pos_left hrs_gt (by omega)
      linarith [show 2 * q * (r * s) = 2 * q * r * s by ring]
    nlinarith only [hle, hbig, hq3]
  · -- All four primes are odd!
    have hp3 : 3 ≤ p := two_lt_odd_prime hp hp2
    have hpo : Odd p := prime_odd_of_three_le hp hp3
    have hqo : Odd q := prime_odd_of_three_le hq (by omega)
    have hro : Odd r := prime_odd_of_three_le hr (by omega)
    have hso : Odd s := prime_odd_of_three_le hs (by omega)
    have hno : Odd (p * q * r * s) := ((hpo.mul hqo).mul hro).mul hso
    have hodd_k : Odd k := odd_card_of_odd hk hw hno
    have h1S : 1 ∈ prefSet k (p * q * r * s) := prefSet_one (by omega) hn
    have hpS : p ∈ prefSet k (p * q * r * s) :=
      prefSet_odd_prime hno hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p q) r) s) hw
    have hqS : q ∈ prefSet k (p * q * r * s) :=
      prefSet_odd_prime hno hq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left q p) r) s) hw
    have hrS : r ∈ prefSet k (p * q * r * s) :=
      prefSet_odd_prime hno hr (dvd_mul_of_dvd_left (dvd_mul_left r (p * q)) s) hw
    have hsS : s ∈ prefSet k (p * q * r * s) :=
      prefSet_odd_prime hno hs (dvd_mul_left s (p * q * r)) hw
    have h5sub : ({1, p, q, r, s} : Finset ℕ) ⊆ prefSet k (p * q * r * s) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h5card : ({1, p, q, r, s} : Finset ℕ).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    have hkge5 : 5 ≤ k := by rw [← prefSet_card hk, ← h5card]; exact Finset.card_le_card h5sub
    have hk57 : k = 5 ∨ k = 7 := by obtain ⟨m, hm⟩ := hodd_k; omega
    rcases hk57 with hk5 | hk7
    · exfalso
      have hSeq : prefSet k (p * q * r * s) = {1, p, q, r, s} :=
        (Finset.eq_of_subset_of_card_le h5sub (by rw [prefSet_card hk, hk5, h5card])).symm
      have hpq_not : p * q ∉ prefSet k (p * q * r * s) := by
        rw [hSeq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
        · intro h; exact (Nat.not_prime_mul hp.one_lt.ne' hq.one_lt.ne') (h ▸ hr)
        · intro h; exact (Nat.not_prime_mul hp.one_lt.ne' hq.one_lt.ne') (h ▸ hs)
      have hspq : s < p * q := by
        by_contra! h
        exact hpq_not (prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_mul_right (p * q) r) s) h hsS)
      have hsum := prefSet_sum hw
      rw [hSeq] at hsum
      have h1p : (1 : ℕ) ≠ p := by omega
      have h1q : (1 : ℕ) ≠ q := by omega
      have h1r : (1 : ℕ) ≠ r := by omega
      have h1s : (1 : ℕ) ≠ s := by omega
      have hpq' : p ≠ q := hpq.ne
      have hpr' : p ≠ r := by omega
      have hps' : p ≠ s := by omega
      have hqr' : q ≠ r := hqr.ne
      have hqs' : q ≠ s := by omega
      have hrs' : r ≠ s := hrs.ne
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1p, h1q, h1r, h1s,
        hpq', hpr', hps', hqr', hqs', hrs', or_self, not_false_eq_true, Finset.sum_singleton,
        one_pow] at hsum
      have hq5 : 5 ≤ q := by obtain ⟨mp, rfl⟩ := hpo; obtain ⟨mq, rfl⟩ := hqo; omega
      have hr7 : 7 ≤ r := by obtain ⟨mq, rfl⟩ := hqo; obtain ⟨mr, rfl⟩ := hro; omega
      have h1 : 1 + p^2 + q^2 + r^2 + s^2 < 5 * s^2 := by
        nlinarith only [hp3, hpq, hqr, hrs]
      have h2 : 5 * s^2 < 5 * (p * q) * s := by
        nlinarith only [hspq, hs.pos]
      have h3 : 5 * (p * q) * s < p * q * r * s := by
        have h3a : 5 * (p * q) < p * q * r := by nlinarith only [hr7, Nat.mul_pos hp.pos hq.pos]
        exact Nat.mul_lt_mul_of_pos_right h3a hs.pos
      linarith
    · -- k = 7: prove prefSet = {1, p, q, r, s, p*q, p*r}!
      have h7card : (prefSet k (p * q * r * s)).card = 7 := by rw [prefSet_card hk, hk7]
      have hlt_pq : q < p * q := lt_mul_of_one_lt_left hq.pos hp.one_lt
      have hlt_pr : r < p * r := lt_mul_of_one_lt_left hr.pos hp.one_lt
      have hlt_qr : r < q * r := lt_mul_of_one_lt_left hr.pos hq.one_lt
      have hlt_pq_pr : p * q < p * r := Nat.mul_lt_mul_of_pos_left hqr hp.pos
      have hlt_pr_qr : p * r < q * r := Nat.mul_lt_mul_of_pos_right hpq hr.pos
      have hlt_qr_pqr : q * r < p * q * r := by
        rw [show p * q * r = p * (q * r) by ring]
        exact lt_mul_of_one_lt_left (Nat.mul_pos hq.pos hr.pos) hp.one_lt
      have hcomp : ∀ u v w : ℕ, u.Prime → v.Prime → w.Prime → u * v ≠ w :=
        fun u v w hu hv hw h => Nat.not_prime_mul hu.one_lt.ne' hv.one_lt.ne' (h ▸ hw)
      -- First, p*q*r ∉ prefSet (otherwise 8 distinct divisors ≤ p*q*r are in prefSet)
      have hpqr_not : p * q * r ∉ prefSet k (p * q * r * s) := by
        intro hpqrS
        have h8sub : ({1, p, q, r, p * q, p * r, q * r, p * q * r} : Finset ℕ) ⊆
            prefSet k (p * q * r * s) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h1S
          · exact hpS
          · exact hqS
          · exact hrS
          · exact prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_mul_right (p * q) r) s) (by omega) hpqrS
          · exact prefSet_down hn.ne' (dvd_mul_of_dvd_left ⟨q, by ring⟩ s) (by omega) hpqrS
          · exact prefSet_down hn.ne' (dvd_mul_of_dvd_left ⟨p, by ring⟩ s) (by omega) hpqrS
          · exact hpqrS
        have h8card : ({1, p, q, r, p * q, p * r, q * r, p * q * r} : Finset ℕ).card = 8 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          · omega
          · refine ⟨by omega, by omega⟩
          · refine ⟨by omega, by omega, by omega⟩
          · refine ⟨(hcomp p q r hp hq hr).symm, by omega, by omega, by omega⟩
          · refine ⟨by omega, by omega, by omega, by omega, by omega⟩
          · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        have := Finset.card_le_card h8sub
        omega
      -- No element among {p*s, q*r, q*s, r*s} can be in prefSet (otherwise p*q, p*r and it give ≥ 8 elements)
      have hbad_not : ∀ y, y ∣ p * q * r * s → p * r < y →
          y ≠ s → y ∉ prefSet k (p * q * r * s) := by
        intro y hyd hpry hys hyS
        have hpqS : p * q ∈ prefSet k (p * q * r * s) :=
          prefSet_down hn.ne' (dvd_mul_of_dvd_left (dvd_mul_right (p * q) r) s) (by omega) hyS
        have hprS : p * r ∈ prefSet k (p * q * r * s) :=
          prefSet_down hn.ne' (dvd_mul_of_dvd_left ⟨q, by ring⟩ s) hpry.le hyS
        have h8sub : ({1, p, q, r, s, p * q, p * r, y} : Finset ℕ) ⊆ prefSet k (p * q * r * s) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have h8card : ({1, p, q, r, s, p * q, p * r, y} : Finset ℕ).card = 8 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          · exact hpry.ne
          · refine ⟨by omega, by omega⟩
          · refine ⟨(hcomp p q s hp hq hs).symm, (hcomp p r s hp hr hs).symm, hys.symm⟩
          · refine ⟨by omega, (hcomp p q r hp hq hr).symm, by omega, by omega⟩
          · refine ⟨by omega, by omega, by omega, by omega, by omega⟩
          · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        have := Finset.card_le_card h8sub
        omega
      have hSsub7 : prefSet k (p * q * r * s) ⊆ {1, p, q, r, s, p * q, p * r} := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases dvd_four_primes hp hq hr hs (prefSet_dvd hd) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; left; rfl
        · right; right; right; right; left; rfl
        · right; right; right; right; right; left; rfl
        · right; right; right; right; right; right; rfl
        · exact False.elim (hbad_not (p * s) (prefSet_dvd hd) (Nat.mul_lt_mul_of_pos_left hrs hp.pos)
            (lt_mul_of_one_lt_left hs.pos hp.one_lt).ne' hd)
        · exact False.elim (hbad_not (q * r) (prefSet_dvd hd) hlt_pr_qr (hcomp q r s hq hr hs) hd)
        · exact False.elim (hbad_not (q * s) (prefSet_dvd hd)
            (hlt_pr_qr.trans (Nat.mul_lt_mul_of_pos_left hrs hq.pos))
            (lt_mul_of_one_lt_left hs.pos hq.one_lt).ne' hd)
        · exact False.elim (hbad_not (r * s) (prefSet_dvd hd)
            ((hlt_pr_qr.trans (Nat.mul_lt_mul_of_pos_left hrs hq.pos)).trans (Nat.mul_lt_mul_of_pos_right hqr hs.pos))
            (lt_mul_of_one_lt_left hs.pos hr.one_lt).ne' hd)
        · exact False.elim (hpqr_not hd)
        · exact False.elim (hpqr_not (prefSet_down hn.ne' (dvd_mul_right (p * q * r) s)
            (Nat.mul_le_mul_left (p * q) hrs.le) hd))
        · exact False.elim (hpqr_not (prefSet_down hn.ne' (dvd_mul_right (p * q * r) s)
            (by rw [show p * q * r = p * r * q by ring]; exact Nat.mul_le_mul_left (p * r) (hqr.trans hrs).le) hd))
        · exact False.elim (hpqr_not (prefSet_down hn.ne' (dvd_mul_right (p * q * r) s)
            (by rw [show p * q * r = q * r * p by ring]; exact Nat.mul_le_mul_left (q * r) ((hpq.trans hqr).trans hrs).le) hd))
        · exact False.elim (hpqr_not (prefSet_down hn.ne' (dvd_mul_right (p * q * r) s)
            (Nat.le_mul_of_pos_right _ hs.pos) hd))
      have h7card_rhs : ({1, p, q, r, s, p * q, p * r} : Finset ℕ).card ≤ 7 := by
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_le_5 q r s (p * q) (p * r)) 1)) 1)
      have hSeq : prefSet k (p * q * r * s) = {1, p, q, r, s, p * q, p * r} :=
        Finset.eq_of_subset_of_card_le hSsub7 (by rw [h7card]; exact h7card_rhs)
      have hsum := prefSet_sum hw
      rw [hSeq] at hsum
      have hne_1p : (1 : ℕ) ≠ p := by omega
      have hne_1q : (1 : ℕ) ≠ q := by omega
      have hne_1r : (1 : ℕ) ≠ r := by omega
      have hne_1s : (1 : ℕ) ≠ s := by omega
      have hne_1pq : (1 : ℕ) ≠ p * q := by omega
      have hne_1pr : (1 : ℕ) ≠ p * r := by omega
      have hne_pq : p ≠ q := hpq.ne
      have hne_pr : p ≠ r := by omega
      have hne_ps : p ≠ s := by omega
      have hne_ppq : p ≠ p * q := by omega
      have hne_ppr : p ≠ p * r := by omega
      have hne_qr : q ≠ r := hqr.ne
      have hne_qs : q ≠ s := by omega
      have hne_qpq : q ≠ p * q := by omega
      have hne_qpr : q ≠ p * r := by omega
      have hne_rs : r ≠ s := hrs.ne
      have hne_rpq : r ≠ p * q := (hcomp p q r hp hq hr).symm
      have hne_rpr : r ≠ p * r := by omega
      have hne_spq : s ≠ p * q := (hcomp p q s hp hq hs).symm
      have hne_spr : s ≠ p * r := (hcomp p r s hp hr hs).symm
      have hne_pqpr : p * q ≠ p * r := by omega
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hne_1p, hne_1q, hne_1r, hne_1s, hne_1pq, hne_1pr,
        hne_pq, hne_pr, hne_ps, hne_ppq, hne_ppr,
        hne_qr, hne_qs, hne_qpq, hne_qpr,
        hne_rs, hne_rpq, hne_rpr,
        hne_spq, hne_spr, hne_pqpr,
        or_self, not_false_eq_true, Finset.sum_singleton, one_pow] at hsum
      have heq : p * q * r * s = (1 + p^2) * (1 + q^2 + r^2) + s^2 := by linarith
      -- Also prove s < p * r (since q*r ∉ prefSet gives s < q*r, and p*r < s < q*r is impossible)
      have hqr_not : q * r ∉ prefSet k (p * q * r * s) :=
        hbad_not (q * r) ⟨p * s, by ring⟩ hlt_pr_qr (hcomp q r s hq hr hs)
      have hsqr : s < q * r := by
        by_contra! h
        exact hqr_not (prefSet_down hn.ne' ⟨p * s, by ring⟩ h hsS)
      have hspr : s < p * r := by
        by_contra! h
        have hq5 : 5 ≤ q := by obtain ⟨mp, rfl⟩ := hpo; obtain ⟨mq, rfl⟩ := hqo; omega
        have hr_ge : q + 2 ≤ r := by obtain ⟨mq, rfl⟩ := hqo; obtain ⟨mr, rfl⟩ := hro; omega
        have h1 : 1 + q^2 + r^2 < 2 * r^2 := by nlinarith only [hq5, hr_ge]
        have h2 : (1 + p^2) * (1 + q^2 + r^2) < 2 * (1 + p^2) * r^2 := by
          have := Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < 1 + p^2)
          linarith
        have h3 : (p * r) * (p * q * r - q * r) ≤ s * (p * q * r - s) := by
          have hs_le : p * r ≤ s := h
          have hsub_le : p * q * r - q * r ≤ p * q * r - s := by omega
          exact Nat.mul_le_mul hs_le hsub_le
        have h4 : s * (p * q * r - s) = (1 + p^2) * (1 + q^2 + r^2) := by
          have hs_le_pqr : s ≤ p * q * r := hsqr.le.trans hlt_qr_pqr.le
          zify [hs_le_pqr]
          have hz := congrArg (Nat.cast : ℕ → ℤ) heq
          push_cast at hz; linarith
        have h5 : 2 * (1 + p^2) * r^2 ≤ (p * r) * (p * q * r - q * r) := by
          zify [hlt_qr_pqr.le]
          have hfac : (p : ℤ) * r * (p * q * r - q * r) - 2 * (1 + p^2) * r^2 =
              r^2 * (p * (p - 1) * q - 2 * (1 + p^2)) := by ring
          have hpos : (0 : ℤ) ≤ p * (p - 1) * q - 2 * (1 + p^2) := by
            have hpp1 : (0 : ℤ) ≤ p * (p - 1) := by nlinarith only [hp3]
            have h5p : (5 : ℤ) * (p * (p - 1)) ≤ q * (p * (p - 1)) := by nlinarith only [hq5, hpp1]
            nlinarith only [hp3, h5p]
          have hr2 : (0 : ℤ) ≤ (r : ℤ)^2 := sq_nonneg _
          nlinarith only [hfac, hpos, hr2]
        omega
      exact ⟨hp3, hspr, heq⟩

end OMA.P_mo_509919_R1_H1_R2_H1

theorem OMA.solution : OMA.R_mo_509919_R1_H1_R2.H1 := by
  intro n k hlen hk hw
  open OMA.P_mo_509919_R1_H1_R2_H1 OMA.S_mo_509919 in
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inl rfl
  rcases eq_or_ne n 1 with rfl | hn1
  · exact Or.inr (Or.inl rfl)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [sumSqSmallestDivisors] at hw; exact False.elim (hn0 hw)
  rcases eq_or_ne k 1 with rfl | hk1
  · have h1 : sumSqSmallestDivisors 1 n = 1 := by
      have hsingle : n.divisors.filter (· ≤ 1) = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd, _⟩, h1⟩; have := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0); omega
        · rintro rfl; exact ⟨⟨one_dvd _, hn0⟩, le_rfl⟩
      have hsmall := Div509.prefix_of_cutoff n.divisors 1
      rw [hsingle] at hsmall
      simp only [Finset.card_singleton, Finset.sort_singleton] at hsmall
      unfold sumSqSmallestDivisors
      rw [hsmall]; simp
    rw [h1] at hw; exact Or.inr (Or.inl hw)
  have hk2 : 2 ≤ k := by omega
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn0
  have hsorted : n.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted n).pairwise
  have hprime : ∀ q ∈ n.primeFactorsList, q.Prime := fun _ hq => Nat.prime_of_mem_primeFactorsList hq
  match hl : n.primeFactorsList with
  | [] =>
    rw [hl] at hprod; simp at hprod; exact False.elim (hn1 hprod.symm)
  | [a] =>
    rw [hl] at hprod hprime
    have ha : a.Prime := hprime a (by simp)
    have hna : n = a := by simpa using hprod.symm
    exact False.elim (no_prime_pow (by omega) hn_pos ha (hna ▸ dvd_refl a) hw (by intro q hq; rw [hl] at hq; simpa using hq))
  | [a, b] =>
    rw [hl] at hprod hsorted hprime
    have ha : a.Prime := hprime a (by simp)
    have hb : b.Prime := hprime b (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
    have hnab : n = a * b := by simpa using hprod.symm
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact False.elim (no_prime_pow (by omega) hn_pos ha (hnab ▸ dvd_mul_right a a) hw
        (by intro q hq; rw [hl] at hq; simp at hq; rcases hq with rfl | rfl <;> rfl))
    · rw [hnab] at hk hw
      exact False.elim (case_ab hk2 ha hb hlt hk hw)
  | [a, b, c] =>
    rw [hl] at hprod hsorted hprime
    have ha : a.Prime := hprime a (by simp)
    have hb : b.Prime := hprime b (by simp)
    have hc : c.Prime := hprime c (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 c (by simp)
    have hnabc : n = a * b * c := by rw [← hprod]; simp [mul_assoc]
    rcases eq_or_lt_of_le hab with rfl | hab_lt <;> rcases eq_or_lt_of_le hbc with rfl | hbc_lt
    · exact False.elim (no_prime_pow (by omega) hn_pos ha (hnabc ▸ dvd_mul_of_dvd_left (dvd_mul_right a a) a) hw
        (by intro q hq; rw [hl] at hq; simp at hq; rcases hq with rfl | rfl | rfl <;> rfl))
    · have heq : n = a^2 * c := by rw [hnabc]; ring
      rw [heq] at hk hw
      exact False.elim (case_a2b_lt hk2 ha hc hbc_lt hk hw)
    · have heq : n = a * b^2 := by rw [hnabc]; ring
      rw [heq] at hk hw
      exact False.elim (case_ab2_lt hk2 ha hb hab_lt hk hw)
    · rw [hnabc] at hk hw ⊢
      exact Or.inr (Or.inr (Or.inl (case_abc hk2 ha hb hc hab_lt hbc_lt hk hw)))
  | [a, b, c, d] =>
    rw [hl] at hprod hsorted hprime
    have ha : a.Prime := hprime a (by simp)
    have hb : b.Prime := hprime b (by simp)
    have hc : c.Prime := hprime c (by simp)
    have hd : d.Prime := hprime d (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 c (by simp)
    have hcd : c ≤ d := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 d (by simp)
    have hnabcd : n = a * b * c * d := by rw [← hprod]; simp [mul_assoc]
    rcases eq_or_lt_of_le hab with rfl | hab_lt <;>
      rcases eq_or_lt_of_le hbc with rfl | hbc_lt <;>
      rcases eq_or_lt_of_le hcd with rfl | hcd_lt
    · exact False.elim (no_prime_pow (by omega) hn_pos ha (hnabcd ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a a) a) a) hw
        (by intro q hq; rw [hl] at hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl))
    · have heq : n = a^3 * d := by rw [hnabcd]; ring
      rw [heq] at hk hw
      exact False.elim (case_a3b_lt hk2 ha hd hcd_lt hk hw)
    · have heq : n = a^2 * c^2 := by rw [hnabcd]; ring
      rw [heq] at hk hw
      exact False.elim (case_a2b2 hk2 ha hc hbc_lt hk hw)
    · have heq : n = a^2 * c * d := by rw [hnabcd]; ring
      rw [heq] at hk hw
      exact False.elim (case_p2qr hk2 ha hc hd hbc_lt.ne (by omega) hcd_lt hk hw)
    · have heq : n = a * b^3 := by rw [hnabcd]; ring
      rw [heq] at hk hw
      exact False.elim (case_ab3_lt hk2 ha hb hab_lt hk hw)
    · have heq : n = b^2 * a * d := by rw [hnabcd]; ring
      rw [heq] at hk hw
      exact False.elim (case_p2qr hk2 hb ha hd hab_lt.ne.symm hcd_lt.ne (by omega) hk hw)
    · have heq : n = c^2 * a * b := by rw [hnabcd]; ring
      rw [heq] at hk hw
      exact False.elim (case_p2qr hk2 hc ha hb (by omega) hbc_lt.ne.symm hab_lt hk hw)
    · rw [hnabcd] at hk hw
      obtain ⟨hp3, hspr, hquart⟩ := case_pqrs hk2 ha hb hc hd hab_lt hbc_lt hcd_lt hk hw
      exact Or.inr (Or.inr (Or.inr ⟨a, b, c, d, ha, hb, hc, hd, hp3, hab_lt, hbc_lt, hcd_lt, hspr, hnabcd, hquart⟩))
  | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hl] at hlen; simp at hlen; omega
