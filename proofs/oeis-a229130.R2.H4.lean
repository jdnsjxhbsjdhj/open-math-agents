import OMAReductions.R_oeis_a229130_R2
import Mathlib

namespace SunLift

open Finset

def goodT (T : Finset ℕ) (x y : ℕ) : Prop :=
  ∀ p ∈ T, ¬ p ∣ x ^ 2 + y

instance (T : Finset ℕ) (x y : ℕ) : Decidable (goodT T x y) := by
  unfold goodT
  infer_instance

def goodEdge (n x y : ℕ) : Prop :=
  Nat.Coprime (x ^ 2 + y) (n - 1) ∧ Nat.Coprime (x ^ 2 + y) (n + 1)

def badPrimes (n M : ℕ) : Finset ℕ :=
  ((n - 1) * (n + 1)).primeFactors.filter (fun p => ¬ p ∣ M)

def budget (n M : ℕ) : ℕ :=
  ∑ p ∈ badPrimes n M, (n / (M * p) + 1)

def classSet (n M c : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun x => x % M = c)

lemma coprime_iff_primeFactors {a M : ℕ} (hM : 0 < M) :
    Nat.Coprime a M ↔ ∀ p ∈ M.primeFactors, ¬ p ∣ a := by
  constructor
  · intro hco p hp hpa
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hpg : p ∣ Nat.gcd a M := Nat.dvd_gcd hpa hpM
    rw [hco.gcd_eq_one] at hpg
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hpg
  · intro h
    by_contra hnc
    have hne : Nat.gcd a M ≠ 1 := hnc
    have hMne : M ≠ 0 := by omega
    have hgne : Nat.gcd a M ≠ 0 := by
      intro hg0
      exact hMne (Nat.eq_zero_of_gcd_eq_zero_right hg0)
    let p := (Nat.gcd a M).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne
    have hpd : p ∣ Nat.gcd a M := Nat.minFac_dvd _
    have hpM : p ∣ M := dvd_trans hpd (Nat.gcd_dvd_right a M)
    have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a M)
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpM, hMne⟩) hpa

lemma goodEdge_of_M_T {n M x y : ℕ} (hn : 2 ≤ n)
    (hM : Nat.Coprime (x ^ 2 + y) M)
    (hT : goodT (badPrimes n M) x y) :
    goodEdge n x y := by
  have hprod_ne : (n - 1) * (n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hco : Nat.Coprime (x ^ 2 + y) ((n - 1) * (n + 1)) := by
    rw [coprime_iff_primeFactors (Nat.pos_of_ne_zero hprod_ne)]
    intro p hp hpd
    by_cases hpM : p ∣ M
    · have hpg : p ∣ Nat.gcd (x ^ 2 + y) M := Nat.dvd_gcd hpd hpM
      rw [hM.gcd_eq_one] at hpg
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hpg
    · exact hT p (Finset.mem_filter.mpr ⟨hp, hpM⟩) hpd
  exact Nat.coprime_mul_iff_right.mp hco

lemma coprime_M_of_modEq {M x1 y1 x2 y2 : ℕ}
    (hx : x1 % M = x2 % M) (hy : y1 % M = y2 % M)
    (h : Nat.Coprime (x1 ^ 2 + y1) M) :
    Nat.Coprime (x2 ^ 2 + y2) M := by
  have hmod : x1 ^ 2 + y1 ≡ x2 ^ 2 + y2 [MOD M] := by
    exact Nat.ModEq.add (Nat.ModEq.pow 2 hx) hy
  have hgcd : Nat.gcd (x1 ^ 2 + y1) M = Nat.gcd (x2 ^ 2 + y2) M :=
    Nat.ModEq.gcd_eq hmod
  unfold Nat.Coprime at h ⊢
  rw [← hgcd]
  exact h

lemma coprime_M_of_path_m {n m M x y : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hM : 0 < M)
    (hMdvd : M ∣ (n - 1) * (n + 1)) (hmod : m % M = n % M)
    (hgood : goodEdge m x y) :
    Nat.Coprime (x ^ 2 + y) M := by
  rw [coprime_iff_primeFactors hM]
  intro p hp hpd
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
  have hpmn : m ≡ n [MOD p] := Nat.ModEq.of_dvd hpM hmod
  have hpprod : p ∣ (n - 1) * (n + 1) := dvd_trans hpM hMdvd
  rcases hprime.dvd_mul.mp hpprod with h1 | h2
  · have hn1 : n ≡ 1 [MOD p] := by
      have h0 : n - 1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h1
      have := h0.add_right 1
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using this
    have hm1 : m ≡ 1 [MOD p] := hpmn.trans hn1
    have hpm1 : p ∣ m - 1 := by
      rw [← Nat.modEq_zero_iff_dvd]
      have h1' : (m - 1) + 1 ≡ 0 + 1 [MOD p] := by
        simpa [Nat.sub_add_cancel hm] using hm1
      exact Nat.ModEq.add_right_cancel' 1 h1'
    have hpg : p ∣ Nat.gcd (x ^ 2 + y) (m - 1) := Nat.dvd_gcd hpd hpm1
    rw [hgood.1.gcd_eq_one] at hpg
    exact hprime.not_dvd_one hpg
  · have hn1 : n + 1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h2
    have hm1 : m + 1 ≡ 0 [MOD p] := (hpmn.add_right 1).trans hn1
    have hpm1 : p ∣ m + 1 := Nat.modEq_zero_iff_dvd.mp hm1
    have hpg : p ∣ Nat.gcd (x ^ 2 + y) (m + 1) := Nat.dvd_gcd hpd hpm1
    rw [hgood.2.gcd_eq_one] at hpg
    exact hprime.not_dvd_one hpg

lemma good_closing_edge {n : ℕ} (hn : 2 ≤ n) : goodEdge n n 0 := by
  have h1 : Nat.Coprime n (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq]
    simp
  have h2 : Nat.Coprime n (n + 1) := by
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  refine ⟨?_, ?_⟩
  · rw [add_zero]; exact h1.pow_left 2
  · rw [add_zero]; exact h2.pow_left 2

lemma card_same_mod_le {n d r : ℕ} (_hd : 0 < d) (S : Finset ℕ)
    (hsub : S ⊆ Finset.range (n + 1)) (hmod : ∀ x ∈ S, x % d = r) :
    S.card ≤ n / d + 1 := by
  have hmaps : ∀ x ∈ S, x / d ∈ Finset.range (n / d + 1) := by
    intro x hx
    have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub hx))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxn))
  have hinj : Set.InjOn (fun x => x / d) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hmx : x % d = r := hmod x hx
    have hmy : y % d = r := hmod y hy
    have ex := Nat.div_add_mod x d
    have ey := Nat.div_add_mod y d
    dsimp at hxy
    rw [hxy, hmx] at ex
    rw [hmy] at ey
    omega
  calc S.card
      ≤ (Finset.range (n / d + 1)).card := Finset.card_le_card_of_injOn (· / d) hmaps hinj
    _ = n / d + 1 := Finset.card_range _

lemma mod_mul_eq_of_mod_eq {M p x y : ℕ} (hco : Nat.Coprime M p)
    (hM : x % M = y % M) (hp : x % p = y % p) :
    x % (M * p) = y % (M * p) := by
  change x ≡ y [MOD M * p]
  exact Nat.modEq_and_modEq_iff_modEq_mul hco |>.mp ⟨hM, hp⟩

lemma card_bad_out_prime_le {n M c p x : ℕ} (hM : 0 < M) (hp : p ∈ badPrimes n M)
    (S : Finset ℕ) (hsub : S ⊆ classSet n M c) :
    (S.filter (fun y => p ∣ x ^ 2 + y)).card ≤ n / (M * p) + 1 := by
  have hpf := Finset.mem_filter.mp hp
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpf.1
  have hppos : 0 < p := hprime.pos
  have hco : Nat.Coprime M p := (hprime.coprime_iff_not_dvd.mpr hpf.2).symm
  let F := S.filter (fun y => p ∣ x ^ 2 + y)
  by_cases hne : F.Nonempty
  · obtain ⟨y0, hy0⟩ := hne
    apply card_same_mod_le (Nat.mul_pos hM hppos) F
    · intro y hy
      exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hy).1)).1
    · intro y hy
      have hyM : y % M = c := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hy).1)).2
      have hy0M : y0 % M = c := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hy0).1)).2
      have hyp : p ∣ x ^ 2 + y := (Finset.mem_filter.mp hy).2
      have hy0p : p ∣ x ^ 2 + y0 := (Finset.mem_filter.mp hy0).2
      have hmodp : y % p = y0 % p := by
        have h1 : x ^ 2 + y ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hyp
        have h2 : x ^ 2 + y0 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hy0p
        have h3 : x ^ 2 + y ≡ x ^ 2 + y0 [MOD p] := h1.trans h2.symm
        exact Nat.ModEq.add_left_cancel' (x ^ 2) h3
      exact mod_mul_eq_of_mod_eq hco (hyM.trans hy0M.symm) hmodp
  · change F.card ≤ n / (M * p) + 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma card_bad_out_le {n M c x : ℕ} (hM : 0 < M)
    (S : Finset ℕ) (hsub : S ⊆ classSet n M c) :
    (S.filter (fun y => ¬ goodT (badPrimes n M) x y)).card ≤ budget n M := by
  have hcov : S.filter (fun y => ¬ goodT (badPrimes n M) x y) ⊆
      (badPrimes n M).biUnion (fun p => S.filter (fun y => p ∣ x ^ 2 + y)) := by
    intro y hy
    obtain ⟨hyS, hng⟩ := Finset.mem_filter.mp hy
    unfold goodT at hng
    push Not at hng
    obtain ⟨p, hp, hpd⟩ := hng
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hyS, hpd⟩⟩
  calc (S.filter (fun y => ¬ goodT (badPrimes n M) x y)).card
      ≤ ((badPrimes n M).biUnion (fun p => S.filter (fun y => p ∣ x ^ 2 + y))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ p ∈ badPrimes n M, (S.filter (fun y => p ∣ x ^ 2 + y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ badPrimes n M, (n / (M * p) + 1) :=
        Finset.sum_le_sum (fun p hp => card_bad_out_prime_le hM hp S hsub)

lemma zmod_sq_eq_at_most_two {p : ℕ} (hp : Nat.Prime p) (a : ZMod p) :
    ∃ r1 r2 : ZMod p, ∀ z : ZMod p, z ^ 2 = a → z = r1 ∨ z = r2 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : ∃ r : ZMod p, r ^ 2 = a
  · obtain ⟨r, hr⟩ := h
    refine ⟨r, -r, ?_⟩
    intro z hz
    have hsq : z ^ 2 = r ^ 2 := hz.trans hr.symm
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · refine ⟨0, 0, ?_⟩
    intro z hz
    exact absurd ⟨z, hz⟩ h

lemma card_bad_in_prime_le {n M c p y : ℕ} (hM : 0 < M) (hp : p ∈ badPrimes n M)
    (S : Finset ℕ) (hsub : S ⊆ classSet n M c) :
    (S.filter (fun x => p ∣ x ^ 2 + y)).card ≤ 2 * (n / (M * p) + 1) := by
  have hpf := Finset.mem_filter.mp hp
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpf.1
  have hppos : 0 < p := hprime.pos
  have hco : Nat.Coprime M p := (hprime.coprime_iff_not_dvd.mpr hpf.2).symm
  obtain ⟨r1, r2, hr⟩ := zmod_sq_eq_at_most_two hprime (-(y : ZMod p))
  let F1 := S.filter (fun x : ℕ => (x : ZMod p) = r1)
  let F2 := S.filter (fun x : ℕ => (x : ZMod p) = r2)
  have hcov : S.filter (fun x => p ∣ x ^ 2 + y) ⊆ F1 ∪ F2 := by
    intro x hx
    obtain ⟨hxS, hxd⟩ := Finset.mem_filter.mp hx
    have hzero : ((x ^ 2 + y : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hxd
    have hsq : (x : ZMod p) ^ 2 = -(y : ZMod p) := by
      push_cast at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    rcases hr (x : ZMod p) hsq with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, h2⟩)
  have hpart : ∀ r : ZMod p, (S.filter (fun x : ℕ => (x : ZMod p) = r)).card ≤ n / (M * p) + 1 := by
    intro r
    let Fr := S.filter (fun x : ℕ => (x : ZMod p) = r)
    by_cases hne : Fr.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      apply card_same_mod_le (Nat.mul_pos hM hppos) Fr
      · intro x hx
        exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hx).1)).1
      · intro x hx
        have hxM : x % M = c := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hx).1)).2
        have hx0M : x0 % M = c := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mp hx0).1)).2
        have hxz : (x : ZMod p) = (x0 : ZMod p) :=
          (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx0).2.symm
        have hmodp : x % p = x0 % p := (ZMod.natCast_eq_natCast_iff' x x0 p).mp hxz
        exact mod_mul_eq_of_mod_eq hco (hxM.trans hx0M.symm) hmodp
    · change Fr.card ≤ n / (M * p) + 1
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  calc (S.filter (fun x => p ∣ x ^ 2 + y)).card
      ≤ (F1 ∪ F2).card := Finset.card_le_card hcov
    _ ≤ F1.card + F2.card := Finset.card_union_le _ _
    _ ≤ (n / (M * p) + 1) + (n / (M * p) + 1) := Nat.add_le_add (hpart r1) (hpart r2)
    _ = 2 * (n / (M * p) + 1) := by ring

lemma card_bad_in_le {n M c y : ℕ} (hM : 0 < M)
    (S : Finset ℕ) (hsub : S ⊆ classSet n M c) :
    (S.filter (fun x => ¬ goodT (badPrimes n M) x y)).card ≤ 2 * budget n M := by
  have hcov : S.filter (fun x => ¬ goodT (badPrimes n M) x y) ⊆
      (badPrimes n M).biUnion (fun p => S.filter (fun x => p ∣ x ^ 2 + y)) := by
    intro x hx
    obtain ⟨hxS, hng⟩ := Finset.mem_filter.mp hx
    unfold goodT at hng
    push Not at hng
    obtain ⟨p, hp, hpd⟩ := hng
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hxS, hpd⟩⟩
  calc (S.filter (fun x => ¬ goodT (badPrimes n M) x y)).card
      ≤ ((badPrimes n M).biUnion (fun p => S.filter (fun x => p ∣ x ^ 2 + y))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ p ∈ badPrimes n M, (S.filter (fun x => p ∣ x ^ 2 + y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ badPrimes n M, 2 * (n / (M * p) + 1) :=
        Finset.sum_le_sum (fun p hp => card_bad_in_prime_le hM hp S hsub)
    _ = 2 * budget n M := by rw [← Finset.mul_sum]; rfl

lemma exists_good_shift_prime {p : ℕ} (hp : Nat.Prime p) :
    ∃ s : ℕ, ¬ p ∣ s ∧ ∀ x : ℕ, ¬ p ∣ x ^ 2 + x + s := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h2 : p = 2
  · subst h2
    refine ⟨1, by decide, ?_⟩
    intro x hxd
    have hmod : (x ^ 2 + x + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.add_mod (x ^ 2), Nat.pow_mod]
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have h0 : (x ^ 2 + x + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hxd
    omega
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hpd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hpd2
      have hge : 2 ≤ p := hp.two_le
      omega
    have h4ne : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = (2 : ZMod p) * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2ne h2ne
    have hnotinj : ¬ Function.Injective (fun y : ZMod p => y ^ 2) := by
      intro hinj
      have heq : (1 : ZMod p) ^ 2 = (-1 : ZMod p) ^ 2 := by ring
      have h1 : (1 : ZMod p) = -1 := hinj heq
      have hsum : (2 : ZMod p) = 0 := by
        calc (2 : ZMod p) = 1 + 1 := by norm_num
          _ = -1 + 1 := congrArg (· + 1) h1
          _ = 0 := by ring
      exact h2ne hsum
    have hnotsurj : ¬ Function.Surjective (fun y : ZMod p => y ^ 2) := by
      intro hsurj
      exact hnotinj ((Finite.injective_iff_surjective).mpr hsurj)
    rw [Function.Surjective] at hnotsurj
    push Not at hnotsurj
    obtain ⟨d, hd⟩ := hnotsurj
    let sv : ZMod p := (1 - d) * (4 : ZMod p)⁻¹
    have h4sv : (4 : ZMod p) * sv = 1 - d := by
      dsimp [sv]
      rw [← mul_assoc, mul_comm (4 : ZMod p), mul_assoc, mul_inv_cancel₀ h4ne, mul_one]
    have hsv_ne : sv ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at h4sv
      have hd1 : d = 1 := by
        have := eq_add_of_sub_eq' h4sv.symm
        simpa using this.symm
      exact hd 1 (by simp [hd1])
    refine ⟨sv.val, ?_, ?_⟩
    · intro hpd
      have hz : ((sv.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
      rw [ZMod.natCast_zmod_val] at hz
      exact hsv_ne hz
    · intro x hpd
      have hz : ((x ^ 2 + x + sv.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      have hsq : (2 * (x : ZMod p) + 1) ^ 2 = d := by
        have hmul : (4 : ZMod p) * ((x : ZMod p) ^ 2 + (x : ZMod p) + sv) = 0 := by
          rw [hz, mul_zero]
        have h1 : (2 * (x : ZMod p) + 1) ^ 2 - d =
            (4 : ZMod p) * ((x : ZMod p) ^ 2 + (x : ZMod p) + sv) := by
          calc (2 * (x : ZMod p) + 1) ^ 2 - d
              = 4 * (x : ZMod p) ^ 2 + 4 * (x : ZMod p) + (1 - d) := by ring
            _ = 4 * (x : ZMod p) ^ 2 + 4 * (x : ZMod p) + 4 * sv := by rw [h4sv]
            _ = 4 * ((x : ZMod p) ^ 2 + (x : ZMod p) + sv) := by ring
        rw [hmul] at h1
        exact sub_eq_zero.mp h1
      exact hd (2 * (x : ZMod p) + 1) hsq

lemma crt_finset_primes (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (target : ℕ → ℕ) :
    ∃ s : ℕ, ∀ p ∈ S, s ≡ target p [MOD p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p S hpS ih =>
    have hprime : Nat.Prime p := hp p (Finset.mem_insert_self p S)
    have hp_rest : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    obtain ⟨s', hs'⟩ := ih hp_rest
    have hco : Nat.Coprime p (∏ q ∈ S, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hqprime : Nat.Prime q := hp_rest q hq
      have hne : p ≠ q := fun heq => hpS (heq ▸ hq)
      exact (Nat.coprime_primes hprime hqprime).mpr hne
    let res := Nat.chineseRemainder hco (target p) s'
    refine ⟨res.val, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact res.property.1
    · have hqd : q ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem _ hqS
      exact (Nat.ModEq.of_dvd hqd res.property.2).trans (hs' q hqS)

lemma exists_good_shift {M : ℕ} (hM : 0 < M) :
    ∃ s : ℕ, Nat.Coprime s M ∧ ∀ x : ℕ, Nat.Coprime (x ^ 2 + x + s) M := by
  let target : ℕ → ℕ := fun p =>
    if h : Nat.Prime p then Classical.choose (exists_good_shift_prime h) else 0
  have htarget : ∀ p, (hp : Nat.Prime p) →
      ¬ p ∣ target p ∧ ∀ x : ℕ, ¬ p ∣ x ^ 2 + x + target p := by
    intro p hp
    simp only [target, dif_pos hp]
    exact Classical.choose_spec (exists_good_shift_prime hp)
  obtain ⟨s, hs⟩ := crt_finset_primes M.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) target
  refine ⟨s, ?_, ?_⟩
  · rw [coprime_iff_primeFactors hM]
    intro p hp hpd
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hmod : s ≡ target p [MOD p] := hs p hp
    have htd : p ∣ target p := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpd))
    exact (htarget p hprime).1 htd
  · intro x
    rw [coprime_iff_primeFactors hM]
    intro p hp hpd
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hmod : x ^ 2 + x + s ≡ x ^ 2 + x + target p [MOD p] :=
      Nat.ModEq.add_left (x ^ 2 + x) (hs p hp)
    have htd : p ∣ x ^ 2 + x + target p :=
      Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpd))
    exact (htarget p hprime).2 x htd

lemma card_Ioc_single_mod (a M c : ℕ) (hM : 0 < M) (hc : c < M) :
    ((Finset.Ioc a (a + M)).filter (fun x => x % M = c)).card = 1 := by
  let off := (c + M - (a + 1) % M) % M
  let x0 := a + 1 + off
  have hoff_lt : off < M := Nat.mod_lt _ hM
  have hx0_mem : x0 ∈ (Finset.Ioc a (a + M)).filter (fun x => x % M = c) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hrem : (a + 1) % M < M := Nat.mod_lt _ hM
    dsimp [x0, off]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : a + 1 + (c + M - (a + 1) % M) =
        M * ((a + 1) / M + 1) + c := by
      have hd := Nat.div_add_mod (a + 1) M
      rw [Nat.mul_add, mul_one]
      omega
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have heq : (Finset.Ioc a (a + M)).filter (fun x => x % M = c) = {x0} := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_singleton]
      obtain ⟨hxI, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxa, hxam⟩ := Finset.mem_Ioc.mp hxI
      obtain ⟨hx0I, hx0m⟩ := Finset.mem_filter.mp hx0_mem
      obtain ⟨hx0a, hx0am⟩ := Finset.mem_Ioc.mp hx0I
      have ex := Nat.div_add_mod x M
      have ex0 := Nat.div_add_mod x0 M
      rw [hxm] at ex
      rw [hx0m] at ex0
      by_cases hlt : x / M < x0 / M
      · have hle : M * (x / M + 1) ≤ M * (x0 / M) := Nat.mul_le_mul_left M hlt
        rw [Nat.mul_add, mul_one] at hle
        omega
      · by_cases hgt : x0 / M < x / M
        · have hle : M * (x0 / M + 1) ≤ M * (x / M) := Nat.mul_le_mul_left M hgt
          rw [Nat.mul_add, mul_one] at hle
          omega
        · have hdeq : x / M = x0 / M := by omega
          rw [hdeq] at ex
          omega
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      exact hx0_mem
  rw [heq, Finset.card_singleton]

lemma card_Ioc_mod_eq (m q M c : ℕ) (hM : 0 < M) (hc : c < M) :
    ((Finset.Ioc m (m + q * M)).filter (fun x => x % M = c)).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : Finset.Ioc m (m + (q + 1) * M) =
        Finset.Ioc m (m + q * M) ∪ Finset.Ioc (m + q * M) (m + q * M + M) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ioc]
      have hmul : (q + 1) * M = q * M + M := by ring
      omega
    have hdisj : Disjoint ((Finset.Ioc m (m + q * M)).filter (fun x => x % M = c))
        ((Finset.Ioc (m + q * M) (m + q * M + M)).filter (fun x => x % M = c)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1).1
      omega
    rw [heq, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
      card_Ioc_single_mod (m + q * M) M c hM hc]

lemma classSet_card_eq {n m q M c : ℕ} (hM : 0 < M) (hc : c < M) (hn : n = m + q * M) :
    (classSet n M c).card = (classSet m M c).card + q := by
  have heq : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Ioc m n := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (classSet m M c) ((Finset.Ioc m n).filter (fun x => x % M = c)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1).1
    omega
  have hsplit : classSet n M c = classSet m M c ∪ (Finset.Ioc m n).filter (fun x => x % M = c) := by
    simp only [classSet, heq, Finset.filter_union]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hn, card_Ioc_mod_eq m q M c hM hc]

lemma exists_tail {n m q M : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hM : 0 < M)
    (hMdvd : M ∣ (n - 1) * (n + 1)) (hmod : m % M = n % M) (hn : n = m + q * M)
    (hroom : 3 * budget n M + 6 < q)
    (g : Equiv.Perm (Fin (m + 1))) (_hg0 : g 0 = 0) (hgm : g (Fin.last m) = Fin.last m)
    (hgedge : ∀ i : Fin (m + 1), goodEdge m (g i).val (g (i + 1)).val) :
    ∃ tail : Fin (m + 1) → ℕ,
      (∀ i, tail i ∈ classSet n M ((g i).val % M)) ∧
      (∀ i, tail i ≠ 0) ∧
      tail (Fin.last m) = n ∧
      Function.Injective tail ∧
      (∀ i : Fin m, goodEdge n (tail i.castSucc) (tail i.succ)) := by
  let r : Fin (m + 1) → ℕ := fun i => (g i).val % M
  have hr_last : r (Fin.last m) = n % M := by
    simp [r, hgm, hmod]
  have hslot_card : ∀ c : ℕ,
      (Finset.univ.filter (fun i : Fin (m + 1) => r i = c)).card = (classSet m M c).card := by
    intro c
    apply Finset.card_bij (fun i _ => (g i).val)
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (g i).isLt, ?_⟩
      exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact g.injective (Fin.ext hij)
    · intro x hx
      obtain ⟨hxr, hxm⟩ := Finset.mem_filter.mp hx
      refine ⟨g.symm ⟨x, Finset.mem_range.mp hxr⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [r, hxm]
      · simp
  have hprefix : ∀ k : ℕ, (hk : k ≤ m) →
      ∃ f : Fin k → ℕ,
        (∀ i, f i ∈ classSet n M (r ⟨i.val, by have := i.isLt; omega⟩)) ∧
        (∀ i, f i ≠ 0) ∧
        (∀ i, f i ≠ n) ∧
        Function.Injective f ∧
        (∀ (i : ℕ) (hi : i + 1 < k), goodT (badPrimes n M) (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) ∧
        (∀ (i : Fin k), i.val + 1 = m → goodT (badPrimes n M) (f i) n) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Fin.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro i hi; omega
      · intro i; exact Fin.elim0 i
    | succ k ih =>
      obtain ⟨f, hfmem, hf0, hfn, hfinj, hfchain, hflast⟩ := ih (by omega)
      let c := r ⟨k, by omega⟩
      have hc_lt : c < M := Nat.mod_lt _ hM
      let usedC := ((Finset.univ.image f) ∪ {0, n}).filter (fun x => x % M = c)
      let otherSlots := (Finset.univ.filter (fun j : Fin (m + 1) => r j = c)).erase ⟨k, by omega⟩
      have hk_in : (⟨k, by omega⟩ : Fin (m + 1)) ∈
          Finset.univ.filter (fun j : Fin (m + 1) => r j = c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hother_card : otherSlots.card + 1 = (classSet m M c).card := by
        rw [← hslot_card c]
        exact Finset.card_erase_add_one hk_in
      let fnUsed := ((Finset.univ.image f) ∪ {n}).filter (fun x => x % M = c)
      have hfnUsed_le : fnUsed.card ≤ otherSlots.card := by
        have hcov : fnUsed ⊆ otherSlots.image (fun j =>
            if h : j.val < k then f ⟨j.val, h⟩ else n) := by
          intro x hx
          obtain ⟨hxu, hxm⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_union.mp hxu with hxi | hxn
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxi
            refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, ?_, ?_⟩
            · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              · intro heq
                have := congrArg Fin.val heq
                dsimp at this
                omega
              · exact (Finset.mem_filter.mp (hfmem i)).2.symm.trans hxm
            · simp [i.isLt]
          · rw [Finset.mem_singleton.mp hxn] at hxm ⊢
            refine Finset.mem_image.mpr ⟨Fin.last m, ?_, ?_⟩
            · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              · intro heq
                have := congrArg Fin.val heq
                simp at this
                omega
              · exact hr_last.trans hxm
            · simp [show ¬ m < k by omega]
        calc fnUsed.card
            ≤ (otherSlots.image (fun j => if h : j.val < k then f ⟨j.val, h⟩ else n)).card :=
              Finset.card_le_card hcov
          _ ≤ otherSlots.card := Finset.card_image_le
      have husedC_le : usedC.card ≤ (classSet m M c).card := by
        have hcov : usedC ⊆ fnUsed ∪ {0} := by
          intro x hx
          obtain ⟨hxu, hxm⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_union.mp hxu with hxi | h0n
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxi, hxm⟩)
          · rcases Finset.mem_insert.mp h0n with rfl | hn'
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hn', hxm⟩)
        calc usedC.card
            ≤ (fnUsed ∪ {0}).card := Finset.card_le_card hcov
          _ ≤ fnUsed.card + ({0} : Finset ℕ).card := Finset.card_union_le _ _
          _ ≤ otherSlots.card + 1 := by simp [hfnUsed_le]
          _ = (classSet m M c).card := hother_card
      let avail := classSet n M c \ usedC
      have hused_eq : classSet n M c \ ((Finset.univ.image f) ∪ {0, n}) = avail := by
        ext x
        simp only [avail, usedC, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · intro ⟨hx, hnu⟩
          exact ⟨hx, fun h => hnu h.1⟩
        · intro ⟨hx, hnu⟩
          exact ⟨hx, fun h => hnu ⟨h, (Finset.mem_filter.mp hx).2⟩⟩
      have husedC_sub : usedC ⊆ classSet n M c := by
        intro x hx
        obtain ⟨hxu, hxm⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hxm⟩
        rcases Finset.mem_union.mp hxu with hxi | h0n
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxi
          exact Finset.mem_range.mp (Finset.mem_filter.mp (hfmem i)).1
        · rcases Finset.mem_insert.mp h0n with rfl | hn'
          · omega
          · rw [Finset.mem_singleton.mp hn']; omega
      have havail_ge : q ≤ avail.card := by
        have hcard := Finset.card_sdiff_add_card_eq_card husedC_sub
        have hcc := classSet_card_eq hM hc_lt hn
        change q ≤ (classSet n M c \ usedC).card
        omega
      let badPrev : Finset ℕ :=
        if h0 : 0 < k then
          avail.filter (fun y => ¬ goodT (badPrimes n M) (f ⟨k - 1, by omega⟩) y)
        else ∅
      let badNext : Finset ℕ :=
        if hlast : k + 1 = m then
          avail.filter (fun y => ¬ goodT (badPrimes n M) y n)
        else ∅
      have hbp : badPrev.card ≤ budget n M := by
        by_cases h0 : 0 < k
        · simp only [badPrev, dif_pos h0]
          exact card_bad_out_le hM avail Finset.sdiff_subset
        · simp [badPrev, h0]
      have hbn : badNext.card ≤ 2 * budget n M := by
        by_cases hlast : k + 1 = m
        · simp only [badNext, dif_pos hlast]
          exact card_bad_in_le hM avail Finset.sdiff_subset
        · simp [badNext, hlast]
      have hnonempty : (avail \ (badPrev ∪ badNext)).Nonempty := by
        apply Finset.card_pos.mp
        have hu : (badPrev ∪ badNext).card ≤ 3 * budget n M := by
          calc (badPrev ∪ badNext).card
              ≤ badPrev.card + badNext.card := Finset.card_union_le _ _
            _ ≤ budget n M + 2 * budget n M := Nat.add_le_add hbp hbn
            _ = 3 * budget n M := by ring
        have hd := Finset.le_card_sdiff (badPrev ∪ badNext) avail
        omega
      obtain ⟨y, hy⟩ := hnonempty
      obtain ⟨hy_av, hy_nb⟩ := Finset.mem_sdiff.mp hy
      have hy_cl : y ∈ classSet n M c := (Finset.mem_sdiff.mp hy_av).1
      have hy_nu : y ∉ (Finset.univ.image f) ∪ {0, n} := by
        rw [← hused_eq] at hy_av
        exact (Finset.mem_sdiff.mp hy_av).2
      have hy_nf : ∀ i : Fin k, y ≠ f i := by
        intro i heq
        apply hy_nu
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
      have hy0 : y ≠ 0 := by
        intro heq
        apply hy_nu
        exact Finset.mem_union_right _ (by simp [heq])
      have hyn : y ≠ n := by
        intro heq
        apply hy_nu
        exact Finset.mem_union_right _ (by simp [heq])
      let f' : Fin (k + 1) → ℕ := fun i => if h : i.val < k then f ⟨i.val, h⟩ else y
      refine ⟨f', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i.val < k
        · simp only [f', dif_pos h]
          exact hfmem ⟨i.val, h⟩
        · simp only [f', dif_neg h]
          have hik : i.val = k := by omega
          simpa [c, hik] using hy_cl
      · intro i
        by_cases h : i.val < k
        · simp only [f', dif_pos h]; exact hf0 _
        · simp only [f', dif_neg h]; exact hy0
      · intro i
        by_cases h : i.val < k
        · simp only [f', dif_pos h]; exact hfn _
        · simp only [f', dif_neg h]; exact hyn
      · intro i j hij
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [f', dif_pos hi, dif_pos hj] at hij
          have := congrArg Fin.val (hfinj hij)
          exact Fin.ext this
        · simp only [f', dif_pos hi, dif_neg hj] at hij
          exact absurd hij.symm (hy_nf ⟨i.val, hi⟩)
        · simp only [f', dif_neg hi, dif_pos hj] at hij
          exact absurd hij (hy_nf ⟨j.val, hj⟩)
        · exact Fin.ext (by omega)
      · intro i hi
        by_cases hik : i + 1 < k
        · have hi' : i < k := by omega
          simp only [f', dif_pos hi', dif_pos hik]
          exact hfchain i hik
        · have hieq : i + 1 = k := by omega
          have hi' : i < k := by omega
          have h0 : 0 < k := by omega
          simp only [f', dif_pos hi', dif_neg (show ¬ i + 1 < k by omega)]
          have hy_nbp : y ∉ badPrev := fun h => hy_nb (Finset.mem_union_left _ h)
          simp only [badPrev, dif_pos h0, Finset.mem_filter, not_and, not_not] at hy_nbp
          have := hy_nbp hy_av
          have hieq' : i = k - 1 := by omega
          simpa [hieq'] using this
      · intro i hi
        have hlast : k + 1 = m := by omega
        by_cases hik : i.val < k
        · omega
        · simp only [f', dif_neg hik]
          have hy_nbn : y ∉ badNext := fun h => hy_nb (Finset.mem_union_right _ h)
          simp only [badNext, dif_pos hlast, Finset.mem_filter, not_and, not_not] at hy_nbn
          exact hy_nbn hy_av
  obtain ⟨f, hfmem, hf0, hfn, hfinj, hfchain, hflast⟩ := hprefix m (le_refl m)
  let tail : Fin (m + 1) → ℕ := fun i => if h : i.val < m then f ⟨i.val, h⟩ else n
  refine ⟨tail, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i.val < m
    · simp only [tail, dif_pos h]
      exact hfmem ⟨i.val, h⟩
    · simp only [tail, dif_neg h]
      have hieq : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      rw [hieq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact hr_last.symm
  · intro i
    by_cases h : i.val < m
    · simp only [tail, dif_pos h]; exact hf0 _
    · simp only [tail, dif_neg h]; omega
  · simp [tail]
  · intro i j hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [tail, dif_pos hi, dif_pos hj] at hij
      exact Fin.ext (by simpa using congrArg Fin.val (hfinj hij))
    · simp only [tail, dif_pos hi, dif_neg hj] at hij
      exact absurd hij (hfn ⟨i.val, hi⟩)
    · simp only [tail, dif_neg hi, dif_pos hj] at hij
      exact absurd hij.symm (hfn ⟨j.val, hj⟩)
    · exact Fin.ext (by omega)
  · intro i
    have hT : goodT (badPrimes n M) (tail i.castSucc) (tail i.succ) := by
      simp only [tail, Fin.val_castSucc, dif_pos i.isLt]
      by_cases h1 : i.val + 1 < m
      · simp only [Fin.val_succ, dif_pos h1]
        exact hfchain i.val h1
      · simp only [Fin.val_succ, dif_neg h1]
        exact hflast i (by omega)
    have hM1 : tail i.castSucc % M = (g i.castSucc).val % M := by
      simp only [tail, Fin.val_castSucc, dif_pos i.isLt]
      exact (Finset.mem_filter.mp (hfmem i)).2
    have hM2 : tail i.succ % M = (g i.succ).val % M := by
      by_cases h1 : i.val + 1 < m
      · simp only [tail, Fin.val_succ, dif_pos h1]
        exact (Finset.mem_filter.mp (hfmem ⟨i.val + 1, h1⟩)).2
      · simp only [tail, Fin.val_succ, dif_neg h1]
        have : i.succ = Fin.last m := Fin.ext (by simp; omega)
        rw [this]
        exact hr_last.symm
    have hsucc_eq : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Fin.val_castSucc, Fin.val_succ]
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega : i.val + 1 < m + 1)]
    have hgM : Nat.Coprime ((g i.castSucc).val ^ 2 + (g i.succ).val) M := by
      have hg := hgedge i.castSucc
      rw [hsucc_eq] at hg
      exact coprime_M_of_path_m hm hmn hM hMdvd hmod hg
    have htM : Nat.Coprime (tail i.castSucc ^ 2 + tail i.succ) M :=
      coprime_M_of_modEq hM1.symm hM2.symm hgM
    exact goodEdge_of_M_T (by omega) htM hT

lemma exists_matching {n M q c1 c2 : ℕ} (hM : 0 < M)
    (hroom : 3 * budget n M + 6 < q)
    (A B : Finset ℕ) (hAsub : A ⊆ classSet n M c1) (hBsub : B ⊆ classSet n M c2)
    (hAcard : A.card = q) (hBcard : B.card = q) :
    ∃ e : ℕ → ℕ, Set.InjOn e (A : Set ℕ) ∧
      (∀ x ∈ A, e x ∈ B ∧ goodT (badPrimes n M) x (e x)) := by
  let D := budget n M
  let t : {a // a ∈ A} → Finset ℕ := fun a => B.filter (fun b => goodT (badPrimes n M) a.val b)
  have hhall : ∀ s : Finset {a // a ∈ A}, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · by_cases hsmall : s.card ≤ q - D
      · obtain ⟨a, ha⟩ := hs
        have hsub : t a ⊆ s.biUnion t := Finset.subset_biUnion_of_mem t ha
        have hta : q - D ≤ (t a).card := by
          have hbad := card_bad_out_le hM B hBsub (x := a.val)
          have hpart := Finset.card_filter_add_card_filter_not
            (s := B) (p := fun b => goodT (badPrimes n M) a.val b)
          have hBcard' : (t a).card + (B.filter (fun b => ¬ goodT (badPrimes n M) a.val b)).card = q := by
            simpa [t, hBcard] using hpart
          omega
        exact le_trans hsmall (le_trans hta (Finset.card_le_card hsub))
      · have hBsubU : B ⊆ s.biUnion t := by
          intro b hb
          by_contra hnb
          have hbad_sub : s.image Subtype.val ⊆
              A.filter (fun a => ¬ goodT (badPrimes n M) a b) := by
            intro a ha
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            refine Finset.mem_filter.mpr ⟨x.property, ?_⟩
            intro hgood
            exact hnb (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hb, hgood⟩⟩)
          have hbad := card_bad_in_le hM A hAsub (y := b)
          have hcard_img : (s.image Subtype.val).card = s.card :=
            Finset.card_image_of_injective s Subtype.val_injective
          have hle := Finset.card_le_card hbad_sub
          omega
        calc s.card
            ≤ Fintype.card {a // a ∈ A} := Finset.card_le_univ s
          _ = A.card := Fintype.card_coe A
          _ = q := hAcard
          _ = B.card := hBcard.symm
          _ ≤ (s.biUnion t).card := Finset.card_le_card hBsubU
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let e : ℕ → ℕ := fun x => if hx : x ∈ A then f ⟨x, hx⟩ else 0
  refine ⟨e, ?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only [e] at hxy
    rw [dif_pos (Finset.mem_coe.mp hx), dif_pos (Finset.mem_coe.mp hy)] at hxy
    have := hfinj hxy
    exact congrArg Subtype.val this
  · intro x hx
    simp only [e, dif_pos hx]
    have hm := Finset.mem_filter.mp (hfmem ⟨x, hx⟩)
    exact hm

lemma fin_expand {L : ℕ} (hL : 0 < L) (A : Finset (Fin L)) (hA : A.Nonempty) :
    ∀ m : ℕ, 1 ≤ m →
      min L (A.card + m - 1) ≤
        ((Finset.Icc 1 m).biUnion (fun r => A.image (fun i : Fin L => i + ⟨r % L, Nat.mod_lt _ hL⟩))).card := by
  let shift : ℕ → Fin L → Fin L := fun r i => i + ⟨r % L, Nat.mod_lt _ hL⟩
  have hshift_add : ∀ (r1 r2 : ℕ) (i : Fin L), shift r2 (shift r1 i) = shift (r1 + r2) i := by
    intro r1 r2 i
    apply Fin.ext
    change ((i.val + r1 % L) % L + r2 % L) % L = (i.val + (r1 + r2) % L) % L
    change (i.val + r1 % L) % L + r2 % L ≡ i.val + (r1 + r2) % L [MOD L]
    calc (i.val + r1 % L) % L + r2 % L
        ≡ (i.val + r1 % L) + r2 % L [MOD L] := Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
      _ ≡ i.val + r1 + r2 [MOD L] := by
          rw [Nat.add_assoc, Nat.add_assoc]
          exact Nat.ModEq.add_left _ (Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _))
      _ ≡ i.val + (r1 + r2) % L [MOD L] := by
          rw [Nat.add_assoc]
          exact Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have hset : (Finset.Icc 1 1).biUnion (fun r => A.image (shift r)) = A.image (shift 1) := by
      simp
    change min L (A.card + 1 - 1) ≤ ((Finset.Icc 1 1).biUnion (fun r => A.image (shift r))).card
    rw [hset]
    have hcard : (A.image (shift 1)).card = A.card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      exact add_right_cancel hxy
    rw [hcard]
    omega
  | succ m hm ih =>
    let Sm := (Finset.Icc 1 m).biUnion (fun r => A.image (shift r))
    let Sm1 := (Finset.Icc 1 (m + 1)).biUnion (fun r => A.image (shift r))
    have hsub1 : Sm ⊆ Sm1 := by
      intro x hx
      obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_biUnion.mpr ⟨r, ?_, hxr⟩
      have := Finset.mem_Icc.mp hr
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have hsub2 : Sm.image (shift 1) ⊆ Sm1 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨r, hr, hyr⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyr
      refine Finset.mem_biUnion.mpr ⟨r + 1, ?_, ?_⟩
      · have := Finset.mem_Icc.mp hr
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact Finset.mem_image.mpr ⟨i, hi, (hshift_add r 1 i).symm⟩
    change min L (A.card + (m + 1) - 1) ≤ Sm1.card
    by_cases hfull : Sm.card = L
    · have hle : L ≤ Sm1.card := le_trans (le_of_eq hfull.symm) (Finset.card_le_card hsub1)
      omega
    · have hSm_lt : Sm.card < L := by
        have : Sm.card ≤ L := by simpa [Fintype.card_fin] using Finset.card_le_univ Sm
        omega
      have hSm_ne : Sm.Nonempty := by
        obtain ⟨a, ha⟩ := hA
        exact ⟨shift 1 a, Finset.mem_biUnion.mpr
          ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩⟩
      have hgrow : ∃ x ∈ Sm.image (shift 1), x ∉ Sm := by
        by_contra hno
        push Not at hno
        obtain ⟨a, ha⟩ := hSm_ne
        have hall : ∀ k : ℕ, shift k a ∈ Sm := by
          intro k
          induction k with
          | zero =>
            have h0 : shift 0 a = a := by
              apply Fin.ext
              simp only [shift, Fin.val_add, Nat.zero_mod, add_zero, Nat.mod_eq_of_lt a.isLt]
            rw [h0]
            exact ha
          | succ k ihk =>
            have hstep := hno (shift 1 (shift k a)) (Finset.mem_image.mpr ⟨shift k a, ihk, rfl⟩)
            rwa [hshift_add k 1 a] at hstep
        have huniv : Sm = Finset.univ := by
          ext x
          refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
          let k : ℕ := (x.val + L - a.val) % L
          have hk : shift k a = x := by
            apply Fin.ext
            simp only [shift, Fin.val_add, k, Nat.mod_mod]
            have h1 : a.val + (x.val + L - a.val) = x.val + L := by have := a.isLt; omega
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
          rw [← hk]
          exact hall k
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hSm_lt
        omega
      obtain ⟨x, hximg, hxnot⟩ := hgrow
      have hins : insert x Sm ⊆ Sm1 := Finset.insert_subset (hsub2 hximg) hsub1
      have hinc : Sm.card + 1 ≤ Sm1.card := by
        rw [← Finset.card_insert_of_notMem hxnot]
        exact Finset.card_le_card hins
      have hih : min L (A.card + m - 1) ≤ Sm.card := ih
      omega

def isPathList {q : ℕ} (E : Fin q → Fin q → Prop) (l : List (Fin q)) : Prop :=
  l.Nodup ∧ 1 ≤ l.length ∧
    ∀ (i : ℕ) (h : i + 1 < l.length), E (l[i]'(by omega)) (l[i + 1]'h)

def isCycleList {q : ℕ} (E : Fin q → Fin q → Prop) (c : List (Fin q)) : Prop :=
  c.Nodup ∧ 2 ≤ c.length ∧
    ∀ i : Fin c.length,
      E (c.get i) (c.get ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by have := i.isLt; omega)⟩)

lemma exists_max_nat_prop (P : ℕ → Prop) (B : ℕ) (h0 : ∃ n, P n) (hB : ∀ n, P n → n ≤ B) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  classical
  let S := (Finset.range (B + 1)).filter P
  have hne : S.Nonempty := by
    obtain ⟨n, hn⟩ := h0
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB n hn)), hn⟩⟩
  refine ⟨S.max' hne, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, ?_⟩
  intro n hn
  exact Finset.le_max' S n (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB n hn)), hn⟩)

lemma nodup_length_le_fin {q : ℕ} (l : List (Fin q)) (hn : l.Nodup) : l.length ≤ q := by
  calc l.length
      = l.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = q := Fintype.card_fin q

lemma exists_long_cycle {q dOut : ℕ} (hq : 2 ≤ q) (hd : dOut + 2 ≤ q)
    (E : Fin q → Fin q → Prop) [DecidableRel E]
    (_hloopless : ∀ v, ¬ E v v)
    (hout : ∀ v, q - dOut ≤ (Finset.univ.filter (E v)).card) :
    ∃ c : List (Fin q), isCycleList E c ∧ q - dOut ≤ c.length := by
  let P : ℕ → Prop := fun len => ∃ l : List (Fin q), isPathList E l ∧ l.length = len
  have hP1 : P 1 := ⟨[⟨0, by omega⟩], ⟨by simp, by simp, fun _ h => by simp at h⟩, rfl⟩
  have hPB : ∀ len, P len → len ≤ q := by
    rintro len ⟨l, hl, rfl⟩
    exact nodup_length_le_fin l hl.1
  obtain ⟨maxL, ⟨l, hl, hllen⟩, hmax⟩ := exists_max_nat_prop P q ⟨1, hP1⟩ hPB
  let v := l[l.length - 1]'(by have := hl.2.1; omega)
  let outV := Finset.univ.filter (E v)
  have hout_in : ∀ w ∈ outV, w ∈ l := by
    intro w hw
    by_contra hnw
    have hev : E v w := (Finset.mem_filter.mp hw).2
    let l' := l ++ [w]
    have hl' : isPathList E l' := by
      refine ⟨?_, by simp [l'], ?_⟩
      · exact List.nodup_append.mpr ⟨hl.1, List.nodup_singleton w, fun x hx y hy => by
          rw [List.mem_singleton.mp hy]
          intro heq
          exact hnw (heq ▸ hx)⟩
      · intro i hi
        have hlen' : l'.length = l.length + 1 := by simp [l']
        by_cases hlt : i + 1 < l.length
        · have h1 : l'[i]'(by omega) = l[i]'(by omega) := List.getElem_append_left (by omega)
          have h2 : l'[i + 1]'hi = l[i + 1]'hlt := List.getElem_append_left hlt
          rw [h1, h2]
          exact hl.2.2 i hlt
        · have hieq : i = l.length - 1 := by omega
          have h1 : l'[i]'(by omega) = v := by
            simp only [l', v, List.getElem_append_left (by omega : i < l.length)]
            congr 1
          have h2 : l'[i + 1]'hi = w := by
            simp [l', show i + 1 = l.length by omega]
          rw [h1, h2]
          exact hev
    have hle := hmax l'.length ⟨l', hl', rfl⟩
    simp [l', hllen] at hle
  classical
  let hitSet : Finset (Fin l.length) := Finset.univ.filter (fun i => E v (l.get i))
  have hhit_ne : hitSet.Nonempty := by
    have hcard : 1 ≤ outV.card := by have := hout v; change q - dOut ≤ outV.card at this; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outV.card)
    have hwm := hout_in w hw
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hwm
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hi]
    exact (Finset.mem_filter.mp hw).2
  let k : Fin l.length := hitSet.min' hhit_ne
  have hk_edge : E v (l.get k) := (Finset.mem_filter.mp (Finset.min'_mem hitSet hhit_ne)).2
  have hk_min : ∀ j : Fin l.length, E v (l.get j) → k.val ≤ j.val := by
    intro j hj
    exact Finset.min'_le hitSet j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  let c : List (Fin q) := l.drop k.val
  have hc_len : c.length = l.length - k.val := List.length_drop
  have hout_sub : outV ⊆ c.toFinset := by
    intro w hw
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hout_in w hw)
    have hjk : k.val ≤ j.val := hk_min j (by rw [hj]; exact (Finset.mem_filter.mp hw).2)
    refine List.mem_toFinset.mpr ?_
    have hmem : c.get ⟨j.val - k.val, by omega⟩ = w := by
      simp only [List.get_eq_getElem, c, List.getElem_drop]
      have heq : k.val + (j.val - k.val) = j.val := by omega
      simpa [heq, List.get_eq_getElem] using hj
    exact List.mem_iff_get.mpr ⟨⟨j.val - k.val, by omega⟩, hmem⟩
  have hclen_ge : q - dOut ≤ c.length := by
    calc q - dOut
        ≤ outV.card := hout v
      _ ≤ c.toFinset.card := Finset.card_le_card hout_sub
      _ ≤ c.length := List.toFinset_card_le c
  refine ⟨c, ⟨hl.1.drop, by omega, ?_⟩, hclen_ge⟩
  intro i
  by_cases hlast : i.val + 1 < c.length
  · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt hlast
    simp only [List.get_eq_getElem, hmod, c, List.getElem_drop]
    have hlt : k.val + i.val + 1 < l.length := by omega
    simpa [Nat.add_assoc] using hl.2.2 (k.val + i.val) hlt
  · have hmod : (i.val + 1) % c.length = 0 := by
      have : i.val + 1 = c.length := by omega
      rw [this, Nat.mod_self]
    simp only [List.get_eq_getElem, hmod, c, List.getElem_drop]
    have h1 : k.val + i.val = l.length - 1 := by omega
    simpa [h1, v, List.get_eq_getElem] using hk_edge

lemma hamilton_cycle_of_deg {q dOut dIn : ℕ} (hq : 2 ≤ q)
    (h1 : 2 * dOut < q) (h2 : dOut + dIn ≤ q)
    (E : Fin q → Fin q → Prop) [DecidableRel E]
    (hloopless : ∀ v, ¬ E v v)
    (hout : ∀ v, q - dOut ≤ (Finset.univ.filter (E v)).card)
    (hin : ∀ v, q - dIn ≤ (Finset.univ.filter (fun u => E u v)).card) :
    ∃ c : List (Fin q), isCycleList E c ∧ c.length = q := by
  classical
  let PC : ℕ → Prop := fun len => ∃ c : List (Fin q), isCycleList E c ∧ c.length = len
  obtain ⟨c0, hc0, hc0len⟩ := exists_long_cycle hq (by omega) E hloopless hout
  have hPCB : ∀ len, PC len → len ≤ q := by
    rintro len ⟨c, hc, rfl⟩
    exact nodup_length_le_fin c hc.1
  obtain ⟨L, ⟨c, hc, hclen⟩, hmaxC⟩ := exists_max_nat_prop PC q ⟨c0.length, c0, hc0, rfl⟩ hPCB
  have hL_ge : q - dOut ≤ L := le_trans hc0len (hmaxC c0.length ⟨c0, hc0, rfl⟩)
  have hL_le : L ≤ q := nodup_length_le_fin c hc.1 |> fun h => hclen ▸ h
  by_cases hfull : L = q
  · exact ⟨c, hc, hclen.trans hfull⟩
  · exfalso
    have hL_lt : L < q := by omega
    let U : Finset (Fin q) := Finset.univ \ c.toFinset
    have hU_card : U.card = q - L := by
      have hc_card : c.toFinset.card = L := by rw [List.toFinset_card_of_nodup hc.1, hclen]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc_card]
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    let PP : ℕ → Prop := fun len =>
      ∃ p : List (Fin q), isPathList E p ∧ (∀ x ∈ p, x ∈ U) ∧ p.length = len
    have hPP1 : PP 1 := by
      obtain ⟨u, hu⟩ := hU_ne
      exact ⟨[u], ⟨by simp, by simp, fun _ h => by simp at h⟩, by simpa using hu, rfl⟩
    have hPPB : ∀ len, PP len → len ≤ q - L := by
      rintro len ⟨p, hp, hpU, rfl⟩
      calc p.length
          = p.toFinset.card := (List.toFinset_card_of_nodup hp.1).symm
        _ ≤ U.card := Finset.card_le_card (fun x hx => hpU x (List.mem_toFinset.mp hx))
        _ = q - L := hU_card
    obtain ⟨m, ⟨p, hp, hpU, hplen⟩, hmaxP⟩ := exists_max_nat_prop PP (q - L) ⟨1, hPP1⟩ hPPB
    have hm_ge : 1 ≤ m := by rw [← hplen]; exact hp.2.1
    have hm_le : m ≤ q - L := hPPB m ⟨p, hp, hpU, hplen⟩
    have hm_lt_L : m < L := by omega
    let s : Fin q := p[0]'(by omega)
    let e : Fin q := p[p.length - 1]'(by omega)
    have hin_sub : Finset.univ.filter (fun u => E u s) ⊆
        c.toFinset.filter (fun u => E u s) ∪ p.toFinset.erase s := by
      intro u hu
      have heu : E u s := (Finset.mem_filter.mp hu).2
      by_cases huc : u ∈ c.toFinset
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huc, heu⟩)
      · have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huc⟩
        by_cases hup : u ∈ p.toFinset
        · have hne : u ≠ s := fun heq => hloopless s (heq ▸ heu)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hup⟩)
        · exfalso
          have hnu : u ∉ p := fun hm => hup (List.mem_toFinset.mpr hm)
          let p' := u :: p
          have hp' : isPathList E p' := by
            refine ⟨List.nodup_cons.mpr ⟨hnu, hp.1⟩, by simp [p'], ?_⟩
            intro i hi
            cases i with
            | zero => simpa [p', s] using heu
            | succ i =>
              have hlt : i + 1 < p.length := by simp [p'] at hi; exact hi
              simpa [p'] using hp.2.2 i hlt
          have hle := hmaxP p'.length ⟨p', hp', fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact huU
            · exact hpU x hx', rfl⟩
          simp [p', hplen] at hle
    have hout_sub : Finset.univ.filter (E e) ⊆
        c.toFinset.filter (fun u => E e u) ∪ p.toFinset.erase e := by
      intro u hu
      have heu : E e u := (Finset.mem_filter.mp hu).2
      by_cases huc : u ∈ c.toFinset
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huc, heu⟩)
      · have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huc⟩
        by_cases hup : u ∈ p.toFinset
        · have hne : u ≠ e := fun heq => hloopless e (heq ▸ heu)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hup⟩)
        · exfalso
          have hnu : u ∉ p := fun hm => hup (List.mem_toFinset.mpr hm)
          let p' := p ++ [u]
          have hp' : isPathList E p' := by
            refine ⟨List.nodup_append.mpr ⟨hp.1, List.nodup_singleton u, fun x hx y hy => by
              rw [List.mem_singleton.mp hy]
              intro heq
              exact hnu (heq ▸ hx)⟩, by simp [p'], ?_⟩
            intro i hi
            have hlen' : p'.length = p.length + 1 := by simp [p']
            by_cases hlt : i + 1 < p.length
            · have h1 : p'[i]'(by omega) = p[i]'(by omega) := List.getElem_append_left (by omega)
              have h2 : p'[i + 1]'hi = p[i + 1]'hlt := List.getElem_append_left hlt
              rw [h1, h2]
              exact hp.2.2 i hlt
            · have hieq : i = p.length - 1 := by omega
              have h1 : p'[i]'(by omega) = e := by
                simp only [p', e, List.getElem_append_left (by omega : i < p.length)]
                congr 1
              have h2 : p'[i + 1]'hi = u := by
                simp [p', show i + 1 = p.length by omega]
              rw [h1, h2]
              exact heu
          have hle := hmaxP p'.length ⟨p', hp', fun x hx => by
            rcases List.mem_append.mp hx with hx' | hx'
            · exact hpU x hx'
            · rw [List.mem_singleton.mp hx']; exact huU, rfl⟩
          simp [p', hplen] at hle
    have hps_card : (p.toFinset.erase s).card = m - 1 := by
      have hsm : s ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      have hp_card : p.toFinset.card = m := by rw [List.toFinset_card_of_nodup hp.1, hplen]
      have := Finset.card_erase_add_one hsm
      omega
    have hpe_card : (p.toFinset.erase e).card = m - 1 := by
      have hem : e ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      have hp_card : p.toFinset.card = m := by rw [List.toFinset_card_of_nodup hp.1, hplen]
      have := Finset.card_erase_add_one hem
      omega
    have hA_card : q + 1 ≤ (c.toFinset.filter (fun u => E u s)).card + dIn + m := by
      have hu := Finset.card_le_card hin_sub
      have hun := Finset.card_union_le (c.toFinset.filter (fun u => E u s)) (p.toFinset.erase s)
      have hi := hin s
      omega
    have hB_card : q + 1 ≤ (c.toFinset.filter (fun u => E e u)).card + dOut + m := by
      have hu := Finset.card_le_card hout_sub
      have hun := Finset.card_union_le (c.toFinset.filter (fun u => E e u)) (p.toFinset.erase e)
      have ho := hout e
      omega
    have : NeZero L := ⟨by omega⟩
    let cfn : Fin L → Fin q := fun i => c.get ⟨i.val, by omega⟩
    have hcfn_inj : Function.Injective cfn := by
      intro i j hij
      have := (List.nodup_iff_injective_get.mp hc.1) hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let AI : Finset (Fin L) := Finset.univ.filter (fun i => E (cfn i) s)
    let BI : Finset (Fin L) := Finset.univ.filter (fun i => E e (cfn i))
    have hAI_eq : AI.card = (c.toFinset.filter (fun u => E u s)).card := by
      apply Finset.card_bij (fun i _ => cfn i)
      · intro i hi
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
        exact (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij; exact hcfn_inj hij
      · intro u hu
        obtain ⟨huc, hue⟩ := Finset.mem_filter.mp hu
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp huc)
        refine ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩, rfl⟩
    have hBI_eq : BI.card = (c.toFinset.filter (fun u => E e u)).card := by
      apply Finset.card_bij (fun i _ => cfn i)
      · intro i hi
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
        exact (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij; exact hcfn_inj hij
      · intro u hu
        obtain ⟨huc, hue⟩ := Finset.mem_filter.mp hu
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp huc)
        refine ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩, rfl⟩
    have hAI_ne : AI.Nonempty := Finset.card_pos.mp (by omega)
    have hBI_ne : BI.Nonempty := Finset.card_pos.mp (by omega)
    let shift : ℕ → Fin L → Fin L := fun r i => i + ⟨r % L, Nat.mod_lt _ (by omega)⟩
    let Sm := (Finset.Icc 1 m).biUnion (fun r => AI.image (shift r))
    have hdisj : Disjoint Sm BI := by
      rw [Finset.disjoint_left]
      intro j hjS hjB
      obtain ⟨r, hr, hjr⟩ := Finset.mem_biUnion.mp hjS
      obtain ⟨i, hiA, hji⟩ := Finset.mem_image.mp hjr
      have ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
      have hrL : r < L := by omega
      have hEs : E (cfn i) s := (Finset.mem_filter.mp hiA).2
      have hEe : E e (cfn (shift r i)) := by
        have := (Finset.mem_filter.mp hjB).2
        rwa [← hji] at this
      let segLen := L - r + 1
      let seg : List (Fin q) := (List.finRange segLen).map (fun t => cfn (shift r i + ⟨t.val, by omega⟩))
      let c' : List (Fin q) := seg ++ p
      have hseg_len : seg.length = segLen := by simp [seg]
      have hseg_nodup : seg.Nodup := by
        apply List.Nodup.map _ (List.nodup_finRange segLen)
        intro t1 t2 ht
        have := hcfn_inj ht
        have hteq : (⟨t1.val, by omega⟩ : Fin L) = ⟨t2.val, by omega⟩ := add_left_cancel this
        exact Fin.ext (by simpa using congrArg Fin.val hteq)
      have hc'_nodup : c'.Nodup := by
        refine List.nodup_append.mpr ⟨hseg_nodup, hp.1, ?_⟩
        intro x hx y hy hxy
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        have hxc : cfn (shift r i + ⟨t.val, by omega⟩) ∈ c.toFinset :=
          List.mem_toFinset.mpr (List.get_mem _ _)
        have hxu : cfn (shift r i + ⟨t.val, by omega⟩) ∈ U := hxy ▸ hpU y hy
        exact (Finset.mem_sdiff.mp hxu).2 hxc
      have hc'_len : c'.length = segLen + m := by simp [c', hseg_len, hplen]
      have hc'_cyc : isCycleList E c' := by
        refine ⟨hc'_nodup, by omega, ?_⟩
        intro idx
        simp only [List.get_eq_getElem]
        by_cases h1 : idx.val + 1 < segLen
        · have hidx_s : idx.val < seg.length := by omega
          have hidx1_s : idx.val + 1 < seg.length := by omega
          have hmod : (idx.val + 1) % c'.length = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, c', List.getElem_append_left hidx_s, List.getElem_append_left hidx1_s,
            seg, List.getElem_map, List.getElem_finRange]
          let a : Fin L := shift r i + ⟨idx.val, by omega⟩
          have ha_lt : a.val < c.length := by rw [hclen]; exact a.isLt
          have ha1_val : (shift r i + ⟨idx.val + 1, by omega⟩ : Fin L).val = (a.val + 1) % c.length := by
            simp only [Fin.val_add, a, hclen]
            change (shift r i).val + (idx.val + 1) ≡ ((shift r i).val + idx.val) % L + 1 [MOD L]
            rw [← Nat.add_assoc]
            exact Nat.ModEq.add_right 1 (Nat.mod_modEq _ _).symm
          have hedge := hc.2.2 ⟨a.val, ha_lt⟩
          simp only [List.get_eq_getElem] at hedge
          simp only [cfn, List.get_eq_getElem, Fin.val_cast]
          simpa only [a, ha1_val] using hedge
        · by_cases h2 : idx.val + 1 = segLen
          · have hidx_s : idx.val < seg.length := by omega
            have hmod : (idx.val + 1) % c'.length = segLen := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hmod, c', List.getElem_append_left hidx_s,
              List.getElem_append_right (show seg.length ≤ segLen by omega),
              seg, List.getElem_map, List.getElem_finRange]
            have hlast_idx : shift r i + ⟨idx.val, by omega⟩ = i := by
              apply Fin.ext
              simp only [shift, Fin.val_add, Nat.mod_eq_of_lt hrL]
              have heq : r + idx.val = L := by omega
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            have hp0 : p[segLen - seg.length]'(by omega) = s := by
              simp [s, hseg_len]
            simp only [Fin.val_cast]
            rw [hlast_idx]
            simpa [hseg_len] using hEs
          · by_cases h3 : idx.val + 1 < c'.length
            · have hidx_p : seg.length ≤ idx.val := by omega
              have hidx1_p : seg.length ≤ idx.val + 1 := by omega
              have hmod : (idx.val + 1) % c'.length = idx.val + 1 := Nat.mod_eq_of_lt h3
              simp only [hmod, c', List.getElem_append_right hidx_p,
                List.getElem_append_right hidx1_p]
              have hsub : idx.val + 1 - seg.length = (idx.val - seg.length) + 1 := by omega
              simpa [hsub] using hp.2.2 (idx.val - seg.length) (by omega)
            · have hidx_p : seg.length ≤ idx.val := by omega
              have hmod : (idx.val + 1) % c'.length = 0 := by
                have : idx.val + 1 = c'.length := by omega
                rw [this, Nat.mod_self]
              simp only [hmod, c', List.getElem_append_right hidx_p,
                List.getElem_append_left (show 0 < seg.length by omega),
                seg, List.getElem_map, List.getElem_finRange]
              have hpe : p[idx.val - seg.length]'(by omega) = e := by
                simp only [e]
                congr 1
                omega
              have hzero : shift r i + ⟨(Fin.cast (by omega) ⟨0, by omega⟩ : Fin segLen).val, by omega⟩ = shift r i := by
                apply Fin.ext
                simp
              rw [hpe]
              simpa [Fin.val_cast] using hEe
      have hle := hmaxC c'.length ⟨c', hc'_cyc, rfl⟩
      omega
    have hSm_sum : Sm.card + BI.card ≤ L := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa [Fintype.card_fin] using Finset.card_le_univ (Sm ∪ BI)
    have hSm_lt : Sm.card < L := by
      have : 1 ≤ BI.card := Finset.card_pos.mpr hBI_ne
      omega
    have hexp := fin_expand (by omega : 0 < L) AI hAI_ne m hm_ge
    change min L (AI.card + m - 1) ≤ Sm.card at hexp
    have hAI_le : AI.card + m - 1 ≤ Sm.card := by omega
    omega

lemma lift_path {n m M : ℕ}
    (helig : 1 ≤ m ∧ m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 11)
    (hmn : m < n) (hM : 0 < M) (_hMsf : Squarefree M)
    (hMdvd : M ∣ (n - 1) * (n + 1)) (hmod : m % M = n % M) (_hm4 : m < 4 * M)
    (hroom : 3 * budget n M + 6 < (n - m) / M)
    (g : Equiv.Perm (Fin (m + 1))) (hg0 : g 0 = 0) (hgm : g (Fin.last m) = Fin.last m)
    (hgedge : ∀ i : Fin (m + 1), goodEdge m (g i).val (g (i + 1)).val) :
    ∃ f : Equiv.Perm (Fin (n + 1)),
      f 0 = 0 ∧ f (Fin.last n) = Fin.last n ∧ ∀ i : Fin (n + 1),
      goodEdge n (f i).val (f (i + 1)).val := by
  have hm : 1 ≤ m := helig.1
  have hn2 : 2 ≤ n := by omega
  let q := (n - m) / M
  have hn_eq : n = m + q * M := by
    have hdiv : (n - m) % M = 0 := by
      have hm_eq := Nat.div_add_mod m M
      have hn_eq' := Nat.div_add_mod n M
      rw [hmod] at hm_eq
      have : n - m = M * (n / M - m / M) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [this, Nat.mul_mod_right]
    have hqM := Nat.div_add_mod (n - m) M
    rw [hdiv, add_zero] at hqM
    change n = m + (n - m) / M * M
    rw [mul_comm]
    omega
  obtain ⟨tail, htmem, ht0, htn, htinj, htedge⟩ :=
    exists_tail hm hmn hM hMdvd hmod hn_eq hroom g hg0 hgm hgedge
  let tailImg : Finset ℕ := Finset.univ.image tail
  let rem : ℕ → Finset ℕ := fun c => classSet n M c \ tailImg
  have hrem_sub : ∀ c, rem c ⊆ classSet n M c := fun _ => Finset.sdiff_subset
  have hrem_card : ∀ c < M, (rem c).card = q := by
    intro c hc
    let idxC : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => (g i).val % M = c)
    have h1 : idxC.card = (tailImg ∩ classSet n M c).card := by
      apply Finset.card_bij (fun i _ => tail i)
      · intro i hi
        have hmod_i : (g i).val % M = c := (Finset.mem_filter.mp hi).2
        refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
        simpa [hmod_i] using htmem i
      · intro i _ j _ hij; exact htinj hij
      · intro x hx
        obtain ⟨hxt, hxc⟩ := Finset.mem_inter.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxt
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have htm : tail i % M = (g i).val % M := (Finset.mem_filter.mp (htmem i)).2
        have hcm : tail i % M = c := (Finset.mem_filter.mp hxc).2
        exact htm.symm.trans hcm
    have h2 : idxC.card = (classSet m M c).card := by
      apply Finset.card_bij (fun i _ => (g i).val)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (g i).isLt, (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ hij; exact g.injective (Fin.ext hij)
      · intro x hx
        obtain ⟨hxr, hxm⟩ := Finset.mem_filter.mp hx
        refine ⟨g.symm ⟨x, Finset.mem_range.mp hxr⟩, ?_, by simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxm⟩
    have htc : (tailImg ∩ classSet n M c).card = (classSet m M c).card := h1.symm.trans h2
    have hsub_inter : tailImg ∩ classSet n M c ⊆ classSet n M c := Finset.inter_subset_right
    have hsdiff_eq : rem c = classSet n M c \ (tailImg ∩ classSet n M c) := by
      ext x
      simp [rem]
    have hcc := classSet_card_eq hM hc hn_eq
    have := Finset.card_sdiff_add_card_eq_card hsub_inter
    rw [hsdiff_eq]
    omega
  have h0_mem : 0 ∈ rem 0 := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.zero_mod M⟩, ?_⟩
    intro h0t
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0t
    exact ht0 i hi
  obtain ⟨s, hs_co, hs_good⟩ := exists_good_shift hM
  let cls : ℕ → ℕ := fun k => (k * s) % M
  have hcls_lt : ∀ k, cls k < M := fun k => Nat.mod_lt _ hM
  have hcls_0 : cls 0 = 0 := by simp [cls]
  have hcls_inj : ∀ k1 k2, k1 < M → k2 < M → cls k1 = cls k2 → k1 = k2 := by
    intro k1 k2 h1 h2 heq
    have hmod_mul : k1 * s ≡ k2 * s [MOD M] := heq
    have hmod_k : k1 ≡ k2 [MOD M] := Nat.ModEq.cancel_right_of_coprime hs_co.symm hmod_mul
    change k1 % M = k2 % M at hmod_k
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_k
  have hstep_goodM : ∀ k u v, u % M = cls k → v % M = cls (k + 1) →
      Nat.Coprime (u ^ 2 + v) M := by
    intro k u v hu hv
    have hbase := hs_good (k * s)
    apply coprime_M_of_modEq (x1 := k * s) (y1 := (k + 1) * s)
    · exact hu.symm
    · exact hv.symm
    · rw [coprime_iff_primeFactors hM]
      intro p hp hpd
      have hpr := (coprime_iff_primeFactors hM).mp hbase p hp
      have hks : (k * s) ^ 2 + k * s + s = (k * s) ^ 2 + (k + 1) * s := by ring
      exact hpr (hks.symm ▸ hpd)
  let e0 : Fin q ≃ rem 0 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card 0 hM])).symm
  let base : Fin q → ℕ := fun i =>
    let j0 := e0.symm ⟨0, h0_mem⟩
    (e0 (Equiv.swap (⟨0, by omega⟩ : Fin q) j0 i)).val
  have hbase_0 : base ⟨0, by omega⟩ = 0 := by simp [base]
  have hbase_mem : ∀ i, base i ∈ rem (cls 0) := by
    intro i; simp [base, hcls_0]
  have hbase_inj : Function.Injective base := by
    intro i j hij
    have := e0.injective (Subtype.ext hij)
    exact (Equiv.swap (⟨0, by omega⟩ : Fin q) (e0.symm ⟨0, h0_mem⟩)).injective this
  have hchains : ∀ k : ℕ, k < M →
      ∃ ch : ∀ j : ℕ, j ≤ k → Fin q → ℕ,
        (∀ i, ch 0 (Nat.zero_le k) i = base i) ∧
        (∀ j (hj : j ≤ k) i, ch j hj i ∈ rem (cls j)) ∧
        (∀ j (hj : j ≤ k), Function.Injective (ch j hj)) ∧
        (∀ j (hj : j + 1 ≤ k) i, goodEdge n (ch j (by omega) i) (ch (j + 1) hj i)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ _ => base, fun _ => rfl, ?_, fun _ _ => hbase_inj, fun _ hj => by omega⟩
      intro j hj i
      have : j = 0 := by omega
      subst this
      exact hbase_mem i
    | succ k ih =>
      obtain ⟨ch, hch0, hchmem, hchinj, hchedge⟩ := ih (by omega)
      obtain ⟨e, heinj, hegood⟩ := exists_matching hM hroom (rem (cls k)) (rem (cls (k + 1)))
        (hrem_sub _) (hrem_sub _) (hrem_card _ (hcls_lt k)) (hrem_card _ (hcls_lt (k + 1)))
      let ch' : ∀ j : ℕ, j ≤ k + 1 → Fin q → ℕ :=
        fun j hj i => if h : j ≤ k then ch j h i else e (ch k (le_refl k) i)
      refine ⟨ch', ?_, ?_, ?_, ?_⟩
      · intro i; simp [ch', hch0]
      · intro j hj i
        by_cases h : j ≤ k
        · simp only [ch', dif_pos h]; exact hchmem j h i
        · simp only [ch', dif_neg h]
          have : j = k + 1 := by omega
          subst this
          exact (hegood _ (hchmem k (le_refl k) i)).1
      · intro j hj i1 i2 h12
        by_cases h : j ≤ k
        · simp only [ch', dif_pos h] at h12; exact hchinj j h h12
        · simp only [ch', dif_neg h] at h12
          have := heinj (hchmem k (le_refl k) i1) (hchmem k (le_refl k) i2) h12
          exact hchinj k (le_refl k) this
      · intro j hj i
        by_cases h : j + 1 ≤ k
        · have hj' : j ≤ k := by omega
          simp only [ch', dif_pos hj', dif_pos h]
          exact hchedge j h i
        · have hjeq : j = k := by omega
          subst j
          simp only [ch', dif_pos (le_refl k), dif_neg (show ¬ k + 1 ≤ k by omega)]
          have hmem1 := hchmem k (le_refl k) i
          have hpair := hegood _ hmem1
          have hmod1 : ch k (le_refl k) i % M = cls k := (Finset.mem_filter.mp (hrem_sub _ hmem1)).2
          have hmod2 : e (ch k (le_refl k) i) % M = cls (k + 1) := (Finset.mem_filter.mp (hrem_sub _ hpair.1)).2
          exact goodEdge_of_M_T hn2 (hstep_goodM k _ _ hmod1 hmod2) hpair.2
  obtain ⟨ch, hch0, hchmem, hchinj, hchedge⟩ := hchains (M - 1) (by omega)
  let t : ℕ := tail 0
  have ht_mem : t ∈ classSet n M 0 := by
    have := htmem 0
    simpa [t, hg0] using this
  have ht_not_rem : t ∉ rem 0 := by
    intro h
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  let src : Fin q → ℕ := fun i => ch (M - 1) (le_refl _) i
  let tgt : Fin q → ℕ := fun i => if i = ⟨0, by omega⟩ then t else ch 0 (Nat.zero_le _) i
  have hsrc_mem : ∀ i, src i ∈ classSet n M (cls (M - 1)) := fun i => hrem_sub _ (hchmem _ _ i)
  have htgt_mem : ∀ i, tgt i ∈ classSet n M 0 := by
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · simp [tgt, hi, ht_mem]
    · simp only [tgt, if_neg hi]
      simpa [hcls_0] using hrem_sub _ (hchmem 0 _ i)
  have hsrc_inj : Function.Injective src := hchinj (M - 1) (le_refl _)
  have htgt_inj : Function.Injective tgt := by
    intro i j hij
    by_cases hi : i = ⟨0, by omega⟩ <;> by_cases hj : j = ⟨0, by omega⟩
    · exact hi.trans hj.symm
    · simp only [tgt, if_pos hi, if_neg hj] at hij
      have hj0 : ch 0 (Nat.zero_le _) j ∈ rem 0 := by
        have := hchmem 0 (Nat.zero_le _) j
        rwa [hcls_0] at this
      exact absurd (hij ▸ hj0) ht_not_rem
    · simp only [tgt, if_neg hi, if_pos hj] at hij
      have hi0 : ch 0 (Nat.zero_le _) i ∈ rem 0 := by
        have := hchmem 0 (Nat.zero_le _) i
        rwa [hcls_0] at this
      exact absurd (hij.symm ▸ hi0) ht_not_rem
    · simp only [tgt, if_neg hi, if_neg hj] at hij
      exact hchinj 0 _ hij
  let E : Fin q → Fin q → Prop := fun i j => i ≠ j ∧ goodT (badPrimes n M) (src i) (tgt j)
  have hout_deg : ∀ i : Fin q, q - (budget n M + 1) ≤ (Finset.univ.filter (E i)).card := by
    intro i
    let tgtSet := Finset.univ.image tgt
    have hsub : tgtSet ⊆ classSet n M 0 := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact htgt_mem j
    have hbad : (Finset.univ.filter (fun j => ¬ E i j)).card ≤ budget n M + 1 := by
      have hcov : Finset.univ.filter (fun j => ¬ E i j) ⊆
          {i} ∪ Finset.univ.filter (fun j => ¬ goodT (badPrimes n M) (src i) (tgt j)) := by
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        by_cases hij : i = j
        · exact Finset.mem_union_left _ (by simp [hij])
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hg => hne ⟨hij, hg⟩⟩)
      have hcard_t : (Finset.univ.filter (fun j => ¬ goodT (badPrimes n M) (src i) (tgt j))).card ≤
          (tgtSet.filter (fun y => ¬ goodT (badPrimes n M) (src i) y)).card := by
        apply Finset.card_le_card_of_injOn tgt
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hj).2⟩
        · intro x _ y _ hxy; exact htgt_inj hxy
      calc (Finset.univ.filter (fun j => ¬ E i j)).card
          ≤ ({i} ∪ Finset.univ.filter (fun j => ¬ goodT (badPrimes n M) (src i) (tgt j))).card :=
            Finset.card_le_card hcov
        _ ≤ ({i} : Finset (Fin q)).card +
            (Finset.univ.filter (fun j => ¬ goodT (badPrimes n M) (src i) (tgt j))).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + budget n M := by simp [le_trans hcard_t (card_bad_out_le hM tgtSet hsub)]
        _ = budget n M + 1 := by omega
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := E i)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have hin_deg : ∀ j : Fin q, q - (2 * budget n M + 1) ≤ (Finset.univ.filter (fun i => E i j)).card := by
    intro j
    let srcSet := Finset.univ.image src
    have hsub : srcSet ⊆ classSet n M (cls (M - 1)) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hsrc_mem i
    have hbad : (Finset.univ.filter (fun i => ¬ E i j)).card ≤ 2 * budget n M + 1 := by
      have hcov : Finset.univ.filter (fun i => ¬ E i j) ⊆
          {j} ∪ Finset.univ.filter (fun i => ¬ goodT (badPrimes n M) (src i) (tgt j)) := by
        intro i hi
        have hne := (Finset.mem_filter.mp hi).2
        by_cases hij : i = j
        · exact Finset.mem_union_left _ (by simp [hij])
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hg => hne ⟨hij, hg⟩⟩)
      have hcard_s : (Finset.univ.filter (fun i => ¬ goodT (badPrimes n M) (src i) (tgt j))).card ≤
          (srcSet.filter (fun x => ¬ goodT (badPrimes n M) x (tgt j))).card := by
        apply Finset.card_le_card_of_injOn src
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hi).2⟩
        · intro x _ y _ hxy; exact hsrc_inj hxy
      calc (Finset.univ.filter (fun i => ¬ E i j)).card
          ≤ ({j} ∪ Finset.univ.filter (fun i => ¬ goodT (badPrimes n M) (src i) (tgt j))).card :=
            Finset.card_le_card hcov
        _ ≤ ({j} : Finset (Fin q)).card +
            (Finset.univ.filter (fun i => ¬ goodT (badPrimes n M) (src i) (tgt j))).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 2 * budget n M := by simp [le_trans hcard_s (card_bad_in_le hM srcSet hsub)]
        _ = 2 * budget n M + 1 := by omega
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := fun i => E i j)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  obtain ⟨cyc, hcyc, hcyclen⟩ := hamilton_cycle_of_deg (by omega) (by omega) (by omega)
    E (fun v h => h.1 rfl) hout_deg hin_deg
  have hcyc_univ : cyc.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hcyc.1, hcyclen, Fintype.card_fin]
  have h0_in_cyc : (⟨0, by omega⟩ : Fin q) ∈ cyc :=
    List.mem_toFinset.mp (hcyc_univ ▸ Finset.mem_univ _)
  obtain ⟨i0, hi0⟩ := List.mem_iff_get.mp h0_in_cyc
  let σ : Fin q → Fin q := fun i => cyc[(i0.val + i.val) % cyc.length]'(Nat.mod_lt _ (by omega))
  have hσ_0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    simp only [σ, add_zero, Nat.mod_eq_of_lt i0.isLt]
    simpa [List.get_eq_getElem] using hi0
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    have hm_eq := (List.nodup_iff_injective_get.mp hcyc.1)
      (a₁ := ⟨(i0.val + i.val) % cyc.length, Nat.mod_lt _ (by omega)⟩)
      (a₂ := ⟨(i0.val + j.val) % cyc.length, Nat.mod_lt _ (by omega)⟩)
      (by simpa [σ, List.get_eq_getElem] using hij)
    have hmod_eq : (i0.val + i.val) % q = (i0.val + j.val) % q := by
      simpa [hcyclen] using congrArg Fin.val hm_eq
    have hi_eq : i.val = j.val := by
      have h1 : i0.val + i.val ≡ i0.val + j.val [MOD q] := hmod_eq
      have h2 : i.val ≡ j.val [MOD q] := Nat.ModEq.add_left_cancel' i0.val h1
      change i.val % q = j.val % q at h2
      rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    exact Fin.ext hi_eq
  have hσ_edge : ∀ i : Fin q, goodEdge n (src (σ i)) (tgt (σ ⟨(i.val + 1) % q, Nat.mod_lt _ (by omega)⟩)) := by
    intro i
    let idx : Fin cyc.length := ⟨(i0.val + i.val) % cyc.length, Nat.mod_lt _ (by omega)⟩
    have hE := hcyc.2.2 idx
    have hnext : (idx.val + 1) % cyc.length = (i0.val + (i.val + 1) % q) % cyc.length := by
      simp only [idx, hcyclen]
      change (i0.val + i.val) % q + 1 ≡ i0.val + (i.val + 1) % q [MOD q]
      calc (i0.val + i.val) % q + 1
          ≡ i0.val + i.val + 1 [MOD q] := Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
        _ = i0.val + (i.val + 1) := Nat.add_assoc _ _ _
        _ ≡ i0.val + (i.val + 1) % q [MOD q] := Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
    have hT : goodT (badPrimes n M) (src (σ i)) (tgt (σ ⟨(i.val + 1) % q, Nat.mod_lt _ (by omega)⟩)) := by
      have h2 := hE.2
      simp only [List.get_eq_getElem] at h2
      simpa [σ, idx, hnext] using h2
    have hM1 : src (σ i) % M = cls (M - 1) := (Finset.mem_filter.mp (hsrc_mem _)).2
    have hM2 : tgt (σ ⟨(i.val + 1) % q, Nat.mod_lt _ (by omega)⟩) % M = cls ((M - 1) + 1) := by
      have h0 : cls ((M - 1) + 1) = 0 := by
        simp only [cls, Nat.sub_add_cancel hM, Nat.mul_mod_right]
      rw [h0]
      exact (Finset.mem_filter.mp (htgt_mem _)).2
    exact goodEdge_of_M_T hn2 (hstep_goodM (M - 1) _ _ hM1 hM2) hT
  have hqM_pos : 0 < q * M := Nat.mul_pos (by omega) hM
  let valFn : Fin (n + 1) → ℕ := fun p =>
    if h : p.val < q * M then
      ch (p.val % M) (by have := Nat.mod_lt p.val hM; omega) (σ ⟨p.val / M, (Nat.div_lt_iff_lt_mul hM).mpr h⟩)
    else
      tail ⟨p.val - q * M, by omega⟩
  have hval_le : ∀ p : Fin (n + 1), valFn p < n + 1 := by
    intro p
    by_cases h : p.val < q * M
    · simp only [valFn, dif_pos h]
      have hm := hrem_sub (cls (p.val % M))
        (hchmem (p.val % M) (by have := Nat.mod_lt p.val hM; omega)
          (σ ⟨p.val / M, (Nat.div_lt_iff_lt_mul hM).mpr h⟩))
      exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    · simp only [valFn, dif_neg h]
      exact Finset.mem_range.mp (Finset.mem_filter.mp (htmem _)).1
  let fFun : Fin (n + 1) → Fin (n + 1) := fun p => ⟨valFn p, hval_le p⟩
  have hf_inj : Function.Injective fFun := by
    intro p1 p2 h12
    have hv : valFn p1 = valFn p2 := congrArg Fin.val h12
    by_cases h1 : p1.val < q * M <;> by_cases h2 : p2.val < q * M
    · simp only [valFn, dif_pos h1, dif_pos h2] at hv
      have hr1 : p1.val % M ≤ M - 1 := by have := Nat.mod_lt p1.val hM; omega
      have hr2 : p2.val % M ≤ M - 1 := by have := Nat.mod_lt p2.val hM; omega
      have hm1 := (Finset.mem_filter.mp (hrem_sub (cls (p1.val % M))
        (hchmem (p1.val % M) hr1 (σ ⟨p1.val / M, (Nat.div_lt_iff_lt_mul hM).mpr h1⟩)))).2
      have hm2 := (Finset.mem_filter.mp (hrem_sub (cls (p2.val % M))
        (hchmem (p2.val % M) hr2 (σ ⟨p2.val / M, (Nat.div_lt_iff_lt_mul hM).mpr h2⟩)))).2
      have hrem_eq : p1.val % M = p2.val % M :=
        hcls_inj _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) (hm1.symm.trans (hv ▸ hm2))
      have hch_eq : ch (p1.val % M) hr1
          (σ ⟨p1.val / M, (Nat.div_lt_iff_lt_mul hM).mpr h1⟩) =
          ch (p1.val % M) hr1
          (σ ⟨p2.val / M, (Nat.div_lt_iff_lt_mul hM).mpr h2⟩) := by
        simpa [hrem_eq] using hv
      have hdiv_eq : p1.val / M = p2.val / M :=
        congrArg Fin.val (hσ_inj (hchinj (p1.val % M) hr1 hch_eq))
      apply Fin.ext
      have e1 := Nat.div_add_mod p1.val M
      have e2 := Nat.div_add_mod p2.val M
      rw [hdiv_eq, hrem_eq] at e1
      omega
    · simp only [valFn, dif_pos h1, dif_neg h2] at hv
      have hr1 : p1.val % M ≤ M - 1 := by have := Nat.mod_lt p1.val hM; omega
      have hnr := (Finset.mem_sdiff.mp
        (hchmem (p1.val % M) hr1 (σ ⟨p1.val / M, (Nat.div_lt_iff_lt_mul hM).mpr h1⟩))).2
      exact absurd (hv ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hnr
    · simp only [valFn, dif_neg h1, dif_pos h2] at hv
      have hr2 : p2.val % M ≤ M - 1 := by have := Nat.mod_lt p2.val hM; omega
      have hnr := (Finset.mem_sdiff.mp
        (hchmem (p2.val % M) hr2 (σ ⟨p2.val / M, (Nat.div_lt_iff_lt_mul hM).mpr h2⟩))).2
      exact absurd (hv.symm ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hnr
    · simp only [valFn, dif_neg h1, dif_neg h2] at hv
      have hfeq := congrArg Fin.val (htinj hv)
      dsimp at hfeq
      exact Fin.ext (by omega)
  let f : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective fFun (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨f, ?_, ?_, ?_⟩
  · apply Fin.ext
    change valFn 0 = 0
    simp only [valFn, Fin.val_zero, dif_pos hqM_pos, Nat.zero_mod, Nat.zero_div]
    rw [hσ_0, hch0, hbase_0]
  · apply Fin.ext
    change valFn (Fin.last n) = n
    simp only [valFn, Fin.val_last, dif_neg (show ¬ n < q * M by omega)]
    have heq : (⟨n - q * M, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
    rw [heq, htn]
  · intro p
    change goodEdge n (valFn p) (valFn (p + 1))
    by_cases h1 : p.val + 1 < q * M
    · have hp_lt : p.val < q * M := by omega
      have hsucc : (p + 1).val = p.val + 1 := by
        simp only [Fin.val_add, Fin.val_one']
        rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_eq_of_lt (by omega : p.val + 1 < n + 1)]
      simp only [valFn, dif_pos hp_lt, hsucc, dif_pos h1]
      by_cases hrm : p.val % M + 1 < M
      · have hmod1 : (p.val + 1) % M = p.val % M + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hrm]
        have hdiv1 : (p.val + 1) / M = p.val / M := by
          have ed := Nat.div_add_mod p.val M
          have : p.val + 1 = M * (p.val / M) + (p.val % M + 1) := by omega
          rw [this, Nat.mul_add_div hM, Nat.div_eq_of_lt hrm, add_zero]
        simpa [hmod1, hdiv1] using hchedge (p.val % M) (by omega)
          (σ ⟨p.val / M, (Nat.div_lt_iff_lt_mul hM).mpr hp_lt⟩)
      · have hrm_eq : p.val % M = M - 1 := by have := Nat.mod_lt p.val hM; omega
        have hmod1 : (p.val + 1) % M = 0 := by
          have ed := Nat.div_add_mod p.val M
          have : p.val + 1 = M * (p.val / M + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.mul_mod_right]
        have hdiv1 : (p.val + 1) / M = p.val / M + 1 := by
          have ed := Nat.div_add_mod p.val M
          have : p.val + 1 = M * (p.val / M + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.mul_div_right _ hM]
        have hi_lt : p.val / M + 1 < q := by
          rw [← hdiv1]
          exact (Nat.div_lt_iff_lt_mul hM).mpr h1
        have hσ_ne0 : σ ⟨p.val / M + 1, hi_lt⟩ ≠ ⟨0, by omega⟩ := by
          intro heq
          have hveq : p.val / M + 1 = 0 := congrArg Fin.val (hσ_inj (heq.trans hσ_0.symm))
          exact Nat.succ_ne_zero _ hveq
        have hce := hσ_edge ⟨p.val / M, (Nat.div_lt_iff_lt_mul hM).mpr hp_lt⟩
        have hfin_eq : (⟨(p.val / M + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨p.val / M + 1, hi_lt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi_lt)
        rw [hfin_eq] at hce
        simp only [src, tgt, if_neg hσ_ne0] at hce
        simpa [hrm_eq, hmod1, hdiv1] using hce
    · by_cases h2 : p.val + 1 = q * M
      · have hp_lt : p.val < q * M := by omega
        have hsucc : (p + 1).val = q * M := by
          simp only [Fin.val_add, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1), h2, Nat.mod_eq_of_lt (by omega : q * M < n + 1)]
        simp only [valFn, dif_pos hp_lt, hsucc, dif_neg (show ¬ q * M < q * M by omega)]
        have hrm_eq : p.val % M = M - 1 := by
          have ed := Nat.div_add_mod p.val M
          have : q * M = M * (p.val / M) + (p.val % M + 1) := by omega
          have hlt := Nat.mod_lt p.val hM
          have hd : M ∣ p.val % M + 1 := by
            refine ⟨q - p.val / M, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            have : M * q = q * M := mul_comm M q
            omega
          have hle := Nat.le_of_dvd (by omega) hd
          omega
        have hdiv_eq : p.val / M = q - 1 := by
          have ed := Nat.div_add_mod p.val M
          have hmul : q * M = (p.val / M + 1) * M := by
            rw [add_mul, one_mul, mul_comm (p.val / M) M]
            omega
          have := Nat.eq_of_mul_eq_mul_right hM hmul
          omega
        have hce := hσ_edge ⟨p.val / M, (Nat.div_lt_iff_lt_mul hM).mpr hp_lt⟩
        have hwrap : (p.val / M + 1) % q = 0 := by rw [hdiv_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [src, tgt, hwrap, hσ_0, if_pos rfl] at hce
        have h0_sub : (⟨q * M - q * M, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
        rw [h0_sub]
        simpa [hrm_eq, t] using hce
      · by_cases h3 : p.val < n
        · have hp_ge : ¬ p.val < q * M := by omega
          have hsucc : (p + 1).val = p.val + 1 := by
            simp only [Fin.val_add, Fin.val_one']
            rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_eq_of_lt (by omega : p.val + 1 < n + 1)]
          simp only [valFn, dif_neg hp_ge, hsucc, dif_neg (show ¬ p.val + 1 < q * M by omega)]
          let j : Fin m := ⟨p.val - q * M, by omega⟩
          have heq1 : (⟨p.val - q * M, by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
          have heq2 : (⟨p.val + 1 - q * M, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp [j]; omega)
          rw [heq1, heq2]
          exact htedge j
        · have hp_eq : p.val = n := by omega
          have hp_last : p = Fin.last n := Fin.ext hp_eq
          rw [hp_last]
          have hadd : Fin.last n + 1 = 0 := by
            apply Fin.ext
            simp only [Fin.val_add, Fin.val_last, Fin.val_one', Fin.val_zero]
            rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_self]
          rw [hadd]
          simp only [valFn, Fin.val_last, dif_neg (show ¬ n < q * M by omega),
            Fin.val_zero, dif_pos hqM_pos, Nat.zero_mod, Nat.zero_div]
          have heq : (⟨n - q * M, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
          rw [heq, htn, hσ_0, hch0, hbase_0]
          exact good_closing_edge hn2

end SunLift

theorem OMA.solution : OMA.R_oeis_a229130_R2.H4 := by
  intro n m M hlift hpath
  obtain ⟨helig, hmn, hM, hMsf, hMdvd, hmod, hm4, hroom⟩ := hlift
  obtain ⟨g, hg0, hgm, hgedge⟩ := hpath
  exact SunLift.lift_path helig hmn hM hMsf hMdvd hmod hm4 hroom g hg0 hgm hgedge
