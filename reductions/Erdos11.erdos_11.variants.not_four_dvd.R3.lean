import FormalConjectures.ErdosProblems.«11»

-- Reduction Erdos11.erdos_11.variants.not_four_dvd.R3 of Erdős Problem 11 — not four dvd
-- Credit: @Ethant35

/-!
# A square-divisor criterion for Erdős 11

Author: Ethan

Label each failed positive exponent by a prime whose square divides the remainder.
Reserve its first occurrence and charge each recurrence to a Mersenne number.
The product of the reserved primes is squarefree and its square divides an lcm.
Finally, the odd case with a positive exponent also covers twice an odd number.
-/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R3

open Finset
open scoped Nat

/-- A bound on the total number of repeated labels. It concerns only the
square divisors of fixed Mersenne numbers, independently of the target n. -/
def H1 : Prop :=
  ∀ L : ℕ, 5 * (∑ d ∈ Ico 1 L,
    ((2 ^ d - 1 : ℕ).primeFactors.filter fun p => p ^ 2 ∣ 2 ^ d - 1).card) ≤ 2 * (L - 1)

/-- A bound on the squarefree part that can be squared inside a single lcm.
The factorial loss permits much larger square factors as the window grows. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n →
    let L := Nat.log 2 (n - 1)
    let r := L - 2 * (L - 1) / 5
    ∀ D : ℕ, Squarefree D → D ^ 2 ∣ (Icc 1 L).lcm (fun i => n - 2 ^ i) →
      D < 2 ^ r * r !

lemma odd_product (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    2 ^ S.card * S.card ! ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha : a ∉ S := fun h => lt_irrefl _ (hmax a h)
    obtain ⟨hap, ha2⟩ := hs a (mem_insert_self _ _)
    have hs' : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp => hs p (mem_insert_of_mem hp)
    have hcount : S.card ≤ a / 2 - 1 := by
      have hsub : Set.MapsTo (fun p : ℕ => p / 2) (S : Set ℕ) (Ico 1 (a / 2) : Finset ℕ) := by
        intro p hp
        have hp2 := (hs' p hp).1.two_le
        have hop := Nat.odd_iff.1 ((hs' p hp).1.odd_of_ne_two (hs' p hp).2)
        have hoa := Nat.odd_iff.1 (hap.odd_of_ne_two ha2)
        have hpa := hmax p hp
        change p / 2 ∈ Ico 1 (a / 2)
        rw [mem_Ico]
        constructor <;> omega
      have hi : Set.InjOn (fun p : ℕ => p / 2) (S : Set ℕ) := by
        intro p hp q hq he
        have hp' := Nat.odd_iff.1 ((hs' p hp).1.odd_of_ne_two (hs' p hp).2)
        have hq' := Nat.odd_iff.1 ((hs' q hq).1.odd_of_ne_two (hs' q hq).2)
        dsimp at he
        omega
      simpa [Nat.card_Ico] using card_le_card_of_injOn _ hsub hi
    have ha' : 2 * (S.card + 1) ≤ a := by have := hap.two_le; omega
    rw [card_insert_of_notMem ha, prod_insert ha, pow_succ, Nat.factorial_succ]
    calc
      _ = 2 * (S.card + 1) * (2 ^ S.card * S.card !) := by ring
      _ ≤ _ := Nat.mul_le_mul ha' (ih hs')

lemma square_product {z : ℕ} (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hd : ∀ p ∈ S, p ^ 2 ∣ z) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ^ 2 ∣ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpr := hs p (mem_insert_self _ _)
    have hcp : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.2
      intro q hq
      exact (Nat.coprime_primes hpr (hs q (mem_insert_of_mem hq))).2
        (fun he => hp (he ▸ hq))
    obtain ⟨hi, hz⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
      (fun q hq => hd q (mem_insert_of_mem hq))
    rw [prod_insert hp, Nat.squarefree_mul_iff, mul_pow]
    exact ⟨⟨hcp, hpr.squarefree, hi⟩,
      (hcp.pow 2 2).mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _)) hz⟩

/-- Two occurrences of one obstruction force a square divisor at their gap. -/
lemma repeated {n p i j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hij : i < j)
    (hj : 2 ^ j < n) (hi : p ^ 2 ∣ n - 2 ^ i) (hj' : p ^ 2 ∣ n - 2 ^ j) :
    p ^ 2 ∣ 2 ^ (j - i) - 1 := by
  have hd := Nat.dvd_sub hi hj'
  have hpow : (2 : ℕ) ^ i < 2 ^ j := Nat.pow_lt_pow_right (by decide) hij
  have heq : n - 2 ^ i - (n - 2 ^ j) = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [Nat.mul_sub_left_distrib, ← pow_add, Nat.add_sub_of_le hij.le, mul_one]
    omega
  rw [heq] at hd
  exact ((Nat.coprime_primes hp Nat.prime_two).2 hp2).pow 2 i |>.dvd_of_dvd_mul_left hd

/-- Encode each exponent by the assigned prime and the gap from its first appearance. -/
lemma label_count (hcap : H1) {L n : ℕ} (hpow : 2 ^ L < n)
    (p : ℕ → ℕ) (hp : ∀ i ∈ Icc 1 L, (p i).Prime ∧ p i ≠ 2 ∧ p i ^ 2 ∣ n - 2 ^ i) :
    L - 2 * (L - 1) / 5 ≤ ((Icc 1 L).image p).card := by
  let A := Icc 1 L
  let first (q : ℕ) := sInf {i | i ∈ A ∧ p i = q}
  have hf (i : ℕ) (hi : i ∈ A) : first (p i) ∈ A ∧ p (first (p i)) = p i ∧ first (p i) ≤ i := by
    have hmem : i ∈ {j | j ∈ A ∧ p j = p i} := ⟨hi, rfl⟩
    have hm := Nat.sInf_mem ⟨i, hmem⟩
    exact ⟨hm.1, hm.2, Nat.sInf_le hmem⟩
  let B (d : ℕ) := (2 ^ d - 1 : ℕ).primeFactors.filter fun q => q ^ 2 ∣ 2 ^ d - 1
  let R := (Ico 1 L).biUnion fun d => B d ×ˢ {d}
  let T := (A.image p ×ˢ {(0 : ℕ)}) ∪ R
  let code (i : ℕ) := (p i, i - first (p i))
  have hm : Set.MapsTo code (A : Set ℕ) (T : Set (ℕ × ℕ)) := by
    intro i hi
    obtain ⟨hfi, hpi, hle⟩ := hf i hi
    rcases hle.eq_or_lt with he | hlt
    · apply mem_union.2
      exact Or.inl (mem_product.2 ⟨mem_image_of_mem p hi, mem_singleton.2 (by simp [code, he])⟩)
    · have hd : i - first (p i) ∈ Ico 1 L := by
        have := mem_Icc.1 hfi
        have := mem_Icc.1 (show i ∈ A from hi)
        exact mem_Ico.2 (by omega)
      have hbase := (hp _ hfi).2.2
      rw [hpi] at hbase
      obtain ⟨hpr, hne, hsq⟩ := hp i hi
      have hbig : 2 ^ i < n := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
        (mem_Icc.1 (show i ∈ A from hi)).2) hpow
      have hr := repeated hpr hne hlt hbig hbase hsq
      have hnonzero : 2 ^ (i - first (p i)) - 1 ≠ (0 : ℕ) := by
        have := Nat.one_lt_two_pow (show i - first (p i) ≠ 0 by omega)
        omega
      have hprime : p i ∈ B (i - first (p i)) := mem_filter.2
        ⟨Nat.mem_primeFactors.2 ⟨hpr, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr, hnonzero⟩, hr⟩
      exact mem_union.2 (Or.inr (mem_biUnion.2 ⟨_, hd,
        mem_product.2 ⟨hprime, mem_singleton_self _⟩⟩))
  have hinj : Set.InjOn code (A : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨hij, hgap⟩ := Prod.mk.inj he
    have h₁ := (hf i hi).2.2
    have h₂ := (hf j hj).2.2
    rw [hij] at hgap h₁
    omega
  have hcard : L ≤ (A.image p).card + ∑ d ∈ Ico 1 L, (B d).card := by
    calc
      L = A.card := by simp [A, Nat.card_Icc]
      _ ≤ T.card := card_le_card_of_injOn code hm hinj
      _ ≤ (A.image p ×ˢ {(0 : ℕ)}).card + R.card := card_union_le _ _
      _ ≤ _ := by
        rw [card_product, card_singleton, mul_one]
        apply Nat.add_le_add_left
        exact card_biUnion_le.trans (sum_le_sum fun d _ => by simp)
  have hbudget : 5 * (∑ d ∈ Ico 1 L, (B d).card) ≤ 2 * (L - 1) := hcap L
  change _ ≤ (A.image p).card
  omega

lemma odd_case (hc : H1) (hl : H2) {n : ℕ} (ho : Odd n) (hn : 1 < n) :
    ∃ k i : ℕ, Odd k ∧ Squarefree k ∧ n = k + 2 ^ i := by
  let L := Nat.log 2 (n - 1)
  have hpow : 2 ^ L < n := by
    have := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega)
    unfold L
    omega
  have hlt (i : ℕ) (hi : i ∈ Icc 1 L) : 2 ^ i < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (mem_Icc.1 hi).2) hpow
  have hodd (i : ℕ) (hi : i ∈ Icc 1 L) : Odd (n - 2 ^ i) := by
    have hi' := (mem_Icc.1 hi).1
    have he : Even ((2 : ℕ) ^ i) := even_two.pow_of_ne_zero (by omega)
    have hn' := hlt i hi
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff] at ho ⊢
    omega
  by_contra hbad
  have obs : ∀ i ∈ Icc 1 L, ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n - 2 ^ i := by
    intro i hi
    have hns : ¬ Squarefree (n - 2 ^ i) := fun h =>
      hbad ⟨n - 2 ^ i, i, hodd i hi, h, (Nat.sub_add_cancel (hlt i hi).le).symm⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hd⟩ := hns
    have hne : p ≠ 2 := by
      intro he
      subst p
      have hnot := Nat.prime_two.coprime_iff_not_dvd.1 (Nat.coprime_two_left.2 (hodd i hi))
      exact hnot ((dvd_mul_right 2 2).trans hd)
    exact ⟨p, hp, hne, by rwa [sq]⟩
  choose! p hp using obs
  let S := (Icc 1 L).image p
  let z := (Icc 1 L).lcm (fun i => n - 2 ^ i)
  let r := L - 2 * (L - 1) / 5
  have hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ z := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
    obtain ⟨hi₁, hi₂, hi₃⟩ := hp i hi
    exact ⟨hi₁, hi₂, hi₃.trans (dvd_lcm hi)⟩
  obtain ⟨hsf, hdv⟩ := square_product (z := z) S (fun _ h => (hs _ h).1)
    (fun _ h => (hs _ h).2.2)
  have hsize : r ≤ S.card := label_count hc hpow p hp
  have hh := hl n ho hn _ hsf hdv
  have hlow : 2 ^ r * r ! ≤ ∏ q ∈ S, q := by
    refine le_trans ?_ (odd_product S (fun q h => ⟨(hs q h).1, (hs q h).2.1⟩))
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsize) (Nat.factorial_le hsize)
  exact hh.not_ge hlow

theorem main : H1 → H2 → type_of% @Erdos11.erdos_11.variants.not_four_dvd := by
  intro hc hl n hn hn'
  by_cases hodd : Odd n
  · obtain ⟨k, i, _, hk, h⟩ := odd_case hc hl hodd hn'
    exact ⟨k, i, hk, h⟩
  rw [Nat.odd_iff] at hodd
  by_cases h2 : n = 2
  · exact ⟨1, 0, squarefree_one, by omega⟩
  have hhalf : Odd (n / 2) := Nat.odd_iff.2 (by omega)
  obtain ⟨k, i, hko, hk, h⟩ := odd_case hc hl hhalf (by omega)
  have hsf : Squarefree (2 * k) :=
    Nat.squarefree_mul_iff.2 ⟨Nat.coprime_two_left.2 hko, Nat.prime_two.squarefree, hk⟩
  refine ⟨2 * k, i + 1, hsf, ?_⟩
  rw [pow_succ]
  omega

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R3
