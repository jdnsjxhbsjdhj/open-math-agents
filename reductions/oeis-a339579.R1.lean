import OMAStatements.S_oeis_a339579
import Mathlib

/-!
For any k prime steps from n, every prime p ≤ k+1 with primitive
root 2 divides n, provided p < n−1. We also obtain a bound on the
first composite and show that the full product through a(n) divides n
for n ≥ 4. In particular a(n) cannot be large at small starts.

The two remaining questions distinguish a chain length attained only
at bounded starts from a recurrent length with no further extension.
The earlier desk analysis of @wzwzwz9394 (note 2493142) also studies
recurrence of exact values via doubling.
-/

namespace OMA.R_oeis_a339579_R1

open OMA.S_oeis_a339579 Finset
open scoped Classical

/-- For a primitive root, the first p−1 powers exhaust the nonzero residues. -/
private theorem full {p : ℕ} (hp : p.Prime) (hb : 2 < p)
    (hd : orderOf (2 : ZMod p) = p-1) :
    (range (p-1)).image (fun i => 2^i % p) = Icc 1 (p-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hu : (↑((2:ℕ)^i) : ZMod p) ≠ 0 := by
      push_cast
      exact pow_ne_zero _ hn
    have hx := mt (ZMod.natCast_eq_zero_iff _ _).mpr hu
    have hpos := mt (Nat.dvd_iff_mod_eq_zero).mpr hx
    have hlt := Nat.mod_lt (2^i) hp.pos
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [card_image_of_injOn,card_range,Nat.card_Icc]
    · omega
    intro i hi j hj hij
    have hz := (ZMod.natCast_eq_natCast_iff (2^i) (2^j) p).mpr hij
    push_cast at hz
    apply pow_injOn_Iio_orderOf (x:=(2 : ZMod p)) _ _ hz
    · simpa only [Set.mem_Iio,hd] using mem_range.mp hi
    · simpa only [Set.mem_Iio,hd] using mem_range.mp hj

private theorem residue_hit {p n : ℕ} (hp : p.Prime) (hb : 2 < p)
    (hd : orderOf (2 : ZMod p) = p-1) (hn : ¬ p ∣ n) :
    ∃ i < p-1, (n : ZMod p)*2^i = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn' := mt (ZMod.natCast_eq_zero_iff n p).mp hn
  let v : ZMod p := (n : ZMod p)⁻¹
  have hv : v ≠ 0 := inv_ne_zero hn'
  have hv' : v.val ≠ 0 := by
    intro he
    apply hv
    rw [← ZMod.natCast_zmod_val v,he,Nat.cast_zero]
  have hm : v.val ∈ Icc 1 (p-1) := mem_Icc.mpr ⟨by omega,by have := v.val_lt; omega⟩
  rw [← full hp hb hd] at hm
  obtain ⟨i,hi,hu⟩ := mem_image.mp hm
  have hz : (2 : ZMod p)^i = v := by
    have hval : (↑(2^i : ℕ) : ZMod p).val = v.val := by rw [ZMod.val_natCast]; exact hu
    have hc := congrArg (fun t : ℕ => (t : ZMod p)) hval
    simpa using hc
  refine ⟨i,mem_range.mp hi,?_⟩
  rw [hz]
  exact mul_inv_cancel₀ hn'

private theorem factor {p n i : ℕ} (h : (n : ZMod p)*2^i = 1) :
    p ∣ n*2^i-1 := by
  have he : (↑(n*2^i : ℕ) : ZMod p) = ↑(1:ℕ) := by simpa using h
  exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp he).symm.dvd'

/-- The order p−1 guarantees a multiple of p within the first p−1 terms,
and the size condition makes the multiple strictly greater than p. -/
theorem obstruction {p n k : ℕ} (hp : p.Prime) (hb : 2 < p)
    (hd : orderOf (2 : ZMod p) = p-1) (hk : p ≤ k+1) (hn : p < n-1)
    (h : ∀ i < k, (n*2^i-1).Prime) : p ∣ n := by
  by_contra hf
  obtain ⟨i,hi,he⟩ := residue_hit hp hb hd hf
  have hx := (Nat.dvd_prime_two_le (h i (by omega)) hp.two_le).mp (factor he)
  have hh : n ≤ n*2^i := Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem product_obstruction {n k : ℕ} (hn : k+1 < n-1)
    (h : ∀ i < k, (n*2^i-1).Prime) :
    (∏ p ∈ (Icc 3 (k+1)).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p-1), p) ∣ n := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact Nat.prime_iff.mp (mem_filter.mp hp).2.1
  intro p hp
  obtain ⟨hl,hu,hd⟩ := mem_filter.mp hp
  rw [mem_Icc] at hl
  exact obstruction hu hl.1 hd hl.2 (hl.2.trans_lt hn) h

/-- For n ≥ 4, a composite appears by step n−2. When n−1 is
prime, Fermat's theorem makes n−1 divide the term at this step. -/
theorem first_failure {n : ℕ} (hn : 4 ≤ n) :
    a n ≤ n-2 ∧ ¬ (n*2^(a n)-1).Prime := by
  let S := {i : ℕ | 1 < n*2^i-1 ∧ ¬(n*2^i-1).Prime}
  have hw : ∃ i ≤ n-2, i ∈ S := by
    by_cases h : (n-1).Prime
    · let p := n-1
      have hp : p.Prime := h
      let _ : Fact p.Prime := ⟨hp⟩
      have hb : 2 < p := by unfold p; omega
      have hx : (2 : ZMod p) ≠ 0 := by
        simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
          (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hb)
      have hh : (n : ZMod p) = 1 := by
        rw [show n = p+1 by unfold p; omega]
        simp
      have hd : p ∣ n*2^(p-1)-1 :=
        factor (by rw [hh,ZMod.pow_card_sub_one_eq_one hx,one_mul])
      have hu : n*2 ≤ n*2^(p-1) := Nat.mul_le_mul_left n
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ p-1))
      have he : p = n-1 := rfl
      refine ⟨p-1,by omega,⟨by omega,?_⟩⟩
      intro hq
      have := (Nat.dvd_prime_two_le hq hp.two_le).mp hd
      omega
    · exact ⟨0,Nat.zero_le _,by simpa [S] using (show 1 < n-1 ∧ ¬ (n-1).Prime from ⟨by omega,h⟩)⟩
  obtain ⟨i,hi,hu⟩ := hw
  change sInf S ≤ n-2 ∧ ¬ (n*2^(sInf S)-1).Prime
  exact ⟨(Nat.sInf_le hu).trans hi,(Nat.sInf_mem (show S.Nonempty from ⟨i,hu⟩)).2⟩

theorem chain_iff {n k : ℕ} (hn : 4 ≤ n) :
    k ≤ a n ↔ ∀ i < k, (n*2^i-1).Prime := by
  constructor
  · intro hk i hi
    by_contra h
    have hu : n ≤ n*2^i := Nat.le_mul_of_pos_right _ (by positivity)
    have hh : a n ≤ i := Nat.sInf_le
      (s:={j : ℕ | 1 < n*2^j-1 ∧ ¬ (n*2^j-1).Prime}) ⟨by omega,h⟩
    omega
  · intro h
    by_contra! hlt
    exact (first_failure hn).2 (h _ hlt)

/-- A finite certificate giving a growth restriction even at an exact
first failure. No hypothesis about the density of primitive roots. -/
theorem size_constraint {n : ℕ} (hn : 4 ≤ n) :
    (∏ p ∈ (Icc 3 (a n)).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p-1), p) ∣ n := by
  have ha := (first_failure hn).1
  apply Finset.prod_primes_dvd
  · intro p hp
    exact Nat.prime_iff.mp (mem_filter.mp hp).2.1
  intro p hp
  obtain ⟨hl,hu,hd⟩ := mem_filter.mp hp
  rw [mem_Icc] at hl
  exact obstruction (k:=a n) hu hl.1 hd (by omega) (by omega) ((chain_iff hn).mp le_rfl)

/-- Recurrence problem. Can a chain length occur from some start ≥4
but only at bounded starts? -/
def H1 : Prop :=
  ∀ k : ℕ, (∃ n ≥ 4, ∀ i < k, (n*2^i-1).Prime) →
    ∀ B : ℕ, ∃ n > B, ∀ i < k, (n*2^i-1).Prime

/-- Extension problem. If the k prime forms occur arbitrarily far out
on their forced progression, can one additionally make the next form prime? -/
def H2 : Prop :=
  ∀ k : ℕ, (∀ B : ℕ, ∃ n > B,
    (∏ p ∈ (Icc 3 (k+1)).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p-1), p) ∣ n ∧
    ∀ i < k, (n*2^i-1).Prime) →
    ∃ n ≥ 4, (∀ i < k, (n*2^i-1).Prime) ∧ (n*2^k-1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339579.main := by
  intro h₁ h₂ B
  have build (k : ℕ) : ∃ n ≥ 4, ∀ i < k, (n*2^i-1).Prime := by
    induction k with
    | zero => exact ⟨4,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      have h := h₁ k ih
      have hh := h₂ k (fun b => by
        obtain ⟨n,hn,hu⟩ := h (b+k+3)
        exact ⟨n,by omega,product_obstruction (by omega) hu,hu⟩)
      obtain ⟨n,hn,hu,hv⟩ := hh
      refine ⟨n,hn,fun i hi => ?_⟩
      rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)) with hlt | rfl
      · exact hu i hlt
      · exact hv
  obtain ⟨n,hn,hu⟩ := build (B+1)
  exact ⟨n,by omega,(chain_iff hn).mpr hu⟩

/-- The two conditions together are also necessary. The first three
indices are handled without having to classify the initial 0 and 1. -/
theorem converse (h : ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ B < a n) : H1 ∧ H2 := by
  have recur (k B : ℕ) : ∃ n > B, 4 ≤ n ∧ ∀ i < k, (n*2^i-1).Prime := by
    obtain ⟨n,hn,ha⟩ := h (B+k+a 1+a 2+a 3)
    have h4 : 4 ≤ n := by
      by_contra! hlt
      have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl|rfl|rfl <;> omega
    have hu := (first_failure h4).1
    exact ⟨n,by omega,h4,(chain_iff h4).mp (by omega)⟩
  constructor
  · intro k _ B
    obtain ⟨n,hn,_,hp⟩ := recur k B
    exact ⟨n,hn,hp⟩
  · intro k _
    obtain ⟨n,_,hn,hp⟩ := recur (k+1) 0
    exact ⟨n,hn,fun i hi => hp i (by omega),hp k (by omega)⟩

end OMA.R_oeis_a339579_R1
