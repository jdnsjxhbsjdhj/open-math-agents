import OMAReductions.R_mse_1838931_R1_H2_R3
import Mathlib

/-!
# Factorial residues via a sieve and a collision bound

In the interval of long offsets and their reflections, sieve the quotient
by the small primes up to z = floor(p^(2/5)). The same sieve acts on the
remainder since m ≥ z. Below p a surviving composite is a semiprime.
Cauchy's inequality converts the second moment on the rough sample into
a lower bound for distinct residues, so a surplus forces a prime.

The implication does not need either exclusion in the assigned step.
The two distribution estimates remain open.

Credit: @winsid96
-/

namespace OMA.R_mse_1838931_R1_H2_R3_H1_R1

open Finset

/-- At the two-fifths power cutoff, more than three times the available
semiprime population survive the sieve on factorial quotients. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 256 < p → p % 4 = 1 →
  ∃ z : ℕ, z^5 ≤ p^2 ∧ p^2 < (z+1)^5 ∧
    let I := (Ico (max 33 z) (p-33)).erase ((p-1)/2)
    let U := (range p).filter fun r => z < r.minFac ∧ (r / r.minFac).Prime
    3 * U.card < (I.filter fun m =>
      1 < m.factorial % p ∧ (m.factorial / p).Coprime z.factorial).card

/-- Among the rough residues, the mean size of the fiber seen
from a sampled index is at most three. Includes diagonal pairs. -/
def H2 : Prop :=
  ∀ p z : ℕ, p.Prime → 256 < p → p % 4 = 1 → z^5 ≤ p^2 → p^2 < (z+1)^5 →
    let I := (Ico (max 33 z) (p-33)).erase ((p-1)/2)
    let S := I.filter fun m => 1 < m.factorial % p ∧ z < (m.factorial % p).minFac
    ((S ×ˢ S).filter fun t => t.1.factorial ≡ t.2.factorial [MOD p]).card ≤ 3 * S.card

-- Reused from @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9eb0e04ce0750e5f1b7a023b92fb8948043ee0af/reductions/Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R2.lean#L54-L75 (via LTS Wiki)
theorem collision_cauchy {X K : Type*} [DecidableEq K] (W : Finset X) (F : X → K) :
    W.card^2 ≤ (W.image F).card*((W ×ˢ W).filter (fun s => F s.1=F s.2)).card := by
  classical
  let G := (W ×ˢ W).filter (fun s => F s.1=F s.2)
  let m := fun k => (W.filter (fun w => F w=k)).card
  have Wsum : W.card=∑ k ∈ W.image F, m k := card_eq_sum_card_image F W
  have Gsum : G.card=∑ k ∈ W.image F, (m k)^2 := by
    have maps : (G:Set (X×X)).MapsTo (fun p => F p.1) (W.image F) := by
      intro p hp
      exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro k _
    have eq : (G.filter (fun p => F p.1=k)) =
        (W.filter (fun w => F w=k)) ×ˢ (W.filter (fun w => F w=k)) := by
      ext ⟨a,b⟩
      simp only [G,mem_product,mem_filter]
      grind
    rw [eq,card_product]; exact (sq _).symm
  change W.card^2 ≤ (W.image F).card*G.card
  rw [Wsum,Gsum]
  exact sq_sum_le_card_mul_sum_sq

-- Reused from @Eloitor.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9eb0e04ce0750e5f1b7a023b92fb8948043ee0af/reductions/OeisA185150.conjecture.R1.H2.R2.lean#L60-L80 (via LTS Wiki)
theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

/-- Transfer the small-prime sieve between the quotient and the residue. -/
theorem quotient_sieve {p z m : ℕ} (hp : p.Prime) (hzm : z ≤ m) (hmp : m < p)
    (hr : 1 < m.factorial % p) :
    (m.factorial / p).Coprime z.factorial ↔ z < (m.factorial % p).minFac := by
  rw [← Nat.coprime_factorial_iff (show m.factorial % p ≠ 1 by omega)]
  apply not_iff_not.mp
  rw [Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
  have transfer (d : ℕ) (hd : d.Prime) (hz : d ∣ z.factorial) :
      d ∣ m.factorial / p ↔ d ∣ m.factorial % p := by
    have hm := hz.trans (Nat.factorial_dvd_factorial hzm)
    have hn : ¬ d ∣ p := by
      intro hdv
      have := (Nat.prime_dvd_prime_iff_eq hd hp).mp hdv
      have := hd.dvd_factorial.mp hm
      omega
    rw [← Nat.mod_add_div m.factorial p] at hm
    constructor
    · intro h
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h p)).mp hm
    · intro h
      exact (hd.dvd_mul.mp ((Nat.dvd_add_right h).mp hm)).resolve_left hn
  constructor
  · rintro ⟨d,hd,hdq,hz⟩
    exact ⟨d,hd,(transfer d hd hz).mp hdq,hz⟩
  · rintro ⟨d,hd,hdr,hz⟩
    exact ⟨d,hd,(transfer d hd hz).mpr hdr,hz⟩

/-- A rough composite below the cube threshold consumes a semiprime. -/
theorem in_pool {p z r : ℕ} (hz : p^2 < (z+1)^5)
    (hl : 1 < r) (hu : r < p) (hr : z < r.minFac) (hc : ¬ r.Prime) :
    r ∈ (range p).filter (fun t => z < t.minFac ∧ (t / t.minFac).Prime) := by
  have hcube : r < r.minFac ^ 3 := by
    by_contra! he
    have hbound := (Nat.pow_le_pow_left (Nat.succ_le_of_lt hr) 3).trans he
    apply (not_le_of_gt hz)
    calc
      (z+1)^5 ≤ (z+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = ((z+1)^3)^2 := by rw [← pow_mul]
      _ ≤ p^2 := Nat.pow_le_pow_left (hbound.trans hu.le) _
  obtain ⟨s,hs,_,he⟩ := semiprime_of_rough_composite hl hc hcube
  refine mem_filter.mpr ⟨mem_range.mpr hu, hr, ?_⟩
  have hdiv : r / r.minFac = s := by
    conv => lhs; lhs; rw [he]
    exact Nat.mul_div_cancel_left s (Nat.minFac_pos r)
  rwa [hdiv]

/-- Quantitative version. If the rough sample has collision factor at most
B, all but B times the semiprime budget must be paid for by prime values. -/
theorem prime_supply (S : Finset ℕ) (f : ℕ → ℕ) {B p z : ℕ}
    (hz : p^2 < (z+1)^5)
    (hs : ∀ m ∈ S, 1 < f m ∧ f m < p ∧ z < (f m).minFac)
    (he : ((S ×ˢ S).filter fun t => f t.1 = f t.2).card ≤ B * S.card) :
    S.card ≤ B * (((range p).filter fun r => z < r.minFac ∧ (r / r.minFac).Prime).card +
      ((S.image f).filter Nat.Prime).card) := by
  let U := (range p).filter fun r => z < r.minFac ∧ (r / r.minFac).Prime
  let P := (S.image f).filter Nat.Prime
  have hsub : S.image f ⊆ U ∪ P := by
    intro r hr
    by_cases h : r.Prime
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hr
    obtain ⟨hl,hu,hz'⟩ := hs m hm
    exact mem_union_left _ (in_pool hz hl hu hz' h)
  have hc := (card_le_card hsub).trans (card_union_le U P)
  by_cases hzero : S.card = 0
  · rw [hzero]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hzero)
  calc
    S.card * S.card = S.card^2 := (sq _).symm
    _ ≤ _ := collision_cauchy S f
    _ ≤ (U.card + P.card) * (B * S.card) := Nat.mul_le_mul hc he
    _ = B * (U.card + P.card) * S.card := by ring

/-- Keep either side of the midpoint. The strict endpoints of the
interval force a valid long offset in both orientations. -/
theorem from_interval {p z m : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)
    (hm : m ∈ (Ico (max 33 z) (p-33)).erase ((p-1)/2))
    (hq : (m.factorial % p).Prime) :
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 32 < k ∧ k < (p-1)/2 ∧
      ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
        (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k+1)) := by
  obtain ⟨hne,hi⟩ := mem_erase.mp hm
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  by_cases h : m < (p-1)/2
  · exact ⟨_, m, hq, Nat.mod_lt _ hp.pos, by omega, h, Or.inl ⟨by omega,
      by simp [Nat.ModEq]⟩⟩
  let k := p-1-m
  have hk : k < p := by dsimp [k]; omega
  have hback : p-1-k = m := by dsimp [k]; omega
  refine ⟨_, k, hq, Nat.mod_lt _ hp.pos, by dsimp [k]; omega, by dsimp [k]; omega,
    Or.inr ?_⟩
  rw [ZMod.natCast_mod, mul_comm]
  simpa only [hback] using OMA.R_mse_1838931_R1_H2_R3.reflection hp k hk

theorem main : H1 → H2 → OMA.R_mse_1838931_R1_H2_R3.H1 := by
  intro supply collisions p hp hbig h4 _ _
  obtain ⟨z,hz0,hz1,hcount⟩ := supply p hp hbig h4
  let I := (Ico (max 33 z) (p-33)).erase ((p-1)/2)
  let f := fun m : ℕ => m.factorial % p
  let S := I.filter fun m => 1 < f m ∧ z < (f m).minFac
  let U := (range p).filter fun r => z < r.minFac ∧ (r / r.minFac).Prime
  have hsub : (I.filter fun m =>
      1 < m.factorial % p ∧ (m.factorial / p).Coprime z.factorial) ⊆ S := by
    intro m hm
    obtain ⟨hi,hr,hq⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_erase.mp hi).2
    exact mem_filter.mpr ⟨hi,hr,(quotient_sieve hp (by omega) (by omega) hr).mp hq⟩
  have hlarge : 3 * U.card < S.card := lt_of_lt_of_le hcount (card_le_card hsub)
  have hval : ∀ m ∈ S, 1 < f m ∧ f m < p ∧ z < (f m).minFac := by
    intro m hm
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hm
    exact ⟨hl,Nat.mod_lt _ hp.pos,hr⟩
  have hpair : ((S ×ˢ S).filter fun t => f t.1 = f t.2).card ≤ 3 * S.card :=
    collisions p z hp hbig h4 hz0 hz1
  have hbound := prime_supply S f hz1 hval hpair
  change S.card ≤ 3 * (U.card + ((S.image f).filter Nat.Prime).card) at hbound
  have hpos : 0 < ((S.image f).filter Nat.Prime).card := by omega
  obtain ⟨r,hr⟩ := card_pos.mp hpos
  obtain ⟨hi,hprime⟩ := mem_filter.mp hr
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
  exact from_interval (z := z) hp h4 (mem_filter.mp hm).1 hprime
end OMA.R_mse_1838931_R1_H2_R3_H1_R1
