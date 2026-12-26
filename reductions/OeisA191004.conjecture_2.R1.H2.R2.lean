import OMAReductions.R_OeisA191004_conjecture_2_R1

-- Reduction OeisA191004.conjecture_2.R1.H2.R2 of step OeisA191004.conjecture_2.R1.H2
-- Credit: @winsid96

/-!
# A square window and two medium divisor sums for Sun's odd representation problem

Write q = t² mod m and p = m − 2q. The shift k in t² = km + q
varies with t. In particular 1 ≤ k ≤ 4096 on the chosen window.
For comparison, Yi Yu's preprint https://aixiv.online/abs/2612.02025
studies the single shift k = 1. When m is 1 modulo 3 that shift forces
3 to divide one of the forms, so retaining a family of shifts matters.

If p and q are distinct primes then q is a nonzero square modulo every
prime divisor of m. Sieve both forms up to m^(4/9). Each composite
survivor is a semiprime, so the two remaining losses can be counted
exactly by sums over medium divisors. The same prime square is charged
only once per index. These are counts of indices, allowing repetitions
of a value of q.

All three bounds remain hypotheses. Direct computation found no failure
for any odd m from 3005 through 1000001. The smallest sieve count was
18 at 4381. The worst observed losses for q and p were 24/74 at 13585
and 49/104 at 14003. These finite tests are independent of the proof.
-/

namespace OMA.R_OeisA191004_conjecture_2_R1_H2_R2

open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a3ba3ca88463c73a080360132a9ac9c9d2875593/proofs/oeis-a391613.R1.H1.lean#L402-L409 (via LTS Wiki)
lemma jacobiSym_eq_one_of_sq_modEq {p : ℕ} (hp : Nat.Prime p) {a R : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) (hRa : R ^ 2 ≡ a [ZMOD p]) :
    jacobiSym a p = 1 := by
  have := Fact.mk hp
  simp_all [← ZMod.intCast_eq_intCast_iff, jacobiSym, Nat.primeFactorsList_prime hp]
  rw [legendreSym.eq_one_iff]
  · exact ⟨R, by simpa [sq] using hRa.symm⟩
  · rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hpa

/-- The two primes must be distinct. Otherwise the same prime divides m
and the second summand, giving a zero symbol. -/
lemma square_pair {p q t m : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (sum : m = p + 2 * q) (eq : q = t ^ 2 % m) :
    ∀ r ∈ m.primeFactors, jacobiSym (q : ℤ) r = 1 := by
  intro r hr
  have prime := Nat.prime_of_mem_primeFactors hr
  have div := Nat.dvd_of_mem_primeFactors hr
  have nd : ¬ r ∣ q := by
    intro d
    have dp : r ∣ p := by
      rw [sum] at div
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d 2)).mpr div
    exact ne (((Nat.prime_dvd_prime_iff_eq prime hp).mp dp).symm.trans
      ((Nat.prime_dvd_prime_iff_eq prime hq).mp d))
  refine jacobiSym_eq_one_of_sq_modEq prime (by exact_mod_cast nd) (R := t) ?_
  have h : t ^ 2 ≡ q [MOD r] := by
    rw [eq]
    exact ((Nat.mod_modEq _ _).symm).of_dvd div
  change (t : ℤ) ^ 2 % (r : ℤ) = (q : ℤ) % (r : ℤ)
  exact_mod_cast (show t ^ 2 % r = q % r from h)

/-- A composite survivor must be counted in the medium divisor sum. -/
lemma loss_bound {α : Type} (m : ℕ) (S : Finset α) (f : α → ℕ)
    (valid : ∀ i ∈ S, 1 < f i ∧ f i ≤ m ∧ m^4 < (f i).minFac ^ 9) :
    (S.filter fun i => ¬ (f i).Prime).card ≤
      ∑ d ∈ (Icc 2 (Nat.sqrt m)).filter (fun d => m^4 < d^9),
        (S.filter fun i => d^2 ≤ f i ∧ d ∣ f i).card := by
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro i hi
  obtain ⟨his,composite⟩ := mem_filter.mp hi
  obtain ⟨big,le,rough⟩ := valid i his
  have small := Nat.minFac_sq_le_self (by omega) composite
  exact mem_biUnion.mpr ⟨(f i).minFac,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.minFac_prime (by omega)).two_le,
      Nat.le_sqrt'.mpr (small.trans le)⟩,rough⟩,
    mem_filter.mpr ⟨his,small,Nat.minFac_dvd _⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a3ba3ca88463c73a080360132a9ac9c9d2875593/reductions/oeis-a099154.R1.H1.R3.lean#L84-L104 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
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

/-- At the chosen roughness threshold there is no overcount in the
divisor sum. A composite survivor is a product of two primes, and only
its smaller factor can appear, even for prime squares. -/
lemma unique_small {m n d : ℕ} (hn : 1 < n) (le : n ≤ m) (rough : m^4 < n.minFac^9)
    (hd : 2 ≤ d) (sq : d^2 ≤ n) (dv : d ∣ n) :
    ¬ n.Prime ∧ d = n.minFac := by
  have lt : d < n := lt_of_lt_of_le (by
    calc
      d = d*1 := (Nat.mul_one d).symm
      _ < d*d := Nat.mul_lt_mul_of_pos_left hd (by omega)
      _ = d^2 := (pow_two d).symm) sq
  have comp : ¬ n.Prime := fun h => lt.ne ((Nat.dvd_prime_two_le h hd).mp dv)
  refine ⟨comp,?_⟩
  have pr := Nat.minFac_prime (show n ≠ 1 by omega)
  have cube : n < n.minFac^3 := by
    by_contra bad
    have h := Nat.pow_le_pow_left (le_trans (not_lt.mp bad) le) 4
    rw [← pow_mul] at h
    exact rough.not_ge ((Nat.pow_le_pow_right pr.pos (by decide : 9 ≤ 3 * 4)).trans h)
  obtain ⟨s,hs,_,fac⟩ := semiprime_of_rough_composite hn comp cube
  obtain ⟨e,de⟩ := dv
  have de' : d ≤ e := Nat.le_of_mul_le_mul_left (by rw [← de,← pow_two]; exact sq) (by omega)
  have mid : n.minFac * s = d * e := fac.symm.trans de
  have divides : n.minFac ∣ d*e := ⟨s,mid.symm⟩
  rcases pr.dvd_mul.mp divides with f|f
  · obtain ⟨k,hk⟩ := f
    rw [hk,mul_assoc] at mid
    have eq := Nat.eq_of_mul_eq_mul_left pr.pos mid
    have es : e ∣ s := ⟨k,by rwa [mul_comm]⟩
    have se := (Nat.dvd_prime_two_le hs (by omega)).mp es
    rw [se] at de
    exact Nat.eq_of_mul_eq_mul_right hs.pos (de.symm.trans fac)
  · obtain ⟨k,hk⟩ := f
    rw [hk, mul_left_comm d] at mid
    have eq := Nat.eq_of_mul_eq_mul_left pr.pos mid
    have ds := (Nat.dvd_prime_two_le hs hd).mp (show d ∣ s from ⟨k,eq⟩)
    have es : e = n.minFac := Nat.eq_of_mul_eq_mul_left hs.pos (by
      rw [ds] at de
      exact de.symm.trans (fac.trans (mul_comm _ _)))
    exact le_antisymm (de'.trans_eq es) (Nat.minFac_le_of_dvd hd ⟨e,de⟩)

lemma loss_exact {α : Type} (m : ℕ) (S : Finset α) (f : α → ℕ)
    (valid : ∀ i ∈ S, 1 < f i ∧ f i ≤ m ∧ m^4 < (f i).minFac ^ 9) :
    (S.filter fun i => ¬ (f i).Prime).card =
      ∑ d ∈ (Icc 2 (Nat.sqrt m)).filter (fun d => m^4 < d^9),
        (S.filter fun i => d^2 ≤ f i ∧ d ∣ f i).card := by
  refine le_antisymm (loss_bound m S f valid) ?_
  let D := (Icc 2 (Nat.sqrt m)).filter (fun d => m^4 < d^9)
  let block (d : ℕ) := S.filter fun i => d^2 ≤ f i ∧ d ∣ f i
  have key {d} (hd : d ∈ D) {i} (hi : i ∈ block d) :
      i ∈ S ∧ ¬ (f i).Prime ∧ d = (f i).minFac := by
    obtain ⟨his,sq,dv⟩ := mem_filter.mp hi
    obtain ⟨big,le,rough⟩ := valid i his
    exact ⟨his,unique_small big le rough (mem_Icc.mp (mem_filter.mp hd).1).1 sq dv⟩
  have disj : (D : Set ℕ).PairwiseDisjoint block := by
    intro a ha b hb ne
    exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      ne ((key ha h1).2.2.trans (key hb h2).2.2.symm)
  rw [← card_biUnion disj]
  apply card_le_card
  intro i hi
  obtain ⟨d,hd,hdi⟩ := mem_biUnion.mp hi
  exact mem_filter.mpr ⟨(key hd hdi).1,(key hd hdi).2.1⟩

/-- Small prime sieve for the two forms on a bounded square window. -/
def H1 : Prop :=
  ∀ m : ℕ, 3003 < m → Odd m →
    let q := fun t : ℕ => t ^ 2 % m
    let p := fun t : ℕ => m - 2 * q t
    let S := (Icc (Nat.sqrt m + 1) (64 * Nat.sqrt m)).filter fun t =>
      1 < q t ∧ 1 < p t ∧ p t ≠ q t ∧
        m ^ 4 < (q t).minFac ^ 9 ∧ m ^ 4 < (p t).minFac ^ 9
    S.Nonempty

/-- At most half the survivors are lost to a medium divisor of q. -/
def H2 : Prop :=
  ∀ m : ℕ, 3003 < m → Odd m →
    let q := fun t : ℕ => t ^ 2 % m
    let p := fun t : ℕ => m - 2 * q t
    let S := (Icc (Nat.sqrt m + 1) (64 * Nat.sqrt m)).filter fun t =>
      1 < q t ∧ 1 < p t ∧ p t ≠ q t ∧
        m ^ 4 < (q t).minFac ^ 9 ∧ m ^ 4 < (p t).minFac ^ 9
    S.Nonempty →
      2 * (∑ d ∈ (Icc 2 (Nat.sqrt m)).filter (fun d => m ^ 4 < d ^ 9),
        (S.filter fun t => d ^ 2 ≤ q t ∧ d ∣ q t).card) ≤ S.card

/-- Fewer than half are lost to a medium divisor of p. -/
def H3 : Prop :=
  ∀ m : ℕ, 3003 < m → Odd m →
    let q := fun t : ℕ => t ^ 2 % m
    let p := fun t : ℕ => m - 2 * q t
    let S := (Icc (Nat.sqrt m + 1) (64 * Nat.sqrt m)).filter fun t =>
      1 < q t ∧ 1 < p t ∧ p t ≠ q t ∧
        m ^ 4 < (q t).minFac ^ 9 ∧ m ^ 4 < (p t).minFac ^ 9
    S.Nonempty →
      2 * (∑ d ∈ (Icc 2 (Nat.sqrt m)).filter (fun d => m ^ 4 < d ^ 9),
        (S.filter fun t => d ^ 2 ≤ p t ∧ d ∣ p t).card) < S.card

/-- A quantitative lower bound for the simultaneous prime count. -/
lemma sieve_count {α : Type} (m : ℕ) (S : Finset α) (p q : α → ℕ)
    (vp : ∀ t ∈ S, 1 < p t ∧ p t ≤ m ∧ m ^ 4 < (p t).minFac ^ 9)
    (vq : ∀ t ∈ S, 1 < q t ∧ q t ≤ m ∧ m ^ 4 < (q t).minFac ^ 9) :
    S.card ≤ (S.filter fun t => (p t).Prime ∧ (q t).Prime).card +
      (∑ d ∈ (Icc 2 (Nat.sqrt m)).filter (fun d => m ^ 4 < d ^ 9),
        (S.filter fun t => d ^ 2 ≤ q t ∧ d ∣ q t).card) +
      (∑ d ∈ (Icc 2 (Nat.sqrt m)).filter (fun d => m ^ 4 < d ^ 9),
        (S.filter fun t => d ^ 2 ≤ p t ∧ d ∣ p t).card) := by
  rw [← loss_exact m S q vq, ← loss_exact m S p vp]
  let A := S.filter fun t => (p t).Prime ∧ (q t).Prime
  let B := S.filter fun t => ¬ (q t).Prime
  let C := S.filter fun t => ¬ (p t).Prime
  have sub : S ⊆ A ∪ B ∪ C := by
    intro i hi
    by_cases x : (p i).Prime
    · by_cases y : (q i).Prime
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,x,y⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,y⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,x⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem main : H1 → H2 → H3 → OMA.R_OeisA191004_conjecture_2_R1.H2 := by
  intro rough left right m hm ho _
  let q := fun t : ℕ => t ^ 2 % m
  let p := fun t : ℕ => m - 2 * q t
  let S := (Icc (Nat.sqrt m + 1) (64 * Nat.sqrt m)).filter fun t =>
    1 < q t ∧ 1 < p t ∧ p t ≠ q t ∧
      m ^ 4 < (q t).minFac ^ 9 ∧ m ^ 4 < (p t).minFac ^ 9
  have s : S.Nonempty := rough m hm ho
  have hp : ∀ t ∈ S, 1 < p t ∧ p t ≤ m ∧ m ^ 4 < (p t).minFac ^ 9 := by
    intro t ht
    obtain ⟨_,_,pos,_,_,large⟩ := mem_filter.mp ht
    exact ⟨pos,Nat.sub_le _ _,large⟩
  have hq : ∀ t ∈ S, 1 < q t ∧ q t ≤ m ∧ m ^ 4 < (q t).minFac ^ 9 := by
    intro t ht
    obtain ⟨_,pos,_,_,large,_⟩ := mem_filter.mp ht
    exact ⟨pos,(Nat.mod_lt _ (by omega)).le,large⟩
  let D := (Icc 2 (Nat.sqrt m)).filter fun d => m ^ 4 < d ^ 9
  let loss (f : ℕ → ℕ) := ∑ d ∈ D, (S.filter fun t => d ^ 2 ≤ f t ∧ d ∣ f t).card
  let good := S.filter fun t => (p t).Prime ∧ (q t).Prime
  have bound : S.card ≤ good.card + loss q + loss p := sieve_count m S p q hp hq
  have l : 2 * loss q ≤ S.card := left m hm ho s
  have r : 2 * loss p < S.card := right m hm ho s
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < good.card by omega)
  obtain ⟨hs,pt,qt⟩ := mem_filter.mp ht
  obtain ⟨_,_,_,ne,_⟩ := mem_filter.mp hs
  have sum : m = p t + 2 * q t := by
    have pos := (hp t hs).1
    dsimp only [p] at pos ⊢
    omega
  exact ⟨p t,q t,pt,qt,sum,square_pair (t := t) pt qt ne sum rfl⟩

end OMA.R_OeisA191004_conjecture_2_R1_H2_R2
