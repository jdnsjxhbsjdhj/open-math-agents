import OMAReductions.R_oeis_a318988_R2_H3_R1_H3_R1

-- Reduction oeis-a318988.R2.H3.R1.H3.R1.H1.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/374003
-- A finite search for every fixed Q. The three-prime case leaves a
-- classification with no totients. We discharge its two-prime P branch
-- and check both surviving pairs of the proposed classification here.
-- Both hypotheses remain open.

namespace OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1

open Nat Finset

-- With exactly three primes on the right, the proposed list is finite.
def H1 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ q ∈ Q, q.Prime ∧ 3 < q) →
    Disjoint P Q → 3 ∈ P → 3 ≤ P.card → P.card ≤ 6 →
    ∀ s : ℕ, s.Prime → 7 < s → s < 36 → Q = {5,7,s} →
    (5 ≤ P.card → s = 17) → (4 ≤ P.card → s = 13 ∨ s = 17 ∨ s = 29) →
    let B := ∏ q ∈ Q, q
    let V := ∏ q ∈ Q, (q-1)
    let T := ∏ p ∈ P, (p-1)
    let S := P.erase 3
    3*V < 2*B → 2^(P.card+1) ∣ V →
    ∀ u v : ℕ, 0 < u → u ∣ V → ¬ 2 ∣ u → 0 < v → ¬ 2 ∣ v → V*v = 2*(T*u) →
    (∀ z ∈ S,
      let L := S.filter (· < z)
      let m := (S.filter (z ≤ ·)).card
      let A := 4*u*B*(∏ p ∈ L, (p-1))
      let C := 6*u*V*(∏ p ∈ L, p)
      C < A ∧ (A-C)*z ≤ m*A + V ∧
        (m = 1 → z = (A+V)/(A-C) ∨ z = (A-V)/(A-C))) →
    let a := (∏ p ∈ P, p)*u
    let b := B*v
    a.primeFactors = P → b.primeFactors = Q → (b = 2*a+1 ∨ b+1 = 2*a) →
    ((a = 14577 ∧ b = 29155) ∨ (a = 14787 ∧ b = 29575))

-- Q may now vary. For given Q, u divides V, the size of P is bounded,
-- and each prime of P after 3 is bounded from its predecessors.
def H2 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ q ∈ Q, q.Prime ∧ 3 < q) →
    Disjoint P Q → 3 ∈ P → 2 ≤ P.card → 4 ≤ Q.card →
    let B := ∏ q ∈ Q, q
    let V := ∏ q ∈ Q, (q-1)
    let T := ∏ p ∈ P, (p-1)
    let S := P.erase 3
    3*V < 2*B → 2^(P.card+1) ∣ V →
    ∀ u v : ℕ, 0 < u → u ∣ V → ¬ 2 ∣ u → 0 < v → ¬ 2 ∣ v → V*v = 2*(T*u) →
    (∀ z ∈ S,
      let L := S.filter (· < z)
      let m := (S.filter (z ≤ ·)).card
      let A := 4*u*B*(∏ p ∈ L, (p-1))
      let C := 6*u*V*(∏ p ∈ L, p)
      C < A ∧ (A-C)*z ≤ m*A + V ∧
        (m = 1 → z = (A+V)/(A-C) ∨ z = (A-V)/(A-C))) →
    let a := (∏ p ∈ P, p)*u
    let b := B*v
    a.primeFactors = P → b.primeFactors = Q → (b = 2*a+1 ∨ b+1 = 2*a) →
    (4*a+b).totient ≠ 2*(2*b-a).totient

lemma scaled {T V : ℕ} (ht : 0 < T) (hv : 0 < V) :
    let g := Nat.gcd (2*T) V
    let u := V/g
    let v := (2*T)/g
    V*v = 2*(T*u) ∧ u ∣ V ∧ 0 < u ∧ 0 < v := by
  intro g u v
  have dv : u*g = V := Nat.div_mul_cancel (Nat.gcd_dvd_right (2*T) V)
  have dt : v*g = 2*T := Nat.div_mul_cancel (Nat.gcd_dvd_left (2*T) V)
  have pv : 0 < u*g := by rw [dv]; exact hv
  have pt : 0 < v*g := by rw [dt]; exact Nat.mul_pos (by decide) ht
  refine ⟨?_, ⟨g, dv.symm⟩, Nat.pos_of_mul_pos_right pv, Nat.pos_of_mul_pos_right pt⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_left pv)
  calc
    _ = V*(v*g) := by ac_rfl
    _ = V*(2*T) := by rw [dt]
    _ = 2*T*(u*g) := by rw [dv, Nat.mul_comm V]
    _ = _ := by ac_rfl

lemma size_bound {n s : ℕ} (hs : s.Prime) (lo : 7 < s) (hi : s < 36)
    (dvd : 2^(n+1) ∣ 24*(s-1)) :
    n ≤ 6 ∧ (5 ≤ n → s = 17) ∧ (4 ≤ n → s = 13 ∨ s = 17 ∨ s = 29) := by
  have lower (j : ℕ) (h : j ≤ n) : 2^(j+1) ∣ 24*(s-1) :=
    (pow_dvd_pow 2 (Nat.succ_le_succ h)).trans dvd
  have test : ∀ i : Fin 36, i.val.Prime → 7 < i.val →
      (¬ 2^8 ∣ 24*(i.val-1)) ∧ (2^6 ∣ 24*(i.val-1) → i.val = 17) ∧
      (2^5 ∣ 24*(i.val-1) → i.val = 13 ∨ i.val = 17 ∨ i.val = 29) := by
    decide
  obtain ⟨seven, five, four⟩ := test ⟨s, hi⟩ hs lo
  refine ⟨?_, fun h => five (lower 5 h), fun h => four (lower 4 h)⟩
  by_contra! h
  exact seven (lower 7 (by omega))

lemma odd_aux {P : Finset ℕ} {a u : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (ha : a.primeFactors = P) (ha0 : 0 < a) (hu : u ∣ a) : ¬ 2 ∣ u := by
  intro h
  have h2 : 2 ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h.trans hu, ha0.ne'⟩
  rw [ha] at h2
  exact (Nat.lt_irrefl 2) (hp 2 h2).2

lemma q_products {s : ℕ} (hs : 7 < s) :
    (∏ q ∈ ({5,7,s} : Finset ℕ), q) = 35*s ∧
    (∏ q ∈ ({5,7,s} : Finset ℕ), (q-1)) = 24*(s-1) := by
  have h5 : 5 ∉ ({7,s} : Finset ℕ) := by simp [show 5 ≠ s by omega]
  have h7 : 7 ∉ ({s} : Finset ℕ) := by simp [show 7 ≠ s by omega]
  simp only [Finset.prod_insert h5, Finset.prod_insert h7, Finset.prod_singleton]
  exact ⟨(Nat.mul_assoc 5 7 s).symm, (Nat.mul_assoc 4 6 (s-1)).symm⟩

lemma capacity {P : Finset ℕ} {u v V : ℕ} (hu : ¬ 2 ∣ u) (hv : ¬ 2 ∣ v)
    (ht : V*v = 2*((∏ p ∈ P, (p-1))*u)) :
    ∀ k : ℕ, 2^k ∣ V ↔ 2^k ∣ 2*(∏ p ∈ P, (p-1)) := by
  intro k
  have cu := (Nat.prime_two.coprime_iff_not_dvd.mpr hu).pow_left k
  have cv := (Nat.prime_two.coprime_iff_not_dvd.mpr hv).pow_left k
  rw [← Nat.mul_assoc] at ht
  constructor
  · intro h
    apply cu.dvd_of_dvd_mul_right
    rw [← ht]
    exact dvd_mul_of_dvd_left h _
  · intro h
    apply cv.dvd_of_dvd_mul_right
    rw [ht]
    exact dvd_mul_of_dvd_left h _

lemma card_dvd {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    2^(P.card+1) ∣ 2*(∏ p ∈ P, (p-1)) := by
  have even : (∏ _p ∈ P, (2 : ℕ)) ∣ ∏ p ∈ P, (p-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p h
    obtain ⟨pr, big⟩ := hp p h
    have odd : ¬ 2 ∣ p := by
      intro d
      rcases (Nat.dvd_prime pr).mp d with e | e <;> omega
    omega
  rw [Finset.prod_const] at even
  rw [pow_succ, Nat.mul_comm (2^P.card) 2]
  exact Nat.mul_dvd_mul dvd_rfl even

lemma triple {Q : Finset ℕ} (hq : ∀ q ∈ Q, q.Prime ∧ 3 < q) (hc : Q.card = 3)
    (hd : 3*(∏ q ∈ Q, (q-1)) < 2*(∏ q ∈ Q, q)) :
    ∃ s : ℕ, s.Prime ∧ 7 < s ∧ s < 36 ∧ Q = {5,7,s} := by
  have small (q : ℕ) (hm : q ∈ Q) (hl : q < 13) : q = 5 ∨ q = 7 ∨ q = 11 := by
    have test : ∀ i : Fin 13, i.val.Prime → 3 < i.val →
        i.val = 5 ∨ i.val = 7 ∨ i.val = 11 := by decide
    exact test ⟨q, hl⟩ (hq q hm).1 (hq q hm).2
  have force (S : Finset ℕ) (hs : S = {5,11,13} ∨ S = {7,11,13}) :
      ∃ q ∈ Q, q ∉ S ∧ q < 13 := by
    by_contra hn
    have sc : S.card = 3 := by rcases hs with rfl | rfl <;> decide
    have cmp := OMA.R_oeis_a318988_R2_H3_R1.exchange
      (fun q => q) (fun q => q-1) Q S (by omega) (fun r _ => Nat.sub_le _ _) (by
        intro q hm hnot r hr _
        have hq13 : 13 ≤ q := by
          by_contra! hl
          exact hn ⟨q, hm, hnot, hl⟩
        have hrr : 0 < r ∧ r ≤ 13 := by
          rcases hs with rfl | rfl <;> simp at hr <;> omega
        have eq : q * (r-1) + q = (q-1) * r + r := by
          rw [← Nat.mul_succ, ← Nat.succ_mul,
            show (r-1).succ = r by omega, show (q-1).succ = q by omega]
        omega)
    rcases hs with rfl | rfl
    · rw [show (∏ q ∈ ({5,11,13} : Finset ℕ), (q-1)) = 480 by decide,
        show (∏ q ∈ ({5,11,13} : Finset ℕ), q) = 715 by decide] at cmp
      omega
    · rw [show (∏ q ∈ ({7,11,13} : Finset ℕ), (q-1)) = 720 by decide,
        show (∏ q ∈ ({7,11,13} : Finset ℕ), q) = 1001 by decide] at cmp
      omega
  have h5 : 5 ∈ Q := by
    obtain ⟨q, hm, hn, hl⟩ := force {7,11,13} (.inr rfl)
    have := small q hm hl
    simp at hn
    rwa [show q = 5 by omega] at hm
  have h7 : 7 ∈ Q.erase 5 := by
    obtain ⟨q, hm, hn, hl⟩ := force {5,11,13} (.inl rfl)
    have := small q hm hl
    simp at hn
    refine mem_erase.mpr ⟨by decide, ?_⟩
    rwa [show q = 7 by omega] at hm
  have one : ((Q.erase 5).erase 7).card = 1 := by
    rw [card_erase_of_mem h7, card_erase_of_mem h5, hc]
  obtain ⟨s, es⟩ := Finset.card_eq_one.mp one
  have hm : s ∈ (Q.erase 5).erase 7 := by
    rw [es]
    exact mem_singleton_self _
  obtain ⟨s7, hs⟩ := mem_erase.mp hm
  obtain ⟨s5, sq⟩ := mem_erase.mp hs
  have hgt : 7 < s := by
    by_contra hn
    have := small s sq (by omega)
    omega
  have eq : Q = {5,7,s} := by
    rw [← es, Finset.insert_erase h7, Finset.insert_erase h5]
  refine ⟨s, (hq s sq).1, hgt, ?_, eq⟩
  have h5' : 5 ∉ ({7,s} : Finset ℕ) := by simp [Ne.symm s5]
  have h7' : 7 ∉ ({s} : Finset ℕ) := by simp [Ne.symm s7]
  rw [eq] at hd
  simp only [prod_insert h5', prod_insert h7', prod_singleton,
    show (5 : ℕ)-1 = 4 by decide, show (7 : ℕ)-1 = 6 by decide] at hd
  omega

lemma anchored {P : Finset ℕ} (h3 : 3 ∈ P) (h : 2 ≤ P.card) :
    let S := P.erase 3
    S.Nonempty ∧ P.card = S.card+1 ∧ (∏ p ∈ P, p) = 3*(∏ p ∈ S, p) ∧
      (∏ p ∈ P, (p-1)) = 2*(∏ p ∈ S, (p-1)) := by
  intro S
  have hc : P.card = S.card+1 := by
    unfold S
    rw [Finset.card_erase_of_mem h3]
    omega
  refine ⟨Finset.card_pos.mp (by omega), hc, ?_, ?_⟩
  · exact (Finset.mul_prod_erase P (fun p => p) h3).symm
  · exact (Finset.mul_prod_erase P (fun p => p-1) h3).symm

lemma pair_of_two {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (h3 : 3 ∈ P) (h : P.card = 2) :
    ∃ r : ℕ, r.Prime ∧ 3 < r ∧ P = {3,r} ∧ (∏ p ∈ P, p) = 3*r ∧
      (∏ p ∈ P, (p-1)) = 2*(r-1) := by
  obtain ⟨_, hc, ha, ht⟩ := anchored h3 (by omega)
  have one : (P.erase 3).card = 1 := by omega
  obtain ⟨r, er⟩ := Finset.card_eq_one.mp one
  have hr : r ∈ P.erase 3 := by
    rw [er]
    exact Finset.mem_singleton_self _
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hr
  obtain ⟨pr, hr2⟩ := hp r hm
  refine ⟨r, pr, by omega, ?_, ?_, ?_⟩
  · rw [← er, Finset.insert_erase h3]
  · rw [ha, er, Finset.prod_singleton]
  · rw [ht, er, Finset.prod_singleton]

lemma missing (U : Finset ℕ) (z : ℕ) (h : ∀ p ∈ U, z ≤ p) :
    z * (∏ p ∈ U, p) ≤ z * (∏ p ∈ U, (p - 1)) + U.card * (∏ p ∈ U, p) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hz := h a (Finset.mem_insert_self a U)
    have hi := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    let A := ∏ p ∈ U, p
    let B := ∏ p ∈ U, (p - 1)
    calc
      z * (a * A) = a * (z * A) := mul_left_comm _ _ _
      _ ≤ (a - 1 + 1) * (z * A) :=
        Nat.mul_le_mul_right _ (show a ≤ a - 1 + 1 by omega)
      _ = (a - 1) * (z * A) + z * A := by ring
      _ ≤ (a - 1) * (z * B + U.card * A) + a * A :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_right _ hz)
      _ = z * ((a - 1) * B) + ((a - 1) * (U.card * A) + a * A) := by ring
      _ ≤ z * ((a - 1) * B) + (a * (U.card * A) + a * A) :=
        Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le a 1)) le_rfl)
      _ = z * ((a - 1) * B) + (U.card + 1) * (a * A) := by ring

lemma next_small {S : Finset ℕ} {A C V z : ℕ} (hm : z ∈ S)
    (hl : ∀ p ∈ S, z ≤ p) (hz : 1 < z) (hv : V < A)
    (he : (A*(∏ p ∈ S, (p-1)) = C*(∏ p ∈ S, p)+V ∨
      A*(∏ p ∈ S, (p-1))+V = C*(∏ p ∈ S, p))) :
    C < A ∧ (A-C)*z ≤ S.card*A + V := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p-1)
  change A*Y = C*X+V ∨ A*Y+V = C*X at he
  have pos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    lt_of_lt_of_le (by omega : 0 < z) (hl p hp)
  have hX : 0 < X := Finset.prod_pos pos
  have hzX : z ≤ X := Nat.le_of_dvd hX (Finset.dvd_prod_of_mem (fun p : ℕ => p) hm)
  have strict : Y < X := by
    have hle : (∏ p ∈ S.erase z, (p-1)) ≤ ∏ p ∈ S.erase z, p :=
      Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)
    have hpos : 0 < ∏ p ∈ S.erase z, p :=
      Finset.prod_pos fun p h => pos p (mem_of_mem_erase h)
    unfold Y X
    rw [← mul_prod_erase S (fun p : ℕ => p-1) hm, ← mul_prod_erase S (fun p : ℕ => p) hm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (z-1) hle)
      (Nat.mul_lt_mul_of_pos_right (show z-1 < z by omega) hpos)
  have ca : C < A := by
    by_contra! h
    have lower := Nat.mul_le_mul_left A (Nat.succ_le_of_lt strict)
    rw [Nat.mul_succ] at lower
    have upper := Nat.mul_le_mul_right X h
    omega
  have loss : z*X ≤ z*Y + S.card*X := missing S z hl
  have bound : A*Y ≤ C*X+V := by omega
  have scaled : A*z ≤ S.card*A + V + C*z := by
    apply Nat.le_of_mul_le_mul_right _ hX
    linarith only [Nat.mul_le_mul_left A loss, Nat.mul_le_mul_left z bound,
      Nat.mul_le_mul_left V hzX]
  have sub : (A-C)*z + C*z = A*z := by rw [← add_mul, Nat.sub_add_cancel ca.le]
  exact ⟨ca, by omega⟩

lemma slope {B V H R u v : ℕ} (ht : V*v = 2*(2*R*u))
    (gap : B*v = 2*(3*H*u)+1 ∨ B*v+1 = 2*(3*H*u)) :
    (4*u*B)*R = (6*u*V)*H+V ∨ (4*u*B)*R+V = (6*u*V)*H := by
  have hR : (4*u*B)*R = V*(B*v) := by
    calc
      _ = B*(2*(2*R*u)) := by ring
      _ = B*(V*v) := by rw [ht]
      _ = _ := by ring
  have hH : (6*u*V)*H = V*(2*(3*H*u)) := by ring
  rw [hR, hH]
  rcases gap with h | h
  · left
    rw [h]
    ring
  · right
    rw [← h]
    ring

lemma recover_z {A C V z : ℕ} (hz : 1 < z) (hc : C < A)
    (he : A*(z-1) = C*z+V ∨ A*(z-1)+V = C*z) :
    z = (A+V)/(A-C) ∨ z = (A-V)/(A-C) := by
  have hA : A*(z-1)+A = A*z := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hC : z*(A-C)+C*z = A*z := by
    rw [Nat.mul_comm z (A-C), ← Nat.add_mul, Nat.sub_add_cancel hc.le]
  have hp := Nat.sub_pos_of_lt hc
  rcases he with h | h
  · left
    rw [show A+V = z*(A-C) by omega, Nat.mul_div_cancel _ hp]
  · right
    rw [show A-V = z*(A-C) by omega, Nat.mul_div_cancel _ hp]

-- Fix the right support. Every proper prefix has a positive denominator.
-- Its next prime is bounded, with at most two choices at the final position.
lemma prefixes {S : Finset ℕ} {u B V : ℕ} (hs : ∀ p ∈ S, 2 < p)
    (lt : V < 4*u*B)
    (he : (4*u*B)*(∏ p ∈ S, (p-1)) = (6*u*V)*(∏ p ∈ S, p)+V ∨
      (4*u*B)*(∏ p ∈ S, (p-1))+V = (6*u*V)*(∏ p ∈ S, p)) :
  ∀ z ∈ S,
    let L := S.filter (· < z)
    let m := (S.filter (z ≤ ·)).card
    let A := 4*u*B*(∏ p ∈ L, (p-1))
    let C := 6*u*V*(∏ p ∈ L, p)
    C < A ∧ (A-C)*z ≤ m*A + V ∧
      (m = 1 → z = (A+V)/(A-C) ∨ z = (A-V)/(A-C)) := by
  intro z hz L m A C
  let U := S.filter (z ≤ ·)
  have zu : z ∈ U := mem_filter.mpr ⟨hz, le_rfl⟩
  have zl : ∀ p ∈ U, z ≤ p := fun p hp => (mem_filter.mp hp).2
  have z1 : 1 < z := Nat.lt_trans (by decide) (hs z hz)
  have cut : S = L ∪ U := by
    ext p
    simp only [L, U, mem_union, mem_filter]
    constructor
    · intro h
      exact (lt_or_ge p z).elim (fun e => .inl ⟨h,e⟩) (fun e => .inr ⟨h,e⟩)
    · exact fun h => h.elim And.left And.left
  have dis : Disjoint L U := Finset.disjoint_left.mpr fun _ hp hq =>
    (not_lt.mpr (mem_filter.mp hq).2) (mem_filter.mp hp).2
  have hA : V < A := by
    have pos : 0 < ∏ p ∈ L, (p-1) := Finset.prod_pos fun p h =>
      Nat.sub_pos_of_lt (Nat.lt_trans (by decide) (hs p (mem_filter.mp h).1))
    exact lt_of_lt_of_le lt (Nat.le_mul_of_pos_right _ pos)
  have e : A*(∏ p ∈ U, (p-1)) = C*(∏ p ∈ U, p)+V ∨
      A*(∏ p ∈ U, (p-1))+V = C*(∏ p ∈ U, p) := by
    rw [cut] at he
    simp only [Finset.prod_union dis, ← Nat.mul_assoc] at he
    exact he
  obtain ⟨hc, bound⟩ := next_small zu zl z1 hA e
  refine ⟨hc, bound, ?_⟩
  intro one
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show U.card = 1 from one)
  rw [hw] at zu e
  have ew : w = z := (Finset.mem_singleton.mp zu).symm
  rw [ew, Finset.prod_singleton, Finset.prod_singleton] at e
  exact recover_z z1 hc e

lemma last_check {a b : ℕ} (h : (a = 333 ∧ b = 665) ∨ (a = 543 ∧ b = 1085)) :
    (4*a+b).totient ≠ 2*(2*b-a).totient := by
  have hp : (4*a+b).Prime := by
    have check : ∀ i : Fin 58, 2 ≤ i.val → (4*a+b) % i.val ≠ 0 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    by_contra bad
    have hs := Nat.minFac_sq_le_self (by omega : 0 < 4*a+b) bad
    have small : (4*a+b).minFac < 58 := by
      by_contra! large
      have lower := Nat.mul_le_mul large large
      rw [pow_two] at hs
      omega
    have h2 := (Nat.minFac_prime (by omega : 4*a+b ≠ 1)).two_le
    exact check ⟨_, small⟩ h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
  rw [Nat.totient_prime hp]
  have hle := Nat.totient_le (2*b-a)
  omega

set_option maxHeartbeats 800000 in
lemma unit_table {s u : ℕ} (hs : s.Prime) (lo : 7 < s) (hi : s < 36)
    (hu : ¬ 2 ∣ u) (dv : u ∣ 24*(s-1))
    (h : (36-s) ∣ 6*u+1 ∨ (36-s) ∣ 6*u-1) :
    (s=17 ∧ u=3) ∨ (s=19 ∧ u=3) ∨ (s=23 ∧ u=11) ∨
    (s=29 ∧ u=1) ∨ (s=31 ∧ u=1) ∨ (s=31 ∧ u=9) := by
  have cop : u.Coprime 8 := (Nat.prime_two.coprime_iff_not_dvd.mpr hu).symm.pow_right 3
  rw [show 24*(s-1) = 8*(3*(s-1)) by ring] at dv
  have d := cop.dvd_of_dvd_mul_left dv
  have b : u < 103 := by have := Nat.le_of_dvd (by omega) d; omega
  have ps : ∀ i : Fin 36, i.val.Prime → 7 < i.val →
      i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide
  have tab : ∀ i : Fin 103, ¬ 2 ∣ i.val → i.val ∣ 3*(s-1) →
      ((36-s) ∣ 6*i.val+1 ∨ (36-s) ∣ 6*i.val-1) →
      (s=17 ∧ i.val=3) ∨ (s=19 ∧ i.val=3) ∨ (s=23 ∧ i.val=11) ∨
      (s=29 ∧ i.val=1) ∨ (s=31 ∧ i.val=1) ∨ (s=31 ∧ i.val=9) := by
    have choices : s=11 ∨ s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=29 ∨ s=31 := ps ⟨s,hi⟩ hs lo
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact tab ⟨u,b⟩ hu d h

lemma two_by_three {r s u v : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 7 < s) (hi : s < 36)
    (hu : ¬ 2 ∣ u) (dv : u ∣ 24*(s-1)) (h11 : 11 ∣ u → r = 11)
    (eq : 2*(r-1)*u = 12*(s-1)*v)
    (gap : 35*s*v = 2*(3*r*u)+1 ∨ 35*s*v+1 = 2*(3*r*u)) :
    (4*(3*r*u)+35*s*v).totient ≠ 2*(2*(35*s*v)-3*r*u).totient := by
  have e : 2*r*u + 12*v = 12*s*v + 2*u := by
    have e1 : 2*r*u = 2*(r-1)*u + 2*u := by
      have := hr.pos
      rw [show 2*r = 2*(r-1)+2 by omega, Nat.add_mul]
    have e2 : 12*s*v = 12*(s-1)*v + 12*v := by
      rw [show 12*s = 12*(s-1)+12 by omega, Nat.add_mul]
    rw [e1,e2,eq]
    omega
  have d : (36-s) ∣ 6*u+1 ∨ (36-s) ∣ 6*u-1 := by
    have e3 : (36-s)*v + s*v = 36*v := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    simp only [Nat.mul_assoc] at e gap
    rcases gap with g | g
    · exact .inl ⟨v, by omega⟩
    · exact .inr ⟨v, by omega⟩
  have n1 : r ≠ 33 := fun e => (by decide : ¬ Nat.Prime 33) (e ▸ hr)
  have n2 : r ≠ 169 := by
    intro e
    have d13 : 13 ∣ r := by rw [e]; decide
    have := (Nat.dvd_prime hr).mp d13
    omega
  have n3 : r ≠ 221 := by
    intro e
    have d13 : 13 ∣ r := by rw [e]; decide
    have := (Nat.dvd_prime hr).mp d13
    omega
  apply last_check
  rcases unit_table hs lo hi hu dv d with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [Nat.reduceSub, Nat.reduceMul] at eq gap ⊢ <;> omega

set_option maxRecDepth 2000 in
lemma known_check {a b : ℕ}
    (h : (a = 14577 ∧ b = 29155) ∨ (a = 14787 ∧ b = 29575)) :
    (4*a+b).totient ≠ 2*(2*b-a).totient := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show (4*14577+29155 : ℕ) = 149*587 by decide,
      show (2*29155-14577 : ℕ) = 101*433 by decide,
      Nat.totient_mul (show Nat.Coprime 149 587 by decide),
      Nat.totient_mul (show Nat.Coprime 101 433 by decide),
      Nat.totient_prime (show Nat.Prime 149 by decide),
      Nat.totient_prime (show Nat.Prime 587 by decide),
      Nat.totient_prime (show Nat.Prime 101 by decide),
      Nat.totient_prime (show Nat.Prime 433 by decide)]
    decide
  · rw [show (4*14787+29575 : ℕ) = 17^(1+1)*307 by decide,
      show (2*29575-14787 : ℕ) = 11*37*109 by decide,
      Nat.totient_mul (show Nat.Coprime (17^(1+1)) 307 by decide),
      Nat.totient_mul (show Nat.Coprime (11*37) 109 by decide),
      Nat.totient_mul (show Nat.Coprime 11 37 by decide),
      Nat.totient_prime_pow_succ (show Nat.Prime 17 by decide) 1,
      Nat.totient_prime (show Nat.Prime 307 by decide),
      Nat.totient_prime (show Nat.Prime 11 by decide),
      Nat.totient_prime (show Nat.Prime 37 by decide),
      Nat.totient_prime (show Nat.Prime 109 by decide)]
    decide

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H3_R1.H1 := by
  intro small large P Q hp hq dis h3 pc qc T V g a b ha hb gap
  let B := ∏ q ∈ Q, q
  let u := V/g
  let v := (2*T)/g
  let S := P.erase 3
  have pq (q : ℕ) (hm : q ∈ Q) : q.Prime ∧ 3 < q := by
    obtain ⟨pr, gt⟩ := hq q hm
    have ne : q ≠ 3 := fun e => Finset.disjoint_left.mp dis (e.symm ▸ h3) hm
    exact ⟨pr, by omega⟩
  have ht : 0 < T := Finset.prod_pos fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt
  have hv : 0 < V := Finset.prod_pos fun q h => Nat.sub_pos_of_lt (hq q h).1.one_lt
  have bp : 0 < B := Finset.prod_pos fun q h => (hq q h).1.pos
  have ap : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p h => (hp p h).1.pos
  obtain ⟨eq, dv, pu, pv⟩ := scaled ht hv
  change V*v = 2*(T*u) at eq
  change u ∣ V at dv
  change 0 < u at pu
  change 0 < v at pv
  have pa : 0 < a := Nat.mul_pos ap pu
  have ou := odd_aux hp ha pa (show u ∣ a from dvd_mul_left _ _)
  have ov := odd_aux hq hb (Nat.mul_pos bp pv) (show v ∣ b from dvd_mul_left _ _)
  have cnt : 2^(P.card+1) ∣ V := (capacity (P := P) ou ov eq _).mpr (card_dvd hp)
  obtain ⟨non, _, hA, hT⟩ := anchored h3 pc
  have rel := slope (B := B) (u := u) (v := v) (V := V)
    (H := ∏ p ∈ S, p) (R := ∏ p ∈ S, (p-1))
    (by rw [← hT]; exact eq) (by rw [← hA]; exact gap)
  have hs : ∀ p ∈ S, 2 < p := fun p h => (hp p (mem_of_mem_erase h)).2
  have lt : V < 4*u*B := by
    have le : V ≤ B := Finset.prod_le_prod' (fun q _ => Nat.sub_le q 1)
    exact lt_of_le_of_lt le (by simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right (show 1 < 4*u by omega) bp)
  have bounds := prefixes hs lt rel
  have density : 3*V < 2*B := by
    let z := S.min' non
    have zm : z ∈ S := Finset.min'_mem S non
    have c := (next_small zm (fun _ h => Finset.min'_le S _ h)
      (Nat.lt_trans (by decide) (hs z zm)) lt rel).1
    have c' : (2*u)*(3*V) < (2*u)*(2*B) := by linarith only [c]
    exact Nat.lt_of_mul_lt_mul_left c'
  by_cases three : Q.card = 3
  · obtain ⟨s, ps, lo, hi, qs⟩ := triple pq three density
    have pr := q_products lo
    have vb : V = 24*(s-1) := by unfold V; rw [qs]; exact pr.2
    have bb : B = 35*s := by unfold B; rw [qs]; exact pr.1
    obtain ⟨cap, five, four⟩ := size_bound (n := P.card) ps lo hi (vb ▸ cnt)
    by_cases two : P.card = 2
    · obtain ⟨r, hr, _, eP, er, et⟩ := pair_of_two hp h3 two
      have h11 : 11 ∣ u → r = 11 := by
        intro d
        have m : 11 ∈ a.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by decide, d.trans (dvd_mul_left _ _), pa.ne'⟩
        rw [ha, eP] at m
        simp at m
        omega
      have mul : 2*(r-1)*u = 12*(s-1)*v := by
        change T = 2*(r-1) at et
        rw [vb,et] at eq
        linarith only [eq]
      have ea : a = 3*r*u := congrArg (· * u) er
      have eb : b = 35*s*v := congrArg (· * v) bb
      rw [ea,eb] at gap ⊢
      exact two_by_three hr ps lo hi ou (vb ▸ dv) h11 mul gap
    · exact known_check (small P Q hp pq dis h3 (by omega) cap s ps lo hi qs five four
        density cnt u v pu dv ou pv ov eq bounds ha hb gap)
  · exact large P Q hp pq dis h3 pc (by omega) density cnt u v pu dv ou pv ov eq bounds ha hb gap

end OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1
