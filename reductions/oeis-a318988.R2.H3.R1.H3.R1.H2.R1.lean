import OMAReductions.R_oeis_a318988_R2_H3_R1_H3_R1

-- Reduction oeis-a318988.R2.H3.R1.H3.R1.H2.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/374003
-- A rule for extending arbitrary pairs of partial supports. Starting at
-- X empty and Y = {3}, the unequal partial Euler ratios force the next
-- side, and the number of primes missing on that side bounds the next prime.
-- Both remaining tests are open.

namespace OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1

open Nat Finset

-- With three primes on the left, the remaining task is a finite list
-- with one proposed entry. The final totient comparison is handled below.
def H1 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) → (∀ q ∈ Q, q.Prime ∧ 2 < q) →
    Disjoint P Q → 3 ∈ Q → P.card = 3 → 3 ≤ Q.card → Q.card ≤ 8 →
    ∀ s : ℕ, s.Prime → 7 < s → s < 36 → P = {5,7,s} →
    (∀ q ∈ Q, q = 3 ∨ s < q) →
    (7 ≤ Q.card → s = 17) → (6 ≤ Q.card → s = 13 ∨ s = 17 ∨ s = 29) →
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    3*T < 2*(∏ p ∈ P, p) → 2^Q.card ∣ 2*T → 2^(P.card+1) ∣ V →
    (∀ X ⊆ P, ∀ Y ⊆ Q, 3 ∈ Y → X ≠ P ∨ Y ≠ Q →
      let L := (∏ q ∈ Y, q)*(∏ p ∈ X, (p-1))
      let M := (∏ p ∈ X, p)*(∏ q ∈ Y, (q-1))
      (M < L ∧ ∃ z ∈ P \ X, (∀ p ∈ P \ X, z ≤ p) ∧ (L-M)*z ≤ (P \ X).card*L + M) ∨
      (L < M ∧ ∃ z ∈ Q \ Y, (∀ q ∈ Q \ Y, z ≤ q) ∧ (M-L)*z ≤ (Q \ Y).card*M + L)) →
    ∀ u v : ℕ, 0 < u → 0 < v → ¬ 2 ∣ u → ¬ 2 ∣ v → u ∣ V → v ∣ T →
    V*v = 2*(T*u) →
    (∀ Y ⊆ Q, ∀ n : ℕ, n ∣ (∏ q ∈ Y, (q-1)) → n.Coprime u → 2^(Q \ Y).card*n ∣ 2*T) →
    (∀ X ⊆ P, ∀ n : ℕ, n ∣ (∏ p ∈ X, (p-1)) → n.Coprime v → 2^(P \ X).card*n ∣ V) →
    (v = 1 ∨ v = 3 ∨ v = 9 ∨ v = 27) →
    let a := (∏ p ∈ P, p)*u
    let b := (∏ q ∈ Q, q)*v
    a.primeFactors = P → b.primeFactors = Q → (b = 2*a+1 ∨ b+1 = 2*a) →
    a = 2275 ∧ b = 4551

-- The number of choices is finite for fixed cardinalities. The two
-- divisibility tests reserve enough powers of two for any unchosen primes.
def H2 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) → (∀ q ∈ Q, q.Prime ∧ 2 < q) →
    Disjoint P Q → 3 ∈ Q → 4 ≤ P.card → 2 ≤ Q.card →
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    3*T < 2*(∏ p ∈ P, p) → 2^Q.card ∣ 2*T → 2^(P.card+1) ∣ V →
    (∀ X ⊆ P, ∀ Y ⊆ Q, 3 ∈ Y → X ≠ P ∨ Y ≠ Q →
      let L := (∏ q ∈ Y, q)*(∏ p ∈ X, (p-1))
      let M := (∏ p ∈ X, p)*(∏ q ∈ Y, (q-1))
      (M < L ∧ ∃ z ∈ P \ X, (∀ p ∈ P \ X, z ≤ p) ∧ (L-M)*z ≤ (P \ X).card*L + M) ∨
      (L < M ∧ ∃ z ∈ Q \ Y, (∀ q ∈ Q \ Y, z ≤ q) ∧ (M-L)*z ≤ (Q \ Y).card*M + L)) →
    ∀ u v : ℕ, 0 < u → 0 < v → ¬ 2 ∣ u → ¬ 2 ∣ v → u ∣ V → v ∣ T →
    V*v = 2*(T*u) →
    (∀ Y ⊆ Q, ∀ n : ℕ, n ∣ (∏ q ∈ Y, (q-1)) → n.Coprime u → 2^(Q \ Y).card*n ∣ 2*T) →
    (∀ X ⊆ P, ∀ n : ℕ, n ∣ (∏ p ∈ X, (p-1)) → n.Coprime v → 2^(P \ X).card*n ∣ V) →
    let a := (∏ p ∈ P, p)*u
    let b := (∏ q ∈ Q, q)*v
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

lemma density_bound {P Q : Finset ℕ} {u v : ℕ}
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q) (h3 : 3 ∈ Q) (hc : 2 ≤ Q.card)
    (pu : 0 < u) (pv : 0 < v)
    (eq : (∏ q ∈ Q, (q-1))*v = 2*((∏ p ∈ P, (p-1))*u))
    (gap : (∏ q ∈ Q, q)*v = 2*((∏ p ∈ P, p)*u)+1 ∨
      (∏ q ∈ Q, q)*v+1 = 2*((∏ p ∈ P, p)*u)) :
    3*(∏ p ∈ P, (p-1)) < 2*(∏ p ∈ P, p) := by
  let S := Q.erase 3
  have ne : S.Nonempty := by
    apply Finset.card_pos.mp
    unfold S
    rw [Finset.card_erase_of_mem h3]
    omega
  obtain ⟨z, hz⟩ := ne
  have pos (q : ℕ) (h : q ∈ S) : 0 < q := (hq q (Finset.mem_of_mem_erase h)).1.pos
  have strict : (∏ q ∈ S, (q-1)) < ∏ q ∈ S, q := by
    have hle : (∏ q ∈ S.erase z, (q-1)) ≤ ∏ q ∈ S.erase z, q :=
      Finset.prod_le_prod' (fun q _ => Nat.sub_le q 1)
    have hpos : 0 < ∏ q ∈ S.erase z, q :=
      Finset.prod_pos fun q h => pos q (Finset.mem_of_mem_erase h)
    have hz0 := pos z hz
    rw [← Finset.mul_prod_erase S (fun q : ℕ => q-1) hz,
      ← Finset.mul_prod_erase S (fun q : ℕ => q) hz]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (z-1) hle)
      (Nat.mul_lt_mul_of_pos_right (show z-1 < z by omega) hpos)
  have loss : 3*(∏ q ∈ Q, (q-1)) + 6 ≤ 2*(∏ q ∈ Q, q) := by
    rw [← Finset.mul_prod_erase Q (fun q : ℕ => q-1) h3,
      ← Finset.mul_prod_erase Q (fun q : ℕ => q) h3]
    change 3*(2*(∏ q ∈ S, (q-1))) + 6 ≤ 2*(3*(∏ q ∈ S, q))
    omega
  have scaled := Nat.mul_le_mul_right v loss
  rw [Nat.add_mul, Nat.mul_assoc 3, Nat.mul_assoc 2, eq] at scaled
  apply (Nat.mul_lt_mul_right pu).mp
  rw [Nat.mul_assoc 3, Nat.mul_assoc 2]
  rcases gap with gap | gap <;> omega

lemma cross_error {A B T V u v : ℕ} (pu : 0 < u) (pv : 0 < v)
    (eq : V*v = 2*(T*u)) (gap : B*v = 2*(A*u)+1 ∨ B*v+1 = 2*(A*u)) :
    B*T ≤ A*V+T ∧ B*T ≤ A*V+V ∧ A*V ≤ B*T+V ∧ A*V ≤ B*T+T := by
  have cancel {c x y z : ℕ} (hc : 0 < c)
      (e : c*x = c*y+z ∨ c*x+z = c*y) : x ≤ y+z ∧ y ≤ x+z := by
    have hz : z ≤ c*z := Nat.le_mul_of_pos_left _ hc
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hc
      rw [Nat.mul_add]
      omega
    · apply Nat.le_of_mul_le_mul_left _ hc
      rw [Nat.mul_add]
      omega
  have scale (w : ℕ) :
      w*(B*v) = w*(2*(A*u))+w ∨ w*(B*v)+w = w*(2*(A*u)) := by
    rcases gap with h | h
    · left
      rw [h, Nat.mul_add, Nat.mul_one]
    · right
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, h]
  have et : T*(2*(A*u)) = v*(A*V) := by
    calc
      _ = A*(2*(T*u)) := by ac_rfl
      _ = _ := by rw [← eq]; ac_rfl
  have ev : V*(B*v) = (2*u)*(B*T) := by
    calc
      _ = B*(V*v) := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  have ht := scale T
  have hv := scale V
  rw [show T*(B*v) = v*(B*T) by ac_rfl, et] at ht
  rw [ev, show V*(2*(A*u)) = (2*u)*(A*V) by ac_rfl] at hv
  obtain ⟨bt, at'⟩ := cancel pv ht
  obtain ⟨bv, av⟩ := cancel (Nat.mul_pos (show 0 < 2 by decide) pu) hv
  exact ⟨bt, bv, av, at'⟩

lemma sep {P Q : Finset ℕ} (pP : ∀ p ∈ P, Nat.Prime p) (pQ : ∀ q ∈ Q, Nat.Prime q)
    (dis : Disjoint P Q) (ne : (P ∪ Q).Nonempty) :
    (∏ p ∈ P, (p-1))*(∏ q ∈ Q, q) ≠ (∏ q ∈ Q, (q-1))*(∏ p ∈ P, p) := by
  let m := (P ∪ Q).max' ne
  have hm : m ∈ P ∪ Q := Finset.max'_mem _ ne
  have prime (x : ℕ) (hx : x ∈ P ∪ Q) : Nat.Prime x :=
    (mem_union.mp hx).elim (pP x) (pQ x)
  have top (x : ℕ) (hx : x ∈ P ∪ Q) : x ≤ m := Finset.le_max' _ x hx
  have pm := prime m hm
  have avoid (A : Finset ℕ) (f : ℕ → ℕ) :
      (∀ a ∈ A, 0 < f a ∧ f a < m) → ¬ m ∣ ∏ a ∈ A, f a := by
    induction A using Finset.induction_on with
    | empty =>
      intro _ hd
      rw [prod_empty] at hd
      exact pm.not_dvd_one hd
    | @insert a A ha ih =>
      intro h hd
      rw [prod_insert ha] at hd
      rcases pm.dvd_mul.mp hd with d | d
      · obtain ⟨hl, hu⟩ := h a (mem_insert_self _ _)
        exact (not_le_of_gt hu) (Nat.le_of_dvd hl d)
      · exact ih (fun x hx => h x (mem_insert_of_mem hx)) d
  have side (A B : Finset ℕ) (sa : A ⊆ P ∪ Q) (sb : B ⊆ P ∪ Q)
      (ma : m ∈ A) (mb : m ∉ B) :
      (∏ a ∈ A, (a-1))*(∏ b ∈ B, b) ≠ (∏ b ∈ B, (b-1))*(∏ a ∈ A, a) := by
    intro eq
    have da : m ∣ ∏ a ∈ A, a := Finset.dvd_prod_of_mem (fun a : ℕ => a) ma
    have hd : m ∣ (∏ b ∈ B, (b-1))*(∏ a ∈ A, a) := dvd_mul_of_dvd_right da _
    rw [← eq] at hd
    rcases pm.dvd_mul.mp hd with d | d
    · refine avoid A (fun a => a-1) ?_ d
      intro a ha
      have ha2 := (prime a (sa ha)).two_le
      have ham := top a (sa ha)
      omega
    · refine avoid B (fun b => b) ?_ d
      intro b hb
      exact ⟨(prime b (sb hb)).pos, lt_of_le_of_ne (top b (sb hb)) (fun e => mb (e ▸ hb))⟩
  rcases mem_union.mp hm with hp | hq
  · exact side P Q subset_union_left subset_union_right hp (Finset.disjoint_left.mp dis hp)
  · exact (side Q P subset_union_right subset_union_left hq (Finset.disjoint_left.mp dis.symm hq)).symm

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

lemma below (U : Finset ℕ) : (∏ p ∈ U, (p - 1)) ≤ ∏ p ∈ U, p :=
  Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)

lemma force_step {S U : Finset ℕ} {L M : ℕ}
    (hs : ∀ p ∈ S, 1 < p) (hu : ∀ p ∈ U, 1 < p)
    (ne : S.Nonempty ∨ U.Nonempty) (lt : M < L)
    (h₁ : L*(∏ p ∈ S, (p-1))*(∏ q ∈ U, q) ≤
      M*(∏ p ∈ S, p)*(∏ q ∈ U, (q-1)) + L*(∏ p ∈ S, (p-1)))
    (h₂ : L*(∏ p ∈ S, (p-1))*(∏ q ∈ U, q) ≤
      M*(∏ p ∈ S, p)*(∏ q ∈ U, (q-1)) + M*(∏ q ∈ U, (q-1))) :
    ∃ z ∈ S, (∀ p ∈ S, z ≤ p) ∧ (L-M)*z ≤ S.card*L + M := by
  let B := ∏ q ∈ U, q
  let V := ∏ q ∈ U, (q-1)
  have pos (q : ℕ) (hq : q ∈ U) : 0 < q := lt_trans Nat.zero_lt_one (hu q hq)
  have hB : 0 < B := Finset.prod_pos pos
  have nonempty : S.Nonempty := by
    by_contra hn
    obtain ⟨q, hq⟩ := ne.resolve_left hn
    have empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [empty, prod_empty, mul_one] at h₁
    change L*B ≤ M*V + L at h₁
    have hV : 0 < V := Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (hu p hp)
    have strict : V < B := by
      have hpos : 0 < ∏ p ∈ U.erase q, p :=
        Finset.prod_pos fun p hp => pos p (mem_of_mem_erase hp)
      unfold V B
      rw [← mul_prod_erase U (fun p : ℕ => p-1) hq, ← mul_prod_erase U (fun p : ℕ => p) hq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (q-1) (below (U.erase q)))
        (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (pos q hq) (by decide : 0 < 1)) hpos)
    have lower := Nat.mul_le_mul_left L (Nat.succ_le_of_lt strict)
    rw [Nat.mul_succ] at lower
    have gap := Nat.mul_lt_mul_of_pos_right lt hV
    omega
  let z := S.min' nonempty
  have hm : z ∈ S := Finset.min'_mem S nonempty
  have hl : ∀ p ∈ S, z ≤ p := fun p hp => Finset.min'_le S p hp
  refine ⟨z, hm, hl, ?_⟩
  let A := ∏ p ∈ S, p
  let T := ∏ p ∈ S, (p-1)
  have hA : 0 < A := Finset.prod_pos fun p hp => lt_trans Nat.zero_lt_one (hs p hp)
  have hzA : z ≤ A := Nat.le_of_dvd hA (Finset.dvd_prod_of_mem (fun p : ℕ => p) hm)
  have bound : L*T ≤ M*A + M := by
    apply Nat.le_of_mul_le_mul_right _ hB
    calc
      L*T*B ≤ M*A*V + M*V := h₂
      _ = (M*A+M)*V := (add_mul _ _ _).symm
      _ ≤ (M*A+M)*B := Nat.mul_le_mul_left _ (below U)
  have loss : z*A ≤ z*T + S.card*A := missing S z hl
  have scaled : L*z ≤ S.card*L + M + M*z := by
    apply Nat.le_of_mul_le_mul_right _ hA
    linarith only [Nat.mul_le_mul_left L loss, Nat.mul_le_mul_left z bound,
      Nat.mul_le_mul_left M hzA]
  have sub : (L-M)*z + M*z = L*z := by rw [← add_mul, Nat.sub_add_cancel lt.le]
  omega

set_option maxHeartbeats 800000 in
lemma min_table {r s u v : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 7 < s) (hi : s < 36)
    (ov : ¬ 2 ∣ v) (dv : v ∣ 24*(s-1))
    (h : (r-1)*v = 24*(s-1)*u)
    (gap : 3*r*v = 2*(35*s*u)+1 ∨ 3*r*v+1 = 2*(35*s*u)) :
    35*s*u = 1085 ∧ 3*r*v = 2169 := by
  have cop : v.Coprime 8 := (Nat.prime_two.coprime_iff_not_dvd.mpr ov).symm.pow_right 3
  rw [show 24*(s-1) = 8*(3*(s-1)) by ring] at dv
  have d := cop.dvd_of_dvd_mul_left dv
  have b : v < 103 := by have := Nat.le_of_dvd (by omega) d; omega
  have e : r*v + 24*u = 24*s*u + v := by
    have e1 : (r-1)*v + v = r*v := by
      have := hr.pos
      rw [← Nat.succ_mul, show (r-1).succ = r by omega]
    have e2 : 24*s*u = 24*(s-1)*u + 24*u := by
      rw [show 24*s = 24*(s-1)+24 by omega, Nat.add_mul]
    rw [← e1, e2, h]
    omega
  have divs : 2*(36-s) ∣ 3*v-1 ∨ 2*(36-s) ∣ 3*v+1 := by
    have e3 : (36-s)*u + s*u = 36*u := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    simp only [Nat.mul_assoc] at e gap
    rcases gap with g | g
    · exact .inl ⟨u, by rw [Nat.mul_assoc]; omega⟩
    · exact .inr ⟨u, by rw [Nat.mul_assoc]; omega⟩
  have ps : ∀ i : Fin 36, i.val.Prime → 7 < i.val →
      i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide
  have tab : ∀ i : Fin 103, ¬ 2 ∣ i.val → i.val ∣ 3*(s-1) →
      (2*(36-s) ∣ 3*i.val-1 ∨ 2*(36-s) ∣ 3*i.val+1) →
      s=31 ∧ i.val=3 := by
    have choices : s=11 ∨ s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=29 ∨ s=31 := ps ⟨s,hi⟩ hs lo
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨rfl, rfl⟩ : s = 31 ∧ v = 3 := tab ⟨v,b⟩ ov d divs
  simp only [Nat.reduceSub, Nat.reduceMul] at h gap ⊢
  omega

set_option maxRecDepth 2000 in
lemma min_check {a b : ℕ} (h : a = 1085 ∧ b = 2169) :
    (4*a+b).totient ≠ 2*(2*b-a).totient := by
  have hp : (2*b-a).Prime := by
    have check : ∀ i : Fin 58, 2 ≤ i.val → (2*b-a) % i.val ≠ 0 := by
      rcases h with ⟨rfl, rfl⟩
      decide
    by_contra bad
    have hs := Nat.minFac_sq_le_self (by omega : 0 < 2*b-a) bad
    have small : (2*b-a).minFac < 58 := by
      by_contra! large
      have lower := Nat.mul_le_mul large large
      rw [pow_two] at hs
      omega
    have h2 := (Nat.minFac_prime (by omega : 2*b-a ≠ 1)).two_le
    exact check ⟨_, small⟩ h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
  rw [Nat.totient_prime hp, show 4*a+b = 23*283 by omega,
    Nat.totient_mul (show Nat.Coprime 23 283 by decide),
    Nat.totient_prime (show Nat.Prime 23 by decide),
    Nat.totient_prime (show Nat.Prime 283 by decide)]
  rcases h with ⟨rfl, rfl⟩
  decide

lemma cut_prod {P X : Finset ℕ} (h : X ⊆ P) (f : ℕ → ℕ) :
    (∏ p ∈ P, f p) = (∏ p ∈ X, f p)*(∏ p ∈ P \ X, f p) := by
  rw [Nat.mul_comm, Finset.prod_sdiff h]

lemma cut_ne {P Q X Y : Finset ℕ} (h : X ≠ P ∨ Y ≠ Q)
    (hx : X ⊆ P) (hy : Y ⊆ Q) :
    (P \ X).Nonempty ∨ (Q \ Y).Nonempty := by
  have aux {A B : Finset ℕ} (sub : A ⊆ B) (ne : A ≠ B) : (B \ A).Nonempty := by
    by_contra empty
    apply ne
    ext p
    refine ⟨fun hp => sub hp, ?_⟩
    intro hp
    by_contra hn
    exact empty ⟨p, Finset.mem_sdiff.mpr ⟨hp, hn⟩⟩
  exact h.imp (aux hx) (aux hy)

lemma one_side {P Q X Y : Finset ℕ}
    (hp : ∀ p ∈ P, 1 < p) (hq : ∀ q ∈ Q, 1 < q)
    (hx : X ⊆ P) (hy : Y ⊆ Q) (ne : X ≠ P ∨ Y ≠ Q)
    (h₁ : (∏ q ∈ Q, q)*(∏ p ∈ P, (p-1)) ≤
      (∏ p ∈ P, p)*(∏ q ∈ Q, (q-1)) + (∏ p ∈ P, (p-1)))
    (h₂ : (∏ q ∈ Q, q)*(∏ p ∈ P, (p-1)) ≤
      (∏ p ∈ P, p)*(∏ q ∈ Q, (q-1)) + (∏ q ∈ Q, (q-1))) :
    let L := (∏ q ∈ Y, q)*(∏ p ∈ X, (p-1))
    let M := (∏ p ∈ X, p)*(∏ q ∈ Y, (q-1))
    M < L → ∃ z ∈ P \ X, (∀ p ∈ P \ X, z ≤ p) ∧ (L-M)*z ≤ (P \ X).card*L + M := by
  intro L M lt
  have eL : (∏ q ∈ Q, q)*(∏ p ∈ P, (p-1)) =
      L*(∏ p ∈ P \ X, (p-1))*(∏ q ∈ Q \ Y, q) := by
    rw [cut_prod hy (fun q => q), cut_prod hx (fun p => p-1)]
    unfold L
    ac_rfl
  have eM : (∏ p ∈ P, p)*(∏ q ∈ Q, (q-1)) =
      M*(∏ p ∈ P \ X, p)*(∏ q ∈ Q \ Y, (q-1)) := by
    rw [cut_prod hx (fun p => p), cut_prod hy (fun q => q-1)]
    unfold M
    ac_rfl
  rw [eL, eM] at h₁ h₂
  apply force_step (fun p h => hp p (mem_sdiff.mp h).1)
    (fun q h => hq q (mem_sdiff.mp h).1) (cut_ne ne hx hy) lt
  · apply le_trans h₁
    apply Nat.add_le_add_left
    unfold L
    rw [cut_prod hx (fun p => p-1), Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun q h =>
      lt_trans Nat.zero_lt_one (hq q (hy h)))
  · apply le_trans h₂
    apply Nat.add_le_add_left
    unfold M
    rw [cut_prod hy (fun q => q-1), Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun p h =>
      lt_trans Nat.zero_lt_one (hp p (hx h)))

-- The sign decides which side needs another prime, even if the two
-- partial supports have not been built in the same increasing order.
lemma adaptive {P Q : Finset ℕ} {u v : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q)
    (dis : Disjoint P Q) (pu : 0 < u) (pv : 0 < v)
    (eq : (∏ q ∈ Q, (q-1))*v = 2*((∏ p ∈ P, (p-1))*u))
    (gap : (∏ q ∈ Q, q)*v = 2*((∏ p ∈ P, p)*u)+1 ∨
      (∏ q ∈ Q, q)*v+1 = 2*((∏ p ∈ P, p)*u)) :
    ∀ X ⊆ P, ∀ Y ⊆ Q, 3 ∈ Y → X ≠ P ∨ Y ≠ Q →
    let L := (∏ q ∈ Y, q)*(∏ p ∈ X, (p-1))
    let M := (∏ p ∈ X, p)*(∏ q ∈ Y, (q-1))
    (M < L ∧ ∃ z ∈ P \ X, (∀ p ∈ P \ X, z ≤ p) ∧ (L-M)*z ≤ (P \ X).card*L + M) ∨
    (L < M ∧ ∃ z ∈ Q \ Y, (∀ q ∈ Q \ Y, z ≤ q) ∧ (M-L)*z ≤ (Q \ Y).card*M + L) := by
  intro X hx Y hy h3 ne L M
  have xp : ∀ p ∈ P, 1 < p := fun p h => (hp p h).1.one_lt
  have yq : ∀ q ∈ Q, 1 < q := fun q h => (hq q h).1.one_lt
  have nd : Disjoint X Y := dis.mono hx hy
  have diff : L ≠ M := by
    have e := sep (P := X) (Q := Y) (fun p h => (hp p (hx h)).1)
      (fun q h => (hq q (hy h)).1) nd ⟨3, mem_union_right _ h3⟩
    unfold L M
    rw [Nat.mul_comm (∏ q ∈ Y, q), Nat.mul_comm (∏ p ∈ X, p)]
    exact e
  obtain ⟨t₁, v₁, v₂, t₂⟩ := cross_error pu pv eq gap
  rcases lt_or_gt_of_ne diff with h | h
  · exact .inr ⟨h, one_side yq xp hy hx ne.symm v₂ t₂ h⟩
  · exact .inl ⟨h, one_side xp yq hx hy ne t₁ v₁ h⟩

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

lemma other_check {a b : ℕ} (h : a = 2275 ∧ b = 4551) :
    (4*a+b).totient ≠ 2*(2*b-a).totient := by
  have hp : (2*b-a).Prime := by
    have check : ∀ i : Fin 83, 2 ≤ i.val → (2*b-a) % i.val ≠ 0 := by
      rcases h with ⟨rfl, rfl⟩
      decide
    by_contra bad
    have hs := Nat.minFac_sq_le_self (by omega : 0 < 2*b-a) bad
    have small : (2*b-a).minFac < 83 := by
      by_contra! large
      have lower := Nat.mul_le_mul large large
      rw [pow_two] at hs
      omega
    have h2 := (Nat.minFac_prime (by omega : 2*b-a ≠ 1)).two_le
    exact check ⟨_, small⟩ h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
  rw [Nat.totient_prime hp, show 4*a+b = 11*17*73 by omega,
    Nat.totient_mul (show Nat.Coprime (11*17) 73 by decide),
    Nat.totient_mul (show Nat.Coprime 11 17 by decide),
    Nat.totient_prime (show Nat.Prime 11 by decide),
    Nat.totient_prime (show Nat.Prime 17 by decide),
    Nat.totient_prime (show Nat.Prime 73 by decide)]
  rcases h with ⟨rfl, rfl⟩
  decide

lemma budget {P : Finset ℕ} {u v T : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hu : ¬ 2 ∣ u) (eq : (∏ p ∈ P, (p-1))*v = T*u)
    (X : Finset ℕ) (hx : X ⊆ P) (n : ℕ) (dn : n ∣ (∏ p ∈ X, (p-1)))
    (co : n.Coprime u) : 2^(P \ X).card*n ∣ T := by
  have even : (∏ _p ∈ P \ X, (2 : ℕ)) ∣ ∏ p ∈ P \ X, (p-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p h
    obtain ⟨pr, big⟩ := hp p (Finset.mem_sdiff.mp h).1
    have odd : ¬ 2 ∣ p := by
      intro d
      rcases (Nat.dvd_prime pr).mp d with e | e <;> omega
    omega
  rw [Finset.prod_const] at even
  have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hu).pow_left (P \ X).card
  apply (c2.mul_left co).dvd_of_dvd_mul_right
  rw [← eq, cut_prod hx (fun p : ℕ => p-1), Nat.mul_comm (2^(P \ X).card) n]
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul dn even) _

lemma large_right {P Q : Finset ℕ} {s : ℕ} (h3 : 3 ∈ Q) (hc : 3 ≤ Q.card)
    (lo : 7 < s) (ha : (∏ p ∈ P, p) = 35*s) (ht : (∏ p ∈ P, (p-1)) = 24*(s-1))
    (rule : ∀ X ⊆ P, ∀ Y ⊆ Q, 3 ∈ Y → X ≠ P ∨ Y ≠ Q →
        let L := (∏ q ∈ Y, q)*(∏ p ∈ X, (p-1))
        let M := (∏ p ∈ X, p)*(∏ q ∈ Y, (q-1))
        (M < L ∧ ∃ z ∈ P \ X, (∀ p ∈ P \ X, z ≤ p) ∧ (L-M)*z ≤ (P \ X).card*L + M) ∨
        (L < M ∧ ∃ z ∈ Q \ Y, (∀ q ∈ Q \ Y, z ≤ q) ∧ (M-L)*z ≤ (Q \ Y).card*M + L)) :
    ∀ q ∈ Q, q = 3 ∨ s < q := by
  intro q hq
  by_cases e : q = 3
  · exact .inl e
  right
  have sub : ({3,q} : Finset ℕ) ⊆ Q := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have diff : ({3,q} : Finset ℕ) ≠ Q := by
    have c : ({3,q} : Finset ℕ).card = 2 := by simp [Ne.symm e]
    intro bad
    rw [bad] at c
    omega
  have c := rule P (Finset.Subset.refl P) {3,q} sub (by simp) (.inr diff)
  have lt : 3*q*(24*(s-1)) < 35*s*(2*(q-1)) := by
    rcases c with ⟨_,z,hz,_⟩ | ⟨lt,_⟩
    · exact False.elim ((mem_sdiff.mp hz).2 (mem_sdiff.mp hz).1)
    · rw [ha, ht, prod_insert (by simp [Ne.symm e] : 3 ∉ ({q} : Finset ℕ)),
        prod_insert (by simp [Ne.symm e] : 3 ∉ ({q} : Finset ℕ)), prod_singleton,
        prod_singleton] at lt
      exact lt
  have hq1 : 0 < q := by
    by_contra! h
    simp [show q = 0 by omega] at lt
  have es : s-1+1 = s := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 7) lo.le)
  have eq : q-1+1 = q := Nat.sub_add_cancel hq1
  by_contra! bad
  have h0 := Nat.mul_le_mul_right q (show 1 ≤ s-1 by omega)
  linarith only [lt, congrArg (· * q) es, congrArg (s * ·) eq, h0, bad]

set_option maxHeartbeats 800000 in
lemma three_mult {v s b : ℕ} (dv : v ∣ 24*(s-1)) (lo : 7 < s) (hi : s < 36)
    (ov : ¬ 2 ∣ v) (db : v ∣ b) (pb : 0 < b)
    (sup : ∀ q ∈ b.primeFactors, q = 3 ∨ s < q) (hs : s.Prime) :
    v = 1 ∨ v = 3 ∨ v = 9 ∨ v = 27 := by
  have cop : v.Coprime 8 := (Nat.prime_two.coprime_iff_not_dvd.mpr ov).symm.pow_right 3
  rw [show 24*(s-1) = 8*(3*(s-1)) by ring] at dv
  have d := cop.dvd_of_dvd_mul_left dv
  have bound : v < 103 := by have := Nat.le_of_dvd (by omega) d; omega
  have no_large (q : ℕ) (hq : q.Prime) (gt : 3 < q) : ¬ q ∣ v := by
    intro hd
    have alt := sup q (hq.mem_primeFactors (hd.trans db) pb.ne')
    rcases hq.dvd_mul.mp (hd.trans d) with h3 | h1
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
    · have := Nat.le_of_dvd (by omega : 0 < s-1) h1
      omega
  have ps : ∀ i : Fin 36, i.val.Prime → 7 < i.val →
      i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide
  have tab : ∀ i : Fin 103, ¬ 2 ∣ i.val → i.val ∣ 3*(s-1) →
      ¬ 5 ∣ i.val → ¬ 7 ∣ i.val → ¬ 11 ∣ i.val →
      i.val = 1 ∨ i.val = 3 ∨ i.val = 9 ∨ i.val = 27 := by
    have choices : s=11 ∨ s=13 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=29 ∨ s=31 := ps ⟨s,hi⟩ hs lo
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact tab ⟨v,bound⟩ ov d (no_large 5 (by decide) (by decide))
    (no_large 7 (by decide) (by decide)) (no_large 11 (by decide) (by decide))

lemma cap_right {n s : ℕ} (hs : s.Prime) (lo : 7 < s) (hi : s < 36)
    (dvd : 2^n ∣ 2*(24*(s-1))) :
    n ≤ 8 ∧ (7 ≤ n → s = 17) ∧ (6 ≤ n → s = 13 ∨ s = 17 ∨ s = 29) := by
  have lower (j : ℕ) (h : j ≤ n) : 2^j ∣ 2*(24*(s-1)) := (pow_dvd_pow 2 h).trans dvd
  have test : ∀ i : Fin 36, i.val.Prime → 7 < i.val →
      (¬ 2^9 ∣ 2*(24*(i.val-1))) ∧ (2^7 ∣ 2*(24*(i.val-1)) → i.val = 17) ∧
      (2^6 ∣ 2*(24*(i.val-1)) → i.val = 13 ∨ i.val = 17 ∨ i.val = 29) := by
    decide
  obtain ⟨nine, seven, six⟩ := test ⟨s, hi⟩ hs lo
  refine ⟨?_, fun h => seven (lower 7 h), fun h => six (lower 6 h)⟩
  by_contra! h
  exact nine (lower 9 (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H3_R1.H2 := by
  intro small large P Q hp hq dis h3 pc qc T V g a b ha hb gap
  let u := V/g
  let v := (2*T)/g
  have pp (p : ℕ) (hm : p ∈ P) : p.Prime ∧ 3 < p := by
    obtain ⟨pr, gt⟩ := hp p hm
    have ne : p ≠ 3 := fun e => Finset.disjoint_left.mp dis hm (e.symm ▸ h3)
    exact ⟨pr, by omega⟩
  have ht : 0 < T := Finset.prod_pos fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt
  have hv : 0 < V := Finset.prod_pos fun q h => Nat.sub_pos_of_lt (hq q h).1.one_lt
  obtain ⟨eq, du, pu, pv⟩ := scaled ht hv
  change V*v = 2*(T*u) at eq
  change u ∣ V at du
  change 0 < u at pu
  change 0 < v at pv
  have pa : 0 < a := Nat.mul_pos (Finset.prod_pos fun p h => (hp p h).1.pos) pu
  have pb : 0 < b := Nat.mul_pos (Finset.prod_pos fun q h => (hq q h).1.pos) pv
  have ou := odd_aux hp ha pa (show u ∣ a from dvd_mul_left _ _)
  have ov := odd_aux hq hb pb (show v ∣ b from dvd_mul_left _ _)
  have dv : v ∣ T := by
    have dt : v ∣ 2*T := ⟨g, (Nat.div_mul_cancel (Nat.gcd_dvd_left (2*T) V)).symm⟩
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr ov).symm.dvd_of_dvd_mul_left dt
  have cnt : 2^(P.card+1) ∣ V := (capacity (P := P) ou ov eq _).mpr (card_dvd hp)
  have cnt' : 2^Q.card ∣ 2*T := by
    apply (capacity (P := P) ou ov eq _).mp
    have d := card_dvd hq
    rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at d
    exact d
  have rule := adaptive hp hq dis pu pv eq gap
  have density := density_bound (P := P) hq h3 qc pu pv eq gap
  have chargeQ := budget hq ou (show V*v = 2*T*u by rw [eq, Nat.mul_assoc])
  have chargeP := budget hp ov (show T*(2*u) = V*v by rw [eq]; ac_rfl)
  by_cases three : P.card = 3
  · obtain ⟨s, ps, lo, hi, es⟩ := triple pp three density
    have pr := q_products lo
    have et : T = 24*(s-1) := by unfold T; rw [es]; exact pr.2
    have ea : (∏ p ∈ P, p) = 35*s := by rw [es]; exact pr.1
    have d : v ∣ 24*(s-1) := et ▸ dv
    by_cases two : Q.card = 2
    · obtain ⟨r, hr, _, _, er, ev⟩ := pair_of_two hq h3 two
      have prod : (r-1)*v = 24*(s-1)*u := by
        change V = 2*(r-1) at ev
        rw [et,ev, Nat.mul_assoc 2] at eq
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq
      have aa : a = 35*s*u := congrArg (· * u) ea
      have bb : b = 3*r*v := congrArg (· * v) er
      rw [aa,bb] at gap ⊢
      exact min_check (min_table hr ps lo hi ov d prod gap)
    have cq : 3 ≤ Q.card := by omega
    have sup := large_right h3 cq lo ea et rule
    have pow3 := three_mult d lo hi ov (show v ∣ b from dvd_mul_left _ _) pb
      (by rw [hb]; exact sup) ps
    obtain ⟨cap, seven, six⟩ := cap_right (n := Q.card) ps lo hi (et ▸ cnt')
    exact other_check (small P Q pp hq dis h3 three cq cap s ps lo hi es sup seven six
      density cnt' cnt rule u v pu pv ou ov du dv eq chargeQ chargeP pow3 ha hb gap)
  · exact large P Q pp hq dis h3 (by omega) qc density cnt' cnt rule
      u v pu pv ou ov du dv eq chargeQ chargeP ha hb gap

end OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1
