import OMAReductions.R_oeis_a318988_R2_H3_R1

-- Reduction oeis-a318988.R2.H3.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H2
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/373029
-- For each support size r the two tests are finite. The next prime
-- is at most (number remaining + 3) times the product of smaller primes.
-- The count of remaining primes includes the one being bounded.
-- The equal totients determine all exponents. Both tests remain open.

namespace OMA.R_oeis_a318988_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, ∀ P Q : Finset ℕ,
    (∀ p ∈ P, p.Prime) → (∀ q ∈ Q, q.Prime) → Disjoint P Q → 2 ∈ Q →
    let S := P ∪ Q
    S.card = r → (∀ p ∈ S, p ≤ (r+3)^(2^r-1)) →
    (∀ p ∈ S, p ≤ ((S.filter (p ≤ ·)).card + 3) * ∏ q ∈ S.filter (· < p), q) →
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    let g := Nat.gcd T V
    let O := (∏ p ∈ P, p) * (V/g)
    let E := (∏ q ∈ Q, q) * (T/g)
    O.primeFactors = P → E.primeFactors = Q → 4 ∣ E →
    (E = O+3 ∨ E = O+1) →
    let k := if E = O+1 then 3*O else O
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i/3 else i)
    5 < k → k % 4 = 1 → F (k+4) ≠ 2 * F (k+1)

def H2 : Prop :=
  ∀ r : ℕ, ∀ P Q : Finset ℕ,
    (∀ p ∈ P, p.Prime) → (∀ q ∈ Q, q.Prime) → Disjoint P Q → 2 ∈ Q →
    let S := P ∪ Q
    S.card = r → (∀ p ∈ S, p ≤ (r+3)^(2^r-1)) →
    (∀ p ∈ S, p ≤ ((S.filter (p ≤ ·)).card + 3) * ∏ q ∈ S.filter (· < p), q) →
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    let g := Nat.gcd T V
    let O := (∏ p ∈ P, p) * (V/g)
    let E := (∏ q ∈ Q, q) * (T/g)
    O.primeFactors = P → E.primeFactors = Q → 4 ∣ E →
    (O = E+3 ∨ O = E+1) →
    let k := if O = E+1 then 3*O-4 else O-4
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i/3 else i)
    5 < k → k % 4 = 3 → F k ≠ 2 * F (k+3)

open Finset Nat
open OMA.R_oeis_a318988_R2_H3_R1 (endpoints quad strip_pos)

lemma odd_gap (k : ℕ) (hk : 5 < k) (odd : k % 2 = 1) :
    let s := fun i : ℕ => if 3 ∣ i then i / 3 else i
    let O := if k % 4 = 1 then s k else s (k+4)
    let E := if k % 4 = 1 then s (k+3) else s (k+1)
    0 < O ∧ 0 < E ∧ O.Coprime E ∧ ¬ 2 ∣ O ∧ 4 ∣ E ∧
      ((k % 4 = 1 ∧ ((k = O ∧ E = O+3) ∨ (k = 3*O ∧ E = O+1))) ∨
       (k % 4 = 3 ∧ ((k+4 = O ∧ O = E+3) ∨ (k+4 = 3*O ∧ O = E+1)))) := by
  have gap (a b : ℕ) (h : b = a+1 ∨ (b = a+3 ∧ ¬ 3 ∣ a)) : Nat.Coprime a b := by
    rcases h with e | ⟨e, ha⟩
    · rw [e]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
    · rw [e]
      apply Nat.coprime_self_add_right.mpr
      have hd : Nat.gcd a 3 ∣ 3 := Nat.gcd_dvd_right a 3
      rcases (Nat.dvd_prime (show Nat.Prime 3 by decide)).mp hd with h1 | h3
      · exact h1
      · have hleft := Nat.gcd_dvd_left a 3
        rw [h3] at hleft
        exact (ha hleft).elim
  dsimp only
  by_cases h : k % 4 = 1
  · rw [if_pos h, if_pos h]
    by_cases ht : 3 ∣ k
    · rw [if_pos ht, if_pos (show 3 ∣ k+3 by omega)]
      exact ⟨by omega, by omega, gap _ _ (Or.inl (by omega)), by omega, by omega,
        Or.inl ⟨h, Or.inr ⟨by omega, by omega⟩⟩⟩
    · rw [if_neg ht, if_neg (show ¬ 3 ∣ k+3 by omega)]
      exact ⟨by omega, by omega, gap _ _ (Or.inr ⟨rfl, ht⟩), by omega, by omega,
        Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩⟩
  · have h' : k % 4 = 3 := by omega
    rw [if_neg h, if_neg h]
    by_cases ht : 3 ∣ k+4
    · rw [if_pos ht, if_pos (show 3 ∣ k+1 by omega)]
      exact ⟨by omega, by omega, (gap ((k+1)/3) ((k+4)/3) (Or.inl (by omega))).symm,
        by omega, by omega, Or.inr ⟨h', Or.inr ⟨by omega, by omega⟩⟩⟩
    · have h1 : ¬ 3 ∣ k+1 := by omega
      rw [if_neg ht, if_neg h1]
      exact ⟨by omega, by omega, (gap (k+1) (k+4) (Or.inr ⟨by omega, h1⟩)).symm,
        by omega, by omega, Or.inr ⟨h', Or.inl ⟨rfl, by omega⟩⟩⟩

lemma odd_pair (k : ℕ) (hk : 5 < k) (odd : k % 2 = 1) :
    let s := fun i : ℕ => if 3 ∣ i then i / 3 else i
    let O := if k % 4 = 1 then s k else s (k+4)
    let E := if k % 4 = 1 then s (k+3) else s (k+1)
    let V := if k % 4 = 1 then s (k+4) else s k
    let U := if k % 4 = 1 then s (k+1) else s (k+3)
    let x := if k % 3 = 1 then k * (k+4) else k * (k+4) / 3
    let y := x + (if k % 3 = 1 then 3 else 1)
    (if k % 4 = 3 then 2 else 1) * (s (k+3)).totient = (s k).totient →
      x.totient = y.totient →
      O.totient = E.totient ∧ V.totient = 2 * U.totient := by
  intro s O E V U x y h he
  have hs : ∀ i, s i = if 3 ∣ i then i / 3 else i := fun _ => rfl
  have ho : ¬ 2 ∣ k := by omega
  have hev : 2 ∣ k+1 := by omega
  have out := endpoints s hs k (d := 4) (Or.inr rfl)
  have mid := endpoints s hs (k+1) (d := 2) (Or.inl rfl)
  change totient (s (k+1) * s (k+3)) =
    (if 2 ∣ k+1 then 2 else 1) * (totient (s (k+1)) * totient (s (k+3))) at mid
  obtain ⟨xo, xm⟩ := quad s hs k
  rw [xo, if_neg ho, one_mul] at out
  rw [xm, if_pos hev] at mid
  have eq : totient (s k) * totient (s (k+4)) =
      2 * (totient (s (k+1)) * totient (s (k+3))) :=
    out.symm.trans (he.trans mid)
  have pos := strip_pos s hs (i := k) (by omega)
  by_cases a : k % 4 = 1
  · have b : k % 4 ≠ 3 := by omega
    rw [if_neg b, one_mul] at h
    simp only [O, E, V, U, if_pos a]
    refine ⟨h.symm, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [eq, h]
    ac_rfl
  · have b : k % 4 = 3 := by omega
    rw [if_pos b] at h
    simp only [O, E, V, U, if_neg a]
    refine ⟨?_, h.symm⟩
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [eq, ← h]
    ac_rfl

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

-- Estimate the loss of density from primes at least z, using integers only.
lemma cut_bound (a z r : ℕ) (h : (a.primeFactors.filter (z ≤ ·)).card ≤ r) :
    let P := a.primeFactors.filter (· < z)
    let A := ∏ p ∈ P, p
    let T := ∏ p ∈ P, (p-1)
    z * (a*T) ≤ z * (A*a.totient) + r * (a*A) ∧ A*a.totient ≤ a*T := by
  intro P A T
  let U := a.primeFactors.filter (z ≤ ·)
  let M := ∏ p ∈ U, p
  let N := ∏ p ∈ U, (p-1)
  have hM : 0 < M := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have split : a.primeFactors = P ∪ U := by
    ext p
    simp only [P, U, mem_union, mem_filter]
    constructor
    · intro hp
      exact (lt_or_ge p z).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)
    · exact fun h => h.elim And.left And.left
  have dis : Disjoint P U := by
    rw [Finset.disjoint_left]
    exact fun p hp hq => (not_lt.mpr (mem_filter.mp hq).2) (mem_filter.mp hp).2
  have e := Nat.totient_mul_prod_primeFactors a
  rw [split, Finset.prod_union dis, Finset.prod_union dis] at e
  have cross : A * a.totient * M = a * T * N := by
    change a.totient * (A*M) = a * (T*N) at e
    rw [mul_comm A, mul_assoc a.totient, e, mul_assoc]
  have sub : T ≤ A := below P
  have lb : N ≤ M := below U
  have loss : z*M ≤ z*N + r*M :=
    (missing U z (fun _ hp => (mem_filter.mp hp).2)).trans
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right M h))
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hM
    calc
      _ = a*T*(z*M) := by ring
      _ ≤ a*T*(z*N + r*M) := Nat.mul_le_mul_left _ loss
      _ = z * (a*T*N) + r * (a*T) * M := by ring
      _ ≤ z * (A*a.totient*M) + r * (a*A) * M := by
        rw [cross]
        exact Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r (Nat.mul_le_mul_left a sub)))
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right _ hM
    rw [cross]
    exact Nat.mul_le_mul_left _ lb

lemma compare_gap (a b A B T V z r : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hgap : b ≤ a + 3) (hz : z ≤ a ∨ z ≤ b) (eq : a.totient = b.totient)
    (h : z * (a * T) ≤ z * (A * a.totient) + r * (a * A))
    (h' : B * b.totient ≤ b * V) (hne : B * T > A * V) :
    z ≤ (r + 3) * (A * B) := by
  have hsmall : z * a.totient ≤ a * b := by
    rcases hz with hza | hzb
    · rw [eq]
      exact Nat.mul_le_mul hza (Nat.totient_le b)
    · rw [Nat.mul_comm a b]
      exact Nat.mul_le_mul hzb (Nat.totient_le a)
  have hdiff : z * a.totient * b ≤ z * b.totient * a + 3 * (a * b) := by
    calc
      z * a.totient * b ≤ z * a.totient * (a + 3) := Nat.mul_le_mul_left _ hgap
      _ = z * a.totient * a + 3 * (z * a.totient) := by ring
      _ ≤ z * a.totient * a + 3 * (a * b) :=
        Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 3 hsmall)
      _ = z * b.totient * a + 3 * (a * b) := by rw [eq]
  have hunit : A * V + 1 ≤ B * T := Nat.succ_le_of_lt hne
  have scaled : (a * b) * z ≤ (a * b) * ((r + 3) * (A * B)) := by
    linarith only [Nat.mul_le_mul_left (a * b * z) hunit,
      Nat.mul_le_mul_left (b * B) h, Nat.mul_le_mul_left (A * B) hdiff,
      Nat.mul_le_mul_left (z * a * A) h']
  exact Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos ha hb)

-- The smaller primes already separate the two densities. An unbounded
-- next prime would leave too little room to reach a collision.
lemma next_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (eq : a.totient = b.totient) (da : a ≤ b+3) (db : b ≤ a+3) (two : 2 ∣ b) :
    let S := a.primeFactors ∪ b.primeFactors
    ∀ z ∈ S, z ≤ ((S.filter (z ≤ ·)).card + 3) * ∏ p ∈ S.filter (· < z), p := by
  intro S z hz
  let r := (S.filter (z ≤ ·)).card
  let P := a.primeFactors.filter (· < z)
  let Q := b.primeFactors.filter (· < z)
  have both : S.filter (· < z) = P ∪ Q := by
    ext p
    simp only [S, P, Q, mem_filter, mem_union, or_and_right]
  have dis : Disjoint P Q :=
    ((Nat.disjoint_primeFactors ha.ne' hb.ne').mpr co).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have big : z ≤ a ∨ z ≤ b := by
    rcases Finset.mem_union.mp hz with h | h
    · exact Or.inl (Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors h))
    · exact Or.inr (Nat.le_of_dvd hb (Nat.dvd_of_mem_primeFactors h))
  rw [both, Finset.prod_union dis]
  by_cases ne : (P ∪ Q).Nonempty
  · have d := sep (P := P) (Q := Q)
      (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) dis ne
    have ax := cut_bound a z r (Finset.card_le_card (by
      intro p hp
      obtain ⟨e, f⟩ := Finset.mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_union.mpr (Or.inl e), f⟩))
    have bx := cut_bound b z r (Finset.card_le_card (by
      intro p hp
      obtain ⟨e, f⟩ := Finset.mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_union.mpr (Or.inr e), f⟩))
    rcases lt_or_gt_of_ne d with lt | gt
    · rw [mul_comm (∏ p ∈ P, p) (∏ q ∈ Q, q)]
      exact compare_gap b a _ _ _ _ z r hb ha da big.symm eq.symm bx.1 ax.2
        (by rw [mul_comm, mul_comm (∏ q ∈ Q, q)]; exact lt)
    · exact compare_gap a b _ _ _ _ z r ha hb db big eq ax.1 bx.2
        (by rw [mul_comm, mul_comm (∏ p ∈ P, p)]; exact gt)
  · have emp := not_nonempty_iff_eq_empty.mp ne
    have small : z ≤ 2 := by
      by_contra! h
      exact ne ⟨2, mem_union.mpr (Or.inr
        (mem_filter.mpr ⟨Nat.prime_two.mem_primeFactors two hb.ne', h⟩))⟩
    rw [← Finset.prod_union dis, emp, prod_empty, mul_one]
    omega

lemma grow (S : Finset ℕ) (C : ℕ) (hc : 1 ≤ C)
    (h : ∀ p ∈ S, p ≤ C * ∏ q ∈ S.filter (· < p), q) :
    (∏ p ∈ S, p) ≤ C ^ (2 ^ S.card - 1) := by
  revert h
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hmax ih =>
    intro h
    have ha : a ∉ s := fun e => lt_irrefl a (hmax a e)
    have filt (p : ℕ) (hp : p ≤ a) :
        (insert a s).filter (· < p) = s.filter (· < p) := by
      rw [Finset.filter_insert, if_neg (not_lt.mpr hp)]
    have prev := ih (by
      intro p hp
      have e := h p (Finset.mem_insert_of_mem hp)
      rw [filt p (hmax p hp).le] at e
      exact e)
    have top := h a (Finset.mem_insert_self _ _)
    rw [filt a le_rfl, Finset.filter_eq_self.mpr hmax] at top
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc
      _ ≤ C * C ^ (2 ^ s.card - 1) * C ^ (2 ^ s.card - 1) :=
        Nat.mul_le_mul (top.trans (Nat.mul_le_mul_left C prev)) prev
      _ = C ^ (1 + (2 ^ s.card - 1) + (2 ^ s.card - 1)) := by
        rw [pow_add, pow_add C 1, pow_one]
      _ ≤ C ^ (2 ^ (s.card + 1) - 1) := by
        apply Nat.pow_le_pow_right hc
        have hpos : 0 < (2 : ℕ) ^ s.card := Nat.pow_pos (by decide)
        rw [pow_succ]
        omega

lemma recover {a b : ℕ} (hb : 0 < b) (co : a.Coprime b)
    (eq : b.totient = a.totient) :
    let P := a.primeFactors
    let Q := b.primeFactors
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    let g := Nat.gcd T V
    a = (∏ p ∈ P, p)*(V/g) ∧ b = (∏ p ∈ Q, p)*(T/g) := by
  intro P Q T V g
  let A := ∏ p ∈ P, p
  let B := ∏ p ∈ Q, p
  let m := a/A
  let n := b/B
  have am : a = m*A := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd a)).symm
  have bn : b = n*B := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd b)).symm
  have cn : n.Coprime m :=
    Nat.Coprime.of_dvd (show n ∣ b from ⟨B, bn⟩) (show m ∣ a from ⟨A, am⟩) co.symm
  have ea : a.totient = m*T := Nat.totient_eq_div_primeFactors_mul a
  have eb : b.totient = n*V := Nat.totient_eq_div_primeFactors_mul b
  have cross : m*T = n*V := ea.symm.trans (eq.symm.trans eb)
  have hm : m*g = V := by
    unfold g
    rw [← Nat.gcd_mul_left, cross, Nat.mul_comm n V, Nat.mul_comm m V,
      Nat.gcd_mul_left, cn.gcd_eq_one, Nat.mul_one]
  have hn : n*g = T := by
    unfold g
    rw [← Nat.gcd_mul_left, ← cross, Nat.mul_comm n T, Nat.mul_comm m T,
      Nat.gcd_mul_left, cn.gcd_eq_one, Nat.mul_one]
  have hg : 0 < g := by
    have hp := Nat.totient_pos.mpr hb
    by_contra h
    rw [eb, ← hm, show g = 0 by omega, Nat.mul_zero, Nat.mul_zero] at hp
    exact (Nat.lt_irrefl 0) hp
  change a = A*(V/g) ∧ b = B*(T/g)
  constructor
  · rw [← hm, Nat.mul_div_cancel _ hg, Nat.mul_comm A m]
    exact am
  · rw [← hn, Nat.mul_div_cancel _ hg, Nat.mul_comm B n]
    exact bn

lemma recover_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (eq : b.totient = a.totient) :
    a ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, p := by
  rw [Finset.prod_union ((Nat.disjoint_primeFactors ha.ne' hb.ne').mpr co)]
  refine le_trans (recover hb co eq).1.le (Nat.mul_le_mul_left _ ?_)
  exact (Nat.div_le_self _ _).trans (Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1))

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1.H2 := by
  intro left right k hk odd F x y h
  let s := fun i : ℕ => if 3 ∣ i then i/3 else i
  let O := if k%4 = 1 then s k else s (k+4)
  let E := if k%4 = 1 then s (k+3) else s (k+1)
  have gaps : 0 < O ∧ 0 < E ∧ O.Coprime E ∧ ¬ 2 ∣ O ∧ 4 ∣ E ∧
      ((k % 4 = 1 ∧ ((k = O ∧ E = O+3) ∨ (k = 3*O ∧ E = O+1))) ∨
       (k % 4 = 3 ∧ ((k+4 = O ∧ O = E+3) ∨ (k+4 = 3*O ∧ O = E+1)))) :=
    odd_gap k hk odd
  obtain ⟨ho, he, co, _, four, cases⟩ := gaps
  have pair := odd_pair k hk odd h.1 h.2
  have eq : O.totient = E.totient := pair.1
  have two : 2 ∣ E := dvd_trans (show 2 ∣ 4 by decide) four
  have dis := (Nat.disjoint_primeFactors ho.ne' he.ne').mpr co
  have pp : ∀ p ∈ O.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have pq : ∀ p ∈ E.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have mt := Nat.prime_two.mem_primeFactors two he.ne'
  let S := O.primeFactors ∪ E.primeFactors
  have dist : O ≤ E+3 ∧ E ≤ O+3 := by
    rcases cases with ⟨_, h|h⟩ | ⟨_, h|h⟩ <;> omega
  have nx := next_bound ho he co eq dist.1 dist.2 two
  have prod := grow S (S.card+3) (by omega) (by
    intro p hp
    exact (nx p hp).trans (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ S)) 3)))
  have cap : ∀ p ∈ S, p ≤ (S.card+3)^(2^S.card-1) := by
    intro p hp
    have pos : 0 < ∏ q ∈ S, q := ho.trans_le ((recover_le ho he co eq.symm))
    exact (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem (fun q => q) hp)).trans prod
  obtain ⟨eO,eE⟩ := recover (a := O) (b := E) he co eq.symm
  have cmp := pair.2
  rcases cases with ⟨c, d⟩ | ⟨c, d⟩
  · have t := left S.card _ _ pp pq dis mt rfl cap nx
    dsimp only at t
    rw [← eO, ← eE] at t
    have w := t rfl rfl four (d.imp And.right And.right)
    rw [show (if E = O+1 then 3*O else O) = k by split <;> omega] at w
    rw [if_pos c, if_pos c] at cmp
    exact w hk c cmp
  · have t := right S.card _ _ pp pq dis mt rfl cap nx
    dsimp only at t
    rw [← eO, ← eE] at t
    have w := t rfl rfl four (d.imp And.right And.right)
    rw [show (if O = E+1 then 3*O-4 else O-4) = k by split <;> omega] at w
    rw [if_neg (show k % 4 ≠ 1 by omega), if_neg (show k % 4 ≠ 1 by omega)] at cmp
    exact w hk c cmp

end OMA.R_oeis_a318988_R2_H3_R1_H2_R1
