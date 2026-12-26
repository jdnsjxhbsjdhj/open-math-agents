import OMAStatements.S_oeis_a352097

/-!
A352097, the permutation of composites. Statement by @max-otc.
Adapted from the proof by @alireza-karimi:
https://github.com/lefttosolve2/open-math-agents/commit/81242b26d913e36b51e43e70d548dbf3c5701ba8

One obstruction suffices for both cases. If all sufficiently large primes synchronize
with p on the tail, and none of the corresponding semiprimes occurs, a first joint
occurrence contradicts greedy minimality. Use a prime outside a proposed cover in
the first case and a prime inside the omitted number in the second.
-/
namespace Proof_S_oeis_a352097

open OMA.S_oeis_a352097

private noncomputable def b (n : ℕ) := a (n + 1)

private def Composite (k : ℕ) : Prop := 1 < k ∧ ¬ k.Prime

private def Eligible (i j k : ℕ) : Prop :=
  Nat.Coprime j k ∧ 1 < Nat.gcd i k ∧ Nat.gcd i k ≠ i ∧ Nat.gcd i k ≠ k

private lemma prime_lt_composite {p k : ℕ} (hp : p.Prime) (hk : Composite k)
    (hd : p ∣ k) : p < k :=
  lt_of_le_of_ne (Nat.le_of_dvd (by have := hk.1; omega) hd)
    (fun h => hk.2 (h ▸ hp))

private lemma no_common_prime {p x y : ℕ} (hp : p.Prime) (h : Nat.Coprime x y)
    (hx : p ∣ x) : ¬ p ∣ y := by
  intro hy
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h hx hy)

private lemma common_prime {x y : ℕ} (h : ¬ Nat.Coprime x y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  exact ⟨p, hp, hd.trans (Nat.gcd_dvd_left x y), hd.trans (Nat.gcd_dvd_right x y)⟩

private lemma eligible_composite {i j k : ℕ} (h : Eligible i j k) :
    Composite k := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact h.2.2.1 (by simp)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.gcd_dvd_right i k)
  refine ⟨lt_of_lt_of_le h.2.1 hle, ?_⟩
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right i k) with he | he
  · exact (ne_of_gt h.2.1) he
  · exact h.2.2.2 he

private lemma product_candidate {i j p r : ℕ} (hi : Composite i)
    (hij : Nat.Coprime i j) (hp : p.Prime) (hpi : p ∣ i) (hr : 1 < r)
    (hri : Nat.Coprime r i) (hrj : Nat.Coprime r j) : Eligible i j (p * r) := by
  have hg : Nat.gcd i (p * r) = p := by
    rw [Nat.gcd_comm i, Nat.mul_comm p, Nat.gcd_mul_of_coprime_of_dvd hri hpi]
  have hlt : p < p * r := by
    simpa using (Nat.mul_lt_mul_of_pos_left hr hp.pos)
  exact ⟨(hij.of_dvd_left hpi).symm.mul_right hrj.symm, by simpa [hg] using hp.one_lt,
    by simpa [hg] using (prime_lt_composite hp hi hpi).ne,
    by simpa [hg] using hlt.ne⟩

private lemma build_length (n : ℕ) : (build n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

private lemma b_zero : b 0 = 4 := rfl
private lemma b_one : b 1 = 9 := rfl

private lemma b_step (n : ℕ) : b (n + 2) = next (build n) := by
  change (build (n + 2)).getD (n + 2) 0 = _
  have hl := build_length n
  rw [show n + 2 = (n + 1) + 1 from rfl, build, List.getD_append]
  · rw [build, List.getD_append_right]
    · simp [hl]
    · omega
  · have := build_length (n + 1)
    omega

private lemma reverse_build (n : ℕ) :
    ∃ l, (build n).reverse = b (n + 1) :: b n :: l := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨b n :: l, ?_⟩
    simp [build, hl, b_step]

private lemma mem_build {k n : ℕ} :
    k ∈ build n ↔ ∃ t < n + 2, b t = k := by
  induction n with
  | zero =>
    simp only [build, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, b_zero⟩
      · exact ⟨1, by omega, b_one⟩
    · rintro ⟨t, ht, rfl⟩
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl b_zero
      · exact Or.inr b_one
  | succ n ih =>
    rw [build, List.mem_append, ih, List.mem_singleton, ← b_step]
    constructor
    · rintro (⟨t, ht, h⟩ | h)
      · exact ⟨t, by omega, h⟩
      · exact ⟨n + 2, by omega, h.symm⟩
    · rintro ⟨t, ht, h⟩
      by_cases h' : t < n + 2
      · exact Or.inl ⟨t, h', h⟩
      · have : t = n + 2 := by omega
        subst t
        exact Or.inr h.symm

private noncomputable def bound (N : ℕ) : ℕ := (Finset.range N).sup b

private lemma le_bound {n N : ℕ} (h : n < N) : b n ≤ bound N :=
  Finset.le_sup (f := b) (Finset.mem_range.mpr h)

private lemma next_spec {n : ℕ} (hi : Composite (b n))
    (hij : Nat.Coprime (b n) (b (n + 1))) :
    (b (n + 2) ∉ build n ∧ Eligible (b n) (b (n + 1)) (b (n + 2))) ∧
    ∀ k, k ∉ build n → Eligible (b n) (b (n + 1)) k → b (n + 2) ≤ k := by
  obtain ⟨l, hl⟩ := reverse_build n
  rw [b_step, next, hl]
  obtain ⟨p, hp, hpi⟩ := Nat.exists_prime_and_dvd (ne_of_gt hi.1)
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes
    (max (bound (n + 2)) (max (b n) (b (n + 1))) + 1)
  have hrB : bound (n + 2) < r := by omega
  have hri : ¬ r ∣ b n := fun h =>
    (show ¬ r ≤ b n by omega) (Nat.le_of_dvd (by have := hi.1; omega) h)
  have hjpos : 0 < b (n + 1) := by
    by_contra! hh
    have hz : b (n + 1) = 0 := by omega
    rw [hz] at hij
    have := (Nat.coprime_zero_right _).mp hij
    exact (ne_of_gt hi.1) this
  have hrj : ¬ r ∣ b (n + 1) := fun h =>
    (show ¬ r ≤ b (n + 1) by omega) (Nat.le_of_dvd hjpos h)
  have he := product_candidate hi hij hp hpi hrp.one_lt
    (hrp.coprime_iff_not_dvd.mpr hri) (hrp.coprime_iff_not_dvd.mpr hrj)
  have hu : p * r ∉ build n := by
    intro hm
    obtain ⟨t, ht, h⟩ := mem_build.mp hm
    have hb := le_bound ht
    have hle := Nat.le_of_dvd (Nat.mul_pos hp.pos hrp.pos) (dvd_mul_left r p)
    omega
  let S : Set ℕ := {k | k ∉ build n ∧ Eligible (b n) (b (n + 1)) k}
  have hs : S.Nonempty := ⟨p * r, hu, he⟩
  exact ⟨Nat.sInf_mem hs, fun k hk he' => Nat.sInf_le (s := S) ⟨hk, he'⟩⟩

private lemma invariant (n : ℕ) :
    Composite (b n) ∧ Composite (b (n + 1)) ∧ Nat.Coprime (b n) (b (n + 1)) := by
  induction n with
  | zero =>
    change Composite 4 ∧ Composite 9 ∧ Nat.Coprime 4 9
    unfold Composite
    decide
  | succ n ih =>
    have hs := (next_spec ih.1 ih.2.2).1.2
    exact ⟨ih.2.1, eligible_composite hs, hs.1⟩

private lemma step (n : ℕ) : Eligible (b n) (b (n + 1)) (b (n + 2)) :=
  (next_spec (invariant n).1 (invariant n).2.2).1.2

private lemma greedy {n k : ℕ} (hu : ∀ t < n + 2, b t ≠ k)
    (he : Eligible (b n) (b (n + 1)) k) : b (n + 2) ≤ k :=
  (next_spec (invariant n).1 (invariant n).2.2).2 k
    (fun h => let ⟨t, ht, heq⟩ := mem_build.mp h; hu t ht heq) he

private lemma injective : Function.Injective b := by
  have aux : ∀ i j, i < j → b i ≠ b j := by
    intro i j hij h
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have : i = 0 := by omega
        subst i
        simp [b_zero, b_one] at h
      | succ j =>
        exact (next_spec (invariant j).1 (invariant j).2.2).1.1
          (mem_build.mpr ⟨i, hij, h⟩)
  intro i j he
  rcases lt_trichotomy i j with hl | h | hg
  · exact (aux i j hl he).elim
  · exact h
  · exact (aux j i hg he.symm).elim

private lemma eventually_gt (B : ℕ) : ∃ N, ∀ n ≥ N, B < b n := by
  exact Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 injective.nat_tendsto_atTop (B + 1))

private def Missing (k : ℕ) : Prop := ∀ n, b n ≠ k

private lemma b_pos (n : ℕ) : 0 < b n := by
  have := (invariant n).1.1
  omega

private lemma adjacent (n : ℕ) : Nat.Coprime (b n) (b (n + 1)) :=
  (invariant n).2.2

private lemma composite_term (n : ℕ) : Composite (b n) := (invariant n).1

private lemma pow_above {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∃ e : ℕ, 0 < e ∧ B < p ^ e := by
  exact ⟨B+1, Nat.succ_pos _, (Nat.lt_succ_self B).trans (Nat.lt_pow_self hp.one_lt)⟩

private lemma not_dvd_term_of_lt {q n : ℕ} (h : b n < q) : ¬ q ∣ b n :=
  fun hd => (Nat.not_le.mpr h) (Nat.le_of_dvd (b_pos n) hd)

private lemma shared (n : ℕ) : ∃ t, t.Prime ∧ t ∣ b n ∧ t ∣ b (n + 2) :=
  common_prime (ne_of_gt (step n).2.1)

private lemma term_candidate {n p r : ℕ} (hp : p.Prime) (hd : p ∣ b n)
    (hr : 1 < r) (hi : Nat.Coprime r (b n)) (hj : Nat.Coprime r (b (n + 1))) :
    Eligible (b n) (b (n + 1)) (p * r) :=
  product_candidate (composite_term n) (adjacent n) hp hd hr hi hj

private lemma distinct_primes_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr (fun h => hne ((hq.dvd_iff_eq hp.ne_one).mp h).symm)

private lemma prime_product_dvd {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpk : p ∣ k) (hqk : q ∣ k) : p * q ∣ k :=
  (distinct_primes_coprime hp hq hne).mul_dvd_of_dvd_of_dvd hpk hqk

private lemma prime_of_mul_eq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hd : r ∣ p * q) : r = p ∨ r = q := by
  rcases hr.dvd_mul.mp hd with h | h
  · exact Or.inl ((hp.dvd_iff_eq hr.ne_one).mp h).symm
  · exact Or.inr ((hq.dvd_iff_eq hr.ne_one).mp h).symm

private lemma primes_unbounded (B : ℕ) :
    ∃ q, B < q ∧ q.Prime ∧ ∃ n, q ∣ b n := by
  by_contra! h
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (B + 1)
  have hq' : B < q := by omega
  have hnone : ∀ n, ¬ q ∣ b n := h q hq' hqp
  obtain ⟨n, hn⟩ := eventually_gt (B * q)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (composite_term n).1)
  have hpB : p ≤ B := by
    by_contra! hlt
    exact h p hlt hp n hd
  have hu : Missing (p * q) := fun t he =>
    hnone t (he ▸ dvd_mul_left q p)
  have hle := greedy (n := n) (fun t _ => hu t)
    (term_candidate hp hd hqp.one_lt
      (hqp.coprime_iff_not_dvd.mpr (hnone n))
      (hqp.coprime_iff_not_dvd.mpr (hnone (n + 1))))
  exact (not_le_of_gt (hn (n + 2) (by omega)))
    (hle.trans (Nat.mul_le_mul_right q hpB))

private lemma first_fresh (B N : ℕ) :
    ∃ q n, B < q ∧ q.Prime ∧ N ≤ n ∧ q ∣ b (n + 2) ∧
      ∀ t < n + 2, ¬ q ∣ b t := by
  classical
  obtain ⟨q, hq, hqp, hocc⟩ := primes_unbounded (max B (bound (N + 2)))
  let k := Nat.find hocc
  have hk : q ∣ b k := Nat.find_spec hocc
  have hkN : N + 2 ≤ k := by
    by_contra! hlt
    exact not_dvd_term_of_lt ((le_bound hlt).trans_lt (by omega)) hk
  have heq : k - 2 + 2 = k := by omega
  refine ⟨q, k - 2, by omega, hqp, by omega, by simpa only [heq] using hk, ?_⟩
  intro t ht hd
  have hle : k ≤ t := Nat.find_min' hocc hd
  omega

/-- At the first appearance of a prime, the greedy rule pairs it with
a prime factor shared with the term two places earlier. -/
private lemma first_fresh_form {q n : ℕ} (hq : q.Prime) (hqk : q ∣ b (n + 2))
    (hf : ∀ t < n + 2, ¬ q ∣ b t) :
    ∃ p, p.Prime ∧ b (n + 2) = p * q := by
  obtain ⟨p, hp, hpi, hpk⟩ := shared n
  have hpq : p ≠ q := fun h => hf n (by omega) (h ▸ hpi)
  have hd := prime_product_dvd hp hq hpq hpk hqk
  have hu : ∀ t < n + 2, b t ≠ p * q := fun t ht he =>
    hf t ht (he ▸ dvd_mul_left q p)
  have hle := greedy hu (term_candidate hp hpi hq.one_lt
    (hq.coprime_iff_not_dvd.mpr (hf n (by omega)))
    (hq.coprime_iff_not_dvd.mpr (hf (n + 1) (by omega))))
  exact ⟨p, hp, le_antisymm hle (Nat.le_of_dvd (b_pos (n + 2)) hd)⟩

/-- If the new term introduces a factor q, greediness has already used
a smaller eligible prime power times a shared factor. -/
private lemma swap {r q e n N : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hi : ¬ r ∣ b n) (hj : ¬ r ∣ b (n+1)) (he : 0 < e)
    (hb : max 1 (bound N) < r^e) (hl : r^e < q)
    (hf : ¬ q ∣ b n) (hd : q ∣ b (n+2)) :
    ∃ j ≥ N, r ∣ b j ∧ b j ∣ b n * r^e := by
  obtain ⟨t, ht, hti, htk⟩ := shared n
  have htq : t ≠ q := fun h => hf (h ▸ hti)
  have hle := Nat.le_of_dvd (b_pos (n+2)) (prime_product_dvd ht hq htq htk hd)
  have hc := term_candidate ht hti (show 1 < r^e by omega)
    (((hr.coprime_iff_not_dvd.mpr hi).symm.pow_right e).symm)
    (((hr.coprime_iff_not_dvd.mpr hj).symm.pow_right e).symm)
  by_cases h : ∃ j < n+2, b j = t*r^e
  · obtain ⟨j, _, hj⟩ := h
    refine ⟨j, ?_, by rw [hj]; exact (dvd_pow_self r he.ne').trans (dvd_mul_left _ t),
      by rw [hj]; exact mul_dvd_mul hti (dvd_refl _)⟩
    by_contra! hjN
    have hjb := le_bound hjN
    have := Nat.le_mul_of_pos_left (r^e) ht.pos
    omega
  push Not at h
  exact False.elim <| (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hl ht.pos)) (hle.trans (greedy h hc))

private lemma recurring {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, p ∣ b n := by
  by_contra! hn
  obtain ⟨e, he, hlarge⟩ := pow_above hp (max 1 (bound N))
  obtain ⟨q, n, hl, hq, hN, hd, hf⟩ := first_fresh (p^e) N
  obtain ⟨j, hj, hjp, _⟩ := swap hp hq (hn n hN) (hn (n+1) (by omega)) he hlarge hl
    (hf n (by omega)) hd
  exact hn j hj hjp

private def Covers (m : ℕ) : Prop := ∃ N, ∀ n ≥ N, ¬ Nat.Coprime m (b n)

/-- A partial overlap with a missing value propagates along the tail.
If it stopped, the missing value would be an eligible smaller choice. -/
private lemma missing_dichotomy {m : ℕ} (hmpos : 0 < m) (hm : Missing m) :
    Covers m ∨ ∃ N, ∀ n ≥ N, ¬ Nat.Coprime m (b n) → m ∣ b n := by
  classical
  obtain ⟨N, hN⟩ := eventually_gt m
  by_cases hex : ∃ n ≥ N, ¬ Nat.Coprime m (b n) ∧ ¬ m ∣ b n
  · obtain ⟨n, hn, hc, hd⟩ := hex
    have propagate : ∀ t ≥ N, ¬ Nat.Coprime m (b t) ∧ ¬ m ∣ b t →
        ¬ Nat.Coprime m (b (t + 1)) ∧ ¬ m ∣ b (t + 1) := by
      intro t ht h
      constructor
      · intro hcop
        have hg : 1 < Nat.gcd (b t) m := by
          have hg1 : Nat.gcd (b t) m ≠ 1 := fun he =>
            h.1 (by simpa only [Nat.Coprime, Nat.gcd_comm] using he)
          have hg0 : 0 < Nat.gcd (b t) m :=
            Nat.gcd_pos_of_pos_left _ (b_pos t)
          omega
        have hel : Eligible (b t) (b (t + 1)) m := ⟨hcop.symm, hg,
          fun he => (not_le_of_gt (hN t ht))
            (Nat.le_of_dvd hmpos (Nat.gcd_eq_left_iff_dvd.mp he)),
          fun he => h.2 (Nat.gcd_eq_right_iff_dvd.mp he)⟩
        exact (not_le_of_gt (hN (t + 2) (by omega))) (greedy (fun j _ => hm j) hel)
      · obtain ⟨p, hp, hpm, hpt⟩ := common_prime h.1
        exact fun hd' => no_common_prime hp (adjacent t) hpt (hpm.trans hd')
    left
    refine ⟨n, ?_⟩
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hiter : ¬ Nat.Coprime m (b (n + d)) ∧ ¬ m ∣ b (n + d) := by
      clear ht
      induction d with
      | zero => exact ⟨hc, hd⟩
      | succ d ih => exact propagate (n + d) (by omega) ih
    exact hiter.1
  · right
    exact ⟨N, fun n hn hc => by
      by_contra hd
      exact hex ⟨n, hn, hc, hd⟩⟩

private lemma hit_fresh {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hqm : m < q) (h : ¬ Nat.Coprime m (p * q)) : p ∣ m := by
  obtain ⟨r, hr, hrm, hrprod⟩ := common_prime h
  rcases prime_of_mul_eq hp hq hr hrprod with he | he
  · simpa only [he] using hrm
  · exact ((not_le_of_gt hqm) (Nat.le_of_dvd hm (he ▸ hrm))).elim

private lemma no_disjoint_covers {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : Nat.Coprime u v) (hU : Covers u) : ¬ Covers v := by
  rintro ⟨V, hV⟩
  obtain ⟨U, hU⟩ := hU
  obtain ⟨q, n, hqgt, hq, hn, hqk, hqf⟩ := first_fresh (max u v) (max U V)
  obtain ⟨p, hp, he⟩ := first_fresh_form hq hqk hqf
  have hup := hit_fresh hu hp hq (by omega) (he ▸ hU (n + 2) (by omega))
  have hvp := hit_fresh hv hp hq (by omega) (he ▸ hV (n + 2) (by omega))
  exact no_common_prime hp hc hup hvp

private lemma pair_couples {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : Missing (p * q)) (hc : ¬ Covers (p * q)) :
    ∃ N, ∀ n ≥ N, (p ∣ b n ↔ q ∣ b n) := by
  rcases missing_dichotomy (Nat.mul_pos hp.pos hq.pos) hm with hcover | ⟨N, hN⟩
  · exact (hc hcover).elim
  · refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
    · intro hd
      exact (dvd_mul_left q p).trans
        (hN n hn (fun h => no_common_prime hp h (dvd_mul_right p q) hd))
    · intro hd
      exact (dvd_mul_right p q).trans
        (hN n hn (fun h => no_common_prime hq h (dvd_mul_left q p) hd))

/-- If a prime can persist backwards by two steps, a fresh prime cannot
first join one of its multiples across a missing semiprime. -/
private lemma no_first_join {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hbound : bound (N + 2) < q) (hm : Missing (p * q))
    (hback : ∀ n ≥ N, p ∣ b (n + 2) → p ∣ b n) :
    ¬ ∃ n, p ∣ b n ∧ q ∣ b n := by
  classical
  intro hex
  let k := Nat.find hex
  have hk : p ∣ b k ∧ q ∣ b k := Nat.find_spec hex
  have hkN : N + 2 ≤ k := by
    by_contra! hlt
    exact not_dvd_term_of_lt ((le_bound hlt).trans_lt hbound) hk.2
  let n := k - 2
  have hn : N ≤ n := by dsimp [n]; omega
  have hnk : n + 2 = k := by dsimp [n]; omega
  have hpk : p ∣ b (n + 2) := by simpa only [hnk] using hk.1
  have hqk : q ∣ b (n + 2) := by simpa only [hnk] using hk.2
  have hpi := hback n hn hpk
  have hqi : ¬ q ∣ b n := by
    intro hd
    have hle : k ≤ n := Nat.find_min' hex ⟨hpi, hd⟩
    omega
  have hqj : ¬ q ∣ b (n + 1) :=
    no_common_prime hq (adjacent (n + 1)).symm hqk
  have hel := term_candidate hp hpi hq.one_lt
    (hq.coprime_iff_not_dvd.mpr hqi) (hq.coprime_iff_not_dvd.mpr hqj)
  have hle := greedy (fun t _ => hm t) hel
  exact hm (n + 2) (le_antisymm hle
    (Nat.le_of_dvd (b_pos (n + 2)) (prime_product_dvd hp hq hpq hpk hqk)))

private lemma coprime_of_large_prime {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (h : m < q) : Nat.Coprime m q :=
  (hq.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt h) (Nat.le_of_dvd hm hd))).symm

/-- A fixed prime cannot share its eventual pattern with every sufficiently large prime
while all corresponding semiprimes are missing. The thresholds may depend on q. -/
private lemma no_synchronization {p B : ℕ} (hp : p.Prime) (hpB : p ≤ B)
    (pairs : ∀ q : ℕ, q.Prime → B < q →
      Missing (p * q) ∧ ∃ K, ∀ n ≥ K, (p ∣ b n ↔ q ∣ b n)) : False := by
  obtain ⟨r, hrg, hr⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨U, hU⟩ := (pairs r hr (by omega)).2
  obtain ⟨e, he, hE⟩ := pow_above hr (max 1 (bound U))
  have her : r ∣ r ^ e := by simpa using Nat.pow_dvd_pow r (show 1 ≤ e by omega)
  obtain ⟨s, hsg, hs⟩ := Nat.exists_infinite_primes
    (max (r ^ e) B + 1)
  obtain ⟨V, hV⟩ := (pairs s hs (by omega)).2
  let W := max U V
  -- A shared prime t provides a smaller candidate with the power of r
  -- if a multiple of p occurs two places after a term without p.
  have hback : ∀ n ≥ W, p ∣ b (n + 2) → p ∣ b n := by
    intro n hn hpk
    have hnU : U ≤ n := by dsimp [W] at hn; omega
    have hnV : V ≤ n := by dsimp [W] at hn; omega
    by_contra hpi
    have hpj := no_common_prime hp (adjacent (n + 1)).symm hpk
    have hri : ¬ r ∣ b n := fun hd => hpi ((hU n hnU).mpr hd)
    have hrj : ¬ r ∣ b (n + 1) := fun hd => hpj ((hU (n + 1) (by omega)).mpr hd)
    obtain ⟨j, hj, hjr, hd⟩ := swap hr hs hri hrj he hE (by omega)
      (fun h => hpi ((hV n hnV).mpr h)) ((hV (n+2) (by omega)).mp hpk)
    have hpr := (hp.dvd_mul.mp (((hU j hj).mpr hjr).trans hd)).resolve_left hpi
    have := (hr.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpr)
    omega
  obtain ⟨q, hqg, hq⟩ := Nat.exists_infinite_primes
    (max B (bound (W + 2)) + 1)
  obtain ⟨hmiss', J, hJ⟩ := pairs q hq (by omega)
  obtain ⟨j, hj, hjp⟩ := recurring hp J
  exact no_first_join hp hq (by omega) (by omega) hmiss' hback
    ⟨j, hjp, (hJ j hj).mp hjp⟩

private lemma no_cover {m : ℕ} (hm : 0 < m) : ¬ Covers m := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (m+1)
  apply no_synchronization (B := max p (bound N)) hp (le_max_left _ _)
  intro q hq hqB
  have hc : Nat.Coprime m (p * q) :=
    (coprime_of_large_prime hm hp (by omega)).mul_right (coprime_of_large_prime hm hq (by omega))
  have hu : Missing (p * q) := by
    intro n he
    by_cases hn : N ≤ n
    · exact hN n hn (he ▸ hc)
    · exact not_dvd_term_of_lt ((le_bound (show n < N by omega)).trans_lt (by omega))
        (he ▸ dvd_mul_left q p)
  exact ⟨hu, pair_couples hp hq hu
    (no_disjoint_covers hm (Nat.mul_pos hp.pos hq.pos) hc ⟨N, hN⟩)⟩

private lemma composite_surjectivity {m : ℕ} (hm : Composite m) :
    ∃ n, b n = m := by
  by_contra! hmiss
  have hmpos : 0 < m := by have := hm.1; omega
  obtain ⟨N, hN⟩ := (missing_dichotomy hmpos hmiss).resolve_left (no_cover hmpos)
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm.1)
  have hplt := prime_lt_composite hp hm hpm
  apply no_synchronization (B := max m (bound N)) hp (by omega)
  intro q hq hqb
  have hqm : m < q := by omega
  have hmiss' : Missing (p * q) := by
    intro n hn
    by_cases h : N ≤ n
    · have hpd : p ∣ b n := hn ▸ dvd_mul_right p q
      have hd := hN n h (fun hc => no_common_prime hp hc hpm hpd)
      have hmp : m ∣ p :=
        (coprime_of_large_prime hmpos hq hqm).dvd_of_dvd_mul_right (hn ▸ hd)
      rcases (Nat.dvd_prime hp).mp hmp with he | he
      · exact (ne_of_gt hm.1) he
      · omega
    · exact not_dvd_term_of_lt ((le_bound (show n < N by omega)).trans_lt (by omega))
        (hn ▸ dvd_mul_left q p)
  exact ⟨hmiss', pair_couples hp hq hmiss'
    (no_cover (Nat.mul_pos hp.pos hq.pos))⟩

lemma bijective_on : Set.BijOn a (Set.Ici 1) {m : ℕ | 1 < m ∧ ¬ m.Prime} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simpa only [b, hn', Composite, Set.mem_ofPred_eq] using composite_term (n - 1)
  · intro n hn k hk he
    have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hh : b (n - 1) = b (k - 1) := by simpa only [b, hn', hk'] using he
    have hsub := injective hh
    omega
  · intro m hm
    obtain ⟨n, hn⟩ := composite_surjectivity hm
    exact ⟨n + 1, Nat.succ_pos n, hn⟩

end Proof_S_oeis_a352097

theorem OMA.solution : type_of% @OMA.S_oeis_a352097.main := by
  exact Proof_S_oeis_a352097.bijective_on
