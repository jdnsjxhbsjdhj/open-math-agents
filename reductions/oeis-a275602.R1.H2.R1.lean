import OMAReductions.R_oeis_a275602_R1

-- Reduction oeis-a275602.R1.H2.R1 of step oeis-a275602.R1.H2
-- Credit: @MonMothma1ABY

/-!
The unconditional noZero_iff_inj and noZero_iff_digit lemmas show why
the no-repeats and last-digit steps have exactly the same obstruction.
An empty set of choices gives a zero, after which no recovery is possible.
The range_suffices theorem proves both steps from the parent range claim.

For a current term x and a k-digit successor x+d the required prime
is (10^k+1)d+x. A fixed decimal prefix theorem does not apply.
Take k = 2^j to avoid recurring local obstructions such as x = 11
at odd lengths. The numbers 10^(2^j)+1 are pairwise coprime since every
later one is 2 modulo each earlier one and all are odd.

The independent estimates below concern only a family of finite intervals.
For fixed x, count d once, allowing prime squares in the upper bound.
They are sufficient conditions, with no claim of necessity or of a proof
of either estimate. No condition on a greedy history occurs in them.
-/

namespace OMA.R_oeis_a275602_R1_H2_R1

open OMA.S_oeis_a275602
open scoped Classical

/-- Arbitrarily late intervals have more than Q/(16k) rough values. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧
    let k := 2^j
    let Q := 10^k
    let R := (Finset.Ico (Q / 4) (Q / 2)).filter fun d =>
      ∀ p : ℕ, p.Prime → p ∣ (Q+1)*d + x → Q^2 < p^3
    Q < 16*k*R.card

/-- Eventually at most Q/(16k) values factor into two large primes. -/
def H2 : Prop :=
  ∀ x : ℕ, 0 < x → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    let k := 2^j
    let Q := 10^k
    let S := (Finset.Ico (Q / 4) (Q / 2)).filter fun d =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Q^2 < p^3 ∧ Q^2 < q^3 ∧ (Q+1)*d + x = p*q
    16*k*S.card ≤ Q

lemma next_spec (l : List ℕ) (h : «next» l ≠ 0) :
    0 < «next» l ∧ «next» l ∉ l ∧ (cat (Nat.dist (l.headD 0) («next» l)) («next» l)).Prime ∧
    cat (Nat.dist (l.headD 0) («next» l)) («next» l) ∉ used l := by
  let S := {x | 0 < x ∧ x ∉ l ∧ (cat (Nat.dist (l.headD 0) x) x).Prime ∧
    cat (Nat.dist (l.headD 0) x) x ∉ used l}
  have hs : S.Nonempty := by
    by_contra he
    apply h
    change sInf S = 0
    rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty]
  exact Nat.sInf_mem hs

lemma prefix_mem {i n : ℕ} (hi : i ≤ n) : a (i+1) ∈ terms n := by
  induction n, hi using Nat.le_induction with
  | base =>
    simp only [a, Nat.add_sub_cancel]
    cases i <;> simp [terms]
  | succ n _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

lemma zeroStays (n : ℕ) (h : a (n+1) = 0) : a (n+2) = 0 := by
  change (terms n).headD 0 = 0 at h
  change «next» (terms n) = 0
  by_contra hn
  obtain ⟨hy, hf, hp, _⟩ := next_spec _ hn
  let y := «next» (terms n)
  have hy1 : y ≠ 1 := by
    intro e
    apply hf
    rw [show «next» (terms n) = 1 from e]
    exact prefix_mem (i := 0) (Nat.zero_le n)
  rw [h, Nat.dist_zero_left] at hp
  have hd : y ∣ cat y y := by unfold cat; exact dvd_add (dvd_mul_right _ _) (dvd_refl _)
  have hb : y < cat y y := by
    unfold cat
    have : 0 < y := hy
    exact Nat.lt_add_of_pos_left (by positivity)
  exact hy1 ((hp.eq_one_or_self_of_dvd y hd).resolve_right hb.ne)

theorem noZero_iff_inj : (∀ n : ℕ, a (n+1) ≠ 0) ↔ OMA.R_oeis_a275602_R1.H2 := by
  constructor
  · intro h
    have sep : ∀ i j : ℕ, i < j → a (i+1) ≠ a (j+1) := by
      rintro i (_ | j) hij
      · omega
      intro he
      have hf := (next_spec (terms j) (h (j+1))).2.1
      apply hf
      change a (j+2) ∈ terms j
      rw [← he]
      exact prefix_mem (by omega)
    intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (sep i j lt he).elim
    · rw [eq]
    · exact (sep j i gt he.symm).elim
  · intro h n hn
    have he : n+1 = n+2 := h (show 1 ≤ n+1 by omega)
      (show 1 ≤ n+2 by omega) (hn.trans (zeroStays n hn).symm)
    omega

lemma digit_of_link {d y : ℕ} (hd : d ≠ 0) (hy : 0 < y) (hp : (cat d y).Prime) :
    Odd y ∧ y % 10 ≠ 5 := by
  have hlen : 0 < (Nat.digits 10 y).length :=
    (Nat.lt_digits_length_iff (k := 0) (by decide : 1 < 10) y).mpr (by simpa using (show 1 ≤ y by omega))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
  have he : cat d y = d * 10^k * 10 + y := by simp [cat, hk, pow_succ, mul_assoc]
  have hpos : 0 < d * 10^k := by positivity
  have hgt : 5 < cat d y := by rw [he]; omega
  have hn2 : ¬ 2 ∣ cat d y := fun h => by
    have := hp.eq_one_or_self_of_dvd 2 h
    omega
  have hn5 : ¬ 5 ∣ cat d y := fun h => by
    have := hp.eq_one_or_self_of_dvd 5 h
    omega
  rw [he] at hn2 hn5
  rw [Nat.odd_iff]
  omega

theorem noZero_iff_digit : (∀ n : ℕ, a (n+1) ≠ 0) ↔ OMA.R_oeis_a275602_R1.H1 := by
  constructor
  · intro h i hi
    change 1 ≤ i at hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    change Odd (a (n+1)) ∧ a (n+1) % 10 ≠ 5
    cases n with
    | zero => change Odd (1 : ℕ) ∧ (1 : ℕ) % 10 ≠ 5; exact ⟨odd_one, by decide⟩
    | succ n =>
      obtain ⟨hy,hnew,hp,_⟩ := next_spec (terms n) (h (n+1))
      refine digit_of_link ?_ hy hp
      intro he
      apply hnew
      have eq : (terms n).headD 0 = «next» (terms n) := by
        unfold Nat.dist at he
        omega
      rw [← eq]
      exact prefix_mem (i := n) (le_refl n)
  · intro h n
    have ho : Odd (a (n+1)) := (h (show 1 ≤ n+1 by omega)).1
    rw [Nat.odd_iff] at ho
    omega

/-- A single zero bounds all terms by a finite prefix. Thus even
unboundedness, a consequence of the proposed range, implies injectivity. -/
lemma bounded_after_zero (n : ℕ) (hn : a (n+1) = 0) (i : ℕ) :
    a (i+1) ≤ (terms n).sum := by
  rcases le_total i n with h | h
  · exact List.le_sum_of_mem (prefix_mem h)
  · have he : a (i+1) = 0 := by
      induction i, h using Nat.le_induction with
      | base => exact hn
      | succ i _ ih => exact zeroStays i ih
    rw [he]
    exact Nat.zero_le _

/-- In the parent reduction surjectivity already entails both other steps. -/
theorem range_suffices (hr : OMA.R_oeis_a275602_R1.H3) :
    OMA.R_oeis_a275602_R1.H1 ∧ OMA.R_oeis_a275602_R1.H2 := by
  have hn : ∀ n : ℕ, a (n+1) ≠ 0 := by
    intro n h
    let b := (terms n).sum
    have ht : Odd (10*b+1) ∧ (10*b+1) % 10 ≠ 5 := by rw [Nat.odd_iff]; omega
    obtain ⟨i,hi,he⟩ := hr ht
    change 1 ≤ i at hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hb : a (i+1) ≤ b := bounded_after_zero n h i
    have hbig : 10*b+1 ≤ b := he.ge.trans hb
    exact (not_le_of_gt (show b < 10*b+1 by omega)) hbig
  exact ⟨noZero_iff_digit.mp hn, noZero_iff_inj.mp hn⟩

-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/oeis-a261513.R1.lean#L13-L44 (via LTS Wiki)
private theorem cube_rough_prime_or_semiprime {N : ℕ} (hN : 1 < N)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ N → N < p ^ 3) :
    N.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p * q ∧ N < p ^ 3 ∧ N < q ^ 3 := by
  by_cases hpN : N.Prime
  · exact Or.inl hpN
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := Nat.minFac_dvd N
  obtain ⟨d, hd⟩ := hpdvd
  have hdpos : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp_all
  have hdne : d ≠ 1 := by
    intro h
    apply hpN
    simpa [hd, h] using hp
  have hdPrime : d.Prime := by
    by_contra hdc
    let q := d.minFac
    have hq : q.Prime := Nat.minFac_prime hdne
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hqN : q ∣ N := hd ▸ hqd.mul_left p
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqN
    have hqbound : q ^ 2 ≤ d := Nat.minFac_sq_le_self hdpos hdc
    have hpbound : p ^ 2 ≤ d := (Nat.pow_le_pow_left hpq 2).trans hqbound
    have hp3 : p ^ 3 ≤ N := by
      rw [hd, pow_succ']
      exact Nat.mul_le_mul_left p hpbound
    exact (hrough p hp ⟨d, hd⟩).not_ge hp3
  have hdN : d ∣ N := hd ▸ dvd_mul_left d p
  exact Or.inr ⟨p, d, hp, hdPrime, hd, hrough p hp ⟨d, hd⟩, hrough d hdPrime hdN⟩

/-- One rough value outside the semiprime set gives a prime with
arbitrarily large gap and hence a fresh term and a fresh prime. -/
lemma prime_link (hr : H1) (hs : H2) (x B : ℕ) (hx : 0 < x) :
    ∃ y : ℕ, B < y ∧ (cat (Nat.dist x y) y).Prime ∧ B < cat (Nat.dist x y) y := by
  obtain ⟨J,hJ⟩ := hs x hx
  obtain ⟨j,hj,hR⟩ := hr x hx (max J (8*(x+B+1)))
  have hS := hJ j ((le_max_left _ _).trans hj)
  let k : ℕ := 2^j
  let Q : ℕ := 10^k
  have hk : j < k := Nat.lt_pow_self (by decide)
  have hQ : k < Q := Nat.lt_pow_self (by decide)
  have hj' : 8*(x+B+1) ≤ j := (le_max_right _ _).trans hj
  let R := (Finset.Ico (Q / 4) (Q / 2)).filter fun d =>
    ∀ p : ℕ, p.Prime → p ∣ (Q+1)*d + x → Q^2 < p^3
  let S := (Finset.Ico (Q / 4) (Q / 2)).filter fun d =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Q^2 < p^3 ∧ Q^2 < q^3 ∧ (Q+1)*d + x = p*q
  have hc : S.card < R.card := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul_left (16*k) h).trans hS)) hR
  obtain ⟨d,hd,hns⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hi,hrd⟩ := Finset.mem_filter.mp hd
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
  have hlen : (Nat.digits 10 (x+d)).length = k := by
    have hu := (Nat.digits_length_le_iff (k := k) (by decide : 1 < 10) (x+d)).mpr
      (show x+d < Q by omega)
    have he : Q = 10^(k-1)*10 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hl := (Nat.lt_digits_length_iff (k := k-1) (by decide : 1 < 10) (x+d)).mpr
      (by omega)
    omega
  let P := (Q+1)*d + x
  have he : cat (Nat.dist x (x+d)) (x+d) = P := by
    rw [Nat.dist_eq_sub_of_le (by omega), Nat.add_sub_cancel_left, cat, hlen]
    change d*Q + (x+d) = (Q+1)*d + x
    ring
  have hl : x+d ≤ P := by dsimp [P]; rw [add_mul, one_mul]; omega
  have hu : P < Q^2 := by
    have hm : Q*(d+1) ≤ Q*Q := Nat.mul_le_mul_left Q (by omega)
    dsimp [P]
    rw [add_mul, one_mul, sq]
    rw [mul_add, mul_one] at hm
    omega
  refine ⟨x+d, by omega, ?_, ?_⟩ <;> rw [he]
  · rcases cube_rough_prime_or_semiprime (show 1 < P by omega)
      (fun p hp hdv => hu.trans (hrd p hp hdv)) with hp | ⟨p,q,hp,hq,e,_,_⟩
    · exact hp
    · have hpP : p ∣ P := ⟨q,e⟩
      have hqP : q ∣ P := ⟨p,e.trans (Nat.mul_comm _ _)⟩
      exact (hns (Finset.mem_filter.mpr ⟨hi,p,q,hp,hq,hrd p hp hpP,hrd q hq hqP,e⟩)).elim
  · omega

lemma can_extend (hr : H1) (hs : H2) (l : List ℕ) (hx : l.headD 0 ≠ 0) :
    «next» l ≠ 0 := by
  obtain ⟨y,hy,hp,hb⟩ := prime_link hr hs (l.headD 0) (l.sum + (used l).sum)
    (Nat.pos_of_ne_zero hx)
  have hf : y ∉ l := fun h => by have := List.le_sum_of_mem h; omega
  have hg : cat (Nat.dist (l.headD 0) y) y ∉ used l :=
    fun h => by have := List.le_sum_of_mem h; omega
  have ht : {z | 0 < z ∧ z ∉ l ∧ (cat (Nat.dist (l.headD 0) z) z).Prime ∧
      cat (Nat.dist (l.headD 0) z) z ∉ used l}.Nonempty := ⟨y, by omega, hf, hp, hg⟩
  exact (Nat.sInf_mem ht).1.ne'

theorem main : H1 → H2 → OMA.R_oeis_a275602_R1.H2 := by
  intro hr hs
  apply noZero_iff_inj.mp
  intro n
  induction n with
  | zero => exact Nat.one_ne_zero
  | succ n ih => exact can_extend hr hs (terms n) ih

end OMA.R_oeis_a275602_R1_H2_R1

