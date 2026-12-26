import OMAReductions.R_oeis_a354732_R3
import Mathlib

/-!
# A354732. Detecting prime introductions with powers of two

Use zero-based indices for v i = a (i + 1). The first appearances of primes
as divisors are ordered, even without any hypothesis on how they appear.
For each k ≥ 3 the first test compares the appearance of the single
largest prime below 2^(k+1), as a divisor, with that of the label 2^(k+1).
The other test concerns only odd clean triples followed by 2^k times
an odd prime. Both are statements about the original sequence.

Suppose that a fresh prime p appears in a composite. By the parent
reduction, the label is p*r with r the least prime factor in the triple.
For H = 2^k < p < 2H, H*r must already have appeared. If r = 2 this
is 2H itself. Otherwise 2H would have been a smaller legal replacement
for H*r unless that second triple was clean and entirely odd. Use H2
there, and contradict H1 using the order of prime divisors. We check the
initial segment separately, since 8 really does precede 7.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57589b5c6cb282987ccff65eccab38b025489bdd/reductions/oeis-a354732.R3.lean (via LTS Wiki)
-- Credit: The authors of A354732 and the parent reduction, including
-- the greedyWindows results credited there to PR #292305 and predecessors.

namespace OMA.R_oeis_a354732_R3_H1_R1

open OMA.S_oeis_a354732

def H1 : Prop :=
  ∀ k i q : ℕ, 3 ≤ k → a (i + 1) = 2 ^ (k + 1) →
    q.Prime → q < 2 ^ (k + 1) →
    (∀ p : ℕ, p.Prime → p < 2 ^ (k + 1) → p ≤ q) →
    ∃ j < i, q ∣ a (j + 1)

def H2 : Prop :=
  ∀ n k r : ℕ, 3 ≤ k → r.Prime → 2 < r →
    (∀ j : ℕ, n ≤ j → j ≤ n + 2 → ¬ 2 ∣ a (j + 1)) →
    (a (n + 1)).Coprime (a (n + 2)) →
    (a (n + 1)).Coprime (a (n + 3)) →
    (a (n + 2)).Coprime (a (n + 3)) →
    a (n + 4) = 2 ^ k * r →
    ∃ j < n + 3, a (j + 1) = 2 ^ (k + 1)

section

-- Each candidate in the table is legal and beats all smaller unused labels.
private lemma initial (i p : ℕ) (hp : p.Prime) (hd : p ∣ a (i + 1))
    (hf : ∀ j < i, ¬ p ∣ a (j + 1)) (h : p < 8) : a (i + 1) = p := by
  let v : ℕ → ℕ := fun i => a (i + 1)
  let e (x y : ℕ) := if 1 < x.gcd y then 1 else 0
  let c (x y z : ℕ) := e x y + e x z + e y z
  let w (x y z t : ℕ) := c x y z + e x t + e y t + e z t
  let tab (n : ℕ) := [1, 2, 3, 4, 5, 8, 7].getD n 0
  have check : ∀ n : Fin 4,
      0 < tab (n.val + 3) ∧ tab (n.val + 3) < 9 ∧
      (∀ j : Fin 7, j.val < n.val + 3 → tab j.val ≠ tab (n.val + 3)) ∧
      w (tab n.val) (tab (n.val + 1)) (tab (n.val + 2)) (tab (n.val + 3)) = 1 ∧
      (∀ x : Fin 9, 0 < x.val → x.val < tab (n.val + 3) →
        w (tab n.val) (tab (n.val + 1)) (tab (n.val + 2)) x.val = 1 →
        ∃ j : Fin 7, j.val < n.val + 3 ∧ tab j.val = x.val) := by
    unfold tab w c e
    decide
  obtain ⟨_, _, _, _, _, start, pos, inj, window, sel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    CleanStep.greedyWindows
  have table : ∀ n < 7, v n = tab n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => exact start.1
      | 1 => exact start.2.1
      | 2 => exact start.2.2
      | n + 3 =>
        obtain ⟨ht, hb, hu, hw, hmin⟩ := check ⟨n, by omega⟩
        dsimp only at ht hb hu hw hmin
        have prev : ∀ j < n + 3, v j = tab j := fun j hj => ih j hj (by omega)
        have eq : ∀ x, w (v n) (v (n + 1)) (v (n + 2)) x =
            w (tab n) (tab (n + 1)) (tab (n + 2)) x := by
          intro x
          rw [prev n (by omega), prev (n + 1) (by omega), prev (n + 2) (by omega)]
        have le : v (n + 3) ≤ tab (n + 3) := by
          apply sel (n := n) ht
          · intro j hj
            change v j ≠ _
            rw [prev j hj]
            exact hu ⟨j, by omega⟩ hj
          · exact (eq _).trans hw
        apply le_antisymm le
        by_contra! hl
        have he : w (tab n) (tab (n + 1)) (tab (n + 2)) (v (n + 3)) = 1 :=
          (eq _).symm.trans (window n)
        obtain ⟨j, hj, hj'⟩ := hmin ⟨v (n + 3), by omega⟩ (pos _) hl he
        exact hj.ne (inj ((prev j.val hj).trans hj'))
  have occurs : ∀ q : Fin 8, q.val.Prime →
      ∃ j : Fin 7, tab j.val = q.val ∧ ∀ t : Fin 7, t < j → ¬ q.val ∣ tab t.val := by
    unfold tab
    decide
  obtain ⟨j, hj, first⟩ := occurs ⟨p,h⟩ hp
  dsimp only at hj first
  have eq : v j.val = p := (table _ j.isLt).trans hj
  rcases lt_trichotomy i j.val with hlt | heq | hgt
  · have hh := first ⟨i, by omega⟩ hlt
    exact (hh (by rw [← table i (by omega)]; exact hd)).elim
  · exact heq.symm ▸ eq
  · exact (hf j.val hgt (dvd_of_eq eq.symm)).elim

private lemma dyadic (p : ℕ) (hp : p.Prime) (hb : 8 ≤ p) :
    ∃ k : ℕ, 3 ≤ k ∧ 2 ^ k < p ∧ p < 2 ^ (k + 1) := by
  let k := Nat.log 2 p
  have le : 2 ^ k ≤ p := Nat.pow_log_le_self _ (by omega)
  have lt : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hk : 3 ≤ k := by
    by_contra hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ 3 by omega)
    omega
  have he : 2 ^ k ≠ p := by
    intro he
    have hd := hp.dvd_of_dvd_pow (show p ∣ 2 ^ k by rw [he])
    have := Nat.le_of_dvd (by decide) hd
    omega
  exact ⟨k, hk, lt_of_le_of_ne le he, lt⟩

private lemma top_prime {p b : ℕ} (hp : p.Prime) (h : p < b) :
    ∃ q : ℕ, q.Prime ∧ q < b ∧ (∀ r : ℕ, r.Prime → r < b → r ≤ q) := by
  let S := (Finset.range b).filter Nat.Prime
  have ne : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hp⟩⟩
  have hm := Finset.mem_filter.mp (Finset.max'_mem S ne)
  exact ⟨_, hm.2, Finset.mem_range.mp hm.1, fun r hr hb =>
    Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hr⟩)⟩

-- A fresh smaller prime can replace a fresh larger one, with or without
-- the extra factor required when the previous three labels are coprime.
private lemma first_le {i p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (fp : ∀ j < i, ¬ p ∣ a (j + 1)) (fq : ∀ j < i, ¬ q ∣ a (j + 1))
    (hd : q ∣ a (i + 1)) : q ≤ p := by
  let v : ℕ → ℕ := fun i => a (i + 1)
  let e (x y : ℕ) := if 1 < x.gcd y then 1 else 0
  let c (x y z : ℕ) := e x y + e x z + e y z
  let w (x y z t : ℕ) := c x y z + e x t + e y t + e z t
  let m := fun n => v n * v (n + 1) * v (n + 2)
  obtain ⟨_, _, _, _, _, _, pos, _, _, sel, _, _, _, _, _, _, _, _, _, _, _, _, fac, scale, atmost, _, hit, _, _, bound, _, mixed⟩ :=
    CleanStep.greedyWindows
  by_cases h : 3 ≤ i → c (v (i - 3)) (v (i - 3 + 1)) (v (i - 3 + 2)) = 1
  · exact (Nat.le_of_dvd (pos i) hd).trans (bound hp fp h)
  push Not at h
  obtain ⟨hi, hne⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 3 := ⟨i - 3, by omega⟩
  rw [Nat.add_sub_cancel] at hne
  have hc : c (v n) (v (n + 1)) (v (n + 2)) = 0 := by
    have hu : c (v n) (v (n + 1)) (v (n + 2)) ≤ 1 := atmost n
    omega
  obtain ⟨r, hr, drm, he, _⟩ := mixed (n := n) hq hd fq hc
  have cop : p.Coprime (m n) := by
    rw [hp.coprime_iff_not_dvd]
    exact fun h => ((fac (n := n) hp).mp h).elim (fp n (by omega))
      (fun t => t.elim (fp (n + 1) (by omega)) (fp (n + 2) (by omega)))
  have le : v (n + 3) ≤ p * r := by
    apply sel (n := n) (Nat.mul_pos hp.pos hr.pos)
    · intro j hj hj'
      exact fp j hj (dvd_trans (dvd_mul_right p r) (dvd_of_eq hj'.symm))
    · exact scale (n := n) (hit (n := n) hc hr drm) cop
  change v (n + 3) = q * r at he
  rw [he] at le
  exact Nat.le_of_mul_le_mul_right le hr.pos

private lemma before_power (h1 : H1) {k i p : ℕ} (hk : 3 ≤ k)
    (ha : a (i + 1) = 2 ^ (k + 1)) (hp : p.Prime) (lt : p < 2 ^ (k + 1)) :
    ∃ j < i, p ∣ a (j + 1) := by
  obtain ⟨q, hq, hb, hmax⟩ := top_prime hp lt
  have occ := h1 k i q hk ha hq hb hmax
  by_contra hn
  have hidx := (Nat.find_spec occ).1
  have hd := (Nat.find_spec occ).2
  have fp : ∀ j < Nat.find occ, ¬p ∣ a (j + 1) :=
    fun j hj hj' => hn ⟨j, hj.trans hidx, hj'⟩
  have fq : ∀ j < Nat.find occ, ¬q ∣ a (j + 1) :=
    fun j hj hj' => Nat.find_min occ hj ⟨hj.trans hidx, hj'⟩
  have he := Nat.le_antisymm (first_le hp hq fp fq hd) (hmax p hp lt)
  exact hn ⟨_, hidx, he ▸ hd⟩

-- If an odd-prime multiple of H has appeared, so has 2H, subject only
-- to the exceptional all-odd window test. Replacing the label by 2H
-- cannot add an edge, because its only prime divisor was already present.
private lemma smaller_power (h2 : H2) {k r i : ℕ} (hk : 3 ≤ k)
    (hr : r.Prime) (hr2 : 2 < r) (ha : a (i + 1) = 2 ^ k * r) :
    ∃ j < i, a (j + 1) = 2 ^ (k + 1) := by
  let v : ℕ → ℕ := fun i => a (i + 1)
  let e (x y : ℕ) := if 1 < x.gcd y then 1 else 0
  let c (x y z : ℕ) := e x y + e x z + e y z
  let w (x y z t : ℕ) := c x y z + e x t + e y t + e z t
  obtain ⟨_, _, _, cop, _, init, pos, _, win, sel, _, _, _, _, _, _, common, _, support, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    CleanStep.greedyWindows
  have gt : 2 ^ (k + 1) < v i := by
    change 2 ^ (k + 1) < a (i + 1)
    rw [ha, pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hr2 (by positivity)
  have hi : 3 ≤ i := by
    have low : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h₀ : v 0 = 1 := init.1
    have h₁ : v 1 = 2 := init.2.1
    have h₂ : v 2 = 3 := init.2.2
    by_contra hn
    interval_cases i <;> omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 3 := ⟨i - 3, by omega⟩
  let d := 2 ^ (k + 1)
  have ed : 2 ∣ d := dvd_pow_self 2 (by omega)
  have hd : 2 ∣ v (n + 3) := by
    change 2 ∣ a (n + 3 + 1)
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have sub : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ v (n + 3) :=
    fun q hq h => dvd_trans (hq.dvd_of_dvd_pow h) hd
  have mono : ∀ j, e (v j) d ≤ e (v j) (v (n + 3)) := fun j => support sub _ (pos j)
  have rule : w (v n) (v (n + 1)) (v (n + 2)) (v (n + 3)) = 1 := win n
  by_cases h : w (v n) (v (n + 1)) (v (n + 2)) d = 1
  · by_contra hn
    exact gt.not_ge (sel (n := n) (x := d) (by unfold d; positivity)
      (fun j hj he => hn ⟨j, hj, he⟩) h)
  have zero : c (v n) (v (n + 1)) (v (n + 2)) = 0 ∧ e (v n) d = 0 ∧
      e (v (n + 1)) d = 0 ∧ e (v (n + 2)) d = 0 := by
    have := mono n
    have := mono (n + 1)
    have := mono (n + 2)
    unfold w at rule h
    omega
  obtain ⟨hc, h₀, h₁, h₂⟩ := zero
  have odd : ∀ j : ℕ, n ≤ j → j ≤ n + 2 → ¬ 2 ∣ a (j + 1) := by
    intro j lj uj hbad
    have he : e (v j) d = 1 := common (by decide : 1 < 2) hbad ed (pos j)
    rcases (show j = n ∨ j = n + 1 ∨ j = n + 2 by omega) with rfl | rfl | rfl <;> omega
  unfold c at hc
  exact h2 n k r hk hr hr2 odd
    (cop (pos n) (by change e (v n) (v (n + 1)) = 0; omega))
    (cop (pos n) (by change e (v n) (v (n + 2)) = 0; omega))
    (cop (pos (n + 1)) (by change e (v (n + 1)) (v (n + 2)) = 0; omega)) ha

-- When p first enters in the product p*r, reduce its factor p to H.
-- If r = 2 the set of prime divisors shrinks to {2}. If r > 2 the
-- least-prime property of r ensures H is coprime to the entire window.
private lemma bridge (h2 : H2) {k i p : ℕ} (hk : 3 ≤ k) (lt : 2 ^ k < p)
    (hp : p.Prime) (hd : p ∣ a (i + 1)) (hf : ∀ j < i, ¬p ∣ a (j + 1))
    (hne : a (i + 1) ≠ p) :
    ∃ j < i, a (j + 1) = 2 ^ (k + 1) := by
  let v : ℕ → ℕ := fun i => a (i + 1)
  let e (x y : ℕ) := if 1 < x.gcd y then 1 else 0
  let c (x y z : ℕ) := e x y + e x z + e y z
  let w (x y z t : ℕ) := c x y z + e x t + e y t + e z t
  let m := fun n => v n * v (n + 1) * v (n + 2)
  obtain ⟨_, _, _, _, _, _, pos, _, _, sel, _, _, _, _, _, mono, _, _, support, _, _, _, _, scale, atmost, _, hit, _, _, bound, _, mixed⟩ :=
    CleanStep.greedyWindows
  by_cases h : 3 ≤ i → c (v (i - 3)) (v (i - 3 + 1)) (v (i - 3 + 2)) = 1
  · exact (hne (Nat.le_antisymm (bound hp hf h) (Nat.le_of_dvd (pos i) hd))).elim
  push Not at h
  obtain ⟨hi, hne'⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 3 := ⟨i - 3, by omega⟩
  rw [Nat.add_sub_cancel] at hne'
  have hc : c (v n) (v (n + 1)) (v (n + 2)) = 0 := by
    have hu : c (v n) (v (n + 1)) (v (n + 2)) ≤ 1 := atmost n
    omega
  obtain ⟨r, hr, drm, he, least⟩ := mixed (n := n) hp hd hf hc
  change v (n + 3) = p * r at he
  have fit : w (v n) (v (n + 1)) (v (n + 2)) r = 1 := hit (n := n) hc hr drm
  have candidate : w (v n) (v (n + 1)) (v (n + 2)) (2 ^ k * r) = 1 := by
    by_cases hr2 : r = 2
    · subst r
      have sub : ∀ q : ℕ, q.Prime → q ∣ 2 ^ k * 2 → q ∣ 2 := by
        intro q hq hq'
        rw [← pow_succ] at hq'
        exact hq.dvd_of_dvd_pow hq'
      have eq : ∀ j, e (v j) (2 ^ k * 2) = e (v j) 2 := fun j =>
        Nat.le_antisymm (support sub _ (pos j)) (mono (Nat.dvd_mul_left 2 (2 ^ k)) _ (pos j))
      unfold w
      rw [eq, eq, eq]
      exact fit
    · have cop : Nat.Coprime 2 (m n) := by
        apply Nat.prime_two.coprime_iff_not_dvd.mpr
        intro hdiv
        exact hr2 (Nat.le_antisymm (least 2 Nat.prime_two hdiv) hr.two_le)
      exact scale (n := n) fit (cop.pow_left k)
  have old : ∃ j < n + 3, a (j + 1) = 2 ^ k * r := by
    by_contra hn
    have hu : v (n + 3) ≤ 2 ^ k * r :=
      sel (n := n) (x := 2 ^ k * r) (Nat.mul_pos (by positivity) hr.pos)
        (fun j hj heq => hn ⟨j, hj, heq⟩) candidate
    rw [he] at hu
    exact (Nat.mul_lt_mul_right hr.pos |>.mpr lt).not_ge hu
  obtain ⟨j, hj, hval⟩ := old
  rcases Nat.eq_or_lt_of_le hr.two_le with e2 | gt
  · exact ⟨j, hj, by rw [hval, ← e2, pow_succ]⟩
  · obtain ⟨l, hl, hy⟩ := smaller_power h2 hk hr gt hval
    exact ⟨l, hl.trans hj, hy⟩

end

theorem main : H1 → H2 → OMA.R_oeis_a354732_R3.H1 := by
  intro h1 h2 i p hp hd hf
  by_cases h : p < 8
  · exact initial i p hp hd hf h
  obtain ⟨k, hk, lt, gt⟩ := dyadic p hp (by omega)
  by_contra hn
  obtain ⟨j, hj, pow⟩ := bridge h2 hk lt hp hd hf hn
  obtain ⟨l, hl, hd'⟩ := before_power h1 hk pow hp gt
  exact hf l (hl.trans hj) hd'

end OMA.R_oeis_a354732_R3_H1_R1
