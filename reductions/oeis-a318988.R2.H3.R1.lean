import OMAReductions.R_oeis_a318988_R2

-- Reduction oeis-a318988.R2.H3.R1 of step oeis-a318988.R2.H3
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: @PaulClark4AWC, in particular six_mul_tet.
-- The endpoint viewpoint also occurs in the parent board discussion
-- (notes #585431 and #585990). Here we combine both comparisons and
-- retain one linear comparison. The new quadratic identities are exact.
-- No exclusion of all three systems is claimed here.

namespace OMA.R_oeis_a318988_R2_H3_R1

-- If k is a multiple of four then x is even, y is odd, and
-- φ(x) = 2φ(y) would force 4φ(y) < y. The cutoff is proved below.
def H1 : Prop :=
  ∀ k : ℕ, 1268393623316648 ≤ k → k % 4 = 0 →
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i / 3 else i)
    let x := if k % 3 = 1 then k * (k+4) else k * (k+4) / 3
    let y := x + (if k % 3 = 1 then 3 else 1)
    21 ≤ y.primeFactors.card →
      ¬ (F (k+3) = F k ∧ Nat.totient x = 2 * Nat.totient y)

-- For odd k the quadratic values themselves must be a totient collision.
def H2 : Prop :=
  ∀ k : ℕ, 5 < k → k % 2 = 1 →
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i / 3 else i)
    let x := if k % 3 = 1 then k * (k+4) else k * (k+4) / 3
    let y := x + (if k % 3 = 1 then 3 else 1)
    ¬ ((if k % 4 = 3 then 2 else 1) * F (k+3) = F k ∧ Nat.totient x = Nat.totient y)

-- The remaining four classes have x = 4u with u odd. At k = 150,
-- u = 1925 satisfies the quadratic condition but fails the linear one.
def H3 : Prop :=
  ∀ k : ℕ, (k % 36 = 6 ∨ k % 36 = 14 ∨ k % 36 = 18 ∨ k % 36 = 26) →
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i / 3 else i)
    let u := k * (k+4) / 12
    ¬ (F (k+3) = 2 * F k ∧ Nat.totient (4*u + 1) = 4 * Nat.totient u)

section
open Nat OMA.S_oeis_a318988
open OMA.R_oeis_a318988_R2 (six_mul_tet)

-- Remove exactly one factor of 3 at multiples of 3. Do not remove all powers.
variable (s : ℕ → ℕ) (hs : ∀ i, s i = if 3 ∣ i then i / 3 else i)
include hs

lemma strip_dvd (i : ℕ) : s i ∣ i := by
  rw [hs i]
  split
  · exact ⟨3, by omega⟩
  · exact dvd_refl _

lemma strip_pos {i : ℕ} (hi : 0 < i) : 0 < totient (s i) := by
  rw [totient_pos, hs i]
  split <;> omega

lemma strip_even (i : ℕ) : 2 ∣ s i ↔ 2 ∣ i := by
  rw [hs i]
  split <;> omega

lemma strip_adj (i : ℕ) : Nat.Coprime (s i) (s (i + 1)) :=
  Nat.Coprime.of_dvd (strip_dvd s hs i) (strip_dvd s hs (i+1))
    (coprime_self_add_right.mpr (coprime_one_right i))

lemma strip_tet (i : ℕ) : 2 * tet i = s i * s (i+1) * s (i+2) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
  rw [← Nat.mul_assoc, show 3 * 2 = 6 by rfl, six_mul_tet]
  have h (j : ℕ) : j = (if 3 ∣ j then 3 else 1) * s j := by
    rw [hs j]
    split <;> omega
  calc
    _ = ((if 3 ∣ i then 3 else 1) * (if 3 ∣ i+1 then 3 else 1) *
        (if 3 ∣ i+2 then 3 else 1)) * (s i * s (i+1) * s (i+2)) := by
          exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) (h i) (h (i+1))) (h (i+2))).trans (by ring)
    _ = _ := by
      congr 1
      split_ifs <;> omega

-- The outer factors have distance four, the inner ones distance two.
-- In both products, the entire correction for their gcd is a factor of two.
lemma endpoints (k : ℕ) {d : ℕ} (hd : d = 2 ∨ d = 4) :
    totient (s k * s (k+d)) =
      (if 2 ∣ k then 2 else 1) * (totient (s k) * totient (s (k+d))) := by
  let g := Nat.gcd (s k) (s (k+d))
  have hl : g ∣ k := (Nat.gcd_dvd_left _ _).trans (strip_dvd s hs k)
  have hr : g ∣ k+d := (Nat.gcd_dvd_right _ _).trans (strip_dvd s hs (k+d))
  have hw : g ∣ 4 := ((Nat.dvd_add_right hl).mp hr).trans (by rcases hd with rfl | rfl <;> decide)
  have hg : g = 1 ∨ g = 2 ∨ g = 4 := by
    have hu := Nat.le_of_dvd (show 0 < 4 by decide) hw
    have h0 : g ≠ 0 := by intro h; rw [h] at hw; revert hw; decide
    have h3 : g ≠ 3 := by intro h; rw [h] at hw; revert hw; decide
    omega
  have ht := totient_gcd_mul_totient_mul (s k) (s (k+d))
  change totient g * _ = _ * g at ht
  rcases hg with h | h | h
  · have ho : ¬ 2 ∣ k := by
      intro hk
      have hh : 2 ∣ g := Nat.dvd_gcd ((strip_even s hs k).mpr hk)
        ((strip_even s hs (k+d)).mpr (by omega))
      omega
    rw [if_neg ho, one_mul]
    rw [h, totient_one, one_mul, mul_one] at ht
    exact ht
  · rw [h] at hl
    rw [if_pos hl, mul_comm 2]
    rw [h, totient_two, one_mul] at ht
    exact ht
  · rw [h] at hl
    rw [if_pos (show 2 ∣ k by omega)]
    rw [h, show totient 4 = 2 by
      rw [show 4 = 2 * 2 by rfl, totient_two_mul_of_even (n := 2) (by exact ⟨1,rfl⟩), totient_two]] at ht
    omega

omit hs in
lemma tet_parity (i : ℕ) : 2 ∣ tet i ↔ i % 4 ≠ 1 := by
  have h := congrArg (fun x : ℕ => x % 4) (six_mul_tet i)
  change 6 * tet i % 4 = i * (i+1) * (i+2) % 4 at h
  have t : i * (i+1) * (i+2) % 4 = if i % 4 = 1 then 2 else 0 := by
    rw [Nat.mul_mod, Nat.mul_mod i, Nat.add_mod i 1, Nat.add_mod i 2]
    rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with a | a | a | a <;>
      rw [a] <;> decide
  rw [t] at h
  split at h <;> omega

lemma scaled (i : ℕ) :
    (if i % 4 = 3 then 2 else 1) * totient (tet i) =
      totient (s i) * totient (s (i+1)) * totient (s (i+2)) := by
  have hmid : Nat.Coprime (s i * s (i+2)) (s (i+1)) :=
    Nat.Coprime.mul_left (strip_adj s hs i) (strip_adj s hs (i+1)).symm
  have ht := congrArg totient (strip_tet s hs i)
  rw [mul_right_comm (s i), totient_mul hmid] at ht
  have he : totient (2 * tet i) = (if i % 4 = 1 then 1 else 2) * totient (tet i) := by
    split
    · rw [one_mul, totient_two_mul_of_odd]
      rw [Nat.odd_iff]
      have := tet_parity i
      omega
    · exact totient_two_mul_of_even (even_iff_two_dvd.mpr ((tet_parity i).mpr (by assumption)))
  rw [he] at ht
  rw [endpoints s hs i (d := 2) (Or.inl rfl), mul_assoc,
    mul_right_comm (totient (s i))] at ht
  split_ifs at ht ⊢ <;> omega

lemma adjacent (i : ℕ) (hi : 0 < i) :
    totient (tet i) = totient (tet (i+1)) ↔
      (if i % 4 = 3 then 2 else 1) * totient (s (i+3)) =
        (if (i+1) % 4 = 3 then 2 else 1) * totient (s i) := by
  let a := if i % 4 = 3 then 2 else 1
  let b := if (i+1) % 4 = 3 then 2 else 1
  let m := totient (s (i+1)) * totient (s (i+2))
  have hm : 0 < m := Nat.mul_pos (strip_pos s hs (by omega)) (strip_pos s hs (by omega))
  have ha : 0 < a := by unfold a; split <;> decide
  have hb : 0 < b := by unfold b; split <;> decide
  have x : a * totient (tet i) = totient (s i) * m := (scaled s hs i).trans (mul_assoc _ _ _)
  have y : b * totient (tet (i+1)) = m * totient (s (i+3)) := scaled s hs (i+1)
  have z : a * b * totient (tet i) = a * b * totient (tet (i+1)) ↔
      b * totient (s i) * m = a * totient (s (i+3)) * m := by
    rw [mul_comm a b, mul_assoc b a, x, mul_comm b a, mul_assoc a b, y]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  constructor
  · intro h
    exact (mul_right_cancel₀ hm.ne' (z.mp (congrArg (fun t => a * b * t) h))).symm
  · intro h
    exact mul_left_cancel₀ (Nat.mul_pos ha hb).ne'
      (z.mpr (congrArg (fun t => t * m) h.symm))

lemma quad (k : ℕ) :
    let x := if k % 3 = 1 then k * (k+4) else k * (k+4) / 3
    s k * s (k+4) = x ∧ s (k+1) * s (k+3) = x + (if k % 3 = 1 then 3 else 1) := by
  dsimp only
  by_cases a : k % 3 = 1
  · have h (i : ℕ) (hi : ¬ 3 ∣ i) : s i = i := by rw [hs, if_neg hi]
    rw [if_pos a, if_pos a, h k (by omega), h (k+4) (by omega),
      h (k+1) (by omega), h (k+3) (by omega)]
    exact ⟨rfl, by ring⟩
  rw [if_neg a, if_neg a]
  have z : k * (k+4) + 3 = (k+1) * (k+3) := by ring
  have x : 3 * (s k * s (k+4)) = k * (k+4) := by
    rcases (show k % 3 = 0 ∨ k % 3 = 2 by omega) with b | b
    · rw [← mul_assoc, show 3 * s k = k by rw [hs]; split <;> omega,
        show s (k+4) = k+4 by rw [hs]; split <;> omega]
    · rw [mul_left_comm, show 3 * s (k+4) = k+4 by rw [hs]; split <;> omega,
        show s k = k by rw [hs]; split <;> omega]
  have y : 3 * (s (k+1) * s (k+3)) = (k+1) * (k+3) := by
    rcases (show k % 3 = 0 ∨ k % 3 = 2 by omega) with b | b
    · rw [mul_left_comm, show 3 * s (k+3) = k+3 by rw [hs]; split <;> omega,
        show s (k+1) = k+1 by rw [hs]; split <;> omega]
    · rw [← mul_assoc, show 3 * s (k+1) = k+1 by rw [hs]; split <;> omega,
        show s (k+3) = k+3 by rw [hs]; split <;> omega]
  omega

-- Multiply the two endpoint comparisons. Keep the first comparison so
-- the implication is reversible even when the two ratios compensate.
omit hs in
lemma cancel_pair {a b c d p q r m n : ℕ} (h : p * c = q * a)
    (ha : 0 < a) (hq : 0 < q) (hm : 0 < m) (hn : 0 < n) :
    q * d = r * b ↔
      q * q * n * (m * (a*d)) = p * r * m * (n * (b*c)) := by
  let z := q * a * m * n
  have hz : z ≠ 0 := (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq ha) hm) hn).ne'
  have e : p * r * m * (n * (b*c)) = z * (r*b) := by
    calc
      _ = p * c * m * n * (r*b) := by ring
      _ = _ := by rw [h]
  rw [e, show q * q * n * (m * (a*d)) = z * (q*d) by unfold z; ring]
  exact ⟨fun h' => congrArg (z * ·) h', mul_left_cancel₀ hz⟩

lemma coupling (k : ℕ) (hk : 0 < k)
    (h : (if k % 4 = 3 then 2 else 1) * totient (s (k+3)) =
        (if (k+1) % 4 = 3 then 2 else 1) * totient (s k)) :
    let x := if k % 3 = 1 then k * (k+4) else k * (k+4) / 3
    totient (tet (k+1)) = totient (tet (k+2)) ↔
      (if k % 4 = 2 then 2 else 1) * totient x =
        (if k % 4 = 0 then 2 else 1) * totient (x + (if k % 3 = 1 then 3 else 1)) := by
  dsimp only
  rw [adjacent s hs (k+1) (by omega)]
  have out := endpoints s hs k (d := 4) (Or.inr rfl)
  have mid := endpoints s hs (k+1) (d := 2) (Or.inl rfl)
  obtain ⟨xo, xm⟩ := quad s hs k
  rw [xo] at out
  change totient (s (k+1) * s (k+3)) = _ at mid
  rw [xm] at mid
  change (if (k+1) % 4 = 3 then 2 else 1) * totient (s (k+4)) =
    (if (k+2) % 4 = 3 then 2 else 1) * totient (s (k+1)) ↔ _
  rw [cancel_pair (m := if 2 ∣ k then 2 else 1) (n := if 2 ∣ k+1 then 2 else 1)
      h (strip_pos s hs hk) (by split <;> decide) (by split <;> decide) (by split <;> decide),
      ← out, ← mid]
  generalize totient (if k % 3 = 1 then k * (k+4) else k * (k+4) / 3) = X
  generalize totient ((if k % 3 = 1 then k * (k+4) else k * (k+4) / 3) +
    (if k % 3 = 1 then 3 else 1)) = Y
  have w : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  have v : (k + 2) % 4 = (k % 4 + 2) % 4 := by omega
  have j : 2 ∣ k ↔ k % 4 % 2 = 0 := by omega
  have l : 2 ∣ k+1 ↔ k % 4 % 2 = 1 := by omega
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with u | u | u | u <;>
    simp [w, v, j, l, u]
  omega

end

open Nat
open Finset

-- The two product comparisons below use a common exchange argument.
-- For each element, match it to itself if possible and to an unused
-- element of the other set otherwise.
lemma exchange (f g : ℕ → ℕ) (A B : Finset ℕ) (hc : A.card ≤ B.card)
    (hle : ∀ b ∈ B, g b ≤ f b)
    (hab : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → f a * g b ≤ g a * f b) :
    (∏ a ∈ A, f a) * (∏ b ∈ B, g b) ≤ (∏ a ∈ A, g a) * (∏ b ∈ B, f b) := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    simp only [prod_empty, one_mul]
    exact Finset.prod_le_prod' hle
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at hc
    obtain ⟨b, hb, hbA, haB, hp⟩ :
        ∃ b ∈ B, b ∉ A ∧ a ∉ B.erase b ∧ f a * g b ≤ g a * f b := by
      by_cases h : a ∈ B
      · exact ⟨a, h, ha, notMem_erase _ _, (mul_comm _ _).le⟩
      obtain ⟨b, hb, hba⟩ := Finset.not_subset.mp
        (show ¬ B ⊆ A from fun hh => (by have := card_le_card hh; omega))
      exact ⟨b, hb, hba, fun e => h (mem_of_mem_erase e),
        hab a (mem_insert_self _ _) h b hb (by simp [hba, show b ≠ a by rintro rfl; contradiction])⟩
    have e := ih (B.erase b) (by rw [card_erase_of_mem hb]; omega)
      (fun i hi => hle i (mem_of_mem_erase hi)) (by
        intro i hi hin j hj hjn
        apply hab i (mem_insert_of_mem hi) _ j (mem_of_mem_erase hj)
        · exact fun h => (mem_insert.mp h).elim (fun u => haB (u ▸ hj)) hjn
        · exact fun h => hin (mem_erase.mpr ⟨by rintro rfl; exact hbA hi, h⟩))
    rw [prod_insert ha, prod_insert ha, ← mul_prod_erase B g hb, ← mul_prod_erase B f hb]
    have hmul := Nat.mul_le_mul hp e
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul

-- Adapted from the odd totient bound of @kili1 and the ordered product
-- comparison cited below. Both follow here from the same exchange lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/oeis-a376337.R1.H2.R1.H1.R1.H3.R1.lean#L43-L145 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/oeis-a219930.R2.lean#L400-L408 (via LTS Wiki)
lemma odd_threshold {y : ℕ} (hy : Odd y) (h : 4 * y.totient < y) :
    21 ≤ y.primeFactors.card ∧ 1608822383670336453949542277065 ≤ y := by
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  have small : ∀ p ∈ S, p ≤ 73 := by
    intro p hp
    simp [S] at hp
    omega
  have large (p : ℕ) (hp : p ∈ y.primeFactors) (hn : p ∉ S) : 79 ≤ p := by
    have h2 : p ≠ 2 := by
      intro hh
      subst p
      have hh := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨m, hm⟩ := hy
      omega
    by_contra! hlt
    have e : ∀ z : Fin 79, z.val.Prime → z.val ≠ 2 → z.val ∈ S := by decide
    exact hn (e ⟨p,hlt⟩ (Nat.prime_of_mem_primeFactors hp) h2)
  have hc : 21 ≤ y.primeFactors.card := by
    by_contra! hc
    have v := exchange (fun p => p) (fun p => p-1) y.primeFactors S
      (by rw [show S.card = 20 by decide]; omega) (fun p _ => Nat.sub_le _ _) (by
        intro p hp hn q hq _
        have hp' := large p hp hn
        have hq' := small q hq
        have hq0 : 0 < q := by
          by_contra! h0
          have : q = 0 := by omega
          subst q
          exact (show 0 ∉ S by decide) hq
        have eq : p * (q-1) + p = (p-1) * q + q := by
          rw [← Nat.mul_succ, ← Nat.succ_mul,
            show (q-1).succ = q by omega, show (p-1).succ = p by omega]
        omega)
    have hprod : (∏ p ∈ S, p) ≤ 4 * ∏ p ∈ S, (p-1) := by decide
    have hpos : 0 < ∏ p ∈ S, (p-1) := by decide
    have e : (∏ p ∈ y.primeFactors, p) ≤ 4 * ∏ p ∈ y.primeFactors, (p-1) := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      refine v.trans ?_
      rw [mul_assoc 4, mul_left_comm 4]
      exact Nat.mul_le_mul_left _ hprod
    have e' := Nat.mul_le_mul_left (y / ∏ p ∈ y.primeFactors, p) e
    rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y), mul_left_comm _ 4,
      ← Nat.totient_eq_div_primeFactors_mul] at e'
    omega
  refine ⟨hc, ?_⟩
  have v := exchange (fun p => p) (fun _ => 1) (insert 79 S) y.primeFactors
    (by rw [show (insert 79 S).card = 21 by decide]; exact hc)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) (by
      intro p hp _ q hq hn
      have hq' := large q hq (fun h => hn (mem_insert_of_mem h))
      rcases mem_insert.mp hp with rfl | hp
      · simpa only [mul_one, one_mul] using hq'
      · simpa only [mul_one, one_mul] using (small p hp).trans (show 73 ≤ q by omega))
  simp only [prod_const_one, mul_one, one_mul] at v
  exact le_trans (show 1608822383670336453949542277065 ≤ ∏ p ∈ insert 79 S, p by decide)
    (v.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd y)))

lemma even_bound (x : ℕ) (hx : 2 ∣ x) : 2 * totient x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · simp [h]
    obtain ⟨u, rfl⟩ := hx
    by_cases hu : 2 ∣ u
    · rw [totient_mul_of_prime_of_dvd Nat.prime_two hu]
      exact Nat.mul_le_mul_left 2 (ih u (by omega) hu)
    · rw [totient_two_mul_of_odd (by rw [Nat.odd_iff]; omega)]
      exact Nat.mul_le_mul_left 2 (totient_le _)

lemma first_range (k : ℕ) (hk : k % 4 = 0) :
    let x := if k % 3 = 1 then k * (k+4) else k * (k+4) / 3
    let y := x + (if k % 3 = 1 then 3 else 1)
    totient x = 2 * totient y →
      1268393623316648 ≤ k ∧ 21 ≤ y.primeFactors.card := by
  intro x y he
  have hx : 2 ∣ x := by
    have d : 2 ∣ k * (k+4) := dvd_mul_of_dvd_left (by omega) _
    unfold x
    split
    · exact d
    · have h3 : 3 ∣ k * (k+4) := by
        rcases (show 3 ∣ k ∨ 3 ∣ k+4 by omega) with a | a
        · exact dvd_mul_of_dvd_left a _
        · exact dvd_mul_of_dvd_right a _
      omega
  have hy : Odd y := by
    rw [Nat.odd_iff]
    unfold y
    split <;> omega
  have lt : 4 * y.totient < y := by
    have := even_bound x hx
    have xy : x < y := by unfold y; split <;> omega
    omega
  obtain ⟨hc, hm⟩ := odd_threshold hy lt
  refine ⟨?_, hc⟩
  have up : y ≤ (k+1) * (k+3) := by
    have z : (k+1)*(k+3) = k*(k+4)+3 := by ring
    unfold y x
    split_ifs <;> omega
  by_contra! h
  have h' : k ≤ 1268393623316646 := by omega
  have u := Nat.mul_le_mul (Nat.add_le_add_right h' 1) (Nat.add_le_add_right h' 3)
  omega

lemma normalize_four (k : ℕ) (hk : k % 4 = 2) (h3 : k % 3 ≠ 1) :
    let u := k * (k+4) / 12
    2 * totient (k * (k+4) / 3) = totient (k * (k+4) / 3 + 1) ↔
      totient (4*u + 1) = 4 * totient u := by
  intro u
  have d : 3 ∣ k * (k+4) := by
    rcases (show 3 ∣ k ∨ 3 ∣ k+4 by omega) with a | a
    · exact dvd_mul_of_dvd_left a _
    · exact dvd_mul_of_dvd_right a _
  have x : k * (k+4) % 8 = 4 := by
    rw [Nat.mul_mod, Nat.add_mod k 4]
    rcases (show k % 8 = 2 ∨ k % 8 = 6 by omega) with a | a <;> rw [a]
  have eq : k * (k+4) / 3 = 4 * u := by unfold u; omega
  have hu : Odd u := by rw [Nat.odd_iff]; unfold u; omega
  have e : totient (4*u) = 2 * totient u := by
    rw [show 4*u = 2*(2*u) by ring, totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right _ _),
      totient_two_mul_of_odd hu]
  rw [eq, e]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a318988_R2.H3 := by
  intro h₀ ho h₂ k hk h2 h10 h22 h30 h34 h
  let s := fun i : ℕ => if 3 ∣ i then i / 3 else i
  have hs : ∀ i, s i = if 3 ∣ i then i / 3 else i := fun _ => rfl
  have a := (adjacent s hs k (by omega)).mp h.1
  have b := (coupling s hs k (by omega) a).mp h.2
  by_cases p : k % 4 = 0
  · rw [if_neg (show k % 4 ≠ 3 by omega), if_neg (show (k+1) % 4 ≠ 3 by omega),
        one_mul, one_mul] at a
    rw [if_neg (show k % 4 ≠ 2 by omega), if_pos p, one_mul] at b
    obtain ⟨hl, hc⟩ := first_range k p b
    exact h₀ k hl p hc ⟨a, b⟩
  by_cases q : k % 4 = 2
  · have hc : k % 36 = 6 ∨ k % 36 = 14 ∨ k % 36 = 18 ∨ k % 36 = 26 := by omega
    have j : k % 3 ≠ 1 := by omega
    rw [if_neg (show k % 4 ≠ 3 by omega), if_pos (show (k+1) % 4 = 3 by omega), one_mul] at a
    rw [if_pos q, if_neg p, one_mul, if_neg j, if_neg j] at b
    exact h₂ k hc ⟨a, (normalize_four k q j).mp b⟩
  rw [if_neg (show (k+1) % 4 ≠ 3 by omega), one_mul] at a
  rw [if_neg q, if_neg p, one_mul, one_mul] at b
  exact ho k hk (by omega) ⟨a, b⟩

end OMA.R_oeis_a318988_R2_H3_R1
