import OMAStatements.S_oeis_a297844
import Mathlib

/-!
# A297844: narrow fifth-power windows

An ordinary fifth-power divisor sum bounds half the paired sum. We use
both divisor counts and a telescoping bound on the reciprocal fifth-power
tail. Odd arguments give a mesh of two rather than one. In the separated
case the bounds are applied to the cofactor, not the original argument.
-/

-- Credit: @erubboli
namespace OMA.R_oeis_a297844_R2
open Finset OMA.S_oeis_a297844

/-- Ordinary divisor sums in the surviving window. -/
def H1 : Prop := ∀ m k : ℕ, 1 < m → 0 < k →
    5*k*m.minFac^5 < m*(m.divisors.card - 1) →
    20*k*m.minFac^5 < m*(m.minFac + 4) →
    (Odd m → 40*k*m.minFac^5 < m*(m.minFac + 8)) →
    (∑ d ∈ m.divisors, d^5) ≠ (m+k)^5

/-- Balanced composite arguments: no prime exceeds its cofactor. -/
def H2 : Prop := ∀ m k : ℕ, 1 < m → ¬ m.Prime →
    (∀ p b : ℕ, p.Prime → m = p*b → p ≤ b) →
    (∀ p e : ℕ, p.Prime → m = p^e → 12 ≤ e) → 0 < k →
    10*k*m.minFac^5 < m*(m.divisors.card - 2) →
    20*k*m.minFac^5 < m*(m.minFac + 4) →
    (Odd m → 40*k*m.minFac^5 < m*(m.minFac + 8)) →
    a m = 2*(m+k)^5 → (m+k).Prime

lemma fifth_growth {m k : ℕ} (hk : 0 < k) : m^5 + 5*k*m^4 < (m+k)^5 := by
  calc
    _ < m^5 + 5*k*m^4 + (10*m^3*k^2 + 10*m^2*k^3 + 5*m*k^4 + k^5) :=
      lt_add_of_pos_right _ (by positivity)
    _ = _ := by ring

lemma mesh_step {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    1 / (x+h)^5 + 1 / (4*h*(x+h)^4) ≤ 1 / (4*h*x^4) := by
  field_simp
  ring_nf
  linarith [show 0 < h^5 by positivity, show 0 < h^4*x by positivity,
    show 0 < h^3*x^2 by positivity, show 0 < h^2*x^3 by positivity]

lemma reciprocal_tail (s : Finset ℕ) (h : ℕ) (hh : 0 < h)
    (sep : ∀ d ∈ s, ∀ e ∈ s, d < e → d+h ≤ e)
    (q : ℕ) (hq : 0 < q) (lower : ∀ d ∈ s, q ≤ d) :
    (∑ d ∈ s, 1 / (d:ℝ)^5) ≤ 1 / (q:ℝ)^5 + 1 / (4*h*(q:ℝ)^4) := by
  induction s using Finset.strongInductionOn generalizing q with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let d := s.min' hs
      have hd : d ∈ s := s.min'_mem hs
      have hdq := lower d hd
      have hrest : ∀ e ∈ s.erase d, d+h ≤ e := by
        intro e he
        obtain ⟨hne, hem⟩ := mem_erase.mp he
        exact sep d hd e hem (lt_of_le_of_ne (s.min'_le e hem) hne.symm)
      have tail := ih (s.erase d) (erase_ssubset hd)
        (fun a ha b hb => sep a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        (d+h) (by omega) hrest
      rw [Nat.cast_add] at tail
      rw [← add_sum_erase _ _ hd]
      have pos : 0 < d := hq.trans_le hdq
      have step := mesh_step (x := (d:ℝ)) (h := (h:ℝ)) (by positivity) (by positivity)
      have le : (q:ℝ) ≤ d := by exact_mod_cast hdq
      exact add_le_add (one_div_le_one_div_of_le (by positivity) (by gcongr))
        ((tail.trans step).trans (one_div_le_one_div_of_le (by positivity) (by gcongr)))
    · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
      positivity

lemma normalized_tail (m k : ℕ) (hm : 1 < m) (hk : 0 < k)
    (upper : (m+k)^5 ≤ ∑ d ∈ m.divisors, d^5) :
    5 * (k:ℝ) < m * ∑ d ∈ m.divisors.erase 1, 1 / (d:ℝ)^5 := by
  have pos : 0 < m := by omega
  have one := Nat.one_mem_divisors.mpr pos.ne'
  have growth := (fifth_growth (m := m) hk).trans_le upper
  rw [← Nat.sum_div_divisors m (fun d => d^5), ← add_sum_erase _ _ one, Nat.div_one] at growth
  have diff : 5*k*m^4 < ∑ d ∈ m.divisors.erase 1, (m/d)^5 := by omega
  have scaled : (5:ℝ)*k*m^4 < ∑ d ∈ m.divisors.erase 1, ((m/d : ℕ) : ℝ)^5 := by
    exact_mod_cast diff
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (m:ℝ)^4)
  refine scaled.trans_le (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have mem := mem_of_mem_erase hd
  have nonzero := Nat.pos_of_mem_divisors mem
  rw [Nat.cast_div (Nat.mem_divisors.mp mem).1 (by positivity), div_pow]
  ring

lemma window (m k : ℕ) (hm : 1 < m) (hk : 0 < k)
    (upper : (m+k)^5 ≤ ∑ d ∈ m.divisors, d^5) :
    5*k*m.minFac^5 < m*(m.divisors.card - 1) ∧
    20*k*m.minFac^5 < m*(m.minFac + 4) ∧
    (Odd m → 40*k*m.minFac^5 < m*(m.minFac + 8)) := by
  let s := m.divisors.erase 1
  let q := m.minFac
  have pos : 0 < m := by omega
  have hq : 0 < q := Nat.minFac_pos m
  have lower : ∀ d ∈ s, q ≤ d := by
    intro d hd
    obtain ⟨hne,mem⟩ := mem_erase.mp hd
    have := Nat.pos_of_mem_divisors mem
    exact Nat.minFac_le_of_dvd (by omega) (Nat.mem_divisors.mp mem).1
  have norm := normalized_tail m k hm hk upper
  have mesh (h : ℕ) (hh : 0 < h) (sep : ∀ d ∈ s, ∀ e ∈ s, d < e → d+h ≤ e) :
      20*h*k*q^5 < m*(q+4*h) := by
    have bound := norm.trans_le (mul_le_mul_of_nonneg_left
      (reciprocal_tail s h hh sep q hq lower) (Nat.cast_nonneg m))
    field_simp at bound
    have realbound : 20*(h:ℝ)*k*q^5 < m*(q+4*(h:ℝ)) := by linarith only [bound]
    exact_mod_cast realbound
  constructor
  · have sum_le : (∑ d ∈ s, 1 / (d:ℝ)^5) ≤ ∑ _d ∈ s, 1 / (q:ℝ)^5 := by
      apply sum_le_sum
      intro d hd
      have le : (q:ℝ) ≤ d := by exact_mod_cast lower d hd
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have bound := norm.trans_le (mul_le_mul_of_nonneg_left sum_le (Nat.cast_nonneg m))
    have size : s.card = m.divisors.card - 1 := card_erase_of_mem (Nat.one_mem_divisors.mpr pos.ne')
    rw [sum_const, nsmul_eq_mul,size] at bound
    field_simp at bound
    exact_mod_cast bound
  · constructor
    · simpa [q] using mesh 1 one_pos (by intros; omega)
    · intro odd
      have sep : ∀ d ∈ s, ∀ e ∈ s, d < e → d+2 ≤ e := by
        intro d hd e he hde
        have h1 := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.mem_divisors.mp (mem_of_mem_erase hd)).1)
        have h2 := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.mem_divisors.mp (mem_of_mem_erase he)).1)
        omega
      change 20*2*k*q^5 < m*(q+4*2)
      exact mesh 2 (by decide) sep

lemma paired_bound (m : ℕ) : a m ≤ 2 * ∑ d ∈ m.divisors, d^5 := by
  calc
    a m ≤ ∑ d ∈ m.divisors, (d^5 + (m/d)^5) := by
      apply sum_le_sum
      intro d _
      rcases le_total d (m/d) with le|le
      · rw [max_eq_right le]; omega
      · rw [max_eq_left le]; omega
    _ = _ := by rw [sum_add_distrib,Nat.sum_div_divisors m (fun d => d^5),two_mul]

lemma paired_strict {m : ℕ} (hm : 1 < m) (composite : ¬ m.Prime) : 2*m^5 < a m := by
  obtain ⟨d,hd,hd2,hdm⟩ := (Nat.not_prime_iff_exists_dvd_lt hm).mp composite
  have h0 : m ≠ 0 := by omega
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr h0
  have h2 : m ∈ m.divisors.erase 1 := mem_erase.mpr ⟨hm.ne',Nat.mem_divisors_self m h0⟩
  have h3 : d ∈ (m.divisors.erase 1).erase m := mem_erase.mpr ⟨hdm.ne,
    mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨hd,h0⟩⟩⟩
  have low : 0 < ∑ t ∈ (m.divisors.erase 1).erase m, (max t (m/t))^5 := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3)
    exact pow_pos ((show 0 < d by omega).trans_le (le_max_left _ _)) _
  rw [a, ← add_sum_erase _ _ h1, ← add_sum_erase _ _ h2, Nat.div_one, Nat.div_self (by omega),
    max_eq_right hm.le,max_eq_left hm.le]
  omega

/-- Pairing removes two endpoints at once, so on the paired branch the
divisor-count estimate improves by more than a factor of two. -/
lemma paired_window (m k : ℕ) (hm : 1 < m) (hk : 0 < k) (eq : a m = 2*(m+k)^5) :
    10*k*m.minFac^5 < m*(m.divisors.card - 2) := by
  let s := (m.divisors.erase 1).erase m
  have pos : 0 < m := by omega
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr pos.ne'
  have h2 : m ∈ m.divisors.erase 1 := mem_erase.mpr ⟨hm.ne',Nat.mem_divisors_self m pos.ne'⟩
  have sz : s.card = m.divisors.card - 2 := by
    unfold s
    rw [card_erase_of_mem h2, card_erase_of_mem h1]; omega
  have small (d : ℕ) (hd : d ∈ s) : max d (m/d) * m.minFac ≤ m := by
    obtain ⟨ne, hd'⟩ := mem_erase.mp hd
    obtain ⟨ne1, mem⟩ := mem_erase.mp hd'
    have dvd := (Nat.mem_divisors.mp mem).1
    have hd0 := Nat.pos_of_mem_divisors mem
    have prod := Nat.mul_div_cancel' dvd
    have lower : 2 ≤ m/d := by
      have := Nat.div_pos (Nat.le_of_dvd pos dvd) hd0
      by_contra! bad
      rw [show m/d = 1 by omega, mul_one] at prod
      exact ne prod
    have q := Nat.minFac_le_of_dvd lower (Nat.div_dvd_of_dvd dvd)
    have q' := Nat.minFac_le_of_dvd (show 2 ≤ d by omega) dvd
    rcases le_total d (m/d) with h|h
    · rw [max_eq_right h,mul_comm]
      exact (Nat.mul_le_mul_right _ q').trans prod.le
    · rw [max_eq_left h]
      exact (Nat.mul_le_mul_left _ q).trans prod.le
  have bound : (∑ d ∈ s, max d (m/d) ^ 5) * m.minFac^5 ≤ (m.divisors.card-2)*m^5 := by
    rw [sum_mul, ← sz, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro d hd
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (small d hd) 5
  rw [a, ← add_sum_erase _ _ h1, ← add_sum_erase _ _ h2, Nat.div_one, Nat.div_self pos,
    max_eq_right hm.le, max_eq_left hm.le] at eq
  have gap : 10*k*m^4 < ∑ d ∈ s, max d (m/d)^5 := by
    have h := fifth_growth (m := m) hk
    unfold s
    linarith only [h, eq]
  have hi := (Nat.mul_lt_mul_of_pos_right gap (pow_pos (Nat.minFac_pos m) 5)).trans_le bound
  apply Nat.lt_of_mul_lt_mul_right (a := m^4)
  calc
    _ = 10*k*m^4*m.minFac^5 := by ring
    _ < (m.divisors.card-2)*m^5 := hi
    _ = _ := by ring

-- Separated-factor lemmas from the accepted R1.H1.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab2f37d1206daa8fafc81f8c2af5d9bc07463272/reductions/oeis-a297844.R1.H1.R1.lean#L20-L75 (via LTS Wiki)
theorem split_divisors (prime cofactor : ℕ) (primality : prime.Prime) (positive : 0 < cofactor) :
    (prime * cofactor).divisors = cofactor.divisors ∪ cofactor.divisors.image (prime * ·) := by
  ext divisor
  rw [mem_union, mem_image]
  have nonzero := (Nat.mul_pos primality.pos positive).ne'
  constructor
  · intro present
    have divides := (Nat.mem_divisors.mp present).1
    by_cases multiple : prime ∣ divisor
    · obtain ⟨smaller, rfl⟩ := multiple
      exact Or.inr ⟨smaller, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left primality.pos divides,
        positive.ne'⟩, rfl⟩
    · have coprime := (primality.coprime_iff_not_dvd.mpr multiple).symm
      exact Or.inl (Nat.mem_divisors.mpr ⟨coprime.dvd_of_dvd_mul_left divides, positive.ne'⟩)
  · rintro (present | ⟨smaller, present, rfl⟩)
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp present).1.trans (Nat.dvd_mul_left _ _), nonzero⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left prime (Nat.mem_divisors.mp present).1, nonzero⟩

theorem split_disjoint (prime cofactor : ℕ) (positive : 0 < cofactor) (larger : cofactor < prime) :
    Disjoint cofactor.divisors (cofactor.divisors.image (prime * ·)) := by
  rw [Finset.disjoint_left]
  intro divisor present image
  obtain ⟨small, member, rfl⟩ := mem_image.mp image
  have upper := Nat.le_of_dvd positive (Nat.mem_divisors.mp present).1
  have smallPositive := Nat.pos_of_mem_divisors member
  have lower := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < prime) smallPositive) (Nat.dvd_mul_right prime small)
  omega

theorem separated_formula (prime cofactor : ℕ) (primality : prime.Prime)
    (positive : 0 < cofactor) (larger : cofactor < prime) :
    a (prime * cofactor) = 2 * (prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5) := by
  have injective : Function.Injective (prime * ·) := fun _ _ => Nat.eq_of_mul_eq_mul_left primality.pos
  rw [a, split_divisors prime cofactor primality positive, sum_union (split_disjoint prime cofactor positive larger),
    sum_image (fun _ _ _ _ eq => injective eq)]
  have smallSum : (∑ divisor ∈ cofactor.divisors, max divisor (prime * cofactor / divisor) ^ 5) =
      prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
    calc
      _ = ∑ divisor ∈ cofactor.divisors, prime ^ 5 * (cofactor / divisor) ^ 5 := by
        apply sum_congr rfl
        intro divisor mem
        have div := (Nat.mem_divisors.mp mem).1
        have small := Nat.le_of_dvd positive div
        have nonzero := Nat.pos_of_mem_divisors mem
        have quotientPositive := Nat.div_pos small nonzero
        have lower := Nat.le_of_dvd (Nat.mul_pos primality.pos quotientPositive) (Nat.dvd_mul_right prime (cofactor / divisor))
        rw [Nat.mul_div_assoc prime div, max_eq_right (by omega), mul_pow]
      _ = _ := by rw [← Finset.mul_sum, Nat.sum_div_divisors cofactor (fun divisor => divisor ^ 5)]
  have largeSum : (∑ divisor ∈ cofactor.divisors, max (prime * divisor) (prime * cofactor / (prime * divisor)) ^ 5) =
      prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro divisor mem
    have bound := Nat.div_le_self cofactor divisor
    have lower := Nat.le_of_dvd (Nat.mul_pos primality.pos (Nat.pos_of_mem_divisors mem)) (Nat.dvd_mul_right prime divisor)
    rw [Nat.mul_div_mul_left _ _ primality.pos, max_eq_left (by omega), mul_pow]
  rw [smallSum, largeSum, two_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab2f37d1206daa8fafc81f8c2af5d9bc07463272/reductions/oeis-a297844.R1.H1.R1.lean#L87-L102 (via LTS Wiki)
theorem fifth_equivalence (prime cofactor root : ℕ) (primality : prime.Prime)
    (positive : 0 < cofactor) (larger : cofactor < prime) :
    a (prime * cofactor) = 2 * root ^ 5 ↔ ∃ smaller : ℕ, root = prime * smaller ∧
      (∑ divisor ∈ cofactor.divisors, divisor ^ 5) = smaller ^ 5 := by
  rw [separated_formula prime cofactor primality positive larger]
  constructor
  · intro equality
    have power := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) equality
    have divides : prime ∣ root ^ 5 := by
      rw [← power]; exact (dvd_pow_self prime (by decide : (5 : ℕ) ≠ 0)).trans (Nat.dvd_mul_right _ _)
    obtain ⟨smaller, rfl⟩ := primality.dvd_of_dvd_pow divides
    rw [mul_pow] at power
    exact ⟨smaller, rfl, Nat.eq_of_mul_eq_mul_left (pow_pos primality.pos _) power⟩
  · rintro ⟨smaller, rfl, form⟩; rw [form, mul_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab2f37d1206daa8fafc81f8c2af5d9bc07463272/reductions/oeis-a297844.R1.lean#L21-L25 (via LTS Wiki)
theorem a_prime (m : ℕ) (hm : m.Prime) : a m = 2 * m ^ 5 := by
  unfold a
  rw [hm.divisors, Finset.sum_pair (Ne.symm hm.one_lt.ne'), Nat.div_one,
    Nat.div_self hm.pos, max_eq_right hm.one_lt.le, max_eq_left hm.one_lt.le]
  ring

/-- A common divisor of all larger partners also divides the root, even
at the prime two where the defining equation has an extra factor. -/
lemma root_factor {g y : ℕ} (hg : 0 < g) (div : g^5 ∣ 2*y^5) : g ∣ y := by
  obtain ⟨b,hb⟩ := div
  have h : (2*y)^5 = g^5 * (16*b) := by
    rw [mul_pow]
    linarith only [congrArg (fun z : ℕ => 16*z) hb]
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp (dvd_of_mul_right_eq _ h.symm)
  rw [hz,mul_pow] at h
  have h5 := Nat.eq_of_mul_eq_mul_left (pow_pos hg _) h
  have dz : 2 ∣ z := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ z^5 by rw [h5]; omega)
  obtain ⟨t,rfl⟩ := dz
  exact ⟨t, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hz]; ring)⟩

lemma large_exponent (q e k : ℕ) (prime : q.Prime) (big : 1 < q^e) (pos : 0 < k)
    (eq : a (q^e) = 2*(q^e+k)^5) : 12 ≤ e := by
  by_contra! small
  let g := q^(e-5)
  have hg : 0 < g := pow_pos prime.pos _
  have common (d : ℕ) (hd : d ∈ (q^e).divisors) : g ∣ max d (q^e/d) := by
    obtain ⟨dv,ne⟩ := Nat.mem_divisors.mp hd
    have either : max d (q^e/d) ∣ q^e := by
      rcases le_total d (q^e/d) with h|h
      · rw [max_eq_right h]; exact Nat.div_dvd_of_dvd dv
      · rw [max_eq_left h]; exact dv
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow prime).mp either
    have size : q^e ≤ (q^j)^2 := by
      rw [← hj, sq]
      exact (Nat.mul_div_cancel' dv).symm.le.trans (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
    rw [← pow_mul, Nat.pow_le_pow_iff_right prime.one_lt] at size
    rw [hj]
    exact Nat.pow_dvd_pow _ (by omega : e-5 ≤ j)
  have div : g^5 ∣ 2*(q^e+k)^5 := by
    rw [← eq, a]
    exact Finset.dvd_sum fun d hd => pow_dvd_pow_of_dvd (common d hd) _
  have dk : g ∣ k := (Nat.dvd_add_right (Nat.pow_dvd_pow q (Nat.sub_le e 5))).mp (root_factor hg div)
  have kg := Nat.le_of_dvd pos dk
  have mf : (q^e).minFac = q := by
    have pr := Nat.minFac_prime big.ne'
    exact ((Nat.prime_dvd_prime_iff_eq pr prime).mp (pr.dvd_of_dvd_pow (Nat.minFac_dvd _)))
  have card : (q^e).divisors.card = e+1 := by rw [Nat.divisors_prime_pow prime,card_map,card_range]
  have bound := paired_window _ _ big pos eq
  rw [mf,card] at bound
  have le : q^e ≤ k*q^5 := by
    calc
      _ ≤ q^(e-5+5) := Nat.pow_le_pow_right prime.pos (by omega)
      _ = g*q^5 := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ kg
  exact (not_lt_of_ge (show q^e * (e+1-2) ≤ 10*k*q^5 by
    calc
      _ ≤ k*q^5*10 := Nat.mul_le_mul le (by omega)
      _ = _ := by ring)) bound

lemma ordinary_strict {m : ℕ} (hm : 1 < m) : m^5 < ∑ d ∈ m.divisors, d^5 := by
  have nz : m ≠ 0 := by omega
  have h : 1 ∈ m.divisors.erase m := mem_erase.mpr ⟨hm.ne, Nat.one_mem_divisors.mpr nz⟩
  have le := Finset.single_le_sum (f := fun d => d^5) (fun _ _ => Nat.zero_le _) h
  rw [← add_sum_erase _ _ (Nat.mem_divisors_self _ nz)]
  exact lt_add_of_pos_right _ ((by decide : 0 < (1:ℕ)^5).trans_le le)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297844.main := by
  intro ordinary balanced p m hm ha
  by_cases unit : m = 1
  · subst m
    simp [a] at ha
    omega
  have big : 1 < m := by omega
  by_cases prime : m.Prime
  · rw [a_prime m prime] at ha
    have e : m ^ 5 = p ^ 5 := by omega
    rwa [← Nat.pow_left_injective (by decide : (5:ℕ) ≠ 0) e]
  have larger : m < p := by
    by_contra! le
    have lt := paired_strict big prime
    rw [ha] at lt
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))) lt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le larger.le
  have hk : 0 < k := by omega
  by_cases split : ∃ q b : ℕ, q.Prime ∧ m = q*b ∧ b < q
  · obtain ⟨q,b,hq,rfl,small⟩ := split
    have hb : 0 < b := Nat.pos_of_mul_pos_left hm
    have hb' : 1 < b := by
      by_contra! low
      have e : b = 1 := by omega
      exact prime (by simpa [e] using hq)
    obtain ⟨y, -, eq⟩ := (fifth_equivalence q b _ hq hb small).mp ha
    have more : b < y := by
      by_contra! le
      exact (not_lt_of_ge (Nat.pow_le_pow_left le 5)) ((ordinary_strict hb').trans_eq eq)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le more.le
    have hj : 0 < j := by omega
    obtain ⟨cnt,tail,odd⟩ := window b j hb' hj eq.symm.le
    exact (ordinary b j hb' hj cnt tail odd eq).elim
  · have le := paired_bound m
    rw [ha] at le
    obtain ⟨-,tail,odd⟩ := window m k big hk (Nat.le_of_mul_le_mul_left le (by decide : 0 < 2))
    apply balanced m k big prime _ _ hk (paired_window m k big hk ha) tail odd ha
    · exact fun q b hq eq => le_of_not_gt fun h => split ⟨q,b,hq,eq,h⟩
    · intro q e hq eq
      subst m
      exact large_exponent q e k hq big hk ha

end OMA.R_oeis_a297844_R2
