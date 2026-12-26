import OMAReductions.R_oeis_a351327_R1
import Mathlib

/-!
# A351327 via a sparse class of decimal squares

Write D for the product of the nonzero digits and strip all trailing
zeros from D(x) to get r. Consider the stronger conjecture that x
reaches 1 exactly when r is 1, 5 or 105. The three values do work.
The two hypotheses are equivalent to this classification. They test
only digit counts in a single square, with no iterates. The families
are r = 2^a 3^b 7^c and r = 5^a 3^b 7^c with a positive in the latter.
The classification implies the desired three-step bound.

Two unconditional results narrow these tests.

* Theorem candidate_bound bounds the possible exponents b in any
  interval of 10000^n consecutive values by 160 times 9008^n or
  9375^n respectively. To shift an interval, absorb a power of 3
  into A. The bound comes from missing digit 9, a period calculation
  and compression of each four-digit block at a fixed prime residue.
* Theorem image_iff describes every first image from a given number
  of decimal places by a sharp linear inequality on prime exponents.
  For normalized roots costing at most eight places, short_budget
  verifies the closure test using residues modulo 99999999.

Source: https://oeis.org/A351327
Parent: PR #178558 by @SebasBlackburn.
The roots 1, 5, 105 and the zero shift appear in the first reduction
of this step by Enrico Rubboli. Digit factor counts use @Ethant35's
proof from the independent second reduction of the root problem.
-/

-- Credit: @winsid96

namespace OMA.R_oeis_a351327_R1_H2_R2

open OMA.S_oeis_a351327

/- An elementary period calculation for the two components of 10.
The factor 80 works at both primes, including the even prime. -/
theorem period81 (p d n : ℕ) (hp : p = 2 ∨ p = 5) :
    (1 ≡ 81 ^ n [MOD p^d]) ↔ p^d ∣ 80 * n := by
  have pos : 1 ≤ 81^n := Nat.one_le_pow n 81 (by decide)
  rw [Nat.modEq_iff_dvd' pos, pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity]
  have prime : Nat.Prime p := by rcases hp with rfl | rfl <;> decide
  rw [emultiplicity_mul prime.prime]
  rcases hp with rfl | rfl
  · have h := Int.two_pow_sub_pow' (x := 81) (y := 1) n (by decide) (by decide)
    rw [one_pow] at h
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity (a := 2) (b := 80),
      ← Int.natCast_emultiplicity (a := 2) (b := n), Int.natCast_sub pos, Int.natCast_pow]
    rw [show (↑(2:ℕ) : ℤ) = 2 by rfl, show (↑(81:ℕ) : ℤ) = 81 by rfl, Int.natCast_one, h]
    rfl
  · have h := Nat.emultiplicity_pow_sub_pow prime (by decide) (x := 81) (y := 1)
      (by decide) (by decide) n
    rw [one_pow] at h
    rw [h]

theorem separate (p q A d i j : ℕ) (pq : p = 2 ∧ q = 5 ∨ p = 5 ∧ q = 2)
    (cop : Nat.Coprime q A) (le : i ≤ j) (res : i ≡ j [MOD 2 * p^d]) :
    A^2 * 9^i ≡ A^2 * 9^j [MOD p^d] ∧
    (A^2 * 9^i ≡ A^2 * 9^j [MOD 10^d] → 10^d ∣ 80 * (j - i)) := by
  have pp : p = 2 ∨ p = 5 := pq.imp And.left And.left
  have qq : q = 2 ∨ q = 5 := Or.symm (pq.imp And.right And.right)
  have prod : 10 = p*q := by rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have cp : Nat.Coprime p q := by rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp res
  let t := p^d * k
  have diff : j - i = 2*t := by rw [hk, mul_assoc]
  have split : A^2 * 9^j = A^2 * 9^i * 81^t := by
    rw [show j = i + 2*t by omega, pow_add, pow_mul, ← mul_assoc, show (9:ℕ)^2 = 81 by decide]
  rw [split]
  have left : p^d ∣ 80*t := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  constructor
  · simpa only [mul_one] using ((period81 p d t pp).mpr left).mul_left (A^2*9^i)
  · intro eq
    rw [prod, mul_pow] at eq ⊢
    have cq : Nat.Coprime q 9 := by rcases qq with rfl | rfl <;> decide
    have cc : Nat.Coprime (q^d) (A^2*9^i) := ((cop.pow_right 2).mul_right
      (cq.pow_right i)).pow_left d
    have e := eq.of_mul_left (p^d)
    have right : q^d ∣ 80*t := by
      apply (period81 q d t qq).mp
      apply Nat.ModEq.cancel_left_of_coprime cc
      simpa only [mul_one] using e
    rw [diff, mul_left_comm]
    exact dvd_mul_of_dvd_right (((cp.pow_left d).pow_right d).mul_dvd_of_dvd_of_dvd left right) _

/- Group the decimal expansion in blocks of four. A block without
a leading 9 lies below 9000. Given the residue at the p-part of
the base, we can recover the block from a shorter alphabet. -/
theorem block_bound (x k : ℕ) (clean : ∀ j, x / 10^j % 10 ≠ 9) :
    x / 10^k % 10000 < 9000 := by
  have h := clean (k+3)
  rw [pow_add, ← Nat.div_div_eq_div_mul] at h
  change x / 10^k / 1000 % 10 ≠ 9 at h
  omega

theorem restore (p q k x y : ℕ) (pq : p = 2 ∧ q = 5 ∨ p = 5 ∧ q = 2)
    (lo : x ≡ y [MOD 10^k]) (localEq : x ≡ y [MOD p^(k+4)])
    (key : x / 10^k % 10000 / p^4 = y / 10^k % 10000 / p^4) :
    x ≡ y [MOD 10^(k+4)] := by
  have prod : 10 = p*q := by rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have cp : Nat.Coprime p q := by rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have extra : x ≡ y [MOD 10^k * p^4] := by
    rw [prod, mul_pow, mul_right_comm, ← pow_add]
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((cp.pow_left _).pow_right _)).mp
      ⟨localEq, lo.of_dvd (pow_dvd_pow_of_dvd (by rw [prod]; exact dvd_mul_left _ _) k)⟩
  have rem := congrArg (fun t => t / 10^k) (show x % (10^k*p^4) = y % (10^k*p^4) from extra)
  simp only [Nat.mod_mul_right_div_self] at rem
  have mid : x / 10^k % 10000 = y / 10^k % 10000 := by
    rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at rem key <;> omega
  rw [pow_add]
  change x % (10^k*10000) = y % (10^k*10000)
  have div : x % (10^k*10000) / 10^k = y % (10^k*10000) / 10^k := by
    simpa only [Nat.mod_mul_right_div_self] using mid
  have eq : x % (10^k*10000) % 10^k = y % (10^k*10000) % 10^k := by
    simpa only [Nat.mod_mul_right_mod] using (show x % 10^k = y % 10^k from lo)
  exact (Nat.div_add_mod _ _).symm.trans ((congrArg₂ (· + ·)
    (congrArg (10^k * ·) div) eq).trans (Nat.div_add_mod _ _))

theorem encode (p q n : ℕ) (pq : p = 2 ∧ q = 5 ∨ p = 5 ∧ q = 2) :
    ∃ C : ℕ → ℕ,
      (∀ x, (∀ j, x / 10^j % 10 ≠ 9) → C x < (if p = 2 then 563 else 15)^n) ∧
      ∀ x y, (∀ j, x / 10^j % 10 ≠ 9) → (∀ j, y / 10^j % 10 ≠ 9) →
        x ≡ y [MOD p^(4*n)] → C x = C y → x ≡ y [MOD 10^(4*n)] := by
  let R := if p = 2 then 563 else 15
  induction n with
  | zero => exact ⟨fun _ => 0, by simp, by simp [Nat.ModEq]⟩
  | succ n ih =>
    obtain ⟨C,size,inj⟩ := ih
    let next := fun x : ℕ => x / 10^(4*n) % 10000 / p^4
    have range (x : ℕ) (clean : ∀ j, x / 10^j % 10 ≠ 9) : next x < R := by
      have hb := block_bound x (4*n) clean
      unfold next R
      rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num <;> omega
    refine ⟨fun x => C x * R + next x, ?_, ?_⟩
    · intro x clean
      exact (Nat.add_lt_add_left (range x clean) _).trans_le (by
        rw [← Nat.succ_mul, pow_succ]
        exact Nat.mul_le_mul_right _ (size x clean))
    · intro x y hx hy loc eq
      dsimp only at eq
      simp only [Nat.mul_succ] at loc ⊢
      have high : C x = C y := by
        have a := range x hx
        have b := range y hy
        rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [R] at a b eq <;> omega
      have low : next x = next y := by rw [high] at eq; exact Nat.add_left_cancel eq
      exact restore p q (4*n) x y pq (inj x y hx hy (loc.of_dvd (pow_dvd_pow _ (by omega))) high) loc low

/- Uniform in A. The free exponent ranges over a full block of
10^(4n) consecutive integers. A shift can be absorbed in A. -/
theorem sparse (p q A n : ℕ) (pq : p = 2 ∧ q = 5 ∨ p = 5 ∧ q = 2)
    (cop : Nat.Coprime q A) (s : Finset ℕ)
    (small : ∀ b ∈ s, b < 10^(4*n))
    (clean : ∀ b ∈ s, ∀ j, (A*3^b)^2 / 10^j % 10 ≠ 9) :
    s.card ≤ 160 * ((p^4)*(if p = 2 then 563 else 15))^n := by
  obtain ⟨C, size, inj⟩ := encode p q n pq
  let d := 4*n
  let X := fun b : ℕ => A^2 * 9^b
  have free (b : ℕ) (hb : b ∈ s) : ∀ j, X b / 10^j % 10 ≠ 9 := by
    have h := clean b hb
    rw [mul_pow, ← pow_mul, mul_comm b, pow_mul, show (3:ℕ)^2 = 9 by decide] at h
    exact h
  let R := (if p = 2 then 563 else 15)^n
  let key := fun i : ℕ => (i % (2*p^d), 80*i / 10^d, C (X i))
  let box := Finset.range (2*p^d) ×ˢ Finset.range 80 ×ˢ Finset.range R
  have mem : Set.MapsTo key ↑s ↑box := by
    intro i hi
    have pos : 0 < p := by rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    change key i ∈ box
    simp only [box, key, Finset.mem_product, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_, size _ (free i hi)⟩
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^d)).mpr
      (Nat.mul_lt_mul_of_pos_left (small i hi) (by decide))
  have uniq (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (le : i ≤ j) (eq : key i = key j) :
      i = j := by
    simp only [key, Prod.mk.injEq] at eq
    obtain ⟨loc, gap⟩ := separate p q A d i j pq cop le eq.1
    have dv := gap (inj _ _ (free i hi) (free j hj) loc eq.2.2)
    have res : 80*i ≡ 80*j [MOD 10^d] := (Nat.modEq_iff_dvd' (by omega)).mpr (by
      rw [← Nat.mul_sub]; exact dv)
    have quo := eq.2.1
    have h := Nat.div_add_mod (80*i) (10^d)
    rw [quo, show 80*i % 10^d = 80*j % 10^d from res, Nat.div_add_mod] at h
    omega
  have injection : Set.InjOn key ↑s := by
    intro i hi j hj eq
    rcases le_total i j with le | le
    · exact uniq i j hi hj le eq
    · exact (uniq j i hj hi le eq.symm).symm
  apply (Finset.card_le_card_of_injOn key mem injection).trans
  simp only [box, Finset.card_product, Finset.card_range, d, R, mul_pow, ← pow_mul]
  exact le_of_eq (by ring)

/- The exact digit budget. A digit contributes at most six units,
with weights 2, 3, 6, 6 at primes 2, 3, 5, 7. -/
theorem budget (l : List ℕ) (h : ∀ u ∈ l, 0 < u ∧ u < 10) :
    ∃ a b c w : ℕ, l.prod = 2^a * 3^b * 7^c * 5^w ∧
      2*a + 3*b + 6*c + 6*w ≤ 6*l.length := by
  induction l with
  | nil => exact ⟨0,0,0,0,rfl,le_rfl⟩
  | cons u l ih =>
    obtain ⟨a,b,c,w,eq,cost⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨lo,hi⟩ := h u (by simp)
    have piece : ∃ x y z t : ℕ, u = 2^x * 3^y * 7^z * 5^t ∧
        2*x + 3*y + 6*z + 6*t ≤ 6 := by
      interval_cases u
      · exact ⟨0,0,0,0,rfl,by decide⟩
      · exact ⟨1,0,0,0,rfl,by decide⟩
      · exact ⟨0,1,0,0,rfl,by decide⟩
      · exact ⟨2,0,0,0,rfl,by decide⟩
      · exact ⟨0,0,0,1,rfl,by decide⟩
      · exact ⟨1,1,0,0,rfl,by decide⟩
      · exact ⟨0,0,1,0,rfl,by decide⟩
      · exact ⟨3,0,0,0,rfl,by decide⟩
      · exact ⟨0,2,0,0,rfl,by decide⟩
    obtain ⟨x,y,z,t,hu,small⟩ := piece
    refine ⟨a+x,b+y,c+z,w+t,?_,by simp only [List.length_cons]; omega⟩
    rw [List.prod_cons, eq, hu]
    simp only [pow_add]
    ac_rfl

theorem normalize (x : ℕ) :
    ∃ a b c w e : ℕ, (a = 0 ∨ w = 0) ∧
      f x = (10^e * (2^a * 3^b * 7^c * 5^w))^2 ∧
      2*a + 3*b + 6*c + 6*w + 8*e ≤ 6*((Nat.digits 10 x).filter (· ≠ 0)).length := by
  obtain ⟨a,b,c,w,eq,cost⟩ := budget ((Nat.digits 10 x).filter (· ≠ 0)) (by
    intro u hu
    obtain ⟨mem, nz⟩ := List.mem_filter.mp hu
    exact ⟨Nat.pos_of_ne_zero (by simpa using nz), Nat.digits_lt_base (by decide) mem⟩)
  let e := min a w
  refine ⟨a-e,b,c,w-e,e,by unfold e; omega,?_,by unfold e; omega⟩
  have ha : 2^a = (2:ℕ)^e * 2^(a-e) := by rw [← pow_add]; congr 1; unfold e; omega
  have hw : 5^w = (5:ℕ)^e * 5^(w-e) := by rw [← pow_add]; congr 1; unfold e; omega
  unfold f
  rw [eq, ha, hw, show (10:ℕ) = 2*5 by decide, mul_pow 2 5]
  congr 1
  ring

-- Trailing-zero identity from the first reduction of this step, by Enrico Rubboli.
theorem shift (e r : ℕ) : f ((10 ^ e * r) ^ 2) = f (r ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [mul_pow, ← pow_mul, f, Nat.digits_base_pow_mul (by decide) (pow_pos hr 2)]
    simp [f]

theorem prepend (x d : ℕ) (lo : 0 < d) (hi : d < 10) :
    f (d+10*x) = d^2 * f x := by
  unfold f
  rw [Nat.digits_add 10 (by decide) d x hi (Or.inl lo.ne')]
  simp [lo.ne', mul_pow]

/- Conversely every point in the exponent budget is attainable.
Pack triples of twos as 8 and pairs of threes as 9. A leftover
two and three can share a digit 6. -/
theorem pack (N a b c w : ℕ) (h : 2*a + 3*b + 6*c + 6*w ≤ 6*N) :
    ∃ x < 10^N, f x = (2^a * 3^b * 7^c * 5^w)^2 := by
  induction N generalizing a b c w with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hw : w = 0 := by omega
    subst a b c w
    exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    have add (d i j k t : ℕ) (lo : 0 < d) (hi : d < 10)
        (budget : 2*i + 3*j + 6*k + 6*t ≤ 6*n)
        (eq : 2^a * 3^b * 7^c * 5^w = d * (2^i * 3^j * 7^k * 5^t)) :
        ∃ x < 10^(n+1), f x = (2^a * 3^b * 7^c * 5^w)^2 := by
      obtain ⟨x,hx,image⟩ := ih i j k t budget
      exact ⟨d+10*x, by rw [pow_succ']; omega, by rw [prepend x d lo hi, image, eq, mul_pow d]⟩
    by_cases hw : 1 ≤ w
    · refine add 5 a b c (w-1) (by decide) (by decide) (by omega) ?_
      rw [show (5:ℕ)^w = 5^(w-1)*5 by rw [← pow_succ, Nat.sub_add_cancel hw]]
      ring
    by_cases hc : 1 ≤ c
    · refine add 7 a b (c-1) w (by decide) (by decide) (by omega) ?_
      rw [show (7:ℕ)^c = 7^(c-1)*7 by rw [← pow_succ, Nat.sub_add_cancel hc]]
      ring
    by_cases ha : 3 ≤ a
    · refine add 8 (a-3) b c w (by decide) (by decide) (by omega) ?_
      rw [show (2:ℕ)^a = 2^(a-3)*8 by rw [show (8:ℕ) = 2^3 by decide, ← pow_add,
        Nat.sub_add_cancel ha]]
      ring
    by_cases hb : 2 ≤ b
    · refine add 9 a (b-2) c w (by decide) (by decide) (by omega) ?_
      rw [show (3:ℕ)^b = 3^(b-2)*9 by rw [show (9:ℕ) = 3^2 by decide, ← pow_add,
        Nat.sub_add_cancel hb]]
      ring
    by_cases high : a = 2
    · subst a
      refine add 4 0 b c w (by decide) (by decide) (by omega) ?_
      ring
    have aa : a ≤ 1 := by omega
    have bb : b ≤ 1 := by omega
    have cc : c = 0 := by omega
    have ww : w = 0 := by omega
    subst c w
    apply add (2^a*3^b) 0 0 0 0 (by positivity) _ (by omega) (by ring)
    interval_cases a <;> interval_cases b <;> decide

theorem image_iff (r N : ℕ) :
    (∃ x < 10^N, f x = r^2) ↔
      ∃ a b c w : ℕ, r = 2^a * 3^b * 7^c * 5^w ∧ 2*a + 3*b + 6*c + 6*w ≤ 6*N := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,b,c,w,eq,cost⟩ := budget ((Nat.digits 10 x).filter (· ≠ 0)) (by
      intro u hu
      obtain ⟨mem, nz⟩ := List.mem_filter.mp hu
      exact ⟨Nat.pos_of_ne_zero (by simpa using nz), Nat.digits_lt_base (by decide) mem⟩)
    have len : ((Nat.digits 10 x).filter (· ≠ 0)).length ≤ N :=
      (List.length_filter_le _ _).trans ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx)
    exact ⟨a,b,c,w,(Nat.pow_left_injective (by decide : 2 ≠ 0) h.symm).trans eq,by omega⟩
  · rintro ⟨a,b,c,w,rfl,cost⟩
    exact pack N a b c w cost

theorem wheel (e s : ℕ) (hs : s = 1 ∨ s = 5 ∨ s = 105) :
    (10^e * s)^2 % 99999999 ∈ [1, 100, 10000, 1000000, 25, 2500, 250000, 25000000, 11025, 1102500, 10250001, 25000110] := by
  have cycle : (100:ℕ)^4 ≡ 1 [MOD 99999999] := by decide
  have eq : (10^e * s)^2 ≡ 100^(e%4) * s^2 [MOD 99999999] := by
    rw [mul_pow, ← pow_mul, mul_comm e, pow_mul, show (10:ℕ)^2 = 100 by decide]
    have t := (cycle.pow (e/4)).mul_left (100^(e%4))
    rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at t
    exact t.mul_right _
  rw [show (10^e * s)^2 % 99999999 = 100^(e%4) * s^2 % 99999999 from eq]
  have h : e % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize e % 4 = i at h ⊢
  rcases hs with rfl | rfl | rfl <;> interval_cases i <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem short_budget (p a b c : ℕ) (hp : p = 2 ∨ p = 5)
    (cost : (if p = 2 then 2 else 6)*a + 3*b + 6*c ≤ 48)
    (hit : (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f ((p^a * 3^b * 7^c)^2) = (10^e * s)^2)) :
    p^a * 3^b * 7^c = 1 ∨ p^a * 3^b * 7^c = 5 ∨ p^a * 3^b * 7^c = 105 := by
  let bad : List ℕ := [1, 100, 10000, 1000000, 25, 2500, 250000, 25000000, 11025, 1102500, 10250001, 25000110]
  have finite : ∀ (k : Fin 9) (j : Fin (17-2*k.val)) (v : Bool)
      (i : Fin ((48-6*k.val-3*j.val)/(if v then 2 else 6)+1)),
      let r : ℕ := (if v then 2 else 5)^i.val * 3^j.val * 7^k.val
      (r = 1 ∨ r = 5 ∨ r = 105) ∨ f (r^2) % 99999999 ∉ bad := by
    unfold bad
    decide +kernel
  have result : (p^a * 3^b * 7^c = 1 ∨ p^a * 3^b * 7^c = 5 ∨ p^a * 3^b * 7^c = 105) ∨
      f ((p^a * 3^b * 7^c)^2) % 99999999 ∉ bad := by
    rcases hp with rfl | rfl
    · change 2*a + 3*b + 6*c ≤ 48 at cost
      exact finite ⟨c,by omega⟩ ⟨b,by simp; omega⟩ true ⟨a,by simp; omega⟩
    · change 6*a + 3*b + 6*c ≤ 48 at cost
      exact finite ⟨c,by omega⟩ ⟨b,by simp; omega⟩ false ⟨a,by simp; omega⟩
  obtain ⟨e,s,hs,eq⟩ := hit
  exact result.resolve_right (fun no => no (by rw [eq]; exact wheel e s hs))

-- Source for factor_counts: @Ethant35, reductions/oeis-a351327.R2.lean.
lemma factor_counts (n : ℕ) :
    let d := Nat.digits 10 n
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    f n = (2^u * 5^(d.count 5) * 3^v * 7^(d.count 7))^2 := by
  let d := Nat.digits 10 n
  let l := d.filter (· ≠ 0)
  have hs : l.toFinset ⊆ Finset.range 10 := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.digits_lt_base (by decide)
      (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)
  have hn : l.count 0 = 0 := List.count_eq_zero.mpr (by simp [l])
  have he (x : ℕ) (hx : x ≠ 0) : l.count x = d.count x :=
    List.count_filter (by simpa using hx)
  have e : l.prod = 2^(d.count 2) * 3^(d.count 3) * 4^(d.count 4) *
      5^(d.count 5) * 6^(d.count 6) * 7^(d.count 7) * 8^(d.count 8) * 9^(d.count 9) := by
    rw [Finset.prod_list_count_of_subset l _ hs]
    simp [Finset.prod_range_succ, hn, he]
  dsimp only
  unfold f
  change l.prod ^ 2 = _
  rw [e, show (4:ℕ) = 2^2 by decide, show (6:ℕ) = 2*3 by decide,
    show (8:ℕ) = 2^3 by decide, show (9:ℕ) = 3^2 by decide]
  congr 1
  simp only [← pow_mul, mul_pow, pow_add, d]
  ring

theorem exponent_eq (u w v t a b c d : ℕ)
    (h : 2^u * 5^w * 3^v * 7^t = (2:ℕ)^a * 5^b * 3^c * 7^d) :
    u = a ∧ w = b ∧ v = c ∧ t = d := by
  have two : Nat.Prime 2 := by decide
  have three : Nat.Prime 3 := by decide
  have five : Nat.Prime 5 := by decide
  have seven : Nat.Prime 7 := by decide
  have factors := congrArg Nat.factorization h
  simp (disch := positivity) only [Nat.factorization_mul,
    two.factorization_pow, three.factorization_pow, five.factorization_pow,
    seven.factorization_pow] at factors
  have see (p : ℕ) := DFunLike.congr_fun factors p
  exact ⟨by simpa using see 2, by simpa using see 5, by simpa using see 3, by simpa using see 7⟩

theorem forms (x : ℕ) : (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f x = (10^e * s)^2) ↔
    let d := Nat.digits 10 x
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    (v = 0 ∧ d.count 7 = 0 ∧ (d.count 5 = u ∨ d.count 5 = u+1)) ∨
      (v = 1 ∧ d.count 7 = 1 ∧ d.count 5 = u+1) := by
  let d := Nat.digits 10 x
  let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
  let v := d.count 3 + d.count 6 + 2*d.count 9
  let w := d.count 5
  let t := d.count 7
  have eq : f x = (2^u * 5^w * 3^v * 7^t)^2 := factor_counts x
  change _ ↔ (v = 0 ∧ t = 0 ∧ (w = u ∨ w = u+1)) ∨ (v = 1 ∧ t = 1 ∧ w = u+1)
  constructor
  · rintro ⟨e,s,hs,h⟩
    have same := Nat.pow_left_injective (by decide : 2 ≠ 0) (eq.symm.trans h)
    rw [show (10:ℕ) = 2*5 by decide, mul_pow] at same
    rcases hs with rfl | rfl | rfl
    · have a := exponent_eq u w v t e e 0 0 (by simpa using same)
      exact Or.inl ⟨a.2.2.1,a.2.2.2,Or.inl (a.2.1.trans a.1.symm)⟩
    · have a := exponent_eq u w v t e (e+1) 0 0 (by rw [same]; ring)
      exact Or.inl ⟨a.2.2.1,a.2.2.2,Or.inr (by omega)⟩
    · have a := exponent_eq u w v t e (e+1) 1 1 (by rw [same]; ring)
      exact Or.inr ⟨a.2.2.1,a.2.2.2,by omega⟩
  · rintro (⟨hv,ht,hw | hw⟩ | ⟨hv,ht,hw⟩)
    · exact ⟨u,1,Or.inl rfl,by rw [eq,hv,ht,hw,show (10:ℕ) = 2*5 by decide,mul_pow 2 5]; ring⟩
    · exact ⟨u,5,Or.inr (Or.inl rfl),by
        rw [eq,hv,ht,hw,show (10:ℕ) = 2*5 by decide,mul_pow 2 5]; ring⟩
    · exact ⟨u,105,Or.inr (Or.inr rfl),by
        rw [eq,hv,ht,hw,show (10:ℕ) = 2*5 by decide,mul_pow 2 5]; ring⟩

theorem no_nine (x : ℕ) (hit : (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f x = (10^e * s)^2)) :
    ∀ j, x / 10^j % 10 ≠ 9 := by
  have h := (forms x).mp hit
  dsimp only at h
  have absent : 9 ∉ Nat.digits 10 x := by
    apply List.count_eq_zero.mp
    omega
  intro j eq
  rw [← Nat.getD_digits x j (by decide : 2 ≤ 10), List.getD_eq_getElem?_getD] at eq
  cases hj : (Nat.digits 10 x)[j]? with
  | none => simp [hj] at eq
  | some v =>
    have nine : v = 9 := by simpa [hj] using eq
    exact absent (nine ▸ List.mem_of_getElem? hj)

theorem candidate_bound (p A n : ℕ)
    (caseP : (p = 2 ∧ Nat.Coprime 5 A) ∨ (p = 5 ∧ Nat.Coprime 2 A))
    (s : Finset ℕ) (small : ∀ b ∈ s, b < 10^(4*n))
    (hit : ∀ b ∈ s, (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f ((A*3^b)^2) = (10^e * s)^2)) :
    s.card ≤ 160 * (if p = 2 then 9008 else 9375)^n := by
  rcases caseP with ⟨rfl, cop⟩ | ⟨rfl, cop⟩
  · exact sparse 2 5 A n (Or.inl ⟨rfl,rfl⟩) cop s small (fun b hb => no_nine _ (hit b hb))
  · exact sparse 5 2 A n (Or.inr ⟨rfl,rfl⟩) cop s small (fun b hb => no_nine _ (hit b hb))

theorem fast (x : ℕ) (hit : (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f x = (10^e * s)^2)) : f^[3] x = 1 := by
  obtain ⟨e,s,hs,eq⟩ := hit
  change f (f (f x)) = 1
  rw [eq, shift]
  rcases hs with rfl | rfl | rfl <;> decide

/-- Exclude two digit patterns on squares of normalized roots coprime to five. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 48 < 2*a + 3*b + 6*c →
    let d := Nat.digits 10 (((2:ℕ)^a * 3^b * 7^c)^2)
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    ¬ ((v = 0 ∧ d.count 7 = 0 ∧ (d.count 5 = u ∨ d.count 5 = u+1)) ∨
      (v = 1 ∧ d.count 7 = 1 ∧ d.count 5 = u+1))

/-- Exclude two digit patterns on squares of normalized roots divisible by five. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 48 < 6*a + 3*b + 6*c →
    let d := Nat.digits 10 (((5:ℕ)^a * 3^b * 7^c)^2)
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    ¬ ((v = 0 ∧ d.count 7 = 0 ∧ (d.count 5 = u ∨ d.count 5 = u+1)) ∨
      (v = 1 ∧ d.count 7 = 1 ∧ d.count 5 = u+1))

theorem closed (ha : H1) (hb : H2) (p a b c : ℕ) (hp : p = 2 ∨ p = 5)
    (hit : (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f ((p^a * 3^b * 7^c)^2) = (10^e * s)^2)) :
    p^a * 3^b * 7^c = 1 ∨ p^a * 3^b * 7^c = 5 ∨ p^a * 3^b * 7^c = 105 := by
  by_cases short : (if p = 2 then 2 else 6)*a + 3*b + 6*c ≤ 48
  · exact short_budget p a b c hp short hit
  have digits := (forms _).mp hit
  rcases hp with rfl | rfl
  · change ¬ 2*a + 3*b + 6*c ≤ 48 at short
    exact (ha a b c (by omega) digits).elim
  · change ¬ 6*a + 3*b + 6*c ≤ 48 at short
    cases a with
    | zero => exact (ha 0 b c (by omega) digits).elim
    | succ k => exact (hb (k+1) b c (by omega) (by omega) digits).elim

theorem classify (ha : H1) (hb : H2) (x : ℕ) (n : ℕ) (h : f^[n] x = 1) :
    (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f x = (10^e * s)^2) := by
  induction n generalizing x with
  | zero =>
    change x = 1 at h
    subst x
    exact ⟨0,1,Or.inl rfl,by decide⟩
  | succ n ih =>
    obtain ⟨k,s,hs,good⟩ := ih (f x) h
    obtain ⟨a,b,c,w,e,hp,eq,_⟩ := normalize x
    rw [eq,shift] at good
    rcases hp with rfl | rfl
    · have rep : 2^0 * 3^b * 7^c * 5^w = (5:ℕ)^w * 3^b * 7^c := by ring
      rw [rep] at eq good
      exact ⟨e,_,closed ha hb 5 w b c (Or.inr rfl) ⟨k,s,hs,good⟩,eq⟩
    · rw [pow_zero, mul_one] at eq good
      exact ⟨e,_,closed ha hb 2 a b c (Or.inl rfl) ⟨k,s,hs,good⟩,eq⟩

theorem membership (ha : H1) (hb : H2) (x : ℕ) (hx : 0 < x) :
    IsTerm x ↔
    let d := Nat.digits 10 x
    let u := d.count 2 + 2*d.count 4 + d.count 6 + 3*d.count 8
    let v := d.count 3 + d.count 6 + 2*d.count 9
    (v = 0 ∧ d.count 7 = 0 ∧ (d.count 5 = u ∨ d.count 5 = u+1)) ∨
      (v = 1 ∧ d.count 7 = 1 ∧ d.count 5 = u+1) := by
  rw [← forms]
  constructor
  · rintro ⟨_,n,hit⟩
    exact classify ha hb x n hit
  · intro h
    exact ⟨hx, 3, fast x h⟩

/- The split is exact for the stronger digit classification.
Every normalized root is realized by the packing theorem. -/
theorem converse
    (all : ∀ x : ℕ, IsTerm x → (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f x = (10^e * s)^2))
    (p a b c : ℕ) (hp : p = 2 ∨ p = 5)
    (large : 48 < (if p = 2 then 2 else 6)*a + 3*b + 6*c) :
    ¬ (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f ((p^a * 3^b * 7^c)^2) = (10^e * s)^2) := by
  let r := p^a * 3^b * 7^c
  have big : 105 < r := by
    by_contra hn
    have bound : p^a * 3^b * 7^c ≤ 105 := Nat.le_of_not_gt hn
    have pos : 0 < p := by omega
    have hab : p^a * 3^b ≤ 105 := (Nat.le_mul_of_pos_right _ (by positivity)).trans bound
    have ha : p^a ≤ 105 := (Nat.le_mul_of_pos_right _ (by positivity)).trans hab
    have hb : 3^b ≤ 105 := (Nat.le_mul_of_pos_left _ (by positivity)).trans hab
    have hc : 7^c ≤ 105 := (Nat.le_mul_of_pos_left _ (by positivity)).trans bound
    have b5 : b < 5 := by
      by_contra! h
      exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 3) h).trans hb) (by decide)
    have c3 : c < 3 := by
      by_contra! h
      exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 7) h).trans hc) (by decide)
    rcases hp with rfl | rfl
    · have a7 : a < 7 := by
        by_contra! h
        exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ha) (by decide)
      change 48 < 2*a + 3*b + 6*c at large
      omega
    · have a3 : a < 3 := by
        by_contra! h
        exact absurd ((Nat.pow_le_pow_right (by decide : 0 < 5) h).trans ha) (by decide)
      change 48 < 6*a + 3*b + 6*c at large
      omega
  have nz : ¬ 10 ∣ r := by
    unfold r
    rcases hp with rfl | rfl
    · have h := (((by decide : Nat.Coprime 5 2).pow_right a).mul_right
        ((by decide : Nat.Coprime 5 3).pow_right b)).mul_right
          ((by decide : Nat.Coprime 5 7).pow_right c)
      intro dv
      exact absurd (h.eq_one_of_dvd (dvd_trans (by decide : 5 ∣ 10) dv)) (by decide)
    · have h := (((by decide : Nat.Coprime 2 5).pow_right a).mul_right
        ((by decide : Nat.Coprime 2 3).pow_right b)).mul_right
          ((by decide : Nat.Coprime 2 7).pow_right c)
      intro dv
      exact absurd (h.eq_one_of_dvd (dvd_trans (by decide : 2 ∣ 10) dv)) (by decide)
  have realized : ∃ x < 10^(a+b+c), f x = r^2 := by
    apply (image_iff r _).mpr
    unfold r
    rcases hp with rfl | rfl
    · exact ⟨a,b,c,0,by ring,by omega⟩
    · exact ⟨0,b,c,a,by ring,by omega⟩
  obtain ⟨x,_,eq⟩ := realized
  have pos : 0 < x := by
    by_contra! h
    have hx : x = 0 := by omega
    rw [hx, show f 0 = 1^2 by decide] at eq
    have := Nat.pow_left_injective (by decide : 2 ≠ 0) eq
    omega
  intro good
  have term : IsTerm x := ⟨pos, 4, by change f^[3] (f x) = 1; rw [eq]; exact fast _ good⟩
  obtain ⟨e,s,hs,h⟩ := all x term
  have er := Nat.pow_left_injective (by decide : 2 ≠ 0) (eq.symm.trans h)
  cases e with
  | zero => rw [pow_zero, one_mul] at er; omega
  | succ k => exact nz (by rw [er, pow_succ', mul_assoc]; exact dvd_mul_right _ _)

theorem classification_iff :
    (H1 ∧ H2) ↔ ∀ x : ℕ, IsTerm x → (∃ e s : ℕ, (s = 1 ∨ s = 5 ∨ s = 105) ∧ f x = (10^e * s)^2) := by
  constructor
  · rintro ⟨ha,hb⟩ x ⟨_,n,eq⟩
    exact classify ha hb x n eq
  · intro all
    constructor
    · intro a b c cost d u v h
      exact converse all 2 a b c (Or.inl rfl) cost ((forms _).mpr h)
    · intro a b c _ cost d u v h
      exact converse all 5 a b c (Or.inr rfl) cost ((forms _).mpr h)

theorem main : H1 → H2 → OMA.R_oeis_a351327_R1.H2 := by
  rintro ha hb x _ ⟨_,n,h⟩
  exact fast x (classify ha hb x n h)

end OMA.R_oeis_a351327_R1_H2_R2
