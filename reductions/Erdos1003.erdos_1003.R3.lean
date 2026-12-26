import FormalConjectures.ErdosProblems.«1003»
import Mathlib

/-
# A quadratic character criterion for consecutive equal totients

Reduction Erdos1003.erdos_1003.R3. Credit: @Ethant35.

The inputs are independent statements about character sums. H1 is the
classical Pólya–Vinogradov estimate restricted to positive even nonsquare
numerators. Here d ↦ J(a | d) vanishes on even d and is a nonprincipal
quadratic character modulo 4a on positive d. H2 is the open correlation
estimate, averaged over d and over a dyadic block of consecutive indices.
Neither input prescribes a factorization or a parametric family of indices.

For u and v the two positive totients, the product of the two symbols in
H2 has numerator a = 2uv(u²+v²). Fermat’s right triangle theorem shows
that a is square precisely on the diagonal, since
  4a = (u+v)^4 − (u−v)^4.
The descent proof below is credited to the corresponding LTS Wiki entries.

Put L = 1 + floor(log₂ X). H1 bounds each nonsquare row in absolute
value by X²L² for all sufficiently large X. In the square case the row
is nonnegative and counts coprime denominators. The elementary estimate
m ≤ φ(m)(1 + floor(log₂ m)) makes just one such row worth at least 3X³L².
Thus the correlation threshold identifies exactly the blocks containing
a solution, even if there is only one solution in such a block. This also
proves the converse, without imposing any additional frequency hypothesis.
-/
namespace OMA.R_Erdos1003_erdos_1003_R3
open Finset
open scoped Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/reductions/CongruentNumber.Tunnell_odd.R2.H1.R1.lean#L55-L142 (via LTS Wiki)
theorem descent_step {x y m n : ℤ} (hy : y ≠ 0)
    (h1 : x ^ 2 = m ^ 2 + n ^ 2) (h2 : y ^ 2 = 2 * m * n) (hg : Int.gcd m n = 1)
    (hm : m % 2 = 0) (hn : n % 2 = 1) :
    ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧ R ^ 2 < x ^ 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
  have hye : Even y := (Int.even_pow' two_ne_zero).mp ⟨2 * m' * n, by rw [h2]; ring⟩
  obtain ⟨y', rfl⟩ := hye
  have hy' : y' ≠ 0 := by
    rintro rfl
    exact hy (by simp)
  -- `m' * n` is a square and `m'`, `n` are coprime, so both are squares up to sign
  have h3 : m' * n = y' ^ 2 := by
    have : 4 * (m' * n) = 4 * y' ^ 2 := by linear_combination (-1 : ℤ) * h2
    linarith
  have hc : IsCoprime m' n := (Int.isCoprime_iff_gcd_eq_one.mpr hg).of_mul_left_right
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h3
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc.symm)
    (by rw [mul_comm]; exact h3)
  have hm2 : m' ^ 2 = u ^ 4 := by rcases hu with h | h <;> rw [h] <;> ring
  have hn2 : n ^ 2 = v ^ 4 := by rcases hv with h | h <;> rw [h] <;> ring
  have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy'
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rcases hu with h | h <;> exact hm'0 (by rw [h]; ring)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hv with h | h <;> exact hn0 (by rw [h]; ring)
  have hv2odd : v ^ 2 % 2 = 1 := by rcases hv with h | h <;> omega
  -- `x ^ 2 = (2 * u ^ 2) ^ 2 + (v ^ 2) ^ 2` is a second primitive Pythagorean triple
  have hpt : PythagoreanTriple (2 * u ^ 2) (v ^ 2) x := by
    show 2 * u ^ 2 * (2 * u ^ 2) + v ^ 2 * v ^ 2 = x * x
    linear_combination (-1 : ℤ) * h1 - 4 * hm2 - hn2
  have hgcd2 : Int.gcd (2 * u ^ 2) (v ^ 2) = 1 := by
    have e1 : (2 * u ^ 2) ^ 2 = (2 * m') ^ 2 := by linear_combination (-4 : ℤ) * hm2
    have e2 : (v ^ 2) ^ 2 = n ^ 2 := by linear_combination (-1 : ℤ) * hn2
    have hc2 : IsCoprime ((2 * u ^ 2) ^ 2) ((v ^ 2) ^ 2) := by
      rw [e1, e2]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
    exact Int.isCoprime_iff_gcd_eq_one.mp
      ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hc2)
  obtain ⟨M, N, hcase, hxMN, hMN, -⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpt, hgcd2⟩
  rcases hcase with ⟨-, h⟩ | ⟨h21, h22⟩
  · exfalso
    have : v ^ 2 = 2 * (M * N) := by rw [h]; ring
    omega
  -- `M * N = u ^ 2` with `M`, `N` coprime, so both are squares up to sign
  have h4 : M * N = u ^ 2 := by linarith
  obtain ⟨R, hR⟩ := Int.sq_of_gcd_eq_one hMN h4
  obtain ⟨S, hS⟩ := Int.sq_of_gcd_eq_one (by rwa [Int.gcd_comm]) (by rw [mul_comm]; exact h4)
  have hM2 : M ^ 2 = R ^ 4 := by rcases hR with h | h <;> rw [h] <;> ring
  have hN2 : N ^ 2 = S ^ 4 := by rcases hS with h | h <;> rw [h] <;> ring
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hR0 : R ≠ 0 := by
    rintro rfl
    rcases hR with h | h <;> exact hM0 (by rw [h]; ring)
  have hS0 : S ≠ 0 := by
    rintro rfl
    rcases hS with h | h <;> exact hN0 (by rw [h]; ring)
  refine ⟨R, S, v, hR0, hS0, hv0, by linear_combination (-1 : ℤ) * hM2 + hN2 - h22, ?_⟩
  -- size: `R ^ 2 ≤ R ^ 4 = M ^ 2 < M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 = x ^ 2`
  have hx2 : x ^ 2 = (M ^ 2 + N ^ 2) ^ 2 := by
    rcases hxMN with h | h
    · rw [h]
    · rw [h]
      ring
  have hR1 : 1 ≤ R ^ 2 := by
    have : 0 < R ^ 2 := by positivity
    omega
  have hN1 : 1 ≤ N ^ 2 := by
    have : 0 < N ^ 2 := by positivity
    omega
  have hR4 : R ^ 2 ≤ R ^ 4 := by nlinarith
  have ht : R ^ 2 + 1 ≤ M ^ 2 + N ^ 2 := by linarith
  have ht2 : M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 := by nlinarith
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/reductions/CongruentNumber.Tunnell_odd.R2.H1.R1.lean#L145-L227 (via LTS Wiki)
theorem fermat_right_triangle_aux : ∀ N : ℕ, ∀ x y z : ℤ, x.natAbs = N → x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y z hxN hx hy hz heq
    by_cases hg : Int.gcd x y = 1
    · -- Coprime case: `(z, y ^ 2, x ^ 2)` is a primitive Pythagorean triple.
      have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
        show z * z + y ^ 2 * y ^ 2 = x ^ 2 * x ^ 2
        linear_combination (-1 : ℤ) * heq
      have hgz : Int.gcd z (y ^ 2) = 1 := by
        have hc : IsCoprime (x ^ 4) (y ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
        have hc' : IsCoprime (x ^ 4 + y ^ 2 * (-(y ^ 2))) (y ^ 2) := hc.add_mul_left_left _
        have e : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination heq
        rw [e] at hc'
        exact Int.isCoprime_iff_gcd_eq_one.mp ((IsCoprime.pow_left_iff (by norm_num)).mp hc')
      obtain ⟨m, n, hcase, hx2, hmn, hpar⟩ :=
        PythagoreanTriple.coprime_classification.mp ⟨hpt, hgz⟩
      have hxpos : 0 < x ^ 2 := by positivity
      have hx2' : x ^ 2 = m ^ 2 + n ^ 2 := by
        rcases hx2 with h | h
        · exact h
        · exfalso
          linarith [sq_nonneg m, sq_nonneg n]
      rcases hcase with ⟨-, hy2⟩ | ⟨hz', hy2⟩
      · -- `y ^ 2 = 2 * m * n`: the descent step gives a smaller solution.
        have key : ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧
            R ^ 2 < x ^ 2 := by
          rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
          · exact descent_step hy hx2' hy2 hmn hm hn
          · exact descent_step hy (by rw [hx2']; ring) (by rw [hy2]; ring)
              (by rwa [Int.gcd_comm]) hn hm
        obtain ⟨R, S, v, hR, hS, hv, hRS, hlt⟩ := key
        exact ih R.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr hlt) R S v rfl
          hR hS hv hRS
      · -- `z = 2 * m * n` and `y ^ 2 = m ^ 2 - n ^ 2`: then `m ^ 4 - n ^ 4 = (x * y) ^ 2`.
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn1 : 0 < n ^ 2 := by positivity
        refine ih m.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr (by linarith))
          m n (x * y) rfl hm0 hn0 (mul_ne_zero hx hy) ?_
        linear_combination (-(y ^ 2)) * hx2' - (m ^ 2 + n ^ 2) * hy2
    · -- Common factor `g`: divide it out.
      have hg0 : Int.gcd x y ≠ 0 := fun h => hx (Int.gcd_eq_zero_iff.mp h).1
      obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd x y : ℤ) := ⟨_, rfl⟩
      obtain ⟨x', hx'⟩ : g ∣ x := hgdef ▸ Int.gcd_dvd_left ..
      obtain ⟨y', hy'⟩ : g ∣ y := hgdef ▸ Int.gcd_dvd_right ..
      have hgne : g ≠ 0 := by
        rw [hgdef]
        exact_mod_cast hg0
      have hdvd : g ^ 2 ∣ z := by
        have h : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨x' ^ 4 - y' ^ 4, by rw [← heq, hx', hy']; ring⟩
        exact (Int.pow_dvd_pow_iff (by norm_num)).mp h
      obtain ⟨z', hz'⟩ := hdvd
      have hx'0 : x' ≠ 0 := by
        rintro rfl
        exact hx (by rw [hx']; ring)
      have hy'0 : y' ≠ 0 := by
        rintro rfl
        exact hy (by rw [hy']; ring)
      have hz'0 : z' ≠ 0 := by
        rintro rfl
        exact hz (by rw [hz']; ring)
      have heq' : x' ^ 4 - y' ^ 4 = z' ^ 2 := by
        have h : g ^ 4 * (x' ^ 4 - y' ^ 4) = g ^ 4 * z' ^ 2 := by
          have h0 := heq
          rw [hx', hy', hz'] at h0
          linear_combination h0
        exact mul_left_cancel₀ (pow_ne_zero 4 hgne) h
      have hlt : x'.natAbs < N := by
        have h1 : x.natAbs = Int.gcd x y * x'.natAbs := by
          conv_lhs => rw [hx']
          rw [Int.natAbs_mul, hgdef, Int.natAbs_natCast]
        have h2 : 0 < x'.natAbs := Int.natAbs_pos.mpr hx'0
        have h3 : 2 ≤ Int.gcd x y := by omega
        rw [← hxN, h1]
        nlinarith
      exact ih x'.natAbs hlt x' y' z' rfl hx'0 hy'0 hz'0 heq'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/reductions/CongruentNumber.Tunnell_odd.R2.H1.R1.lean#L231-L233 (via LTS Wiki)
theorem fermat_right_triangle (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 :=
  fermat_right_triangle_aux x.natAbs x y z rfl hx hy hz

/-- The product of twice the ordinary product and the sum of squares
is square only on the positive diagonal. -/
lemma quartic_square_iff {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    IsSquare (2*u*v*(u^2+v^2)) ↔ u = v := by
  constructor
  · rintro ⟨z,hz⟩
    have hpos : 0 < z := Nat.pos_of_ne_zero fun e => by
      rw [e,mul_zero] at hz
      exact (by positivity : 0 < 2*u*v*(u^2+v^2)).ne' hz
    have hz' : (2:ℤ)*u*v*((u:ℤ)^2+(v:ℤ)^2) = (z:ℤ)*z := by exact_mod_cast hz
    by_contra hne
    apply fermat_right_triangle ((u:ℤ)+v) ((u:ℤ)-v) (2*z) (by omega) (by omega) (by omega)
    linear_combination 4*hz'
  · rintro rfl
    exact ⟨2*u^2,by ring⟩

lemma prime_ratio (S : Finset ℕ) (h : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, p ≤ (S.card+1) * ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hp := h p (mem_insert_self _ _)
    have hs : ∀ q ∈ S, 2 ≤ q := fun q hq => h _ (mem_insert_of_mem hq)
    have hsub : S ⊆ Ico 2 p := fun q hq => mem_Ico.mpr ⟨hs _ hq,hlt _ hq⟩
    have hsize : S.card ≤ p-2 := by simpa only [Nat.card_Ico] using card_le_card hsub
    have hn : p ∉ S := fun hh => (lt_irrefl p) (hlt _ hh)
    have hcoef : p*(S.card+1) ≤ (S.card+1+1)*(p-1) := by
      have hh : p-1+1=p := by omega
      linarith [show S.card+2 ≤ p by omega,congrArg (fun z : ℕ => z*S.card) hh]
    rw [prod_insert hn, card_insert_of_notMem hn, prod_insert hn]
    exact (Nat.mul_le_mul_left _ (ih hs)).trans (by
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul_right _ hcoef)

lemma totient_log_lower {m : ℕ} (hm : 0 < m) :
    m ≤ φ m * (Nat.log 2 m + 1) := by
  let S := m.primeFactors
  have hp (p : ℕ) (h : p ∈ S) := (Nat.prime_of_mem_primeFactors h).two_le
  have hs : S.card ≤ Nat.log 2 m := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      _ = ∏ _p ∈ S, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := prod_le_prod' hp
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)
  have hprod : 0 < ∏ p ∈ S, (p-1) := prod_pos fun p h => by have := hp p h; omega
  apply Nat.le_of_mul_le_mul_right _ hprod
  calc
    _ = φ m * ∏ p ∈ S, p := (Nat.totient_mul_prod_primeFactors m).symm
    _ ≤ φ m * ((S.card+1) * ∏ p ∈ S, (p-1)) := Nat.mul_le_mul_left _ (prime_ratio S hp)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

lemma coprime_blocks (m k a : ℕ) :
    (∑ d ∈ Ico a (a + k*m), if m.Coprime d then 1 else 0) = k*φ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc,
      ← sum_Ico_consecutive _ (Nat.le_add_right a (k*m)) (Nat.le_add_right _ _), ih,
      ← card_filter, Nat.filter_coprime_Ico_eq_totient, Nat.succ_mul]

lemma lower_square_sum (m Y : ℕ) :
    (((Y / m) * φ m : ℕ) : ℤ) ≤
      ∑ d ∈ Icc 1 Y, jacobiSym ((m:ℤ)^2) d := by
  have hs : Ico 1 (1+(Y/m)*m) ⊆ Icc 1 Y := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Ico.mp hd
    exact mem_Icc.mpr ⟨h1,by have := Nat.div_mul_le_self Y m; omega⟩
  have hnn (d : ℕ) : 0 ≤ jacobiSym ((m:ℤ)^2) d := by
    rw [jacobiSym.pow_left]
    exact sq_nonneg _
  rw [← coprime_blocks m (Y/m) 1,Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => hnn d))
  refine sum_le_sum fun d _ => ?_
  split_ifs with hc
  · rw [jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact hc.gcd_eq_one)]
    simp
  · simpa using hnn d

lemma log_square_bound {X u : ℕ} (hu : u ≤ 2*X) :
    Nat.log 2 (2*u^2) + 1 ≤ 6*(Nat.log 2 X + 1) := by
  let L := Nat.log 2 X + 1
  have h : X ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have hu' : 2*u^2 ≤ 2^(3+2*L) := by
    calc
      _ ≤ 2*(2*2^L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_left 2 h)) _)
      _ = _ := by rw [pow_add (2:ℕ) 3 (2*L), mul_comm 2 L, pow_mul]; ring
  have hlog := Nat.log_monotone (b:=2) hu'
  rw [Nat.log_pow (by decide)] at hlog
  unfold L at hlog
  omega

lemma coprime_lots {X u : ℕ} (hx : 1 ≤ X) (hu : 0 < u) (huX : u ≤ 2*X) :
    let L := Nat.log 2 X + 1
    let m := 2*u^2
    let Y := 64*X^3*L^3
    3*X^3*L^2 ≤ (Y/m)*φ m := by
  intro L m Y
  have hL : 1 ≤ L := by unfold L; omega
  have hm : 0 < m := by unfold m; positivity
  have h2 : m ≤ 8*X^2 := by unfold m; nlinarith [Nat.pow_le_pow_left huX 2]
  have h3 : 2*m ≤ Y := by
    unfold Y
    have := Nat.pow_le_pow_right hx (by decide : 2 ≤ 3)
    have := Nat.le_mul_of_pos_right (X^3) (Nat.pow_pos hL (n:=3))
    linarith
  have h4 : Y ≤ 2*((Y/m)*m) := by
    have := Nat.lt_mul_div_succ Y hm
    linarith
  have h5 : m ≤ φ m * (6*L) := (totient_log_lower hm).trans
    (Nat.mul_le_mul_left _ (log_square_bound huX))
  have h6 := Nat.mul_le_mul_left (Y/m) h5
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 12*L)
  unfold Y at *
  linarith [Nat.zero_le (X^3*L^3)]

lemma small_coeff {u v X : ℕ} (hu : u ≤ 2*X) (hv : v ≤ 2*X) :
    2*u*v*(u^2+v^2) ≤ 64*X^4 := by
  calc
    _ ≤ 2*(2*X)*(2*X)*((2*X)^2+(2*X)^2) := by gcongr
    _ = _ := by ring

lemma log_coeff {a X : ℕ} (ha : a ≤ 64*X^4) :
    Nat.log 2 a + 1 ≤ 11*(Nat.log 2 X+1) := by
  let L := Nat.log 2 X+1
  have hx : X ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have hpow : a ≤ 2^(6+L*4) := by
    calc
      _ ≤ 64*X^4 := ha
      _ ≤ 64*(2^L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
      _ = _ := by rw [pow_add (2:ℕ) 6 (L*4), pow_mul]; ring
  have hlog := Nat.log_monotone (b:=2) hpow
  rw [Nat.log_pow (by decide)] at hlog
  unfold L at hlog
  omega

lemma sqrt_coeff {a X : ℕ} (ha : a ≤ 64*X^4) : Nat.sqrt a ≤ 8*X^2 := by
  have hs := (Nat.sqrt_le a).trans ha
  by_contra! h
  nlinarith [Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)]

lemma conductor_bound {a X C : ℕ} (ha : a ≤ 64*X^4) (hX : 2^(88*C) ≤ X) :
    C*Nat.sqrt a*(Nat.log 2 a+1) ≤ X^2*(Nat.log 2 X + 1)^2 := by
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hX
  let L := Nat.log 2 X+1
  have hl : 88*C ≤ L := by unfold L; omega
  calc
    _ ≤ C*(8*X^2)*(11*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (sqrt_coeff ha)) (log_coeff ha)
    _ = X^2*((88*C)*L) := by ring
    _ ≤ X^2*(L*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
    _ = _ := by rw [sq L]

lemma adjacent_product (n : ℕ) : φ (n*(n+1)) = φ n * φ (n+1) :=
  Nat.totient_mul (Nat.coprime_self_add_right.mpr (by simp))

lemma row_formula (n Y : ℕ) :
    (∑ d ∈ Icc 1 Y, jacobiSym ((2:ℤ) * (φ (n*(n+1)) : ℤ)) d *
      jacobiSym (((φ n:ℤ)^2+(φ (n+1):ℤ)^2)) d) =
    ∑ d ∈ Icc 1 Y, jacobiSym ((2*φ n*φ (n+1)*((φ n)^2+(φ (n+1))^2):ℕ) : ℤ) d := by
  refine sum_congr rfl fun d _ => ?_
  rw [← jacobiSym.mul_left, adjacent_product]
  push_cast
  congr 1
  ring

lemma square_row {X n : ℕ} (hx : 1 ≤ X) (hn : n ∈ Ico X (2*X)) (he : φ n = φ (n+1)) :
    let L := Nat.log 2 X + 1
    let Y := 64*X^3*L^3
    (3:ℤ)*X^3*L^2 ≤ ∑ d ∈ Icc 1 Y,
      jacobiSym ((2*φ n*φ (n+1)*((φ n)^2+(φ (n+1))^2):ℕ) : ℤ) d := by
  intro L Y
  obtain ⟨h1,h2⟩ := mem_Ico.mp hn
  have hu := Nat.totient_pos.mpr (lt_of_lt_of_le hx h1)
  have hv := (Nat.totient_le n).trans h2.le
  have hval :
      ((2*φ n*φ (n+1)*((φ n)^2+(φ (n+1))^2):ℕ) : ℤ) = ((↑(2*(φ n)^2:ℕ):ℤ))^2 := by
    rw [← he]; push_cast; ring
  rw [hval]
  exact le_trans (by exact_mod_cast coprime_lots hx hu hv) (lower_square_sum (2*(φ n)^2) Y)

lemma signal_to_noise {P : ℕ → Prop} {R : ℕ → ℤ} {B : ℤ} {X : ℕ}
    (hX : 0 < X) (hB : 0 < B)
    (hgood : ∀ n ∈ Ico X (2*X), P n → 3*X*B ≤ R n)
    (hbad : ∀ n ∈ Ico X (2*X), ¬ P n → |R n| ≤ B) :
    (X:ℤ)*B < (∑ n ∈ Ico X (2*X), R n) ↔ ∃ n ∈ Ico X (2*X), P n := by
  have hsize : (Ico X (2*X)).card = X := by rw [Nat.card_Ico]; omega
  have hbase : (∑ _n ∈ Ico X (2*X), B) = (X:ℤ)*B := by
    rw [sum_const,nsmul_eq_mul,hsize]
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    rw [← hbase]
    exact sum_le_sum fun n hm => (abs_le.mp (hbad n hm (hn n hm))).2
  · rintro ⟨n,hn,hp⟩
    have hx : 0 < (X:ℤ)*B := by positivity
    have hnn (j : ℕ) (hj : j ∈ Ico X (2*X)) : 0 ≤ R j + B := by
      by_cases h : P j
      · linarith [hgood _ hj h]
      · linarith [(abs_le.mp (hbad _ hj h)).1]
    have h := single_le_sum (f := fun j => R j+B) hnn hn
    rw [sum_add_distrib,hbase] at h
    linarith [hgood n hn hp]

/-- The usual Pólya–Vinogradov bound, with an unspecified absolute constant,
for the nonprincipal real characters associated to positive even nonsquares. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a Y : ℕ, 0 < a → Even a → ¬ IsSquare a →
    |∑ d ∈ Icc 1 Y, jacobiSym (a:ℤ) d| ≤ ((C * Nat.sqrt a * (Nat.log 2 a + 1) : ℕ) : ℤ)

/-- An averaged correlation between the quadratic symbols of twice the
totient of a pronic number and of a sum of two squared totients. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    let L := Nat.log 2 X + 1
    (X:ℤ)^3 * (L:ℤ)^2 <
      ∑ d ∈ Icc 1 (64*X^3*L^3), ∑ n ∈ Ico X (2*X),
        jacobiSym ((2:ℤ) * (φ (n*(n+1)):ℤ)) d *
          jacobiSym ((φ n:ℤ)^2+(φ (n+1):ℤ)^2) d

lemma local_criterion (hpv : H1) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      let L := Nat.log 2 X + 1
      ((X:ℤ)^3 * (L:ℤ)^2 <
        ∑ d ∈ Icc 1 (64*X^3*L^3), ∑ n ∈ Ico X (2*X),
          jacobiSym ((2:ℤ) * (φ (n*(n+1)):ℤ)) d *
            jacobiSym ((φ n:ℤ)^2+(φ (n+1):ℤ)^2) d) ↔
        ∃ n ∈ Ico X (2*X), φ n = φ (n+1) := by
  obtain ⟨C,hC⟩ := hpv
  refine ⟨2^(88*C),?_⟩
  intro X hX L
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  let Y := 64*X^3*L^3
  let B : ℤ := (X:ℤ)^2*(L:ℤ)^2
  let R (n : ℕ) : ℤ := ∑ d ∈ Icc 1 Y,
    jacobiSym ((2*φ n*φ (n+1)*((φ n)^2+(φ (n+1))^2):ℕ) : ℤ) d
  rw [sum_comm]
  simp_rw [row_formula]
  rw [show (X:ℤ)^3 * (L:ℤ)^2 = (X:ℤ)*B by unfold B; ring]
  refine signal_to_noise (P := fun n => φ n = φ (n+1)) (R := R)
    hx (by unfold B L; positivity) ?_ ?_
  · intro n hn he
    rw [show 3*(X:ℤ)*B = 3*X^3*(L:ℤ)^2 by unfold B; ring]
    exact square_row hx hn he
  · intro n hn he
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    have hu := Nat.totient_pos.mpr (hx.trans_le hn1)
    have hv : 0 < φ (n+1) := Nat.totient_pos.mpr (by omega)
    let a := 2*φ n*φ (n+1)*((φ n)^2+(φ (n+1))^2)
    have ha : a ≤ 64*X^4 := small_coeff ((Nat.totient_le _).trans hn2.le)
      ((Nat.totient_le _).trans hn2)
    have heven : Even a := by
      unfold a
      exact ⟨φ n*φ (n+1)*((φ n)^2+(φ (n+1))^2),by ring⟩
    have hns : ¬ IsSquare a := fun hh => he ((quartic_square_iff hu hv).mp hh)
    refine (hC a Y (by unfold a; positivity) heven hns).trans ?_
    unfold B L
    exact_mod_cast conductor_bound ha hX

/-- A single equality anywhere in a block suffices for its correlation
bound, even with every other row contributing against it. -/
lemma equivalence (hpv : H1) :
    H2 ↔ Set.Infinite {n : ℕ | φ n = φ (n+1)} := by
  obtain ⟨X₀,hX₀⟩ := local_criterion hpv
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro m
    obtain ⟨X,hX,hcorr⟩ := h (max X₀ (m+1))
    obtain ⟨n,hn,he⟩ := (hX₀ X ((le_max_left _ _).trans hX)).mp hcorr
    exact ⟨n,he,((le_max_right _ _).trans hX).trans (mem_Ico.mp hn).1⟩
  · intro h M
    obtain ⟨n,hn,hgt⟩ := h.exists_gt (max X₀ M)
    exact ⟨n,by omega,(hX₀ n (by omega)).mpr ⟨n,mem_Ico.mpr ⟨le_rfl,by omega⟩,hn⟩⟩

theorem main : H1 → H2 → type_of% @Erdos1003.erdos_1003 := by
  intro hpv hcorr
  exact (equivalence hpv).mp hcorr

end OMA.R_Erdos1003_erdos_1003_R3
