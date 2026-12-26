import OMAReductions.R_mo_191889_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Prime-factor decomposition of the large-parameter fourth-power census

Every solution to x^4 + y^4 = b * z^2 < 3088257489493360278725196965477359217
with 10000 < b, squarefree b, b | z, and coprime positive x, y writes as
x^4 + y^4 = b^3 * k^2 with all prime factors of k congruent to 1 modulo 8.

We prove Lucas's theorem (k != 1) via Gaussian cube factorization and infinite
descent on z^2 + 3*u^4 = v^4, giving k >= 17 and b <= 220261480241.
Since 17*41*73*89*97*113*137 > 220261480241, b has at most 6 distinct prime
factors. We also establish the local congruences modulo 16, 5, 13, 29, the
congruent-number right triangle of area 2*b, and reusable lattice-reduction and
Hensel-lifting theorems for downstream leaves.

The remaining space splits into four disjoint hypotheses:
- H1: omega(b) = 6 (all k >= 17, b <= 220261480241),
- H2: omega(b) = 5 and k >= 337 (b <= 30071232849),
- H3: omega(b) <= 5 and 17 <= k <= 313,
- H4: omega(b) <= 4 and k >= 337 (b <= 30071232849).
-/

namespace OMA.R_mo_191889_R1_H3_R2

/-- Six prime factors of b, covering all cofactors k >= 17. -/
def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 220261480241 → b.primeFactors.card = 6 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) →
    17 ≤ k → (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3 * k^2 → b^3 * k^2 < 3088257489493360278725196965477359217 → False

/-- Five prime factors of b with cofactor k >= 337 (hence b <= 30071232873). -/
def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232873 → b.primeFactors.card = 5 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) →
    337 ≤ k → (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3 * k^2 → b^3 * k^2 < 3088257489493360278725196965477359217 → False

/-- Small cofactors 17 <= k <= 313 with at most five prime factors of b. -/
def H3 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 220261480241 → b.primeFactors.card ≤ 5 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) →
    17 ≤ k → k ≤ 313 → (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3 * k^2 → b^3 * k^2 < 3088257489493360278725196965477359217 → False

/-- At most four prime factors of b with cofactor k >= 337 (hence b <= 30071232873). -/
def H4 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232873 → b.primeFactors.card ≤ 4 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) →
    337 ≤ k → (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3 * k^2 → b^3 * k^2 < 3088257489493360278725196965477359217 → False

section Arithmetic

theorem not_four {x y : ℕ} (hc : x.Coprime y) : ¬ 4 ∣ x^4 + y^4 := by
  intro h
  have tab : ∀ i j : Fin 4, (i.val^4 + j.val^4) % 4 = 0 →
      i.val % 2 = 0 ∧ j.val % 2 = 0 := by decide
  have congr := ((Nat.mod_modEq x 4).pow 4).add ((Nat.mod_modEq y 4).pow 4)
  have h0 : ((x % 4)^4 + (y % 4)^4) % 4 = 0 := congr.trans h.modEq_zero_nat
  obtain ⟨hx, hy⟩ := tab ⟨x % 4, Nat.mod_lt _ (by decide)⟩ ⟨y % 4, Nat.mod_lt _ (by decide)⟩ h0
  change (x % 4) % 2 = 0 at hx
  change (y % 4) % 2 = 0 at hy
  rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)] at hx
  rw [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 4)] at hy
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
  rw [show x.gcd y = 1 from hc] at hd
  norm_num at hd

theorem prime_residue {x y p : ℕ} (hc : x.Coprime y) (hp : p.Prime)
    (hne : p ≠ 2) (hd : p ∣ x^4 + y^4) : p % 8 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^4 + y^4) p).mpr hd
  push_cast at hz
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy
    have hx : (x : ZMod p) = 0 := by simpa [hy] using hz
    have gd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x p).mp hx)
      ((ZMod.natCast_eq_zero_iff y p).mp hy)
    rw [show x.gcd y = 1 from hc] at gd
    exact hp.not_dvd_one gd
  let u := (x : ZMod p) / y
  have hu4 : u^4 = -1 := by
    change ((x : ZMod p) / y)^4 = -1
    rw [div_pow, div_eq_iff (pow_ne_zero _ hy)]
    linear_combination hz
  have hu8 : u^8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, hu4]; norm_num
  have hnot : u^4 ≠ 1 := by
    rw [hu4]
    intro he
    have htwo : (2 : ZMod p) = 0 := by linear_combination -he
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
    have := hp.two_le
    omega
  have hd8 := orderOf_dvd_of_pow_eq_one hu8
  have hd4 : ¬ orderOf u ∣ 4 := fun h => hnot (orderOf_dvd_iff_pow_eq_one.mp h)
  have order : orderOf u = 8 := by
    have le := Nat.le_of_dvd (by decide : 0 < 8) hd8
    generalize hh : orderOf u = m at *
    interval_cases m <;> norm_num at *
  have une : u ≠ 0 := by intro h; simp [h] at hu8
  have div := ZMod.orderOf_dvd_card_sub_one une
  rw [order] at div
  obtain ⟨j, hj⟩ := div
  have := hp.two_le
  omega

theorem triangle_of_quartic {x y z b : ℚ} (hx : 0 < x) (hxy : x < y) (hz : 0 < z)
    (he : x^4 + y^4 = b * z^2) :
    ∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * b := by
  let u := x^4 + y^4
  let v := 2 * x^2 * y^2
  let w := y^4 - x^4
  let t := x * y * z
  have hy := hx.trans hxy
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := sub_pos.mpr (pow_lt_pow_left₀ hxy hx.le (by decide : 4 ≠ 0))
  have ht : 0 < t := by dsimp [t]; positivity
  have rel : w^2 = u^2 - v^2 := by dsimp [u, v, w]; ring
  have size : 2 * u * v = 4 * b * t^2 := by dsimp [u, v, t]; rw [he]; ring
  refine ⟨w^2 / (t * w), (2 * u * v) / (t * w), (u^2 + v^2) / (t * w), by positivity,
    by positivity, by positivity, ?_, ?_⟩
  · rw [div_pow, div_pow, div_pow, ← add_div]
    apply congrArg (fun q : ℚ => q / (t * w)^2)
    rw [rel]; ring
  · rw [size]
    field_simp [ht.ne', hw.ne']

private theorem gunit_fourth (u : GaussianIntˣ) : (u : GaussianInt)^4 = 1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (show (-1 : ℤ) ≤ 0 by decide) (u : GaussianInt)).mpr u.isUnit
  generalize eq : (u : GaussianInt) = v at h ⊢
  obtain ⟨a, b⟩ := v
  change a * a - (-1) * b * b = 1 at h
  have al : -1 ≤ a := by
    by_contra! e
    nlinarith [sq_nonneg b, mul_nonneg (show 0 ≤ -a - 2 by omega) (show 0 ≤ -a + 2 by omega)]
  have ah : a ≤ 1 := by
    by_contra! e
    nlinarith [sq_nonneg b, mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ a + 2 by omega)]
  have bl : -1 ≤ b := by
    by_contra! e
    nlinarith [sq_nonneg a, mul_nonneg (show 0 ≤ -b - 2 by omega) (show 0 ≤ -b + 2 by omega)]
  have bh : b ≤ 1 := by
    by_contra! e
    nlinarith [sq_nonneg a, mul_nonneg (show 0 ≤ b - 2 by omega) (show 0 ≤ b + 2 by omega)]
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

private theorem quartic_coprime {x y b z : ℕ} (hc : x.Coprime y) (hb : Odd b)
    (he : x^4 + y^4 = b * z^2) :
    let a : GaussianInt := ⟨(x : ℤ)^2, (y : ℤ)^2⟩
    IsCoprime a (star a) := by
  let a : GaussianInt := ⟨(x : ℤ)^2, (y : ℤ)^2⟩
  let i : GaussianInt := ⟨0, 1⟩
  change IsCoprime a (star a)
  have hz : Odd z := by
    rcases Nat.even_or_odd z with ev | od
    · have h4 : 2^2 ∣ z^2 := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ev) 2
      exact (not_four hc (he ▸ dvd_mul_of_dvd_right h4 b)).elim
    · exact od
  have plus : a + star a = 2 * (x : GaussianInt)^2 := by
    ext <;> simp [a, star, pow_two]
    ring
  have minus : (-i) * (a - star a) = 2 * (y : GaussianInt)^2 := by
    ext <;> simp [a, i, star, pow_two]
    ring
  have prod : a * star a = ((b * z^2 : ℕ) : GaussianInt) := by
    rw [← he, Zsqrtd.natCast_val]
    ext <;> simp [a, star] <;> ring
  have cps := ((hc.pow_left 2).pow_right 2).isCoprime.map (Int.castRingHom GaussianInt)
  have oddN := Nat.coprime_two_left.mpr (hb.mul (hz.pow (n := 2)))
  have cp2 := oddN.isCoprime.map (Int.castRingHom GaussianInt)
  simp only [Int.coe_castRingHom, Nat.cast_pow, Int.cast_pow, Int.cast_natCast] at cps
  change IsCoprime (2 : GaussianInt) ((b * z^2 : ℕ) : GaussianInt) at cp2
  apply IsRelPrime.isCoprime
  intro d da dc
  have dx := plus ▸ dvd_add da dc
  have dy := minus ▸ dvd_mul_of_dvd_right (dvd_sub da dc) (-i)
  have d2 : d ∣ 2 := by
    obtain ⟨j, k, eq⟩ := cps
    have ds := dvd_add (dvd_mul_of_dvd_left dx j) (dvd_mul_of_dvd_left dy k)
    convert ds using 1
    linear_combination -2 * eq
  exact cp2.isRelPrime d2 (prod ▸ dvd_mul_of_dvd_left da _)

private theorem quartic_norm (x y : ℕ) :
    (⟨(x : ℤ)^2, (y : ℤ)^2⟩ : GaussianInt).norm = ((x^4 + y^4 : ℕ) : ℤ) := by
  simp [Zsqrtd.norm]
  ring

private theorem strip_norm_square {a : GaussianInt} {b z : ℕ}
    (cp : IsCoprime a (star a)) (hz : 0 < z) (he : a.norm = (b : ℤ) * (z : ℤ)^2) :
    ∃ B W : GaussianInt, a = B * W^2 ∧ B.norm = b ∧ W.norm = z := by
  have prod : a * star a = (b : GaussianInt) * (z : GaussianInt)^2 := by
    rw [← Zsqrtd.norm_eq_mul_conj, he]
    push_cast
    rfl
  have scalar : (z : GaussianInt)^2 ∣ a * star a := prod ▸ dvd_mul_left _ _
  obtain ⟨d, e, da, ec, hde⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self (z : GaussianInt) (by decide : 2 ≠ 0)).trans scalar)
  have sd : star d ∣ star a := map_dvd (starRingEnd GaussianInt) da
  have se : star e ∣ a := by
    have h := map_dvd (starRingEnd GaussianInt) ec
    simpa only [starRingEnd_apply, star_star] using h
  have rev : (z : GaussianInt) = star e * star d := by
    simpa only [star_natCast, star_mul] using congrArg star hde
  have cpd := cp.of_isCoprime_of_dvd_left da
  have cpe := cp.of_isCoprime_of_dvd_left se
  have dse : d ∣ star e :=
    (cpd.of_isCoprime_of_dvd_right sd).dvd_of_dvd_mul_right
      (rev ▸ hde.symm ▸ dvd_mul_right d e)
  have sed : star e ∣ d :=
    (cpe.of_isCoprime_of_dvd_right ec).dvd_of_dvd_mul_right
      (hde ▸ rev.symm ▸ dvd_mul_right (star e) (star d))
  have en : d.norm = e.norm := by
    simpa using Zsqrtd.norm_eq_of_associated (by decide : (-1 : ℤ) ≤ 0)
      (associated_of_dvd_dvd dse sed)
  have normZ := congrArg Zsqrtd.norm hde
  rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, ← en] at normZ
  have dn : d.norm = (z : ℤ) := (sq_eq_sq₀ (GaussianInt.norm_nonneg d) (by positivity)).mp
    (by simpa [pow_two] using normZ.symm)
  have d2 : d^2 ∣ a := cpd.pow_left.dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (hde ▸ dvd_mul_right d e) 2).trans scalar)
  obtain ⟨B, hab⟩ := d2
  have n := congrArg Zsqrtd.norm hab
  simp only [Zsqrtd.norm_mul, pow_two, dn, he] at n
  have bn : B.norm = (b : ℤ) := by
    have zz : (z : ℤ) * (z : ℤ) ≠ 0 := by positivity
    exact mul_right_cancel₀ zz (by linear_combination -n)
  exact ⟨B, d, hab.trans (mul_comm _ _), bn, dn⟩

private theorem cube_of_norm {a : GaussianInt} {b : ℕ} (hc : IsCoprime a (star a))
    (hn : a.norm = (b : ℤ)^3) : ∃ B : GaussianInt, a = B^3 ∧ B.norm = b := by
  have prod : a * star a = (b : GaussianInt)^3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn]
    push_cast
    rfl
  obtain ⟨d, ⟨u, hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hc prod
  let B := d * (u : GaussianInt)^3
  have cube : a = B^3 := by
    rw [← hu]
    dsimp [B]
    rw [mul_pow]
    have e := gunit_fourth u
    calc d^3 * (u : GaussianInt) = d^3 * (((u : GaussianInt)^4)^2 * (u : GaussianInt)) := by
          rw [e]; ring
      _ = d^3 * ((u : GaussianInt)^3)^3 := by ring
  refine ⟨B, cube, (Odd.strictMono_pow (by decide : Odd 3)).injective ?_⟩
  rw [← hn, cube]
  simp [pow_succ]

/-- Gaussian factorization x^2 + i*y^2 = B^3 * W^2 for powerful fourth-power sums. -/
theorem powerful_descent {b k x y : ℕ} (hb : Odd b) (hk : 0 < k) (hc : x.Coprime y)
    (he : x^4 + y^4 = b^3 * k^2) :
    ∃ B W : GaussianInt, (⟨(x : ℤ)^2, (y : ℤ)^2⟩ : GaussianInt) = B^3 * W^2 ∧
      B.norm = b ∧ W.norm = k := by
  let a : GaussianInt := ⟨(x : ℤ)^2, (y : ℤ)^2⟩
  have cp : IsCoprime a (star a) :=
    quartic_coprime hc hb (he.trans (by ring : b^3 * k^2 = b * (b * k)^2))
  have hn : a.norm = ((b^3 : ℕ) : ℤ) * (k : ℤ)^2 := by
    rw [quartic_norm, he]
    push_cast
    rfl
  obtain ⟨D, W, eq, dn, wn⟩ := strip_norm_square cp hk hn
  have da : D ∣ a := eq ▸ dvd_mul_right _ _
  have dc : star D ∣ star a := map_dvd (starRingEnd GaussianInt) da
  obtain ⟨B, cube, bn⟩ := cube_of_norm
    ((cp.of_isCoprime_of_dvd_left da).of_isCoprime_of_dvd_right dc) (by simpa using dn)
  exact ⟨B, W, eq.trans (by rw [cube]), bn, wn⟩

private theorem gaussian_cube {x y b : ℕ} (hc : x.Coprime y) (hodd : Odd b)
    (he : x^4 + y^4 = b^3) :
    ∃ m n : ℤ, (x : ℤ)^2 = m * (m^2 - 3 * n^2) ∧ (y : ℤ)^2 = n * (3 * m^2 - n^2) ∧
      m^2 + n^2 = (b : ℤ) := by
  obtain ⟨B, fac, hn⟩ := cube_of_norm
    (quartic_coprime (z := b) hc hodd (he.trans (by ring)))
    (by rw [quartic_norm, he]; push_cast; rfl)
  obtain ⟨m, n⟩ := B
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  refine ⟨m, n, by linear_combination ex, by linear_combination ey, ?_⟩
  simpa [Zsqrtd.norm, pow_two] using hn

private theorem square_class {m c X : ℕ} (hm : 0 < m) (he : m * c = X^2) (hd : m.gcd c ∣ 3) :
    ∃ u : ℕ, m = u^2 ∨ m = 3 * u^2 := by
  let g := m.gcd c
  have hp : 0 < g := Nat.gcd_pos_of_pos_left c hm
  have dm := Nat.gcd_dvd_left m c
  have dc := Nat.gcd_dvd_right m c
  have mm : m / g * g = m := Nat.div_mul_cancel dm
  have cc : c / g * g = c := Nat.div_mul_cancel dc
  have dvd : g^2 ∣ X^2 := by rw [← he, pow_two]; exact Nat.mul_dvd_mul dm dc
  obtain ⟨v, hv⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dvd
  have eq : m / g * (c / g) = v^2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < g^2 from pow_pos hp _)
    calc m / g * (c / g) * g^2 = (m / g * g) * (c / g * g) := by ring
      _ = X^2 := by rw [mm, cc, he]
      _ = v^2 * g^2 := by rw [hv]; ring
  have cp : (m / g).Coprime (c / g) := Nat.coprime_div_gcd_div_gcd hp
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (m / g) (c / g)) by change IsUnit ((m / g).gcd (c / g)); rw [cp]; exact isUnit_one) eq
  have gor : g = 1 ∨ g = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
  rw [hu] at mm
  exact ⟨u, gor.elim (fun e => Or.inl (by simpa [e] using mm.symm))
    (fun e => Or.inr (by simpa [e, Nat.mul_comm] using mm.symm))⟩

private theorem coefficient {m n : ℤ} (cp : m.natAbs.Coprime n.natAbs) :
    m.natAbs.gcd (m^2 - 3 * n^2).natAbs ∣ 3 := by
  let g := m.natAbs.gcd (m^2 - 3 * n^2).natAbs
  have gm : g ∣ m.natAbs := Nat.gcd_dvd_left _ _
  have gf : g ∣ (m^2 - 3 * n^2).natAbs := Nat.gcd_dvd_right _ _
  have mg : (g : ℤ) ∣ m := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr gm)
  have fg : (g : ℤ) ∣ m^2 - 3 * n^2 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr gf)
  have d : (g : ℤ) ∣ 3 * n^2 := by
    have sub := dvd_sub (dvd_pow mg (by decide : 2 ≠ 0)) fg
    simpa only [sub_sub_cancel] using sub
  have dn : g ∣ 3 * n.natAbs^2 := by
    have h := Int.dvd_natAbs.mpr d
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 by decide, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat] using (Int.natCast_dvd_natCast.mp h)
  have cg : g.Coprime (n.natAbs^2) := (cp.coprime_dvd_left gm).pow_right 2
  exact cg.dvd_of_dvd_mul_right dn

private theorem coordinates_coprime {x y : ℕ} {m n : ℤ} (hc : x.Coprime y)
    (ex : (x : ℤ)^2 = m * (m^2 - 3 * n^2)) (ey : (y : ℤ)^2 = n * (3 * m^2 - n^2)) :
    m.natAbs.Coprime n.natAbs := by
  apply Nat.coprime_of_dvd
  intro p pr pm pn
  have hx := congrArg Int.natAbs ex
  have hy := congrArg Int.natAbs ey
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hx hy
  have px := pr.dvd_of_dvd_pow (show p ∣ x^2 by rw [hx]; exact dvd_mul_of_dvd_left pm _)
  have py := pr.dvd_of_dvd_pow (show p ∣ y^2 by rw [hy]; exact dvd_mul_of_dvd_left pn _)
  exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt px py) hc

private theorem absSquare (a : ℤ) : (a.natAbs : ℤ)^2 = a^2 := by
  rw [Int.natCast_natAbs, ← abs_pow, abs_of_nonneg (sq_nonneg _)]

private theorem smaller_square {A B X : ℕ} (h : A ≤ B)
    (he : X^2 = A * ((A : ℤ)^2 - 3 * (B : ℤ)^2).natAbs) :
    X^2 = A * (3 * B^2 - A^2) := by
  have le : A^2 ≤ 3 * B^2 := by have := Nat.pow_le_pow_left h 2; omega
  have e : (A : ℤ)^2 - 3 * (B : ℤ)^2 = -((3 * B^2 - A^2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub le]; push_cast; ring
  simpa only [e, Int.natAbs_neg, Int.natAbs_natCast] using he

private theorem not_three_square_sum {a b c : ℕ} (hc : 0 < c) (h : a^2 + b^2 = 3 * c^2) : False := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : 3 * c^2 ≠ 0 := by positivity
  have hm : 3 ∈ (3 * c^2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_right _ _, hn⟩
  have even := Nat.eq_sq_add_sq_iff.mp ⟨a, b, h.symm⟩ 3 hm (by decide)
  rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow (p := 3) c 2,
    padicValNat_self] at even
  rcases even with ⟨q, hq⟩
  omega

private theorem unscale {X d c : ℕ} (hd : 0 < d) (h : X^2 = d^2 * c) : ∃ w : ℕ, w^2 = c := by
  have dvd : d^2 ∣ X^2 := h ▸ dvd_mul_right _ _
  obtain ⟨w, eq⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dvd
  rw [eq, mul_pow] at h
  exact ⟨w, Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) h⟩

private theorem primitive_residues {u v z : ℕ} (cp : u.Coprime v)
    (he : z^2 + 3 * u^4 = v^4) : u % 2 = 0 ∧ v % 2 = 1 ∧ z % 2 = 1 ∧ ¬ 3 ∣ v := by
  have red (p : ℕ) : ((z % p)^2 + 3 * (u % p)^4) % p = (v % p)^4 % p := by
    have h := ((Nat.mod_modEq z p).pow 2).add (((Nat.mod_modEq u p).pow 4).mul_left 3)
    exact h.trans (he ▸ ((Nat.mod_modEq v p).pow 4).symm)
  have tab : ∀ i j k : Fin 16, (i.val^2 + 3 * j.val^4) % 16 = k.val^4 % 16 →
      j.val % 2 = 0 ∧ i.val % 2 = k.val % 2 := by decide +kernel
  have h := tab ⟨z % 16, Nat.mod_lt _ (by decide)⟩ ⟨u % 16, Nat.mod_lt _ (by decide)⟩
    ⟨v % 16, Nat.mod_lt _ (by decide)⟩ (red 16)
  change (u % 16) % 2 = 0 ∧ (z % 16) % 2 = (v % 16) % 2 at h
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] at h
  have vo : v % 2 = 1 := by
    by_contra hn
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero (by omega))) cp
  refine ⟨h.1, vo, h.2.trans vo, ?_⟩
  intro dv
  have t : ∀ i j k : Fin 9, (i.val^2 + 3 * j.val^4) % 9 = k.val^4 % 9 →
      k.val % 3 = 0 → j.val % 3 = 0 := by decide +kernel
  have e := t ⟨z % 9, Nat.mod_lt _ (by decide)⟩ ⟨u % 9, Nat.mod_lt _ (by decide)⟩
    ⟨v % 9, Nat.mod_lt _ (by decide)⟩ (red 9)
  change (v % 9) % 3 = 0 → (u % 9) % 3 = 0 at e
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at e
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
    (Nat.dvd_of_mod_eq_zero (e (Nat.mod_eq_zero_of_dvd dv))) dv) cp

private theorem square_pair {a b t : ℕ} (hab : a.Coprime b) (he : a * b = t^2) :
    ∃ m n : ℕ, a = m^2 ∧ b = n^2 := by
  have first {x y : ℕ} (hc : x.Coprime y) (h : x * y = t^2) : ∃ s : ℕ, x = s^2 := by
    exact exists_eq_pow_of_mul_eq_pow
      (show IsUnit (gcd x y) by change IsUnit (x.gcd y); rw [hc]; exact isUnit_one) h
  obtain ⟨m, hm⟩ := first hab he
  obtain ⟨n, hn⟩ := first hab.symm ((mul_comm b a).trans he)
  exact ⟨m, n, hm, hn⟩

private theorem split_quartic {u v z : ℕ} (up : 0 < u) (cp : u.Coprime v)
    (he : z^2 + 3 * u^4 = v^4) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ v^2 = a^2 + 3 * c^2 ∧ u^2 = 2 * a * c := by
  obtain ⟨ue, vo, zo, h3⟩ := primitive_residues cp he
  obtain ⟨h, uh⟩ := Nat.dvd_of_mod_eq_zero ue
  have zv : z < v^2 := by
    by_contra! hn
    have le := Nat.pow_le_pow_left hn 2
    rw [show (v^2)^2 = v^4 by ring] at le
    have := pow_pos up 4
    omega
  have vodd : v^2 % 2 = 1 := by rw [Nat.pow_mod, vo]
  let F := (v^2 + z) / 2
  let G := (v^2 - z) / 2
  have sum : F + G = v^2 := by dsimp [F, G]; omega
  have diff : G + z = F := by dsimp [F, G]; omega
  have gp : 0 < G := by dsimp [G]; omega
  have fp : 0 < F := by omega
  have prod : F * G = 3 * (2 * h^2)^2 := by
    have hq : (F + G)^2 = z^2 + 3 * (2 * h)^4 := by rw [sum, ← uh, he]; ring
    rw [← diff] at hq ⊢
    nlinarith only [hq]
  have cop : F.Coprime G := by
    apply Nat.coprime_of_dvd
    intro p pr df dg
    have dv : p ∣ v := pr.dvd_of_dvd_pow (sum ▸ dvd_add df dg)
    have dz : p ∣ z := (Nat.dvd_add_iff_right dg).mpr (diff ▸ df)
    have d3 : p ∣ 3 * u^4 := (Nat.dvd_add_iff_right (dvd_pow dz (by decide : 2 ≠ 0))).mpr
      (he ▸ dvd_pow dv (by decide : 4 ≠ 0))
    rcases pr.dvd_mul.mp d3 with q | q
    · have e := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp q
      exact h3 (e ▸ dv)
    · exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt (pr.dvd_of_dvd_pow q) dv) cp
  have split (A B : ℕ) (ap : 0 < A) (bp : 0 < B) (ab : A.Coprime B)
      (su : A + B = v^2) (mul : A * B = 3 * (2 * h^2)^2) (d : 3 ∣ B) :
      ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ v^2 = a^2 + 3 * c^2 ∧ u^2 = 2 * a * c := by
    obtain ⟨D, bd⟩ := d
    have ac := ab.coprime_dvd_right (bd ▸ dvd_mul_left D 3)
    have sq : A * D = (2 * h^2)^2 := by rw [bd] at mul; nlinarith only [mul]
    obtain ⟨a, c, aa, cc⟩ := square_pair ac sq
    have eq : a * c = 2 * h^2 := (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, ← aa, ← cc]; exact sq)
    refine ⟨a, c, by by_contra! hn; simp [aa, show a = 0 by omega] at ap,
      by by_contra! hn; simp [bd, cc, show c = 0 by omega] at bp, ?_, ?_⟩
    · rw [← su, aa, bd, cc]
    · rw [uh, show 2 * a * c = 2 * (a * c) by ring, eq]; ring
  have d : 3 ∣ F * G := prod ▸ dvd_mul_right _ _
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp d with f | g
  · exact split G F gp fp cop.symm ((add_comm G F).trans sum) ((mul_comm G F).trans prod) f
  · exact split F G fp gp cop sum prod g

private theorem descend_slope {u v a c : ℕ} (ap : 0 < a) (cp : 0 < c)
    (vv : v^2 = a^2 + 3 * c^2) (uu : u^2 = 2 * a * c) :
    ∃ s t w : ℕ, 0 < t ∧ t.Coprime s ∧ s < v ∧ w^2 + 3 * t^4 = s^4 := by
  let p := v + a
  let g := p.gcd c
  let A := p / g
  let B := c / g
  have pp : 0 < p := by dsimp [p]; omega
  have gp : 0 < g := Nat.gcd_pos_of_pos_left c pp
  have dp : g ∣ p := Nat.gcd_dvd_left p c
  have dc : g ∣ c := Nat.gcd_dvd_right p c
  have ga : g * A = p := Nat.mul_div_cancel' dp
  have gb : g * B = c := Nat.mul_div_cancel' dc
  have AP : 0 < A := Nat.div_pos (Nat.le_of_dvd pp dp) gp
  have BP : 0 < B := Nat.div_pos (Nat.le_of_dvd cp dc) gp
  have ab : A.Coprime B := Nat.coprime_div_gcd_div_gcd gp
  have ident : (g * A)^2 = 3 * (g * B)^2 + 2 * a * p := by
    rw [ga, gb]; dsimp only [p]; nlinarith only [vv]
  have ge : 3 * B^2 ≤ A^2 := by
    by_contra! lt
    have neg := Nat.mul_lt_mul_of_pos_left lt (pow_pos gp 2)
    nlinarith only [neg, ident, Nat.zero_le (2 * a * p)]
  let D := A^2 - 3 * B^2
  have sub : 3 * B^2 + D = A^2 := Nat.add_sub_of_le ge
  have gd : g^2 * D = 2 * a * p := by
    have eq := congrArg (fun n => g^2 * n) sub
    nlinarith only [eq, ident]
  have raw : (u * p)^2 = (g^2)^2 * (A * B * D) := by
    calc (u * p)^2 = (2 * a * p) * (p * c) := by rw [mul_pow, uu]; ring
      _ = (g^2 * D) * ((g * A) * (g * B)) := by rw [gd, ga, gb]
      _ = _ := by ring
  obtain ⟨w, hw⟩ := unscale (pow_pos gp 2) raw
  have bd : B.Coprime D := by
    apply Nat.coprime_of_dvd
    intro l pr lb ld
    have h : l ∣ A^2 := sub ▸ dvd_add (dvd_mul_of_dvd_right (dvd_pow lb (by decide : 2 ≠ 0)) 3) ld
    exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt (pr.dvd_of_dvd_pow h) lb) ab
  obtain ⟨t, w', tb, hw'⟩ := square_pair (ab.symm.mul_right bd)
    (show B * (A * D) = w^2 by rw [hw]; ring)
  have tp : 0 < t := by by_contra! hn; simp [tb, show t = 0 by omega] at BP
  have gcd3 : A.gcd D ∣ 3 := by
    let d := A.gcd D
    have da : d ∣ A := Nat.gcd_dvd_left _ _
    have dd : d ∣ D := Nat.gcd_dvd_right _ _
    have d3 : d ∣ 3 * B^2 := (Nat.dvd_add_iff_left dd).mpr (sub ▸ dvd_pow da (by decide : 2 ≠ 0))
    exact ((ab.coprime_dvd_left da).pow_right 2).dvd_of_dvd_mul_right d3
  obtain ⟨s, hs | hs⟩ := square_class AP hw' gcd3
  · have sp : 0 < s := by by_contra! hn; simp [hs, show s = 0 by omega] at AP
    obtain ⟨w0, eq⟩ := unscale sp (show w'^2 = s^2 * D by rw [← hw', hs])
    have av : a < v := by
      by_contra! va
      have bad := Nat.pow_le_pow_left va 2
      have pos := pow_pos cp 2
      omega
    have below : s < v := by
      have bound : A ≤ p := Nat.div_le_self _ _
      change A ≤ v + a at bound
      by_contra! vs
      have square := Nat.pow_le_pow_left vs 2
      have tw : 2 ≤ v := by omega
      have two := Nat.mul_le_mul_right v tw
      rw [← pow_two] at two
      omega
    have cop : t.Coprime s := ab.symm.coprime_dvd_left
      (tb ▸ dvd_pow_self t (by decide : 2 ≠ 0)) |>.coprime_dvd_right
      (hs ▸ dvd_pow_self s (by decide : 2 ≠ 0))
    refine ⟨s, t, w0, tp, cop, below, ?_⟩
    rw [hs, tb] at sub
    rw [eq]
    nlinarith only [sub]
  · have sp : 0 < s := by by_contra! hn; simp [hs, show s = 0 by omega] at AP
    have Dform : D = 3 * (3 * s^4 - t^4) := by
      dsimp only [D]; rw [hs, tb, Nat.mul_sub]; congr 1 <;> ring
    obtain ⟨j, eq⟩ := unscale (show 0 < 3 * s by positivity)
      (show w'^2 = (3 * s)^2 * (3 * s^4 - t^4) by rw [← hw', hs, Dform]; ring)
    have small : t^4 ≤ 3 * s^4 := by rw [hs, tb] at ge; nlinarith only [ge]
    have add := Nat.sub_add_cancel small
    exact (not_three_square_sum (pow_pos sp 2)
      (show j^2 + (t^2)^2 = 3 * (s^2)^2 by rw [eq]; nlinarith only [add])).elim

private theorem no_primitive_quartic (v : ℕ) :
    ∀ u z : ℕ, 0 < u → u.Coprime v → z^2 + 3 * u^4 = v^4 → False := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro u z up cp he
    obtain ⟨a, c, ap, cpos, vv, uu⟩ := split_quartic up cp he
    obtain ⟨s, t, w, tp, cop, lt, eq⟩ := descend_slope ap cpos vv uu
    exact ih s lt t w tp cop eq

theorem quartic_three {u v z : ℕ} (up : 0 < u) (he : z^2 + 3 * u^4 = v^4) : False := by
  let g := u.gcd v
  let U := u / g
  let V := v / g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ up
  have du : g ∣ u := Nat.gcd_dvd_left _ _
  have gu : g * U = u := Nat.mul_div_cancel' du
  have gv : g * V = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have eq : z^2 + g^4 * (3 * U^4) = g^4 * V^4 := by
    rw [← gu, ← gv] at he
    nlinarith only [he]
  have le : 3 * U^4 ≤ V^4 := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h (pow_pos gp 4)
    omega
  have sq : z^2 = (g^2)^2 * (V^4 - 3 * U^4) := by
    rw [show (g^2)^2 = g^4 by ring, Nat.mul_sub]; omega
  obtain ⟨w, hw⟩ := unscale (pow_pos gp 2) sq
  exact no_primitive_quartic V U w (Nat.div_pos (Nat.le_of_dvd up du) gp)
    (Nat.coprime_div_gcd_div_gcd gp) (by omega)

private theorem small_magnitude {u v s t X : ℕ} (up : 0 < u)
    (vp : 0 < v) (ss : s = 1 ∨ s = 3) (tt : t = 1 ∨ t = 3)
    (cp : (s * u^2).Coprime (t * v^2)) (le : s * u^2 ≤ t * v^2)
    (h : X^2 = (s * u^2) * (3 * (t * v^2)^2 - (s * u^2)^2)) : False := by
  rcases ss with rfl | rfl
  · simp only [one_mul] at h le
    obtain ⟨w, hw⟩ := unscale up h
    have posT : 0 < t := by omega
    have posN : 0 < t * v^2 := by positivity
    have ll : (u^2)^2 ≤ 3 * (t * v^2)^2 := by have := Nat.pow_le_pow_left le 2; omega
    exact not_three_square_sum posN (show w^2 + (u^2)^2 = 3 * (t * v^2)^2 by omega)
  · rcases tt with rfl | rfl
    · simp only [one_mul] at h le
      have f : 3 * (v^2)^2 - (3 * u^2)^2 = 3 * (v^4 - 3 * u^4) := by
        rw [Nat.mul_sub]
        congr 1 <;> ring
      have hx : X^2 = (3 * u)^2 * (v^4 - 3 * u^4) := by rw [h, f]; ring
      obtain ⟨w, hw⟩ := unscale (show 0 < 3 * u by positivity) hx
      have ll := Nat.pow_le_pow_left le 2
      have u4 : (3 * u^2)^2 = 9 * u^4 := by ring
      have v4 : (v^2)^2 = v^4 := by ring
      rw [u4, v4] at ll
      exact quartic_three up (show w^2 + 3 * u^4 = v^4 by omega)
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) (dvd_mul_right _ _) (dvd_mul_right _ _)) cp

private theorem cube_excluded_odd {b x y : ℕ}
    (hodd : Odd b) (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) (he : x^4 + y^4 = b^3) : False := by
  obtain ⟨m, n, ex, ey, _⟩ := gaussian_cube hc hodd he
  let A := m.natAbs
  let B := n.natAbs
  have xx : x^2 = A * (m^2 - 3 * n^2).natAbs := by
    simpa only [A, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs ex
  have yy : y^2 = B * (n^2 - 3 * m^2).natAbs := by
    have e : (n^2 - 3 * m^2).natAbs = (3 * m^2 - n^2).natAbs := by
      rw [← neg_sub (3 * m^2) (n^2), Int.natAbs_neg]
    simpa only [B, e, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs ey
  have ap : 0 < A := by
    by_contra! h
    have ha : A = 0 := by omega
    simp [ha] at xx
    omega
  have bp : 0 < B := by
    by_contra! h
    have hn : B = 0 := by omega
    simp [hn] at yy
    omega
  have cp := coordinates_coprime hc ex ey
  obtain ⟨u, hu⟩ := square_class ap xx.symm (coefficient cp)
  obtain ⟨v, hv⟩ := square_class bp yy.symm (coefficient cp.symm)
  have pos {M t : ℕ} (h : M = t^2 ∨ M = 3 * t^2) (hM : 0 < M) : 0 < t := by
    by_contra! small
    have z : t = 0 := by omega
    simp [z] at h
    omega
  have up := pos hu ap
  have vp := pos hv bp
  have repr {M t : ℕ} (h : M = t^2 ∨ M = 3 * t^2) :
      ∃ s : ℕ, (s = 1 ∨ s = 3) ∧ M = s * t^2 := by
    rcases h with e | e
    · exact ⟨1, Or.inl rfl, by simpa using e⟩
    · exact ⟨3, Or.inr rfl, e⟩
  obtain ⟨s, ss, es⟩ := repr hu
  obtain ⟨t, tt, et⟩ := repr hv
  rw [← absSquare m, ← absSquare n] at xx yy
  rcases le_total A B with le | le
  · have e := smaller_square le xx
    rw [es, et] at e le
    exact small_magnitude up vp ss tt (by rwa [← es, ← et]) le e
  · have e := smaller_square le yy
    rw [es, et] at e le
    exact small_magnitude vp up tt ss (by rw [← es, ← et]; exact cp.symm) le e

/-- Lucas's theorem: no sum of two coprime positive fourth powers is a cube. -/
theorem lucas_no_cubes {b x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : x.Coprime y) (he : x^4 + y^4 = b^3) : False := by
  rcases Nat.even_or_odd b with even | odd
  · have h2 : 2 ∣ b := even_iff_two_dvd.mp even
    have d4 : 4 ∣ b^3 := (pow_dvd_pow_of_dvd h2 2).trans (pow_dvd_pow b (by decide : 2 ≤ 3))
    exact not_four hc (he ▸ d4)
  · exact cube_excluded_odd odd hx hy hc he

theorem cofactor_residues {b k x y : ℕ} (kp : 0 < k) (cop : x.Coprime y)
    (pr : ∀ p ∈ k.primeFactors, p % 8 = 1) (he : x^4 + y^4 = b^3 * k^2) :
    b % 16 = 1 ∧ (b^3 * k^2) % 5 ∈ [1, 2] ∧ (b^3 * k^2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b^3 * k^2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27] := by
  have list_prod (l : List ℕ) : (∀ p ∈ l, p % 8 = 1) → l.prod % 8 = 1 := by
    induction l with
    | nil => decide
    | cons p l ih =>
      intro mem
      have a := mem p List.mem_cons_self
      have c := ih (fun q h => mem q (List.mem_cons_of_mem _ h))
      rw [List.prod_cons, Nat.mul_mod, a, c]
  have k8 : k % 8 = 1 := by
    rw [← Nat.prod_primeFactorsList kp.ne']
    apply list_prod
    intro p h
    exact pr p (List.mem_toFinset.mpr h)
  have b2 : b % 2 = 1 := by
    by_contra! h
    have d : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    have four : 4 ∣ b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2 ≤ 3))
    exact not_four cop (he ▸ dvd_mul_of_dvd_left four _)
  have cast (p : ℕ) : (x : ZMod p)^4 + (y : ZMod p)^4 = ((b^3 * k^2 : ℕ) : ZMod p) := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) he
  have test16 : ∀ a c : ZMod 16, a.val % 2 = 1 → c.val % 8 = 1 → ∀ i j : ZMod 16,
      i^4 + j^4 = a^3 * c^2 → a.val = 1 := by decide +kernel
  have s := test16 (b : ZMod 16) (k : ZMod 16)
  simp only [ZMod.val_natCast] at s
  have r16 := s (by omega) (by omega) (x : ZMod 16) (y : ZMod 16) (by simpa using cast 16)
  have gate (p : ℕ) (vals : List ℕ) (hp : 1 < p) (ok : ∀ i j : ZMod p,
      (i ≠ 0 ∨ j ≠ 0) → (i^4 + j^4).val ∈ vals) : (b^3 * k^2) % p ∈ vals := by
    have nz : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 := by
      by_contra! eq
      exact (Nat.not_coprime_of_dvd_of_dvd hp ((ZMod.natCast_eq_zero_iff _ _).mp eq.1)
        ((ZMod.natCast_eq_zero_iff _ _).mp eq.2)) cop
    have h := ok (x : ZMod p) (y : ZMod p) nz
    rwa [cast p, ZMod.val_natCast] at h
  exact ⟨r16, gate 5 _ (by decide) (by decide +kernel), gate 13 _ (by decide) (by decide +kernel),
    gate 29 _ (by decide) (by decide +kernel)⟩

/-- Seven distinct primes congruent to 1 mod 8 have product exceeding 220261480241. -/
theorem prime_card_le_six {b : ℕ} (hb : b ≤ 220261480241) (hsq : Squarefree b)
    (hres : ∀ p ∈ b.primeFactors, p % 8 = 1) : b.primeFactors.card ≤ 6 := by
  by_contra! h7
  let l := b.primeFactors.sort (· ≤ ·)
  have hlen : l.length = b.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hnd : l.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hlt : l.Pairwise (· < ·) := (Finset.pairwise_sort b.primeFactors (· ≤ ·)).and hnd |>.imp
    (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)
  have hmem : ∀ p ∈ l, p.Prime ∧ p % 8 = 1 := by
    intro p hp
    have hpf : p ∈ b.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact ⟨(Nat.mem_primeFactors.mp hpf).1, hres p hpf⟩
  have hprod : l.prod = b := by
    have hperm : l.Perm b.primeFactors.toList := b.primeFactors.sort_perm_toList (· ≤ ·)
    rw [hperm.prod_eq, Finset.prod_toList]
    exact Nat.prod_primeFactors_of_squarefree hsq
  have small_primes : ∀ p : Fin 137, p.val.Prime → p.val % 8 = 1 →
      p.val ∈ [17, 41, 73, 89, 97, 113] := by decide +kernel
  have step (p : ℕ) (hp : p.Prime ∧ p % 8 = 1) (hlt' : p < 137) : p ∈ [17, 41, 73, 89, 97, 113] :=
    small_primes ⟨p, hlt'⟩ hp.1 hp.2
  have htake : (l.take 7).prod ∣ l.prod := by
    conv_rhs => rw [← List.take_append_drop 7 l]
    rw [List.prod_append]
    exact dvd_mul_right _ _
  have hpos_b : 0 < b := by
    by_contra! h0
    have : b = 0 := by omega
    subst this; simp at h7
  have hle_prod : (l.take 7).prod ≤ b := hprod ▸ Nat.le_of_dvd (hprod ▸ hpos_b) htake
  have hlen7 : 7 ≤ l.length := by omega
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen7
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hlt
  have h01 : a0 < a1 := hlt.1.1
  have h12 : a1 < a2 := hlt.2.1.1
  have h23 : a2 < a3 := hlt.2.2.1.1
  have h34 : a3 < a4 := hlt.2.2.2.1.1
  have h45 : a4 < a5 := hlt.2.2.2.2.1.1
  have h56 : a5 < a6 := hlt.2.2.2.2.2.1.1
  have ha0 := hmem a0 (by simp)
  have ha1 := hmem a1 (by simp)
  have ha2 := hmem a2 (by simp)
  have ha3 := hmem a3 (by simp)
  have ha4 := hmem a4 (by simp)
  have ha5 := hmem a5 (by simp)
  have ha6 := hmem a6 (by simp)
  have c0 : 17 ≤ a0 := by by_contra! h; have := step a0 ha0 (by omega); simp at this; omega
  have c1 : 41 ≤ a1 := by by_contra! h; have := step a1 ha1 (by omega); simp at this; omega
  have c2 : 73 ≤ a2 := by by_contra! h; have := step a2 ha2 (by omega); simp at this; omega
  have c3 : 89 ≤ a3 := by by_contra! h; have := step a3 ha3 (by omega); simp at this; omega
  have c4 : 97 ≤ a4 := by by_contra! h; have := step a4 ha4 (by omega); simp at this; omega
  have c5 : 113 ≤ a5 := by by_contra! h; have := step a5 ha5 (by omega); simp at this; omega
  have c6 : 137 ≤ a6 := by by_contra! h; have := step a6 ha6 (by omega); simp at this; omega
  simp only [List.take, List.prod_cons, List.prod_nil, mul_one] at hle_prod
  have hbig : 17 * (41 * (73 * (89 * (97 * (113 * 137))))) ≤
      a0 * (a1 * (a2 * (a3 * (a4 * (a5 * a6))))) := by gcongr
  omega

end Arithmetic

section LatticeTools

/-- A divisor M of x^4 + y^4 for coprime x, y yields a slope t mod M with M | t^4 + 1. -/
theorem fourth_root_slope {M x y : ℕ} (pos : 0 < M) (cop : x.Coprime y) (div : M ∣ x^4 + y^4) :
    ∃ t : ℕ, t < M ∧ M ∣ t^4 + 1 ∧ x ≡ t * y [MOD M] := by
  have : NeZero M := ⟨pos.ne'⟩
  have yc : y.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hy hM
    have hsum : p ∣ x^4 + y^4 := hM.trans div
    have hxp : p ∣ x^4 := (Nat.dvd_add_iff_left (dvd_pow hy (by decide : 4 ≠ 0))).mpr hsum
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow hxp) hy) cop
  let v := (x : ZMod M) * (y : ZMod M)⁻¹
  have hi : (y : ZMod M) * (y : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one y yc
  have hv : v * (y : ZMod M) = x := by
    dsimp only [v]
    rw [mul_assoc, mul_comm _ (y : ZMod M), hi, mul_one]
  have hz : (x : ZMod M)^4 + (y : ZMod M)^4 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr div
  have hzero : v^4 + 1 = 0 := by
    have e := congrArg (fun t : ZMod M => t * ((y : ZMod M)⁻¹)^4) hz
    rw [add_mul, ← mul_pow, ← mul_pow, hi, one_pow, zero_mul] at e
    exact e
  refine ⟨v.val, ZMod.val_lt v, (ZMod.natCast_eq_zero_iff _ _).mp ?_,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val] using hzero
  · simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hv.symm

/-- In any field, all fourth roots of -1 are r, -r, r^3, -r^3. -/
theorem four_roots_field {F : Type*} [Field F] {u r : F} (ur : u^4 = -1) (rr : r^4 = -1) :
    u = r ∨ u = -r ∨ u = r^3 ∨ u = -(r^3) := by
  have hprod : (u - r) * (u + r) * (u - r^3) * (u + r^3) = 0 := by
    have hr8 : r^8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, rr]; norm_num
    have hcalc : (u - r) * (u + r) * (u - r^3) * (u + r^3) = u^4 - r^2 * (r^4 + 1) * u^2 + r^8 := by
      ring
    rw [hcalc, ur, rr, hr8]
    ring
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hprod
  tauto

/-- Hensel uniqueness for x^4 ≡ y^4 (mod p^e) when p is odd and p does not divide y. -/
theorem lift_unique_pow {p e x y : ℕ} (prime : p.Prime) (odd : p ≠ 2) (unit : ¬ p ∣ y)
    (agree : x ≡ y [MOD p]) (four : x^4 ≡ y^4 [MOD p^e]) : x ≡ y [MOD p^e] := by
  let c := (x + y) * (x^2 + y^2)
  have hcon : c ≡ (y + y) * (y^2 + y^2) [MOD p] :=
    (agree.add Nat.ModEq.rfl).mul ((agree.pow 2).add Nat.ModEq.rfl)
  have h4y : ¬ p ∣ (y + y) * (y^2 + y^2) := by
    intro hd
    have h4 : (y + y) * (y^2 + y^2) = 4 * y^3 := by ring
    rw [h4] at hd
    rcases prime.dvd_mul.mp hd with h2 | hy3
    · have := prime.dvd_of_dvd_pow (show p ∣ 2^2 by simpa using h2)
      have := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp this
      exact odd this
    · exact unit (prime.dvd_of_dvd_pow hy3)
  have hcop : (p^e).Coprime c := by
    apply (prime.coprime_iff_not_dvd.mpr ?_).pow_left e
    intro hpc
    exact h4y (Nat.dvd_of_mod_eq_zero ((hcon.symm).trans (Nat.modEq_zero_iff_dvd.mpr hpc)))
  apply Nat.ModEq.cancel_left_of_coprime hcop
  convert four.add_right (x^3 * y + x^2 * y^2 + x * y^3) using 1 <;> dsimp [c] <;> ring

/-- Signed unique-short-vector theorem: when 2*H^2 < M, a reduced Euclid basis
(a, u), (b, -v) with 0 <= a <= H < b, 0 < u, 0 <= v, a*v + b*u = M forces any
primitive lattice point (X, Y) in [-H, H] x (0, H] to satisfy |X| = a and Y = u. -/
theorem only_candidate_signed {M H a b u v X Y : ℤ} {s : Bool}
    (hH : 0 ≤ H) (big : 2 * H^2 < M)
    (ha0 : 0 ≤ a) (haH : a ≤ H) (hbH : H < b) (hu0 : 0 < u) (hv0 : 0 ≤ v)
    (det : a * v + b * u = M)
    (t : ℤ)
    (ha_cong : M ∣ (if s then a - t * u else a + t * u))
    (hb_cong : M ∣ (if s then b + t * v else b - t * v))
    (hXY_cong : M ∣ X - t * Y)
    (hX : -H ≤ X ∧ X ≤ H) (hXne : X ≠ 0) (hY : 0 < Y ∧ Y ≤ H)
    (hcop : X.natAbs.Coprime Y.natAbs) :
    X.natAbs = a.natAbs ∧ Y = u ∧ 0 < a ∧ u ≤ H := by
  have hMpos : 0 < M := by nlinarith [sq_nonneg H]
  -- Normalize sign: replace X by (if s then X else -X) so both cases share s = true!
  let X' : ℤ := if s then X else -X
  let t' : ℤ := if s then t else -t
  have hX'_abs : X'.natAbs = X.natAbs := by cases s <;> simp [X']
  have hX'_bnd : -H ≤ X' ∧ X' ≤ H := by cases s <;> dsimp [X'] <;> omega
  have hX'_cong : M ∣ X' - t' * Y := by
    cases s
    · dsimp [X', t']
      have heq : -X - -t * Y = -(X - t * Y) := by ring
      rw [heq]; exact dvd_neg.mpr hXY_cong
    · simpa [X', t'] using hXY_cong
  have ha' : M ∣ a - t' * u := by
    cases s
    · dsimp [t']
      have heq : a - -t * u = a + t * u := by ring
      rw [heq]; simpa using ha_cong
    · simpa [t'] using ha_cong
  have hb' : M ∣ b + t' * v := by
    cases s
    · dsimp [t']
      have heq : b + -t * v = b - t * v := by ring
      rw [heq]; simpa using hb_cong
    · simpa [t'] using hb_cong
  -- Express (X', Y) = m * (a, u) + n * (b, -v) via Cramer's rule
  have hm_dvd : M ∣ v * X' + b * Y := by
    have h1 := dvd_mul_of_dvd_right hX'_cong v
    have h2 := dvd_mul_of_dvd_right hb' Y
    have hsum := dvd_add h1 h2
    have heq : v * (X' - t' * Y) + Y * (b + t' * v) = v * X' + b * Y := by ring
    rwa [heq] at hsum
  have hn_dvd : M ∣ u * X' - a * Y := by
    have h1 := dvd_mul_of_dvd_right hX'_cong u
    have h2 := dvd_mul_of_dvd_right ha' Y
    have hsub := dvd_sub h1 h2
    have heq : u * (X' - t' * Y) - Y * (a - t' * u) = u * X' - a * Y := by ring
    rwa [heq] at hsub
  obtain ⟨m, hm⟩ := hm_dvd
  obtain ⟨n, hn⟩ := hn_dvd
  have hX'eq : X' = m * a + n * b := by
    apply mul_left_cancel₀ hMpos.ne'
    calc M * X' = (a * v + b * u) * X' := by rw [det]
      _ = a * (v * X' + b * Y) + b * (u * X' - a * Y) := by ring
      _ = a * (M * m) + b * (M * n) := by rw [hm, hn]
      _ = M * (m * a + n * b) := by ring
  have hYeq : Y = m * u - n * v := by
    apply mul_left_cancel₀ hMpos.ne'
    calc M * Y = (a * v + b * u) * Y := by rw [det]
      _ = u * (v * X' + b * Y) - v * (u * X' - a * Y) := by ring
      _ = u * (M * m) - v * (M * n) := by rw [hm, hn]
      _ = M * (m * u - n * v) := by ring
  have hn0 : n = 0 := by
    by_cases huH : u ≤ H
    · -- |M * n| = |u * X' - a * Y| <= 2 * H^2 < M
      have h1 : -(2 * H^2) ≤ u * X' - a * Y := by nlinarith
      have h2 : u * X' - a * Y ≤ 2 * H^2 := by nlinarith
      rw [hn] at h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : M * n ≤ -M := by nlinarith
        linarith
      · have : M ≤ M * n := by nlinarith
        linarith
    · -- u > H and b > H: check all sign combinations of (m, n)
      have huH' : H < u := by omega
      by_contra hne
      rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
      · rcases lt_or_gt_of_ne hne with hnneg | hnpos
        · -- m <= -1, n <= -1 => X' = m*a + n*b <= -b < -H
          have : m * a + n * b ≤ -b := by nlinarith
          linarith
        · -- m <= -1, n >= 1 => Y = m*u - n*v <= -u < 0
          have : m * u - n * v ≤ -u := by nlinarith
          linarith
      · -- m = 0, n != 0 => |X'| = |n|*b >= b > H
        rw [zero_mul, zero_add] at hX'eq
        rcases lt_or_gt_of_ne hne with hnneg | hnpos
        · have : n * b ≤ -b := by nlinarith
          linarith
        · have : b ≤ n * b := by nlinarith
          linarith
      · rcases lt_or_gt_of_ne hne with hnneg | hnpos
        · -- m >= 1, n <= -1 => Y = m*u - n*v >= u > H
          have : u ≤ m * u - n * v := by nlinarith
          linarith
        · -- m >= 1, n >= 1 => X' = m*a + n*b >= b > H
          have : b ≤ m * a + n * b := by nlinarith
          linarith
  subst hn0
  simp only [zero_mul, add_zero, sub_zero] at hX'eq hYeq
  have hm_pos : 0 < m := by nlinarith
  have hm1 : m = 1 := by
    have hmn : m.natAbs ∣ X'.natAbs := by
      rw [hX'eq, Int.natAbs_mul]; exact dvd_mul_right _ _
    have hmy : m.natAbs ∣ Y.natAbs := by
      rw [hYeq, Int.natAbs_mul]; exact dvd_mul_right _ _
    have hg : m.natAbs ∣ X.natAbs.gcd Y.natAbs := by
      rw [← hX'_abs]; exact Nat.dvd_gcd hmn hmy
    rw [show X.natAbs.gcd Y.natAbs = 1 from hcop] at hg
    have := Nat.eq_one_of_dvd_one hg
    omega
  subst hm1
  simp only [one_mul] at hX'eq hYeq
  have ha_pos : 0 < a := by
    by_contra! ha0'
    have haz : a = 0 := by omega
    rw [haz] at hX'eq
    have hXz : X.natAbs = 0 := by rw [← hX'_abs, hX'eq]; rfl
    exact hXne (Int.natAbs_eq_zero.mp hXz)
  refine ⟨by rw [← hX'_abs, hX'eq], hYeq, ha_pos, by omega⟩

/-- If a prime q divides rem = c^3 * k^2, then q^2 divides rem. -/
theorem not_powerful_of_prime_exact {rem c k q : ℕ} (hq : q.Prime) (hd1 : q ∣ rem)
    (hd2 : ¬ q^2 ∣ rem) (heq : rem = c^3 * k^2) : False := by
  rw [heq] at hd1 hd2
  rcases hq.dvd_mul.mp hd1 with hc | hk
  · have hqc : q ∣ c := hq.dvd_of_dvd_pow hc
    have hq2 : q^2 ∣ c^3 := (pow_dvd_pow_of_dvd hqc 2).trans (pow_dvd_pow c (by decide : 2 ≤ 3))
    exact hd2 (dvd_mul_of_dvd_left hq2 _)
  · have hqk : q ∣ k := hq.dvd_of_dvd_pow hk
    exact hd2 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqk 2) _)

/-- If rem = c^3 * k^2 with c >= 2 and k >= 2, then rem has a divisor in [2, B] whenever rem < (B+1)^5. -/
theorem not_powerful_of_no_small_dvd {rem c k B : ℕ} (hc : 2 ≤ c) (hk : 2 ≤ k)
    (hsmall : rem < (B + 1)^5) (hnd : ∀ d, 2 ≤ d → d ≤ B → ¬ d ∣ rem)
    (heq : rem = c^3 * k^2) : False := by
  by_cases hcb : c ≤ B
  · exact hnd c hc hcb (heq ▸ dvd_mul_of_dvd_left (dvd_pow_self c (by decide : 3 ≠ 0)) _)
  · by_cases hkb : k ≤ B
    · exact hnd k hk hkb (heq ▸ dvd_mul_of_dvd_right (dvd_pow_self k (by decide : 2 ≠ 0)) _)
    · have h1 : (B + 1)^3 ≤ c^3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : (B + 1)^2 ≤ k^2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : (B + 1)^5 = (B + 1)^3 * (B + 1)^2 := by ring
      have h4 := Nat.mul_le_mul h1 h2
      omega

end LatticeTools

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1.H3 := by
  intro h1 h2 h3 h4 b z x y blo bhi hsq hres hbz hx hxy hy hcop heq hlt
  have zp : 0 < z := by
    by_contra! hz0
    have e : z = 0 := by omega
    simp [e] at heq
    omega
  have strict : x < y := by
    by_contra! hge
    have e : x = y := by omega
    have one : x = 1 := by simpa [← e] using hcop
    have two : 2 = b * z^2 := by simpa [← e, one] using heq
    have le : b ≤ b * z^2 := by simpa using Nat.mul_le_mul_left b (show 1 ≤ z^2 from pow_pos zp _)
    omega
  obtain ⟨k, hk⟩ := hbz
  have kp : 0 < k := by
    by_contra! hk0
    have e : k = 0 := by omega
    rw [hk, e] at heq
    simp at heq
    omega
  have hbk : b * z^2 = b^3 * k^2 := by rw [hk]; ring
  have heq' : x^4 + y^4 = b^3 * k^2 := heq.trans hbk
  have hlt' : b^3 * k^2 < 3088257489493360278725196965477359217 := hbk ▸ hlt
  have kres : ∀ p ∈ k.primeFactors, p % 8 = 1 := by
    intro p hp
    obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have pz : p ∣ z := hk ▸ dvd_mul_of_dvd_right dvd b
    have ps : p ∣ x^4 + y^4 := heq ▸ dvd_mul_of_dvd_right (dvd_pow pz (by decide : 2 ≠ 0)) b
    apply prime_residue hcop pr _ ps
    rintro rfl
    have four : 2^2 ∣ z^2 := pow_dvd_pow_of_dvd pz 2
    exact not_four hcop (heq ▸ dvd_mul_of_dvd_right four b)
  have kne1 : k ≠ 1 := by
    intro hk1
    exact lucas_no_cubes hx (hx.trans strict) hcop (by simpa [hk1] using heq')
  have hk17 : 17 ≤ k := by
    by_contra! hlt17
    have tab : ∀ i : Fin 17, 0 < i.val → (∀ p ∈ i.val.primeFactors, p % 8 = 1) → i.val = 1 := by
      decide +kernel
    exact kne1 (tab ⟨k, hlt17⟩ kp kres)
  have hb220 : b ≤ 220261480241 := by
    by_contra! hgt
    have hlow := Nat.mul_le_mul (Nat.pow_le_pow_left (show 220261480242 ≤ b by omega) 3)
      (Nat.pow_le_pow_left hk17 2)
    have hcut : 3088257489493360278725196965477359217 ≤ 220261480242^3 * 17^2 := by decide
    omega
  have hcard6 : b.primeFactors.card ≤ 6 := prime_card_le_six hb220 hsq hres
  have hfilt := cofactor_residues kp hcop kres heq'
  have htri := triangle_of_quartic (x := (x : ℚ)) (y := (y : ℚ)) (z := (z : ℚ)) (b := (b : ℚ))
    (by exact_mod_cast hx) (by exact_mod_cast strict) (by exact_mod_cast zp) (by exact_mod_cast heq)
  by_cases hc6 : b.primeFactors.card = 6
  · exact h1 b k x y blo hb220 hc6 hsq hres hk17 kres hfilt htri hx strict hy hcop heq' hlt'
  · have hc5 : b.primeFactors.card ≤ 5 := by omega
    by_cases hk313 : k ≤ 313
    · exact h3 b k x y blo hb220 hc5 hsq hres hk17 hk313 kres hfilt htri hx strict hy hcop heq' hlt'
    · have hk337 : 337 ≤ k := by
        by_contra! hlt337
        have tab : ∀ i : Fin 337, 314 ≤ i.val → (∀ p ∈ i.val.primeFactors, p % 8 = 1) → False := by
          decide +kernel
        exact tab ⟨k, hlt337⟩ (show 314 ≤ k by omega) kres
      have hb30 : b ≤ 30071232873 := by
        by_contra! hgt
        have hlow := Nat.mul_le_mul (Nat.pow_le_pow_left (show 30071232874 ≤ b by omega) 3)
          (Nat.pow_le_pow_left hk337 2)
        have hcut : 3088257489493360278725196965477359217 ≤ 30071232874^3 * 337^2 := by decide
        omega
      by_cases hc5' : b.primeFactors.card = 5
      · exact h2 b k x y blo hb30 hc5' hsq hres hk337 kres hfilt htri hx strict hy hcop heq' hlt'
      · exact h4 b k x y blo hb30 (by omega) hsq hres hk337 kres hfilt htri hx strict hy hcop heq' hlt'

end OMA.R_mo_191889_R1_H3_R2
