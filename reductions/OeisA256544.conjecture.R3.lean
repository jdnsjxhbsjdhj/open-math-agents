import FormalConjectures.OEIS.«256544»
import Mathlib

-- Reduction OeisA256544.conjecture.R3
-- Credit: @Qwert-ly
-- Uses note #913968
/-!
# Three rounded triangular numbers via integral reflections

For d in {1,2,3,4,5,8,13,15,17,19,31,35,55} and q odd, every n is
represented at m=q²d. See oddSquareFamilies for the unconditional result.
For every other modulus, first remove odd square factors and use a
three-step greedy interval ending just before a carry at each step.
The two remaining questions separate moduli divisible by 3 from the
ones where the denominator of the reflections is invertible.

Take N=8(mn+r)+3 congruent to 2 modulo 3. Of the four reflections
with normals (1,±1,±1), at least two give integer points on the same
sphere. We delete a bad residue pattern when it has fewer than two
possible bad neighbors. On some spheres the process leaves the pattern
(1,1,3) up to signs and permutation. Two forced moves there give an
infinite descent on the difference of two coordinates. The resulting
rigidity would put every representation on the same ray up to symmetry,
contradicting a quaternion construction for N>11.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/478ff13ec7e/reductions/OeisA256544.conjecture.R1.lean (via LTS Wiki)
The Gauss argument, interval and odd-square lemmas, single-residue cases
and strong induction below are adapted from @marcusbuffett's R1.
The proof of Ankeny's squarefree three-square theorem in R1 is adapted
from SumsThreeSquares/MinkowskiConvex.lean and SumsThreeSquares/SumThreeSquares.lean
in https://github.com/pitmonticone/SumsThreeSquares, commit
b2e98cd1585300cafcc237ab5daacde565089fba, under the Apache License 2.0,
by Abel Doñate Muñoz and Bhavik Mehta.
For the single-residue method see Holdum, Klausen and Rasmussen,
https://arxiv.org/abs/1507.00369. For the question see OEIS A256544
and the equal-denominator case of Sun's Conjecture 1.1(ii),
https://arxiv.org/abs/1504.01608.
The rotation for d=2 follows @ChenDanCMU's note, which also reports
cases including 17,19,35. See also Yi Yu on base moduli and greedy
ranges (https://doi.org/10.5281/zenodo.24806380 and
https://doi.org/10.5281/zenodo.24803731).
-/


namespace RoundedTriangular

open MeasureTheory Module Submodule

private lemma classical_exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s) (h : 2 ^ n < volume s) :
    ∃ x ≠ 0, (x ∈ s) ∧ (∀ i : Fin n, (∃ (m : ℤ), m = x i)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have : Countable (span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (Set.range b)))
  have fund : IsAddFundamentalDomain (span ℤ (Set.range b)).toAddSubgroup
      (ZSpan.fundamentalDomain b) volume := ZSpan.isAddFundamentalDomain' b volume
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [(ZSpan.fundamentalDomain_ae_parallelepiped b volume).measure_eq]
    exact (EuclideanSpace.basisFun _ _).volume_parallelepiped
  have hmeas : volume (ZSpan.fundamentalDomain b) *
      2 ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) < volume s := by
    simpa [hF, finrank_euclideanSpace_fin] using h
  obtain ⟨x, hx_ne, hx_mem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hmeas
  refine ⟨x, fun h0 => hx_ne (Subtype.ext h0), hx_mem, fun i => ?_⟩
  obtain ⟨m, hm⟩ := (b.mem_span_iff_repr_mem ℤ x.1).mp x.2 i
  exact ⟨m, by simpa [b, EuclideanSpace.basisFun_repr] using hm⟩

open scoped BigOperators Real Int Nat Classical Pointwise

noncomputable section


/-- If the `p`-adic valuation of `n` is odd, then `p ∣ n` (since `padicValInt p n = 0`
when `p ∤ n`, and `0` is not odd). -/
private lemma dvd_of_odd_padicValInt {p : ℕ} {n : ℤ}
    (h : Odd (padicValInt p n)) : (p : ℤ) ∣ n := by
  by_contra hpn
  rw [padicValInt.eq_zero_of_not_dvd hpn] at h
  exact absurd h (by decide)

/-- If `p` is prime and `p ∣ k`, then `jacobiSym k p ≠ 1` (it is in fact `0`). -/
private lemma not_jacobiSym_eq_one_of_dvd {p : ℕ} (hp : Nat.Prime p) {k : ℤ} (hpk : (p : ℤ) ∣ k) :
    jacobiSym k p ≠ 1 := by
  rw [jacobiSym.mod_left, Int.emod_eq_zero_of_dvd hpk, jacobiSym.zero_left hp.one_lt]
  decide

/-
There exists a prime `q` with `q ≡ 1 (mod 4)` and `(-2q/p) = 1` for all prime factors `p` of `m`.
-/

/-- For any natural `a` and any odd natural `p`, some shift `a + k * p` is `≡ 1 (mod 4)`.
(Since `gcd(p, 4) = 1`, multiplication by `p` is a permutation on `ZMod 4`.) -/
private lemma exists_shift_mod4_eq_one (a : ℕ) {p : ℕ} (hp_odd : Odd p) :
    ∃ k : ℕ, (a + k * p) % 4 = 1 := by
  have hp2 : p ^ 2 % 4 = 1 := by
    have : (p : ℤ) ^ 2 % 4 = 1 := Int.sq_mod_four_eq_one_of_odd (by exact_mod_cast hp_odd)
    exact_mod_cast this
  have heq : a + (3 * a + 1) * p * p = a + (3 * a + 1) * p ^ 2 := by ring
  exact ⟨(3 * a + 1) * p, by grind [Nat.add_mod, Nat.mul_mod]⟩

/-- For an odd prime `p`, there is a natural `a ≡ 1 (mod 4)` coprime to `p` with `-2 * a`
a quadratic residue modulo `p`. Witness: `(p-1)/2` (giving `-2 * (p-1)/2 ≡ 1 (mod p)`),
shifted by a multiple of `p` to fix the residue modulo 4. -/
private lemma exists_residue_neg_two_qr_mod_odd_prime (p : ℕ) (hp : Nat.Prime p)
    (hp_ne_two : p ≠ 2) :
    ∃ a : ℕ, jacobiSym (-2 * a) p = 1 ∧ a % p ≠ 0 ∧ a % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp_ne_two
  have hk_lt : k < 2 * k + 1 ∧ k ≠ 0 := by have := hp.two_le; omega
  obtain ⟨ks, hks⟩ := exists_shift_mod4_eq_one k ⟨k, rfl⟩
  refine ⟨k + ks * (2 * k + 1), ?_, ?_, hks⟩
  · have h1 : (-2 * ((k + ks * (2 * k + 1) : ℕ) : ℤ)) =
        1 + ↑(2 * k + 1) * (-1 - 2 * ks) := by push_cast; ring
    rw [jacobiSym.mod_left, h1, Int.add_mul_emod_self_left, ← jacobiSym.mod_left,
      jacobiSym.one_left]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk_lt.1]; exact hk_lt.2

/-- Chinese Remainder Theorem over the prime factors of an odd natural number `m`,
simultaneously achieving `≡ 1 (mod 4)`. Given per-prime residue data `a p`, we can find
a single `c` satisfying all the congruences `c ≡ a p (mod p)` for `p ∈ primeFactors m`
together with `c ≡ 1 (mod 4)`. -/
private lemma exists_crt_primeFactors_and_mod4 {m : ℕ} (hm_odd : Odd m) (a : ℕ → ℕ) :
    ∃ c : ℕ, (∀ p : ℕ, p ∣ m → Nat.Prime p → c ≡ a p [MOD p]) ∧ c ≡ 1 [MOD 4] := by
  have hodd : ∀ p ∈ m.primeFactors, Odd p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd'.resolve_left fun h2 => by
      subst h2
      have h2dvd := Nat.dvd_of_mem_primeFactors hp
      have := Nat.odd_iff.mp hm_odd
      omega
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun p => if p = 4 then 1 else a p) id
    (insert 4 m.primeFactors)
    (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                    · norm_num
                    · exact (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp r hr hpr => by
      rcases Finset.mem_insert.mp hp with rfl | hp <;>
        rcases Finset.mem_insert.mp hr with rfl | hr
      · exact absurd rfl hpr
      · exact Nat.Coprime.pow_left 2 (hodd r hr).coprime_two_left
      · exact Nat.coprime_comm.mp (Nat.Coprime.pow_left 2 (hodd p hp).coprime_two_left)
      · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hr)).mpr hpr)
  refine ⟨c, fun p hp_dvd hp_prime => ?_, by simpa using hc 4 (Finset.mem_insert_self _ _)⟩
  have hp_in : p ∈ insert 4 m.primeFactors := Finset.mem_insert_of_mem
    (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hm_odd.pos.ne'⟩)
  have hp_ne_4 : p ≠ 4 := fun h => absurd hp_prime (h ▸ by decide)
  simpa [if_neg hp_ne_4] using hc p hp_in

/-- Dirichlet's theorem, packaged as an existence statement: for `a : ℕ` coprime to `N > 0`,
there is a prime in the same residue class as `a` modulo `N`. -/
private lemma exists_prime_eq_mod {a N : ℕ} (hN : 0 < N) (hcop : Nat.Coprime a N) :
    ∃ q : ℕ, Nat.Prime q ∧ q % N = a % N := by
  have : NeZero N := ⟨hN.ne'⟩
  have h_dir : Set.Infinite {q : ℕ | Nat.Prime q ∧ q % N = a % N} := by
    convert Nat.infinite_setOfPred_prime_and_eq_mod (q := N) (a := (a : ZMod N))
      ((ZMod.isUnit_iff_coprime a N).mpr hcop) using 1
    norm_num [← ZMod.natCast_eq_natCast_iff']
  exact h_dir.nonempty

private lemma exists_prime_aux (m : ℕ) (hm_mod : m % 8 = 3) :
    ∃ q : ℕ, Nat.Prime q ∧ q % 4 = 1 ∧ ∀ p, p ∣ m → Nat.Prime p → jacobiSym (-2 * q) p = 1 := by
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have ha_p : ∀ p : ℕ, p ∣ m → Nat.Prime p → ∃ a_p : ℕ,
      jacobiSym (-2 * a_p) p = 1 ∧ a_p % p ≠ 0 ∧ a_p % 4 = 1 := fun p hp hp_prime =>
    exists_residue_neg_two_qr_mod_odd_prime p hp_prime fun h => by
      subst h; have : 2 ∣ m := hp; omega
  choose! a ha using ha_p
  obtain ⟨a_crt, ha_crt_p, ha_crt_4⟩ := exists_crt_primeFactors_and_mod4 hm_odd a
  have ha_crt_cop : Nat.Coprime a_crt (4 * m) := by
    refine Nat.Coprime.mul_right (ha_crt_4.gcd_eq.trans (by norm_num)) ?_
    refine Nat.coprime_of_dvd' fun k hk hk₁ hk₂ => ?_
    grind [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
  obtain ⟨q, hq_prime, hq_mod⟩ := exists_prime_eq_mod (by omega : 0 < 4 * m) ha_crt_cop
  refine ⟨q, hq_prime, ?_, fun p hp hp_prime => ?_⟩
  · rw [← Nat.mod_mod_of_dvd q (dvd_mul_right 4 m), hq_mod,
        Nat.mod_mod_of_dvd _ (dvd_mul_right 4 m)]
    exact ha_crt_4
  · have h_qap : (q : ℤ) ≡ a p [ZMOD p] :=
      (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hp 4))
        (Int.natCast_modEq_iff.mpr hq_mod)).trans
        (Int.natCast_modEq_iff.mpr (ha_crt_p p hp hp_prime))
    rw [jacobiSym.mod_left (-2 * (q : ℤ)), (h_qap.mul_left (-2)), ← jacobiSym.mod_left]
    grind

/-
If `m ≡ 3 (mod 8)` is squarefree, `q ≡ 1 (mod 4)` is prime, and `(-2q/p) = 1` for all `p | m`,
then `(-m/q) = 1`.
-/
private lemma exists_odd_sq_mod_prime_of_jacobi_eq_one (m q : ℕ) (hq_prime : Nat.Prime q)
    (hq_mod : q % 4 = 1) (h_jacobi : jacobiSym (-m) q = 1) :
    ∃ b : ℤ, b ^ 2 ≡ -↑m [ZMOD ↑q] ∧ b % 2 = 1 := by
  have := Fact.mk hq_prime
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one h_jacobi
  have hb₀ : (x.val : ℤ) ^ 2 ≡ -(m : ℤ) [ZMOD q] := by
    simpa [sq, ← ZMod.intCast_eq_intCast_iff] using hx.symm
  by_cases hb₀_odd : (x.val : ℤ) % 2 = 1
  · exact ⟨x.val, hb₀, hb₀_odd⟩
  · refine ⟨x.val + q, (Int.add_modEq_right.pow 2).trans hb₀, ?_⟩
    have hq_odd : (q : ℤ) % 2 = 1 := mod_cast hq_prime.eq_two_or_odd.resolve_left (by grind)
    grind

private lemma jacobi_neg_m_q (m : ℕ) (q : ℕ) (hm_mod : m % 8 = 3) (hq_mod : q % 4 = 1)
    (h_jacobi : ∀ p, p ∣ m → Nat.Prime p → jacobiSym (-2 * q) p = 1) :
    jacobiSym (-m) q = 1 := by
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have h_qm : jacobiSym (-2 * q) m = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp hx
    have hp_prime := Nat.prime_of_mem_primeFactorsList hp
    have := Fact.mk hp_prime
    simpa [jacobiSym, Nat.primeFactorsList_prime hp_prime] using
      h_jacobi p (Nat.dvd_of_mem_primeFactorsList hp) hp_prime
  have h_qm' : jacobiSym q m = jacobiSym (-2) m := by
    grind [jacobiSym.mul_left, Int.mul_eq_one_iff_eq_one_or_neg_one]
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hq_odd, ZMod.χ₄_nat_one_mod_four hq_mod, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq_mod, h_qm',
      jacobiSym.mod_right _ hm_odd]
  norm_num [hm_mod]

/-
There exist integers $b$ and $h$ such that $b$ is odd and $b^2 - 4qh = -m$.
-/
private lemma exists_b_h (m : ℕ) (q : ℕ) (hm_mod : m % 8 = 3) (hq_prime : Nat.Prime q) (hq_mod : q % 4 = 1)
    (h_jacobi : jacobiSym (-m) q = 1) :
    ∃ b h : ℤ, b^2 - 4 * q * h = -m := by
  obtain ⟨b, hb_mod_q, hb_odd⟩ :=
    exists_odd_sq_mod_prime_of_jacobi_eq_one m q hq_prime hq_mod h_jacobi
  have h_cop : ((4 : ℤ).natAbs).Coprime ((q : ℤ).natAbs) :=
    Nat.coprime_comm.mp (hq_prime.coprime_iff_not_dvd.mpr fun (h : q ∣ 4) => by
      have := Nat.le_of_dvd (by decide) h; have := hq_prime.two_le; omega)
  have hb_mod : b ^ 2 ≡ -↑m [ZMOD (4 * ↑q : ℤ)] :=
    (Int.modEq_and_modEq_iff_modEq_mul h_cop).mp
      ⟨by grind [Int.ModEq, Int.sq_mod_four_eq_one_of_odd], hb_mod_q⟩
  exact ⟨b, (b^2 + m) / (4 * q),
    by have := Int.ediv_mul_cancel hb_mod.symm.dvd; grind⟩

/-
There exists an integer $t$ such that $2q t^2 \equiv -1 \pmod m$.
-/
/-- Per-prime existence: for a prime `p` with `2q` coprime to `p` and `(-2q/p) = 1`, there is
an integer `t_p` with `2q·t_p² ≡ -1 (mod p)`. The witness is `s · (2q)⁻¹` where `s² ≡ -2q`. -/
private lemma exists_t_local_of_jacobi (p q : ℕ) (hp : Nat.Prime p)
    (hp_cop : Nat.Coprime (2 * q) p) (hjac : jacobiSym (-2 * q) p = 1) :
    ∃ t : ℤ, 2 * q * t ^ 2 ≡ -1 [ZMOD p] := by
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one hjac
  have hs : (x.val : ℤ) ^ 2 ≡ -2 * q [ZMOD p] := by
    simpa [sq, ← ZMod.intCast_eq_intCast_iff] using hx.symm
  obtain ⟨inv_2q, hinv_2q⟩ : ∃ inv_2q : ℤ, (2 * q : ℤ) * inv_2q ≡ 1 [ZMOD p] :=
    Int.mod_coprime hp_cop
  refine ⟨x.val * inv_2q, ?_⟩
  convert hs.mul_left (2 * q * inv_2q ^ 2) |>.trans ?_ using 1 <;> ring_nf
  convert (hinv_2q.pow 2).neg using 1 <;> ring

private lemma exists_t (m : ℕ) (q : ℕ) (hm_sq : Squarefree m) (hm_mod : m % 8 = 3) (hq_prime : Nat.Prime q)
    (h_jacobi : ∀ p, p ∣ m → Nat.Prime p → jacobiSym (-2 * q) p = 1) :
    ∃ t : ℤ, (2 * q : ℤ) * t^2 ≡ -1 [ZMOD m] := by
  have h_tp : ∀ p ∈ Nat.primeFactors m, ∃ t_p : ℤ, 2 * q * t_p ^ 2 ≡ -1 [ZMOD (p : ℤ)] := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    refine exists_t_local_of_jacobi p q hp_prime (Nat.Coprime.mul_left
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p => by
        have : 2 ∣ m := dvd_trans h2p hpm; omega)
      ((Nat.coprime_primes hq_prime hp_prime).mpr fun heq => by
        subst heq
        exact not_jacobiSym_eq_one_of_dvd hq_prime (by simp) (h_jacobi q hpm hq_prime)))
      (h_jacobi p hpm hp_prime)
  choose! t ht using h_tp
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun p => ((t p).emod p).toNat) id
    m.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hp _ hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  refine ⟨c, ?_⟩
  rw [Int.modEq_iff_dvd, ← Nat.prod_primeFactors_of_squarefree hm_sq, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime
    (fun _ hp _ hq hpq => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).cast)
    (fun p hp => Int.modEq_iff_dvd.mp ?_)
  have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h1 : (c : ℤ) ≡ ((t p).emod p).toNat [ZMOD (p : ℤ)] := by exact_mod_cast hc p hp
  have hcp : (c : ℤ) ≡ t p [ZMOD (p : ℤ)] :=
    (Int.toNat_of_nonneg (Int.emod_nonneg _ hp_ne) ▸ h1).trans (Int.emod_emod_of_dvd _ dvd_rfl)
  exact ((hcp.pow 2).mul_left _).trans (ht p hp)

private lemma quad_form_decomposition (m q : ℕ) (b h x y : ℤ) (hq : 0 < q)
    (hbqm : b ^ 2 - 4 * q * h = -m) :
    (Real.sqrt (2 * q) * x + (b : ℝ) / Real.sqrt (2 * q) * y) ^ 2 +
      (Real.sqrt m / Real.sqrt (2 * q) * y) ^ 2 =
      2 * ((q : ℝ) * x ^ 2 + (b : ℝ) * x * y + (h : ℝ) * y ^ 2) := by
  have hb2 : (b : ℝ) ^ 2 = 4 * q * h - m :=
    by exact_mod_cast (by grind : (b : ℤ) ^ 2 = 4 * q * h - m)
  field_simp
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * q),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ))]
  linear_combination (y : ℝ)^2 * hb2

private lemma exists_lattice_xyz_lt_two_m (m q : ℕ) (t b : ℤ) (hm : 0 < m) (hq : 0 < q) :
    ∃ (x y z : ℤ), (x, y, z) ≠ (0, 0, 0) ∧
    ((2 * t * q : ℝ) * x + (t * b : ℝ) * y + (m : ℝ) * z)^2 +
      (Real.sqrt (2 * q) * x + (b : ℝ) / Real.sqrt (2 * q) * y)^2 +
      (Real.sqrt m / Real.sqrt (2 * q) * y)^2 < 2 * m := by
  let linear_map_M (m q : ℕ) (t b : ℤ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    Matrix.toLin' (!![
      2 * t * q, t * b, m;
      Real.sqrt (2 * q), b / Real.sqrt (2 * q), 0;
      0, Real.sqrt m / Real.sqrt (2 * q), 0])

  have det_linear_map_M (m q : ℕ) (t b : ℤ) (hq : 0 < q) :
      LinearMap.det (linear_map_M m q t b) = m * Real.sqrt m := by
    unfold linear_map_M
    simp [Matrix.det_fin_three]
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]

  let linear_map_M_euclidean (m q : ℕ) (t b : ℤ) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap ∘ₗ
      (linear_map_M m q t b) ∘ₗ (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap

  have det_linear_map_M_euclidean (m q : ℕ) (t b : ℤ) (hq : 0 < q) :
      LinearMap.det (linear_map_M_euclidean m q t b) = m * Real.sqrt m :=
    (LinearMap.det_conj (linear_map_M m q t b)
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv).trans (det_linear_map_M m q t b hq)

  /- Component formulas for the linear map `linear_map_M_euclidean`. -/
  have linear_map_M_euclidean_apply (m q : ℕ) (t b : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
      (linear_map_M_euclidean m q t b x) 0 = 2 * t * q * x 0 + t * b * x 1 + m * x 2 ∧
      (linear_map_M_euclidean m q t b x) 1 =
        Real.sqrt (2 * q) * x 0 + b / Real.sqrt (2 * q) * x 1 ∧
      (linear_map_M_euclidean m q t b x) 2 = Real.sqrt m / Real.sqrt (2 * q) * x 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [linear_map_M_euclidean, linear_map_M, Matrix.toLin'_apply, Matrix.vecHead,
        Matrix.vecTail]; try ring)

  /- Minkowski volume certificate: the preimage under `linear_map_M_euclidean` of the ball
  of radius `√(2m)` has volume strictly greater than `2^3 = 8`. -/
  have vol_preimage_ball_gt_eight (m q : ℕ) (t b : ℤ) (hm : 0 < m) (hq : 0 < q) :
      (2 : ENNReal) ^ 3 < MeasureTheory.volume
        ((linear_map_M_euclidean m q t b) ⁻¹'
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    have hdet_ne : LinearMap.det (linear_map_M_euclidean m q t b) ≠ 0 := by
      rw [det_linear_map_M_euclidean m q t b hq]; positivity
    rw [MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet_ne,
        det_linear_map_M_euclidean m q t b hq, EuclideanSpace.volume_ball_fin_three,
        abs_inv, abs_of_nonneg (by positivity),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        (by norm_num : ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8),
        ENNReal.ofReal_lt_ofReal_iff (by positivity),
        (by rw [pow_succ, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * m),
            Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring :
          (Real.sqrt (2 * m)) ^ 3 = 2 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt m))]
    field_simp
    nlinarith [Real.pi_gt_three, Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two,
      (by positivity : 0 < (m : ℝ) * Real.sqrt m)]

  obtain ⟨x, hx0, hxs, h⟩ :=
    classical_exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (fun _ hx => by simpa using hx)
      (Convex.linear_preimage (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) _)
      (vol_preimage_ball_gt_eight m q t b hm hq)
  choose R hR using h
  refine ⟨R 0, R 1, R 2, ?_, ?_⟩
  · contrapose! hx0
    ext i; rw [← hR i]; fin_cases i <;> aesop
  · obtain ⟨h0, h1, h2⟩ := linear_map_M_euclidean_apply m q t b x
    have h_norm_sq : (‖linear_map_M_euclidean m q t b x‖ ^ 2 : ℝ) < 2 * m := by
      have : ‖linear_map_M_euclidean m q t b x‖ < Real.sqrt (2 * m) := by simpa using hxs
      nlinarith [norm_nonneg (linear_map_M_euclidean m q t b x),
        Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * m)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0, h1, h2] at h_norm_sq
    convert h_norm_sq using 1
    push_cast [hR 0, hR 1, hR 2]
    ring

private lemma rst_modEq_zero (m q : ℕ) (t b h x y z : ℤ)
    (hqt : 2 * q * t^2 ≡ -1 [ZMOD m]) (hbqm : b ^ 2 - 4 * q * h = -m) :
    (2 * ↑t * ↑q * ↑x + ↑t * ↑b * ↑y + ↑m * ↑z) ^ 2 +
      2 * (↑q * ↑x ^ 2 + ↑b * ↑x * ↑y + ↑h * ↑y ^ 2) ≡ 0 [ZMOD m] := by
  obtain ⟨c, hc⟩ : (m : ℤ) ∣ 2 * q * t ^ 2 + 1 := by
    simpa [neg_sub] using (Int.modEq_iff_dvd.mp hqt).neg_right
  rw [Int.modEq_zero_iff_dvd]
  refine ⟨c * (2 * q * x ^ 2 + 2 * b * x * y + 2 * h * y ^ 2) +
    (4 * t * q * x * z + 2 * t * b * y * z + m * z ^ 2 - t ^ 2 * y ^ 2), ?_⟩
  linear_combination (2 * q * x ^ 2 + 2 * b * x * y + 2 * h * y ^ 2) * hc + t ^ 2 * y ^ 2 * hbqm

/-- The integer binary quadratic form `q·x² + b·x·y + h·y²` is nonnegative when its
discriminant is `-m < 0` (i.e. negative definite `-Δ`) and `q > 0`. -/
private lemma quadform_nonneg {q : ℕ} {b h : ℤ} {m : ℕ} (hq : 0 < q)
    (hbqm : b ^ 2 - 4 * (q : ℤ) * h = -(m : ℤ)) (x y : ℤ) :
    0 ≤ (q : ℤ) * x ^ 2 + b * x * y + h * y ^ 2 := by
  nlinarith [sq_nonneg (2 * (q : ℤ) * x + b * y), sq_nonneg (y : ℤ), hbqm,
    Int.natCast_nonneg m]

/-- The binary form `q·x² + b·x·y + h·y²` with `q > 0` and discriminant `-m < 0` has only the
trivial zero: `qf = 0 ↔ x = y = 0`. (Reverse direction is trivial; stated as `x = 0 ∧ y = 0`.) -/
private lemma quadform_eq_zero_imp_xy_zero {q : ℕ} {b h : ℤ} {m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hbqm : b ^ 2 - 4 * (q : ℤ) * h = -(m : ℤ)) {x y : ℤ}
    (h_zero : (q : ℤ) * x ^ 2 + b * x * y + h * y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · exact ⟨by subst hy; nlinarith [sq_nonneg x, hq, h_zero], hy⟩
  · exact absurd h_zero <| by
      nlinarith [sq_nonneg (2 * (q:ℤ)*x + b*y), mul_self_pos.mpr hy, hbqm, Int.natCast_pos.mpr hm]

/-- A nonnegative integer `n ≡ 0 (mod m)` with `n < 2m` is either `0` or `m`. -/
private lemma eq_zero_or_eq_of_nonneg_modEq_zero_lt_two_mul {m : ℤ} (hm : 0 < m)
    {n : ℤ} (h_nn : 0 ≤ n) (h_mod : n ≡ 0 [ZMOD m]) (h_lt : n < 2 * m) :
    n = 0 ∨ n = m := by
  obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp h_mod
  have hk0 : 0 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  interval_cases k <;> grind

/-- The discriminant `b² - 4qh` of an integer binary quadratic form cannot equal `-1`:
squares mod 4 are in `{0, 1}` but `-1 ≡ 3 (mod 4)`. -/
private lemma discriminant_ne_neg_one (q : ℕ) (b h : ℤ) : b ^ 2 - 4 * (q : ℤ) * h ≠ -1 := by
  intro hcon
  have hcon' : b ^ 2 = 4 * ((q : ℤ) * h) - 1 := by linarith [hcon]
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | hodd
  · grind
  · grind [Int.sq_mod_four_eq_one_of_odd]

private lemma exists_Rv_from_Minkowski (m q : ℕ) (t b h : ℤ) (hm : 0 < m) (hq : 0 < q)
    (hqt : 2 * q * t ^ 2 ≡ -1 [ZMOD m]) (hbqm : b ^ 2 - 4 * (q : ℤ) * h = -(m : ℤ)) :
    ∃ (x y : ℤ) (R : ℤ) (v : ℕ),
      (v : ℤ) = q * x ^ 2 + b * x * y + h * y ^ 2 ∧
      R ^ 2 + 2 * (v : ℤ) = (m : ℤ) ∧
      0 < v := by
  obtain ⟨x, y, z, hne, hlt⟩ := exists_lattice_xyz_lt_two_m m q t b hm hq
  have hqf_nn : 0 ≤ (q : ℤ) * x ^ 2 + b * x * y + h * y ^ 2 := quadform_nonneg hq hbqm x y
  -- `R² + 2·qf` is nonneg, `< 2m`, and `≡ 0 (mod m)`, hence `∈ {0, m}`.
  have h_lt : (2 * t * q * x + t * b * y + m * z : ℤ) ^ 2 +
      2 * ((q : ℤ) * x ^ 2 + b * x * y + h * y ^ 2) < 2 * m := by
    have hqfd := quad_form_decomposition m q b h x y hq (by exact_mod_cast hbqm)
    have : ((2 * t * q * x + t * b * y + m * z : ℤ) : ℝ) ^ 2 +
        2 * (((q : ℤ) * x ^ 2 + b * x * y + h * y ^ 2 : ℤ) : ℝ) < 2 * m := by push_cast; linarith
    exact_mod_cast this
  have h_cases := eq_zero_or_eq_of_nonneg_modEq_zero_lt_two_mul
    (by exact_mod_cast hm : (0 : ℤ) < m) (by positivity)
    (rst_modEq_zero m q t b h x y z hqt hbqm) h_lt
  rcases h_cases with h_case1 | h_case2
  · have h_qf0 : (q : ℤ) * x ^ 2 + b * x * y + h * y ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * t * q * x + t * b * y + m * z : ℤ)]
    obtain ⟨rfl, rfl⟩ := quadform_eq_zero_imp_xy_zero hq hm hbqm h_qf0
    obtain rfl : z = 0 :=
      (mul_eq_zero.mp (by nlinarith : (m : ℤ) * z = 0)).resolve_left (by exact_mod_cast hm.ne')
    exact absurd rfl hne
  · refine ⟨x, y, 2 * t * q * x + t * b * y + m * z,
      Int.toNat (q * x ^ 2 + b * x * y + h * y ^ 2), ?_, ?_, ?_⟩ <;> norm_num
    · exact hqf_nn
    · grind
    · contrapose! hne
      have hqf_zero : (q : ℤ) * x ^ 2 + b * x * y + h * y ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * (q : ℤ) * x + b * y)]
      obtain ⟨rfl, rfl⟩ := quadform_eq_zero_imp_xy_zero hq hm hbqm hqf_zero
      simp_all
      rcases m with _ | _ | m <;> norm_num at *
      · exact absurd hbqm (discriminant_ne_neg_one q b h)
      · have hz : z ^ 2 * (m + 1 + 1) = 1 := by nlinarith
        nlinarith [hz]

private lemma jacobi_neg_d_of_dvd_sq_add (p : ℕ) (a d b' : ℤ) (hp : Nat.Prime p)
    (hp_dvd : (p : ℤ) ∣ a ^ 2 + d * b' ^ 2) (hp_not_dvd_d : ¬ (p : ℤ) ∣ d)
    (hp_not_dvd_b : ¬ (p : ℤ) ∣ b') :
    jacobiSym (-d) p = 1 := by
  have := Fact.mk hp
  rw [jacobiSym]
  norm_num [Nat.primeFactorsList_prime hp]
  simp_all [← ZMod.intCast_zmod_eq_zero_iff_dvd, legendreSym.eq_one_iff]
  use a / b'
  grind

private lemma jacobi_neg_d_of_odd_padicVal (p : ℕ) (a d b' : ℤ) (hp : Nat.Prime p)
    (hp_not_dvd_d : ¬ (p : ℤ) ∣ d)
    (h_odd_val : Odd (padicValInt p (a ^ 2 + d * b' ^ 2))) :
    jacobiSym (-d) p = 1 := by
  induction' n : Int.natAbs a + Int.natAbs b' using Nat.strong_induction_on with n ih
    generalizing a b'
  by_cases h_div_b' : (p : ℤ) ∣ b'
  · obtain ⟨k, hk⟩ := h_div_b'
    obtain ⟨a', ha'⟩ : ∃ a', a = p * a' :=
      Int.Prime.dvd_pow' hp <| by
        simpa [hk, ← ZMod.intCast_zmod_eq_zero_iff_dvd] using dvd_of_odd_padicValInt h_odd_val
    contrapose! ih
    refine ⟨a'.natAbs + k.natAbs, ?_, a', k, ?_, rfl, ih⟩
    · rcases eq_or_ne a' 0 with ha0 | ha0 <;> rcases eq_or_ne k 0 with hk0 | hk0 <;>
        simp_all [Int.natAbs_mul]
      · exact n ▸ lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hk0) hp.one_lt
      · exact n ▸ lt_mul_of_one_lt_left (Int.natAbs_pos.mpr ha0) hp.one_lt
      · nlinarith [hp.two_le, abs_pos.mpr ha0, abs_pos.mpr hk0]
    · simp_all [padicValInt, parity_simps]
      have hfactor : (p * a') ^ 2 + d * (p * k) ^ 2 = p ^ 2 * (a' ^ 2 + d * k ^ 2) := by ring
      rw [hfactor, Int.natAbs_mul, Int.natAbs_pow] at h_odd_val
      have := Fact.mk hp
      rw [padicValNat.mul] at h_odd_val <;> simp_all +decide [parity_simps]
      · exact hp.ne_zero
      · intro H; simp_all
  · exact jacobi_neg_d_of_dvd_sq_add p a d b' hp (dvd_of_odd_padicValInt h_odd_val)
      hp_not_dvd_d h_div_b'

/-- Completing-the-square for the binary form: `4·q·v = (2·q·x + b·y)² + m·y²` when
`v = q·x² + b·x·y + h·y²` and `b² - 4·q·h = -m`. -/
private lemma four_q_v_eq_sq_plus_m_y_sq {m : ℕ} {q : ℤ} {b h x y v : ℤ}
    (hv : v = q * x ^ 2 + b * x * y + h * y ^ 2)
    (hbqm : b ^ 2 - 4 * q * h = -(m : ℤ)) :
    4 * q * v = (2 * q * x + b * y) ^ 2 + (m : ℤ) * y ^ 2 := by
  rw [hv]; linear_combination -hbqm * y ^ 2

/-- If `R² ≡ a (mod p)` with `p ∤ a` and `p` an odd prime, then `(a/p) = 1` (Jacobi/Legendre). -/
private lemma jacobiSym_eq_one_of_sq_modEq {p : ℕ} (hp : Nat.Prime p) {a R : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) (hRa : R ^ 2 ≡ a [ZMOD p]) :
    jacobiSym a p = 1 := by
  have := Fact.mk hp
  simp_all [← ZMod.intCast_eq_intCast_iff, jacobiSym,
    Nat.primeFactorsList_prime hp]
  rw [legendreSym.eq_one_iff]
  · exact ⟨R, by simpa [sq] using hRa.symm⟩
  · rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hpa

/-- For an odd prime `p` coprime to `q` and dividing a nonzero integer `v`,
`padicValInt p (4qv) = padicValInt p v`. -/
private lemma padicValInt_four_q_v {p : ℕ} {q v : ℤ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hpq : ¬ (p : ℤ) ∣ q) (hpv : Odd (padicValInt p v)) :
    padicValInt p (4 * q * v) = padicValInt p v := by
  have := Fact.mk hp
  rw [padicValInt.mul, padicValInt.mul] <;> norm_num
  · refine ⟨Or.inr <| mod_cast fun h => hp_odd ?_, Or.inr <| Or.inr hpq⟩
    have := Nat.le_of_dvd (by decide) h
    interval_cases p <;> trivial
  all_goals aesop

private lemma p_mod4_eq1_of_dvd_v_not_dvd_m (p : ℕ) (q : ℤ) (b h x y v R m : ℤ)
    (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hv : v = q * x ^ 2 + b * x * y + h * y ^ 2)
    (hbqm : b ^ 2 - 4 * q * h = -m)
    (hRv : R ^ 2 + 2 * v = m)
    (hpv : Odd (padicValInt p v))
    (hpm : ¬ (p : ℤ) ∣ m) :
    p % 4 = 1 := by
  have hpv_dvd : (p : ℤ) ∣ v := dvd_of_odd_padicValInt hpv
  have h_diff : (m - R ^ 2 : ℤ) = 2 * v := by grind
  have h_jacobi_m : jacobiSym m p = 1 :=
    jacobiSym_eq_one_of_sq_modEq hp hpm (R := R)
      (Int.modEq_iff_dvd.mpr (by rw [h_diff]; exact hpv_dvd.mul_left 2))
  have h_jacobi_neg_m : jacobiSym (-m) p = 1 := by
    by_cases hpq : (p : ℤ) ∣ q
    · -- `p | q`: then `b² - 4qh = -m` gives `b² ≡ -m (mod p)`, so `(-m/p) = 1`.
      refine jacobiSym_eq_one_of_sq_modEq hp (by simpa using hpm) (R := b) ?_
      exact Int.modEq_iff_dvd.mpr ⟨-4 * h * hpq.choose,
        by linear_combination -hbqm - 4 * h * hpq.choose_spec⟩
    · have h_padic := padicValInt_four_q_v hp hp_odd hpq hpv
      apply jacobi_neg_d_of_odd_padicVal p (2 * q * x + b * y) m y hp hpm
      grind
  rw [jacobiSym.neg _ (hp.odd_of_ne_two hp_odd), h_jacobi_m, mul_one,
    ZMod.χ₄_nat_mod_four] at h_jacobi_neg_m
  have := Nat.mod_lt p zero_lt_four
  interval_cases p % 4 <;> trivial

/-- If `R² + 2v = m`, `p` is a prime dividing both `v` and `m`, then `p ∣ R`. -/
private lemma dvd_R_of_dvd_v_dvd_m {p : ℕ} (hp : Nat.Prime p) {R v : ℤ} {m : ℕ}
    (hRv : R ^ 2 + 2 * v = m) (hpv : (p : ℤ) ∣ v) (hpm : (p : ℕ) ∣ m) : (p : ℤ) ∣ R :=
  Int.Prime.dvd_pow' hp <| by
    rw [← Int.dvd_add_left (dvd_mul_of_dvd_right hpv _)]
    exact hRv.symm ▸ Int.natCast_dvd_natCast.mpr hpm

/-- Given `v = qx² + bxy + hy²`, `b² - 4qh = -m`, a prime `p ∣ v` and `p ∣ m`, then
`p ∣ (2qx + by)`. Uses the identity `4qv = (2qx + by)² + m·y²`. -/
private lemma dvd_two_q_x_add_b_y_of_dvd_v_dvd_m {p q : ℕ} {b h x y v : ℤ} {m : ℕ}
    (hp : Nat.Prime p) (hv : v = q * x ^ 2 + b * x * y + h * y ^ 2)
    (hbqm : b ^ 2 - 4 * (q : ℤ) * h = -(m : ℤ))
    (hpv : (p : ℤ) ∣ v) (hpm : (p : ℕ) ∣ m) : (p : ℤ) ∣ (2 * q * x + b * y) := by
  have h_sum : (p : ℤ) ∣ ((2 * q * x + b * y) ^ 2 + m * y ^ 2) := by
    rw [← four_q_v_eq_sq_plus_m_y_sq hv hbqm]
    exact hpv.mul_left (4 * q)
  exact Int.Prime.dvd_pow' hp <|
    (Int.dvd_add_left ((Int.natCast_dvd_natCast.mpr hpm).mul_right _)).mp h_sum

/-- The quadratic residue extraction: given the problem hypotheses with `p` a prime
dividing both `v` and `m` (and `m` squarefree), we have `y² ≡ 2q (mod p)`. -/
private lemma y_sq_modEq_two_mul_q {p q : ℕ} {b h x y : ℤ} {R v : ℤ} {m : ℕ}
    (hp : Nat.Prime p) (hm_sq : Squarefree m)
    (hv : v = q * x ^ 2 + b * x * y + h * y ^ 2) (hbqm : b ^ 2 - 4 * (q : ℤ) * h = -(m : ℤ))
    (hRv : R ^ 2 + 2 * v = m) (hpv : (p : ℤ) ∣ v) (hpm : (p : ℕ) ∣ m) :
    y ^ 2 ≡ 2 * q [ZMOD p] := by
  have hp_R := dvd_R_of_dvd_v_dvd_m hp hRv hpv hpm
  have hp_2qx_by := dvd_two_q_x_add_b_y_of_dvd_v_dvd_m hp hv hbqm hpv hpm
  have h_div_p : (m / p : ℤ) * y ^ 2 ≡ (m / p : ℤ) * (2 * q) [ZMOD p] := by
    have h_div_p : (4 * q * v : ℤ) ≡ (m : ℤ) * (2 * q) [ZMOD p ^ 2] := by
      obtain ⟨k, hk⟩ := hpv
      simp_all [Int.modEq_iff_dvd]
      obtain ⟨a, ha⟩ := hp_R
      obtain ⟨b', hb'⟩ := hp_2qx_by
      simp_all [← eq_sub_iff_add_eq', ← mul_assoc]
      exact ⟨a ^ 2 * 2 * q, by nlinarith⟩
    have h_div_p : (4 * q * v : ℤ) ≡ (2 * q * x + b * y) ^ 2 + m * y ^ 2 [ZMOD p ^ 2] :=
      (four_q_v_eq_sq_plus_m_y_sq hv hbqm) ▸ .refl _
    have h_div_p : (m : ℤ) * y ^ 2 ≡ (m : ℤ) * (2 * q) [ZMOD p ^ 2] := by
      simp_all [Int.ModEq]
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at *
      aesop
    rw [Int.modEq_iff_dvd] at *
    obtain ⟨k, hk⟩ := h_div_p
    use k
    have hpm' : (p : ℤ) ∣ m := mod_cast hpm
    nlinarith [hp.two_le, Int.ediv_mul_cancel hpm']
  have := Fact.mk hp
  simp_all [← ZMod.intCast_eq_intCast_iff]
  cases h_div_p <;> simp_all [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast at *
  simp_all [Nat.squarefree_iff_prime_squarefree]

private lemma p_mod4_of_dvd_v_dvd_m (p : ℕ) (q : ℕ) (b h x y : ℤ) (R v : ℤ) (m : ℕ)
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) (hm_sq : Squarefree m)
    (hv : v = q * x ^ 2 + b * x * y + h * y ^ 2) (hbqm : b ^ 2 - 4 * (q : ℤ) * h = -(m : ℤ))
    (hRv : R ^ 2 + 2 * v = m) (hpv : (p : ℤ) ∣ v) (hpm : (p : ℕ) ∣ m)
    (hjac : jacobiSym (-2 * q) p = 1) :
    False := by
  have h_jacobi_2q_p : jacobiSym (2 * q) p = 1 :=
    jacobiSym_eq_one_of_sq_modEq hp
      (fun h2q => not_jacobiSym_eq_one_of_dvd hp (by simpa [neg_mul] using h2q.neg_right) hjac)
      (y_sq_modEq_two_mul_q hp hm_sq hv hbqm hRv hpv hpm)
  simp only [neg_mul] at hjac
  rw [jacobiSym.neg _ (hp.odd_of_ne_two (by omega)), ZMod.χ₄_nat_mod_four, hp3,
      h_jacobi_2q_p, mul_one] at hjac
  exact absurd hjac (by decide)

private lemma even_padicVal_of_mod4_eq3 (p : ℕ) (q : ℕ) (b h x y : ℤ) (R : ℤ) (v : ℕ) (m : ℕ)
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) (hm_sq : Squarefree m) (hv_pos : 0 < v)
    (hv_def : (v : ℤ) = q * x ^ 2 + b * x * y + h * y ^ 2)
    (hbqm : b ^ 2 - 4 * (q : ℤ) * h = -(m : ℤ)) (hRv : R ^ 2 + 2 * (v : ℤ) = (m : ℤ))
    (hjac : ∀ p', p' ∣ m → Nat.Prime p' → jacobiSym (-2 * ↑q) ↑p' = 1) :
    Even (padicValNat p (2 * v)) := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hEven : Even (padicValInt p v) := by
    by_contra h_even
    have h_odd : Odd (padicValInt p v) := Nat.not_even_iff_odd.mp h_even
    by_cases hpm : (p : ℕ) ∣ m
    · exact p_mod4_of_dvd_v_dvd_m p q b h x y R v m hp hp3 hm_sq hv_def hbqm hRv
        (dvd_of_odd_padicValInt h_odd) hpm (hjac p hpm hp)
    · have := p_mod4_eq1_of_dvd_v_not_dvd_m p q b h x y v R m hp hp2 hv_def hbqm hRv h_odd
        (by exact_mod_cast hpm)
      omega
  rw [padicValNat.mul (by omega) hv_pos.ne',
    padicValNat.eq_zero_of_not_dvd fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h), zero_add,
    ← padicValInt.of_nat]
  exact hEven

/-- The final theorem -/
private lemma blueprint_case_mod8_eq3 (m : ℕ) (hm_sq : Squarefree m) (hm_pos : 0 < m)
    (hm_mod : m % 8 = 3) : (∃ a b c : ℕ, a^2 + b^2 + c^2 = m) := by
  obtain ⟨q, hq_prime, hq_mod, hjac⟩ := exists_prime_aux m hm_mod
  obtain ⟨b, h, hbqm⟩ :=
    exists_b_h m q hm_mod hq_prime hq_mod (jacobi_neg_m_q m q hm_mod hq_mod hjac)
  obtain ⟨t, hqt⟩ := exists_t m q hm_sq hm_mod hq_prime hjac
  obtain ⟨x, y, R, v, hv_def, hRv, hv_pos⟩ :=
    exists_Rv_from_Minkowski m q t b h hm_pos hq_prime.pos hqt hbqm
  have h2v : ∃ a b : ℕ, 2 * v = a ^ 2 + b ^ 2 := Nat.eq_sq_add_sq_iff.mpr fun p hp hp3 =>
    even_padicVal_of_mod4_eq3 p q b h x y R v m
      (Nat.prime_of_mem_primeFactors hp) hp3 hm_sq hv_pos hv_def hbqm hRv hjac
  obtain ⟨a, b, c, habc⟩ : ∃ a b c : ℤ, (m : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 := by
    obtain ⟨s, t, hst⟩ := h2v
    exact ⟨R, s, t, by zify at hst; linarith [hRv, hst]⟩
  refine ⟨a.natAbs, b.natAbs, c.natAbs, ?_⟩
  zify [Int.natCast_natAbs, sq_abs, habc]

end
open Nat

private lemma twiceTri (x : ℕ) : 2 * triangular x = x*(x+1) := by
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self x).two_dvd

private lemma triStep (x : ℕ) : triangular (x+1) = triangular x + (x+1) := by
  nlinarith only [twiceTri x, twiceTri (x+1)]

private lemma peel (m b : ℕ) (hm : 0 < m) {n : ℕ}
    (hn : n ≤ triangular (m*(b+1))/m) :
    ∃ x r : ℕ, r ≤ b ∧ n = triangular x / m + r := by
  have cover (k : ℕ) (hk : k ≤ m*(b+1)) (h : n ≤ triangular k/m) :
      ∃ x r : ℕ, r ≤ b ∧ n = triangular x / m + r := by
    induction k with
    | zero =>
      exact ⟨0, 0, Nat.zero_le _, by simpa using Nat.eq_zero_of_le_zero (by simpa using h)⟩
    | succ k ih =>
      by_cases prev : n ≤ triangular k / m
      · exact ih (by omega) prev
      by_cases eq : n = triangular (k+1)/m
      · exact ⟨k+1, 0, Nat.zero_le _, by simpa using eq⟩
      have step : triangular (k+1) / m ≤ triangular k / m + (b+1) := by
        rw [triStep]
        calc
          (triangular k + (k+1))/m ≤ (triangular k + m*(b+1))/m :=
            Nat.div_le_div_right (Nat.add_le_add_left hk _)
          _ = _ := by rw [Nat.add_mul_div_left _ _ hm]
      exact ⟨k, n - triangular k/m, by omega, by omega⟩
  exact cover _ le_rfl hn

private lemma liftOdd (q m : ℕ) (hq : Odd q) (x : ℕ) :
    ∃ y : ℕ, triangular y/(q^2*m) = triangular x/m := by
  obtain ⟨k,rfl⟩ := hq
  let q := 2*k+1
  have hq : 0 < q^2 := by dsimp [q]; positivity
  have eq : triangular (q*x+k) = q^2*triangular x + triangular k := by
    have scaled := congrArg (q^2 * ·) (twiceTri x)
    dsimp [q] at *
    nlinarith only [scaled,twiceTri ((2*k+1)*x+k),twiceTri k]
  have small : triangular k < q^2 := by
    dsimp [q]; nlinarith only [twiceTri k,Nat.zero_le (k*k),Nat.zero_le k]
  refine ⟨q*x+k, ?_⟩
  change triangular (q*x+k)/(q^2*m) = _
  rw [eq, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hq,
    Nat.div_eq_of_lt small, Nat.add_zero]

private lemma residuePeriod (m x : ℕ) :
    triangular (x%(2*m)) % m = triangular x % m := by
  unfold triangular
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  congr 1
  have h := (Nat.mod_modEq x (2*m))
  exact (h.mul (h.add_right 1))

private lemma singleResidue (m r : ℕ) (hm : 0 < m) (hr : r < m)
    (unique : ∀ x y z : Fin (2*m),
      let s := triangular x.val % m + triangular y.val % m + triangular z.val % m
      s % m = r → s = r)
    (gauss : ∀ N : ℕ, ∃ x y z : ℕ, N = triangular x + triangular y + triangular z)
    (n : ℕ) : ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m := by
  obtain ⟨x,y,z,eq⟩ := gauss (m*n+r)
  let small (k : ℕ) : Fin (2*m) := ⟨k%(2*m), Nat.mod_lt _ (by omega)⟩
  have hsum : (triangular x % m + triangular y % m + triangular z % m) % m = r := by
    have h := ((Nat.mod_modEq (triangular x) m).add (Nat.mod_modEq (triangular y) m)).add
      (Nat.mod_modEq (triangular z) m)
    exact Eq.trans h (show (triangular x + triangular y + triangular z) % m = r by rw [← eq]; simp [Nat.mod_eq_of_lt hr])
  have u := unique (small x) (small y) (small z)
  dsimp only [small] at u
  simp only [residuePeriod] at u
  have hu := u hsum
  have e : m * n = m * (triangular x/m + triangular y/m + triangular z/m) := by
    have dx := Nat.mod_add_div (triangular x) m
    have dy := Nat.mod_add_div (triangular y) m
    have dz := Nat.mod_add_div (triangular z) m
    rw [Nat.mul_add, Nat.mul_add]
    omega
  exact ⟨x,y,z, Nat.eq_of_mul_eq_mul_left hm e⟩


private lemma gauss (n : ℕ) :
    ∃ x y z : ℕ, n = triangular x + triangular y + triangular z := by
  obtain ⟨s,b,eq,hs⟩ := Nat.sq_mul_squarefree (8*n+3)
  have hmod : ((b%8)^2*(s%8))%8 = 3 := by
    have h := ((Nat.mod_modEq b 8).pow 2).mul (Nat.mod_modEq s 8)
    exact Eq.trans h (show (b^2*s)%8 = 3 by rw [eq]; omega)
  have test : ∀ B S : Fin 8, (B.val^2*S.val)%8 = 3 → S.val = 3 := by decide
  have hsmod : s%8 = 3 := test ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ hmod
  obtain ⟨u,v,w,he⟩ := blueprint_case_mod8_eq3 s hs (by omega) hsmod
  have hx : (b*u)^2 + (b*v)^2 + (b*w)^2 = 8*n+3 := by
    rw [← eq, ← he]; ring
  let X := b*u
  let Y := b*v
  let Z := b*w
  change X^2 + Y^2 + Z^2 = 8*n+3 at hx
  have parity : ∀ A B C : Fin 8, (A.val^2+B.val^2+C.val^2)%8 = 3 →
      A.val%2 = 1 ∧ B.val%2 = 1 ∧ C.val%2 = 1 := by decide
  have modsum := (((Nat.mod_modEq X 8).pow 2).add ((Nat.mod_modEq Y 8).pow 2)).add
    ((Nat.mod_modEq Z 8).pow 2)
  obtain ⟨hp,hq,hr⟩ := parity ⟨X%8, Nat.mod_lt _ (by decide)⟩
    ⟨Y%8, Nat.mod_lt _ (by decide)⟩ ⟨Z%8, Nat.mod_lt _ (by decide)⟩
    (Eq.trans modsum (show (X^2+Y^2+Z^2)%8 = 3 by rw [hx]; omega))
  dsimp at hp hq hr
  have hX : X = 2*(X/2)+1 := by omega
  have hY : Y = 2*(Y/2)+1 := by omega
  have hZ : Z = 2*(Z/2)+1 := by omega
  have hsq (t : ℕ) (ht : t = 2*(t/2)+1) : t^2 = 8*triangular (t/2)+1 := by
    calc
      t^2 = (2*(t/2)+1)^2 := congrArg (·^2) ht
      _ = _ := by nlinarith only [twiceTri (t/2)]
  refine ⟨X/2,Y/2,Z/2,?_⟩
  rw [hsq X hX, hsq Y hY, hsq Z hZ] at hx
  omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
private lemma baseModuli (m n : ℕ) (hm : m ∈ ({1,3,5,13,15} : Finset ℕ)) :
    ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · simpa using gauss n
  · exact singleResidue 3 1 (by decide) (by decide) (by decide +kernel) gauss n
  · exact singleResidue 5 3 (by decide) (by decide) (by decide +kernel) gauss n
  · exact singleResidue 13 12 (by decide) (by decide) (by decide +kernel) gauss n
  · exact singleResidue 15 13 (by decide) (by decide) (by decide +kernel) gauss n

end RoundedTriangular

namespace TriShell

/- If all solutions on a sphere were signed permutations of (t,t,3t),
a four-square decomposition of a prime factor of t supplies a contradiction.
The first rows of two quaternion rotations differ only in their first
term when we flip the sign of the first input coordinate. -/
set_option maxHeartbeats 1000000 in
private lemma diagonal (p : ℤ) (ho : p % 2 = 1)
    (h : ∀ x y z : ℤ, x^2+y^2+z^2 = 11*p^2 →
        x^2 = p^2 ∨ x^2 = 9*p^2)
    (a b c d : ℤ) (he : a^2+b^2+c^2+d^2 = p) :
    a^2+b^2 = 0 ∨ c^2+d^2 = 0 := by
  let D := a^2+b^2-c^2-d^2
  let E := 2*(b*c-a*d)
  let F := 2*(b*d+a*c)
  have rot (u : ℤ) (hu : u^2=1) :
      (D*u+E+3*F) = p ∨ (D*u+E+3*F) = -p ∨
      (D*u+E+3*F) = 3*p ∨ (D*u+E+3*F) = -(3*p) := by
    have H := h (D*u+E+3*F)
      (2*(b*c+a*d)*u + (a^2-b^2+c^2-d^2) + 6*(c*d-a*b))
      (2*(b*d-a*c)*u + 2*(c*d+a*b) + 3*(a^2-b^2-c^2+d^2)) (by
        dsimp [D,E,F]
        rw [← he]
        linear_combination (a^2+b^2+c^2+d^2)^2 * hu)
    rw [show 9*p^2 = (3*p)^2 by ring, sq_eq_sq_iff_eq_or_eq_neg,
      sq_eq_sq_iff_eq_or_eq_neg] at H
    tauto
  have h₁ := rot 1 (by norm_num)
  have h₂ := rot (-1) (by norm_num)
  have h₃ : D ≠ 0 := by
    intro hd
    have : p = 2*(c^2+d^2) := by dsimp [D] at hd; omega
    omega
  simp only [mul_one, mul_neg] at h₁ h₂
  have bound : -p ≤ D ∧ D ≤ p := by
    dsimp [D]; constructor <;> nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have : D = p ∨ D = -p := by omega
  dsimp [D] at this
  omega

private lemma noRay (N : ℤ) (hn : 11 < N) (hodd : N % 2 = 1)
    (hex : ∃ x y z : ℤ, x^2+y^2+z^2 = N)
    (hr : ∀ x y z : ℤ, x^2+y^2+z^2 = N →
      N = 11*x^2 ∨ 9*N = 11*x^2) : False := by
  obtain ⟨x,y,z,hxyz⟩ := hex
  have ht : ∃ t : ℕ, N = 11*(t:ℤ)^2 := by
    rcases hr x y z hxyz with h|h
    · exact ⟨x.natAbs, by simpa [Int.natCast_natAbs, sq_abs] using h⟩
    rcases hr y x z (by linarith) with h'|h'
    · exact ⟨y.natAbs, by simpa [Int.natCast_natAbs, sq_abs] using h'⟩
    nlinarith [sq_nonneg z]
  obtain ⟨t,ht⟩ := ht
  have h1 : t ≠ 1 := by intro e; norm_num [e] at ht; omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨w,ew⟩ := hd
  rw [ew, Nat.cast_mul, mul_pow] at ht
  have hw : (w:ℤ) ≠ 0 := by intro h; simp [h] at ht; omega
  have hpo : (p:ℤ)%2 = 1 := by
    rcases hp.eq_two_or_odd with h|h
    · subst p
      norm_num at ht
      omega
    omega
  have small (a b c : ℤ) (h : a^2+b^2+c^2 = 11*(p:ℤ)^2) :
      a^2 = (p:ℤ)^2 ∨ a^2 = 9*(p:ℤ)^2 := by
    have e := hr (a*w) (b*w) (c*w) (by rw [ht]; linear_combination (w:ℤ)^2*h)
    rcases e with e|e
    · left
      apply mul_right_cancel₀ (show (11:ℤ)*(w:ℤ)^2 ≠ 0 by positivity)
      rw [ht] at e
      linear_combination -e
    right
    apply mul_right_cancel₀ (show (11:ℤ)*(w:ℤ)^2 ≠ 0 by positivity)
    rw [ht] at e
    linear_combination -e
  obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares p
  have he : (a:ℤ)^2+b^2+c^2+d^2 = p := by exact_mod_cast hs
  have h₂ := diagonal p hpo small a b c d he
  have h₃ := diagonal p hpo small a c b d (by linarith)
  have h₄ := diagonal p hpo small a d b c (by linarith)
  have e : p = a*a ∨ p = b*b ∨ p = c*c ∨ p = d*d := by
    have := sq_nonneg (a:ℤ)
    have := sq_nonneg (b:ℤ)
    have := sq_nonneg (c:ℤ)
    have := sq_nonneg (d:ℤ)
    have e' : (p:ℤ) = a^2 ∨ (p:ℤ) = b^2 ∨ (p:ℤ) = c^2 ∨ (p:ℤ) = d^2 := by omega
    simp only [pow_two] at e'
    exact_mod_cast e'
  have no (u : ℕ) (hu : p = u*u) : False := by
    have ne : u ≠ 1 := by intro eu; rw [eu] at hu; exact hp.ne_one hu
    exact Nat.not_prime_mul ne ne (hu ▸ hp)
  rcases e with e|e|e|e <;> exact no _ e

/- The two available reflections, after sorting and changing signs, induce
3(d₁+d₂) = -5d on d=x-y. All powers of 3 then divide every such d. -/
private lemma rigid (P : ℤ → ℤ → ℤ → Prop)
    (step : ∀ x y z, P x y z → ∃ a b c d e f : ℤ,
      P a b c ∧ P d e f ∧ 3*(a-b) = -4*x+y+z ∧ 3*(d-e) = -x+4*y-z)
    (x y z : ℤ) (h : P x y z) : x = y ∧ z = 3*x := by
  have all (k : ℕ) : ∀ x y z, P x y z → (3:ℤ)^k ∣ x-y := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x y z h
      obtain ⟨a,b,c,d,e,f,h₁,h₂,u,v⟩ := step x y z h
      obtain ⟨r,hr⟩ := ih a b c h₁
      obtain ⟨s,hs⟩ := ih d e f h₂
      obtain ⟨t,ht⟩ := ih x y z h
      have eq : 5*t = -3*(r+s) := by
        apply mul_left_cancel₀ (show (3:ℤ)^k ≠ 0 by positivity)
        linear_combination u + v - 3*hr - 3*hs - 5*ht
      have dt : (3:ℤ) ∣ t := by omega
      rw [ht,pow_succ]
      exact mul_dvd_mul_left _ dt
  have same (x y z : ℤ) (h : P x y z) : x = y := by
    by_contra ne
    have e := Int.natAbs_dvd_natAbs.mpr (all (x-y).natAbs x y z h)
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) e
    rw [Int.natAbs_pow] at le
    exact (Nat.lt_pow_self (a:=3) (n:=(x-y).natAbs) (by decide)).not_ge le
  obtain ⟨a,b,c,d,e,f,h₁,_,u,_⟩ := step x y z h
  have := same a b c h₁
  have := same x y z h
  omega

private lemma reflect (x y z : ℤ) (hd : 3 ∣ x+y+z) :
    ∃ a b c : ℤ, a^2+b^2+c^2 = x^2+y^2+z^2 ∧
      3*a = x-2*y-2*z ∧ 3*b = y-2*x-2*z ∧ 3*c = z-2*x-2*y := by
  obtain ⟨t,ht⟩ := hd
  exact ⟨x-2*t,y-2*t,z-2*t,by linear_combination -4*t*ht,by omega,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma twoMoves (x y z : ℤ) (h : (x^2+y^2+z^2)%3 = 2) :
    let A := 3 ∣ x+y+z
    let B := 3 ∣ x+y+ -z
    let C := 3 ∣ x+ -y+z
    let D := 3 ∣ x+ -y+ -z
    ((A ∧ B) ∨ (C ∧ D)) ∨ ((A ∨ B) ∧ (C ∨ D)) := by
  have sq (a : ℤ) : a^2%3 = 0 ∧ a%3 = 0 ∨ a^2%3 = 1 ∧ a%3 ≠ 0 := by
    have eq : (a%3)^2%3 = a^2%3 := (Int.mod_modEq a 3).pow 2
    rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with e|e|e <;>
      norm_num [← eq,e]
  have := sq x
  have := sq y
  have := sq z
  dsimp only
  have cases3 (a : ℤ) : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  rcases cases3 x with hx|hx|hx <;> rcases cases3 y with hy|hy|hy <;>
    rcases cases3 z with hz|hz|hz <;> omega

private lemma sqCong {x y m : ℤ} (h : x ≡ y [ZMOD 4*m]) :
    x^2 ≡ y^2 [ZMOD 8*m] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h
  apply Int.modEq_iff_dvd.mpr
  refine ⟨t*(x+2*m*t),?_⟩
  rw [show y = x+4*m*t by omega]
  ring

private lemma modInv {x y m i : ℤ} (hi : 3*i ≡ 1 [ZMOD m])
    (h : 3*x ≡ 3*y [ZMOD m]) : x ≡ y [ZMOD m] := by
  have hi' (u : ℤ) : 3*u*i ≡ u [ZMOD m] := by
    rw [mul_right_comm]; simpa using hi.mul_right u
  exact (hi' x).symm.trans ((h.mul_right i).trans (hi' y))

private lemma shrink (m : ℕ) (hm : 0 < m) (x : ℤ) (hx : x%2=1) :
    ∃ (a : Fin m) (u : ℤ), u^2=x^2 ∧ u ≡ 2*(a.val:ℤ)+1 [ZMOD 4*(m:ℤ)] := by
  let r := x%(4*(m:ℤ))
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < 4*(m:ℤ) := Int.emod_lt_of_pos _ (by omega)
  have he : r ≡ x [ZMOD 4*(m:ℤ)] := Int.mod_modEq _ _
  have hodd : r%2 = 1 :=
    Eq.trans (he.of_dvd (show 2 ∣ 4*(m:ℤ) by omega)) hx
  by_cases h : r < 2*m
  · refine ⟨⟨(r/2).toNat,by omega⟩,x,rfl,?_⟩
    change x ≡ 2*((r/2).toNat:ℤ)+1 [ZMOD 4*(m:ℤ)]
    rw [show 2*((r/2).toNat:ℤ)+1 = r by omega]
    exact he.symm
  · let t := 4*(m:ℤ)-r
    have ht : t%2=1 ∧ 0 ≤ t ∧ t < 2*m := by dsimp [t]; omega
    refine ⟨⟨(t/2).toNat,by omega⟩,-x,by ring,?_⟩
    change -x ≡ 2*((t/2).toNat:ℤ)+1 [ZMOD 4*(m:ℤ)]
    rw [show 2*((t/2).toNat:ℤ)+1 = t by omega]
    exact he.symm.neg.trans (Int.modEq_iff_dvd.mpr ⟨1,by dsimp [t]; ring⟩)

private lemma oddCoords (x y z : ℤ) (h : (x^2+y^2+z^2)%8=3) :
    x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  have sq (a : ℤ) : (a^2%8 = 0 ∨ a^2%8 = 4) ∨ a^2%8 = 1 ∧ a%2=1 := by
    have eq : (a%8)^2%8 = a^2%8 := (Int.mod_modEq a 8).pow 2
    rcases (show a%8=0 ∨ a%8=1 ∨ a%8=2 ∨ a%8=3 ∨ a%8=4 ∨ a%8=5 ∨ a%8=6 ∨ a%8=7 by omega)
      with e|e|e|e|e|e|e|e <;> norm_num [← eq,e] <;> omega
  have := sq x
  have := sq y
  have := sq z
  omega

/- Once all but the (1,1,3) residue pattern have been excluded, the
two integral reflections are forced. The case of norm 11 is excluded. -/
set_option maxHeartbeats 1200000 in
private lemma forced (N L i : ℤ) (hn : 11 < N) (hodd : N % 2 = 1)
    (h3 : N%3=2) (hL : 16 ≤ L) (hi : 3*i ≡ 1 [ZMOD L])
    (hex : ∃ x y z : ℤ, x^2+y^2+z^2 = N)
    (shape : ∀ x y z : ℤ, x^2+y^2+z^2 = N →
      ∃ a b c : ℤ, a^2+b^2+c^2 = N ∧ a ≡ 1 [ZMOD L] ∧ b ≡ 1 [ZMOD L] ∧
        c ≡ 3 [ZMOD L] ∧ (x^2=a^2 ∨ x^2=b^2 ∨ x^2=c^2)) : False := by
  let P := fun x y z : ℤ => x^2+y^2+z^2=N ∧ x ≡ 1 [ZMOD L] ∧
      y ≡ 1 [ZMOD L] ∧ z ≡ 3 [ZMOD L]
  have avoid (a b c : ℤ) (e : a^2+b^2+c^2=N) :
      ¬ 3*a ≡ -1 [ZMOD L] ∧ ¬ 3*a ≡ 5 [ZMOD L] := by
    obtain ⟨u,v,w,_,hu,hv,hw,eq⟩ := shape a b c e
    have E : 3*a ≡ 3 [ZMOD L] ∨ 3*a ≡ -3 [ZMOD L] ∨
        3*a ≡ 9 [ZMOD L] ∨ 3*a ≡ -9 [ZMOD L] := by
      simp only [sq_eq_sq_iff_eq_or_eq_neg] at eq
      rcases eq with (rfl|rfl)|(rfl|rfl)|(rfl|rfl)
      · exact .inl (hu.mul_left 3)
      · exact .inr (.inl (hu.neg.mul_left 3))
      · exact .inl (hv.mul_left 3)
      · exact .inr (.inl (hv.neg.mul_left 3))
      · exact .inr (.inr (.inl (hw.mul_left 3)))
      · exact .inr (.inr (.inr (hw.neg.mul_left 3)))
    have imp (r s : ℤ) (hr : 3*a ≡ r [ZMOD L]) (hs : 3*a ≡ s [ZMOD L])
        (hne : r ≠ s) (hsz : (s-r).natAbs < L.natAbs) : False := by
      have hd := Int.modEq_iff_dvd.mp (hr.symm.trans hs)
      exact hsz.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega))
        (Int.natAbs_dvd_natAbs.mpr hd))
    constructor <;> intro hs <;> rcases E with h|h|h|h <;>
      exact imp _ _ h hs (by decide) (by omega)
  have step : ∀ x y z, P x y z → ∃ a b c d e f : ℤ,
      P a b c ∧ P d e f ∧ 3*(a-b) = -4*x+y+z ∧ 3*(d-e) = -x+4*y-z := by
    rintro x y z ⟨he,hx,hy,hz⟩
    have hA : ¬ 3 ∣ x+y+z := by
      intro hd
      obtain ⟨a,b,c,eq,_,_,ec⟩ := reflect x y z hd
      apply (avoid c a b (by linarith)).1
      rw [ec]
      exact (hz.sub (hx.mul_left 2)).sub (hy.mul_left 2)
    have hB : ¬ 3 ∣ x+y+ -z := by
      intro hd
      obtain ⟨a,b,c,eq,ea,_,_⟩ := reflect x y (-z) hd
      apply (avoid a b c (by linarith)).2
      rw [ea]
      exact (hx.sub (hy.mul_left 2)).sub (hz.neg.mul_left 2)
    have moves := twoMoves x y z (he.symm ▸ h3)
    dsimp only at moves
    obtain ⟨hC,hD⟩ : 3 ∣ x+ -y+z ∧ 3 ∣ x+ -y+ -z := by tauto
    obtain ⟨a,b,c,eq,ea,eb,ec⟩ := reflect x (-y) (-z) hD
    obtain ⟨d,e,f,eq',ed,ee,ef⟩ := reflect x (-y) z hC
    refine ⟨b,-c,a,f,-d,-e,⟨by linarith,?_,?_,?_⟩,⟨by linarith,?_,?_,?_⟩,
      by omega, by omega⟩
    · apply modInv hi
      rw [eb]
      exact (hy.neg.sub (hx.mul_left 2)).sub (hz.neg.mul_left 2)
    · apply modInv hi
      rw [mul_neg,ec]
      exact ((hz.neg.sub (hx.mul_left 2)).sub (hy.neg.mul_left 2)).neg
    · apply modInv hi
      rw [ea]
      exact (hx.sub (hy.neg.mul_left 2)).sub (hz.neg.mul_left 2)
    · apply modInv hi
      rw [ef]
      exact (hz.sub (hx.mul_left 2)).sub (hy.neg.mul_left 2)
    · apply modInv hi
      rw [mul_neg,ed]
      exact ((hx.sub (hy.neg.mul_left 2)).sub (hz.mul_left 2)).neg
    · apply modInv hi
      rw [mul_neg,ee]
      exact ((hy.neg.sub (hx.mul_left 2)).sub (hz.mul_left 2)).neg
  apply noRay N hn hodd hex
  intro x y z he
  obtain ⟨a,b,c,e,ha,hb,hc,h⟩ := shape x y z he
  obtain ⟨rfl,rfl⟩ := rigid P step a b c ⟨e,ha,hb,hc⟩
  rcases h with h|h|h
  · left; nlinarith
  · left; nlinarith
  · right; nlinarith

/- Recover signs and the exceptional linear pattern from the sum 11.
The period L may be smaller than 4m for odd moduli. -/
set_option maxHeartbeats 800000 in
private lemma exceptional (m : ℕ) (N L i : ℤ) (hm : 0 < m)
    (hn : 11 < N) (h8 : N%8 = 3) (h3 : N%3=2) (hL : 16 ≤ L)
    (hd : L ∣ 4*(m:ℤ)) (hi : 3*i ≡ 1 [ZMOD L])
    (hex : ∃ x y z : ℤ, x^2+y^2+z^2=N)
    (test : ∀ a : Fin m,
      let x := 2*(a.val:ℤ)+1
      let X := x^2 % (8*(m:ℤ))
      X ≤ 11 → (X = 1 ∧ (x ≡ 1 [ZMOD L] ∨ -x ≡ 1 [ZMOD L])) ∨
                (X = 9 ∧ (x ≡ 3 [ZMOD L] ∨ -x ≡ 3 [ZMOD L])))
    (hall : ∀ x y z : ℤ, x^2+y^2+z^2=N →
      x^2%(8*(m:ℤ))+y^2%(8*(m:ℤ))+z^2%(8*(m:ℤ))=11) : False := by
  let R := fun x : ℤ => x^2%(8*(m:ℤ))
  have normalize (x : ℤ) (hx : x%2=1) (hs : R x ≤ 11) :
      ∃ a : ℤ, a^2=x^2 ∧
      ((R x=1 ∧ a ≡ 1 [ZMOD L]) ∨ (R x=9 ∧ a ≡ 3 [ZMOD L])) := by
    obtain ⟨j,u,eu,hu⟩ := shrink m hm x hx
    have e : R x = R (2*(j.val:ℤ)+1) := by dsimp [R]; rw [← eu]; exact sqCong hu
    rw [e] at hs ⊢
    have hg := hu.of_dvd hd
    rcases test j hs with ⟨e,h|h⟩|⟨e,h|h⟩
    · exact ⟨u,eu,.inl ⟨e,hg.trans h⟩⟩
    · exact ⟨-u,by simpa using eu,.inl ⟨e,hg.neg.trans h⟩⟩
    · exact ⟨u,eu,.inr ⟨e,hg.trans h⟩⟩
    · exact ⟨-u,by simpa using eu,.inr ⟨e,hg.neg.trans h⟩⟩
  apply forced N L i hn (by omega) h3 hL hi hex
  intro x y z h
  have e : R x+R y+R z=11 := hall x y z h
  have nn (v : ℤ) : 0 ≤ R v := Int.emod_nonneg _ (by omega)
  have := nn x
  have := nn y
  have := nn z
  obtain ⟨hx,hy,hz⟩ := oddCoords x y z (h.symm ▸ h8)
  obtain ⟨a,ea,ha⟩ := normalize x hx (by omega)
  obtain ⟨b,eb,hb⟩ := normalize y hy (by omega)
  obtain ⟨c,ec,hc⟩ := normalize z hz (by omega)
  rcases ha with ⟨e₁,u⟩|⟨e₁,u⟩ <;> rcases hb with ⟨e₂,v⟩|⟨e₂,v⟩ <;>
    rcases hc with ⟨e₃,w⟩|⟨e₃,w⟩ <;> try omega
  · exact ⟨a,b,c,by linarith,u,v,w,.inl ea.symm⟩
  · exact ⟨a,c,b,by linarith,u,w,v,.inl ea.symm⟩
  · exact ⟨b,c,a,by linarith,v,w,u,.inr (.inr ea.symm)⟩

/- For odd m one can halve the period as long as the inputs are odd. -/
private lemma shorter (m : ℕ) (hm : 0 < m) (x : ℤ) (hx : x%2=1) :
    let d := if m%2=0 then m else (m+1)/2
    let k : ℤ := if m%2=0 then 4*(m:ℤ) else 2*(m:ℤ)
    ∃ (a : Fin d) (u : ℤ), u^2=x^2 ∧ u ≡ 2*(a.val:ℤ)+1 [ZMOD k] := by
  obtain ⟨a,u,h,hu⟩ := shrink m hm x hx
  dsimp only
  by_cases he : m%2 = 0
  · simp only [if_pos he]
    exact ⟨⟨a.val,by simp [he]⟩,u,h,hu⟩
  simp only [if_neg he]
  have h' := hu.of_dvd (show 2*(m:ℤ) ∣ 4*(m:ℤ) from ⟨2,by ring⟩)
  by_cases ha : a.val < (m+1)/2
  · exact ⟨⟨a.val,by simpa [he] using ha⟩,u,h,h'⟩
  refine ⟨⟨m-1-a.val,by simp only [if_neg he]; omega⟩,-u,by simpa using h,h'.neg.trans ?_⟩
  apply Int.modEq_iff_dvd.mpr
  exact ⟨1,by dsimp only; omega⟩

private lemma shorterSq {m : ℕ} {x y : ℤ} (hx : x%2=1)
    (h : x ≡ y [ZMOD if m%2=0 then 4*(m:ℤ) else 2*(m:ℤ)]) :
    x^2 ≡ y^2 [ZMOD 8*(m:ℤ)] := by
  split_ifs at h with he
  · exact sqCong h
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h
  have e : 2 ∣ t*(x+(m:ℤ)*t) := by
    rcases (show t%2=0 ∨ t%2=1 by omega) with h|h
    · exact dvd_mul_of_dvd_left (by omega) _
    apply dvd_mul_of_dvd_right
    have g : (m:ℤ)*t ≡ 1 [ZMOD 2] :=
      (show (m:ℤ) ≡ 1 [ZMOD 2] from (show (m:ℤ)%2=1%2 by omega)).mul
        (show t ≡ 1 [ZMOD 2] from h)
    change (m:ℤ)*t%2=1%2 at g
    omega
  obtain ⟨s,hs⟩ := e
  apply Int.modEq_iff_dvd.mpr
  refine ⟨s,?_⟩
  rw [show y=x+2*(m:ℤ)*t by omega]
  linear_combination 4*(m:ℤ)*hs

/- A finite test for deleting impossible residue patterns. P and Q
depend only on the sum and product of the three least square residues.
At least two of the four sign choices must give integral neighbors.
The test only needs to check their residues, independent of N. -/
set_option maxHeartbeats 1200000 in
private lemma prune {N : ℤ} (m : ℕ) (r i : ℤ) (hm : 0 < m)
    (hn : N%8=3) (h3 : N%3=2) (hr : N ≡ 8*r+3 [ZMOD 8*(m:ℤ)])
    (hi : 3*i ≡ 1 [ZMOD 4*(m:ℤ)])
    (P Q : ℤ → ℤ → Prop)
    (check : ∀ a b c : Fin (if m%2=0 then m else (m+1)/2),
      let R := fun x : ℤ => x^2 % (8*(m:ℤ))
      let x := 2*(a.val:ℤ)+1
      let y := 2*(b.val:ℤ)+1
      let z := 2*(c.val:ℤ)+1
      let X := R x
      let Y := R y
      let Z := R z
      (X+Y+Z)%(8*(m:ℤ)) = (8*r+3)%(8*(m:ℤ)) → P (X+Y+Z) (X*Y*Z) →
      let move := fun u v w : ℤ =>
        let U := R ((u-2*v-2*w)*i)
        let V := R ((v-2*u-2*w)*i)
        let W := R ((w-2*u-2*v)*i)
        P (U+V+W) (U*V*W)
      let A := move x y z
      let B := move x y (-z)
      let C := move x (-y) z
      let D := move x (-y) (-z)
      (((A ∧ B) ∨ (C ∧ D)) ∨ ((A ∨ B) ∧ (C ∨ D))) → Q (X+Y+Z) (X*Y*Z)) :
    let R := fun x : ℤ => x^2 % (8*(m:ℤ))
    (∀ x y z : ℤ, x^2+y^2+z^2=N → P (R x+R y+R z) (R x*R y*R z)) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → Q (R x+R y+R z) (R x*R y*R z)) := by
  intro R hP x y z eq
  let l : ℤ := if m%2=0 then 4*(m:ℤ) else 2*(m:ℤ)
  have hil : 3*i ≡ 1 [ZMOD l] := hi.of_dvd (by
    dsimp [l]; split
    · exact dvd_refl _
    · exact ⟨2,by ring⟩)
  have calcR (u v w U V W a : ℤ) (ho : a%2=1) (ea : 3*a=u-2*v-2*w)
      (hu : u ≡ U [ZMOD l]) (hv : v ≡ V [ZMOD l])
      (hw : w ≡ W [ZMOD l]) :
      R a = R ((U-2*V-2*W)*i) := by
    apply shorterSq ho
    have h : 3*a ≡ U-2*V-2*W [ZMOD l] := by
      rw [ea]
      exact (hu.sub (hv.mul_left 2)).sub (hw.mul_left 2)
    have h' : 3*a*i ≡ a [ZMOD l] := by
      rw [mul_right_comm]; simpa using hil.mul_right a
    exact h'.symm.trans (h.mul_right i)
  let move := fun u v w : ℤ =>
    let U := R ((u-2*v-2*w)*i)
    let V := R ((v-2*u-2*w)*i)
    let W := R ((w-2*u-2*v)*i)
    P (U+V+W) (U*V*W)
  have nextP (u v w U V W : ℤ) (e : u^2+v^2+w^2=N)
      (hu : u ≡ U [ZMOD l]) (hv : v ≡ V [ZMOD l])
      (hw : w ≡ W [ZMOD l]) (hd : 3 ∣ u+v+w) : move U V W := by
    obtain ⟨a,b,c,he,ha,hb,hc⟩ := reflect u v w hd
    have h := hP a b c (he.trans e)
    obtain ⟨oa,ob,oc⟩ := oddCoords a b c (by rw [he,e,hn])
    rw [calcR _ _ _ _ _ _ _ oa ha hu hv hw,calcR _ _ _ _ _ _ _ ob hb hv hu hw,
      calcR _ _ _ _ _ _ _ oc hc hw hu hv] at h
    exact h
  obtain ⟨hx,hy,hz⟩ := oddCoords x y z (eq.symm ▸ hn)
  obtain ⟨a,u,eu,hu⟩ := shorter m hm x hx
  obtain ⟨b,v,ev,hv⟩ := shorter m hm y hy
  obtain ⟨c,w,ew,hw⟩ := shorter m hm z hz
  obtain ⟨hx,hy,hz⟩ := oddCoords u v w (by rw [eu,ev,ew,eq,hn])
  have rx : R x = R (2*(a.val:ℤ)+1) := by dsimp [R]; rw [← eu]; exact shorterSq hx hu
  have ry : R y = R (2*(b.val:ℤ)+1) := by dsimp [R]; rw [← ev]; exact shorterSq hy hv
  have rz : R z = R (2*(c.val:ℤ)+1) := by dsimp [R]; rw [← ew]; exact shorterSq hz hw
  have g : R x + R y + R z ≡ 8*r+3 [ZMOD 8*(m:ℤ)] := by
    have e : R x + R y + R z ≡ x^2+y^2+z^2 [ZMOD 8*(m:ℤ)] :=
      ((Int.mod_modEq _ _).add (Int.mod_modEq _ _)).add (Int.mod_modEq _ _)
    rw [eq] at e
    exact e.trans hr
  have p := hP x y z eq
  rw [rx,ry,rz] at g p ⊢
  apply check a b c g p
  have e : u^2+v^2+w^2=N := by rw [eu,ev,ew,eq]
  have t := twoMoves u v w (e.symm ▸ h3)
  have hA := nextP u v w _ _ _ e hu hv hw
  have hB := nextP u v (-w) _ _ _ (by simpa using e) hu hv hw.neg
  have hC := nextP u (-v) w _ _ _ (by simpa using e) hu hv.neg hw
  have hD := nextP u (-v) (-w) _ _ _ (by simpa using e) hu hv.neg hw.neg
  rcases t with ((⟨a,b⟩|⟨c,d⟩)|⟨a|b,c|d⟩)
  · exact .inl (.inl ⟨hA a,hB b⟩)
  · exact .inl (.inr ⟨hC c,hD d⟩)
  · exact .inr ⟨.inl (hA a),.inl (hC c)⟩
  · exact .inr ⟨.inl (hA a),.inr (hD d)⟩
  · exact .inr ⟨.inr (hB b),.inl (hC c)⟩
  · exact .inr ⟨.inr (hB b),.inr (hD d)⟩

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate4_4 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*4+3 [ZMOD 8*4]) :
    let R := fun x : ℤ => x^2%(8*4)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*4+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 4 4 11 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*4+3)
    (fun s t => (s,t) = (3,1)) (by decide +kernel) h0
  exact prune 4 4 11 (by decide) hn h3 hr (by decide)
    (fun s t => (s,t) = (3,1))
    (fun s _ => s = 11) (by decide +kernel) h1

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate4_6 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*6+3 [ZMOD 8*4]) :
    let R := fun x : ℤ => x^2%(8*4)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*6+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 4 6 11 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*6+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate4_5 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*5+3 [ZMOD 8*4]) :
    let R := fun x : ℤ => x^2%(8*4)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*5+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 4 5 11 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*5+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate8_10 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*10+3 [ZMOD 8*8]) :
    let R := fun x : ℤ => x^2%(8*8)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*10+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 8 10 11 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*10+3)
    (fun s t => (s,t) = (19,81)) (by decide +kernel) h0
  exact prune 8 10 11 (by decide) hn h3 hr (by decide)
    (fun s t => (s,t) = (19,81))
    (fun s _ => s = 11) (by decide +kernel) h1

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate8_14 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*14+3 [ZMOD 8*8]) :
    let R := fun x : ℤ => x^2%(8*8)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*14+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 8 14 11 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*14+3)
    (fun s t => s = 51 ∧ t = 561 ∨ s = 51 ∧ t = 4913) (by decide +kernel) h0
  exact prune 8 14 11 (by decide) hn h3 hr (by decide)
    (fun s t => s = 51 ∧ t = 561 ∨ s = 51 ∧ t = 4913)
    (fun s _ => s = 11) (by decide +kernel) h1

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate8_9 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*9+3 [ZMOD 8*8]) :
    let R := fun x : ℤ => x^2%(8*8)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*9+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 8 9 11 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*9+3)
    (fun s t => s = 11 ∧ t = 9 ∨ s = 139 ∧ t = 81225) (by decide +kernel) h0
  exact prune 8 9 11 (by decide) hn h3 hr (by decide)
    (fun s t => s = 11 ∧ t = 9 ∨ s = 139 ∧ t = 81225)
    (fun s _ => s = 11) (by decide +kernel) h1

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate17_16 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*16+3 [ZMOD 8*17]) :
    let R := fun x : ℤ => x^2%(8*17)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*16+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 17 16 23 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*16+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate17_17 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*17+3 [ZMOD 8*17]) :
    let R := fun x : ℤ => x^2%(8*17)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*17+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 17 17 23 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*17+3)
    (fun s t => (s,t) = (3,1)) (by decide +kernel) h0
  exact prune 17 17 23 (by decide) hn h3 hr (by decide)
    (fun s t => (s,t) = (3,1))
    (fun s _ => s = 11) (by decide +kernel) h1

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate17_12 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*12+3 [ZMOD 8*17]) :
    let R := fun x : ℤ => x^2%(8*17)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*12+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 17 12 23 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*12+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate19_19 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*19+3 [ZMOD 8*19]) :
    let R := fun x : ℤ => x^2%(8*19)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*19+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 19 19 51 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*19+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate19_21 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*21+3 [ZMOD 8*19]) :
    let R := fun x : ℤ => x^2%(8*19)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*21+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 19 21 51 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*21+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate19_20 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*20+3 [ZMOD 8*19]) :
    let R := fun x : ℤ => x^2%(8*19)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*20+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 19 20 51 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*20+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate31_31 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*31+3 [ZMOD 8*31]) :
    let R := fun x : ℤ => x^2%(8*31)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*31+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 31 31 83 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*31+3)
    (fun s t => s = 3 ∧ t = 1 ∨ s = 499 ∧ t = 4144049 ∨ s = 499 ∧ t = 4209137) (by decide +kernel) h0
  have h2 := prune 31 31 83 (by decide) hn h3 hr (by decide)
    (fun s t => s = 3 ∧ t = 1 ∨ s = 499 ∧ t = 4144049 ∨ s = 499 ∧ t = 4209137)
    (fun s t => (s,t) = (3,1)) (by decide +kernel) h1
  exact prune 31 31 83 (by decide) hn h3 hr (by decide)
    (fun s t => (s,t) = (3,1))
    (fun s _ => s = 11) (by decide +kernel) h2

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate31_33 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*33+3 [ZMOD 8*31]) :
    let R := fun x : ℤ => x^2%(8*31)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*33+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 31 33 83 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*33+3)
    (fun s t => s = 515 ∧ t = 4730817 ∨ s = 515 ∧ t = 4212225) (by decide +kernel) h0
  have h2 := prune 31 33 83 (by decide) hn h3 hr (by decide)
    (fun s t => s = 515 ∧ t = 4730817 ∨ s = 515 ∧ t = 4212225)
    (fun s t => (s,t) = (515,4730817)) (by decide +kernel) h1
  exact prune 31 33 83 (by decide) hn h3 hr (by decide)
    (fun s t => (s,t) = (515,4730817))
    (fun s _ => s = 11) (by decide +kernel) h2

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate31_32 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*32+3 [ZMOD 8*31]) :
    let R := fun x : ℤ => x^2%(8*31)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*32+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 31 32 83 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*32+3)
    (fun s t => s = 11 ∧ t = 9 ∨ s = 507 ∧ t = 4507129) (by decide +kernel) h0
  exact prune 31 32 83 (by decide) hn h3 hr (by decide)
    (fun s t => s = 11 ∧ t = 9 ∨ s = 507 ∧ t = 4507129)
    (fun s _ => s = 11) (by decide +kernel) h1

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate35_31 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*31+3 [ZMOD 8*35]) :
    let R := fun x : ℤ => x^2%(8*35)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*31+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 35 31 47 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*31+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate35_62 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*62+3 [ZMOD 8*35]) :
    let R := fun x : ℤ => x^2%(8*35)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*62+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 35 62 47 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*62+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate35_33 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*33+3 [ZMOD 8*35]) :
    let R := fun x : ℤ => x^2%(8*35)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*33+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 35 33 47 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*33+3)
    (fun s _ => s = 11) (by decide +kernel) h0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate55_55 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*55+3 [ZMOD 8*55]) :
    let R := fun x : ℤ => x^2%(8*55)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*55+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 55 55 147 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*55+3)
    (fun s t => s = 883 ∧ t = 23254385 ∨ s = 883 ∧ t = 23254385) (by decide +kernel) h0
  exact prune 55 55 147 (by decide) hn h3 hr (by decide)
    (fun s t => s = 883 ∧ t = 23254385 ∨ s = 883 ∧ t = 23254385)
    (fun s _ => s = 11) (by decide +kernel) h1

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate55_57 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*57+3 [ZMOD 8*55]) :
    let R := fun x : ℤ => x^2%(8*55)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*57+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  have h1 := prune 55 57 147 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*57+3)
    (fun s t => (s,t) = (899,24876225)) (by decide +kernel) h0
  exact prune 55 57 147 (by decide) hn h3 hr (by decide)
    (fun s t => (s,t) = (899,24876225))
    (fun s _ => s = 11) (by decide +kernel) h1

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate55_53 {N : ℤ} (hn : N%8=3) (h3 : N%3=2)
    (hr : N ≡ 8*53+3 [ZMOD 8*55]) :
    let R := fun x : ℤ => x^2%(8*55)
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*53+3) →
    (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11) := by
  intro R h0
  exact prune 55 53 147 (by decide) hn h3 hr (by decide)
    (fun s _ => s ≠ 8*53+3)
    (fun s _ => s = 11) (by decide +kernel) h0

open Nat

private lemma peelSquare (m : ℕ) (hm : 0 < m) (x : ℤ) (hx : x%2=1) :
    ∃ u : ℕ, x^2 = x^2%(8*(m:ℤ)) + 8*(m:ℤ)*((triangular u/m:ℕ):ℤ) := by
  let u := x.natAbs/2
  have h : (x.natAbs:ℤ) = 2*(u:ℤ)+1 := by dsimp [u]; omega
  have ht : 2*(triangular u:ℤ) = (u:ℤ)*(u+1) := by
    exact_mod_cast RoundedTriangular.twiceTri u
  have he : x^2 = 8*(triangular u:ℤ)+1 := by
    rw [← Int.natAbs_pow_two x,h]
    linear_combination -4*ht
  have hd : ((triangular u%m:ℕ):ℤ)+(m:ℤ)*((triangular u/m:ℕ):ℤ) = triangular u := by
    exact_mod_cast Nat.mod_add_div (triangular u) m
  have lt := Nat.mod_lt (triangular u) hm
  have eq : 8*((triangular u%m:ℕ):ℤ)+1 + 8*(m:ℤ)*((triangular u/m:ℕ):ℤ) = x^2 := by
    linear_combination 8*hd - he
  have hmod := (Int.ediv_emod_unique (show 0 < 8*(m:ℤ) by omega)).mpr
    ⟨eq,by omega,by omega⟩
  exact ⟨u,by rw [hmod.2]; exact eq.symm⟩

private lemma useShell (gauss : ∀ t : ℕ, ∃ a b c : ℕ, t = triangular a + triangular b + triangular c)
    (m n r : ℕ) (hm : 0 < m)
    (force : let N := 8*((m:ℤ)*n+r)+3
             N%8=3 → N ≡ 8*(r:ℤ)+3 [ZMOD 8*(m:ℤ)] →
             (∃ x y z : ℤ, x^2+y^2+z^2=N) →
             (∀ x y z : ℤ, x^2+y^2+z^2=N →
               x^2%(8*(m:ℤ))+y^2%(8*(m:ℤ))+z^2%(8*(m:ℤ)) ≠ 8*(r:ℤ)+3) → False) :
    ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m := by
  let N := 8*((m:ℤ)*n+r)+3
  have h8 : N%8=3 := by dsimp [N]; omega
  have hmod : N ≡ 8*(r:ℤ)+3 [ZMOD 8*(m:ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-(n:ℤ),by dsimp [N]; ring⟩
  have hex : ∃ x y z : ℤ, x^2+y^2+z^2=N := by
    obtain ⟨a,b,c,e⟩ := gauss (m*n+r)
    have e' : (m:ℤ)*n+r = (triangular a:ℤ)+triangular b+triangular c := by exact_mod_cast e
    have ht (u : ℕ) : 2*(triangular u:ℤ) = (u:ℤ)*(u+1) := by
      exact_mod_cast RoundedTriangular.twiceTri u
    refine ⟨2*a+1,2*b+1,2*c+1,?_⟩
    dsimp [N]
    linear_combination -8*e' -4*ht a -4*ht b -4*ht c
  by_contra bad
  have avoid (x y z : ℤ) (he : x^2+y^2+z^2=N) :
      x^2%(8*(m:ℤ))+y^2%(8*(m:ℤ))+z^2%(8*(m:ℤ)) ≠ 8*(r:ℤ)+3 := by
    intro e
    obtain ⟨hx,hy,hz⟩ := oddCoords x y z (he.symm ▸ h8)
    obtain ⟨a,ea⟩ := peelSquare m hm x hx
    obtain ⟨b,eb⟩ := peelSquare m hm y hy
    obtain ⟨c,ec⟩ := peelSquare m hm z hz
    apply bad
    refine ⟨a,b,c,?_⟩
    apply Int.natCast_inj.mp
    rw [Nat.cast_add,Nat.cast_add]
    apply mul_left_cancel₀ (show 8*(m:ℤ) ≠ 0 by positivity)
    dsimp [N] at he
    linear_combination ea + eb + ec - he + e
  exact force h8 hmod hex avoid

/- Choose a shell with norm 2 modulo 3. In the absence of a desired
representation, every three-square representation must avoid the target
residue sum. The finite certificate forces that sum down to 11. -/
private lemma fromShell (gauss : ∀ t : ℕ, ∃ a b c : ℕ, t = triangular a + triangular b + triangular c)
    (m n r : ℕ) (L i : ℤ)
    (hm : 0 < m) (hr : 1 < r) (h3 : (8*((m:ℤ)*n+r)+3)%3=2)
    (hL : 16 ≤ L) (hd : L ∣ 4*(m:ℤ)) (hi : 3*i ≡ 1 [ZMOD L])
    (test : (8*(r:ℤ)+3)%(8*(m:ℤ)) = 11%(8*(m:ℤ)) → ∀ a : Fin m,
      let x := 2*(a.val:ℤ)+1
      let X := x^2 % (8*(m:ℤ))
      X ≤ 11 → (X = 1 ∧ (x ≡ 1 [ZMOD L] ∨ -x ≡ 1 [ZMOD L])) ∨
                (X = 9 ∧ (x ≡ 3 [ZMOD L] ∨ -x ≡ 3 [ZMOD L])))
    (cert : ∀ {N : ℤ}, N%8=3 → N%3=2 → N ≡ 8*(r:ℤ)+3 [ZMOD 8*(m:ℤ)] →
      let R := fun x : ℤ => x^2%(8*(m:ℤ))
      (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z ≠ 8*(r:ℤ)+3) →
      (∀ x y z : ℤ, x^2+y^2+z^2=N → R x+R y+R z = 11)) :
    ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m := by
  apply useShell gauss m n r hm
  intro N h8 hmod hex avoid
  have hn : 11 < N := by
    have : 0 ≤ (m:ℤ)*n := by positivity
    dsimp [N]; omega
  have all := cert h8 h3 hmod avoid
  apply exceptional m N L i hm hn h8 h3 hL hd hi hex _ all
  apply test
  obtain ⟨a,b,c,e⟩ := hex
  have s := all a b c e
  have hg : a^2%(8*(m:ℤ))+b^2%(8*(m:ℤ))+c^2%(8*(m:ℤ)) ≡ N [ZMOD 8*(m:ℤ)] := by
    rw [← e]
    exact ((Int.mod_modEq _ _).add (Int.mod_modEq _ _)).add (Int.mod_modEq _ _)
  dsimp only at s
  rw [s] at hg
  exact hmod.symm.trans hg.symm


/- For m=2 use the denominator-five rotation from @ChenDanCMU,
LTS note 913968. Compare also Yi Yu, Zenodo 24806380. -/
private lemma pairFive (x y z : ℤ)
    (h : let s := (x^2+y^2+z^2)%5
         s=0 ∨ s=1 ∨ s=4) :
    5 ∣ x-2*y ∨ 5 ∣ y-2*x ∨ 5 ∣ x-2*z ∨ 5 ∣ z-2*x ∨ 5 ∣ y-2*z ∨ 5 ∣ z-2*y := by
  have test : ∀ a b c : Fin 5,
      let X := (a.val:ℤ)
      let Y := (b.val:ℤ)
      let Z := (c.val:ℤ)
      let s := (X^2+Y^2+Z^2)%5
      (s=0 ∨ s=1 ∨ s=4) → 5 ∣ X-2*Y ∨ 5 ∣ Y-2*X ∨
        5 ∣ X-2*Z ∨ 5 ∣ Z-2*X ∨ 5 ∣ Y-2*Z ∨ 5 ∣ Z-2*Y := by decide +kernel
  let f := fun a : ℤ => (⟨(a%5).toNat,by omega⟩ : Fin 5)
  have e (a : ℤ) : ((f a).val:ℤ) ≡ a [ZMOD 5] := by
    change ((a%5).toNat:ℤ) ≡ a [ZMOD 5]
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.mod_modEq _ _
  have d (a b : ℤ) (hd : 5 ∣ ((f a).val:ℤ)-2*((f b).val:ℤ)) : 5 ∣ a-2*b :=
    Int.modEq_zero_iff_dvd.mp (((e a).sub ((e b).mul_left 2)).symm.trans hd.modEq_zero_int)
  have g := (((e x).pow 2).add ((e y).pow 2)).add ((e z).pow 2)
  have hr := test (f x) (f y) (f z) (by
    unfold Int.ModEq at g
    rw [g]
    exact h)
  rcases hr with h|h|h|h|h|h
  · exact Or.inl (d x y h)
  · exact Or.inr (Or.inl (d y x h))
  · exact Or.inr (Or.inr (Or.inl (d x z h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (d z x h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (d y z h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (d z y h)))))

set_option maxHeartbeats 1500000 in
private lemma two (gauss : ∀ t : ℕ, ∃ a b c : ℕ, t = triangular a + triangular b + triangular c)
    (n : ℕ) : ∃ x y z : ℕ, n = triangular x/2 + triangular y/2 + triangular z/2 := by
  obtain ⟨r,hr,h5⟩ : ∃ r : ℕ, (r=1 ∨ r=2) ∧
      (let s := (8*(2*(n:ℤ)+r)+3)%5
       s=0 ∨ s=1 ∨ s=4) := by
    rcases (show n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 by omega) with h|h|h|h|h
    · exact ⟨1,by omega,by dsimp only; omega⟩
    · exact ⟨2,by omega,by dsimp only; omega⟩
    · exact ⟨2,by omega,by dsimp only; omega⟩
    · exact ⟨1,by omega,by dsimp only; omega⟩
    · exact ⟨1,by omega,by dsimp only; omega⟩
  apply useShell gauss 2 n r (by decide)
  intro N h8 hmod hex avoid
  have sq (x : ℤ) (h : x%2=1) : x^2%8=1 := by
    rcases (show x%4=1 ∨ x%4=3 by omega) with g|g
    · exact sqCong (m:=1) (show x ≡ 1 [ZMOD 4*1] from g)
    exact sqCong (m:=1) (show x ≡ 3 [ZMOD 4*1] from g)
  have same (x y z : ℤ) (h : x^2+y^2+z^2=N) : x^2%16=z^2%16 := by
    have a := avoid x y z h
    obtain ⟨u,v,w⟩ := oddCoords x y z (h.symm ▸ h8)
    have := sq x u
    have := sq y v
    have := sq z w
    change x^2%16+y^2%16+z^2%16 ≠ 8*(r:ℤ)+3 at a
    have e : N%16 = (8*(r:ℤ)+3)%16 := hmod
    omega
  have rot (x y z : ℤ) (h : x^2+y^2+z^2=N) (hd : 5 ∣ x-2*y) : False := by
    obtain ⟨t,ht⟩ := hd
    let u := 3*t+2*y
    let v := 4*t+y
    have e : u^2+v^2+z^2=N := by
      rw [← h,show x=5*t+2*y by omega]
      dsimp [u,v]; ring
    have h1 := same x y z h
    have h2 := same u v z e
    obtain ⟨hx,hy,_⟩ := oddCoords x y z (h.symm ▸ h8)
    have hh : (x*y)%2=1 :=
      (show x ≡ 1 [ZMOD 2] from hx).mul (show y ≡ 1 [ZMOD 2] from hy)
    have eq : 25*u^2=9*x^2+24*(x*y)+16*y^2 := by
      rw [show x=5*t+2*y by omega]; dsimp [u]; ring
    omega
  obtain ⟨x,y,z,h⟩ := hex
  rcases pairFive x y z (by rw [h]; exact h5) with d|d|d|d|d|d
  · exact rot x y z h d
  · exact rot y x z (by linarith) d
  · exact rot x z y (by linarith) d
  · exact rot z x y (by linarith) d
  · exact rot y z x (by linarith) d
  · exact rot z y x (by linarith) d

open Nat

/- Refine the interval argument by going as far as the first carry.
For u=m*(b+1), the next j positions have spacing b+1 until the
residue at u plus T(j) reaches m. Compare Yi Yu, Zenodo 24803731. -/
private lemma longPeel (m b : ℕ) (hm : 0 < m) {n : ℕ}
    (hn : let u := m*(b+1)
          let t := (Nat.sqrt (8*(m-1-triangular u%m)+1)-1)/2
          n ≤ triangular (u+t)/m + b) :
    ∃ x r : ℕ, r ≤ b ∧ n = triangular x/m + r := by
  let u := m*(b+1)
  let B := m-1-triangular u%m
  let t := (Nat.sqrt (8*B+1)-1)/2
  have bound : triangular t ≤ B := by
    have h : 1 ≤ Nat.sqrt (8*B+1) := Nat.le_sqrt.mpr (by omega)
    have ht : 2*t+1 ≤ Nat.sqrt (8*B+1) := by dsimp [t]; omega
    have le := (Nat.mul_self_le_mul_self ht).trans (Nat.sqrt_le (8*B+1))
    nlinarith only [le,RoundedTriangular.twiceTri t]
  have arithmetic (j : ℕ) (hj : j ≤ t) :
      triangular (u+j)/m = triangular u/m+(b+1)*j := by
    have hle : triangular j ≤ triangular t := by
      nlinarith only [RoundedTriangular.twiceTri t,RoundedTriangular.twiceTri j,Nat.mul_le_mul hj (Nat.succ_le_succ hj)]
    have hsmall : triangular u%m + triangular j < m := by
      have := Nat.mod_lt (triangular u) hm
      dsimp [B] at bound
      omega
    have eq : triangular (u+j) =
        (triangular u%m + triangular j) + m*(triangular u/m+(b+1)*j) := by
      have e : triangular (u+j) = triangular u + triangular j + u*j := by
        nlinarith only [RoundedTriangular.twiceTri (u+j),RoundedTriangular.twiceTri u,RoundedTriangular.twiceTri j]
      rw [e,Nat.mul_add m,← Nat.mul_assoc m (b+1) j]
      change triangular u + triangular j + u*j =
        triangular u%m + triangular j + (m*(triangular u/m) + u*j)
      have := Nat.mod_add_div (triangular u) m
      omega
    rw [eq,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hsmall,zero_add]
  change n ≤ triangular (u+t)/m + b at hn
  by_cases h : n ≤ triangular u/m
  · exact RoundedTriangular.peel m b hm h
  let j := (n-triangular u/m)/(b+1)
  have hj : j ≤ t := by
    rw [arithmetic t le_rfl] at hn
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b+1)).mpr
    rw [Nat.succ_mul, Nat.mul_comm t]
    omega
  have e : (n-triangular u/m)%(b+1)+(b+1)*j = n-triangular u/m :=
    Nat.mod_add_div _ _
  refine ⟨u+j,(n-triangular u/m)%(b+1),Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)),?_⟩
  rw [arithmetic j hj]
  omega

private lemma threeSteps (m n : ℕ) (hm : 0 < m)
    (hn : let g := fun b : ℕ =>
            let u := m*(b+1)
            let t := (Nat.sqrt (8*(m-1-triangular u%m)+1)-1)/2
            triangular (u+t)/m + b
          n ≤ g (g (g 0))) :
    ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m := by
  let g := fun b : ℕ =>
    let u := m*(b+1)
    let t := (Nat.sqrt (8*(m-1-triangular u%m)+1)-1)/2
    triangular (u+t)/m+b
  obtain ⟨z,r₂,h₂,rz⟩ := longPeel m (g (g 0)) hm hn
  obtain ⟨y,r₁,h₁,ry⟩ := longPeel m (g 0) hm h₂
  obtain ⟨x,r₀,h₀,rx⟩ := longPeel m 0 hm h₁
  exact ⟨x,y,z,by omega⟩


/- For each modulus, the three offsets correspond to n = 0, 1, 2
modulo 3, respectively. -/
set_option maxHeartbeats 2000000 in
private lemma reflectedBases (gauss : ∀ t : ℕ, ∃ a b c : ℕ, t = triangular a + triangular b + triangular c)
    (m n : ℕ) (hm : m=4 ∨ m=8 ∨ m=17 ∨ m=19 ∨ m=31 ∨ m=35 ∨ m=55) :
    ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m := by
  have h : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases h with h|h|h
  · exact fromShell gauss 4 n 4 16 11 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate4_4
  · exact fromShell gauss 4 n 6 16 11 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate4_6
  · exact fromShell gauss 4 n 5 16 11 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate4_5
  · exact fromShell gauss 8 n 10 32 11 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate8_10
  · exact fromShell gauss 8 n 14 32 11 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate8_14
  · exact fromShell gauss 8 n 9 32 11 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate8_9
  · exact fromShell gauss 17 n 16 17 6 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate17_16
  · exact fromShell gauss 17 n 17 17 6 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate17_17
  · exact fromShell gauss 17 n 12 17 6 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate17_12
  · exact fromShell gauss 19 n 19 19 13 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate19_19
  · exact fromShell gauss 19 n 21 19 13 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate19_21
  · exact fromShell gauss 19 n 20 19 13 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate19_20
  · exact fromShell gauss 31 n 31 31 21 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate31_31
  · exact fromShell gauss 31 n 33 31 21 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate31_33
  · exact fromShell gauss 31 n 32 31 21 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate31_32
  · exact fromShell gauss 35 n 31 35 12 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate35_31
  · exact fromShell gauss 35 n 62 35 12 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate35_62
  · exact fromShell gauss 35 n 33 35 12 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate35_33
  · exact fromShell gauss 55 n 55 55 37 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate55_55
  · exact fromShell gauss 55 n 57 55 37 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate55_57
  · exact fromShell gauss 55 n 53 55 37 (by decide) (by decide) (by norm_num; omega)
      (by decide) (by decide) (by decide) (by decide +kernel) @certificate55_53

end TriShell

namespace OMA.R_OeisA256544_conjecture_R3
open Nat

private lemma liftTriple (q m n : ℕ) (hq : Odd q)
    (h : ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m) :
    ∃ x y z : ℕ, n = triangular x/(q^2*m) + triangular y/(q^2*m) + triangular z/(q^2*m) := by
  obtain ⟨x,y,z,repr⟩ := h
  obtain ⟨X,hX⟩ := RoundedTriangular.liftOdd q m hq x
  obtain ⟨Y,hY⟩ := RoundedTriangular.liftOdd q m hq y
  obtain ⟨Z,hZ⟩ := RoundedTriangular.liftOdd q m hq z
  exact ⟨X,Y,Z,by rw [hX,hY,hZ,← repr]⟩

/-- Unconditional for all n and all odd square lifts of thirteen bases. -/
theorem oddSquareFamilies (q m n : ℕ) (hq : Odd q)
    (hm : m ∈ ({1,2,3,4,5,8,13,15,17,19,31,35,55} : Finset ℕ)) :
    ∃ x y z : ℕ, n = triangular x/(q^2*m) + triangular y/(q^2*m) + triangular z/(q^2*m) := by
  apply liftTriple q m n hq
  by_cases h : m ∈ ({1,3,5,13,15} : Finset ℕ)
  · exact RoundedTriangular.baseModuli m n h
  by_cases h₂ : m=2
  · subst m; exact TriShell.two RoundedTriangular.gauss n
  apply TriShell.reflectedBases RoundedTriangular.gauss
  simp only [Finset.mem_insert,Finset.mem_singleton] at h hm
  tauto

/-- The remaining moduli on which 3 is invertible. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → Odd p → ¬p^2 ∣ m) →
  ¬3 ∣ m → m ∉ ({1,2,4,5,8,13,17,19,31,35,55} : Finset ℕ) →
  ∀ n : ℕ,
    let g := fun b : ℕ =>
      let u := m*(b+1)
      let t := (Nat.sqrt (8*(m-1-triangular u%m)+1)-1)/2
      triangular (u+t)/m+b
    g (g (g 0)) < n →
      ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m

/-- The remaining moduli with exactly one factor of 3. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → Odd p → ¬p^2 ∣ m) →
  3 ∣ m → m ∉ ({3,15} : Finset ℕ) →
  ∀ n : ℕ,
    let g := fun b : ℕ =>
      let u := m*(b+1)
      let t := (Nat.sqrt (8*(m-1-triangular u%m)+1)-1)/2
      triangular (u+t)/m+b
    g (g (g 0)) < n →
      ∃ x y z : ℕ, n = triangular x/m + triangular y/m + triangular z/m

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OeisA256544.conjecture := by
  intro h₁ h₂ m hm n
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases base : m ∈ ({1,2,3,4,5,8,13,15,17,19,31,35,55} : Finset ℕ)
    · simpa using oddSquareFamilies 1 m n (by decide) base
    let g := fun b : ℕ =>
      let u := m*(b+1)
      let t := (Nat.sqrt (8*(m-1-triangular u%m)+1)-1)/2
      triangular (u+t)/m+b
    by_cases small : n ≤ g (g (g 0))
    · exact TriShell.threeSteps m n hm small
    by_cases core : ∀ p : ℕ, p.Prime → Odd p → ¬p^2 ∣ m
    · simp only [Finset.mem_insert,Finset.mem_singleton] at base
      by_cases h : 3 ∣ m
      · exact h₂ m hm core h (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
          n (lt_of_not_ge small)
      · exact h₁ m hm core h (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
          n (lt_of_not_ge small)
    push Not at core
    obtain ⟨p,hp,ho,d,eq⟩ := core
    have hd : 0 < d := by by_contra! hz; simp [show d=0 by omega] at eq; omega
    have hlt : d < m := by rw [eq]; nlinarith [hp.two_le, Nat.mul_le_mul_right d hp.two_le]
    rw [eq]
    exact liftTriple p d n ho (ih d hlt hd)

end OMA.R_OeisA256544_conjecture_R3

