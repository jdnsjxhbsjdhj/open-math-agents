import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Full Alford-Granville-Pomerance (1994) construction with Harman (2008) level 0.473595 and
Lichtman (2022) smooth shifted primes at exponent 0.2844, reducing the integer core
`Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2` to three published theorems:

* `H1`: van Emde Boas-Kruyswijk (1969) / Meshulam (1990) product-one bound in finite commutative
  groups (combinatorial group theory; provable directly).
* `H2`: Lichtman (arXiv:2211.09641, Theorem 1.1 with a = 1) at exponent 0.2844 > 15 / (32 sqrt e).
* `H3`: Harman (Int. J. Number Theory 4 (2008), 241-248) prime count in progressions dk + 1 with
  k coprime to L, averaged over s-prime divisors d | L at level 0.473595 < 0.4736.

Everything else in the Carmichael construction is formalized inside this file: Korselt sufficiency,
prime-product injectivity, AGP Proposition 1.2 subset decomposition and binomial ratio bounds,
CRT modular extraction, modulus exponent divisibility, smooth-LCM upper bound, exceptional-modulus
removal, double-counting pigeonhole, and the full asymptotic parameter optimization.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2

open Finset Filter Real
open scoped Classical Topology BigOperators

/-- van Emde Boas-Kruyswijk-Meshulam product-one bound in finite commutative groups. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (T : Finset ℕ) (g : ℕ → G),
    (Monoid.exponent G : ℝ) * (1 + Real.log ((Nat.card G : ℝ) / (Monoid.exponent G : ℝ)))
      ≤ (T.card : ℝ) →
    ∃ I ⊆ T, I.Nonempty ∧ ∏ i ∈ I, g i = 1

/-- Lichtman, Theorem 1.1 (a = 1) at exponent 0.2844: smooth shifted primes in (x, 2x]. -/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c * x / Real.log x ^ C ≤
      (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ (0.2844 : ℝ)}.ncard : ℕ) : ℝ)

/-- Harman (2008) prime count for dk + 1 with k coprime to L, averaged over s-prime divisors
d | L avoiding a bounded exceptional set E(b), at level 0.473595 < 0.4736. -/
def H3 : Prop :=
  ∃ (c : ℝ) (Y₀ B₀ K : ℕ), 0 < c ∧ 2 ≤ Y₀ ∧ 2 ≤ B₀ ∧
    ∃ E : ℕ → Finset ℕ, (∀ b, (E b).card ≤ K ∧ ∀ e ∈ E b, 1 < e) ∧
      ∀ (y b s : ℕ) (Q : Finset ℕ),
        Y₀ ≤ y → B₀ ≤ b → 1 ≤ s →
        (∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2 * y) →
        (∀ e ∈ E b, ¬ e ∣ ∏ q ∈ Q, q) →
        (2 * y : ℝ) ≤ Real.log (b : ℝ) ^ (4 : ℕ) →
        ((2 * y : ℝ) ^ s ≤ (b : ℝ) ^ (0.473595 : ℝ)) →
        let D := (Q.powersetCard s).image (fun S => ∏ q ∈ S, q)
        let X := ⌊(b : ℝ) ^ (0.526405 : ℝ)⌋₊
        (b : ℝ) ^ (0.33 : ℝ) ≤ (D.card : ℝ) →
        c * (D.card : ℝ) * (X : ℝ) / Real.log (b : ℝ) ≤
          ∑ d ∈ D,
            (((Finset.Icc 1 X).filter
              (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d * k + 1).Prime)).card : ℝ)

/- Section 1: Korselt sufficiency and prime-product injectivity -/

lemma support_mem {I : Finset ℕ} (prime : ∀ q ∈ I, q.Prime) {p : ℕ}
    (hp : p.Prime) (dvd : p ∣ ∏ q ∈ I, q) : p ∈ I := by
  obtain ⟨q, hq, pq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q => q)).mp dvd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (prime q hq)).mp pq]

lemma products_injective {S T : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime) (ht : ∀ p ∈ T, p.Prime)
    (same : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    exact support_mem ht (hs p hp) (same ▸ Finset.dvd_prod_of_mem (fun q => q) hp)
  · intro hp
    exact support_mem hs (ht p hp) (same.symm ▸ Finset.dvd_prod_of_mem (fun q => q) hp)

lemma product_carmichael {S : Finset ℕ} {M : ℕ} (two : 1 < S.card)
    (prime : ∀ p ∈ S, p.Prime) (divides : ∀ p ∈ S, p - 1 ∣ M)
    (oneMod : (∏ p ∈ S, p) ≡ 1 [MOD M]) : IsCarmichael (∏ p ∈ S, p) := by
  let N := ∏ p ∈ S, p
  have pos : 0 < N := Finset.prod_pos (fun p hp => (prime p hp).pos)
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp two
  have dp : p ∣ N := Finset.dvd_prod_of_mem _ hp
  have dq : q ∣ N := Finset.dvd_prod_of_mem _ hq
  have big : 1 < N := (prime p hp).one_lt.trans_le (Nat.le_of_dvd pos dp)
  have composite : ¬ N.Prime := by
    intro hn
    exact ne (((Nat.prime_dvd_prime_iff_eq (prime p hp) hn).mp dp).trans
      ((Nat.prime_dvd_prime_iff_eq (prime q hq) hn).mp dq).symm)
  have modDvd : M ∣ N - 1 := (Nat.modEq_iff_dvd' (show 1 ≤ N by omega)).mp oneMod.symm
  intro b hb cop
  refine ⟨?_, composite, big⟩
  unfold Nat.ProbablePrime
  apply Finset.prod_primes_dvd _ (fun r hr => (prime r hr).prime)
  intro r hr
  have : Fact r.Prime := ⟨prime r hr⟩
  have dr : r ∣ N := Finset.dvd_prod_of_mem _ hr
  have nz : (b : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact (prime r hr).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dr h)
  obtain ⟨j, hj⟩ := (divides r hr).trans modDvd
  change r ∣ b ^ (N - 1) - 1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hb), Nat.cast_pow,
    hj, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow, Nat.cast_one, sub_self]

/- Section 2: AGP Proposition 1.2 subset counting and CRT extraction -/

lemma decompose_subset {A P : Finset ℕ} {M n t : ℕ} (sub : A ⊆ P)
    (size : A.card = t) (hnt : n ≤ t)
    (extract : ∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD M]) :
    ∃ I D : Finset ℕ, I ⊆ P ∧ t - n ≤ I.card ∧ I.card ≤ t ∧
      (∏ p ∈ I, p) ≡ 1 [MOD M] ∧ D ⊆ P ∧ D.card = n ∧ I ∪ D = A := by
  classical
  let F := A.powerset.filter (fun I => (∏ p ∈ I, p) ≡ 1 [MOD M])
  have empty : ∅ ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset A), ?_⟩
    simpa only [prod_empty] using (show 1 ≡ 1 [MOD M] from rfl)
  obtain ⟨I, hi, hmax⟩ := exists_max_image F card ⟨∅, empty⟩
  obtain ⟨subA, one⟩ := mem_filter.mp hi
  have ia := mem_powerset.mp subA
  have small : (A \ I).card ≤ n := by
    by_contra! large
    obtain ⟨J, hj, hjpos, oneJ⟩ := extract (A \ I) (sdiff_subset.trans sub) large
    have dis : Disjoint I J := disjoint_left.mpr (fun x hx hxj =>
      (mem_sdiff.mp (hj hxj)).2 hx)
    have together : I ∪ J ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset ia (hj.trans sdiff_subset)), ?_⟩
      rw [prod_union dis]
      simpa only [one_mul] using one.mul oneJ
    have bigger := hmax (I ∪ J) together
    rw [card_union_of_disjoint dis] at bigger
    have nonzero := card_pos.mpr hjpos
    omega
  obtain ⟨D, rest, da, dsize⟩ := exists_subsuperset_card_eq
    (show A \ I ⊆ A from sdiff_subset) small (by omega)
  have ilo := card_sdiff_of_subset ia
  have ihi := card_le_card ia
  refine ⟨I, D, ia.trans sub, by omega, by omega, one, da.trans sub, dsize, ?_⟩
  apply Subset.antisymm (union_subset ia da)
  intro a ha
  by_cases h : a ∈ I
  · exact mem_union.mpr (Or.inl h)
  · exact mem_union.mpr (Or.inr (rest (mem_sdiff.mpr ⟨ha, h⟩)))

lemma subset_count (P : Finset ℕ) (M n t : ℕ) (hnt : n ≤ t)
    (extract : ∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD M]) :
    P.card.choose t ≤
      (P.powerset.filter (fun I => t - n ≤ I.card ∧ I.card ≤ t ∧
        (∏ p ∈ I, p) ≡ 1 [MOD M])).card * P.card.choose n := by
  classical
  let G := P.powerset.filter (fun I => t - n ≤ I.card ∧ I.card ≤ t ∧
    (∏ p ∈ I, p) ≡ 1 [MOD M])
  let pairs := G ×ˢ P.powersetCard n
  let join (z : Finset ℕ × Finset ℕ) := z.1 ∪ z.2
  have cover : P.powersetCard t ⊆ pairs.image join := by
    intro A ha
    obtain ⟨sub, size⟩ := mem_powersetCard.mp ha
    obtain ⟨I, D, ip, lo, hi, one, dp, dsize, un⟩ := decompose_subset sub size hnt extract
    refine mem_image.mpr ⟨(I, D), mem_product.mpr ⟨?_, ?_⟩, un⟩
    · exact mem_filter.mpr ⟨mem_powerset.mpr ip, lo, hi, one⟩
    · exact mem_powersetCard.mpr ⟨dp, dsize⟩
  have bound := (card_le_card cover).trans (card_image_le (s := pairs) (f := join))
  simpa only [pairs, card_product, card_powersetCard, G] using bound

lemma extract_mod_mul (h1 : H1) {b k L n : ℕ} (_hL : 0 < L) (hkL : Nat.Coprime k L)
    {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ b ∧ ¬ p ∣ k * L ∧ k ∣ p - 1 ∧ p - 1 ∣ k * L)
    (hdav : (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤ (n + 1 : ℝ)) :
    ∀ S ⊆ P, n < S.card → ∃ I ⊆ S, I.Nonempty ∧ (∏ p ∈ I, p) ≡ 1 [MOD k * L] := by
  classical
  have : NeZero L := ⟨by omega⟩
  intro S hSP hScard
  have hcop : ∀ p ∈ S, Nat.Coprime p L := by
    intro p hp
    obtain ⟨hpp, -, hndvd, -⟩ := hP p (hSP hp)
    exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left k rfl)
      ((Nat.Prime.coprime_iff_not_dvd hpp).2 hndvd)
  let g : ℕ → (ZMod L)ˣ := fun p =>
    if h : Nat.Coprime p L then ZMod.unitOfCoprime p h else 1
  have hcard : (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤ (S.card : ℝ) :=
    hdav.trans (by exact_mod_cast (show n + 1 ≤ S.card by omega))
  obtain ⟨I, hIS, hIne, hprod⟩ := h1 (ZMod L)ˣ S g hcard
  have hnL : (∏ q ∈ I, q) ≡ 1 [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hunit : ((∏ q ∈ I, g q : (ZMod L)ˣ) : ZMod L) = 1 := by rw [hprod]; rfl
    rw [Units.coe_prod] at hunit
    rw [Nat.cast_prod, Nat.cast_one, ← hunit]
    refine Finset.prod_congr rfl fun q hq => ?_
    simp only [g, dif_pos (hcop q (hIS hq)), ZMod.coe_unitOfCoprime]
  have hnk : (∏ q ∈ I, q) ≡ 1 [MOD k] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_one]
    refine Finset.prod_eq_one fun q hq => ?_
    obtain ⟨hqp, -, -, hkq, -⟩ := hP q (hSP (hIS hq))
    have h1q : 1 ≤ q := hqp.one_lt.le
    have hz : ((q - 1 : ℕ) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hkq
    rw [Nat.cast_sub h1q, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  exact ⟨I, hIS, hIne, (Nat.modEq_and_modEq_iff_modEq_mul hkL).1 ⟨hnk, hnL⟩⟩

/- Section 3: Elementary binomial inequalities -/

lemma choose_ge_div_pow {M s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ M) :
    ((M : ℝ) / (s : ℝ)) ^ s ≤ (M.choose s : ℝ) := by
  have hnat : M ^ s ≤ s ^ s * M.choose s := by
    have hfact_pos : 0 < s.factorial := Nat.factorial_pos s
    have hmul : M ^ s * s.factorial ≤ s ^ s * (M.choose s * s.factorial) := by
      rw [mul_comm (M.choose s) s.factorial, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range]
      have hsfact : s.factorial = ∏ j ∈ Finset.range s, (s - j) := by
        rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
      calc M ^ s * s.factorial
          = (∏ _j ∈ Finset.range s, M) * (∏ j ∈ Finset.range s, (s - j)) := by
            rw [Finset.prod_const, Finset.card_range, hsfact]
        _ = ∏ j ∈ Finset.range s, (M * (s - j)) := by rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ j ∈ Finset.range s, (s * (M - j)) := by
            refine Finset.prod_le_prod' fun j hj => ?_
            have hjs : j < s := Finset.mem_range.mp hj
            rw [Nat.mul_sub, Nat.mul_sub, mul_comm M s]
            exact Nat.sub_le_sub_left (Nat.mul_le_mul_right j hsm) (s * M)
        _ = (∏ _j ∈ Finset.range s, s) * (∏ j ∈ Finset.range s, (M - j)) := by
            rw [Finset.prod_mul_distrib]
        _ = s ^ s * (∏ j ∈ Finset.range s, (M - j)) := by
            rw [Finset.prod_const, Finset.card_range]
    have hmul' : M ^ s * s.factorial ≤ (s ^ s * M.choose s) * s.factorial := by
      simpa only [mul_assoc] using hmul
    exact Nat.le_of_mul_le_mul_right hmul' hfact_pos
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_pow, div_le_iff₀ (pow_pos hspos s)]
  have hreal : (M : ℝ) ^ s ≤ (s : ℝ) ^ s * (M.choose s : ℝ) := by exact_mod_cast hnat
  linarith

lemma choose_ratio_lower {M n t : ℕ} (hnt : n ≤ t) (htM : t ≤ M) :
    (M - t) ^ (t - n) * M.choose n ≤ t ^ (t - n) * M.choose t := by
  induction t with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk
      simp
    · have hle : n ≤ k := by omega
      have hkM : k ≤ M := by omega
      have hih := ih hle hkM
      have hstep : M.choose (k + 1) * (k + 1) = M.choose k * (M - k) := by
        have h := Nat.add_one_mul_choose_eq M k
        have h1 : M.choose k * (M - k) = (k + 1) * M.choose (k + 1) := by
          have := Nat.choose_succ_right_eq M k
          linarith
        linarith
      have hexp : k + 1 - n = (k - n) + 1 := by omega
      rw [hexp, pow_succ, pow_succ]
      calc (M - (k + 1)) ^ (k - n) * (M - (k + 1)) * M.choose n
          = (M - (k + 1)) * ((M - (k + 1)) ^ (k - n) * M.choose n) := by ring
        _ ≤ (M - k) * ((M - k) ^ (k - n) * M.choose n) := by
            apply Nat.mul_le_mul (by omega)
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ (M - k) * (k ^ (k - n) * M.choose k) := Nat.mul_le_mul_left _ hih
        _ = k ^ (k - n) * (M.choose k * (M - k)) := by ring
        _ = k ^ (k - n) * (M.choose (k + 1) * (k + 1)) := by rw [hstep]
        _ ≤ (k + 1) ^ (k - n) * (M.choose (k + 1) * (k + 1)) := by
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_left (by omega) _
        _ = (k + 1) ^ (k - n) * (k + 1) * M.choose (k + 1) := by ring

/- Section 4: Modulus exponent, smooth LCM bound, exceptional-modulus removal, pigeonhole -/

lemma exponent_zmod_units_dvd {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {W : ℕ} (hW : ∀ q ∈ Q, (q - 1) ∣ W) :
    Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ ∣ W := by
  set L := ∏ q ∈ Q, q
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hQ q hq).pos
  have : NeZero L := ⟨hLpos.ne'⟩
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u => ?_
  let a : ℕ := (u : ZMod L).val + L
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hpow1 : 1 ≤ a ^ W := Nat.one_le_pow W a ha1
  have ha_cast : (a : ZMod L) = (u : ZMod L) := by
    dsimp [a]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hcop : Nat.Coprime (u : ZMod L).val L := ZMod.val_coe_unit_coprime u
  have hdvd_each : ∀ q ∈ Q, q ∣ a ^ W - 1 := by
    intro q hq
    have hqp : q.Prime := hQ q hq
    have : Fact q.Prime := ⟨hqp⟩
    have hqL : q ∣ L := Finset.dvd_prod_of_mem _ hq
    obtain ⟨m, hm⟩ := hW q hq
    have ha0 : (a : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hqa
      obtain ⟨c₁, hc₁⟩ : q ∣ (u : ZMod L).val + L := hqa
      have ⟨c₂, hc₂⟩ := hqL
      have hval_dvd : q ∣ (u : ZMod L).val := by
        refine ⟨c₁ - c₂, ?_⟩
        rw [Nat.mul_sub]
        omega
      have hg := Nat.dvd_gcd hval_dvd hqL
      rw [hcop.gcd_eq_one] at hg
      exact hqp.not_dvd_one hg
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow1, Nat.cast_pow, hm, pow_mul,
      ZMod.pow_card_sub_one_eq_one ha0, one_pow, Nat.cast_one, sub_self]
  have hL_dvd : L ∣ a ^ W - 1 :=
    Finset.prod_primes_dvd _ (fun q hq => (hQ q hq).prime) hdvd_each
  have hz : ((a ^ W - 1 : ℕ) : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hL_dvd
  rw [Nat.cast_sub hpow1, Nat.cast_pow, ha_cast, Nat.cast_one, sub_eq_zero] at hz
  apply Units.ext
  push_cast
  exact hz

lemma davenport_le_mul_log {L W : ℕ} (hL : 0 < L) (hW : 0 < W)
    (hdvd : Monoid.exponent (ZMod L)ˣ ∣ W) :
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤
      (W : ℝ) * (1 + Real.log (L : ℝ)) := by
  have : NeZero L := ⟨hL.ne'⟩
  set e := Monoid.exponent (ZMod L)ˣ
  set c := Nat.card (ZMod L)ˣ
  have hcard_eq : c = Nat.totient L := by
    simp [c, ZMod.card_units_eq_totient]
  have hc_pos : 0 < c := by
    rw [hcard_eq]
    exact Nat.totient_pos.mpr hL
  have hc_le_L : c ≤ L := by
    rw [hcard_eq]
    exact Nat.totient_le L
  have he_dvd_c : e ∣ c := by
    simpa [c, Nat.card_eq_fintype_card] using Group.exponent_dvd_card (G := (ZMod L)ˣ)
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_c hc_pos
  have he_le_c : e ≤ c := Nat.le_of_dvd hc_pos he_dvd_c
  have he_le_W : e ≤ W := Nat.le_of_dvd hW hdvd
  have h1 : (1 : ℝ) ≤ (c : ℝ) / (e : ℝ) := by
    rw [one_le_div (by exact_mod_cast he_pos)]
    exact_mod_cast he_le_c
  have h2 : (c : ℝ) / (e : ℝ) ≤ (L : ℝ) := by
    calc (c : ℝ) / (e : ℝ) ≤ (c : ℝ) / 1 := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg c) zero_lt_one
          exact_mod_cast he_pos
      _ = (c : ℝ) := div_one _
      _ ≤ (L : ℝ) := by exact_mod_cast hc_le_L
  have hlog_nonneg : 0 ≤ Real.log ((c : ℝ) / (e : ℝ)) := Real.log_nonneg h1
  have hlog_le : Real.log ((c : ℝ) / (e : ℝ)) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) h2
  exact mul_le_mul (by exact_mod_cast he_le_W) (by linarith) (by linarith) (Nat.cast_nonneg W)

lemma exists_smooth_common_multiple (y : ℕ) (hy : 1 ≤ y) :
    ∃ W : ℕ, 0 < W ∧ W ≤ (2 * y) ^ ⌊(y : ℝ) ^ (0.2844 : ℝ)⌋₊ ∧
      ∀ q : ℕ, q.Prime → q ≤ 2 * y →
        (∀ r : ℕ, r.Prime → r ∣ q - 1 → (r : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ)) →
        (q - 1) ∣ W := by
  set B := ⌊(y : ℝ) ^ (0.2844 : ℝ)⌋₊
  set S := (Finset.Icc 1 B).filter Nat.Prime
  refine ⟨∏ r ∈ S, r ^ (Nat.log r (2 * y)), ?_, ?_, ?_⟩
  · refine Finset.prod_pos fun r hr => ?_
    exact pow_pos (Finset.mem_filter.mp hr).2.pos _
  · have h2y : 2 * y ≠ 0 := by omega
    have hcard : S.card ≤ B := by
      calc S.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = B := by rw [Nat.card_Icc]; omega
    calc ∏ r ∈ S, r ^ (Nat.log r (2 * y))
        ≤ ∏ _r ∈ S, (2 * y) := Finset.prod_le_prod' fun r _ => Nat.pow_log_le_self r h2y
      _ = (2 * y) ^ S.card := by simp
      _ ≤ (2 * y) ^ B := Nat.pow_le_pow_right (by omega) hcard
  · intro q hq hq2y hsmooth
    have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
    have hsub : (q - 1).primeFactors ⊆ S := by
      intro r hr
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hrd : r ∣ q - 1 := Nat.dvd_of_mem_primeFactors hr
      have hrle : r ≤ B := Nat.le_floor (hsmooth r hrp hrd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.pos, hrle⟩, hrp⟩
    have hfac_eq : q - 1 = ∏ r ∈ (q - 1).primeFactors, r ^ ((q - 1).factorization r) :=
      (Nat.prod_factorization_pow_eq_self hq1_pos.ne').symm
    rw [hfac_eq]
    have h1 : (∏ r ∈ (q - 1).primeFactors, r ^ ((q - 1).factorization r)) ∣
        (∏ r ∈ (q - 1).primeFactors, r ^ (Nat.log r (2 * y))) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr => ?_
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hpow_dvd : r ^ ((q - 1).factorization r) ∣ q - 1 := Nat.ordProj_dvd (q - 1) r
      have hpow_le : r ^ ((q - 1).factorization r) ≤ 2 * y :=
        (Nat.le_of_dvd hq1_pos hpow_dvd).trans (by omega)
      exact Nat.pow_dvd_pow r (Nat.le_log_of_pow_le hrp.one_lt hpow_le)
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

lemma avoid_exceptional (Q E : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hE : ∀ e ∈ E, 1 < e) :
    ∃ Q' ⊆ Q, Q.card - E.card ≤ Q'.card ∧ ∀ e ∈ E, ¬ e ∣ ∏ q ∈ Q', q := by
  classical
  let bad := E.image Nat.minFac
  refine ⟨Q \ bad, sdiff_subset, ?_, ?_⟩
  · have hbad : bad.card ≤ E.card := Finset.card_image_le
    have hsdiff : Q.card - bad.card ≤ (Q \ bad).card := by
      have := Finset.card_sdiff_add_card_inter Q bad
      have hint : (Q ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
      omega
    omega
  · intro e he hdvd
    have he1 : 1 < e := hE e he
    have hp : e.minFac.Prime := Nat.minFac_prime (by omega)
    have hpe : e.minFac ∣ e := Nat.minFac_dvd e
    have hmem : e.minFac ∈ Q \ bad :=
      support_mem (fun q hq => hQ q (sdiff_subset hq)) hp (hpe.trans hdvd)
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨e, he, rfl⟩)

lemma sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter (fun b => P a b)).card =
    ∑ b ∈ t, (s.filter (fun a => P a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

lemma card_filter_prime_le_not_dvd_add_primeFactors {K : Finset ℕ} {d L : ℕ}
    (hd_pos : 0 < d) (hL_ne : L ≠ 0) :
    (K.filter (fun k => (d * k + 1).Prime)).card ≤
      (K.filter (fun k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card + L.primeFactors.card := by
  classical
  let A := K.filter (fun k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)
  let B := K.filter (fun k => (d * k + 1).Prime ∧ (d * k + 1) ∣ L)
  have hsub : K.filter (fun k => (d * k + 1).Prime) ⊆ A ∪ B := by
    intro k hk
    simp only [A, B, Finset.mem_union, Finset.mem_filter] at hk ⊢
    by_cases h : (d * k + 1) ∣ L
    · exact Or.inr ⟨hk.1, hk.2, h⟩
    · exact Or.inl ⟨hk.1, hk.2, h⟩
  have hAB : (K.filter (fun k => (d * k + 1).Prime)).card ≤ A.card + B.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
  have hB_inj : Set.InjOn (fun k => d * k + 1) (B : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd_pos (Nat.succ.inj heq)
  have hB_img : B.image (fun k => d * k + 1) ⊆ L.primeFactors := by
    rw [Finset.image_subset_iff]
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    exact Nat.mem_primeFactors.mpr ⟨hk'.1, hk'.2, hL_ne⟩
  have hB_le : B.card ≤ L.primeFactors.card := by
    rw [← Finset.card_image_of_injOn hB_inj]
    exact Finset.card_le_card hB_img
  exact le_trans hAB (Nat.add_le_add_left hB_le A.card)

lemma primeFactors_card_prod_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) :
    (∏ q ∈ Q, q).primeFactors.card ≤ Q.card := by
  apply Finset.card_le_card
  intro p hp
  exact support_mem hQ (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma pigeonhole_prime_reservoir {Q D : Finset ℕ} {X bound : ℕ} {S : ℝ}
    (hQ : ∀ q ∈ Q, q.Prime) (hX : 1 ≤ X)
    (hD : ∀ d ∈ D, 0 < d ∧ d ∣ (∏ q ∈ Q, q) ∧ d * X + 1 ≤ bound)
    (hsum : S ≤ ∑ d ∈ D,
      (((Finset.Icc 1 X).filter (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d * k + 1).Prime)).card : ℝ)) :
    ∃ (k : ℕ) (P : Finset ℕ),
      1 ≤ k ∧ k ≤ X ∧ Nat.Coprime k (∏ q ∈ Q, q) ∧
      (S - (D.card : ℝ) * (Q.card : ℝ)) / (X : ℝ) ≤ (P.card : ℝ) ∧
      ∀ p ∈ P, p.Prime ∧ p ≤ bound ∧ ¬ p ∣ k * (∏ q ∈ Q, q) ∧
        k ∣ p - 1 ∧ p - 1 ∣ k * (∏ q ∈ Q, q) := by
  classical
  set L := ∏ q ∈ Q, q
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hQ q hq).pos
  have hLne : L ≠ 0 := hLpos.ne'
  let K : Finset ℕ := (Finset.Icc 1 X).filter (fun k => Nat.Coprime k L)
  have h1K : 1 ∈ K := by simp [K, hX]
  have hKne : K.Nonempty := ⟨1, h1K⟩
  have hK_le : K.card ≤ X := by
    calc K.card ≤ (Finset.Icc 1 X).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = X := by rw [Nat.card_Icc]; omega
  let T : ℕ → Finset ℕ := fun k =>
    (D.filter (fun d => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).image (fun d => d * k + 1)
  have hT_card : ∀ k ∈ K,
      (T k).card = (D.filter (fun d => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card := by
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    apply Finset.card_image_of_injOn
    intro d₁ _ d₂ _ heq
    exact Nat.eq_of_mul_eq_mul_right hkpos (Nat.succ.inj heq)
  have hfilt : ∀ d,
      (Finset.Icc 1 X).filter (fun k => Nat.Coprime k L ∧ (d * k + 1).Prime) =
      K.filter (fun k => (d * k + 1).Prime) := by
    intro d; ext k; simp [K, and_assoc]
  have hpf : L.primeFactors.card ≤ Q.card := primeFactors_card_prod_primes hQ
  have hsum_nat :
      ∑ d ∈ D, (K.filter (fun k => (d * k + 1).Prime)).card ≤
      (∑ k ∈ K, (T k).card) + D.card * Q.card := by
    calc ∑ d ∈ D, (K.filter (fun k => (d * k + 1).Prime)).card
        ≤ ∑ d ∈ D,
            ((K.filter (fun k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card + Q.card) := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact (card_filter_prime_le_not_dvd_add_primeFactors (hD d hd).1 hLne).trans
            (Nat.add_le_add_left hpf _)
      _ = (∑ d ∈ D, (K.filter (fun k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card) +
            D.card * Q.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = (∑ k ∈ K, (D.filter (fun d => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)).card) +
            D.card * Q.card := by
          rw [sum_card_filter_comm D K (fun d k => (d * k + 1).Prime ∧ ¬ (d * k + 1) ∣ L)]
      _ = (∑ k ∈ K, (T k).card) + D.card * Q.card := by
          congr 1
          exact Finset.sum_congr rfl fun k hk => (hT_card k hk).symm
  have hsum_real : S - (D.card : ℝ) * (Q.card : ℝ) ≤ ∑ k ∈ K, ((T k).card : ℝ) := by
    have h1 : S ≤ ∑ d ∈ D, ((K.filter (fun k => (d * k + 1).Prime)).card : ℝ) := by
      simpa [hfilt] using hsum
    have h2 : ∑ d ∈ D, ((K.filter (fun k => (d * k + 1).Prime)).card : ℝ) ≤
        (∑ k ∈ K, ((T k).card : ℝ)) + (D.card : ℝ) * (Q.card : ℝ) := by
      exact_mod_cast hsum_nat
    linarith
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  set Bnd : ℝ := (S - (D.card : ℝ) * (Q.card : ℝ)) / (X : ℝ)
  have hex_k : ∃ k ∈ K, Bnd ≤ ((T k).card : ℝ) := by
    by_cases hBnd : Bnd ≤ 0
    · exact ⟨1, h1K, hBnd.trans (Nat.cast_nonneg _)⟩
    · have hBnd_pos : 0 ≤ Bnd := le_of_not_ge hBnd
      have hK_sum : (K.card : ℝ) * Bnd ≤ ∑ k ∈ K, ((T k).card : ℝ) := by
        calc (K.card : ℝ) * Bnd ≤ (X : ℝ) * Bnd :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le) hBnd_pos
          _ = S - (D.card : ℝ) * (Q.card : ℝ) := by dsimp [Bnd]; field_simp
          _ ≤ ∑ k ∈ K, ((T k).card : ℝ) := hsum_real
      by_contra hno
      push Not at hno
      have hlt : ∑ k ∈ K, ((T k).card : ℝ) < ∑ _k ∈ K, Bnd :=
        Finset.sum_lt_sum_of_nonempty hKne hno
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      exact absurd hK_sum (not_le.mpr hlt)
  obtain ⟨k, hkK, hk_card⟩ := hex_k
  have hkIcc := (Finset.mem_filter.mp hkK).1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
  have hkX : k ≤ X := (Finset.mem_Icc.mp hkIcc).2
  have hkL : Nat.Coprime k L := (Finset.mem_filter.mp hkK).2
  refine ⟨k, T k, hk1, hkX, hkL, hk_card, ?_⟩
  intro p hp
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hdD, hpr, hndvdL⟩ := Finset.mem_filter.mp hd
  obtain ⟨_, hdL, hdbnd⟩ := hD d hdD
  refine ⟨hpr, (Nat.add_le_add_right (Nat.mul_le_mul_left d hkX) 1).trans hdbnd, ?_, ?_, ?_⟩
  · intro hdvd
    rcases hpr.dvd_mul.mp hdvd with hpk | hpL
    · have h1 : d * k + 1 ∣ 1 :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hpk d)).mp (dvd_refl _)
      exact absurd (Nat.le_of_dvd Nat.one_pos h1) (not_le.mpr hpr.one_lt)
    · exact hndvdL hpL
  · exact ⟨d, by rw [Nat.add_sub_cancel, mul_comm]⟩
  · obtain ⟨u, hu⟩ := hdL
    exact ⟨u, by rw [Nat.add_sub_cancel, hu]; ring⟩

/- Section 5: From a quantitative reservoir directly to the Carmichael count up to m -/

lemma carmichael_lower_from_reservoir (h1 : H1) {m k L bound n t : ℕ} {P : Finset ℕ}
    (hL : 0 < L) (hb : 0 < bound) (hkL : Nat.Coprime k L)
    (hnt : n + 2 ≤ t) (_htP : t ≤ P.card) (hcap : bound ^ t ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ bound ∧ ¬ p ∣ k * L ∧ k ∣ p - 1 ∧ p - 1 ∣ k * L)
    (hdav : (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤ (n + 1 : ℝ)) :
    P.card.choose t ≤ ({q : ℕ | IsCarmichael q ∧ q ≤ m}.ncard) * P.card.choose n := by
  classical
  let M := k * L
  have reserve := extract_mod_mul h1 hL hkL hP hdav
  let G := P.powerset.filter (fun I => t - n ≤ I.card ∧ I.card ≤ t ∧
    (∏ p ∈ I, p) ≡ 1 [MOD M])
  let val (I : Finset ℕ) := ∏ p ∈ I, p
  have info {I : Finset ℕ} (hi : I ∈ G) :
      I ⊆ P ∧ t - n ≤ I.card ∧ I.card ≤ t ∧ val I ≡ 1 [MOD M] := by
    obtain ⟨sub, h⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_powerset.mp sub, h⟩
  have inj : Set.InjOn val (↑G : Set (Finset ℕ)) := by
    intro I hi J hj eqn
    exact products_injective (fun p hp => (hP p ((info hi).1 hp)).1)
      (fun p hp => (hP p ((info hj).1 hp)).1) eqn
  have inRange : (↑(G.image val) : Set ℕ) ⊆ {q : ℕ | IsCarmichael q ∧ q ≤ m} := by
    intro q hq
    obtain ⟨I, hi, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨sub, lo, high, one⟩ := info hi
    refine ⟨product_carmichael (by omega) (fun p hp => (hP p (sub hp)).1)
      (fun p hp => (hP p (sub hp)).2.2.2.2) one, ?_⟩
    calc val I ≤ ∏ _p ∈ I, bound := Finset.prod_le_prod' (fun p hp => (hP p (sub hp)).2.1)
      _ = bound ^ I.card := by simp
      _ ≤ bound ^ t := Nat.pow_le_pow_right hb high
      _ ≤ m := hcap
  have fin : {q : ℕ | IsCarmichael q ∧ q ≤ m}.Finite :=
    (Set.finite_Iic m).subset (fun _ hq => hq.2)
  have cardBound : G.card ≤ {q : ℕ | IsCarmichael q ∧ q ≤ m}.ncard := by
    have h := Set.ncard_le_ncard inRange fin
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injOn inj] at h
  have comb : P.card.choose t ≤ G.card * P.card.choose n :=
    subset_count P M n t (by omega) reserve
  exact comb.trans (Nat.mul_le_mul_right _ cardBound)

/- Section 6: Asymptotic helper lemmas -/

lemma eventually_log_le_mul_rpow {ε : ℝ} (hε : 0 < ε) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * x ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound hε
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) r
  rwa [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at hx

lemma eventually_log_rpow_le_mul_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ C ≤ ε * x ^ r := by
  have h := (isLittleO_log_rpow_rpow_atTop C hr).bound hε
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x ^ C := Real.rpow_nonneg (Real.log_nonneg hx1) C
  have hpow : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) r
  rwa [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at hx

lemma eventually_rpow_le_exp_mul {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ s ≤ Real.exp (a * x) := by
  have h := (tendsto_exp_mul_div_rpow_atTop s a ha).eventually_ge_atTop (1 : ℝ)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hpos : 0 < x ^ s := Real.rpow_pos_of_pos hx0 s
  rwa [one_le_div hpos] at hx

/- Section 7: Modular fixed-m assembly lemmas -/

lemma floor_ge_half_of_ge_two {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact (Real.log_le_log (by norm_num) h).trans_eq (Real.log_exp 1)

lemma build_smooth_divisors
    {C1 c1 : ℝ} {K_ex y b s : ℕ} {E : Finset ℕ}
    (_hC1 : 1 ≤ C1) (hc1 : 0 < c1)
    (hy100 : 100 ≤ y) (hb100 : 100 ≤ b)
    (hEcard : E.card ≤ K_ex) (hEgt1 : ∀ e ∈ E, 1 < e)
    (hseq : s = ⌊(0.473595 : ℝ) * Real.log (b : ℝ) / Real.log ((2 * y : ℕ) : ℝ)⌋₊)
    (hlogb_lo : (y : ℝ) ^ (0.284402 : ℝ) - 1 ≤ Real.log (b : ℝ))
    (hlogb_hi : Real.log (b : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ))
    (hya2 : (2000000 : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ))
    (hlog2y_sm : Real.log ((2 * y : ℕ) : ℝ) ≤ 0.0000005 * (y : ℝ) ^ (0.284402 : ℝ))
    (hK_sm : (K_ex : ℝ) ≤ (c1 / 2) * (y : ℝ) / Real.log (y : ℝ) ^ C1)
    (hs_le_Q_bnd : (y : ℝ) ^ (0.284402 : ℝ) ≤ (c1 / 2) * (y : ℝ) / Real.log (y : ℝ) ^ C1)
    (hQ_gap : C1 * Real.log (Real.log (y : ℝ)) + |Real.log (c1 / 2)| + Real.log 2 ≤
      0.000001 * Real.log (y : ℝ))
    (hsmooth : c1 * (y : ℝ) / Real.log (y : ℝ) ^ C1 ≤
      (({p : ℕ | p.Prime ∧ (y : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 2 * (y : ℝ) ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ)}.ncard : ℕ) : ℝ)) :
    ∃ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2 * y ∧
        ∀ r : ℕ, r.Prime → r ∣ q - 1 → (r : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ)) ∧
      Q.card ≤ 2 * y ∧
      (∀ e ∈ E, ¬ e ∣ ∏ q ∈ Q, q) ∧
      1 ≤ s ∧
      ((2 * y : ℕ) : ℝ) ^ s ≤ (b : ℝ) ^ (0.473595 : ℝ) ∧
      0.3389024 * Real.log (b : ℝ) ≤ Real.log ((((Q.powersetCard s).image (fun S => ∏ q ∈ S, q)).card : ℕ) : ℝ) ∧
      (b : ℝ) ^ (0.33 : ℝ) ≤ ((((Q.powersetCard s).image (fun S => ∏ q ∈ S, q)).card : ℕ) : ℝ) := by
  have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlogb_pos : (0 : ℝ) < Real.log (b : ℝ) := by linarith
  have hlog2y_ge1 : (1 : ℝ) ≤ Real.log ((2 * y : ℕ) : ℝ) := by
    have h200 : Real.exp 1 ≤ ((2 * y : ℕ) : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      push_cast; linarith [show (100 : ℝ) ≤ y by exact_mod_cast hy100]
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) h200)
  have hlog2y_pos : (0 : ℝ) < Real.log ((2 * y : ℕ) : ℝ) := by linarith
  let Q₀ : Finset ℕ :=
    (Finset.Icc (y + 1) (2 * y)).filter
      (fun q => q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → (r : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ))
  have hQ₀_set : (Q₀ : Set ℕ) =
      {p : ℕ | p.Prime ∧ (y : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 2 * (y : ℝ) ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ)} := by
    ext p
    simp only [Q₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hsm⟩
      refine ⟨hp, ?_, ?_, hsm⟩
      · exact_mod_cast (show y < p by omega)
      · exact_mod_cast h2
    · rintro ⟨hp, h1, h2, hsm⟩
      have h1' : y < p := by exact_mod_cast h1
      have h2' : p ≤ 2 * y := by exact_mod_cast h2
      exact ⟨⟨by omega, h2'⟩, hp, hsm⟩
  have hQ₀_card : c1 * (y : ℝ) / Real.log (y : ℝ) ^ C1 ≤ (Q₀.card : ℝ) := by
    rw [← Set.ncard_coe_finset, hQ₀_set]
    exact hsmooth
  have hQ₀_prime : ∀ q ∈ Q₀, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  obtain ⟨Q, hQQ₀, hQ_card_nat, hQ_avoid⟩ := avoid_exceptional Q₀ E hQ₀_prime hEgt1
  have hQ_props : ∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2 * y ∧
      ∀ r : ℕ, r.Prime → r ∣ q - 1 → (r : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ) := by
    intro q hq
    have h := Finset.mem_filter.mp (hQQ₀ hq)
    have hIcc := Finset.mem_Icc.mp h.1
    exact ⟨h.2.1, by omega, hIcc.2, h.2.2⟩
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq => (hQ_props q hq).1
  have hQ_card_le_2y : Q.card ≤ 2 * y := by
    have hsub : Q ⊆ Finset.Icc 1 (2 * y) := fun q hq =>
      Finset.mem_Icc.mpr ⟨(hQ_prime q hq).pos, (hQ_props q hq).2.2.1⟩
    calc Q.card ≤ (Finset.Icc 1 (2 * y)).card := Finset.card_le_card hsub
      _ = 2 * y := by rw [Nat.card_Icc]; omega
  have hQ_card_lo : (c1 / 2) * (y : ℝ) / Real.log (y : ℝ) ^ C1 ≤ (Q.card : ℝ) := by
    have hsub : (Q₀.card : ℝ) - (K_ex : ℝ) ≤ (Q.card : ℝ) := by
      have : Q₀.card ≤ Q.card + K_ex := by omega
      have : (Q₀.card : ℝ) ≤ (Q.card : ℝ) + (K_ex : ℝ) := by exact_mod_cast this
      linarith
    have hhalf : (c1 / 2) * (y : ℝ) / Real.log (y : ℝ) ^ C1 =
        c1 * (y : ℝ) / Real.log (y : ℝ) ^ C1 - (c1 / 2) * (y : ℝ) / Real.log (y : ℝ) ^ C1 := by ring
    linarith
  have hs_lo_real : (0.473595 : ℝ) * Real.log (b : ℝ) / Real.log ((2 * y : ℕ) : ℝ) - 1 < (s : ℝ) := by
    rw [hseq]
    have h := Nat.lt_floor_add_one ((0.473595 : ℝ) * Real.log (b : ℝ) / Real.log ((2 * y : ℕ) : ℝ))
    linarith
  have hs_hi_real : (s : ℝ) ≤ (0.473595 : ℝ) * Real.log (b : ℝ) / Real.log ((2 * y : ℕ) : ℝ) := by
    rw [hseq]
    exact Nat.floor_le (by positivity)
  have hs_mul_lo : 0.473594 * Real.log (b : ℝ) ≤ (s : ℝ) * Real.log ((2 * y : ℕ) : ℝ) := by
    have h1 : (0.473595 : ℝ) * Real.log (b : ℝ) - Real.log ((2 * y : ℕ) : ℝ) ≤
        (s : ℝ) * Real.log ((2 * y : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hs_lo_real.le hlog2y_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hlog2y_pos.ne', one_mul] at this
      exact this
    have h2 : Real.log ((2 * y : ℕ) : ℝ) ≤ 0.000001 * Real.log (b : ℝ) := by linarith
    linarith
  have hs_ge1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := by
      have hmul : (1 : ℝ) * Real.log ((2 * y : ℕ) : ℝ) ≤ (s : ℝ) * Real.log ((2 * y : ℕ) : ℝ) := by
        rw [one_mul]; linarith
      exact le_of_mul_le_mul_right hmul hlog2y_pos
    exact_mod_cast this
  have hs_le_ya2 : (s : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ) := by
    calc (s : ℝ) ≤ (0.473595 : ℝ) * Real.log (b : ℝ) / Real.log ((2 * y : ℕ) : ℝ) := hs_hi_real
      _ ≤ (0.473595 : ℝ) * Real.log (b : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hlog2y_ge1
      _ = (0.473595 : ℝ) * Real.log (b : ℝ) := div_one _
      _ ≤ 1 * (y : ℝ) ^ (0.284402 : ℝ) := mul_le_mul (by norm_num) hlogb_hi hlogb_pos.le zero_le_one
      _ = (y : ℝ) ^ (0.284402 : ℝ) := one_mul _
  have hs_le_Q : s ≤ Q.card := by
    have : (s : ℝ) ≤ (Q.card : ℝ) := hs_le_ya2.trans (hs_le_Q_bnd.trans hQ_card_lo)
    exact_mod_cast this
  have h2ys_le : ((2 * y : ℕ) : ℝ) ^ s ≤ (b : ℝ) ^ (0.473595 : ℝ) := by
    have hlog_le : (s : ℝ) * Real.log ((2 * y : ℕ) : ℝ) ≤ (0.473595 : ℝ) * Real.log (b : ℝ) :=
      (le_div_iff₀ hlog2y_pos).mp hs_hi_real
    rw [← Real.log_pow, ← Real.log_rpow hbpos] at hlog_le
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hbpos _)).mp hlog_le
  let D : Finset ℕ := (Q.powersetCard s).image (fun S => ∏ q ∈ S, q)
  have hD_inj : Set.InjOn (fun S => ∏ q ∈ S, q) (Q.powersetCard s : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    exact products_injective
      (fun p hp => hQ_prime p ((Finset.mem_powersetCard.mp hS₁).1 hp))
      (fun p hp => hQ_prime p ((Finset.mem_powersetCard.mp hS₂).1 hp)) heq
  have hD_card : D.card = Q.card.choose s := by
    rw [Finset.card_image_of_injOn hD_inj, Finset.card_powersetCard]
  have hlogD_lo : 0.3389024 * Real.log (b : ℝ) ≤ Real.log (D.card : ℝ) := by
    have hch : ((Q.card : ℝ) / (s : ℝ)) ^ s ≤ (D.card : ℝ) := by
      rw [hD_card]
      exact choose_ge_div_pow hs_ge1 hs_le_Q
    have hspos : (0 : ℝ) < s := by exact_mod_cast hs_ge1
    have hQpos : (0 : ℝ) < Q.card := lt_of_lt_of_le hspos (by exact_mod_cast hs_le_Q)
    have hlog_ch : (s : ℝ) * (Real.log (Q.card : ℝ) - Real.log (s : ℝ)) ≤ Real.log (D.card : ℝ) := by
      have h := Real.log_le_log (pow_pos (div_pos hQpos hspos) _) hch
      rwa [Real.log_pow, Real.log_div hQpos.ne' hspos.ne'] at h
    have hlogQ_lo : Real.log (y : ℝ) - C1 * Real.log (Real.log (y : ℝ)) + Real.log (c1 / 2) ≤
        Real.log (Q.card : ℝ) := by
      have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
      have h := Real.log_le_log (by positivity) hQ_card_lo
      rw [Real.log_div (by positivity) (Real.rpow_pos_of_pos hlogy_pos C1).ne',
        Real.log_mul (by positivity) hypos.ne', Real.log_rpow hlogy_pos] at h
      linarith
    have hlogs_hi : Real.log (s : ℝ) ≤ (0.284402 : ℝ) * Real.log (y : ℝ) := by
      have h := Real.log_le_log hspos hs_le_ya2
      rwa [Real.log_rpow hypos] at h
    have hlog2y_eq : Real.log ((2 * y : ℕ) : ℝ) = Real.log 2 + Real.log (y : ℝ) := by
      push_cast; rw [Real.log_mul (by norm_num) hypos.ne']
    have hdiff : 0.715597 * Real.log ((2 * y : ℕ) : ℝ) ≤
        Real.log (Q.card : ℝ) - Real.log (s : ℝ) := by
      have hneg : -|Real.log (c1 / 2)| ≤ Real.log (c1 / 2) := neg_abs_le _
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    calc 0.3389024 * Real.log (b : ℝ)
        ≤ 0.715597 * (0.473594 * Real.log (b : ℝ)) := by linarith
      _ ≤ 0.715597 * ((s : ℝ) * Real.log ((2 * y : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_mul_lo (by norm_num)
      _ = (s : ℝ) * (0.715597 * Real.log ((2 * y : ℕ) : ℝ)) := by ring
      _ ≤ (s : ℝ) * (Real.log (Q.card : ℝ) - Real.log (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff hspos.le
      _ ≤ Real.log (D.card : ℝ) := hlog_ch
  have hD_ge_b33 : (b : ℝ) ^ (0.33 : ℝ) ≤ (D.card : ℝ) := by
    have hDpos : (0 : ℝ) < D.card := by
      have : 0 < Q.card.choose s := Nat.choose_pos hs_le_Q
      rw [hD_card]; exact_mod_cast this
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hbpos _) hDpos, Real.log_rpow hbpos]
    linarith
  exact ⟨Q, hQ_props, hQ_card_le_2y, hQ_avoid, hs_ge1, h2ys_le, hlogD_lo, hD_ge_b33⟩

lemma reservoir_from_smooth_and_harman
    {C1 c1 c2 : ℝ} {Y₀ B₀ K_ex y b s X : ℕ} {E : Finset ℕ}
    (hC1 : 1 ≤ C1) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hyY0 : Y₀ ≤ y) (hy100 : 100 ≤ y) (hbB0 : B₀ ≤ b) (hb100 : 100 ≤ b)
    (hEcard : E.card ≤ K_ex) (hEgt1 : ∀ e ∈ E, 1 < e)
    (hXeq : X = ⌊(b : ℝ) ^ (0.526405 : ℝ)⌋₊)
    (hseq : s = ⌊(0.473595 : ℝ) * Real.log (b : ℝ) / Real.log ((2 * y : ℕ) : ℝ)⌋₊)
    (hlogb_lo : (y : ℝ) ^ (0.284402 : ℝ) - 1 ≤ Real.log (b : ℝ))
    (hlogb_hi : Real.log (b : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ))
    (hlogb1_hi : Real.log ((b + 1 : ℕ) : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ) + 1)
    (hya2 : (2000000 : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ))
    (hlog2y_sm : Real.log ((2 * y : ℕ) : ℝ) ≤ 0.0000005 * (y : ℝ) ^ (0.284402 : ℝ))
    (hK_sm : (K_ex : ℝ) ≤ (c1 / 2) * (y : ℝ) / Real.log (y : ℝ) ^ C1)
    (hs_le_Q_bnd : (y : ℝ) ^ (0.284402 : ℝ) ≤ (c1 / 2) * (y : ℝ) / Real.log (y : ℝ) ^ C1)
    (h2y_lb4 : (2 * y : ℝ) ≤ ((y : ℝ) ^ (0.284402 : ℝ) / 2) ^ (4 : ℕ))
    (hQ_gap : C1 * Real.log (Real.log (y : ℝ)) + |Real.log (c1 / 2)| + Real.log 2 ≤
      0.000001 * Real.log (y : ℝ))
    (hpig_err : (2 * y : ℝ) * Real.log (b : ℝ) ≤ (c2 / 4) * (b : ℝ) ^ (0.526405 : ℝ))
    (hP_err : |Real.log (c2 / 2)| + Real.log (Real.log (b : ℝ)) ≤ 0.0000004 * Real.log (b : ℝ))
    (hsmooth : c1 * (y : ℝ) / Real.log (y : ℝ) ^ C1 ≤
      (({p : ℕ | p.Prime ∧ (y : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 2 * (y : ℝ) ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ)}.ncard : ℕ) : ℝ))
    (hharman : ∀ (Q : Finset ℕ),
      Y₀ ≤ y → B₀ ≤ b → 1 ≤ s →
      (∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2 * y) →
      (∀ e ∈ E, ¬ e ∣ ∏ q ∈ Q, q) →
      (2 * y : ℝ) ≤ Real.log (b : ℝ) ^ (4 : ℕ) →
      ((2 * y : ℝ) ^ s ≤ (b : ℝ) ^ (0.473595 : ℝ)) →
      let D := (Q.powersetCard s).image (fun S => ∏ q ∈ S, q)
      let X' := ⌊(b : ℝ) ^ (0.526405 : ℝ)⌋₊
      (b : ℝ) ^ (0.33 : ℝ) ≤ (D.card : ℝ) →
      c2 * (D.card : ℝ) * (X' : ℝ) / Real.log (b : ℝ) ≤
        ∑ d ∈ D,
          (((Finset.Icc 1 X').filter
            (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d * k + 1).Prime)).card : ℝ)) :
    ∃ (k : ℕ) (Q P : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2 * y ∧
        ∀ r : ℕ, r.Prime → r ∣ q - 1 → (r : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ)) ∧
      Q.card ≤ 2 * y ∧
      Nat.Coprime k (∏ q ∈ Q, q) ∧
      0 < P.card ∧
      0.3389015 * Real.log ((b + 1 : ℕ) : ℝ) ≤ Real.log (P.card : ℝ) ∧
      ∀ p ∈ P, p.Prime ∧ p ≤ b + 1 ∧ ¬ p ∣ k * (∏ q ∈ Q, q) ∧
        k ∣ p - 1 ∧ p - 1 ∣ k * (∏ q ∈ Q, q) := by
  obtain ⟨Q, hQ_props, hQ_card_le_2y, hQ_avoid, hs_ge1, h2ys_le, hlogD_lo, hD_ge_b33⟩ :=
    build_smooth_divisors hC1 hc1 hy100 hb100 hEcard hEgt1 hseq hlogb_lo hlogb_hi
      hya2 hlog2y_sm hK_sm hs_le_Q_bnd hQ_gap hsmooth
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlogb_pos : (0 : ℝ) < Real.log (b : ℝ) := by linarith
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq => (hQ_props q hq).1
  set D : Finset ℕ := (Q.powersetCard s).image (fun S => ∏ q ∈ S, q)
  have h2y_le_lb4 : (2 * y : ℝ) ≤ Real.log (b : ℝ) ^ (4 : ℕ) := by
    have hhalf : (y : ℝ) ^ (0.284402 : ℝ) / 2 ≤ Real.log (b : ℝ) := by linarith
    exact h2y_lb4.trans (pow_le_pow_left₀ (by positivity) hhalf 4)
  have hharman_m := hharman Q hyY0 hbB0 hs_ge1
    (fun q hq => ⟨(hQ_props q hq).1, (hQ_props q hq).2.1, (hQ_props q hq).2.2.1⟩)
    hQ_avoid h2y_le_lb4 (by simpa [Nat.cast_mul, Nat.cast_ofNat] using h2ys_le) hD_ge_b33
  have hbpow2 : (2 : ℝ) ≤ (b : ℝ) ^ (0.526405 : ℝ) := by
    have h100 : (2 : ℝ) ≤ (100 : ℝ) ^ (0.526405 : ℝ) := by
      calc (2 : ℝ) ≤ 10 := by norm_num
        _ = (100 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow]
            symm
            rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
            norm_num
        _ ≤ (100 : ℝ) ^ (0.526405 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h100.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hb100) (by norm_num))
  have hX_lo : (b : ℝ) ^ (0.526405 : ℝ) / 2 ≤ (X : ℝ) := by
    rw [hXeq]
    exact floor_ge_half_of_ge_two hbpow2
  have hX_ge1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  have hX_hi : (X : ℝ) ≤ (b : ℝ) ^ (0.526405 : ℝ) := by
    rw [hXeq]
    exact Nat.floor_le (Real.rpow_nonneg hbpos.le _)
  have hD_props : ∀ d ∈ D, 0 < d ∧ d ∣ (∏ q ∈ Q, q) ∧ d * X + 1 ≤ b + 1 := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hSQ, hScard⟩ := Finset.mem_powersetCard.mp hS
    refine ⟨Finset.prod_pos fun q hq => (hQ_prime q (hSQ hq)).pos,
      Finset.prod_dvd_prod_of_subset _ _ _ hSQ, ?_⟩
    have hd_le : (∏ q ∈ S, q) ≤ (2 * y) ^ s := by
      calc ∏ q ∈ S, q ≤ ∏ _q ∈ S, (2 * y) := Finset.prod_le_prod' fun q hq => (hQ_props q (hSQ hq)).2.2.1
        _ = (2 * y) ^ S.card := by simp
        _ = (2 * y) ^ s := by rw [hScard]
    have hd_real : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ (b : ℝ) ^ (0.473595 : ℝ) :=
      (by exact_mod_cast hd_le : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ ((2 * y : ℕ) : ℝ) ^ s).trans h2ys_le
    have hmul_real : (((∏ q ∈ S, q) * X : ℕ) : ℝ) ≤ (b : ℝ) := by
      rw [Nat.cast_mul]
      calc ((∏ q ∈ S, q : ℕ) : ℝ) * (X : ℝ)
          ≤ (b : ℝ) ^ (0.473595 : ℝ) * (b : ℝ) ^ (0.526405 : ℝ) :=
            mul_le_mul hd_real hX_hi (Nat.cast_nonneg _) (Real.rpow_nonneg hbpos.le _)
        _ = (b : ℝ) ^ ((0.473595 : ℝ) + (0.526405 : ℝ)) := (Real.rpow_add hbpos _ _).symm
        _ = (b : ℝ) := by norm_num
    have hmul_nat : (∏ q ∈ S, q) * X ≤ b := by exact_mod_cast hmul_real
    omega
  have hharman_X : c2 * (D.card : ℝ) * (X : ℝ) / Real.log (b : ℝ) ≤
      ∑ d ∈ D, (((Finset.Icc 1 X).filter
        (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d * k + 1).Prime)).card : ℝ) := by
    simpa only [← hXeq] using hharman_m
  obtain ⟨k, P, _, _, hkL, hP_card_raw, hP_props⟩ :=
    pigeonhole_prime_reservoir hQ_prime hX_ge1 hD_props hharman_X
  have hP_card_lo : (c2 / 2) * (D.card : ℝ) / Real.log (b : ℝ) ≤ (P.card : ℝ) := by
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX_ge1
    have hQ_over_X : (Q.card : ℝ) / (X : ℝ) ≤ (c2 / 2) / Real.log (b : ℝ) := by
      rw [div_le_div_iff₀ hXpos hlogb_pos]
      have hQle : (Q.card : ℝ) ≤ (2 * y : ℝ) := by exact_mod_cast hQ_card_le_2y
      calc (Q.card : ℝ) * Real.log (b : ℝ)
          ≤ (2 * y : ℝ) * Real.log (b : ℝ) := mul_le_mul_of_nonneg_right hQle hlogb_pos.le
        _ ≤ (c2 / 4) * (b : ℝ) ^ (0.526405 : ℝ) := hpig_err
        _ = (c2 / 2) * ((b : ℝ) ^ (0.526405 : ℝ) / 2) := by ring
        _ ≤ (c2 / 2) * (X : ℝ) := mul_le_mul_of_nonneg_left hX_lo (by positivity)
    have hrew : (c2 * (D.card : ℝ) * (X : ℝ) / Real.log (b : ℝ) - (D.card : ℝ) * (Q.card : ℝ)) / (X : ℝ) =
        c2 * (D.card : ℝ) / Real.log (b : ℝ) - (D.card : ℝ) * ((Q.card : ℝ) / (X : ℝ)) := by
      field_simp
    have hmulD : (D.card : ℝ) * ((Q.card : ℝ) / (X : ℝ)) ≤
        (c2 / 2) * (D.card : ℝ) / Real.log (b : ℝ) := by
      calc (D.card : ℝ) * ((Q.card : ℝ) / (X : ℝ))
          ≤ (D.card : ℝ) * ((c2 / 2) / Real.log (b : ℝ)) :=
            mul_le_mul_of_nonneg_left hQ_over_X (Nat.cast_nonneg _)
        _ = (c2 / 2) * (D.card : ℝ) / Real.log (b : ℝ) := by ring
    have hhalf : c2 * (D.card : ℝ) / Real.log (b : ℝ) - (c2 / 2) * (D.card : ℝ) / Real.log (b : ℝ) =
        (c2 / 2) * (D.card : ℝ) / Real.log (b : ℝ) := by ring
    linarith
  have hDpos : (0 : ℝ) < D.card := lt_of_lt_of_le (Real.rpow_pos_of_pos hbpos _) hD_ge_b33
  have hPpos : (0 : ℝ) < P.card := lt_of_lt_of_le (by positivity) hP_card_lo
  have hlogP_lo : 0.3389015 * Real.log ((b + 1 : ℕ) : ℝ) ≤ Real.log (P.card : ℝ) := by
    have hlog_step : Real.log (D.card : ℝ) + Real.log (c2 / 2) - Real.log (Real.log (b : ℝ)) ≤
        Real.log (P.card : ℝ) := by
      have h := Real.log_le_log (by positivity) hP_card_lo
      rw [Real.log_div (by positivity) hlogb_pos.ne',
        Real.log_mul (by positivity) hDpos.ne'] at h
      linarith
    have hneg : -|Real.log (c2 / 2)| ≤ Real.log (c2 / 2) := neg_abs_le _
    have hlogP_b : 0.338902 * Real.log (b : ℝ) ≤ Real.log (P.card : ℝ) := by linarith
    have hbb1 : 0.3389015 * Real.log ((b + 1 : ℕ) : ℝ) ≤ 0.338902 * Real.log (b : ℝ) := by linarith
    exact hbb1.trans hlogP_b
  exact ⟨k, Q, P, hQ_props, hQ_card_le_2y, hkL, by exact_mod_cast hPpos, hlogP_lo, hP_props⟩

lemma davenport_and_t_bounds {m y b t : ℕ} {Q P : Finset ℕ}
    (hm100 : 100 ≤ m) (hy100 : 100 ≤ y)
    (hteq : t = ⌊Real.log (m : ℝ) / Real.log ((b + 1 : ℕ) : ℝ)⌋₊)
    (hQ_props : ∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2 * y ∧
      ∀ r : ℕ, r.Prime → r ∣ q - 1 → (r : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ))
    (hQ_card_le_2y : Q.card ≤ 2 * y)
    (hPpos_nat : 0 < P.card)
    (hlogP_lo : 0.3389015 * Real.log ((b + 1 : ℕ) : ℝ) ≤ Real.log (P.card : ℝ))
    (hlogb1_lo : (y : ℝ) ^ (0.284402 : ℝ) ≤ Real.log ((b + 1 : ℕ) : ℝ))
    (hlogb1_hi : Real.log ((b + 1 : ℕ) : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ) + 1)
    (hlogm_lo : Real.exp ((y : ℝ) ^ (0.284401 : ℝ)) ≤ Real.log (m : ℝ))
    (hlogm_hi : Real.log (m : ℝ) ≤ Real.exp (((y : ℝ) + 1) ^ (0.284401 : ℝ)))
    (hya1 : (100000 : ℝ) ≤ (y : ℝ) ^ (0.284401 : ℝ))
    (hya2 : (2000000 : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ))
    (hlogn_sm : Real.log 2 + ((y : ℝ) ^ (0.2844 : ℝ) + 2) * Real.log ((2 * y : ℕ) : ℝ) ≤
      0.5 * (y : ℝ) ^ (0.284401 : ℝ))
    (ht_lo1 : 2 * ((y : ℝ) ^ (0.284402 : ℝ) + 1) ≤ Real.exp (0.25 * (y : ℝ) ^ (0.284401 : ℝ)))
    (ht_lo2 : (2000000 : ℝ) ≤ Real.exp (0.25 * (y : ℝ) ^ (0.284401 : ℝ)))
    (hlog2t_sm : Real.log 2 + ((y : ℝ) + 1) ^ (0.284401 : ℝ) ≤ 0.0000005 * (y : ℝ) ^ (0.284402 : ℝ)) :
    ∃ n : ℕ,
      (Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ : ℝ) *
        (1 + Real.log ((Nat.card (ZMod (∏ q ∈ Q, q))ˣ : ℝ) / (Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ : ℝ))) ≤
          (n + 1 : ℝ) ∧
      n + 2 ≤ t ∧
      2 * t ≤ P.card ∧
      (b + 1) ^ t ≤ m ∧
      (2000000 : ℝ) ≤ (t : ℝ) ∧
      2000000 * (n : ℝ) ≤ (t : ℝ) ∧
      Real.log (2 * (t : ℝ)) ≤ 0.0000005 * Real.log ((b + 1 : ℕ) : ℝ) ∧
      Real.log (m : ℝ) / Real.log ((b + 1 : ℕ) : ℝ) - 1 < (t : ℝ) := by
  have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hPpos_nat
  have hlogb1_pos : (0 : ℝ) < Real.log ((b + 1 : ℕ) : ℝ) := by linarith
  have hlogm_pos : (0 : ℝ) < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq => (hQ_props q hq).1
  let L : ℕ := ∏ q ∈ Q, q
  have hLpos : 0 < L := Finset.prod_pos fun q hq => (hQ_prime q hq).pos
  obtain ⟨W, hWpos, hW_nat_le, hW_all⟩ := exists_smooth_common_multiple y (by omega)
  have hW_dvd : ∀ q ∈ Q, (q - 1) ∣ W := fun q hq =>
    hW_all q (hQ_props q hq).1 (hQ_props q hq).2.2.1 (hQ_props q hq).2.2.2
  have hexp_dvd : Monoid.exponent (ZMod L)ˣ ∣ W := exponent_zmod_units_dvd hQ_prime hW_dvd
  let n : ℕ := ⌈(W : ℝ) * (1 + Real.log (L : ℝ))⌉₊
  have hdav : (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤ (n + 1 : ℝ) := by
    calc (Monoid.exponent (ZMod L)ˣ : ℝ) *
          (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)))
        ≤ (W : ℝ) * (1 + Real.log (L : ℝ)) := davenport_le_mul_log hLpos hWpos hexp_dvd
      _ ≤ (n : ℝ) := Nat.le_ceil _
      _ ≤ (n + 1 : ℝ) := by linarith
  have hn_hi : (n : ℝ) ≤ Real.exp (0.5 * (y : ℝ) ^ (0.284401 : ℝ)) := by
    have hL_le : L ≤ (2 * y) ^ (2 * y) := by
      calc L = ∏ q ∈ Q, q := rfl
        _ ≤ ∏ _q ∈ Q, (2 * y) := Finset.prod_le_prod' fun q hq => (hQ_props q hq).2.2.1
        _ = (2 * y) ^ Q.card := by simp
        _ ≤ (2 * y) ^ (2 * y) := Nat.pow_le_pow_right (by omega) hQ_card_le_2y
    have hlogL_le : Real.log (L : ℝ) ≤ (2 * y : ℝ) * Real.log ((2 * y : ℕ) : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast hLpos)
        (by exact_mod_cast hL_le : (L : ℝ) ≤ ((2 * y : ℕ) : ℝ) ^ (2 * y))
      simpa [Real.log_pow] using h
    have h1logL : 1 + Real.log (L : ℝ) ≤ ((2 * y : ℕ) : ℝ) ^ (2 : ℕ) := by
      have h2y_ge : (200 : ℝ) ≤ ((2 * y : ℕ) : ℝ) := by exact_mod_cast (by omega : 200 ≤ 2 * y)
      have hlt : Real.log ((2 * y : ℕ) : ℝ) ≤ ((2 * y : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hcast : ((2 * y : ℕ) : ℝ) = (2 * y : ℝ) := by push_cast; rfl
      rw [sq]; nlinarith
    have hW_le : (W : ℝ) ≤ ((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ)) := by
      calc (W : ℝ) ≤ ((2 * y : ℕ) : ℝ) ^ (⌊(y : ℝ) ^ (0.2844 : ℝ)⌋₊ : ℕ) := by exact_mod_cast hW_nat_le
        _ = ((2 * y : ℕ) : ℝ) ^ ((⌊(y : ℝ) ^ (0.2844 : ℝ)⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * y))
              (Nat.floor_le (Real.rpow_nonneg hypos.le _))
    have h2y_pos : (0 : ℝ) < ((2 * y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * y)
    have h1L_nn : 0 ≤ 1 + Real.log (L : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast hLpos)
      linarith
    have hn_le_2 : (n : ℝ) ≤ 2 * (((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ) + 2)) := by
      have hceil : (n : ℝ) < (W : ℝ) * (1 + Real.log (L : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg W) h1L_nn)
      have hprod_le : (W : ℝ) * (1 + Real.log (L : ℝ)) ≤
          ((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ) + 2) := by
        calc (W : ℝ) * (1 + Real.log (L : ℝ))
            ≤ ((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ)) * ((2 * y : ℕ) : ℝ) ^ (2 : ℕ) :=
              mul_le_mul hW_le h1logL h1L_nn (by positivity)
          _ = ((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ)) * ((2 * y : ℕ) : ℝ) ^ (2 : ℝ) := by
              rw [← Real.rpow_natCast ((2 * y : ℕ) : ℝ) 2]; norm_num
          _ = ((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ) + 2) :=
              (Real.rpow_add h2y_pos _ _).symm
      have hge1 : (1 : ℝ) ≤ ((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ) + 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * y)) (by positivity)
      linarith
    calc (n : ℝ) ≤ 2 * (((2 * y : ℕ) : ℝ) ^ ((y : ℝ) ^ (0.2844 : ℝ) + 2)) := hn_le_2
      _ = Real.exp (Real.log 2 + ((y : ℝ) ^ (0.2844 : ℝ) + 2) * Real.log ((2 * y : ℕ) : ℝ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm ((y : ℝ) ^ (0.2844 : ℝ) + 2),
            ← Real.rpow_def_of_pos h2y_pos]
      _ ≤ Real.exp (0.5 * (y : ℝ) ^ (0.284401 : ℝ)) := Real.exp_le_exp.mpr hlogn_sm
  have ht_hi_div : (t : ℝ) ≤ Real.log (m : ℝ) / Real.log ((b + 1 : ℕ) : ℝ) := by
    rw [hteq]; exact Nat.floor_le (by positivity)
  have ht_lo_div : Real.log (m : ℝ) / Real.log ((b + 1 : ℕ) : ℝ) - 1 < (t : ℝ) := by
    rw [hteq]
    have h := Nat.lt_floor_add_one (Real.log (m : ℝ) / Real.log ((b + 1 : ℕ) : ℝ))
    linarith
  have ht_ge_exp75 : Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) ≤ (t : ℝ) := by
    have h1 : Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) * (2 * ((y : ℝ) ^ (0.284402 : ℝ) + 1)) ≤
        Real.exp ((y : ℝ) ^ (0.284401 : ℝ)) := by
      calc Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) * (2 * ((y : ℝ) ^ (0.284402 : ℝ) + 1))
          ≤ Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) * Real.exp (0.25 * (y : ℝ) ^ (0.284401 : ℝ)) :=
            mul_le_mul_of_nonneg_left ht_lo1 (Real.exp_pos _).le
        _ = Real.exp ((y : ℝ) ^ (0.284401 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hdiv : 2 * Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) ≤
        Real.log (m : ℝ) / Real.log ((b + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hlogb1_pos]
      calc 2 * Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) * Real.log ((b + 1 : ℕ) : ℝ)
          ≤ 2 * Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) * ((y : ℝ) ^ (0.284402 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlogb1_hi (by positivity)
        _ = Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) * (2 * ((y : ℝ) ^ (0.284402 : ℝ) + 1)) := by ring
        _ ≤ Real.exp ((y : ℝ) ^ (0.284401 : ℝ)) := h1
        _ ≤ Real.log (m : ℝ) := hlogm_lo
    have hexp1 : (1 : ℝ) ≤ Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) := Real.one_le_exp (by positivity)
    linarith
  have ht_ge_2M : (2000000 : ℝ) ≤ (t : ℝ) := by
    have : Real.exp (0.25 * (y : ℝ) ^ (0.284401 : ℝ)) ≤ Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hn_over_t : 2000000 * (n : ℝ) ≤ (t : ℝ) := by
    calc 2000000 * (n : ℝ)
        ≤ Real.exp (0.25 * (y : ℝ) ^ (0.284401 : ℝ)) * Real.exp (0.5 * (y : ℝ) ^ (0.284401 : ℝ)) :=
          mul_le_mul ht_lo2 hn_hi (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (0.75 * (y : ℝ) ^ (0.284401 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (t : ℝ) := ht_ge_exp75
  have hnt_nat : n + 2 ≤ t := by
    have : (n : ℝ) + 2 ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have hlog2t_hi : Real.log (2 * (t : ℝ)) ≤ 0.0000005 * Real.log ((b + 1 : ℕ) : ℝ) := by
    have ht_le_exp : (t : ℝ) ≤ Real.exp (((y : ℝ) + 1) ^ (0.284401 : ℝ)) := by
      calc (t : ℝ) ≤ Real.log (m : ℝ) / Real.log ((b + 1 : ℕ) : ℝ) := ht_hi_div
        _ ≤ Real.log (m : ℝ) / 1 := div_le_div_of_nonneg_left hlogm_pos.le zero_lt_one (by linarith)
        _ = Real.log (m : ℝ) := div_one _
        _ ≤ Real.exp (((y : ℝ) + 1) ^ (0.284401 : ℝ)) := hlogm_hi
    have htpos : (0 : ℝ) < t := by linarith
    have h1 := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ht_le_exp (by norm_num : (0 : ℝ) ≤ 2))
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have h2t_le_P : 2 * t ≤ P.card := by
    have htpos : (0 : ℝ) < t := by linarith
    have hlog_le : Real.log (2 * (t : ℝ)) ≤ Real.log (P.card : ℝ) := by linarith
    have hreal : 2 * (t : ℝ) ≤ (P.card : ℝ) :=
      (Real.log_le_log_iff (by positivity) hPpos).mp hlog_le
    exact_mod_cast hreal
  have hcap : (b + 1) ^ t ≤ m := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog_le : (t : ℝ) * Real.log ((b + 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
      (le_div_iff₀ hlogb1_pos).mp ht_hi_div
    rw [← Real.log_pow] at hlog_le
    have hreal : (((b + 1) ^ t : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_pow]
      exact (Real.log_le_log_iff (by positivity) hmpos).mp hlog_le
    exact_mod_cast hreal
  exact ⟨n, hdav, hnt_nat, h2t_le_P, hcap, ht_ge_2M, hn_over_t, hlog2t_hi, ht_lo_div⟩

lemma core_from_reservoir (h1 : H1) {m y b t k : ℕ} {Q P : Finset ℕ}
    (hm100 : 100 ≤ m) (hy100 : 100 ≤ y)
    (hteq : t = ⌊Real.log (m : ℝ) / Real.log ((b + 1 : ℕ) : ℝ)⌋₊)
    (hQ_props : ∀ q ∈ Q, q.Prime ∧ y < q ∧ q ≤ 2 * y ∧
      ∀ r : ℕ, r.Prime → r ∣ q - 1 → (r : ℝ) ≤ (y : ℝ) ^ (0.2844 : ℝ))
    (hQ_card_le_2y : Q.card ≤ 2 * y)
    (hkL : Nat.Coprime k (∏ q ∈ Q, q))
    (hPpos_nat : 0 < P.card)
    (hlogP_lo : 0.3389015 * Real.log ((b + 1 : ℕ) : ℝ) ≤ Real.log (P.card : ℝ))
    (hP_props : ∀ p ∈ P, p.Prime ∧ p ≤ b + 1 ∧ ¬ p ∣ k * (∏ q ∈ Q, q) ∧
      k ∣ p - 1 ∧ p - 1 ∣ k * (∏ q ∈ Q, q))
    (hlogb1_lo : (y : ℝ) ^ (0.284402 : ℝ) ≤ Real.log ((b + 1 : ℕ) : ℝ))
    (hlogb1_hi : Real.log ((b + 1 : ℕ) : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ) + 1)
    (hlogm_lo : Real.exp ((y : ℝ) ^ (0.284401 : ℝ)) ≤ Real.log (m : ℝ))
    (hlogm_hi : Real.log (m : ℝ) ≤ Real.exp (((y : ℝ) + 1) ^ (0.284401 : ℝ)))
    (hya1 : (100000 : ℝ) ≤ (y : ℝ) ^ (0.284401 : ℝ))
    (hya2 : (2000000 : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ))
    (hlogn_sm : Real.log 2 + ((y : ℝ) ^ (0.2844 : ℝ) + 2) * Real.log ((2 * y : ℕ) : ℝ) ≤
      0.5 * (y : ℝ) ^ (0.284401 : ℝ))
    (ht_lo1 : 2 * ((y : ℝ) ^ (0.284402 : ℝ) + 1) ≤ Real.exp (0.25 * (y : ℝ) ^ (0.284401 : ℝ)))
    (ht_lo2 : (2000000 : ℝ) ≤ Real.exp (0.25 * (y : ℝ) ^ (0.284401 : ℝ)))
    (hlog2t_sm : Real.log 2 + ((y : ℝ) + 1) ^ (0.284401 : ℝ) ≤ 0.0000005 * (y : ℝ) ^ (0.284402 : ℝ)) :
    (m + 1) ^ 3389 < ({q : ℕ | IsCarmichael q ∧ q ≤ m}.ncard) ^ 10000 := by
  obtain ⟨n, hdav, hnt_nat, h2t_le_P, hcap, ht_ge_2M, hn_over_t, hlog2t_hi, ht_lo_div⟩ :=
    davenport_and_t_bounds hm100 hy100 hteq hQ_props hQ_card_le_2y hPpos_nat hlogP_lo
      hlogb1_lo hlogb1_hi hlogm_lo hlogm_hi hya1 hya2 hlogn_sm ht_lo1 ht_lo2 hlog2t_sm
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hPpos_nat
  have hlogb1_pos : (0 : ℝ) < Real.log ((b + 1 : ℕ) : ℝ) := by linarith
  have hLpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => (hQ_props q hq).1.pos
  have hcomb := carmichael_lower_from_reservoir h1 hLpos (by omega : 0 < b + 1) hkL
    hnt_nat (by omega) hcap hP_props hdav
  have hratio := choose_ratio_lower (show n ≤ t by omega) (show t ≤ P.card by omega)
  set Cm : ℕ := {q : ℕ | IsCarmichael q ∧ q ≤ m}.ncard
  have hchoose_pos : 0 < P.card.choose n := Nat.choose_pos (by omega)
  have hCm_nat : (P.card - t) ^ (t - n) ≤ t ^ (t - n) * Cm := by
    have hmul : (P.card - t) ^ (t - n) * P.card.choose n ≤
        (t ^ (t - n) * Cm) * P.card.choose n := by
      calc (P.card - t) ^ (t - n) * P.card.choose n
          ≤ t ^ (t - n) * P.card.choose t := hratio
        _ ≤ t ^ (t - n) * (Cm * P.card.choose n) := Nat.mul_le_mul_left _ hcomb
        _ = (t ^ (t - n) * Cm) * P.card.choose n := by ring
    exact Nat.le_of_mul_le_mul_right hmul hchoose_pos
  have htpos : (0 : ℝ) < t := by linarith
  have hCm_real : ((P.card : ℝ) / (2 * (t : ℝ))) ^ (t - n) ≤ (Cm : ℝ) := by
    have hhalf : (P.card : ℝ) / 2 ≤ ((P.card - t : ℕ) : ℝ) := by
      have : P.card ≤ 2 * (P.card - t) := by omega
      have : (P.card : ℝ) ≤ 2 * ((P.card - t : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpow_le : ((P.card : ℝ) / (2 * (t : ℝ))) ^ (t - n) * (t : ℝ) ^ (t - n) ≤
        ((P.card - t : ℕ) : ℝ) ^ (t - n) := by
      rw [← mul_pow]
      have hsimp : (P.card : ℝ) / (2 * (t : ℝ)) * (t : ℝ) = (P.card : ℝ) / 2 := by field_simp
      rw [hsimp]
      exact pow_le_pow_left₀ (by positivity) hhalf _
    have hnat_real : ((P.card - t : ℕ) : ℝ) ^ (t - n) ≤ (Cm : ℝ) * (t : ℝ) ^ (t - n) := by
      have : ((P.card - t : ℕ) : ℝ) ^ (t - n) ≤ (t : ℝ) ^ (t - n) * (Cm : ℝ) := by
        exact_mod_cast hCm_nat
      linarith [mul_comm ((t : ℝ) ^ (t - n)) (Cm : ℝ)]
    exact le_of_mul_le_mul_right (hpow_le.trans hnat_real) (pow_pos htpos _)
  have hCm_pos : (0 : ℝ) < Cm :=
    lt_of_lt_of_le (pow_pos (div_pos hPpos (by positivity)) _) hCm_real
  have hlogCm_lo : ((t - n : ℕ) : ℝ) * (0.338901 * Real.log ((b + 1 : ℕ) : ℝ)) ≤
      Real.log (Cm : ℝ) := by
    have h := Real.log_le_log (pow_pos (div_pos hPpos (by positivity)) _) hCm_real
    rw [Real.log_pow, Real.log_div hPpos.ne' (by positivity)] at h
    have hdiff : 0.338901 * Real.log ((b + 1 : ℕ) : ℝ) ≤
        Real.log (P.card : ℝ) - Real.log (2 * (t : ℝ)) := by linarith
    exact (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)).trans h
  have hlogm1_hi : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((t : ℝ) + 2) * Real.log ((b + 1 : ℕ) : ℝ) := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [show (100 : ℝ) ≤ m by exact_mod_cast hm100]
    have h1 := Real.log_le_log (by positivity) hm1_le
    rw [Real.log_mul (by norm_num) hmpos.ne'] at h1
    have h2 : Real.log (m : ℝ) ≤ ((t : ℝ) + 1) * Real.log ((b + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right ht_lo_div.le hlogb1_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hlogb1_pos.ne', one_mul] at this
      linarith
    have hlog2 := log_two_le_one
    linarith
  have htn_cast : ((t - n : ℕ) : ℝ) = (t : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
  have hstrict_log : 3389 * Real.log ((m + 1 : ℕ) : ℝ) < 10000 * Real.log (Cm : ℝ) := by
    rw [htn_cast] at hlogCm_lo
    have hratio_tn : 0.999998 * ((t : ℝ) + 2) ≤ (t : ℝ) - (n : ℝ) := by linarith
    have hmul_tn : 0.999998 * ((t : ℝ) + 2) * (0.338901 * Real.log ((b + 1 : ℕ) : ℝ)) ≤
        ((t : ℝ) - (n : ℝ)) * (0.338901 * Real.log ((b + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio_tn (by positivity)
    set U := ((t : ℝ) + 2) * Real.log ((b + 1 : ℕ) : ℝ)
    have hUpos : 0 < U := by positivity
    have h1 : 3389 * Real.log ((m + 1 : ℕ) : ℝ) ≤ 3389 * U := by linarith
    have h2 : 3389 * U < 10000 * (0.999998 * 0.338901 * U) := by linarith
    have h3 : 0.999998 * 0.338901 * U =
        0.999998 * ((t : ℝ) + 2) * (0.338901 * Real.log ((b + 1 : ℕ) : ℝ)) := by
      dsimp [U]; ring
    linarith
  have hlog_pow : Real.log (((m + 1) ^ 3389 : ℕ) : ℝ) < Real.log ((Cm ^ 10000 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    exact hstrict_log
  have hreal_pow : (((m + 1) ^ 3389 : ℕ) : ℝ) < ((Cm ^ 10000 : ℕ) : ℝ) :=
    (Real.log_lt_log_iff (by positivity) (by rw [Nat.cast_pow]; positivity)).mp hlog_pow
  exact_mod_cast hreal_pow

/- Section 8: Asymptotic setup and main reduction theorem -/

lemma floor_log_sandwiches {m y b : ℕ}
    (hm100 : 100 ≤ m) (hmb : (100 : ℝ) ≤ Real.log (Real.log (m : ℝ)))
    (hb100 : 100 ≤ b) (hya2 : (2000000 : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ))
    (hyeq : y = ⌊(Real.log (Real.log (m : ℝ))) ^ ((1 : ℝ) / 0.284401)⌋₊)
    (hbeq : b = ⌊Real.exp ((y : ℝ) ^ (0.284402 : ℝ))⌋₊) :
    ((y : ℝ) ^ (0.284402 : ℝ) - 1 ≤ Real.log (b : ℝ)) ∧
    (Real.log (b : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ)) ∧
    ((y : ℝ) ^ (0.284402 : ℝ) ≤ Real.log ((b + 1 : ℕ) : ℝ)) ∧
    (Real.log ((b + 1 : ℕ) : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ) + 1) ∧
    (Real.exp ((y : ℝ) ^ (0.284401 : ℝ)) ≤ Real.log (m : ℝ)) ∧
    (Real.log (m : ℝ) ≤ Real.exp (((y : ℝ) + 1) ^ (0.284401 : ℝ))) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hexp2 : (2 : ℝ) ≤ Real.exp ((y : ℝ) ^ (0.284402 : ℝ)) := by
    have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact this.trans (Real.exp_le_exp.mpr (by linarith))
  have hb_lo_exp : Real.exp ((y : ℝ) ^ (0.284402 : ℝ)) / 2 ≤ (b : ℝ) := by
    rw [hbeq]; exact floor_ge_half_of_ge_two hexp2
  have hb_hi_exp : (b : ℝ) ≤ Real.exp ((y : ℝ) ^ (0.284402 : ℝ)) := by
    rw [hbeq]; exact Nat.floor_le (Real.exp_pos _).le
  have hb1_lo_exp : Real.exp ((y : ℝ) ^ (0.284402 : ℝ)) ≤ ((b + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, hbeq]
    exact (Nat.lt_floor_add_one (Real.exp ((y : ℝ) ^ (0.284402 : ℝ)))).le
  have hb1_hi_exp : ((b + 1 : ℕ) : ℝ) ≤ 2 * Real.exp ((y : ℝ) ^ (0.284402 : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hlogb_lo : (y : ℝ) ^ (0.284402 : ℝ) - 1 ≤ Real.log (b : ℝ) := by
    have h := Real.log_le_log (by positivity) hb_lo_exp
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h
    linarith [log_two_le_one]
  have hlogb_hi : Real.log (b : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ) :=
    (Real.log_le_log hbpos hb_hi_exp).trans_eq (Real.log_exp _)
  have hlogb1_lo : (y : ℝ) ^ (0.284402 : ℝ) ≤ Real.log ((b + 1 : ℕ) : ℝ) := by
    rw [← Real.log_exp ((y : ℝ) ^ (0.284402 : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hb1_lo_exp
  have hlogb1_hi : Real.log ((b + 1 : ℕ) : ℝ) ≤ (y : ℝ) ^ (0.284402 : ℝ) + 1 := by
    have h := Real.log_le_log (by positivity) hb1_hi_exp
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    linarith [log_two_le_one]
  have hlogm_gt0 : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogm_lo : Real.exp ((y : ℝ) ^ (0.284401 : ℝ)) ≤ Real.log (m : ℝ) := by
    have hfl : (y : ℝ) ≤ (Real.log (Real.log (m : ℝ))) ^ ((1 : ℝ) / 0.284401) := by
      rw [hyeq]; exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl (by norm_num : (0 : ℝ) ≤ 0.284401)
    rw [← Real.rpow_mul (by linarith), show ((1 : ℝ) / 0.284401) * 0.284401 = 1 by norm_num,
      Real.rpow_one] at hpow
    calc Real.exp ((y : ℝ) ^ (0.284401 : ℝ)) ≤ Real.exp (Real.log (Real.log (m : ℝ))) :=
          Real.exp_le_exp.mpr hpow
      _ = Real.log (m : ℝ) := Real.exp_log hlogm_gt0
  have hlogm_hi : Real.log (m : ℝ) ≤ Real.exp (((y : ℝ) + 1) ^ (0.284401 : ℝ)) := by
    have hlt : (Real.log (Real.log (m : ℝ))) ^ ((1 : ℝ) / 0.284401) < (y : ℝ) + 1 := by
      rw [hyeq]; exact Nat.lt_floor_add_one _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hlt.le (by norm_num : (0 : ℝ) ≤ 0.284401)
    rw [← Real.rpow_mul (by linarith), show ((1 : ℝ) / 0.284401) * 0.284401 = 1 by norm_num,
      Real.rpow_one] at hpow
    calc Real.log (m : ℝ) = Real.exp (Real.log (Real.log (m : ℝ))) := (Real.exp_log hlogm_gt0).symm
      _ ≤ Real.exp (((y : ℝ) + 1) ^ (0.284401 : ℝ)) := Real.exp_le_exp.mpr hpow
  exact ⟨hlogb_lo, hlogb_hi, hlogb1_lo, hlogb1_hi, hlogm_lo, hlogm_hi⟩

lemma eventually_y_bounds {C1 c1 : ℝ} {K_ex : ℕ} (hC1 : 1 ≤ C1) (hc1 : 0 < c1) :
    ∀ᶠ x : ℝ in atTop,
      (100 : ℝ) ≤ x ∧
      (10000000 : ℝ) ≤ x ^ (0.284402 : ℝ) ∧
      (100000 : ℝ) ≤ x ^ (0.284401 : ℝ) ∧
      Real.log (2 * x) ≤ 0.0000005 * x ^ (0.284402 : ℝ) ∧
      (K_ex : ℝ) ≤ (c1 / 2) * x / Real.log x ^ C1 ∧
      x ^ (0.284402 : ℝ) ≤ (c1 / 2) * x / Real.log x ^ C1 ∧
      2 * x ≤ (x ^ (0.284402 : ℝ) / 2) ^ (4 : ℕ) ∧
      C1 * Real.log (Real.log x) + |Real.log (c1 / 2)| + Real.log 2 ≤ 0.000001 * Real.log x ∧
      2 * (x ^ (0.284402 : ℝ) + 1) ≤ Real.exp (0.25 * x ^ (0.284401 : ℝ)) ∧
      (2000000 : ℝ) ≤ Real.exp (0.25 * x ^ (0.284401 : ℝ)) ∧
      Real.log 2 + (x + 1) ^ (0.284401 : ℝ) ≤ 0.0000005 * x ^ (0.284402 : ℝ) ∧
      Real.log 2 + (x ^ (0.2844 : ℝ) + 2) * Real.log (2 * x) ≤ 0.5 * x ^ (0.284401 : ℝ) := by
  have h100 : ∀ᶠ x : ℝ in atTop, (100 : ℝ) ≤ x := eventually_ge_atTop 100
  have ha2_big : ∀ᶠ x : ℝ in atTop, (10000000 : ℝ) ≤ x ^ (0.284402 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 10000000
  have ha1_big : ∀ᶠ x : ℝ in atTop, (100000 : ℝ) ≤ x ^ (0.284401 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 100000
  have hlog2x : ∀ᶠ x : ℝ in atTop, Real.log (2 * x) ≤ 0.0000005 * x ^ (0.284402 : ℝ) := by
    filter_upwards [eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 0.0000002) 0.284402 (by norm_num),
      ha2_big, h100] with x hx ha2 hx100
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [log_two_le_one]
  have hK : ∀ᶠ x : ℝ in atTop, (K_ex : ℝ) ≤ (c1 / 2) * x / Real.log x ^ C1 := by
    filter_upwards [eventually_log_rpow_le_mul_rpow C1
      (by positivity : 0 < c1 / (2 * ((K_ex : ℝ) + 1))) (1 : ℝ) zero_lt_one, h100] with x hx hx100
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow_pos : 0 < Real.log x ^ C1 := Real.rpow_pos_of_pos hlog_pos C1
    rw [Real.rpow_one] at hx
    rw [le_div_iff₀ hpow_pos]
    have hKpos : (0 : ℝ) < (K_ex : ℝ) + 1 := by positivity
    have hmul : ((K_ex : ℝ) + 1) * Real.log x ^ C1 ≤ (c1 / 2) * x := by
      calc ((K_ex : ℝ) + 1) * Real.log x ^ C1
          ≤ ((K_ex : ℝ) + 1) * (c1 / (2 * ((K_ex : ℝ) + 1)) * x) :=
            mul_le_mul_of_nonneg_left hx hKpos.le
        _ = (c1 / 2) * x := by field_simp
    have hleK : (K_ex : ℝ) * Real.log x ^ C1 ≤ ((K_ex : ℝ) + 1) * Real.log x ^ C1 :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_pos.le
    exact hleK.trans hmul
  have hsQ : ∀ᶠ x : ℝ in atTop, x ^ (0.284402 : ℝ) ≤ (c1 / 2) * x / Real.log x ^ C1 := by
    filter_upwards [eventually_log_rpow_le_mul_rpow C1
      (by positivity : 0 < c1 / 2) (1 - 0.284402) (by norm_num), h100] with x hx hx100
    have hxpos : (0 : ℝ) < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow_pos : 0 < Real.log x ^ C1 := Real.rpow_pos_of_pos hlog_pos C1
    rw [le_div_iff₀ hpow_pos]
    calc x ^ (0.284402 : ℝ) * Real.log x ^ C1
        ≤ x ^ (0.284402 : ℝ) * ((c1 / 2) * x ^ (1 - 0.284402 : ℝ)) :=
          mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hxpos.le _)
      _ = (c1 / 2) * (x ^ (0.284402 : ℝ) * x ^ (1 - 0.284402 : ℝ)) := by ring
      _ = (c1 / 2) * x ^ ((0.284402 : ℝ) + (1 - 0.284402)) := by rw [← Real.rpow_add hxpos]
      _ = (c1 / 2) * x := by norm_num
  have h2x4 : ∀ᶠ x : ℝ in atTop, 2 * x ≤ (x ^ (0.284402 : ℝ) / 2) ^ (4 : ℕ) := by
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 * 0.284402 - 1)).eventually_ge_atTop 32,
      h100] with x hx hx100
    have hxpos : (0 : ℝ) < x := by linarith
    have h4 : (x ^ (0.284402 : ℝ) / 2) ^ (4 : ℕ) = x ^ (4 * (0.284402 : ℝ)) / 16 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (0.284402 : ℝ)) 4, ← Real.rpow_mul hxpos.le]
      norm_num
    rw [h4, le_div_iff₀ (by norm_num)]
    calc (2 * x) * 16 = 32 * x := by ring
      _ ≤ x ^ (4 * (0.284402 : ℝ) - 1) * x := mul_le_mul_of_nonneg_right hx hxpos.le
      _ = x ^ (4 * (0.284402 : ℝ) - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((4 * (0.284402 : ℝ) - 1) + 1) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ (4 * (0.284402 : ℝ)) := by ring_nf
  have hQgap : ∀ᶠ x : ℝ in atTop,
      C1 * Real.log (Real.log x) + |Real.log (c1 / 2)| + Real.log 2 ≤ 0.000001 * Real.log x := by
    have h1 := Real.tendsto_log_atTop.eventually
      (eventually_log_le_mul_rpow (by positivity : 0 < 0.0000005 / C1) (1 : ℝ) zero_lt_one)
    have h2 := Real.tendsto_log_atTop.eventually_ge_atTop ((|Real.log (c1 / 2)| + Real.log 2) / 0.0000005)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [Real.rpow_one] at hx1
    have hC1pos : 0 < C1 := by linarith
    have hA : C1 * Real.log (Real.log x) ≤ 0.0000005 * Real.log x := by
      calc C1 * Real.log (Real.log x)
          ≤ C1 * (0.0000005 / C1 * Real.log x) := mul_le_mul_of_nonneg_left hx1 hC1pos.le
        _ = 0.0000005 * Real.log x := by field_simp
    have hB : |Real.log (c1 / 2)| + Real.log 2 ≤ 0.0000005 * Real.log x := by
      rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.0000005), mul_comm] at hx2
    linarith
  have htlo : ∀ᶠ x : ℝ in atTop,
      2 * (x ^ (0.284402 : ℝ) + 1) ≤ Real.exp (0.25 * x ^ (0.284401 : ℝ)) ∧
      (2000000 : ℝ) ≤ Real.exp (0.25 * x ^ (0.284401 : ℝ)) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.284401)).eventually
      (eventually_rpow_le_exp_mul (by norm_num : (0 : ℝ) < 0.2) (0.284402 / 0.284401))
    filter_upwards [h1, ha1_big, ha2_big, h100] with x hx ha1 ha2 hx100
    have hxpos : (0 : ℝ) < x := by linarith
    have hpow : (x ^ (0.284401 : ℝ)) ^ ((0.284402 : ℝ) / 0.284401) = x ^ (0.284402 : ℝ) := by
      rw [← Real.rpow_mul hxpos.le]; congr 1; norm_num
    rw [hpow] at hx
    have hexp05 : (4 : ℝ) ≤ Real.exp (0.05 * x ^ (0.284401 : ℝ)) := by
      linarith [Real.add_one_le_exp (0.05 * x ^ (0.284401 : ℝ))]
    have hsplit : Real.exp (0.25 * x ^ (0.284401 : ℝ)) =
        Real.exp (0.05 * x ^ (0.284401 : ℝ)) * Real.exp (0.2 * x ^ (0.284401 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep : 4 * x ^ (0.284402 : ℝ) ≤ Real.exp (0.25 * x ^ (0.284401 : ℝ)) := by
      rw [hsplit]; exact mul_le_mul hexp05 hx (by positivity) (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hlog2t : ∀ᶠ x : ℝ in atTop,
      Real.log 2 + (x + 1) ^ (0.284401 : ℝ) ≤ 0.0000005 * x ^ (0.284402 : ℝ) := by
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (0.284402 : ℝ) - 0.284401)).eventually_ge_atTop 10000000,
      h100, ha2_big] with x hx hx100 ha2
    have hxpos : (0 : ℝ) < x := by linarith
    have hx1_le : (x + 1) ^ (0.284401 : ℝ) ≤ 2 * x ^ (0.284401 : ℝ) := by
      calc (x + 1) ^ (0.284401 : ℝ) ≤ (2 * x) ^ (0.284401 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = (2 : ℝ) ^ (0.284401 : ℝ) * x ^ (0.284401 : ℝ) := Real.mul_rpow (by norm_num) hxpos.le
        _ ≤ 2 * x ^ (0.284401 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hxpos.le _)
            calc (2 : ℝ) ^ (0.284401 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hdiv : 2 * x ^ (0.284401 : ℝ) ≤ 0.0000002 * x ^ (0.284402 : ℝ) := by
      have hmul : 10000000 * x ^ (0.284401 : ℝ) ≤
          x ^ ((0.284402 : ℝ) - 0.284401) * x ^ (0.284401 : ℝ) :=
        mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hxpos.le _)
      rw [← Real.rpow_add hxpos, show (0.284402 : ℝ) - 0.284401 + 0.284401 = 0.284402 by norm_num] at hmul
      linarith
    linarith [log_two_le_one]
  have hlogn : ∀ᶠ x : ℝ in atTop,
      Real.log 2 + (x ^ (0.2844 : ℝ) + 2) * Real.log (2 * x) ≤ 0.5 * x ^ (0.284401 : ℝ) := by
    have h1 := eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 0.1) ((0.284401 : ℝ) - 0.2844) (by norm_num)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (0.284401 : ℝ) - 0.2844)).eventually_ge_atTop 20
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.2844)).eventually_ge_atTop 2
    filter_upwards [h1, h2, h3, h100, ha1_big] with x hx hdiff h2le hx100 ha1
    have hxpos : (0 : ℝ) < x := by linarith
    have hlog2x_le : Real.log (2 * x) ≤ 1 + Real.log x := by
      rw [Real.log_mul (by norm_num) hxpos.ne']; linarith [log_two_le_one]
    have hlog2x' : Real.log (2 * x) ≤ 0.15 * x ^ ((0.284401 : ℝ) - 0.2844) := by linarith
    have hmerge : x ^ (0.2844 : ℝ) * x ^ ((0.284401 : ℝ) - 0.2844) = x ^ (0.284401 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hprod : (x ^ (0.2844 : ℝ) + 2) * Real.log (2 * x) ≤ 0.3 * x ^ (0.284401 : ℝ) := by
      calc (x ^ (0.2844 : ℝ) + 2) * Real.log (2 * x)
          ≤ (2 * x ^ (0.2844 : ℝ)) * (0.15 * x ^ ((0.284401 : ℝ) - 0.2844)) :=
            mul_le_mul (by linarith) hlog2x' (Real.log_nonneg (by linarith)) (by positivity)
        _ = 0.3 * (x ^ (0.2844 : ℝ) * x ^ ((0.284401 : ℝ) - 0.2844)) := by ring
        _ = 0.3 * x ^ (0.284401 : ℝ) := by rw [hmerge]
    linarith [log_two_le_one]
  filter_upwards [h100, ha2_big, ha1_big, hlog2x, hK, hsQ, h2x4, hQgap, htlo, hlog2t, hlogn] with
    x hx1 ha2 ha1 hl2 hKx hsx h4x hQx htx h2tx hnx
  exact ⟨hx1, ha2, ha1, hl2, hKx, hsx, h4x, hQx, htx.1, htx.2, h2tx, hnx⟩

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨C1, hC1, c1, hc1, hsmooth_ev⟩ := h2
  obtain ⟨c2, Y₀, B₀, K_ex, hc2, hY₀, hB₀, E, hE, hharman⟩ := h3
  let y : ℕ → ℕ := fun m => ⌊(Real.log (Real.log (m : ℝ))) ^ ((1 : ℝ) / 0.284401)⌋₊
  let b : ℕ → ℕ := fun m => ⌊Real.exp ((y m : ℝ) ^ (0.284402 : ℝ))⌋₊
  have hlogm_atTop : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogm_atTop : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogm_atTop
  have hy_real_atTop : Tendsto (fun m : ℕ => (y m : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun m : ℕ => (Real.log (Real.log (m : ℝ))) ^ ((1 : ℝ) / 0.284401)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp hloglogm_atTop
    refine tendsto_atTop.mpr fun A => ?_
    filter_upwards [hpow.eventually_ge_atTop (A + 1)] with m hm
    have hlt : (Real.log (Real.log (m : ℝ))) ^ ((1 : ℝ) / 0.284401) < (y m : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hya2_atTop : Tendsto (fun m : ℕ => (y m : ℝ) ^ (0.284402 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hy_real_atTop
  have hb_real_atTop : Tendsto (fun m : ℕ => (b m : ℝ)) atTop atTop := by
    have hexp : Tendsto (fun m : ℕ => Real.exp ((y m : ℝ) ^ (0.284402 : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp hya2_atTop
    refine tendsto_atTop.mpr fun A => ?_
    filter_upwards [hexp.eventually_ge_atTop (A + 1)] with m hm
    have hlt : Real.exp ((y m : ℝ) ^ (0.284402 : ℝ)) < (b m : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have ev_y_all := hy_real_atTop.eventually (eventually_y_bounds (K_ex := K_ex) hC1 hc1)
  have ev_y_Y0 : ∀ᶠ m : ℕ in atTop, (Y₀ : ℝ) ≤ (y m : ℝ) := hy_real_atTop.eventually_ge_atTop (Y₀ : ℝ)
  have ev_b_B0 : ∀ᶠ m : ℕ in atTop, (B₀ : ℝ) ≤ (b m : ℝ) := hb_real_atTop.eventually_ge_atTop (B₀ : ℝ)
  have ev_b_100 : ∀ᶠ m : ℕ in atTop, (100 : ℝ) ≤ (b m : ℝ) := hb_real_atTop.eventually_ge_atTop 100
  have ev_m_ge100 : ∀ᶠ m : ℕ in atTop, 100 ≤ m := eventually_ge_atTop 100
  have ev_m_big : ∀ᶠ m : ℕ in atTop, (100 : ℝ) ≤ Real.log (Real.log (m : ℝ)) :=
    hloglogm_atTop.eventually_ge_atTop 100
  have ev_smooth := hy_real_atTop.eventually hsmooth_ev
  have ev_b_log5 := hb_real_atTop.eventually
    (eventually_log_rpow_le_mul_rpow (5 : ℝ) (by positivity : 0 < c2 / 4) 0.526405 (by norm_num))
  have ev_P_log_err : ∀ᶠ m : ℕ in atTop,
      |Real.log (c2 / 2)| + Real.log (Real.log (b m : ℝ)) ≤ 0.0000004 * Real.log (b m : ℝ) := by
    have hlogb_atTop : Tendsto (fun m : ℕ => Real.log (b m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hb_real_atTop
    have h1 := hlogb_atTop.eventually (eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 0.0000002) (1 : ℝ) zero_lt_one)
    have h2 := hlogb_atTop.eventually_ge_atTop (|Real.log (c2 / 2)| / 0.0000002)
    filter_upwards [h1, h2] with m hm1 hm2
    rw [Real.rpow_one] at hm1
    have hB : |Real.log (c2 / 2)| ≤ 0.0000002 * Real.log (b m : ℝ) := by
      rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.0000002), mul_comm] at hm2
    linarith
  unfold OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2.H2
  rw [← Filter.eventually_atTop]
  filter_upwards [ev_y_all, ev_y_Y0, ev_b_B0, ev_b_100, ev_m_ge100, ev_m_big,
    ev_smooth, ev_b_log5, ev_P_log_err] with
    m hy_all hyY0_r hbB0_r hb100_r hm100 hmb hsmooth hb_log5 hP_err
  rcases hy_all with ⟨hy100_r, hya2_10M, hya1, hlog2y_sm, hK_sm, hs_le_Q,
    h2y_lb4, hQ_gap, ht_lo1, ht_lo2, hlog2t_sm, hlogn_sm⟩
  have hya2 : (2000000 : ℝ) ≤ (y m : ℝ) ^ (0.284402 : ℝ) := by linarith
  have hyY0 : Y₀ ≤ y m := by exact_mod_cast hyY0_r
  have hy100 : 100 ≤ y m := by exact_mod_cast hy100_r
  have hbB0 : B₀ ≤ b m := by exact_mod_cast hbB0_r
  have hb100 : 100 ≤ b m := by exact_mod_cast hb100_r
  obtain ⟨hlogb_lo, hlogb_hi, hlogb1_lo, hlogb1_hi, hlogm_lo, hlogm_hi⟩ :=
    floor_log_sandwiches hm100 hmb hb100 hya2 rfl rfl
  have hpig_err : (2 * y m : ℝ) * Real.log (b m : ℝ) ≤ (c2 / 4) * (b m : ℝ) ^ (0.526405 : ℝ) := by
    have hlogb_ge : (y m : ℝ) ^ (0.284402 : ℝ) / 2 ≤ Real.log (b m : ℝ) := by linarith
    have hlogb_nn : 0 ≤ Real.log (b m : ℝ) := by linarith
    have h2yle : (2 * y m : ℝ) ≤ Real.log (b m : ℝ) ^ (4 : ℕ) :=
      h2y_lb4.trans (pow_le_pow_left₀ (by positivity) hlogb_ge 4)
    have h5 : Real.log (b m : ℝ) ^ (4 : ℕ) * Real.log (b m : ℝ) = Real.log (b m : ℝ) ^ (5 : ℝ) := by
      rw [← pow_succ, ← Real.rpow_natCast]; norm_num
    calc (2 * y m : ℝ) * Real.log (b m : ℝ)
        ≤ Real.log (b m : ℝ) ^ (4 : ℕ) * Real.log (b m : ℝ) :=
          mul_le_mul_of_nonneg_right h2yle hlogb_nn
      _ = Real.log (b m : ℝ) ^ (5 : ℝ) := h5
      _ ≤ (c2 / 4) * (b m : ℝ) ^ (0.526405 : ℝ) := hb_log5
  have hcast2y : ((2 * y m : ℕ) : ℝ) = 2 * (y m : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [← hcast2y] at hlog2y_sm hlogn_sm
  obtain ⟨k, Q, P, hQ_props, hQ_card_le_2y, hkL, hPpos_nat, hlogP_lo, hP_props⟩ :=
    reservoir_from_smooth_and_harman hC1 hc1 hc2 hyY0 hy100 hbB0 hb100
      (hE (b m)).1 (hE (b m)).2 rfl rfl hlogb_lo hlogb_hi hlogb1_hi
      hya2 hlog2y_sm hK_sm hs_le_Q h2y_lb4 hQ_gap hpig_err hP_err hsmooth
      (fun Q => hharman (y m) (b m) ⌊(0.473595 : ℝ) * Real.log (b m : ℝ) / Real.log ((2 * y m : ℕ) : ℝ)⌋₊ Q)
  exact core_from_reservoir h1 hm100 hy100 rfl hQ_props hQ_card_le_2y hkL hPpos_nat hlogP_lo hP_props
    hlogb1_lo hlogb1_hi hlogm_lo hlogm_hi hya1 hya2 hlogn_sm ht_lo1 ht_lo2 hlog2t_sm

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2
