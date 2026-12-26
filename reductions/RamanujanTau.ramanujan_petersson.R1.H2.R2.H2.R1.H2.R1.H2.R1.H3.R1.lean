import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Credit: @bigdegenenergy

/-!
Hilbert class polynomial and Deuring reduction for generic ordinary elliptic curves
`OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3`.

For a finite field `K` of cardinality `q = p ^ (m + 1)` (`p >= 5`), an ordinary trace `t`
(`t^2 <= 4*q`, `p ∤ t`), and `D = 4*q - t^2 > 0`, we partition the generic reduced positive
definite binary quadratic forms of discriminant `-D` (excluding `(a, 0, a)` and `(a, a, a)`)
by their content `g = gcd(a, |b|, c)` into primitive reduced forms of discriminant `-D / g^2`
(`g^2 | D`, `D / g^2 != 3, 4`).

We then reduce the generic Deuring trace-count identity to four classical hypotheses on the
complex Hilbert class polynomials `H_{-d}(X) = prod (X - j((-b + i * sqrt d) / (2 * a)))`:
1. `H1`: Integrality of Hilbert class polynomials (`H_{-d}(X)` comes from `Polynomial ℤ`).
2. `H2`: Deuring reduction (`H_{-D/g^2} mod p` splits completely over `K`, and every root
   `j in K` satisfies `j != 0`, `j != 1728`, and canonical Weierstrass trace `±t`).
3. `H3`: Uniqueness of canonical lift (`H_{-D/g^2} mod p` has no repeated roots in `K`, and
   distinct conductors `g1 != g2` share no common root in `K`).
4. `H4`: Deuring lifting (every `j in K \ {0, 1728}` of canonical trace `±t` is a root of
   `H_{-D/g^2} mod p` for some valid conductor `g`).

Inside `main`, we prove the content-gcd bijection on reduced binary quadratic forms, deduce
monicity and exact degree preservation of the integer Hilbert class polynomials and their
reductions modulo `p`, and identify the generic trace-`±t` set in `K` with the disjoint union
of the root sets of `H_{-D/g^2} mod p`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1

section Helpers

private def primReducedSet (d : ℕ) : Finset (Σ _a : ℕ, ℤ) :=
  ((Finset.Icc 1 (Nat.sqrt (d / 3))).sigma fun a =>
    Finset.Icc (-(a : ℤ)) (a : ℤ)).filter fun ab =>
      (4 * (ab.1 : ℤ)) ∣ ((d : ℤ) + ab.2 ^ 2) ∧
        let c : ℤ := ((d : ℤ) + ab.2 ^ 2) / (4 * (ab.1 : ℤ))
        (ab.1 : ℤ) ≤ c ∧ ((|ab.2| = (ab.1 : ℤ) ∨ (ab.1 : ℤ) = c) → 0 ≤ ab.2) ∧
          Nat.gcd ab.1 (Nat.gcd ab.2.natAbs c.toNat) = 1

private def genReducedSet (D : ℕ) : Finset (Σ _a : ℕ, ℤ) :=
  ((Finset.Icc 1 (Nat.sqrt (D / 3))).sigma fun a =>
    Finset.Icc (-(a : ℤ)) (a : ℤ)).filter fun ab =>
      (4 * (ab.1 : ℤ)) ∣ ((D : ℤ) + ab.2 ^ 2) ∧
        let c : ℤ := ((D : ℤ) + ab.2 ^ 2) / (4 * (ab.1 : ℤ))
        (ab.1 : ℤ) ≤ c ∧ ((|ab.2| = (ab.1 : ℤ) ∨ (ab.1 : ℤ) = c) → 0 ≤ ab.2) ∧
          ¬ ((ab.1 : ℤ) = c ∧ ab.2 = 0) ∧ ¬ ((ab.1 : ℤ) = ab.2 ∧ ab.2 = c)

private def goodConductors (D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.sqrt D)).filter fun g =>
    g ^ 2 ∣ D ∧ D / g ^ 2 ≠ 3 ∧ D / g ^ 2 ≠ 4

private noncomputable def jInv (z : UpperHalfPlane) : ℂ :=
  ModularForm.E₄ z ^ 3 / ModularForm.discriminant z

private noncomputable def hilbertPolyC (d : ℕ) : Polynomial ℂ :=
  ∏ ab ∈ primReducedSet d,
    (Polynomial.X - Polynomial.C (jInv (UpperHalfPlane.ofComplex
      ((-(ab.2 : ℂ) + (Real.sqrt d : ℂ) * Complex.I) / (2 * (ab.1 : ℂ))))))

private lemma hilbertPolyC_monic (d : ℕ) : (hilbertPolyC d).Monic := by
  unfold hilbertPolyC
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private lemma hilbertPolyC_natDegree (d : ℕ) :
    (hilbertPolyC d).natDegree = (primReducedSet d).card := by
  unfold hilbertPolyC
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp

private lemma intPoly_monic_and_natDegree {d : ℕ} {H : Polynomial ℤ}
    (hH : H.map (Int.castRingHom ℂ) = hilbertPolyC d) :
    H.Monic ∧ H.natDegree = (primReducedSet d).card := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hdeg : H.natDegree = (primReducedSet d).card := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hH, hilbertPolyC_natDegree]
  have hlead : H.leadingCoeff = 1 := by
    apply hinj
    rw [← Polynomial.leadingCoeff_map_of_injective hinj, hH, (hilbertPolyC_monic d).leadingCoeff]
    simp
  exact ⟨hlead, hdeg⟩

private lemma map_monic_natDegree {K : Type} [Field K] {d : ℕ} {H : Polynomial ℤ}
    (hH : H.map (Int.castRingHom ℂ) = hilbertPolyC d) :
    (H.map (Int.castRingHom K)).Monic ∧
      (H.map (Int.castRingHom K)).natDegree = (primReducedSet d).card := by
  obtain ⟨hmonic, hdeg⟩ := intPoly_monic_and_natDegree hH
  exact ⟨hmonic.map (Int.castRingHom K), by rw [hmonic.natDegree_map, hdeg]⟩

private lemma rhs_sum_eq_card_genReducedSet (D : ℕ) :
    (∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
      ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
        if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
          let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
          if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) ∧
              ¬ ((a : ℤ) = c ∧ b = 0) ∧ ¬ ((a : ℤ) = b ∧ b = c) then 1 else 0
        else 0) = (genReducedSet D).card := by
  unfold genReducedSet
  rw [Finset.card_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hdvd : (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2)
  · simp [hdvd]
  · simp [hdvd]

private lemma gcd_mul_triple (g a b c : ℕ) :
    Nat.gcd (g * a) (Nat.gcd (g * b) (g * c)) = g * Nat.gcd a (Nat.gcd b c) := by
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left]

private lemma int_dvd_of_nat_dvd_natAbs {g : ℕ} {b : ℤ} (h : g ∣ b.natAbs) : (g : ℤ) ∣ b := by
  exact Int.natCast_dvd.mpr h

private lemma sq_le_sq_of_abs_bounds {a b : ℤ} (hlo : -a ≤ b) (hhi : b ≤ a) :
    b ^ 2 ≤ a ^ 2 := by
  nlinarith only [hlo, hhi]

private lemma three_sq_le_disc {a b c d : ℤ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hlo : -a ≤ b) (hhi : b ≤ a) (heq : 4 * a * c = d + b ^ 2) :
    3 * a ^ 2 ≤ d := by
  have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq_of_abs_bounds hlo hhi
  nlinarith only [ha, hac, hb2, heq]

private lemma genReduced_fwd_mem (D : ℕ) (hD : 0 < D) (ab : Σ _a : ℕ, ℤ)
    (hab : ab ∈ genReducedSet D) :
    let c : ℤ := ((D : ℤ) + ab.2 ^ 2) / (4 * (ab.1 : ℤ))
    let g : ℕ := Nat.gcd ab.1 (Nat.gcd ab.2.natAbs c.toNat)
    (⟨g, ⟨ab.1 / g, ab.2 / (g : ℤ)⟩⟩ : Σ _g : ℕ, Σ _a : ℕ, ℤ) ∈
      (goodConductors D).sigma (fun g => primReducedSet (D / g ^ 2)) := by
  rcases ab with ⟨a, b⟩
  simp only [genReducedSet, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hab
  rcases hab with ⟨⟨⟨ha1, _ha_sq⟩, hb_lo, hb_hi⟩, hdvd, hac, hbdry, hnot4, hnot3⟩
  set c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
  have hc_eq : (4 * (a : ℤ)) * c = (D : ℤ) + b ^ 2 := Int.mul_ediv_cancel' hdvd
  have hc_pos : 0 < c := by omega
  have hc_toNat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
  set g : ℕ := Nat.gcd a (Nat.gcd b.natAbs c.toNat)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_ne : g ≠ 0 := hg_pos.ne'
  have hgZ_pos : (0 : ℤ) < (g : ℤ) := by omega
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb_nat : g ∣ b.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgc_nat : g ∣ c.toNat := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hgb : (g : ℤ) ∣ b := int_dvd_of_nat_dvd_natAbs hgb_nat
  have hgc : (g : ℤ) ∣ c := by
    rw [← hc_toNat]
    exact Int.natCast_dvd_natCast.mpr hgc_nat
  set a' : ℕ := a / g
  set b' : ℤ := b / (g : ℤ)
  set c' : ℤ := c / (g : ℤ)
  have ha_mul : g * a' = a := Nat.mul_div_cancel' hga
  have haZ_mul : (g : ℤ) * (a' : ℤ) = (a : ℤ) := by exact_mod_cast ha_mul
  have hb_mul : (g : ℤ) * b' = b := Int.mul_ediv_cancel' hgb
  have hc_mul : (g : ℤ) * c' = c := Int.mul_ediv_cancel' hgc
  have hg2_dvd_D_int : ((g ^ 2 : ℕ) : ℤ) ∣ (D : ℤ) := by
    have hc_eq' : (4 * ((g : ℤ) * (a' : ℤ))) * ((g : ℤ) * c') = (D : ℤ) + ((g : ℤ) * b') ^ 2 := by
      rw [haZ_mul, hb_mul, hc_mul]; exact hc_eq
    refine ⟨4 * (a' : ℤ) * c' - b' ^ 2, ?_⟩
    push_cast
    linear_combination -hc_eq'
  have hg2_dvd_D : g ^ 2 ∣ D := Int.natCast_dvd_natCast.mp hg2_dvd_D_int
  set d : ℕ := D / g ^ 2
  have hD_mul : g ^ 2 * d = D := Nat.mul_div_cancel' hg2_dvd_D
  have hDZ_mul : (g : ℤ) ^ 2 * (d : ℤ) = (D : ℤ) := by exact_mod_cast hD_mul
  have hg_le_sq : g ≤ Nat.sqrt D := by
    apply Nat.le_sqrt.mpr
    have : g ^ 2 ≤ D := Nat.le_of_dvd hD hg2_dvd_D
    simpa [sq] using this
  have hc'_eq : 4 * (a' : ℤ) * c' = (d : ℤ) + b' ^ 2 := by
    have hc_eq' : (4 * ((g : ℤ) * (a' : ℤ))) * ((g : ℤ) * c') =
        (g : ℤ) ^ 2 * (d : ℤ) + ((g : ℤ) * b') ^ 2 := by
      rw [haZ_mul, hb_mul, hc_mul, hDZ_mul]; exact hc_eq
    apply mul_left_cancel₀ (pow_ne_zero 2 hgZ_pos.ne')
    linear_combination hc_eq'
  have ha'_pos : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd (by omega) hga) hg_pos
  have ha'c' : (a' : ℤ) ≤ c' := by
    have hmul : (g : ℤ) * (a' : ℤ) ≤ (g : ℤ) * c' := by rw [haZ_mul, hc_mul]; exact hac
    exact le_of_mul_le_mul_left hmul hgZ_pos
  have hb'_lo : -(a' : ℤ) ≤ b' := by
    have hmul : (g : ℤ) * (-(a' : ℤ)) ≤ (g : ℤ) * b' := by
      rw [mul_neg, haZ_mul, hb_mul]; exact hb_lo
    exact le_of_mul_le_mul_left hmul hgZ_pos
  have hb'_hi : b' ≤ (a' : ℤ) := by
    have hmul : (g : ℤ) * b' ≤ (g : ℤ) * (a' : ℤ) := by rw [haZ_mul, hb_mul]; exact hb_hi
    exact le_of_mul_le_mul_left hmul hgZ_pos
  have hd_ge_3a'2 : 3 * (a' : ℤ) ^ 2 ≤ (d : ℤ) :=
    three_sq_le_disc (by omega) ha'c' hb'_lo hb'_hi hc'_eq
  have ha'_sq : a' ≤ Nat.sqrt (d / 3) := by
    apply Nat.le_sqrt.mpr
    have h3 : 3 * (a' * a') ≤ d := by
      have : (3 * (a' * a') : ℤ) ≤ (d : ℤ) := by
        simpa [sq, mul_assoc] using hd_ge_3a'2
      exact_mod_cast this
    omega
  have hdvd' : (4 * (a' : ℤ)) ∣ ((d : ℤ) + b' ^ 2) := ⟨c', by linarith only [hc'_eq]⟩
  have hc'_div : ((d : ℤ) + b' ^ 2) / (4 * (a' : ℤ)) = c' := by
    have h4a' : 4 * (a' : ℤ) ≠ 0 := by omega
    rw [← hc'_eq, Int.mul_ediv_cancel_left _ h4a']
  have hbdry' : (|b'| = (a' : ℤ) ∨ (a' : ℤ) = c') → 0 ≤ b' := by
    intro hor
    have hor_orig : |b| = (a : ℤ) ∨ (a : ℤ) = c := by
      rcases hor with h1 | h2
      · left
        rw [← hb_mul, abs_mul, abs_of_nonneg hgZ_pos.le, h1, haZ_mul]
      · right
        rw [← haZ_mul, ← hc_mul, h2]
    have hb_nn : 0 ≤ b := hbdry hor_orig
    have hmul : (g : ℤ) * 0 ≤ (g : ℤ) * b' := by rw [mul_zero, hb_mul]; exact hb_nn
    exact le_of_mul_le_mul_left hmul hgZ_pos
  have hc'_toNat : (c'.toNat : ℤ) = c' := Int.toNat_of_nonneg (by omega)
  have hc_nat_mul : g * c'.toNat = c.toNat := by
    have : ((g * c'.toNat : ℕ) : ℤ) = (c.toNat : ℤ) := by
      push_cast
      rw [hc'_toNat, hc_toNat, hc_mul]
    exact_mod_cast this
  have hb_nat_mul : g * b'.natAbs = b.natAbs := by
    rw [← hb_mul, Int.natAbs_mul, Int.natAbs_natCast]
  have hgcd1 : Nat.gcd a' (Nat.gcd b'.natAbs c'.toNat) = 1 := by
    have h1 : g * Nat.gcd a' (Nat.gcd b'.natAbs c'.toNat) = g * 1 := by
      rw [← gcd_mul_triple, ha_mul, hb_nat_mul, hc_nat_mul, mul_one]
    exact mul_left_cancel₀ hg_ne h1
  have hd_ne4 : d ≠ 4 := by
    intro hd4
    have ha'1 : a' = 1 := by
      have h3 : 3 * (a' : ℤ) ^ 2 ≤ 4 := by simpa [hd4] using hd_ge_3a'2
      by_contra hne
      have h2 : (2 : ℤ) ≤ (a' : ℤ) := by omega
      nlinarith only [h3, h2]
    have hb'0 : b' = 0 := by
      have h4 : (4 : ℤ) ∣ (4 + b' ^ 2) := by
        simpa [ha'1, hd4] using hdvd'
      have hb'range : -1 ≤ b' ∧ b' ≤ 1 := by
        rw [ha'1] at hb'_lo hb'_hi
        exact ⟨by simpa using hb'_lo, by simpa using hb'_hi⟩
      rcases (by omega : b' = -1 ∨ b' = 0 ∨ b' = 1) with h1 | h1 | h1
      · rw [h1] at h4; norm_num at h4
      · exact h1
      · rw [h1] at h4; norm_num at h4
    have hc'1 : c' = 1 := by
      rw [ha'1, hd4, hb'0] at hc'_eq
      norm_num at hc'_eq
      linarith only [hc'_eq]
    apply hnot4
    refine ⟨?_, ?_⟩
    · rw [← haZ_mul, ← hc_mul, ha'1, hc'1]; simp
    · rw [← hb_mul, hb'0, mul_zero]
  have hd_ne3 : d ≠ 3 := by
    intro hd3
    have ha'1 : a' = 1 := by
      have h3 : 3 * (a' : ℤ) ^ 2 ≤ 3 := by simpa [hd3] using hd_ge_3a'2
      by_contra hne
      have h2 : (2 : ℤ) ≤ (a' : ℤ) := by omega
      nlinarith only [h3, h2]
    have hb'abs : |b'| = 1 := by
      have h4 : (4 : ℤ) ∣ (3 + b' ^ 2) := by
        simpa [ha'1, hd3] using hdvd'
      have hb'range : -1 ≤ b' ∧ b' ≤ 1 := by
        rw [ha'1] at hb'_lo hb'_hi
        exact ⟨by simpa using hb'_lo, by simpa using hb'_hi⟩
      rcases (by omega : b' = -1 ∨ b' = 0 ∨ b' = 1) with h1 | h1 | h1
      · simp [h1]
      · rw [h1] at h4; norm_num at h4
      · simp [h1]
    have hb'nn : 0 ≤ b' := hbdry' (Or.inl (by rw [ha'1]; simpa using hb'abs))
    have hb'1 : b' = 1 := by
      rw [abs_of_nonneg hb'nn] at hb'abs
      exact hb'abs
    have hc'1 : c' = 1 := by
      rw [ha'1, hd3, hb'1] at hc'_eq
      norm_num at hc'_eq
      linarith only [hc'_eq]
    apply hnot3
    refine ⟨?_, ?_⟩
    · rw [← haZ_mul, ← hb_mul, ha'1, hb'1]; simp
    · rw [← hb_mul, ← hc_mul, hb'1, hc'1]
  simp only [Finset.mem_sigma, goodConductors, primReducedSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨⟨hg_pos, hg_le_sq⟩, hg2_dvd_D, hd_ne3, hd_ne4⟩, ⟨⟨ha'_pos, ha'_sq⟩, hb'_lo, hb'_hi⟩,
    hdvd', ?_⟩
  rw [hc'_div]
  exact ⟨ha'c', hbdry', hgcd1⟩

private lemma genReduced_bwd_mem (D : ℕ) (gab : Σ _g : ℕ, Σ _a : ℕ, ℤ)
    (hgab : gab ∈ (goodConductors D).sigma (fun g => primReducedSet (D / g ^ 2))) :
    let g := gab.1
    let a := g * gab.2.1
    let b := (g : ℤ) * gab.2.2
    (⟨a, b⟩ : Σ _a : ℕ, ℤ) ∈ genReducedSet D ∧
      (let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
       let g' : ℕ := Nat.gcd a (Nat.gcd b.natAbs c.toNat)
       (⟨g', ⟨a / g', b / (g' : ℤ)⟩⟩ : Σ _g : ℕ, Σ _a : ℕ, ℤ) = gab) := by
  rcases gab with ⟨g, ⟨a', b'⟩⟩
  simp only [Finset.mem_sigma, goodConductors, primReducedSet, Finset.mem_filter,
    Finset.mem_Icc] at hgab
  rcases hgab with ⟨⟨⟨hg1, _hg_sq⟩, hg2_dvd, hd_ne3, hd_ne4⟩,
    ⟨⟨ha'1, _ha'_sq⟩, hb'_lo, hb'_hi⟩, hdvd', ha'c', hbdry', hgcd1⟩
  set d : ℕ := D / g ^ 2
  have hD_mul : g ^ 2 * d = D := Nat.mul_div_cancel' hg2_dvd
  have hDZ_mul : (g : ℤ) ^ 2 * (d : ℤ) = (D : ℤ) := by exact_mod_cast hD_mul
  set c' : ℤ := ((d : ℤ) + b' ^ 2) / (4 * (a' : ℤ))
  have hc'_eq : (4 * (a' : ℤ)) * c' = (d : ℤ) + b' ^ 2 := Int.mul_ediv_cancel' hdvd'
  have hc'_pos : 0 < c' := by omega
  have hc'_toNat : (c'.toNat : ℤ) = c' := Int.toNat_of_nonneg (by omega)
  set a : ℕ := g * a'
  set b : ℤ := (g : ℤ) * b'
  set c : ℤ := (g : ℤ) * c'
  have hgZ_pos : (0 : ℤ) < (g : ℤ) := by omega
  have ha_pos : 1 ≤ a := Nat.mul_pos (by omega) (by omega)
  have hc_eq : (4 * (a : ℤ)) * c = (D : ℤ) + b ^ 2 := by
    dsimp [a, b, c]
    push_cast
    linear_combination (g : ℤ) ^ 2 * hc'_eq + hDZ_mul
  have hdvd : (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) := ⟨c, hc_eq.symm⟩
  have hc_div : ((D : ℤ) + b ^ 2) / (4 * (a : ℤ)) = c := by
    have h4a : 4 * (a : ℤ) ≠ 0 := by omega
    rw [← hc_eq, Int.mul_ediv_cancel_left _ h4a]
  have hac : (a : ℤ) ≤ c := by
    dsimp [a, c]; push_cast; exact mul_le_mul_of_nonneg_left ha'c' hgZ_pos.le
  have hb_lo : -(a : ℤ) ≤ b := by
    dsimp [a, b]; push_cast
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left hb'_lo hgZ_pos.le
  have hb_hi : b ≤ (a : ℤ) := by
    dsimp [a, b]; push_cast; exact mul_le_mul_of_nonneg_left hb'_hi hgZ_pos.le
  have ha_sq : a ≤ Nat.sqrt (D / 3) := by
    apply Nat.le_sqrt.mpr
    have h3 : 3 * (a : ℤ) ^ 2 ≤ (D : ℤ) :=
      three_sq_le_disc (by omega) hac hb_lo hb_hi hc_eq
    have h3nat : 3 * (a * a) ≤ D := by
      have : (3 * (a * a) : ℤ) ≤ (D : ℤ) := by simpa [sq, mul_assoc] using h3
      exact_mod_cast this
    omega
  have hbdry : (|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b := by
    intro hor
    have hor' : |b'| = (a' : ℤ) ∨ (a' : ℤ) = c' := by
      rcases hor with h1 | h2
      · left
        dsimp [a, b] at h1
        rw [abs_mul, abs_of_nonneg hgZ_pos.le] at h1
        push_cast at h1
        exact mul_left_cancel₀ hgZ_pos.ne' h1
      · right
        dsimp [a, c] at h2
        push_cast at h2
        exact mul_left_cancel₀ hgZ_pos.ne' h2
    have hb'_nn : 0 ≤ b' := hbdry' hor'
    dsimp [b]; exact mul_nonneg hgZ_pos.le hb'_nn
  have hnot4 : ¬ ((a : ℤ) = c ∧ b = 0) := by
    rintro ⟨hac_eq, hb0⟩
    have ha'c'_eq : (a' : ℤ) = c' := by
      dsimp [a, c] at hac_eq; push_cast at hac_eq
      exact mul_left_cancel₀ hgZ_pos.ne' hac_eq
    have hb'0 : b' = 0 := by
      dsimp [b] at hb0
      exact (mul_eq_zero.mp hb0).resolve_left hgZ_pos.ne'
    have hc'_toNat_eq : c'.toNat = a' := by
      have : (c'.toNat : ℤ) = (a' : ℤ) := by rw [hc'_toNat, ← ha'c'_eq]
      exact_mod_cast this
    have ha'1_eq : a' = 1 := by
      simpa [hb'0, hc'_toNat_eq] using hgcd1
    have hd4 : (d : ℤ) = 4 := by
      have hc'1 : c' = 1 := by rw [← ha'c'_eq, ha'1_eq]; rfl
      rw [ha'1_eq, hc'1, hb'0] at hc'_eq
      norm_num at hc'_eq
      linarith only [hc'_eq]
    exact hd_ne4 (by exact_mod_cast hd4)
  have hnot3 : ¬ ((a : ℤ) = b ∧ b = c) := by
    rintro ⟨hab_eq, hbc_eq⟩
    have ha'b'_eq : (a' : ℤ) = b' := by
      dsimp [a, b] at hab_eq; push_cast at hab_eq
      exact mul_left_cancel₀ hgZ_pos.ne' hab_eq
    have hb'c'_eq : b' = c' := by
      dsimp [b, c] at hbc_eq
      exact mul_left_cancel₀ hgZ_pos.ne' hbc_eq
    have hb'_natAbs : b'.natAbs = a' := by
      rw [← ha'b'_eq, Int.natAbs_natCast]
    have hc'_toNat_eq : c'.toNat = a' := by
      have : (c'.toNat : ℤ) = (a' : ℤ) := by rw [hc'_toNat, ← hb'c'_eq, ← ha'b'_eq]
      exact_mod_cast this
    have ha'1_eq : a' = 1 := by
      simpa [hb'_natAbs, hc'_toNat_eq] using hgcd1
    have hd3 : (d : ℤ) = 3 := by
      have hb'1 : b' = 1 := by rw [← ha'b'_eq, ha'1_eq]; rfl
      have hc'1 : c' = 1 := by rw [← hb'c'_eq, hb'1]
      rw [ha'1_eq, hb'1, hc'1] at hc'_eq
      norm_num at hc'_eq
      linarith only [hc'_eq]
    exact hd_ne3 (by exact_mod_cast hd3)
  refine ⟨?_, ?_⟩
  · simp only [genReducedSet, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
    refine ⟨⟨⟨ha_pos, ha_sq⟩, hb_lo, hb_hi⟩, hdvd, ?_⟩
    rw [hc_div]
    exact ⟨hac, hbdry, hnot4, hnot3⟩
  · have hc_toNat : c.toNat = g * c'.toNat := by
      have hc_nn : 0 ≤ c := mul_nonneg hgZ_pos.le hc'_pos.le
      have : (c.toNat : ℤ) = ((g * c'.toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hc_nn]
        push_cast
        rw [hc'_toNat]
      exact_mod_cast this
    have hb_natAbs : b.natAbs = g * b'.natAbs := by
      dsimp [b]; rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hgcd_g : Nat.gcd a (Nat.gcd b.natAbs c.toNat) = g := by
      dsimp only [a]
      rw [hb_natAbs, hc_toNat, gcd_mul_triple, hgcd1, mul_one]
    dsimp only
    rw [hc_div, hgcd_g]
    have ha_back : a / g = a' := Nat.mul_div_cancel_left a' (by omega)
    have hb_back : b / (g : ℤ) = b' := Int.mul_ediv_cancel_left b' hgZ_pos.ne'
    rw [ha_back, hb_back]

private lemma card_genReducedSet_eq_sum_prim (D : ℕ) (hD : 0 < D) :
    (genReducedSet D).card = ∑ g ∈ goodConductors D, (primReducedSet (D / g ^ 2)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun ab _ =>
      let c : ℤ := ((D : ℤ) + ab.2 ^ 2) / (4 * (ab.1 : ℤ))
      let g : ℕ := Nat.gcd ab.1 (Nat.gcd ab.2.natAbs c.toNat)
      (⟨g, ⟨ab.1 / g, ab.2 / (g : ℤ)⟩⟩ : Σ _g : ℕ, Σ _a : ℕ, ℤ))
    (fun ab hab => genReduced_fwd_mem D hD ab hab) ?_ ?_
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
    set c1 : ℤ := ((D : ℤ) + b1 ^ 2) / (4 * (a1 : ℤ))
    set c2 : ℤ := ((D : ℤ) + b2 ^ 2) / (4 * (a2 : ℤ))
    set g1 : ℕ := Nat.gcd a1 (Nat.gcd b1.natAbs c1.toNat)
    set g2 : ℕ := Nat.gcd a2 (Nat.gcd b2.natAbs c2.toNat)
    have hg_eq : g1 = g2 := by
      have := congrArg Sigma.fst heq
      simpa [g1, g2, c1, c2] using this
    have hsnd : (⟨a1 / g1, b1 / (g1 : ℤ)⟩ : Σ _a : ℕ, ℤ) = ⟨a2 / g2, b2 / (g2 : ℤ)⟩ := by
      have := congrArg Sigma.snd heq
      simpa [g1, g2, c1, c2] using this
    have ha_div : a1 / g1 = a2 / g2 := congrArg Sigma.fst hsnd
    have hb_div : b1 / (g1 : ℤ) = b2 / (g2 : ℤ) := congrArg Sigma.snd hsnd
    have ha1_eq : g1 * (a1 / g1) = a1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have ha2_eq : g2 * (a2 / g2) = a2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hb1_eq : (g1 : ℤ) * (b1 / (g1 : ℤ)) = b1 :=
      Int.mul_ediv_cancel'
        (int_dvd_of_nat_dvd_natAbs (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
    have hb2_eq : (g2 : ℤ) * (b2 / (g2 : ℤ)) = b2 :=
      Int.mul_ediv_cancel'
        (int_dvd_of_nat_dvd_natAbs (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
    have ha_eq : a1 = a2 := by rw [← ha1_eq, ← ha2_eq, ha_div, hg_eq]
    have hb_eq : b1 = b2 := by rw [← hb1_eq, ← hb2_eq, hb_div, hg_eq]
    subst ha_eq; subst hb_eq; rfl
  · intro gab hgab
    obtain ⟨hmem, hback⟩ := genReduced_bwd_mem D gab hgab
    exact ⟨⟨gab.1 * gab.2.1, (gab.1 : ℤ) * gab.2.2⟩, hmem, hback⟩

end Helpers

/-- Integrality of Hilbert class polynomials: for every positive `d`, the monic complex polynomial
whose roots are the `j`-invariants of primitive reduced binary quadratic forms of discriminant `-d`
comes from a polynomial in `ℤ[X]`. -/
def H1 : Prop :=
  let jInv : UpperHalfPlane → ℂ := fun z => ModularForm.E₄ z ^ 3 / ModularForm.discriminant z
  ∀ d : ℕ, 0 < d →
    ∃ H : Polynomial ℤ,
      H.map (Int.castRingHom ℂ) =
        ∏ ab ∈ ((Finset.Icc 1 (Nat.sqrt (d / 3))).sigma fun a =>
            Finset.Icc (-(a : ℤ)) (a : ℤ)).filter (fun ab =>
              (4 * (ab.1 : ℤ)) ∣ ((d : ℤ) + ab.2 ^ 2) ∧
                let c : ℤ := ((d : ℤ) + ab.2 ^ 2) / (4 * (ab.1 : ℤ))
                (ab.1 : ℤ) ≤ c ∧ ((|ab.2| = (ab.1 : ℤ) ∨ (ab.1 : ℤ) = c) → 0 ≤ ab.2) ∧
                  Nat.gcd ab.1 (Nat.gcd ab.2.natAbs c.toNat) = 1),
          (Polynomial.X - Polynomial.C (jInv (UpperHalfPlane.ofComplex
            ((-(ab.2 : ℂ) + (Real.sqrt d : ℂ) * Complex.I) / (2 * (ab.1 : ℂ))))))

/-- Deuring reduction: for prime `p >= 5`, `|K| = p ^ (m + 1)`, ordinary trace `t`
(`t^2 <= 4*q`, `p ∤ t`), `D = 4*q - t^2`, and every valid conductor `g` (`g^2 | D`,
`D / g^2 != 3, 4`), the integer Hilbert class polynomial `H_{-D/g^2}` splits completely over `K`,
and every root `j in K` satisfies `j != 0`, `j != 1728`, and canonical Weierstrass trace `±t`. -/
def H2 : Prop :=
  let hilbertPolyC : ℕ → Polynomial ℂ := fun d =>
    ∏ ab ∈ ((Finset.Icc 1 (Nat.sqrt (d / 3))).sigma fun a =>
        Finset.Icc (-(a : ℤ)) (a : ℤ)).filter (fun ab =>
          (4 * (ab.1 : ℤ)) ∣ ((d : ℤ) + ab.2 ^ 2) ∧
            let c : ℤ := ((d : ℤ) + ab.2 ^ 2) / (4 * (ab.1 : ℤ))
            (ab.1 : ℤ) ≤ c ∧ ((|ab.2| = (ab.1 : ℤ) ∨ (ab.1 : ℤ) = c) → 0 ≤ ab.2) ∧
              Nat.gcd ab.1 (Nat.gcd ab.2.natAbs c.toNat) = 1),
      (Polynomial.X - Polynomial.C (
        (ModularForm.E₄ (UpperHalfPlane.ofComplex
          ((-(ab.2 : ℂ) + (Real.sqrt d : ℂ) * Complex.I) / (2 * (ab.1 : ℂ)))) ^ 3) /
        ModularForm.discriminant (UpperHalfPlane.ofComplex
          ((-(ab.2 : ℂ) + (Real.sqrt d : ℂ) * Complex.I) / (2 * (ab.1 : ℂ))))))
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    ∀ t : ℤ, t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) → ¬ ((p : ℤ) ∣ t) →
      let D : ℕ := (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat
      ∀ g : ℕ, 1 ≤ g → g ^ 2 ∣ D → D / g ^ 2 ≠ 3 → D / g ^ 2 ≠ 4 →
        ∀ H : Polynomial ℤ, H.map (Int.castRingHom ℂ) = hilbertPolyC (D / g ^ 2) →
          (H.map (Int.castRingHom K)).Splits ∧
            ∀ j : K, (H.map (Int.castRingHom K)).IsRoot j →
              j ≠ 0 ∧ j ≠ (1728 : K) ∧
                ((p ^ (m + 1) : ℤ) -
                  (((Finset.univ : Finset (K × K)).filter
                    (fun xy => xy.2 ^ 2 =
                      xy.1 ^ 3 + (3 : K) * j * ((1728 : K) - j) * xy.1 +
                        (2 : K) * j * ((1728 : K) - j) ^ 2)).card : ℤ)) ^ 2 = t ^ 2

/-- Uniqueness of canonical lift and endomorphism ring: for `p >= 5`, `|K| = p ^ (m + 1)`,
ordinary trace `t`, and `D = 4*q - t^2`, each reduced Hilbert class polynomial `H_{-D/g^2} mod p`
has no repeated roots in `K`, and distinct conductors `g1 != g2` share no common root in `K`. -/
def H3 : Prop :=
  let hilbertPolyC : ℕ → Polynomial ℂ := fun d =>
    ∏ ab ∈ ((Finset.Icc 1 (Nat.sqrt (d / 3))).sigma fun a =>
        Finset.Icc (-(a : ℤ)) (a : ℤ)).filter (fun ab =>
          (4 * (ab.1 : ℤ)) ∣ ((d : ℤ) + ab.2 ^ 2) ∧
            let c : ℤ := ((d : ℤ) + ab.2 ^ 2) / (4 * (ab.1 : ℤ))
            (ab.1 : ℤ) ≤ c ∧ ((|ab.2| = (ab.1 : ℤ) ∨ (ab.1 : ℤ) = c) → 0 ≤ ab.2) ∧
              Nat.gcd ab.1 (Nat.gcd ab.2.natAbs c.toNat) = 1),
      (Polynomial.X - Polynomial.C (
        (ModularForm.E₄ (UpperHalfPlane.ofComplex
          ((-(ab.2 : ℂ) + (Real.sqrt d : ℂ) * Complex.I) / (2 * (ab.1 : ℂ)))) ^ 3) /
        ModularForm.discriminant (UpperHalfPlane.ofComplex
          ((-(ab.2 : ℂ) + (Real.sqrt d : ℂ) * Complex.I) / (2 * (ab.1 : ℂ))))))
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    ∀ t : ℤ, t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) → ¬ ((p : ℤ) ∣ t) →
      let D : ℕ := (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat
      (∀ g : ℕ, 1 ≤ g → g ^ 2 ∣ D → D / g ^ 2 ≠ 3 → D / g ^ 2 ≠ 4 →
        ∀ H : Polynomial ℤ, H.map (Int.castRingHom ℂ) = hilbertPolyC (D / g ^ 2) →
          (H.map (Int.castRingHom K)).roots.Nodup) ∧
      (∀ g₁ g₂ : ℕ, 1 ≤ g₁ → 1 ≤ g₂ → g₁ ≠ g₂ → g₁ ^ 2 ∣ D → g₂ ^ 2 ∣ D →
        D / g₁ ^ 2 ≠ 3 → D / g₁ ^ 2 ≠ 4 → D / g₂ ^ 2 ≠ 3 → D / g₂ ^ 2 ≠ 4 →
        ∀ H₁ H₂ : Polynomial ℤ,
          H₁.map (Int.castRingHom ℂ) = hilbertPolyC (D / g₁ ^ 2) →
          H₂.map (Int.castRingHom ℂ) = hilbertPolyC (D / g₂ ^ 2) →
          ∀ j : K, ¬ ((H₁.map (Int.castRingHom K)).IsRoot j ∧
            (H₂.map (Int.castRingHom K)).IsRoot j))

/-- Deuring lifting: every generic `j in K \ {0, 1728}` whose canonical Weierstrass curve has
ordinary trace `±t` (`p ∤ t`) is a root of the reduced Hilbert class polynomial `H_{-D/g^2} mod p`
for some valid conductor `g` (`g^2 | D`, `D / g^2 != 3, 4`). -/
def H4 : Prop :=
  let hilbertPolyC : ℕ → Polynomial ℂ := fun d =>
    ∏ ab ∈ ((Finset.Icc 1 (Nat.sqrt (d / 3))).sigma fun a =>
        Finset.Icc (-(a : ℤ)) (a : ℤ)).filter (fun ab =>
          (4 * (ab.1 : ℤ)) ∣ ((d : ℤ) + ab.2 ^ 2) ∧
            let c : ℤ := ((d : ℤ) + ab.2 ^ 2) / (4 * (ab.1 : ℤ))
            (ab.1 : ℤ) ≤ c ∧ ((|ab.2| = (ab.1 : ℤ) ∨ (ab.1 : ℤ) = c) → 0 ≤ ab.2) ∧
              Nat.gcd ab.1 (Nat.gcd ab.2.natAbs c.toNat) = 1),
      (Polynomial.X - Polynomial.C (
        (ModularForm.E₄ (UpperHalfPlane.ofComplex
          ((-(ab.2 : ℂ) + (Real.sqrt d : ℂ) * Complex.I) / (2 * (ab.1 : ℂ)))) ^ 3) /
        ModularForm.discriminant (UpperHalfPlane.ofComplex
          ((-(ab.2 : ℂ) + (Real.sqrt d : ℂ) * Complex.I) / (2 * (ab.1 : ℂ))))))
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    ∀ t : ℤ, t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) → ¬ ((p : ℤ) ∣ t) →
      let D : ℕ := (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat
      ∀ j : K, j ≠ 0 → j ≠ (1728 : K) →
        ((p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 =
              xy.1 ^ 3 + (3 : K) * j * ((1728 : K) - j) * xy.1 +
                (2 : K) * j * ((1728 : K) - j) ^ 2)).card : ℤ)) ^ 2 = t ^ 2 →
        ∃ g : ℕ, 1 ≤ g ∧ g ^ 2 ∣ D ∧ D / g ^ 2 ≠ 3 ∧ D / g ^ 2 ≠ 4 ∧
          ∀ H : Polynomial ℤ, H.map (Int.castRingHom ℂ) = hilbertPolyC (D / g ^ 2) →
            (H.map (Int.castRingHom K)).IsRoot j

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro hInt hSplit hUniq hLift
  unfold OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3
  intro p hp hp5 m K _ _ hcard
  dsimp only
  intro t htsq htndvd
  let _ : DecidableEq K := Classical.decEq K
  have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
  have hD_pos_int : 0 < 4 * (p ^ (m + 1) : ℤ) - t ^ 2 := by
    by_contra hle
    have heq : t ^ 2 = 4 * (p ^ (m + 1) : ℤ) := by omega
    have hpdvd : (p : ℤ) ∣ t ^ 2 := by
      refine ⟨4 * (p ^ m : ℤ), ?_⟩
      rw [heq]
      ring
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_nat
    exact htndvd (hp_int.dvd_of_dvd_pow hpdvd)
  set D : ℕ := (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat
  have hD_cast : (D : ℤ) = 4 * (p ^ (m + 1) : ℤ) - t ^ 2 :=
    Int.toNat_of_nonneg (by omega)
  have hD_pos : 0 < D := by omega
  set S_t : Finset K :=
    (Finset.univ : Finset K).filter (fun j => j ≠ 0 ∧ j ≠ (1728 : K) ∧
      ((p ^ (m + 1) : ℤ) -
        (((Finset.univ : Finset (K × K)).filter
          (fun xy => xy.2 ^ 2 =
            xy.1 ^ 3 + (3 : K) * j * ((1728 : K) - j) * xy.1 +
              (2 : K) * j * ((1728 : K) - j) ^ 2)).card : ℤ)) ^ 2 = t ^ 2)
  have hInt' : ∀ d : ℕ, 0 < d → ∃ H : Polynomial ℤ, H.map (Int.castRingHom ℂ) = hilbertPolyC d :=
    hInt
  let H_of : ℕ → Polynomial ℤ := fun g =>
    if h : 0 < D / g ^ 2 then Classical.choose (hInt' (D / g ^ 2) h) else 1
  have hH_spec : ∀ g ∈ goodConductors D,
      (H_of g).map (Int.castRingHom ℂ) = hilbertPolyC (D / g ^ 2) := by
    intro g hg
    simp only [goodConductors, Finset.mem_filter, Finset.mem_Icc] at hg
    have hd_pos : 0 < D / g ^ 2 := Nat.div_pos (Nat.le_of_dvd hD_pos hg.2.1) (pow_pos (by omega) 2)
    dsimp only [H_of]
    rw [dif_pos hd_pos]
    exact Classical.choose_spec (hInt' (D / g ^ 2) hd_pos)
  let P_of : ℕ → Polynomial K := fun g => (H_of g).map (Int.castRingHom K)
  have hP_ne : ∀ g ∈ goodConductors D, P_of g ≠ 0 := fun g hg =>
    (map_monic_natDegree (K := K) (hH_spec g hg)).1.ne_zero
  have hP_deg : ∀ g ∈ goodConductors D, (P_of g).natDegree = (primReducedSet (D / g ^ 2)).card :=
    fun g hg => (map_monic_natDegree (K := K) (hH_spec g hg)).2
  have hUniq_pair := hUniq p hp hp5 m K hcard t htsq htndvd
  have hbiUnion : S_t = (goodConductors D).biUnion (fun g => (P_of g).roots.toFinset) := by
    ext j
    simp only [Finset.mem_biUnion, Multiset.mem_toFinset]
    constructor
    · intro hj
      simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨g, hg1, hg2, hd3, hd4, hroot⟩ :=
        hLift p hp hp5 m K hcard t htsq htndvd j hj.1 hj.2.1 hj.2.2
      have hg_sq : g ≤ Nat.sqrt D := by
        apply Nat.le_sqrt.mpr
        have : g ^ 2 ≤ D := Nat.le_of_dvd hD_pos hg2
        simpa [sq] using this
      have hg_mem : g ∈ goodConductors D := by
        simp only [goodConductors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hg1, hg_sq⟩, hg2, hd3, hd4⟩
      refine ⟨g, hg_mem, ?_⟩
      rw [Polynomial.mem_roots (hP_ne g hg_mem)]
      exact hroot (H_of g) (hH_spec g hg_mem)
    · rintro ⟨g, hg_mem, hjroot⟩
      rw [Polynomial.mem_roots (hP_ne g hg_mem)] at hjroot
      simp only [goodConductors, Finset.mem_filter, Finset.mem_Icc] at hg_mem
      have hsp := hSplit p hp hp5 m K hcard t htsq htndvd g hg_mem.1.1 hg_mem.2.1
        hg_mem.2.2.1 hg_mem.2.2.2 (H_of g) (hH_spec g (by
          simp only [goodConductors, Finset.mem_filter, Finset.mem_Icc]
          exact hg_mem))
      have hjprop := hsp.2 j hjroot
      simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hjprop
  have hdisj : Set.PairwiseDisjoint (goodConductors D : Set ℕ)
      (fun g => (P_of g).roots.toFinset) := by
    intro g₁ hg₁ g₂ hg₂ hne
    rw [Finset.mem_coe] at hg₁ hg₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne g₁ hg₁)] at hj₁
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne g₂ hg₂)] at hj₂
    have hg₁' := hg₁
    have hg₂' := hg₂
    simp only [goodConductors, Finset.mem_filter, Finset.mem_Icc] at hg₁' hg₂'
    exact hUniq_pair.2 g₁ g₂ hg₁'.1.1 hg₂'.1.1 hne hg₁'.2.1 hg₂'.2.1
      hg₁'.2.2.1 hg₁'.2.2.2 hg₂'.2.2.1 hg₂'.2.2.2
      (H_of g₁) (H_of g₂) (hH_spec g₁ hg₁) (hH_spec g₂ hg₂) j ⟨hj₁, hj₂⟩
  have hcard_each : ∀ g ∈ goodConductors D,
      (P_of g).roots.toFinset.card = (primReducedSet (D / g ^ 2)).card := by
    intro g hg
    have hg' := hg
    simp only [goodConductors, Finset.mem_filter, Finset.mem_Icc] at hg'
    have hsp := (hSplit p hp hp5 m K hcard t htsq htndvd g hg'.1.1 hg'.2.1
      hg'.2.2.1 hg'.2.2.2 (H_of g) (hH_spec g hg)).1
    have hnodup := hUniq_pair.1 g hg'.1.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2 (H_of g) (hH_spec g hg)
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hP_deg g hg]
  change S_t.card = _
  rw [hbiUnion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_each,
    ← card_genReducedSet_eq_sum_prim D hD_pos, ← rhs_sum_eq_card_genReducedSet D]

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
