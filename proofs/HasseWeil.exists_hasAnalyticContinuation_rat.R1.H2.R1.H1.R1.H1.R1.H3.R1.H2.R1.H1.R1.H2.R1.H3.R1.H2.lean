import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Central character of a real quadratic theta series

Detect inert primes by the discriminant of an integral basis.
Multiplicativity extends the resulting formula to positive integers
coprime to the level. Passing to a negative generator changes the
sign modulo three but leaves its principal ideal unchanged.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4a7fee97e6d5defd2240b90acc3c3c2e8223519f/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.lean

namespace RealHecke

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

namespace RealCentralChar

open NumberField
open scoped Classical

set_option maxHeartbeats 1600000 in
private lemma exists_one_omega_basis (F : Subfield ℂ) [NumberField F]
    (hrank : Module.finrank ℚ F = 2) :
    ∃ (b : Module.Basis (Fin 2) ℤ (𝓞 F)) (s t : ℤ),
      b 0 = 1 ∧ (b 1) ^ 2 = s • b 1 + t • 1 ∧ NumberField.discr F = s ^ 2 + 4 * t := by
  let b0 := NumberField.RingOfIntegers.basis F
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hrank]
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let B : Module.Basis (Fin 2) ℤ (𝓞 F) := b0.reindex e
  let r0 : ℤ := B.repr 1 0
  let r1 : ℤ := B.repr 1 1
  have h1_eq : (1 : 𝓞 F) = r0 • B 0 + r1 • B 1 := by
    have hsum := (B.sum_repr 1).symm
    rwa [Fin.sum_univ_two] at hsum
  have hgcd : Int.gcd r0 r1 = 1 := by
    set g : ℕ := Int.gcd r0 r1
    have hg0 : (g : ℤ) ∣ r0 := Int.gcd_dvd_left r0 r1
    have hg1 : (g : ℤ) ∣ r1 := Int.gcd_dvd_right r0 r1
    obtain ⟨q0, hq0⟩ := hg0
    obtain ⟨q1, hq1⟩ := hg1
    let y : 𝓞 F := q0 • B 0 + q1 • B 1
    have h1y : (g : 𝓞 F) * y = 1 := by
      have hsmul : (g : ℤ) • y = 1 := by
        calc
          (g : ℤ) • y = ((g : ℤ) * q0) • B 0 + ((g : ℤ) * q1) • B 1 := by
            simp only [y, smul_add, smul_smul]
          _ = r0 • B 0 + r1 • B 1 := by rw [← hq0, ← hq1]
          _ = 1 := h1_eq.symm
      simpa [zsmul_eq_mul] using hsmul
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at h1y
      exact zero_ne_one h1y
    have h1_coe : ((g : ℤ) : F) * (y : F) = 1 := by
      exact_mod_cast h1y
    have hy_eq : (y : F) = ((g : ℤ) : F)⁻¹ := by
      have hgF : ((g : ℤ) : F) ≠ 0 := by exact_mod_cast hg_ne
      exact eq_inv_of_mul_eq_one_right h1_coe
    have hint_inv : IsIntegral ℤ (((g : ℚ)⁻¹ : ℚ)) := by
      have hy_int : IsIntegral ℤ (y : F) := y.2
      rw [hy_eq] at hy_int
      have hmap : algebraMap ℚ F ((g : ℚ)⁻¹) = ((g : ℤ) : F)⁻¹ := by
        simp [map_inv₀]
      rw [← hmap] at hy_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hy_int
    have hrat_int : ∃ k : ℤ, (k : ℚ) = (g : ℚ)⁻¹ :=
      IsIntegrallyClosed.isIntegral_iff.mp hint_inv
    obtain ⟨k, hk⟩ := hrat_int
    have hgk : (g : ℤ) * k = 1 := by
      have hq : ((g : ℤ) : ℚ) * (k : ℚ) = 1 := by
        rw [hk, Int.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hg_ne)]
      exact_mod_cast hq
    have hdvd1 : g ∣ 1 := by
      have : (g : ℤ) ∣ 1 := ⟨k, hgk.symm⟩
      exact Int.ofNat_dvd.mp this
    exact Nat.dvd_one.mp hdvd1
  have hbez : r0 * Int.gcdA r0 r1 + r1 * Int.gcdB r0 r1 = 1 := by
    have h := Int.gcd_eq_gcd_ab r0 r1
    rw [hgcd, Nat.cast_one] at h
    exact h.symm
  let u : ℤ := -(Int.gcdB r0 r1)
  let v : ℤ := Int.gcdA r0 r1
  have hdet : r0 * v - r1 * u = 1 := by
    dsimp only [u, v]
    linear_combination hbez
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![r0, u; r1, v]
  have hPdet : P.det = 1 := by
    rw [Matrix.det_fin_two]
    simpa [P, mul_comm] using hdet
  have hPunit : IsUnit P.det := hPdet.symm ▸ isUnit_one
  let b : Module.Basis (Fin 2) ℤ (𝓞 F) := B.map (Matrix.toLinearEquiv B P hPunit)
  have hb0 : b 0 = 1 := by
    change Matrix.toLin B B P (B 0) = 1
    rw [Matrix.toLin_self, Fin.sum_univ_two]
    simpa [P] using h1_eq.symm
  let s : ℤ := b.repr ((b 1) ^ 2) 1
  let t : ℤ := b.repr ((b 1) ^ 2) 0
  have hω2 : (b 1) ^ 2 = s • b 1 + t • 1 := by
    have hsum := (b.sum_repr ((b 1) ^ 2)).symm
    rw [Fin.sum_univ_two, hb0] at hsum
    rw [add_comm] at hsum
    exact hsum
  have hdiscr : NumberField.discr F = s ^ 2 + 4 * t := by
    rw [← NumberField.discr_eq_discr F b, Algebra.discr_def, Matrix.det_fin_two]
    have htr : ∀ x : 𝓞 F, Algebra.trace ℤ (𝓞 F) x =
        b.repr (x * b 0) 0 + b.repr (x * b 1) 1 := by
      intro x
      rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
      rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
    have htr1 : Algebra.trace ℤ (𝓞 F) 1 = 2 := by
      rw [htr, one_mul, one_mul, b.repr_self, b.repr_self]
      norm_num
    have htrω : Algebra.trace ℤ (𝓞 F) (b 1) = s := by
      rw [htr, hb0, mul_one, b.repr_self, ← sq,
        Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), zero_add]
    have h00 : Algebra.traceMatrix ℤ b 0 0 = 2 := by
      change Algebra.trace ℤ (𝓞 F) (b 0 * b 0) = 2
      rw [hb0, one_mul, htr1]
    have h01 : Algebra.traceMatrix ℤ b 0 1 = s := by
      change Algebra.trace ℤ (𝓞 F) (b 0 * b 1) = s
      rw [hb0, one_mul, htrω]
    have h10 : Algebra.traceMatrix ℤ b 1 0 = s := by
      change Algebra.trace ℤ (𝓞 F) (b 1 * b 0) = s
      rw [hb0, mul_one, htrω]
    have h11 : Algebra.traceMatrix ℤ b 1 1 = s ^ 2 + 2 * t := by
      change Algebra.trace ℤ (𝓞 F) (b 1 * b 1) = s ^ 2 + 2 * t
      rw [← sq, hω2, map_add, map_zsmul, map_zsmul, htr1, htrω, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [h00, h01, h10, h11]
    ring
  exact ⟨b, s, t, hb0, hω2, hdiscr⟩

set_option maxHeartbeats 1600000 in
private lemma jacobiSym_discr_prime_eq (F : Subfield ℂ) [NumberField F]
    (hrank : Module.finrank ℚ F = 2) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : ¬ p ∣ (NumberField.discr F).natAbs) :
    jacobiSym (NumberField.discr F) p =
      if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℤ) else 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, s, t, hb0, hω2, hdiscr⟩ := exists_one_omega_basis F hrank
  set ω : 𝓞 F := b 1
  have hrepr : ∀ x : 𝓞 F, x = (b.repr x 0 : 𝓞 F) + (b.repr x 1 : 𝓞 F) * ω := by
    intro x
    have hsum := (b.sum_repr x).symm
    rw [Fin.sum_univ_two, hb0] at hsum
    simpa [ω, zsmul_eq_mul] using hsum
  have hmem_span : ∀ x : 𝓞 F, x ∈ Ideal.span {(p : 𝓞 F)} ↔
      (p : ℤ) ∣ b.repr x 0 ∧ (p : ℤ) ∣ b.repr x 1 := by
    intro x
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      have hy : (p : 𝓞 F) * y = (p : ℤ) • y := by simp [zsmul_eq_mul]
      rw [hy, map_zsmul]
      exact ⟨⟨b.repr y 0, rfl⟩, ⟨b.repr y 1, rfl⟩⟩
    · rintro ⟨⟨q0, hq0⟩, ⟨q1, hq1⟩⟩
      refine ⟨q0 • b 0 + q1 • b 1, ?_⟩
      have h1 : (p : 𝓞 F) * (q0 • b 0 + q1 • b 1) = (p : ℤ) • (q0 • b 0 + q1 • b 1) := by
        simp only [zsmul_eq_mul, Int.cast_natCast]
      rw [h1, smul_add, smul_smul, smul_smul, ← hq0, ← hq1]
      simpa only [Fin.sum_univ_two] using (b.sum_repr x).symm
  have hmul_coord : ∀ x y : 𝓞 F,
      b.repr (x * y) 0 = b.repr x 0 * b.repr y 0 + t * b.repr x 1 * b.repr y 1 ∧
      b.repr (x * y) 1 =
        b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0 + s * b.repr x 1 * b.repr y 1 := by
    intro x y
    have hxy : x * y =
        (b.repr x 0 * b.repr y 0 + t * b.repr x 1 * b.repr y 1) • b 0 +
        (b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0 + s * b.repr x 1 * b.repr y 1) • b 1 := by
      conv_lhs => rw [hrepr x, hrepr y]
      have hω2' : ω * ω = (s : 𝓞 F) * ω + (t : 𝓞 F) := by
        rw [← sq]
        simpa [ω, zsmul_eq_mul] using hω2
      rw [hb0]
      simp only [zsmul_eq_mul, mul_one, Int.cast_add, Int.cast_mul]
      calc
        ((b.repr x 0 : 𝓞 F) + (b.repr x 1 : 𝓞 F) * ω) *
            ((b.repr y 0 : 𝓞 F) + (b.repr y 1 : 𝓞 F) * ω)
          = (b.repr x 0 : 𝓞 F) * (b.repr y 0 : 𝓞 F) +
            ((b.repr x 0 : 𝓞 F) * (b.repr y 1 : 𝓞 F) + (b.repr x 1 : 𝓞 F) * (b.repr y 0 : 𝓞 F)) * ω +
            (b.repr x 1 : 𝓞 F) * (b.repr y 1 : 𝓞 F) * (ω * ω) := by ring
        _ = (b.repr x 0 : 𝓞 F) * (b.repr y 0 : 𝓞 F) +
            ((b.repr x 0 : 𝓞 F) * (b.repr y 1 : 𝓞 F) + (b.repr x 1 : 𝓞 F) * (b.repr y 0 : 𝓞 F)) * ω +
            (b.repr x 1 : 𝓞 F) * (b.repr y 1 : 𝓞 F) * ((s : 𝓞 F) * ω + (t : 𝓞 F)) := by rw [hω2']
        _ = ((b.repr x 0 : 𝓞 F) * (b.repr y 0 : 𝓞 F) +
              (t : 𝓞 F) * (b.repr x 1 : 𝓞 F) * (b.repr y 1 : 𝓞 F)) +
            ((b.repr x 0 : 𝓞 F) * (b.repr y 1 : 𝓞 F) + (b.repr x 1 : 𝓞 F) * (b.repr y 0 : 𝓞 F) +
              (s : 𝓞 F) * (b.repr x 1 : 𝓞 F) * (b.repr y 1 : 𝓞 F)) * ω := by ring
    rw [hxy]
    constructor
    · simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, b.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne' (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero]
    · simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, b.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne' (show (0 : Fin 2) ≠ 1 by decide), mul_one, mul_zero, zero_add]
  have hp_ne_zero : (NumberField.discr F : ZMod p) ≠ 0 := by
    intro h0
    have hd : ((p : ℤ) ∣ NumberField.discr F) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    exact hpd (Int.ofNat_dvd_left.mp hd)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (le_antisymm hle hge)
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  by_cases hsq : IsSquare (NumberField.discr F : ZMod p)
  · have hleg : legendreSym p (NumberField.discr F) = 1 :=
      (legendreSym.eq_one_iff p hp_ne_zero).mpr hsq
    have hnot_prime : ¬ (Ideal.span {(p : 𝓞 F)}).IsPrime := by
      intro hpr
      obtain ⟨r, hr⟩ := hsq
      have hr' : r ^ 2 = (s : ZMod p) ^ 2 + 4 * (t : ZMod p) := by
        rw [sq, ← hr, hdiscr]; push_cast; ring
      let z0 : ZMod p := (r - (s : ZMod p)) * (2 : ZMod p)⁻¹
      let z1 : ZMod p := (-r - (s : ZMod p)) * (2 : ZMod p)⁻¹
      let a0 : ℤ := z0.val
      let a1 : ℤ := z1.val
      have ha0 : (a0 : ZMod p) = z0 := by simp [a0]
      have ha1 : (a1 : ZMod p) = z1 := by simp [a1]
      let α : 𝓞 F := a0 • b 0 + (1 : ℤ) • b 1
      let β : 𝓞 F := a1 • b 0 + (1 : ℤ) • b 1
      have hcoord (a : ℤ) :
          b.repr (a • b 0 + (1 : ℤ) • b 1) 0 = a ∧
          b.repr (a • b 0 + (1 : ℤ) • b 1) 1 = 1 := by
        constructor <;> simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
          Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          mul_one, mul_zero, add_zero, zero_add]
      have hα0 : b.repr α 0 = a0 := (hcoord a0).1
      have hα1 : b.repr α 1 = 1 := (hcoord a0).2
      have hβ0 : b.repr β 0 = a1 := (hcoord a1).1
      have hβ1 : b.repr β 1 = 1 := (hcoord a1).2
      have hprod_mem : α * β ∈ Ideal.span {(p : 𝓞 F)} := by
        rw [hmem_span]
        obtain ⟨hc0, hc1⟩ := hmul_coord α β
        rw [hc0, hc1, hα0, hα1, hβ0, hβ1]
        constructor
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ha0, ha1]
          dsimp only [z0, z1]
          have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
          calc
            (r - ↑s) * 2⁻¹ * ((-r - ↑s) * 2⁻¹) + ↑t * 1 * 1
              = ((↑s ^ 2 - r ^ 2) + 4 * ↑t) * (2⁻¹ * 2⁻¹) +
                ↑t * (1 - (2 * 2⁻¹) * (2 * 2⁻¹)) := by rw [h4]; ring
            _ = 0 := by rw [hr', h2inv]; ring
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ha0, ha1]
          dsimp only [z0, z1]
          have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          calc
            (r - ↑s) * 2⁻¹ * 1 + 1 * ((-r - ↑s) * 2⁻¹) + ↑s * 1 * 1
              = ↑s * (1 - 2 * 2⁻¹) := by ring
            _ = 0 := by rw [h2inv]; ring
      rcases hpr.mem_or_mem hprod_mem with hαm | hβm
      · have h1 := ((hmem_span α).mp hαm).2
        rw [hα1] at h1
        exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
      · have h1 := ((hmem_span β).mp hβm).2
        rw [hβ1] at h1
        exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
    rw [hleg, if_neg hnot_prime]
  · have hleg : legendreSym p (NumberField.discr F) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr hsq
    have hprime : (Ideal.span {(p : 𝓞 F)}).IsPrime := by
      refine ⟨?_, ?_⟩
      · intro htop
        have h1mem : (1 : 𝓞 F) ∈ Ideal.span {(p : 𝓞 F)} := htop ▸ Submodule.mem_top
        have h0 := ((hmem_span 1).mp h1mem).1
        rw [← hb0, b.repr_self] at h0
        simp only [Finsupp.single_eq_same] at h0
        exact hp.not_dvd_one (Int.ofNat_dvd.mp h0)
      · intro x y hxy
        have hxy_c := (hmem_span (x * y)).mp hxy
        obtain ⟨hc0, hc1⟩ := hmul_coord x y
        let a1 : ZMod p := (b.repr x 0 : ZMod p)
        let b1 : ZMod p := (b.repr x 1 : ZMod p)
        let a2 : ZMod p := (b.repr y 0 : ZMod p)
        let b2 : ZMod p := (b.repr y 1 : ZMod p)
        have hz0 : a1 * a2 + (t : ZMod p) * b1 * b2 = 0 := by
          have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hxy_c.1
          rw [hc0] at h
          simpa [a1, b1, a2, b2] using h
        have hz1 : a1 * b2 + b1 * a2 + (s : ZMod p) * b1 * b2 = 0 := by
          have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hxy_c.2
          rw [hc1] at h
          simpa [a1, b1, a2, b2] using h
        have hnorm_prod :
            (a1 ^ 2 + (s : ZMod p) * a1 * b1 - (t : ZMod p) * b1 ^ 2) *
              (a2 ^ 2 + (s : ZMod p) * a2 * b2 - (t : ZMod p) * b2 ^ 2) = 0 := by
          have hid :
              (a1 * a2 + (t : ZMod p) * b1 * b2) ^ 2 +
                (s : ZMod p) * (a1 * a2 + (t : ZMod p) * b1 * b2) *
                  (a1 * b2 + b1 * a2 + (s : ZMod p) * b1 * b2) -
                (t : ZMod p) * (a1 * b2 + b1 * a2 + (s : ZMod p) * b1 * b2) ^ 2 =
              (a1 ^ 2 + (s : ZMod p) * a1 * b1 - (t : ZMod p) * b1 ^ 2) *
                (a2 ^ 2 + (s : ZMod p) * a2 * b2 - (t : ZMod p) * b2 ^ 2) := by ring
          rw [← hid, hz0, hz1]
          ring
        have hnorm_zero : ∀ u v : ZMod p,
            u ^ 2 + (s : ZMod p) * u * v - (t : ZMod p) * v ^ 2 = 0 → u = 0 ∧ v = 0 := by
          intro u v huv
          have h4 : (2 * u + (s : ZMod p) * v) ^ 2 =
              ((s : ZMod p) ^ 2 + 4 * (t : ZMod p)) * v ^ 2 := by
            linear_combination 4 * huv
          have hdis : (2 * u + (s : ZMod p) * v) ^ 2 -
              (NumberField.discr F : ZMod p) * v ^ 2 = 0 := by
            rw [hdiscr]
            push_cast
            exact sub_eq_zero.mpr h4
          obtain ⟨he, hv⟩ := legendreSym.eq_zero_mod_of_eq_neg_one hleg hdis
          rw [hv, mul_zero, add_zero] at he
          exact ⟨(mul_eq_zero.mp he).resolve_left h2ne, hv⟩
        rcases mul_eq_zero.mp hnorm_prod with hnx | hny
        · left
          obtain ⟨ha1, hb1⟩ := hnorm_zero a1 b1 hnx
          rw [hmem_span]
          exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha1,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb1⟩
        · right
          obtain ⟨ha2, hb2⟩ := hnorm_zero a2 b2 hny
          rw [hmem_span]
          exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha2,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb2⟩
    rw [hleg, if_pos hprime]

private lemma epsilon_mul {a b : ℕ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) :
    (if a % 3 = 1 then (1 : ℂ) else -1) * (if b % 3 = 1 then (1 : ℂ) else -1) =
      if (a*b) % 3 = 1 then (1 : ℂ) else -1 := by
  have ha' : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases ha' with h | h <;> rcases hb' with k | k <;> rw [h,k] <;> norm_num

set_option maxHeartbeats 600000 in
/-- The two sides agree at each prime away from the modulus. Both are
multiplicative on integers prime to the modulus. -/
private lemma positive {F : Subfield ℂ} [NumberField F]
    {𝔣 : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) → ℂ}
    (hrank : Module.finrank ℚ F = 2)
    (htop : χ ⊤ = 1)
    (hmul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (hcent : ∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * (NumberField.discr F).natAbs * Ideal.absNorm 𝔣) →
      χ (Ideal.span {(p : 𝓞 F)}) =
        (if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℂ) else 1) *
          (if p % 3 = 1 then (1 : ℂ) else -1))
    {n : ℕ} (hcop : n.Coprime (12 * (NumberField.discr F).natAbs * Ideal.absNorm 𝔣)) :
    (jacobiSym (NumberField.discr F) n : ℂ) * χ (Ideal.span {(n : 𝓞 F)}) =
      if n % 3 = 1 then (1 : ℂ) else -1 := by
  let D := (NumberField.discr F).natAbs
  let m := Ideal.absNorm 𝔣
  let q := 12 * D * m
  have h3 : 3 ∣ q := ⟨4 * D * m, by unfold q; ring⟩
  have avoid {k : ℕ} (hk : k.Coprime q) : ¬ 3 ∣ k := by
    intro h
    have h0 := Nat.dvd_gcd h h3
    rw [hk] at h0
    omega
  induction n using Nat.recOnMul with
  | zero => exact (avoid hcop (dvd_zero _)).elim
  | one =>
    rw [jacobiSym.one_right, Int.cast_one, one_mul, Nat.cast_one,
      Ideal.span_singleton_one, htop, if_pos (by decide : (1 : ℕ) % 3 = 1)]
  | prime p hp =>
    have hpq : ¬ p ∣ q := hp.coprime_iff_not_dvd.mp hcop
    have hp2 : p ≠ 2 := by
      intro h
      apply hpq
      rw [h]
      exact ⟨6 * D * m, by unfold q; ring⟩
    have hpd : ¬ p ∣ D := fun h => hpq (h.trans ⟨12*m, by unfold q; ring⟩)
    have hpc : ¬ p ∣ 3 * D * m := fun h => hpq (h.trans ⟨4, by unfold q; ring⟩)
    rw [jacobiSym_discr_prime_eq F hrank hp hp2 hpd, hcent p hp hpc]
    by_cases hpr : (Ideal.span {(p : 𝓞 F)}).IsPrime
    · simp only [hpr, ↓reduceIte, Int.cast_neg, Int.cast_one]
      ring
    · simp only [hpr, ↓reduceIte, Int.cast_one, one_mul]
  | mul a b iha ihb =>
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp hcop
    have ha0 : a ≠ 0 := fun h => avoid ha (h ▸ dvd_zero _)
    have hb0 : b ≠ 0 := fun h => avoid hb (h ▸ dvd_zero _)
    rw [jacobiSym.mul_right' _ ha0 hb0, Int.cast_mul, Nat.cast_mul,
      ← Ideal.span_singleton_mul_span_singleton, hmul,
      ← epsilon_mul (avoid ha) (avoid hb), ← iha ha, ← ihb hb]
    ring

end RealCentralChar

lemma rt_central :
  ∀ (F : Subfield ℂ) [NumberField F] (σ_F : F ≃ₐ[ℚ] F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
    Module.finrank ℚ F = 2 →
    (∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) →
    σ_F ≠ 1 →
    let σ_O : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    𝔣 ≠ ⊥ →
    𝔣.map σ_O = 𝔣 →
    χ ⊤ = 1 →
    χ ⊥ = 0 →
    (∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂) →
    (∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0) →
    (∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ m : ℕ, 0 < m ∧ (χ J) ^ m = 1) →
    (∃ J : Ideal (𝓞 F), χ (J.map σ_O) ≠ χ J) →
    (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 →
      χ (Ideal.span {α}) = if 0 < ((σ_O α : F) : ℂ).re then (1 : ℂ) else -1) →
    (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * (discr F).natAbs * Ideal.absNorm 𝔣) →
      χ (Ideal.span {(p : 𝓞 F)}) =
        (if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℂ) else 1) *
          (if p % 3 = 1 then (1 : ℂ) else -1)) →
    ∀ d : ℤ, Int.gcd d (12 * (discr F).natAbs * Ideal.absNorm 𝔣) = 1 →
      ((if 0 < d then (1 : ℂ) else -1) * (jacobiSym (discr F) d.natAbs : ℂ)) *
        χ (Ideal.span {(d : 𝓞 F)}) =
        if d % 3 = 1 then (1 : ℂ) else -1 := by
  intro F _ σ_F 𝔣 χ hrank _ _ σ_O _ _ htop _ hmul _ _ _ _ hcent d hgcd
  set M : ℕ := 12 * (NumberField.discr F).natAbs * Ideal.absNorm 𝔣
  have hcop : d.natAbs.Coprime M := by
    have hcast : (12 * ((NumberField.discr F).natAbs : ℤ) * (Ideal.absNorm 𝔣 : ℤ)) =
        (M : ℤ) := by simp only [M, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast, Int.gcd_def, Int.natAbs_natCast] at hgcd
    exact hgcd
  have hpos : (jacobiSym (NumberField.discr F) d.natAbs : ℂ) *
      χ (Ideal.span {(d.natAbs : 𝓞 F)}) =
      if (d.natAbs : ℤ) % 3 = 1 then (1 : ℂ) else -1 := by
    have hmod : ((d.natAbs : ℤ) % 3 = 1) ↔ (d.natAbs % 3 = 1) := by omega
    exact (RealCentralChar.positive hrank htop hmul hcent hcop).trans (if_congr hmod.symm rfl rfl)
  have h3_dvd_M : 3 ∣ M := ⟨4 * (NumberField.discr F).natAbs * Ideal.absNorm 𝔣, by dsimp [M]; ring⟩
  have h3_ndvd_d : ¬ (3 : ℤ) ∣ d := by
    intro h3d
    have h3n : 3 ∣ d.natAbs := Int.ofNat_dvd_left.mp h3d
    have h3g : 3 ∣ Nat.gcd d.natAbs M := Nat.dvd_gcd h3n h3_dvd_M
    rw [hcop] at h3g
    omega
  by_cases hd : 0 < d
  · have hdn : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd.le
    have hspan : Ideal.span {(d : 𝓞 F)} = Ideal.span {((d.natAbs : ℕ) : 𝓞 F)} := by
      have heq : (d : 𝓞 F) = (d.natAbs : 𝓞 F) := by rw [← Int.cast_natCast, hdn]
      rw [heq]
    rw [if_pos hd, one_mul, hspan, hpos, hdn]
  · have hd_ne : d ≠ 0 := by
      intro h0
      exact h3_ndvd_d (h0 ▸ dvd_zero 3)
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd) hd_ne
    have hdn : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd_neg.le
    have hspan : Ideal.span {(d : 𝓞 F)} = Ideal.span {((d.natAbs : ℕ) : 𝓞 F)} := by
      have heq : -(d : 𝓞 F) = (d.natAbs : 𝓞 F) := by rw [← Int.cast_natCast, hdn, Int.cast_neg]
      rw [← heq, Ideal.span_singleton_neg]
    rw [if_neg hd, neg_one_mul, hspan, neg_mul, hpos, hdn]
    have hmod3 : d % 3 = 1 ∨ d % 3 = 2 := by
      have : d % 3 ≠ 0 := fun h0 => h3_ndvd_d (Int.dvd_of_emod_eq_zero h0)
      omega
    rcases hmod3 with h1 | h2
    · have hneg1 : (-d) % 3 = 2 := by omega
      rw [if_neg (show (-d) % 3 ≠ 1 by omega), if_pos h1]
      norm_num
    · have hneg2 : (-d) % 3 = 1 := by omega
      rw [if_pos hneg2, if_neg (show d % 3 ≠ 1 by omega)]

end

end RealHecke

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 :=
  RealHecke.rt_central
