import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Finset
open scoped Classical

private noncomputable def eChar (L : ℕ) (a : ZMod L) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (L : ℂ)))

private theorem eChar_zero (L : ℕ) [NeZero L] : eChar L 0 = 1 := by
  simp [eChar]

private theorem eChar_add (L : ℕ) [NeZero L] (a b : ZMod L) :
    eChar L (a + b) = eChar L a * eChar L b := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (NeZero.pos L)
  set q : ℕ := (a.val + b.val) / L
  have hval : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (q : ℝ) * (L : ℝ) := by
    have hnat : (a + b).val + q * L = a.val + b.val := by
      rw [ZMod.val_add, mul_comm q L]
      exact Nat.mod_add_div (a.val + b.val) L
    have hreal : ((a + b).val : ℝ) + (q : ℝ) * (L : ℝ) = (a.val : ℝ) + (b.val : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hdiv : ((a + b).val : ℝ) / (L : ℝ) = (a.val : ℝ) / (L : ℝ) + (b.val : ℝ) / (L : ℝ) - (q : ℝ) := by
    rw [hval]; field_simp [hLpos.ne']
  have hdivC : (((a + b).val : ℂ) / (L : ℂ)) =
      ((a.val : ℂ) / (L : ℂ)) + ((b.val : ℂ) / (L : ℂ)) - (q : ℂ) := by
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) hdiv
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_natCast] at h1
    exact h1
  dsimp [eChar]
  rw [← Complex.exp_add]
  have hdiff : 2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℂ) / (L : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (L : ℂ)) +
       2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℂ) / (L : ℂ))) +
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hdivC, Int.cast_neg, Int.cast_natCast]; ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem eChar_neg (L : ℕ) [NeZero L] (a : ZMod L) :
    eChar L (-a) = starRingEnd ℂ (eChar L a) := by
  have h1 : eChar L (-a) * eChar L a = 1 := by
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hconj : starRingEnd ℂ (eChar L a) * eChar L a = 1 := by
    dsimp [eChar]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hneg : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (L : ℂ))) =
        -(2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (L : ℂ))) := by
      simp only [map_mul, map_div₀, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hneg, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans hconj.symm)

private theorem eChar_nsmul (L : ℕ) [NeZero L] (k : ℕ) (a : ZMod L) :
    eChar L ((k : ZMod L) * a) = (eChar L a) ^ k := by
  induction k with
  | zero => simp [eChar_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eChar_add, ih, pow_succ]

private theorem sum_eChar_mul (L : ℕ) [NeZero L] (a : ZMod L) :
    (∑ ξ : ZMod L, eChar L (a * ξ)) = if a = 0 then (L : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [eChar_zero]
  · rw [if_neg ha]
    have hsum : (∑ ξ : ZMod L, eChar L (a * ξ)) = ∑ k ∈ range L, (eChar L a) ^ k := by
      refine Finset.sum_bij (fun ξ _ => ξ.val) ?_ ?_ ?_ ?_
      · intro ξ _; exact mem_range.mpr (ZMod.val_lt ξ)
      · intro ξ1 _ ξ2 _ h12; exact ZMod.val_injective L h12
      · intro k hk
        have hlt : k < L := mem_range.mp hk
        exact ⟨(k : ZMod L), mem_univ _, ZMod.val_natCast_of_lt hlt⟩
      · intro ξ _
        rw [← eChar_nsmul, mul_comm, ZMod.natCast_zmod_val]
    rw [hsum]
    have hpowL : (eChar L a) ^ L = 1 := by
      rw [← eChar_nsmul, ZMod.natCast_self, zero_mul, eChar_zero]
    have hne1 : eChar L a ≠ 1 := by
      intro h1
      dsimp [eChar] at h1
      have harg := Complex.exp_eq_one_iff.mp h1
      obtain ⟨n, hn⟩ := harg
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (NeZero.pos L)
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
      have ha_lt : a.val < L := ZMod.val_lt a
      have him : (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (L : ℂ))).im =
          ((n : ℂ) * (2 * Real.pi * Complex.I)).im := congrArg Complex.im hn
      have him' : 2 * Real.pi * ((a.val : ℝ) / (L : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
        have hrew : (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (L : ℂ))) =
            ((2 * Real.pi * ((a.val : ℝ) / (L : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have hrew2 : ((n : ℂ) * (2 * Real.pi * Complex.I)) =
            (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrew, hrew2] at him
        simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using him
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hratio : (a.val : ℝ) / (L : ℝ) = (n : ℝ) := by
        apply mul_left_cancel₀ hpi
        linarith
      have h0lt : (0 : ℝ) < (n : ℝ) := by
        rw [← hratio]; exact div_pos (by exact_mod_cast ha_pos) hLpos
      have hlt1 : (n : ℝ) < 1 := by
        rw [← hratio, div_lt_one hLpos]; exact_mod_cast ha_lt
      have hn1 : (0 : ℤ) < n := by exact_mod_cast h0lt
      have hn2 : n < 1 := by exact_mod_cast hlt1
      omega
    have hgeom : (∑ k ∈ range L, (eChar L a) ^ k) * (eChar L a - 1) = (eChar L a) ^ L - 1 :=
      geom_sum_mul (eChar L a) L
    rw [hpowL, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)

private noncomputable def fhat (L : ℕ) [NeZero L] (h : ℕ → ℝ) (ξ : ZMod L) : ℂ :=
  ∑ x : ZMod L, (h x.val : ℂ) * eChar L (x * ξ)

private theorem parseval_zmod (L : ℕ) [NeZero L] (h : ℕ → ℝ) :
    (∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 2) = (L : ℝ) * ∑ x : ZMod L, (h x.val) ^ 2 := by
  have hC : (∑ ξ : ZMod L, ((‖fhat L h ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((L : ℝ) * ∑ x : ZMod L, (h x.val) ^ 2 : ℝ) := by
    have hnorm : ∀ ξ : ZMod L, ((‖fhat L h ξ‖ ^ 2 : ℝ) : ℂ) =
        fhat L h ξ * starRingEnd ℂ (fhat L h ξ) := by
      intro ξ
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hconj : ∀ ξ : ZMod L, starRingEnd ℂ (fhat L h ξ) =
        ∑ y : ZMod L, (h y.val : ℂ) * eChar L ((-y) * ξ) := by
      intro ξ
      dsimp [fhat]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← eChar_neg, neg_mul]
    have hstep_lhs : (∑ ξ : ZMod L, ((‖fhat L h ξ‖ ^ 2 : ℝ) : ℂ)) =
        ∑ x : ZMod L, ∑ ξ : ZMod L, ∑ y : ZMod L,
          ((h x.val : ℂ) * eChar L (x * ξ)) * ((h y.val : ℂ) * eChar L ((-y) * ξ)) := by
      simp_rw [hnorm, hconj, fhat, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hstep_lhs]
    calc ∑ x : ZMod L, ∑ ξ : ZMod L, ∑ y : ZMod L,
            ((h x.val : ℂ) * eChar L (x * ξ)) * ((h y.val : ℂ) * eChar L ((-y) * ξ))
        = ∑ x : ZMod L, ∑ y : ZMod L,
            ((h x.val : ℂ) * (h y.val : ℂ)) * ∑ ξ : ZMod L, eChar L ((x - y) * ξ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            have hsub : (x - y) * ξ = x * ξ + (-y) * ξ := by ring
            rw [hsub, eChar_add]
            ring
      _ = ∑ x : ZMod L, ∑ y : ZMod L,
            ((h x.val : ℂ) * (h y.val : ℂ)) * (if x - y = 0 then (L : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [sum_eChar_mul]
      _ = ∑ x : ZMod L, ((h x.val : ℂ) * (h x.val : ℂ)) * (L : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hite : ∀ y : ZMod L,
                ((h x.val : ℂ) * (h y.val : ℂ)) * (if x - y = 0 then (L : ℂ) else 0) =
                if y = x then ((h x.val : ℂ) * (h x.val : ℂ)) * (L : ℂ) else 0 := by
              intro y
              by_cases hxy : y = x
              · subst hxy; simp
              · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
                simp [hxy, hne]
            simp_rw [hite]
            simp
      _ = ((L : ℝ) * ∑ x : ZMod L, (h x.val) ^ 2 : ℝ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Complex.ofReal_pow, Complex.ofReal_natCast]
            ring
  exact_mod_cast hC

private theorem gowers_u2_fourier (L : ℕ) [NeZero L] (h : ℕ → ℝ) :
    (∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 4) =
      (L : ℝ) * ∑ x : ZMod L, ∑ t : Fin 2 → ZMod L, ∏ ω : Fin 2 → Bool,
        h (x + ∑ i : Fin 2, if ω i then t i else 0).val := by
  have hprod : ∀ (x : ZMod L) (t : Fin 2 → ZMod L),
      (∏ ω : Fin 2 → Bool, h (x + ∑ i : Fin 2, if ω i then t i else 0).val) =
      h x.val * h (x + t 0).val * h (x + t 1).val * h (x + t 0 + t 1).val := by
    intro x t
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun ω => (ω 0, ω 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun ω => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [Fintype.prod_equiv e _ (fun p => h (x + ((if p.1 then t 0 else 0) + (if p.2 then t 1 else 0))).val)]
    · rw [Fintype.prod_prod_type]
      simp [Fintype.prod_bool, add_assoc]
      ring
    · intro ω
      congr 2
      rw [Fin.sum_univ_two]
      rfl
  simp_rw [hprod]
  have hC : (∑ ξ : ZMod L, ((‖fhat L h ξ‖ ^ 4 : ℝ) : ℂ)) =
      ((L : ℝ) * ∑ x : ZMod L, ∑ t : Fin 2 → ZMod L,
        h x.val * h (x + t 0).val * h (x + t 1).val * h (x + t 0 + t 1).val : ℝ) := by
    have hnorm4 : ∀ ξ : ZMod L, ((‖fhat L h ξ‖ ^ 4 : ℝ) : ℂ) =
        (fhat L h ξ * fhat L h ξ) * (starRingEnd ℂ (fhat L h ξ) * starRingEnd ℂ (fhat L h ξ)) := by
      intro ξ
      have hsq : ((‖fhat L h ξ‖ ^ 2 : ℝ) : ℂ) = fhat L h ξ * starRingEnd ℂ (fhat L h ξ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc ((‖fhat L h ξ‖ ^ 4 : ℝ) : ℂ)
          = ((‖fhat L h ξ‖ ^ 2 : ℝ) : ℂ) * ((‖fhat L h ξ‖ ^ 2 : ℝ) : ℂ) := by
              push_cast; ring
        _ = (fhat L h ξ * starRingEnd ℂ (fhat L h ξ)) *
              (fhat L h ξ * starRingEnd ℂ (fhat L h ξ)) := by rw [hsq]
        _ = (fhat L h ξ * fhat L h ξ) *
              (starRingEnd ℂ (fhat L h ξ) * starRingEnd ℂ (fhat L h ξ)) := by ring
    have hconj : ∀ ξ : ZMod L, starRingEnd ℂ (fhat L h ξ) =
        ∑ y : ZMod L, (h y.val : ℂ) * eChar L ((-y) * ξ) := by
      intro ξ
      dsimp [fhat]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← eChar_neg, neg_mul]
    simp_rw [hnorm4, hconj, fhat]
    have hexpand : ∀ ξ : ZMod L,
        ((∑ x1 : ZMod L, (h x1.val : ℂ) * eChar L (x1 * ξ)) *
         (∑ x2 : ZMod L, (h x2.val : ℂ) * eChar L (x2 * ξ))) *
        ((∑ x3 : ZMod L, (h x3.val : ℂ) * eChar L ((-x3) * ξ)) *
         (∑ x4 : ZMod L, (h x4.val : ℂ) * eChar L ((-x4) * ξ))) =
        ∑ x1 : ZMod L, ∑ x2 : ZMod L, ∑ x3 : ZMod L, ∑ x4 : ZMod L,
          ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h x4.val : ℂ)) *
            eChar L ((x1 + x2 - x3 - x4) * ξ) := by
      intro ξ
      have h12 : (∑ x1 : ZMod L, (h x1.val : ℂ) * eChar L (x1 * ξ)) *
          (∑ x2 : ZMod L, (h x2.val : ℂ) * eChar L (x2 * ξ)) =
          ∑ x1 : ZMod L, ∑ x2 : ZMod L,
            ((h x1.val : ℂ) * eChar L (x1 * ξ)) * ((h x2.val : ℂ) * eChar L (x2 * ξ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x1 _ => Finset.mul_sum ..
      have h34 : (∑ x3 : ZMod L, (h x3.val : ℂ) * eChar L ((-x3) * ξ)) *
          (∑ x4 : ZMod L, (h x4.val : ℂ) * eChar L ((-x4) * ξ)) =
          ∑ x3 : ZMod L, ∑ x4 : ZMod L,
            ((h x3.val : ℂ) * eChar L ((-x3) * ξ)) * ((h x4.val : ℂ) * eChar L ((-x4) * ξ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x3 _ => Finset.mul_sum ..
      rw [h12, h34, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x3 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x4 _ => ?_
      have harg : (x1 + x2 - x3 - x4) * ξ =
          x1 * ξ + x2 * ξ + (-x3) * ξ + (-x4) * ξ := by ring
      rw [harg, eChar_add, eChar_add, eChar_add]
      ring
    simp_rw [hexpand]
    have hswap : (∑ ξ : ZMod L, ∑ x1 : ZMod L, ∑ x2 : ZMod L, ∑ x3 : ZMod L, ∑ x4 : ZMod L,
          ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h x4.val : ℂ)) *
            eChar L ((x1 + x2 - x3 - x4) * ξ)) =
        ∑ x1 : ZMod L, ∑ x2 : ZMod L, ∑ x3 : ZMod L, ∑ x4 : ZMod L,
          ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h x4.val : ℂ)) *
            ∑ ξ : ZMod L, eChar L ((x1 + x2 - x3 - x4) * ξ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x3 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x4 _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    calc (∑ x1 : ZMod L, ∑ x2 : ZMod L, ∑ x3 : ZMod L, ∑ x4 : ZMod L,
            ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h x4.val : ℂ)) *
              ∑ ξ : ZMod L, eChar L ((x1 + x2 - x3 - x4) * ξ))
        = ∑ x1 : ZMod L, ∑ x2 : ZMod L, ∑ x3 : ZMod L, ∑ x4 : ZMod L,
            ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h x4.val : ℂ)) *
              (if x1 + x2 - x3 - x4 = 0 then (L : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
              Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x4 _ => ?_
            rw [sum_eChar_mul]
      _ = ∑ x1 : ZMod L, ∑ x2 : ZMod L, ∑ x3 : ZMod L,
            ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h (x1 + x2 - x3).val : ℂ)) * (L : ℂ) := by
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
              Finset.sum_congr rfl fun x3 _ => ?_
            have hite : ∀ x4 : ZMod L,
                ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h x4.val : ℂ)) *
                  (if x1 + x2 - x3 - x4 = 0 then (L : ℂ) else 0) =
                if x4 = x1 + x2 - x3 then
                  ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h (x1 + x2 - x3).val : ℂ)) * (L : ℂ)
                else 0 := by
              intro x4
              by_cases hx4 : x4 = x1 + x2 - x3
              · subst hx4; simp
              · have hne : x1 + x2 - x3 - x4 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx4)
                simp [hx4, hne]
            simp_rw [hite]
            simp
      _ = ((L : ℝ) * ∑ x : ZMod L, ∑ t : Fin 2 → ZMod L,
            h x.val * h (x + t 0).val * h (x + t 1).val * h (x + t 0 + t 1).val : ℝ) := by
            push_cast
            rw [Finset.mul_sum]
            let eqv : (ZMod L × ZMod L × ZMod L) ≃ (ZMod L × (Fin 2 → ZMod L)) :=
              { toFun := fun ⟨x1, x2, x3⟩ => (x3, fun i => if i = 0 then x1 - x3 else x2 - x3)
                invFun := fun ⟨x, t⟩ => (x + t 0, x + t 1, x)
                left_inv := fun ⟨x1, x2, x3⟩ => by simp
                right_inv := fun ⟨x, t⟩ => by
                  ext
                  · rfl
                  · rename_i i
                    fin_cases i <;> simp }
            have hL : (∑ x1 : ZMod L, ∑ x2 : ZMod L, ∑ x3 : ZMod L,
                ((h x1.val : ℂ) * (h x2.val : ℂ) * (h x3.val : ℂ) * (h (x1 + x2 - x3).val : ℂ)) * (L : ℂ)) =
                ∑ p : ZMod L × ZMod L × ZMod L,
                  ((h p.1.val : ℂ) * (h p.2.1.val : ℂ) * (h p.2.2.val : ℂ) *
                    (h (p.1 + p.2.1 - p.2.2).val : ℂ)) * (L : ℂ) := by
              simp_rw [Fintype.sum_prod_type]
            have hR : (∑ x : ZMod L, (L : ℂ) * ∑ t : Fin 2 → ZMod L,
                (h x.val : ℂ) * (h (x + t 0).val : ℂ) * (h (x + t 1).val : ℂ) *
                  (h (x + t 0 + t 1).val : ℂ)) =
                ∑ q : ZMod L × (Fin 2 → ZMod L),
                  (L : ℂ) * ((h q.1.val : ℂ) * (h (q.1 + q.2 0).val : ℂ) *
                    (h (q.1 + q.2 1).val : ℂ) * (h (q.1 + q.2 0 + q.2 1).val : ℂ)) := by
              simp_rw [Finset.mul_sum]
              rw [Fintype.sum_prod_type]
            rw [hL, hR]
            refine Fintype.sum_equiv eqv _ _ fun ⟨x1, x2, x3⟩ => ?_
            have ha1 : x3 + (x1 - x3) = x1 := by ring
            have ha2 : x3 + (x2 - x3) = x2 := by ring
            have ha3 : x1 + (x2 - x3) = x1 + x2 - x3 := by ring
            have h1 : ¬((1 : Fin 2) = 0) := by decide
            simp only [eqv, Equiv.coe_fn_mk, h1, ite_true, ite_false, ha1, ha2, ha3]
            ring
  exact_mod_cast hC

private theorem unitri_mul_entry_zero_one_two {b : ℕ} (hb : 1 ≤ b)
    {A B : Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ}
    (hA : (∀ i j : Fin 2, ∀ p q : Fin b, j < i → A (i, p) (j, q) = 0) ∧
          (∀ i : Fin 2, ∀ p q : Fin b, A (i, p) (i, q) = if p = q then 1 else 0))
    (hB : (∀ i j : Fin 2, ∀ p q : Fin b, j < i → B (i, p) (j, q) = 0) ∧
          (∀ i : Fin 2, ∀ p q : Fin b, B (i, p) (i, q) = if p = q then 1 else 0)) :
    let p0 : Fin b := ⟨0, by omega⟩
    (A * B) ((0 : Fin 2), p0) ((1 : Fin 2), p0) =
      A ((0 : Fin 2), p0) ((1 : Fin 2), p0) + B ((0 : Fin 2), p0) ((1 : Fin 2), p0) := by
  intro p0
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : ∑ q : Fin b, A ((0 : Fin 2), p0) ((0 : Fin 2), q) * B ((0 : Fin 2), q) ((1 : Fin 2), p0) =
      B ((0 : Fin 2), p0) ((1 : Fin 2), p0) := by
    calc ∑ q : Fin b, A ((0 : Fin 2), p0) ((0 : Fin 2), q) * B ((0 : Fin 2), q) ((1 : Fin 2), p0)
        = ∑ q : Fin b, (if q = p0 then B ((0 : Fin 2), q) ((1 : Fin 2), p0) else 0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hA.2 0 p0 q]
            by_cases hq : q = p0
            · subst hq; simp
            · have hq' : p0 ≠ q := Ne.symm hq
              simp [hq, hq']
      _ = B ((0 : Fin 2), p0) ((1 : Fin 2), p0) := by simp
  have h1 : ∑ q : Fin b, A ((0 : Fin 2), p0) ((1 : Fin 2), q) * B ((1 : Fin 2), q) ((1 : Fin 2), p0) =
      A ((0 : Fin 2), p0) ((1 : Fin 2), p0) := by
    calc ∑ q : Fin b, A ((0 : Fin 2), p0) ((1 : Fin 2), q) * B ((1 : Fin 2), q) ((1 : Fin 2), p0)
        = ∑ q : Fin b, (if q = p0 then A ((0 : Fin 2), p0) ((1 : Fin 2), q) else 0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hB.2 1 q p0]
            by_cases hq : q = p0
            · subst hq; simp
            · simp [hq]
      _ = A ((0 : Fin 2), p0) ((1 : Fin 2), p0) := by simp
  rw [h0, h1, add_comm]

private theorem cos_linear_step1 {b : ℕ} {M : ℝ} (hb : 1 ≤ b) (hM : 2 * Real.pi ≤ M) (α β : ℝ) :
    let IsUnitri (A : Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ) : Prop :=
      (∀ i j : Fin 2, ∀ p q : Fin b, j < i → A (i, p) (j, q) = 0) ∧
      (∀ i : Fin 2, ∀ p q : Fin b, A (i, p) (i, q) = if p = q then 1 else 0)
    ∃ (g : ℕ → Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ)
      (F : Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ → ℝ),
      (∀ n, IsUnitri (g n)) ∧
      (∀ i j : Fin 2, i < j → ∀ p q : Fin b,
        ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
          ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
      (∀ X, IsUnitri X → |F X| ≤ 1) ∧
      (∀ X γ, IsUnitri X → IsUnitri γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) →
        F (X * γ) = F X) ∧
      (∀ X E, IsUnitri X → IsUnitri E →
        ∀ δ : ℝ, 0 ≤ δ → (∀ u v, |(E - 1) u v| ≤ δ) → |F (E * X) - F X| ≤ M * δ) ∧
      ∀ n : ℕ, Real.cos (2 * Real.pi * (α * (n : ℝ) + β)) = F (g n) := by
  intro IsUnitri
  let p0 : Fin b := ⟨0, by omega⟩
  let g : ℕ → Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ :=
    fun n u v =>
      if u.1 = v.1 then (if u.2 = v.2 then 1 else 0)
      else if u = ((0 : Fin 2), p0) ∧ v = ((1 : Fin 2), p0) then α * (n : ℝ) + β
      else 0
  let F : Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ → ℝ :=
    fun X => Real.cos (2 * Real.pi * X ((0 : Fin 2), p0) ((1 : Fin 2), p0))
  refine ⟨g, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro i j p q hji
      fin_cases i <;> fin_cases j <;> simp_all [g]
    · intro i p q
      simp [g]
  · intro i j hij p q
    by_cases hmatch : (i, p) = ((0 : Fin 2), p0) ∧ (j, q) = ((1 : Fin 2), p0)
    · refine ⟨Polynomial.C β + Polynomial.C α * Polynomial.X, ?_, ?_⟩
      · have hdeg1 : (Polynomial.C β + Polynomial.C α * Polynomial.X).natDegree ≤ 1 := by
          calc (Polynomial.C β + Polynomial.C α * Polynomial.X).natDegree
              ≤ max (Polynomial.C β).natDegree (Polynomial.C α * Polynomial.X).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ max 0 1 := by
                apply max_le_max (by simp)
                calc (Polynomial.C α * Polynomial.X).natDegree
                    ≤ (Polynomial.C α).natDegree + Polynomial.X.natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 0 + 1 := by simp
                  _ = 1 := by norm_num
            _ = 1 := by norm_num
        have hji : 1 ≤ j.val - i.val := by
          have : i.val < j.val := hij
          omega
        exact hdeg1.trans hji
      · intro n
        have hne : i ≠ j := ne_of_lt hij
        dsimp only [g]
        rw [if_neg hne, if_pos hmatch]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring
    · refine ⟨0, by simp, fun n => ?_⟩
      have hne : i ≠ j := ne_of_lt hij
      dsimp only [g]
      rw [if_neg hne, if_neg hmatch]
      simp
  · intro X _
    exact Real.abs_cos_le_one _
  · intro X γ hX hγ hγint
    dsimp [F]
    rw [unitri_mul_entry_zero_one_two hb hX hγ]
    obtain ⟨z, hz⟩ := hγint ((0 : Fin 2), p0) ((1 : Fin 2), p0)
    rw [hz, mul_add]
    have hper : 2 * Real.pi * X ((0 : Fin 2), p0) ((1 : Fin 2), p0) + 2 * Real.pi * (z : ℝ) =
        2 * Real.pi * X ((0 : Fin 2), p0) ((1 : Fin 2), p0) + (z : ℝ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  · intro X E hX hE δ hδ hEbd
    dsimp [F]
    rw [unitri_mul_entry_zero_one_two hb hE hX]
    have hne : ((0 : Fin 2), p0) ≠ ((1 : Fin 2), p0) := by
      intro h
      have := congrArg Prod.fst h
      simp at this
    have hEentry : E ((0 : Fin 2), p0) ((1 : Fin 2), p0) = (E - 1) ((0 : Fin 2), p0) ((1 : Fin 2), p0) := by
      simp [Matrix.sub_apply, Matrix.one_apply, hne]
    have hdiff : |2 * Real.pi * (E ((0 : Fin 2), p0) ((1 : Fin 2), p0) + X ((0 : Fin 2), p0) ((1 : Fin 2), p0)) -
        2 * Real.pi * X ((0 : Fin 2), p0) ((1 : Fin 2), p0)| =
        2 * Real.pi * |(E - 1) ((0 : Fin 2), p0) ((1 : Fin 2), p0)| := by
      have : 2 * Real.pi * (E ((0 : Fin 2), p0) ((1 : Fin 2), p0) + X ((0 : Fin 2), p0) ((1 : Fin 2), p0)) -
          2 * Real.pi * X ((0 : Fin 2), p0) ((1 : Fin 2), p0) =
          (2 * Real.pi) * (E - 1) ((0 : Fin 2), p0) ((1 : Fin 2), p0) := by
        rw [← hEentry]; ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
    calc |Real.cos (2 * Real.pi * (E ((0 : Fin 2), p0) ((1 : Fin 2), p0) + X ((0 : Fin 2), p0) ((1 : Fin 2), p0))) -
            Real.cos (2 * Real.pi * X ((0 : Fin 2), p0) ((1 : Fin 2), p0))|
        ≤ |2 * Real.pi * (E ((0 : Fin 2), p0) ((1 : Fin 2), p0) + X ((0 : Fin 2), p0) ((1 : Fin 2), p0)) -
            2 * Real.pi * X ((0 : Fin 2), p0) ((1 : Fin 2), p0)| := Real.abs_cos_sub_cos_le _ _
      _ = 2 * Real.pi * |(E - 1) ((0 : Fin 2), p0) ((1 : Fin 2), p0)| := hdiff
      _ ≤ 2 * Real.pi * δ := mul_le_mul_of_nonneg_left (hEbd _ _) (by positivity)
      _ ≤ M * δ := mul_le_mul_of_nonneg_right hM hδ
  · intro n
    simp [F, g]

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  open Finset OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 in
  refine ⟨3, by norm_num, 1, ?_⟩
  intro N ε h hN hεpos hεle1 hhbd hhsupp L u b M η IsUnitri IsNil hgt
  haveI : NeZero L := ⟨by dsimp [L]; omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (NeZero.pos L)
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hεpos).mpr hεle1)
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  -- Bound L2 norm on ZMod L by N
  have hl2 : (∑ x : ZMod L, (h x.val) ^ 2) ≤ (N : ℝ) := by
    have hsub : (univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N) ⊆ univ := filter_subset _ _
    have hsplit : (∑ x : ZMod L, (h x.val) ^ 2) =
        ∑ x ∈ (univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N), (h x.val) ^ 2 := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro x _ hx
      have hnot : x.val ∉ Icc 1 N := by simpa using hx
      rw [hhsupp x.val hnot]
      norm_num
    rw [hsplit]
    have hcard : ((univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N)).card ≤ N := by
      have hinj : Set.InjOn (fun x : ZMod L => x.val)
          (((univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N) : Finset (ZMod L)) : Set (ZMod L)) :=
        fun a _ b _ hab => ZMod.val_injective L hab
      have himg : ((univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N)).image ZMod.val ⊆ Icc 1 N := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hx).2
      calc ((univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N)).card
          = (((univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N)).image ZMod.val).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ (Icc 1 N).card := card_le_card himg
        _ = N := by simp
    calc (∑ x ∈ (univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N), (h x.val) ^ 2)
        ≤ ∑ _x ∈ (univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N), (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hx1 : |h x.val| ≤ 1 := hhbd x.val
            nlinarith [abs_nonneg (h x.val), sq_abs (h x.val)]
      _ = (((univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N)).card : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast hcard
  -- Pick maximizer xi0 of ‖fhat L h ξ‖
  have hne_univ : (univ : Finset (ZMod L)).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨ξ0, _, hξ0_max⟩ := Finset.exists_max_image (univ : Finset (ZMod L)) (fun ξ => ‖fhat L h ξ‖) hne_univ
  have hsum4_gt : (L : ℝ) ^ 4 * ε ^ 4 < ∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 4 := by
    rw [gowers_u2_fourier]
    have hgt' : ε ^ 4 * (L : ℝ) ^ 3 <
        ∑ x : ZMod L, ∑ t : Fin 2 → ZMod L, ∏ ω : Fin 2 → Bool,
          h (x + ∑ i : Fin 2, if ω i then t i else 0).val := by
      have h4 : (2 : ℕ) ^ 2 = 4 := rfl
      rw [h4] at hgt
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 3)).mp hgt
    nlinarith
  have hsum4_le : (∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 4) ≤ ‖fhat L h ξ0‖ ^ 2 * ((L : ℝ) * (N : ℝ)) := by
    calc (∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 4)
        = ∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 2 * ‖fhat L h ξ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ξ _ => by ring
      _ ≤ ∑ ξ : ZMod L, ‖fhat L h ξ0‖ ^ 2 * ‖fhat L h ξ‖ ^ 2 := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            have hle : ‖fhat L h ξ‖ ^ 2 ≤ ‖fhat L h ξ0‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hξ0_max ξ (mem_univ ξ)) 2
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ‖fhat L h ξ0‖ ^ 2 * ∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 2 := (Finset.mul_sum ..).symm
      _ = ‖fhat L h ξ0‖ ^ 2 * ((L : ℝ) * ∑ x : ZMod L, (h x.val) ^ 2) := by rw [parseval_zmod]
      _ ≤ ‖fhat L h ξ0‖ ^ 2 * ((L : ℝ) * (N : ℝ)) := by
            gcongr
  have hLge8N : 8 * (N : ℝ) ≤ (L : ℝ) := by
    dsimp [L]; push_cast; linarith
  have hnorm_sq_gt : 2 * (ε ^ 2 * (N : ℝ)) ^ 2 < ‖fhat L h ξ0‖ ^ 2 := by
    have h1 : (L : ℝ) ^ 4 * ε ^ 4 < ‖fhat L h ξ0‖ ^ 2 * ((L : ℝ) * (N : ℝ)) :=
      hsum4_gt.trans_le hsum4_le
    have h2 : 2 * (ε ^ 2 * (N : ℝ)) ^ 2 * ((L : ℝ) * (N : ℝ)) ≤ (L : ℝ) ^ 4 * ε ^ 4 := by
      have hL3 : (8 : ℝ) ^ 3 * (N : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hLge8N 3
      have h512 : 2 * (N : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := by
        have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
        linarith
      calc 2 * (ε ^ 2 * (N : ℝ)) ^ 2 * ((L : ℝ) * (N : ℝ))
          = (2 * (N : ℝ) ^ 3) * ((L : ℝ) * ε ^ 4) := by ring
        _ ≤ (L : ℝ) ^ 3 * ((L : ℝ) * ε ^ 4) := mul_le_mul_of_nonneg_right h512 (by positivity)
        _ = (L : ℝ) ^ 4 * ε ^ 4 := by ring
    nlinarith [mul_pos hLpos hNpos]
  -- Rewrite fhat L h ξ0 as a sum over Icc 1 N with cos and sin
  let α : ℝ := (ξ0.val : ℝ) / (L : ℝ)
  have hfhat_eq : fhat L h ξ0 =
      ∑ x ∈ Icc 1 N, (h x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (α * (x : ℝ))) := by
    dsimp [fhat]
    have hsub : (∑ x : ZMod L, (h x.val : ℂ) * eChar L (x * ξ0)) =
        ∑ x ∈ (univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N),
          (h x.val : ℂ) * eChar L (x * ξ0) := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro x _ hx
      have hnot : x.val ∉ Icc 1 N := by simpa using hx
      rw [hhsupp x.val hnot]
      simp
    rw [hsub]
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx; exact (mem_filter.mp hx).2
    · intro x1 _ x2 _ h12; exact ZMod.val_injective L h12
    · intro y hy
      refine ⟨(y : ZMod L), ?_, ?_⟩
      · have hyL : y < L := by
          have := (mem_Icc.mp hy).2
          dsimp [L]; omega
        rw [mem_filter]
        exact ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt hyL]⟩
      · have hyL : y < L := by
          have := (mem_Icc.mp hy).2
          dsimp [L]; omega
        exact ZMod.val_natCast_of_lt hyL
    · intro x _
      congr 1
      set q : ℕ := (x.val * ξ0.val) / L
      have hmul : ((x * ξ0).val : ℝ) = (x.val : ℝ) * (ξ0.val : ℝ) - (q : ℝ) * (L : ℝ) := by
        have hnat : (x * ξ0).val + q * L = x.val * ξ0.val := by
          rw [ZMod.val_mul, mul_comm q L]
          exact Nat.mod_add_div (x.val * ξ0.val) L
        have hreal : ((x * ξ0).val : ℝ) + (q : ℝ) * (L : ℝ) = (x.val : ℝ) * (ξ0.val : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hdiv : ((x * ξ0).val : ℝ) / (L : ℝ) = α * (x.val : ℝ) - (q : ℝ) := by
        dsimp [α]; rw [hmul]; field_simp [hLpos.ne']
      have hdivC : (((x * ξ0).val : ℂ) / (L : ℂ)) = (α : ℂ) * (x.val : ℂ) - (q : ℂ) := by
        have h1 : ((((x * ξ0).val : ℝ) / (L : ℝ) : ℝ) : ℂ) =
            ((α * (x.val : ℝ) - (q : ℝ) : ℝ) : ℂ) := congrArg (fun r : ℝ => (r : ℂ)) hdiv
        simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_natCast] at h1
        exact h1
      dsimp [eChar]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((x * ξ0).val : ℂ) / (L : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (x.val : ℂ)) +
          ((-(q : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hdivC, Int.cast_neg, Int.cast_natCast]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hre : (fhat L h ξ0).re = ∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + 0)) := by
    rw [hfhat_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hθ : (2 * Real.pi * Complex.I * (α * (x : ℝ))) =
        ((2 * Real.pi * (α * (x : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero]
    ring
  have him : (fhat L h ξ0).im = ∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + (-1 / 4))) := by
    rw [hfhat_eq, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hθ : (2 * Real.pi * Complex.I * (α * (x : ℝ))) =
        ((2 * Real.pi * (α * (x : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcs : Real.cos (2 * Real.pi * (α * (x : ℝ) + (-1 / 4))) =
        Real.sin (2 * Real.pi * (α * (x : ℝ))) := by
      have : 2 * Real.pi * (α * (x : ℝ) + (-1 / 4)) = 2 * Real.pi * (α * (x : ℝ)) - Real.pi / 2 := by ring
      rw [this, Real.cos_sub_pi_div_two]
    rw [hcs]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_im_sq : (fhat L h ξ0).re ^ 2 + (fhat L h ξ0).im ^ 2 = ‖fhat L h ξ0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hM_ge_2pi : 2 * Real.pi ≤ M := by
    have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      exact h3
    have h3le : (3 : ℝ) ≤ 3 * u ^ 1 := by rw [pow_one]; linarith
    exact hpi.le.trans (h8.trans (Real.exp_le_exp.mpr h3le))
  have hη_le : η ≤ ε ^ 2 := by
    have hexp_eq : ε ^ 2 = Real.exp (-(2 * Real.log (1 / ε))) := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log (1 / ε) = ((2 : ℕ) : ℝ) * Real.log (1 / ε) by norm_num,
        Real.exp_nat_mul, Real.exp_log (div_pos zero_lt_one hεpos), one_div, inv_pow, inv_inv]
    rw [hexp_eq]
    dsimp [η, u]
    apply Real.exp_le_exp.mpr
    rw [pow_one]
    linarith
  have hchoose : ∃ β : ℝ, ε ^ 2 * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))| := by
    by_cases hbig : (ε ^ 2 * (N : ℝ)) ^ 2 ≤ (fhat L h ξ0).re ^ 2
    · refine ⟨0, ?_⟩
      rw [← hre]
      nlinarith [sq_abs (fhat L h ξ0).re, abs_nonneg (fhat L h ξ0).re, mul_nonneg (sq_nonneg ε) hNpos.le]
    · refine ⟨-1 / 4, ?_⟩
      rw [← him]
      have hbig2 : (ε ^ 2 * (N : ℝ)) ^ 2 ≤ (fhat L h ξ0).im ^ 2 := by linarith
      nlinarith [sq_abs (fhat L h ξ0).im, abs_nonneg (fhat L h ξ0).im, mul_nonneg (sq_nonneg ε) hNpos.le]
  obtain ⟨β, hβ⟩ := hchoose
  refine ⟨fun n => Real.cos (2 * Real.pi * (α * (n : ℝ) + β)),
    cos_linear_step1 (by dsimp [b]; omega) hM_ge_2pi α β, ?_⟩
  exact (mul_le_mul_of_nonneg_right hη_le hNpos.le).trans hβ
