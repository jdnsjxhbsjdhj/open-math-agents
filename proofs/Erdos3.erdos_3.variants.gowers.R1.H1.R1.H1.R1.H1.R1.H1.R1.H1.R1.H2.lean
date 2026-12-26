import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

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
  · subst ha; simp [eChar_zero]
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
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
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

private theorem exists_cos_of_l2 {N : ℕ} (hN : 1 ≤ N) (h : ℕ → ℝ)
    (hhsupp : ∀ x ∉ Icc 1 N, h x = 0) :
    ∃ α β : ℝ, (∑ x ∈ Icc 1 N, (h x) ^ 2) / 2 ≤
      (∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))) ^ 2 := by
  let L := N + 1
  haveI : NeZero L := ⟨by dsimp [L]; omega⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (NeZero.pos L)
  have hl2_eq : (∑ x : ZMod L, (h x.val) ^ 2) = ∑ x ∈ Icc 1 N, (h x) ^ 2 := by
    have hsub : (∑ x : ZMod L, (h x.val) ^ 2) =
        ∑ x ∈ (univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N), (h x.val) ^ 2 := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro x _ hx
      have hnot : x.val ∉ Icc 1 N := by simpa using hx
      rw [hhsupp x.val hnot]; norm_num
    rw [hsub]
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx; exact (mem_filter.mp hx).2
    · intro x1 _ x2 _ h12; exact ZMod.val_injective L h12
    · intro y hy
      have hyL : y < L := by have := (mem_Icc.mp hy).2; dsimp [L]; omega
      exact ⟨(y : ZMod L), mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt hyL]⟩,
        ZMod.val_natCast_of_lt hyL⟩
    · intro x _; rfl
  have hne : (univ : Finset (ZMod L)).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨ξ0, _, hξ0_max⟩ := Finset.exists_max_image (univ : Finset (ZMod L))
    (fun ξ => ‖fhat L h ξ‖ ^ 2) hne
  have hmax : (∑ x ∈ Icc 1 N, (h x) ^ 2) ≤ ‖fhat L h ξ0‖ ^ 2 := by
    have hsum_le : (∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 2) ≤ (L : ℝ) * ‖fhat L h ξ0‖ ^ 2 := by
      calc (∑ ξ : ZMod L, ‖fhat L h ξ‖ ^ 2)
          ≤ ∑ _ξ : ZMod L, ‖fhat L h ξ0‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ => hξ0_max ξ (mem_univ ξ)
        _ = (L : ℝ) * ‖fhat L h ξ0‖ ^ 2 := by simp [ZMod.card]
    rw [parseval_zmod, hl2_eq] at hsum_le
    exact le_of_mul_le_mul_left hsum_le hLpos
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
      rw [hhsupp x.val hnot]; simp
    rw [hsub]
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx; exact (mem_filter.mp hx).2
    · intro x1 _ x2 _ h12; exact ZMod.val_injective L h12
    · intro y hy
      have hyL : y < L := by have := (mem_Icc.mp hy).2; dsimp [L]; omega
      exact ⟨(y : ZMod L), mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt hyL]⟩,
        ZMod.val_natCast_of_lt hyL⟩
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
  have hsq : (fhat L h ξ0).re ^ 2 + (fhat L h ξ0).im ^ 2 = ‖fhat L h ξ0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  by_cases hbig : (∑ x ∈ Icc 1 N, (h x) ^ 2) / 2 ≤ (fhat L h ξ0).re ^ 2
  · exact ⟨α, 0, by rw [← hre]; exact hbig⟩
  · exact ⟨α, -1 / 4, by rw [← him]; linarith⟩

private theorem gowers_sum_le_N_pow_mul_l1 {m N L : ℕ} [NeZero L] (hNL : N + 1 ≤ L)
    (g : ℕ → ℝ) (hgbd : ∀ x, |g x| ≤ 1) (hgsupp : ∀ x ∉ Icc 1 N, g x = 0) :
    (∑ x : ZMod L, ∑ t : Fin m → ZMod L, ∏ ω : Fin m → Bool,
      g (x + ∑ i : Fin m, if ω i then t i else 0).val) ≤
    (N : ℝ) ^ m * ∑ x ∈ Icc 1 N, |g x| := by
  let Sx : Finset (ZMod L) := (univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N)
  have hcardSx : Sx.card = N := by
    have hbij : Sx.image ZMod.val = Icc 1 N := by
      ext y
      simp only [mem_image, Sx, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        have hyL : y < L := by have := (mem_Icc.mp hy).2; omega
        exact ⟨(y : ZMod L), by rwa [ZMod.val_natCast_of_lt hyL], ZMod.val_natCast_of_lt hyL⟩
    have hinj : Set.InjOn (fun x : ZMod L => x.val) (Sx : Set (ZMod L)) :=
      fun a _ b _ hab => ZMod.val_injective L hab
    rw [← card_image_of_injOn hinj, hbij]
    simp
  have houter : (∑ x : ZMod L, ∑ t : Fin m → ZMod L, ∏ ω : Fin m → Bool,
      g (x + ∑ i : Fin m, if ω i then t i else 0).val) =
      ∑ x ∈ Sx, ∑ t : Fin m → ZMod L, ∏ ω : Fin m → Bool,
        g (x + ∑ i : Fin m, if ω i then t i else 0).val := by
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro x _ hx
    have hnot : x.val ∉ Icc 1 N := by simpa [Sx] using hx
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.prod_eq_zero (mem_univ (fun _ : Fin m => false))
    simpa using hgsupp x.val hnot
  rw [houter]
  have hinner : ∀ x ∈ Sx,
      (∑ t : Fin m → ZMod L, ∏ ω : Fin m → Bool,
        g (x + ∑ i : Fin m, if ω i then t i else 0).val) ≤
      (N : ℝ) ^ m * |g x.val| := by
    intro x _
    let St : Finset (Fin m → ZMod L) :=
      (univ : Finset (Fin m → ZMod L)).filter (fun t => ∀ i, (x + t i) ∈ Sx)
    have hsub : (∑ t : Fin m → ZMod L, ∏ ω : Fin m → Bool,
        g (x + ∑ i : Fin m, if ω i then t i else 0).val) =
        ∑ t ∈ St, ∏ ω : Fin m → Bool,
          g (x + ∑ i : Fin m, if ω i then t i else 0).val := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro t _ ht
      have hnot : ¬(∀ i, x + t i ∈ Sx) := by simpa [St] using ht
      push Not at hnot
      obtain ⟨i0, hi0⟩ := hnot
      have hnotIcc : (x + t i0).val ∉ Icc 1 N := by simpa [Sx] using hi0
      let ω0 : Fin m → Bool := fun j => decide (j = i0)
      apply Finset.prod_eq_zero (mem_univ ω0)
      have hsumω : (∑ i : Fin m, if ω0 i then t i else 0) = t i0 := by
        simp [ω0]
      rw [hsumω]
      exact hgsupp _ hnotIcc
    rw [hsub]
    have hcardSt : St.card = N ^ m := by
      let eqv : (Fin m → ZMod L) ≃ (Fin m → ZMod L) :=
        Equiv.piCongrRight (fun _ => Equiv.addLeft x)
      have himg : St.image eqv = Fintype.piFinset (fun _ : Fin m => Sx) := by
        ext y
        simp only [mem_image, St, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨t, ht, rfl⟩ i
          exact ht i
        · intro hy
          refine ⟨fun i => y i - x, fun i => by simpa using hy i, ?_⟩
          funext i
          simp [eqv]
      have hinj : Set.InjOn eqv (St : Set (Fin m → ZMod L)) := eqv.injective.injOn
      rw [← card_image_of_injOn hinj, himg, Fintype.card_piFinset]
      simp [hcardSx]
    calc (∑ t ∈ St, ∏ ω : Fin m → Bool, g (x + ∑ i : Fin m, if ω i then t i else 0).val)
        ≤ ∑ t ∈ St, |g x.val| := by
            refine Finset.sum_le_sum fun t _ => ?_
            have habs : |∏ ω : Fin m → Bool, g (x + ∑ i : Fin m, if ω i then t i else 0).val| ≤ |g x.val| := by
              rw [Finset.abs_prod]
              let ωf : Fin m → Bool := fun _ => false
              rw [← Finset.mul_prod_erase univ _ (mem_univ ωf)]
              have hrest : (∏ ω ∈ univ.erase ωf, |g (x + ∑ i : Fin m, if ω i then t i else 0).val|) ≤ 1 :=
                Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun ω _ => hgbd _)
              have h0 : |g (x + ∑ i : Fin m, if ωf i then t i else 0).val| = |g x.val| := by
                simp [ωf]
              rw [h0]
              calc |g x.val| * ∏ ω ∈ univ.erase ωf, |g (x + ∑ i : Fin m, if ω i then t i else 0).val|
                  ≤ |g x.val| * 1 := mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
                _ = |g x.val| := mul_one _
            exact (le_abs_self _).trans habs
      _ = (St.card : ℝ) * |g x.val| := by simp
      _ = (N : ℝ) ^ m * |g x.val| := by rw [hcardSt]; push_cast; rfl
  calc (∑ x ∈ Sx, ∑ t : Fin m → ZMod L, ∏ ω : Fin m → Bool,
          g (x + ∑ i : Fin m, if ω i then t i else 0).val)
      ≤ ∑ x ∈ Sx, (N : ℝ) ^ m * |g x.val| := Finset.sum_le_sum hinner
    _ = (N : ℝ) ^ m * ∑ x ∈ Sx, |g x.val| := (Finset.mul_sum ..).symm
    _ = (N : ℝ) ^ m * ∑ x ∈ Icc 1 N, |g x| := by
        congr 1
        refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
        · intro x hx; exact (mem_filter.mp hx).2
        · intro x1 _ x2 _ h12; exact ZMod.val_injective L h12
        · intro y hy
          have hyL : y < L := by have := (mem_Icc.mp hy).2; omega
          exact ⟨(y : ZMod L), mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt hyL]⟩,
            ZMod.val_natCast_of_lt hyL⟩
        · intro x _; rfl

private theorem gowers_sum_le_N_pow_succ {m N L : ℕ} [NeZero L] (hNL : N + 1 ≤ L)
    (g : ℕ → ℝ) (hgbd : ∀ x, |g x| ≤ 1) (hgsupp : ∀ x ∉ Icc 1 N, g x = 0) :
    (∑ x : ZMod L, ∑ t : Fin m → ZMod L, ∏ ω : Fin m → Bool,
      g (x + ∑ i : Fin m, if ω i then t i else 0).val) ≤ (N : ℝ) ^ (m + 1) := by
  have h1 := gowers_sum_le_N_pow_mul_l1 (m := m) hNL g hgbd hgsupp
  have hl1 : (∑ x ∈ Icc 1 N, |g x|) ≤ (N : ℝ) := by
    calc (∑ x ∈ Icc 1 N, |g x|)
        ≤ ∑ _x ∈ Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun x _ => hgbd x
      _ = (N : ℝ) := by simp
  calc (∑ x : ZMod L, ∑ t : Fin m → ZMod L, ∏ ω : Fin m → Bool,
          g (x + ∑ i : Fin m, if ω i then t i else 0).val)
      ≤ (N : ℝ) ^ m * ∑ x ∈ Icc 1 N, |g x| := h1
    _ ≤ (N : ℝ) ^ m * (N : ℝ) := mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = (N : ℝ) ^ (m + 1) := by ring

private theorem two_mul_add_one_lt_pow (r : ℕ) (hr : 1 ≤ r) : 2 * r + 1 < 2 ^ (r + 1) := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have := ih (by omega)
      have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      omega

private theorem zmod_int_val_eq_iff {L N : ℕ} [NeZero L] {v : ℤ}
    (hv_lo : -(L : ℤ) + (N : ℤ) + 1 ≤ v) (hv_hi : v < (L : ℤ)) :
    (1 ≤ v ∧ v ≤ (N : ℤ) → ((v : ZMod L).val = v.toNat)) ∧
    (¬(1 ≤ v ∧ v ≤ (N : ℤ)) → (v : ZMod L).val ∉ Icc 1 N) := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast (NeZero.pos L)
  constructor
  · rintro ⟨h1, h2⟩
    have hv0 : 0 ≤ v := by omega
    have hlt : v.toNat < L := by omega
    have hcast : (v : ZMod L) = ((v.toNat : ℕ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hv0]
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  · intro hnot hmem
    have ⟨hmem1, hmem2⟩ := mem_Icc.mp hmem
    by_cases hv0 : 0 ≤ v
    · have hlt : v.toNat < L := by omega
      have hcast : (v : ZMod L) = ((v.toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hv0]
      rw [hcast, ZMod.val_natCast_of_lt hlt] at hmem1 hmem2
      omega
    · have hpos : 0 < v + (L : ℤ) := by omega
      have hlt : (v + (L : ℤ)).toNat < L := by omega
      have hcast : (v : ZMod L) = (((v + (L : ℤ)).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast,
          ZMod.natCast_self, add_zero]
      rw [hcast, ZMod.val_natCast_of_lt hlt] at hmem2
      omega

private theorem gowers_sum_eq_int_sum {r N L : ℕ} [NeZero L] (hr : 1 ≤ r)
    (hL : 2 ^ (r + 1) * N + 1 ≤ L) (g : ℕ → ℝ) (hgsupp : ∀ x ∉ Icc 1 N, g x = 0) :
    (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      g (x + ∑ i : Fin r, if ω i then t i else 0).val) =
    ∑ x ∈ Icc (1 : ℤ) (N : ℤ),
      ∑ z ∈ Fintype.piFinset (fun _ : Fin r => Icc (-(N : ℤ)) (N : ℤ)),
        ∏ ω : Fin r → Bool,
          let v : ℤ := x + ∑ i : Fin r, if ω i then z i else 0
          if 1 ≤ v ∧ v ≤ (N : ℤ) then g v.toNat else 0 := by
  have h2r : 2 * r + 1 < 2 ^ (r + 1) := two_mul_add_one_lt_pow r hr
  have hLbig : (2 * r + 1) * N + 1 ≤ L := by
    have : (2 * r + 1) * N ≤ 2 ^ (r + 1) * N := Nat.mul_le_mul_right N h2r.le
    omega
  have h2N : 2 * N + 1 ≤ L := by
    have : 2 * N ≤ (2 * r + 1) * N := Nat.mul_le_mul_right N (by omega)
    omega
  let Sx : Finset (ZMod L) := (univ : Finset (ZMod L)).filter (fun x => x.val ∈ Icc 1 N)
  let Sz : Finset (ZMod L) := (Icc (-(N : ℤ)) (N : ℤ)).image (fun z : ℤ => (z : ZMod L))
  have hinj_z : Set.InjOn (fun z : ℤ => (z : ZMod L)) (Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := by
    intro a ha b hb hab
    have ⟨ha1, ha2⟩ := mem_Icc.mp ha
    have ⟨hb1, hb2⟩ := mem_Icc.mp hb
    have hdvd : (L : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a L).mp hab.symm
    obtain ⟨k, hk⟩ := hdvd
    have habs : |a - b| ≤ 2 * (N : ℤ) := by rw [abs_le]; constructor <;> omega
    have hLgt : 2 * (N : ℤ) < (L : ℤ) := by omega
    by_cases hk0 : k = 0
    · subst hk0; simp at hk; omega
    · have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have hmul : (L : ℤ) ≤ |a - b| := by
        rw [hk, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (L : ℤ))]
        nlinarith
      omega
  have houter : (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      g (x + ∑ i : Fin r, if ω i then t i else 0).val) =
      ∑ x ∈ Sx, ∑ t ∈ Fintype.piFinset (fun _ : Fin r => Sz), ∏ ω : Fin r → Bool,
        g (x + ∑ i : Fin r, if ω i then t i else 0).val := by
    have h1 : (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
        g (x + ∑ i : Fin r, if ω i then t i else 0).val) =
        ∑ x ∈ Sx, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
          g (x + ∑ i : Fin r, if ω i then t i else 0).val := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro x _ hx
      have hnot : x.val ∉ Icc 1 N := by simpa [Sx] using hx
      apply Finset.sum_eq_zero
      intro t _
      apply Finset.prod_eq_zero (mem_univ (fun _ : Fin r => false))
      simpa using hgsupp x.val hnot
    rw [h1]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxIcc : x.val ∈ Icc 1 N := (mem_filter.mp hx).2
    symm
    apply Finset.sum_subset (subset_univ _)
    intro t _ ht
    have hnot : ¬(∀ i, t i ∈ Sz) := by simpa [Fintype.mem_piFinset] using ht
    push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    have hnotIcc : (x + t i0).val ∉ Icc 1 N := by
      intro hmem
      apply hi0
      let z : ℤ := ((x + t i0).val : ℤ) - (x.val : ℤ)
      have hzIcc : z ∈ Icc (-(N : ℤ)) (N : ℤ) := by
        have ⟨h1, h2⟩ := mem_Icc.mp hxIcc
        have ⟨h3, h4⟩ := mem_Icc.mp hmem
        rw [mem_Icc]
        dsimp [z]; omega
      refine mem_image.mpr ⟨z, hzIcc, ?_⟩
      dsimp [z]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    let ω0 : Fin r → Bool := fun j => decide (j = i0)
    apply Finset.prod_eq_zero (mem_univ ω0)
    have hsumω : (∑ i : Fin r, if ω0 i then t i else 0) = t i0 := by simp [ω0]
    rw [hsumω]
    exact hgsupp _ hnotIcc
  rw [houter]
  refine Finset.sum_bij (fun x _ => (x.val : ℤ)) ?_ ?_ ?_ ?_
  · intro x hx
    have ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hx).2
    rw [mem_Icc]; omega
  · intro x1 _ x2 _ h12
    exact ZMod.val_injective L (by exact_mod_cast h12)
  · intro y hy
    have ⟨h1, h2⟩ := mem_Icc.mp hy
    have hy0 : 0 ≤ y := by omega
    have hylt : y.toNat < L := by omega
    refine ⟨(y.toNat : ZMod L), ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hylt, mem_Icc]
      omega
    · rw [ZMod.val_natCast_of_lt hylt]
      omega
  · intro x hx
    have hxIcc : x.val ∈ Icc 1 N := (mem_filter.mp hx).2
    symm
    refine Finset.sum_bij (fun z _ i => ((z i : ℤ) : ZMod L)) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Fintype.mem_piFinset] at hz ⊢
      intro i
      exact mem_image.mpr ⟨z i, hz i, rfl⟩
    · intro z1 hz1 z2 hz2 h12
      rw [Fintype.mem_piFinset] at hz1 hz2
      funext i
      have hi : ((z1 i : ℤ) : ZMod L) = ((z2 i : ℤ) : ZMod L) := congrFun h12 i
      exact hinj_z (hz1 i) (hz2 i) hi
    · intro t ht
      rw [Fintype.mem_piFinset] at ht
      choose z hz_mem hz_eq using fun i => mem_image.mp (ht i)
      exact ⟨z, Fintype.mem_piFinset.mpr hz_mem, funext hz_eq⟩
    · intro z hz
      rw [Fintype.mem_piFinset] at hz
      refine Finset.prod_congr rfl fun ω _ => ?_
      let v : ℤ := (x.val : ℤ) + ∑ i : Fin r, if ω i then z i else 0
      have hv_cast : ((v : ℤ) : ZMod L) = x + ∑ i : Fin r, if ω i then ((z i : ℤ) : ZMod L) else 0 := by
        dsimp [v]
        push_cast
        rw [ZMod.natCast_zmod_val]
      have hsum_abs : |∑ i : Fin r, if ω i then z i else 0| ≤ (r : ℤ) * (N : ℤ) := by
        calc |∑ i : Fin r, if ω i then z i else 0|
            ≤ ∑ i : Fin r, |if ω i then z i else 0| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin r, (N : ℤ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · have ⟨h1, h2⟩ := mem_Icc.mp (hz i)
                rw [abs_le]; constructor <;> omega
              · simp
          _ = (r : ℤ) * (N : ℤ) := by simp
      have hsum_lo : -((r : ℤ) * (N : ℤ)) ≤ ∑ i : Fin r, if ω i then z i else 0 :=
        (abs_le.mp hsum_abs).1
      have hsum_hi : (∑ i : Fin r, if ω i then z i else 0) ≤ (r : ℤ) * (N : ℤ) :=
        (abs_le.mp hsum_abs).2
      have ⟨hx1, hx2⟩ := mem_Icc.mp hxIcc
      have hv_lo : -(L : ℤ) + (N : ℤ) + 1 ≤ v := by dsimp [v]; nlinarith
      have hv_hi : v < (L : ℤ) := by dsimp [v]; nlinarith
      have hcheck := zmod_int_val_eq_iff (L := L) (N := N) hv_lo hv_hi
      rw [← hv_cast]
      dsimp only
      split_ifs with hvIcc
      · rw [hcheck.1 hvIcc]
      · exact (hgsupp _ (hcheck.2 hvIcc)).symm

private theorem gowers_sum_no_wraparound {r N L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (hr : 1 ≤ r) (hL1 : 2 ^ (r + 1) * N + 1 ≤ L1) (hL2 : 2 ^ (r + 1) * N + 1 ≤ L2)
    (g : ℕ → ℝ) (hgsupp : ∀ x ∉ Icc 1 N, g x = 0) :
    (∑ x : ZMod L1, ∑ t : Fin r → ZMod L1, ∏ ω : Fin r → Bool,
      g (x + ∑ i : Fin r, if ω i then t i else 0).val) =
    (∑ x : ZMod L2, ∑ t : Fin r → ZMod L2, ∏ ω : Fin r → Bool,
      g (x + ∑ i : Fin r, if ω i then t i else 0).val) := by
  rw [gowers_sum_eq_int_sum hr hL1 g hgsupp, gowers_sum_eq_int_sum hr hL2 g hgsupp]

private theorem gowers_succ_split {r L : ℕ} [NeZero L] (h : ℕ → ℝ) :
    (∑ x : ZMod L, ∑ t : Fin (r + 1) → ZMod L, ∏ ω : Fin (r + 1) → Bool,
      h (x + ∑ i : Fin (r + 1), if ω i then t i else 0).val) =
    ∑ a : ZMod L, ∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      (fun y : ℕ => h y * h (((y : ZMod L) + a).val))
        (x + ∑ i : Fin r, if ω i then t i else 0).val := by
  have hinner : ∀ x : ZMod L,
      (∑ t : Fin (r + 1) → ZMod L, ∏ ω : Fin (r + 1) → Bool,
        h (x + ∑ i : Fin (r + 1), if ω i then t i else 0).val) =
      ∑ a : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
        (h (x + ∑ i : Fin r, if ω i then t i else 0).val *
         h ((x + ∑ i : Fin r, if ω i then t i else 0) + a).val) := by
    intro x
    let et : (Fin (r + 1) → ZMod L) ≃ (ZMod L × (Fin r → ZMod L)) :=
      { toFun := fun t => (t (Fin.last r), fun i => t i.castSucc)
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun t => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun ⟨a, t⟩ => by
          ext
          · simp
          · simp }
    rw [Fintype.sum_equiv et _ (fun p => ∏ ω : Fin r → Bool,
      (h (x + ∑ i : Fin r, if ω i then p.2 i else 0).val *
       h ((x + ∑ i : Fin r, if ω i then p.2 i else 0) + p.1).val))]
    · rw [Fintype.sum_prod_type]
    · intro t
      let eω : (Fin (r + 1) → Bool) ≃ (Bool × (Fin r → Bool)) :=
        { toFun := fun ω => (ω (Fin.last r), fun i => ω i.castSucc)
          invFun := fun p => Fin.snoc p.2 p.1
          left_inv := fun ω => by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          right_inv := fun ⟨b, ω⟩ => by
            ext <;> simp }
      rw [Fintype.prod_equiv eω _ (fun p =>
        h (x + (∑ i : Fin r, if p.2 i then t i.castSucc else 0) +
          (if p.1 then t (Fin.last r) else 0)).val)]
      · rw [Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ω _ => ?_
        simp [et, mul_comm]
      · intro ω
        congr 2
        rw [Fin.sum_univ_castSucc]
        simp [eω, add_assoc]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun ω _ => ?_
  simp only [ZMod.natCast_zmod_val]

private theorem gowers_deriv_neg_eq {r N L : ℕ} [NeZero L] (hL : 2 * N + 1 ≤ L)
    (h : ℕ → ℝ) (hhsupp : ∀ x ∉ Icc 1 N, h x = 0) {k : ℕ} (hk : k ∈ Icc 1 (N - 1)) :
    (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      (fun y : ℕ => h y * h (((y : ZMod L) + (-(k : ZMod L))).val))
        (x + ∑ i : Fin r, if ω i then t i else 0).val) =
    (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      (fun y : ℕ => h y * h (y + k))
        (x + ∑ i : Fin r, if ω i then t i else 0).val) := by
  have h1 : (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      (fun y : ℕ => h y * h (((y : ZMod L) + (-(k : ZMod L))).val))
        (x + ∑ i : Fin r, if ω i then t i else 0).val) =
      ∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
        (fun y : ℕ => h y * h (((y : ZMod L) + (k : ZMod L)).val))
          (x + ∑ i : Fin r, if ω i then t i else 0).val := by
    refine Fintype.sum_equiv (Equiv.addRight (-(k : ZMod L))) _ _ fun x => ?_
    refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun ω _ => ?_
    have heq1 : x + (-(k : ZMod L)) + ∑ i : Fin r, (if ω i then t i else 0) + (k : ZMod L) =
        x + ∑ i : Fin r, if ω i then t i else 0 := by ring
    have heq2 : x + ∑ i : Fin r, (if ω i then t i else 0) + (-(k : ZMod L)) =
        x + (-(k : ZMod L)) + ∑ i : Fin r, if ω i then t i else 0 := by ring
    dsimp
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, heq1, heq2, mul_comm]
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
    Finset.prod_congr rfl fun ω _ => ?_
  set y := (x + ∑ i : Fin r, if ω i then t i else 0).val
  by_cases hy : y ∈ Icc 1 N
  · have hyN : y ≤ N := (mem_Icc.mp hy).2
    have hkN : k ≤ N - 1 := (mem_Icc.mp hk).2
    have hlt : y + k < L := by omega
    have hval : ((y : ZMod L) + (k : ZMod L)).val = y + k := by
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
    dsimp only
    rw [hval]
  · simp [hhsupp y hy]

private theorem gowers_deriv_pos_eq {r N L : ℕ} [NeZero L] (hL : 2 * N + 1 ≤ L)
    (h : ℕ → ℝ) (hhsupp : ∀ x ∉ Icc 1 N, h x = 0) {k : ℕ} (hk : k ∈ Icc 1 (N - 1)) :
    (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      (fun y : ℕ => h y * h (((y : ZMod L) + (k : ZMod L)).val))
        (x + ∑ i : Fin r, if ω i then t i else 0).val) =
    (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      (fun y : ℕ => h y * h (y + k))
        (x + ∑ i : Fin r, if ω i then t i else 0).val) := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
    Finset.prod_congr rfl fun ω _ => ?_
  set y := (x + ∑ i : Fin r, if ω i then t i else 0).val
  by_cases hy : y ∈ Icc 1 N
  · have hyN : y ≤ N := (mem_Icc.mp hy).2
    have hkN : k ≤ N - 1 := (mem_Icc.mp hk).2
    have hlt : y + k < L := by omega
    have hval : ((y : ZMod L) + (k : ZMod L)).val = y + k := by
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
    dsimp only
    rw [hval]
  · simp [hhsupp y hy]

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  open Finset OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 in
  intro r hr N ε h hN hεpos hεle1 hhbd hhsupp Lbig Lsmall hgt
  haveI : NeZero Lbig := ⟨by dsimp [Lbig]; omega⟩
  haveI : NeZero Lsmall := ⟨by dsimp [Lsmall]; omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLbig_pos : (0 : ℝ) < (Lbig : ℝ) := by exact_mod_cast (NeZero.pos Lbig)
  have hLsmall_pos : (0 : ℝ) < (Lsmall : ℝ) := by exact_mod_cast (NeZero.pos Lsmall)
  have hNLbig : N + 1 ≤ Lbig := by
    have : 4 ≤ 2 ^ (r + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp [Lbig]; nlinarith
  have h2NLbig : 2 * N + 1 ≤ Lbig := by
    have : 4 ≤ 2 ^ (r + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp [Lbig]; nlinarith
  have hLsmall_le_Lbig : Lsmall ≤ Lbig := by
    have : 2 ^ (r + 1) ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp [Lsmall, Lbig]; nlinarith
  by_cases hNsmall : (N : ℝ) < 2 / ε ^ (2 ^ (r + 1))
  · left
    have hl1_gt : ε ^ (2 ^ (r + 1)) * (N : ℝ) < ∑ x ∈ Icc 1 N, |h x| := by
      have h1 := gowers_sum_le_N_pow_mul_l1 (m := r + 1) hNLbig h hhbd hhsupp
      have h2 : ε ^ (2 ^ (r + 1)) * (Lbig : ℝ) ^ (r + 2) <
          (N : ℝ) ^ (r + 1) * ∑ x ∈ Icc 1 N, |h x| := by
        have hgt' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (Lbig : ℝ) ^ (r + 2))).mp hgt
        exact hgt'.trans_le h1
      have hNleL : (N : ℝ) ≤ (Lbig : ℝ) := by exact_mod_cast (show N ≤ Lbig by omega)
      have hpow : (N : ℝ) ^ (r + 2) ≤ (Lbig : ℝ) ^ (r + 2) :=
        pow_le_pow_left₀ hNpos.le hNleL (r + 2)
      have h3 : ε ^ (2 ^ (r + 1)) * (N : ℝ) ^ (r + 2) <
          (N : ℝ) ^ (r + 1) * ∑ x ∈ Icc 1 N, |h x| := by
        calc ε ^ (2 ^ (r + 1)) * (N : ℝ) ^ (r + 2)
            ≤ ε ^ (2 ^ (r + 1)) * (Lbig : ℝ) ^ (r + 2) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ < (N : ℝ) ^ (r + 1) * ∑ x ∈ Icc 1 N, |h x| := h2
      have h4 : (N : ℝ) ^ (r + 1) * (ε ^ (2 ^ (r + 1)) * (N : ℝ)) <
          (N : ℝ) ^ (r + 1) * ∑ x ∈ Icc 1 N, |h x| := by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h3
      exact lt_of_mul_lt_mul_left h4 (by positivity)
    have hcs : (∑ x ∈ Icc 1 N, |h x|) ^ 2 ≤ (N : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, (|h x| - |h y|) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, (|h x| - |h y|) ^ 2) =
          2 * (N : ℝ) * (∑ x ∈ Icc 1 N, (h x) ^ 2) - 2 * (∑ x ∈ Icc 1 N, |h x|) ^ 2 := by
        have h1 : ∀ x y : ℕ, (|h x| - |h y|) ^ 2 = (h x) ^ 2 - 2 * (|h x| * |h y|) + (h y) ^ 2 := by
          intro x y; rw [sub_sq, sq_abs, sq_abs]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have hcard : ((Icc 1 N).card : ℝ) = (N : ℝ) := by simp
        rw [hcard]
        ring
      linarith
    have hl2_gt : (ε ^ (2 ^ (r + 1))) ^ 2 * (N : ℝ) < ∑ x ∈ Icc 1 N, (h x) ^ 2 := by
      have hsq : (ε ^ (2 ^ (r + 1)) * (N : ℝ)) ^ 2 < (∑ x ∈ Icc 1 N, |h x|) ^ 2 :=
        pow_lt_pow_left₀ hl1_gt (by positivity) (by norm_num)
      have hcomb : (ε ^ (2 ^ (r + 1)) * (N : ℝ)) ^ 2 < (N : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 :=
        hsq.trans_le hcs
      have hrew : (N : ℝ) * ((ε ^ (2 ^ (r + 1))) ^ 2 * (N : ℝ)) <
          (N : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left hrew hNpos.le
    obtain ⟨α, β, hcos_sq⟩ := exists_cos_of_l2 (by omega) h hhsupp
    refine ⟨α, β, ?_⟩
    have htarget_sq : ((ε ^ (3 * 2 ^ r) / 2) * (N : ℝ)) ^ 2 ≤
        (∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))) ^ 2 := by
      have hNε : (N : ℝ) * ε ^ (2 ^ (r + 1)) < 2 := (lt_div_iff₀ (by positivity)).mp hNsmall
      have hpow_eq : (ε ^ (3 * 2 ^ r)) ^ 2 = (ε ^ (2 ^ (r + 1))) ^ 2 * ε ^ (2 ^ (r + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      have hstep : ((ε ^ (3 * 2 ^ r) / 2) * (N : ℝ)) ^ 2 ≤
          ((ε ^ (2 ^ (r + 1))) ^ 2 * (N : ℝ)) / 2 := by
        have hrew : ((ε ^ (3 * 2 ^ r) / 2) * (N : ℝ)) ^ 2 =
            (((ε ^ (2 ^ (r + 1))) ^ 2 * (N : ℝ)) / 4) * ((N : ℝ) * ε ^ (2 ^ (r + 1))) := by
          rw [mul_pow, div_pow, hpow_eq]; ring
        rw [hrew]
        have hpos : 0 ≤ ((ε ^ (2 ^ (r + 1))) ^ 2 * (N : ℝ)) / 4 := by positivity
        nlinarith
      linarith
    nlinarith [sq_abs (∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))),
      abs_nonneg (∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))),
      show (0 : ℝ) ≤ (ε ^ (3 * 2 ^ r) / 2) * (N : ℝ) by positivity]
  · right
    push Not at hNsmall
    -- Split the U^{r+1} sum over shifts a in ZMod Lbig
    let Spos : Finset (ZMod Lbig) := (Icc 1 (N - 1)).image (fun k : ℕ => (k : ZMod Lbig))
    let Sneg : Finset (ZMod Lbig) := (Icc 1 (N - 1)).image (fun k : ℕ => -(k : ZMod Lbig))
    let Skeep : Finset (ZMod Lbig) := insert 0 (Spos ∪ Sneg)
    have hterm_zero : ∀ a : ZMod Lbig, a ∉ Skeep →
        (∑ x : ZMod Lbig, ∑ t : Fin r → ZMod Lbig, ∏ ω : Fin r → Bool,
          (fun y : ℕ => h y * h (((y : ZMod Lbig) + a).val))
            (x + ∑ i : Fin r, if ω i then t i else 0).val) = 0 := by
      intro a ha
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro t _
      apply Finset.prod_eq_zero (mem_univ (fun _ : Fin r => false))
      have h0 : (x + ∑ i : Fin r, if (fun _ : Fin r => false) i then t i else 0).val = x.val := by simp
      rw [h0]
      by_cases hx : x.val ∈ Icc 1 N
      · by_cases hxa : ((x.val : ZMod Lbig) + a).val ∈ Icc 1 N
        · exfalso
          apply ha
          rw [ZMod.natCast_zmod_val] at hxa
          have ⟨hx1, hx2⟩ := mem_Icc.mp hx
          have ⟨hxa1, hxa2⟩ := mem_Icc.mp hxa
          by_cases hcmp : x.val = (x + a).val
          · have ha0 : a = 0 := by
              have hxe : x = x + a := ZMod.val_injective Lbig hcmp
              simpa using (eq_sub_of_add_eq hxe.symm).symm
            rw [ha0]; exact mem_insert_self 0 _
          · by_cases hlt : x.val < (x + a).val
            · let k := (x + a).val - x.val
              have hk : k ∈ Icc 1 (N - 1) := by rw [mem_Icc]; omega
              have ha_eq : a = (k : ZMod Lbig) := by
                have hnat : x.val + k = (x + a).val := by omega
                have hz : (x.val : ZMod Lbig) + (k : ZMod Lbig) = ((x + a).val : ZMod Lbig) := by
                  rw [← Nat.cast_add, hnat]
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
                linear_combination -hz
              rw [ha_eq]
              exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨k, hk, rfl⟩))
            · let k := x.val - (x + a).val
              have hk : k ∈ Icc 1 (N - 1) := by rw [mem_Icc]; omega
              have ha_eq : a = -(k : ZMod Lbig) := by
                have hnat : (x + a).val + k = x.val := by omega
                have hz : ((x + a).val : ZMod Lbig) + (k : ZMod Lbig) = (x.val : ZMod Lbig) := by
                  rw [← Nat.cast_add, hnat]
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
                linear_combination hz
              rw [ha_eq]
              exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨k, hk, rfl⟩))
        · dsimp only; rw [hhsupp _ hxa, mul_zero]
      · dsimp only; rw [hhsupp _ hx, zero_mul]
    have hdisj_pn : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨k1, hk1, rfl⟩ := mem_image.mp ha1
      obtain ⟨k2, hk2, h2⟩ := mem_image.mp ha2
      have hsum0 : ((k1 + k2 : ℕ) : ZMod Lbig) = 0 := by
        push_cast; linear_combination -h2
      have hlt : k1 + k2 < Lbig := by
        have := (mem_Icc.mp hk1).2
        have := (mem_Icc.mp hk2).2
        omega
      have hpos : 0 < k1 + k2 := by
        have := (mem_Icc.mp hk1).1
        omega
      have hval := congrArg ZMod.val hsum0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
      omega
    have hnot0_pos : (0 : ZMod Lbig) ∉ Spos := by
      intro h0
      obtain ⟨k, hk, hk0⟩ := mem_image.mp h0
      have hlt : k < Lbig := by have := (mem_Icc.mp hk).2; omega
      have hpos : 0 < k := (mem_Icc.mp hk).1
      have hval := congrArg ZMod.val hk0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
      omega
    have hnot0_neg : (0 : ZMod Lbig) ∉ Sneg := by
      intro h0
      obtain ⟨k, hk, hk0⟩ := mem_image.mp h0
      have hk0' : (k : ZMod Lbig) = 0 := by linear_combination -hk0
      have hlt : k < Lbig := by have := (mem_Icc.mp hk).2; omega
      have hpos : 0 < k := (mem_Icc.mp hk).1
      have hval := congrArg ZMod.val hk0'
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
      omega
    have hnot0 : (0 : ZMod Lbig) ∉ Spos ∪ Sneg := by
      simp [hnot0_pos, hnot0_neg]
    have hinj_pos : Set.InjOn (fun k : ℕ => (k : ZMod Lbig)) (Icc 1 (N - 1) : Set ℕ) := by
      intro k1 hk1 k2 hk2 h12
      have hlt1 : k1 < Lbig := by have := (mem_Icc.mp hk1).2; omega
      have hlt2 : k2 < Lbig := by have := (mem_Icc.mp hk2).2; omega
      have hval := congrArg ZMod.val h12
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have hinj_neg : Set.InjOn (fun k : ℕ => -(k : ZMod Lbig)) (Icc 1 (N - 1) : Set ℕ) := by
      intro k1 hk1 k2 hk2 h12
      exact hinj_pos hk1 hk2 (by linear_combination -h12)
    let Ubig (f : ℕ → ℝ) : ℝ :=
      ∑ x : ZMod Lbig, ∑ t : Fin r → ZMod Lbig, ∏ ω : Fin r → Bool,
        f (x + ∑ i : Fin r, if ω i then t i else 0).val
    let Usmall (f : ℕ → ℝ) : ℝ :=
      ∑ x : ZMod Lsmall, ∑ t : Fin r → ZMod Lsmall, ∏ ω : Fin r → Bool,
        f (x + ∑ i : Fin r, if ω i then t i else 0).val
    have hsplit : (∑ x : ZMod Lbig, ∑ t : Fin (r + 1) → ZMod Lbig, ∏ ω : Fin (r + 1) → Bool,
        h (x + ∑ i : Fin (r + 1), if ω i then t i else 0).val) =
        Ubig (fun y => h y * h y) + 2 * ∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k)) := by
      rw [gowers_succ_split]
      have hsub : (∑ a : ZMod Lbig, Ubig (fun y => h y * h (((y : ZMod Lbig) + a).val))) =
          ∑ a ∈ Skeep, Ubig (fun y => h y * h (((y : ZMod Lbig) + a).val)) := by
        symm
        exact Finset.sum_subset (subset_univ _) fun a _ ha => hterm_zero a ha
      change (∑ a : ZMod Lbig, Ubig (fun y => h y * h (((y : ZMod Lbig) + a).val))) = _
      rw [hsub, Finset.sum_insert hnot0, Finset.sum_union hdisj_pn]
      have h0eq : Ubig (fun y => h y * h (((y : ZMod Lbig) + 0).val)) = Ubig (fun y => h y * h y) := by
        dsimp [Ubig]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
          Finset.prod_congr rfl fun ω _ => ?_
        simp only [add_zero, ZMod.natCast_zmod_val]
      have hpos_eq : (∑ a ∈ Spos, Ubig (fun y => h y * h (((y : ZMod Lbig) + a).val))) =
          ∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k)) := by
        rw [Finset.sum_image hinj_pos]
        refine Finset.sum_congr rfl fun k hk => ?_
        dsimp only [Ubig, Usmall]
        rw [gowers_deriv_pos_eq h2NLbig h hhsupp hk]
        exact gowers_sum_no_wraparound (by omega) hLsmall_le_Lbig le_rfl (fun y => h y * h (y + k))
          (fun y hy => by rw [hhsupp y hy, zero_mul])
      have hneg_eq : (∑ a ∈ Sneg, Ubig (fun y => h y * h (((y : ZMod Lbig) + a).val))) =
          ∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k)) := by
        rw [Finset.sum_image hinj_neg]
        refine Finset.sum_congr rfl fun k hk => ?_
        dsimp only [Ubig, Usmall]
        rw [gowers_deriv_neg_eq h2NLbig h hhsupp hk]
        exact gowers_sum_no_wraparound (by omega) hLsmall_le_Lbig le_rfl (fun y => h y * h (y + k))
          (fun y hy => by rw [hhsupp y hy, zero_mul])
      rw [h0eq, hpos_eq, hneg_eq]
      ring
    -- Bound the a = 0 term
    have hzero_bd : Ubig (fun y => h y * h y) / (Lbig : ℝ) ^ (r + 2) ≤ ε ^ (2 ^ (r + 1)) / 2 := by
      have h1 : Ubig (fun y => h y * h y) ≤ (N : ℝ) ^ (r + 1) := by
        refine gowers_sum_le_N_pow_succ (m := r) hNLbig (fun y => h y * h y) ?_ ?_
        · intro y; rw [abs_mul]; nlinarith [hhbd y, abs_nonneg (h y)]
        · intro y hy; rw [hhsupp y hy, zero_mul]
      have hNleL : (N : ℝ) ≤ (Lbig : ℝ) := by exact_mod_cast (show N ≤ Lbig by omega)
      have h2 : (N : ℝ) ^ (r + 1) / (Lbig : ℝ) ^ (r + 2) ≤ 1 / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hNpos, one_mul]
        have : (N : ℝ) ^ (r + 1) * (N : ℝ) = (N : ℝ) ^ (r + 2) := by ring
        rw [this]
        exact pow_le_pow_left₀ hNpos.le hNleL (r + 2)
      have h3 : 1 / (N : ℝ) ≤ ε ^ (2 ^ (r + 1)) / 2 := by
        rw [div_le_div_iff₀ hNpos (by norm_num)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ (2 ^ (r + 1)))).mp hNsmall
        linarith
      have h4 : Ubig (fun y => h y * h y) / (Lbig : ℝ) ^ (r + 2) ≤
          (N : ℝ) ^ (r + 1) / (Lbig : ℝ) ^ (r + 2) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      exact h4.trans (h2.trans h3)
    -- Therefore the sum over k in Icc 1 (N-1) is large
    have hsum_k_gt : (ε ^ (2 ^ (r + 1)) / 4) * (N : ℝ) <
        ∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1) := by
      have hgt_rew : ε ^ (2 ^ (r + 1)) <
          Ubig (fun y => h y * h y) / (Lbig : ℝ) ^ (r + 2) +
          2 * (∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k))) / (Lbig : ℝ) ^ (r + 2) := by
        rw [hsplit, add_div] at hgt
        exact hgt
      have hpos_gt : ε ^ (2 ^ (r + 1)) / 4 <
          (∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k))) / (Lbig : ℝ) ^ (r + 2) := by
        rw [mul_div_assoc] at hgt_rew
        linarith
      have hLbig_mul : (ε ^ (2 ^ (r + 1)) / 4) * (Lbig : ℝ) <
          (∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k))) / (Lbig : ℝ) ^ (r + 1) := by
        have hrew : (∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k))) / (Lbig : ℝ) ^ (r + 2) =
            ((∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k))) / (Lbig : ℝ) ^ (r + 1)) / (Lbig : ℝ) := by
          rw [div_div, ← pow_succ]
        rw [hrew, lt_div_iff₀ hLbig_pos] at hpos_gt
        exact hpos_gt
      have hNleL : (N : ℝ) ≤ (Lbig : ℝ) := by exact_mod_cast (show N ≤ Lbig by omega)
      rw [← Finset.sum_div]
      calc (ε ^ (2 ^ (r + 1)) / 4) * (N : ℝ)
          ≤ (ε ^ (2 ^ (r + 1)) / 4) * (Lbig : ℝ) :=
            mul_le_mul_of_nonneg_left hNleL (by positivity)
        _ < (∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k))) / (Lbig : ℝ) ^ (r + 1) :=
            hLbig_mul
    -- Markov on Icc 1 (N - 1)
    let H : Finset ℕ := (Icc 1 (N - 1)).filter
      (fun k => ε ^ (2 ^ (r + 1)) / 8 < Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1))
    refine ⟨H, filter_subset _ _, ?_, ?_⟩
    · have hterm_le1 : ∀ k ∈ Icc 1 (N - 1),
          Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1) ≤ 1 := by
        intro k _
        have hNLsmall : N + 1 ≤ Lsmall := by
          have : 4 ≤ 2 ^ (r + 1) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          dsimp [Lsmall]; nlinarith
        have hu1 : Usmall (fun y => h y * h (y + k)) ≤ (N : ℝ) ^ (r + 1) := by
          refine gowers_sum_le_N_pow_succ (m := r) hNLsmall (fun y => h y * h (y + k)) ?_ ?_
          · intro y; rw [abs_mul]; nlinarith [hhbd y, hhbd (y + k), abs_nonneg (h y), abs_nonneg (h (y + k))]
          · intro y hy; rw [hhsupp y hy, zero_mul]
        have hNleL : (N : ℝ) ^ (r + 1) ≤ (Lbig : ℝ) ^ (r + 1) :=
          pow_le_pow_left₀ hNpos.le (by exact_mod_cast (show N ≤ Lbig by omega)) (r + 1)
        exact (div_le_one (by positivity)).mpr (hu1.trans hNleL)
      have hsplitH : (∑ k ∈ Icc 1 (N - 1), Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1)) ≤
          (H.card : ℝ) + (N : ℝ) * (ε ^ (2 ^ (r + 1)) / 8) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (N - 1))
          (fun k => ε ^ (2 ^ (r + 1)) / 8 < Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1))]
        have hA : (∑ k ∈ H, Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1)) ≤ (H.card : ℝ) := by
          calc (∑ k ∈ H, Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1))
              ≤ ∑ _k ∈ H, (1 : ℝ) := Finset.sum_le_sum fun k hk => hterm_le1 k (filter_subset _ _ hk)
            _ = (H.card : ℝ) := by simp
        have hB : (∑ k ∈ (Icc 1 (N - 1)).filter
            (fun k => ¬(ε ^ (2 ^ (r + 1)) / 8 < Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1))),
            Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1)) ≤
            (N : ℝ) * (ε ^ (2 ^ (r + 1)) / 8) := by
          have hcardB : (((Icc 1 (N - 1)).filter
              (fun k => ¬(ε ^ (2 ^ (r + 1)) / 8 < Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1)))).card : ℝ) ≤ (N : ℝ) := by
            have hc1 : ((Icc 1 (N - 1)).filter
                (fun k => ¬(ε ^ (2 ^ (r + 1)) / 8 < Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1)))).card ≤
                (Icc 1 (N - 1)).card := card_le_card (filter_subset _ _)
            have hc2 : (Icc 1 (N - 1)).card ≤ N := by simp
            exact_mod_cast hc1.trans hc2
          calc _ ≤ ∑ _k ∈ (Icc 1 (N - 1)).filter
                  (fun k => ¬(ε ^ (2 ^ (r + 1)) / 8 < Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1))),
                  (ε ^ (2 ^ (r + 1)) / 8) := by
                refine Finset.sum_le_sum fun k hk => ?_
                exact not_lt.mp (mem_filter.mp hk).2
            _ = (((Icc 1 (N - 1)).filter
                  (fun k => ¬(ε ^ (2 ^ (r + 1)) / 8 < Usmall (fun y => h y * h (y + k)) / (Lbig : ℝ) ^ (r + 1)))).card : ℝ) *
                  (ε ^ (2 ^ (r + 1)) / 8) := by simp
            _ ≤ (N : ℝ) * (ε ^ (2 ^ (r + 1)) / 8) :=
                mul_le_mul_of_nonneg_right hcardB (by positivity)
        exact add_le_add hA hB
      linarith
    · intro a ha
      have ha_gt : ε ^ (2 ^ (r + 1)) / 8 < Usmall (fun y => h y * h (y + a)) / (Lbig : ℝ) ^ (r + 1) :=
        (mem_filter.mp ha).2
      have hU_pos : 0 < Usmall (fun y => h y * h (y + a)) := by
        have h0 : (0 : ℝ) < Usmall (fun y => h y * h (y + a)) / (Lbig : ℝ) ^ (r + 1) :=
          lt_trans (by positivity) ha_gt
        exact (div_pos_iff_of_pos_right (by positivity)).mp h0
      have hpow_le : (Lsmall : ℝ) ^ (r + 1) ≤ (Lbig : ℝ) ^ (r + 1) :=
        pow_le_pow_left₀ hLsmall_pos.le (by exact_mod_cast hLsmall_le_Lbig) (r + 1)
      have hdiv_le : Usmall (fun y => h y * h (y + a)) / (Lbig : ℝ) ^ (r + 1) ≤
          Usmall (fun y => h y * h (y + a)) / (Lsmall : ℝ) ^ (r + 1) :=
        div_le_div_of_nonneg_left hU_pos.le (by positivity) hpow_le
      have h2pow : (8 : ℝ) ≤ (2 : ℝ) ^ (2 ^ r) := by
        have h4 : 4 ≤ 2 ^ r := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
        calc (8 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 ^ r) := pow_le_pow_right₀ (by norm_num) h4
      have heps_le : (ε ^ 2 / 2) ^ (2 ^ r) ≤ ε ^ (2 ^ (r + 1)) / 8 := by
        rw [div_pow, ← pow_mul, show 2 * 2 ^ r = 2 ^ (r + 1) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h2pow
      exact heps_le.trans_lt (ha_gt.trans_le hdiv_le)
