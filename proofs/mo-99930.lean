import OMAStatements.S_mo_99930
import Mathlib

namespace OMA_H_S
open OMA.S_mo_99930 Polynomial

noncomputable def mkq (n : ℕ) : Polynomial ℤ →+* WilesModel n := Ideal.Quotient.mk _

noncomputable def x (n : ℕ) : WilesModel n := mkq n X

theorem aug_mk (n : ℕ) (p : Polynomial ℤ) : wilesAug n (mkq n p) = p.eval 0 := rfl

theorem aug_x (n : ℕ) : wilesAug n (x n) = 0 := by
  rw [x, aug_mk, eval_X]

theorem x_sq (n : ℕ) : x n * x n = (n : WilesModel n) * x n := by
  have h : mkq n (X * (X - C (n : ℤ))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_mul, map_sub] at h
  have e : mkq n (C (n : ℤ)) = (n : WilesModel n) := by simp
  rw [e] at h
  unfold x
  linear_combination h

theorem decomp (n : ℕ) (r : WilesModel n) :
    ∃ s, r = (wilesAug n r : WilesModel n) + x n * s := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  change ∃ s, mkq n p = (wilesAug n (mkq n p) : WilesModel n) + x n * s
  refine ⟨mkq n p.divX, ?_⟩
  rw [aug_mk, ← coeff_zero_eq_eval_zero]
  conv_lhs => rw [← X_mul_divX_add p]
  rw [map_add, map_mul, add_comm]
  congr 1

theorem ideal_eq (n : ℕ) : wilesAugIdeal n = Ideal.span {x n} := by
  apply le_antisymm
  · intro r hr
    obtain ⟨s, hs⟩ := decomp n r
    have h0 : wilesAug n r = 0 := hr
    rw [h0, Int.cast_zero, zero_add] at hs
    rw [Ideal.mem_span_singleton]
    exact ⟨s, hs⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact aug_x n

theorem mul_x (n : ℕ) (r : WilesModel n) (h : r * x n = 0) : (n : ℤ) ∣ wilesAug n r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  change mkq n p * mkq n X = 0 at h
  change (n : ℤ) ∣ wilesAug n (mkq n p)
  rw [← map_mul] at h
  have h' := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  rw [mul_comm p X] at h'
  obtain ⟨s, hs⟩ := (mul_dvd_mul_iff_left (X_ne_zero (R := ℤ))).1 h'
  rw [aug_mk, hs]
  simp

theorem sq_mem (n : ℕ) (k : ℤ) :
    (k : WilesModel n) * x n ∈ (wilesAugIdeal n) ^ 2 ↔ (n : ℤ) ∣ k := by
  rw [ideal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq, x_sq]
  constructor
  · rintro ⟨s, hs⟩
    have h : ((k : WilesModel n) - (n : WilesModel n) * s) * x n = 0 := by
      linear_combination hs
    have h2 := mul_x n _ h
    rw [map_sub, map_mul, map_intCast, map_natCast, Int.cast_id] at h2
    have h3 := dvd_add h2 (dvd_mul_right (n : ℤ) (wilesAug n s))
    simpa using h3
  · rintro ⟨c, rfl⟩
    exact ⟨(c : WilesModel n), by push_cast; ring⟩

theorem cot (n : ℕ) (hn : 0 < n) : Nat.card (cotangent (wilesAug n)) = n := by
  let g : Fin n → cotangent (wilesAug n) := fun a =>
    ⟨Ideal.Quotient.mk _ (((a.val : ℤ) : WilesModel n) * x n),
      ⟨_, Ideal.mul_mem_left _ _ (aug_x n), rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      have h1 := Ideal.Quotient.eq.1 (congrArg Subtype.val h)
      rw [← sub_mul, ← Int.cast_sub] at h1
      have h2 := (sq_mem n _).1 h1
      have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by
        have := a.isLt; have := b.isLt; rw [abs_lt]; omega)
      apply Fin.ext; omega
    · rintro ⟨y, r, hr, rfl⟩
      have hr' : r ∈ wilesAugIdeal n := hr
      rw [ideal_eq, Ideal.mem_span_singleton] at hr'
      obtain ⟨s, hs⟩ := hr'
      set k := wilesAug n s with hk
      have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : k % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
      refine ⟨⟨(k % (n : ℤ)).toNat, by omega⟩, Subtype.ext ?_⟩
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ r
      rw [Ideal.Quotient.eq]
      change (((k % (n : ℤ)).toNat : ℤ) : WilesModel n) * x n - r ∈ (wilesAugIdeal n) ^ 2
      rw [Int.toNat_of_nonneg h0]
      obtain ⟨t, ht⟩ := decomp n s
      rw [← hk] at ht
      have e : (((k % (n : ℤ)) : ℤ) : WilesModel n) * x n - r
          = (((k % (n : ℤ) - k) : ℤ) : WilesModel n) * x n - (x n * x n) * t := by
        rw [hs]; conv_lhs => rw [ht]
        push_cast; ring
      rw [e]
      refine sub_mem ((sq_mem n _).2 ?_) (Ideal.mul_mem_right _ _ ?_)
      · rw [Int.emod_def]; exact ⟨-(k / n), by ring⟩
      · rw [sq]; exact Ideal.mul_mem_mul (aug_x n) (aug_x n)
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_fin]

def E {m k : ℕ} (r : WilesModel m) (y : ZMod k) : WilesExt m k := (r, y)

theorem extsq (m k : ℕ) (z : WilesExt m k) :
    z ∈ (RingHom.ker (wilesExtAug m k)) ^ 2 ↔
      z.1 ∈ (wilesAugIdeal m) ^ 2 ∧ z.2 = 0 := by
  constructor
  · intro h
    rw [sq] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have ha' : wilesAug m a.1 = 0 := ha
      have hb' : wilesAug m b.1 = 0 := hb
      refine ⟨?_, ?_⟩
      · rw [sq]; exact Ideal.mul_mem_mul ha' hb'
      · change (wilesAug m a.1 : ZMod k) * b.2 + (wilesAug m b.1 : ZMod k) * a.2 = 0
        rw [ha', hb']; simp
    · refine ⟨add_mem ha.1 hb.1, ?_⟩
      change a.2 + b.2 = 0
      rw [ha.2, hb.2, add_zero]
  · rintro ⟨h1, h2⟩
    have key : ∀ r ∈ (wilesAugIdeal m) ^ 2,
        (E r 0 : WilesExt m k) ∈ (RingHom.ker (wilesExtAug m k)) ^ 2 := by
      intro r hr
      rw [sq] at hr
      refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · have e : (E (a * b) 0 : WilesExt m k) = E a 0 * E b 0 := by
          refine Prod.ext rfl ?_
          change (0 : ZMod k) = (wilesAug m a : ZMod k) * 0 + (wilesAug m b : ZMod k) * 0
          simp
        rw [e, sq]
        exact Ideal.mul_mem_mul (show E a 0 ∈ RingHom.ker (wilesExtAug m k) from ha)
          (show E b 0 ∈ RingHom.ker (wilesExtAug m k) from hb)
      · have e : (E (a + b) 0 : WilesExt m k) = E a 0 + E b 0 :=
          Prod.ext rfl (add_zero (0 : ZMod k)).symm
        rw [e]; exact add_mem ha hb
    have e : z = E z.1 0 := Prod.ext rfl h2
    rw [e]; exact key _ h1

theorem cotE (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    Nat.card (cotangent (wilesExtAug m k)) = m * k := by
  haveI : NeZero k := ⟨by omega⟩
  let g : Fin m × ZMod k → cotangent (wilesExtAug m k) := fun a =>
    ⟨Ideal.Quotient.mk _ (E (((a.1.val : ℤ) : WilesModel m) * x m) a.2),
      ⟨_, (show wilesAug m (((a.1.val : ℤ) : WilesModel m) * x m) = 0 by
        rw [map_mul, aug_x, mul_zero]), rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      have h1 := Ideal.Quotient.eq.1 (congrArg Subtype.val h)
      rw [extsq] at h1
      obtain ⟨h1, h4⟩ := h1
      change ((a.1.val : ℤ) : WilesModel m) * x m - ((b.1.val : ℤ) : WilesModel m) * x m ∈ _ at h1
      change a.2 - b.2 = 0 at h4
      rw [← sub_mul, ← Int.cast_sub] at h1
      have h2 := (sq_mem m _).1 h1
      have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by
        have := a.1.isLt; have := b.1.isLt; rw [abs_lt]; omega)
      exact Prod.ext (Fin.ext (by omega)) (sub_eq_zero.1 h4)
    · rintro ⟨y, r, hr, rfl⟩
      have hr' : r.1 ∈ wilesAugIdeal m := hr
      rw [ideal_eq, Ideal.mem_span_singleton] at hr'
      obtain ⟨s, hs⟩ := hr'
      set c := wilesAug m s with hc
      have h0 : 0 ≤ c % (m : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : c % (m : ℤ) < m := Int.emod_lt_of_pos _ (by omega)
      refine ⟨(⟨(c % (m : ℤ)).toNat, by omega⟩, r.2), Subtype.ext ?_⟩
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ r
      rw [Ideal.Quotient.eq, extsq]
      refine ⟨?_, sub_self r.2⟩
      change (((c % (m : ℤ)).toNat : ℤ) : WilesModel m) * x m - r.1 ∈ (wilesAugIdeal m) ^ 2
      rw [Int.toNat_of_nonneg h0]
      obtain ⟨t, ht⟩ := decomp m s
      rw [← hc] at ht
      have e : (((c % (m : ℤ)) : ℤ) : WilesModel m) * x m - r.1
          = (((c % (m : ℤ) - c) : ℤ) : WilesModel m) * x m - (x m * x m) * t := by
        rw [hs]; conv_lhs => rw [ht]
        push_cast; ring
      rw [e]
      refine sub_mem ((sq_mem m _).2 ?_) (Ideal.mul_mem_right _ _ ?_)
      · rw [Int.emod_def]; exact ⟨-(c / m), by ring⟩
      · rw [sq]; exact Ideal.mul_mem_mul (aug_x m) (aug_x m)
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_prod, Nat.card_fin, Nat.card_zmod]

theorem cong (n : ℕ) : wilesCongIdeal n = Ideal.span {(n : ℤ)} := by
  apply le_antisymm
  · unfold wilesCongIdeal
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact mul_x n r (Submodule.mem_annihilator.1 hr _ (aug_x n))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h : (n : WilesModel n) - x n ∈ Submodule.annihilator (wilesAugIdeal n) := by
      rw [Submodule.mem_annihilator]
      intro y hy
      rw [ideal_eq, Ideal.mem_span_singleton] at hy
      obtain ⟨s, rfl⟩ := hy
      rw [smul_eq_mul]
      linear_combination (-s) * x_sq n
    have := Ideal.mem_map_of_mem (wilesAug n) h
    unfold wilesCongIdeal
    simpa [aug_x] using this

theorem card_cong (n : ℕ) : Nat.card (ℤ ⧸ wilesCongIdeal n) = n := by
  rw [cong, Nat.card_congr (Int.quotientSpanNatEquivZMod n).toEquiv, Nat.card_zmod]

end OMA_H_S

open OMA.S_mo_99930 in
theorem OMA.solution : type_of% @OMA.S_mo_99930.main := by
  refine ⟨?_, ?_, fun n hn => ⟨OMA_H_S.cot n hn, OMA_H_S.cong n, OMA_H_S.card_cong n⟩, ?_⟩
  · intro R T O _ _ _ φ πR πT hφ h
    have e : RingHom.ker πR = (RingHom.ker πT).comap φ := by rw [RingHom.comap_ker, h]
    have h1 : (RingHom.ker πR).map φ = RingHom.ker πT := by
      rw [e, Ideal.map_comap_of_surjective φ hφ]
    exact ⟨h1, by rw [Ideal.map_pow, h1]⟩
  · intro R T O _ _ _ e πR πT h
    have hh : ∀ r, πT (e r) = πR r := fun r => RingHom.congr_fun h r
    have h2 : ∀ t, πR (e.symm t) = πT t := fun t => by rw [← hh, e.apply_symm_apply]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, ← hh]
      refine Ideal.mem_map_of_mem πT (Submodule.mem_annihilator.2 fun t ht => ?_)
      have := Submodule.mem_annihilator.1 hr (e.symm t) (by
        rw [RingHom.mem_ker, h2]; exact ht)
      have := congrArg e this
      simpa using this
    · rw [Ideal.map_le_iff_le_comap]
      intro t ht
      rw [Ideal.mem_comap, ← h2]
      refine Ideal.mem_map_of_mem πR (Submodule.mem_annihilator.2 fun r hr => ?_)
      have := Submodule.mem_annihilator.1 ht (e r) (by
        rw [RingHom.mem_ker, hh]; exact hr)
      have := congrArg e.symm this
      simpa using this
  · intro m k hm hk
    have hs : Function.Surjective (wilesExtProj m k) := fun r => ⟨(r, 0), rfl⟩
    refine ⟨hs, rfl, OMA_H_S.cotE m k hm hk, ?_⟩
    rw [OMA_H_S.cotE m k hm hk, OMA_H_S.card_cong]
    haveI : NeZero k := ⟨by omega⟩
    constructor
    · intro hb
      have h01 : (0 : ZMod k) = 1 :=
        congrArg Prod.snd (hb.1 (a₁ := ((0, 0) : WilesExt m k)) (a₂ := ((0, 1) : WilesExt m k)) rfl)
      have : k = 1 := ZMod.one_eq_zero_iff.1 h01.symm
      subst this; simp
    · intro h
      have : k = 1 := by
        have : m * k ≤ m * 1 := by omega
        have := Nat.le_of_mul_le_mul_left this hm
        omega
      subst this
      exact ⟨fun a b hab => Prod.ext hab (Subsingleton.elim (α := ZMod 1) _ _), hs⟩
