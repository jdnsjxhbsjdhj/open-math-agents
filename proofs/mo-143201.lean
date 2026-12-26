import OMAStatements.S_mo_143201
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace OMA.PeriodProof

open Polynomial OMA.S_mo_143201
open PadicInt (toZMod)

variable {p : ℕ} [Fact p.Prime]

private lemma red_zero (z : ℤ_[p]) : toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]

private lemma red_eq (x y : ℤ_[p]) : toZMod x = toZMod y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, red_zero]

private lemma norm_unit {z : ℤ_[p]} (h : toZMod z ≠ 0) : ‖z‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt (mt (red_zero z).mpr h))

private lemma slope (f : Polynomial ℤ_[p]) (x y : ℤ_[p]) (h : toZMod y = toZMod x) :
    ∃ b : ℤ_[p], f.eval y - f.eval x = b * (y - x) ∧
      toZMod b = toZMod (f.derivative.eval x) := by
  obtain ⟨c, hc⟩ := f.binomExpansion x (y - x)
  rw [add_sub_cancel] at hc
  refine ⟨f.derivative.eval x + c * (y - x), ?_, ?_⟩
  · rw [hc]
    ring
  · rw [map_add, map_mul, map_sub, h, sub_self, mul_zero, add_zero]

private noncomputable def polyIter (f : Polynomial ℤ_[p]) : ℕ → Polynomial ℤ_[p]
  | 0 => X
  | k + 1 => f.comp (polyIter f k)

private lemma eval_iter (f : Polynomial ℤ_[p]) (k : ℕ) :
    (fun z => (polyIter f k).eval z) = (fun z => f.eval z)^[k] := by
  funext x
  induction k with
  | zero => simp [polyIter]
  | succ k ih =>
    rw [polyIter, eval_comp, ih, Function.iterate_succ_apply']

private lemma red_iter (f : Polynomial ℤ_[p]) (x : ℤ_[p])
    (hx : toZMod (f.eval x) = toZMod x) (k : ℕ) :
    toZMod ((polyIter f k).eval x) = toZMod x ∧
    toZMod ((polyIter f k).derivative.eval x) = toZMod (f.derivative.eval x) ^ k := by
  have he (g : Polynomial ℤ_[p]) (z : ℤ_[p]) (hz : toZMod z = toZMod x) :
      toZMod (g.eval z) = toZMod (g.eval x) := by
    rw [← eval_map_apply, ← eval_map_apply, hz]
  induction k with
  | zero => simp [polyIter]
  | succ k ih =>
    rw [polyIter, eval_comp, he f _ ih.1, derivative_comp, eval_mul, eval_comp,
      map_mul, ih.2, he f.derivative _ ih.1, pow_succ]
    exact ⟨hx, rfl⟩

private lemma period_iter (f : Polynomial ℤ_[p]) (x : ℤ_[p]) {n d m : ℕ}
    (h : IsMinimalPeriod (fun z => f.eval z) x n) (hd : 1 ≤ d) (he : n = d * m) :
    IsMinimalPeriod (fun z => (polyIter f d).eval z) x m := by
  rw [eval_iter]
  refine ⟨?_, ?_, ?_⟩
  · have := h.1
    by_contra hm
    rw [show m = 0 by omega, mul_zero] at he
    omega
  · rw [← Function.iterate_mul, ← he]
    exact h.2.1
  · intro j hj hjm hfix
    rw [← Function.iterate_mul] at hfix
    exact h.2.2 (d * j) (Nat.mul_le_mul hd hj)
      (by rw [he]; exact Nat.mul_lt_mul_of_pos_left hjm hd) hfix

private lemma geom_zero (g : Polynomial ℤ_[p]) (x : ℤ_[p]) {m : ℕ}
    (hx : toZMod (g.eval x) = toZMod x)
    (hm : IsMinimalPeriod (fun z => g.eval z) x m) (hlt : 1 < m) :
    ∑ i ∈ Finset.range m, toZMod (g.derivative.eval x) ^ i = 0 := by
  let δ := g.eval x - x
  let a := toZMod (g.derivative.eval x)
  have hd : toZMod δ = 0 := by unfold δ; rw [map_sub, hx, sub_self]
  have step (j : ℕ) : ∃ b : ℤ_[p], (fun z => g.eval z)^[j] x - x = b * δ ∧
      toZMod b = ∑ i ∈ Finset.range j, a ^ i := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨b, hb, hr⟩ := ih
      let y := (fun z => g.eval z)^[j] x
      have hy : toZMod y = toZMod x := by
        rw [← sub_eq_zero, ← map_sub, hb, map_mul, hd, mul_zero]
      obtain ⟨c, hc, hcr⟩ := slope g x y hy
      refine ⟨c * b + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        change g.eval y - x = _
        rw [add_mul, one_mul, mul_assoc, ← hb, ← hc]
        dsimp only [δ]
        ring
      · rw [map_add, map_mul, map_one, hcr, hr, Finset.sum_range_succ', pow_zero,
          Finset.mul_sum]
        simp only [pow_succ', a]
  obtain ⟨b, hb, hr⟩ := step m
  have hn : δ ≠ 0 := sub_ne_zero.mpr (by simpa using hm.2.2 1 le_rfl hlt)
  rw [hm.2.1, sub_self] at hb
  have hzero := (mul_eq_zero.mp hb.symm).resolve_right hn
  exact hr.symm.trans (by rw [hzero, map_zero])

private lemma prime_pow (t : ℕ) (g : Polynomial ℤ_[p]) (x : ℤ_[p])
    (hx : toZMod (g.eval x) = toZMod x) (ha : toZMod (g.derivative.eval x) = 1)
    (ht : IsMinimalPeriod (fun z => g.eval z) x t) : ∃ e : ℕ, t = p ^ e := by
  induction t using Nat.strongRecOn generalizing g with
  | ind t ih =>
    have hp : p.Prime := Fact.out
    have hpos := ht.1
    by_cases h : t = 1
    · exact ⟨0, by simp [h]⟩
    have hs := geom_zero g x hx ht (by omega)
    simp only [ha, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff t p).mp hs
    have huper := period_iter g x ht hp.one_le hu
    have hlt : u < t := by
      rw [hu]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < u from huper.1)
    obtain ⟨hfix, hder⟩ := red_iter g x hx p
    rw [ha, one_pow] at hder
    obtain ⟨e, he⟩ := ih u hlt _ hfix hder huper
    exact ⟨e + 1, by rw [hu, he, pow_succ']⟩

private lemma factor (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ_[p]) (x : ℤ_[p]) (n : ℕ)
    (hn : IsMinimalPeriod (fun z => f.eval z) x n) :
    ∃ r s e : ℕ, 1 ≤ r ∧ r ≤ p ∧ s ∣ (p - 1) ∧ n = r * s * p ^ e := by
  have hp : p.Prime := Fact.out
  let F : ZMod p → ZMod p := fun z => (f.map toZMod).eval z
  have hc (j : ℕ) : F^[j] (toZMod x) = toZMod ((fun z => f.eval z)^[j] x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact eval_map_apply _ _
  have hn' : Function.IsPeriodicPt F n (toZMod x) := (hc n).trans (congrArg toZMod hn.2.1)
  let r := Function.minimalPeriod F (toZMod x)
  have hr : 1 ≤ r := hn'.minimalPeriod_pos hn.1
  have hrp : r ≤ p := by
    simpa only [ZMod.card] using
      (Function.minimalPeriod_le_card : r ≤ Fintype.card (ZMod p))
  obtain ⟨m, hm⟩ := hn'.minimalPeriod_dvd
  let g := polyIter f r
  have hg : toZMod (g.eval x) = toZMod x := by
    have he := congrFun (eval_iter f r) x
    exact (congrArg toZMod he).trans ((hc r).symm.trans (Function.isPeriodicPt_minimalPeriod F _))
  have hper := period_iter f x hn hr hm
  by_cases hm1 : m = 1
  · exact ⟨r, 1, 0, hr, hrp, one_dvd _, by simpa [hm1] using hm⟩
  have hgt : 1 < m := by have := hper.1; omega
  have hs := geom_zero g x hg hper hgt
  let a := toZMod (g.derivative.eval x)
  have ha : a ^ m = 1 := by
    have h := geom_sum_mul a m
    rw [hs, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : m ≠ 0)] at ha
    exact zero_ne_one ha
  have hpw : a ^ (p - 1) = 1 := by
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one a ha0
  have hd := orderOf_dvd_of_pow_eq_one hpw
  have hpos : 1 ≤ orderOf a := Nat.pos_of_dvd_of_pos hd (by have := hp.one_lt; omega)
  obtain ⟨t, ht⟩ := orderOf_dvd_of_pow_eq_one ha
  obtain ⟨hfix, hder⟩ := red_iter g x hg (orderOf a)
  obtain ⟨e, he⟩ := prime_pow t _ x hfix (hder.trans (pow_orderOf_eq_one a))
    (period_iter g x hper hpos ht)
  exact ⟨r, orderOf a, e, hr, hrp, hd, by rw [hm, ht, he, mul_assoc]⟩

private lemma obstruction (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hpq : p < q)
    (f : Polynomial ℤ_[p]) (x : ℤ_[p]) :
    ¬ IsMinimalPeriod (fun z => f.eval z) x q := by
  intro h
  have hp : p.Prime := Fact.out
  obtain ⟨r, s, e, hr, hrp, hs, he⟩ := factor p f x q h
  have hd : q ∣ r * s * p ^ e := dvd_of_eq he
  rcases hq.dvd_mul.mp hd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h3 | h4
    · exact (not_le_of_gt hpq) ((Nat.le_of_dvd hr h3).trans hrp)
    · have := hp.one_lt
      have := Nat.le_of_dvd (by omega : 0 < p - 1) (dvd_trans h4 hs)
      omega
  · exact (not_le_of_gt hpq) (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h2))

private noncomputable def Q (y : ℤ_[p]) : Polynomial ℤ_[p] :=
  X ^ p - X - C ((p : ℤ_[p]) * y)

private lemma eval_Q (y z : ℤ_[p]) :
    (Q y).eval z = z ^ p - z - (p : ℤ_[p]) * y := by
  rw [Q, eval_sub, eval_sub, eval_pow, eval_X, eval_C]

private lemma deriv_Q (y z : ℤ_[p]) :
    toZMod ((Q y).derivative.eval z) = -1 := by
  have he : (Q y).derivative = C (p : ℤ_[p]) * X ^ (p - 1) - 1 := by
    simp [Q, derivative_pow]
  rw [he, eval_sub, eval_mul, eval_C, eval_one, map_sub, map_mul, map_natCast,
    ZMod.natCast_self, zero_mul, map_one, zero_sub]

private lemma chaos_iff (z y : ℤ_[p]) :
    chaoticMap p (z : ℚ_[p]) = (y : ℚ_[p]) ↔ z ^ p - z = (p : ℤ_[p]) * y := by
  have hp : p.Prime := Fact.out
  rw [chaoticMap, div_eq_iff (Nat.cast_ne_zero.mpr hp.ne_zero), mul_comm]
  constructor
  · intro h
    apply Subtype.ext
    change ((z ^ p - z : ℤ_[p]) : ℚ_[p]) = (((p : ℤ_[p]) * y : ℤ_[p]) : ℚ_[p])
    push_cast
    exact h
  · intro h
    have := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) h
    push_cast at this
    exact this

private lemma contraction (z₁ z₂ y₁ y₂ : ℤ_[p])
    (hclose : ‖z₁ - z₂‖ < 1)
    (h1 : chaoticMap p (z₁ : ℚ_[p]) = (y₁ : ℚ_[p]))
    (h2 : chaoticMap p (z₂ : ℚ_[p]) = (y₂ : ℚ_[p])) :
    ‖z₁ - z₂‖ = (p : ℝ)⁻¹ * ‖y₁ - y₂‖ := by
  rw [chaos_iff] at h1 h2
  obtain ⟨b, hb, hr⟩ := slope (Q 0) z₂ z₁ ((red_eq _ _).mpr hclose)
  have hn : ‖b‖ = 1 := norm_unit (by rw [hr, deriv_Q]; exact neg_ne_zero.mpr one_ne_zero)
  rw [eval_Q, eval_Q, h1, h2, mul_zero, sub_zero, sub_zero, ← mul_sub] at hb
  have he := congrArg norm hb.symm
  rwa [norm_mul, hn, one_mul, norm_mul, PadicInt.norm_p] at he

private lemma branch_exists (p : ℕ) [Fact p.Prime] (a : Fin p) (y : ℤ_[p]) :
    ∃! z : ℤ_[p],
      chaoticMap p (z : ℚ_[p]) = (y : ℚ_[p]) ∧ ‖z - (a.val : ℤ_[p])‖ < 1 := by
  let x : ℤ_[p] := a.val
  have hd : ‖(Q y).derivative.eval x‖ = 1 :=
    norm_unit (by rw [deriv_Q]; exact neg_ne_zero.mpr one_ne_zero)
  have hh : ‖(Q y).eval x‖ < ‖(Q y).derivative.eval x‖ ^ 2 := by
    rw [hd, one_pow, ← red_zero, eval_Q, map_sub, map_sub, map_pow, ZMod.pow_card,
      sub_self, map_mul, map_natCast, ZMod.natCast_self, zero_mul, sub_zero]
  obtain ⟨z, hz, hzx, _, hu⟩ := hensels_lemma hh
  change (Q y).eval z = 0 at hz
  change ‖z - x‖ < ‖(Q y).derivative.eval x‖ at hzx
  rw [hd] at hzx
  rw [eval_Q, sub_eq_zero, ← chaos_iff] at hz
  refine ⟨z, ⟨hz, hzx⟩, ?_⟩
  rintro w ⟨hw, hwx⟩
  apply hu
  · change (Q y).eval w = 0
    rwa [eval_Q, sub_eq_zero, ← chaos_iff]
  · change ‖w - x‖ < ‖(Q y).derivative.eval x‖
    rw [hd]
    exact hwx

private noncomputable def branch (a : Fin p) (y : ℤ_[p]) : ℤ_[p] :=
  (branch_exists p a y).exists.choose

private lemma right_inv (a : Fin p) (y : ℤ_[p]) :
    chaoticMap p (branch a y : ℚ_[p]) = (y : ℚ_[p]) :=
  (branch_exists p a y).exists.choose_spec.1

private lemma red_branch (a : Fin p) (y : ℤ_[p]) :
    toZMod (branch a y) = (a.val : ZMod p) := by
  simpa only [map_natCast, branch] using (red_eq _ _).mpr (branch_exists p a y).exists.choose_spec.2

private lemma branch_dist (a : Fin p) (u v : ℤ_[p]) :
    dist (branch a u) (branch a v) = (p : ℝ)⁻¹ * dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  exact contraction _ _ u v ((red_eq _ _).mp (by rw [red_branch, red_branch]))
    (right_inv a u) (right_inv a v)

private lemma all_periods (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℤ_[p],
      IsMinimalPeriod (chaoticMap p) (z : ℚ_[p]) k ∧
      ∀ j : ℕ, ∃ w : ℤ_[p], (chaoticMap p)^[j] (z : ℚ_[p]) = (w : ℚ_[p]) := by
  obtain _ | n := k
  · omega
  have hp : p.Prime := Fact.out
  let a : Fin p := ⟨0, hp.pos⟩
  let b : Fin p := ⟨1, hp.one_lt⟩
  let Ψ : ℤ_[p] → ℤ_[p] := fun y => branch b ((branch a)^[n] y)
  let K : NNReal := ⟨(p : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg p)⟩
  have hK : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)
  have hle (m : ℕ) (u v : ℤ_[p]) : dist ((branch a)^[m] u) ((branch a)^[m] v) ≤ dist u v := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', branch_dist]
      exact (mul_le_of_le_one_left dist_nonneg hK.le).trans ih
  have hΨ : ContractingWith K Ψ := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    dsimp only [Ψ]
    rw [branch_dist]
    exact mul_le_mul_of_nonneg_left (hle n u v) (inv_nonneg.mpr (Nat.cast_nonneg p))
  let z := hΨ.fixedPoint Ψ
  have hz : branch b ((branch a)^[n] z) = z := hΨ.fixedPoint_isFixedPt
  have horbit (j : ℕ) (hj : j ≤ n) :
      (chaoticMap p)^[j + 1] (z : ℚ_[p]) = ((branch a)^[n - j] z : ℚ_[p]) := by
    induction j with
    | zero =>
      rw [Nat.sub_zero, Function.iterate_one]
      exact (congrArg (fun w : ℤ_[p] => chaoticMap p (w : ℚ_[p])) hz.symm).trans
        (right_inv b _)
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        show n - j = n - (j + 1) + 1 by omega, Function.iterate_succ_apply']
      exact right_inv a _
  have hfix : Function.IsPeriodicPt (chaoticMap p) (n + 1) (z : ℚ_[p]) := by
    change (chaoticMap p)^[n + 1] (z : ℚ_[p]) = (z : ℚ_[p])
    simpa only [Nat.sub_self, Function.iterate_zero_apply] using horbit n le_rfl
  refine ⟨z, ⟨hk, hfix, ?_⟩, ?_⟩
  · rintro (_ | j) hj hlt he
    · omega
    rw [horbit j (by omega), show n - j = n - (j + 1) + 1 by omega,
      Function.iterate_succ_apply'] at he
    have he' : branch a ((branch a)^[n - (j + 1)] z) = z := Subtype.ext he
    have hred := congrArg toZMod (he'.trans hz.symm)
    rw [red_branch, red_branch] at hred
    simpa [a, b] using hred
  · intro j
    rw [← hfix.iterate_mod_apply j]
    have hlt := Nat.mod_lt j (by omega : 0 < n + 1)
    cases he : j % (n + 1) with
    | zero => exact ⟨z, rfl⟩
    | succ i => exact ⟨_, horbit i (by omega)⟩

end OMA.PeriodProof

open OMA.PeriodProof in
theorem OMA.solution : type_of% @OMA.S_mo_143201.main :=
  ⟨factor, obstruction, fun p _ => ⟨branch_exists p, contraction⟩, all_periods⟩
