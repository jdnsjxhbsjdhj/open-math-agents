import OMAStatements.S_mo_289445
import Mathlib

open OMA.S_mo_289445
open MvPolynomial hiding R

namespace W289445

lemma eF1 (p : Fin 5 ⊕ Fin 2 → ℂ) : eval p F₁ = p (.inl 0) * p (.inr 1) - p (.inl 1) * p (.inr 0) := by
  simp [F₁, x, y]
lemma eQ (p : Fin 5 ⊕ Fin 2 → ℂ) : eval p Q =
    p (.inl 0) ^ 4 + p (.inl 2) ^ 4 + p (.inl 3) ^ 4 + p (.inl 4) ^ 4 := by
  simp [Q, x]
lemma eR (p : Fin 5 ⊕ Fin 2 → ℂ) : eval p R =
    p (.inl 1) ^ 4 + 2 * p (.inl 3) ^ 4 + 3 * p (.inl 4) ^ 4 := by
  simp [R, x]
lemma eF2 (p : Fin 5 ⊕ Fin 2 → ℂ) : eval p F₂ = p (.inr 0) * eval p Q + p (.inr 1) * eval p R := by
  simp [F₂, y]
lemma eG1 (p : Fin 5 ⊕ Fin 2 → ℂ) : eval p G₁ = p (.inl 0) * p (.inr 0) - p (.inr 1) * eval p R := by
  simp [G₁, x, y]
lemma eG2 (p : Fin 5 ⊕ Fin 2 → ℂ) : eval p G₂ = p (.inl 1) * p (.inr 0) + p (.inr 1) * eval p Q := by
  simp [G₂, x, y]
lemma eY (p : Fin 5 ⊕ Fin 2 → ℂ) : eval p (x 0 * Q + x 1 * R) =
    p (.inl 0) * eval p Q + p (.inl 1) * eval p R := by
  simp [x]

lemma dQ (p : Fin 5 ⊕ Fin 2 → ℂ) : (fun i => eval p (pderiv i Q)) =
    Sum.elim ![4 * p (.inl 0) ^ 3, 0, 4 * p (.inl 2) ^ 3, 4 * p (.inl 3) ^ 3, 4 * p (.inl 4) ^ 3] ![0, 0] := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [Q, x, pderiv_X, Pi.single_apply, pderiv_pow]
lemma dR (p : Fin 5 ⊕ Fin 2 → ℂ) : (fun i => eval p (pderiv i R)) =
    Sum.elim ![0, 4 * p (.inl 1) ^ 3, 0, 8 * p (.inl 3) ^ 3, 12 * p (.inl 4) ^ 3] ![0, 0] := by
  have h2 : ∀ i : Fin 5 ⊕ Fin 2, pderiv i (2 : Poly) = 0 := fun i => by
    rw [show (2 : Poly) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  have h3 : ∀ i : Fin 5 ⊕ Fin 2, pderiv i (3 : Poly) = 0 := fun i => by
    rw [show (3 : Poly) = C 3 from (map_ofNat C 3).symm, pderiv_C]
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [R, x, pderiv_X, Pi.single_apply, pderiv_pow, pderiv_mul, h2, h3] <;> ring

lemma dx (p : Fin 5 ⊕ Fin 2 → ℂ) (i : Fin 5 ⊕ Fin 2) (j : Fin 5) :
    eval p (pderiv i (x j)) = if i = .inl j then 1 else 0 := by
  simp only [x, pderiv_X, Pi.single_apply]
  by_cases h : i = .inl j
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]; simp
lemma dy (p : Fin 5 ⊕ Fin 2 → ℂ) (i : Fin 5 ⊕ Fin 2) (j : Fin 2) :
    eval p (pderiv i (y j)) = if i = .inr j then 1 else 0 := by
  simp only [y, pderiv_X, Pi.single_apply]
  by_cases h : i = .inr j
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]; simp

lemma ex (p : Fin 5 ⊕ Fin 2 → ℂ) (j) : eval p (x j) = p (.inl j) := by simp [x]
lemma ey (p : Fin 5 ⊕ Fin 2 → ℂ) (j) : eval p (y j) = p (.inr j) := by simp [y]

/-- The core of both smoothness proofs. -/
lemma core {k u v a b c : ℂ} (h0 : ¬ (u = 0 ∧ v = 0)) (ha : a ^ 3 * u = 0)
    (hb : b ^ 3 * (u + 2 * v) = 0) (hc : c ^ 3 * (u + 3 * v) = 0)
    (hq : a ^ 4 + b ^ 4 + c ^ 4 = -5 * k ^ 4 * u ^ 4) (hk : k ^ 4 * (u ^ 5 + v ^ 5) = 0)
    (hne : k = 0 → ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : False := by
  by_cases hk0 : k = 0
  · have hne1 := hne hk0
    clear hne
    subst hk0
    have hq : a ^ 4 + b ^ 4 + c ^ 4 = 0 := by rw [hq]; ring
    by_cases a0 : a = 0
    · subst a0
      by_cases b0 : b = 0
      · subst b0
        apply hne1
        refine ⟨rfl, rfl, ?_⟩
        have : c ^ 4 = 0 := by linear_combination hq
        exact pow_eq_zero_iff (by norm_num) |>.1 this
      · by_cases c0 : c = 0
        · subst c0
          have : b ^ 4 = 0 := by linear_combination hq
          exact b0 (pow_eq_zero_iff (by norm_num) |>.1 this)
        · have h1 := (mul_eq_zero.1 hb).resolve_left (pow_ne_zero 3 b0)
          have h2 := (mul_eq_zero.1 hc).resolve_left (pow_ne_zero 3 c0)
          exact h0 ⟨by linear_combination 3 * h1 - 2 * h2, by linear_combination h2 - h1⟩
    · have h1 := (mul_eq_zero.1 ha).resolve_left (pow_ne_zero 3 a0)
      have hv : v ≠ 0 := fun h => h0 ⟨h1, h⟩
      have b0 : b = 0 := by
        by_contra b0
        have h2 := (mul_eq_zero.1 hb).resolve_left (pow_ne_zero 3 b0)
        exact hv (by linear_combination (h2 - h1) / 2)
      have c0 : c = 0 := by
        by_contra c0
        have h2 := (mul_eq_zero.1 hc).resolve_left (pow_ne_zero 3 c0)
        exact hv (by linear_combination (h2 - h1) / 3)
      subst b0 c0
      have : a ^ 4 = 0 := by linear_combination hq
      exact a0 (pow_eq_zero_iff (by norm_num) |>.1 this)
  · have h5 := (mul_eq_zero.1 hk).resolve_left (pow_ne_zero 4 hk0)
    have hu : u ≠ 0 := by
      rintro rfl
      have : v ^ 5 = 0 := by linear_combination h5
      exact h0 ⟨rfl, pow_eq_zero_iff (by norm_num) |>.1 this⟩
    have hv : v ≠ 0 := by
      rintro rfl
      have : u ^ 5 = 0 := by linear_combination h5
      exact hu (pow_eq_zero_iff (by norm_num) |>.1 this)
    have a0 : a = 0 := by
      have := (mul_eq_zero.1 ha).resolve_right hu
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have b0 : b = 0 := by
      have : u + 2 * v ≠ 0 := by
        intro h
        have e : u = -(2 * v) := by linear_combination h
        rw [e] at h5
        have : v ^ 5 = 0 := by linear_combination (-1 / 31) * h5
        exact hv (pow_eq_zero_iff (by norm_num) |>.1 this)
      have := (mul_eq_zero.1 hb).resolve_right this
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have c0 : c = 0 := by
      have : u + 3 * v ≠ 0 := by
        intro h
        have e : u = -(3 * v) := by linear_combination h
        rw [e] at h5
        have : v ^ 5 = 0 := by linear_combination (-1 / 242) * h5
        exact hv (pow_eq_zero_iff (by norm_num) |>.1 this)
      have := (mul_eq_zero.1 hc).resolve_right this
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    subst a0 b0 c0
    have : k ^ 4 * u ^ 4 = 0 := by linear_combination (1 / 5) * hq
    exact mul_ne_zero (pow_ne_zero 4 hk0) (pow_ne_zero 4 hu) this

/-- a vector parallel to a nonzero one -/
lemma par {a b u v : ℂ} (h0 : ¬ (u = 0 ∧ v = 0)) (h : a * v = b * u) : ∃ k, a = k * u ∧ b = k * v := by
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := fun h => h0 ⟨rfl, h⟩
    refine ⟨b / v, ?_, by field_simp⟩
    have : a = 0 := by
      have : a * v = 0 := by rw [h]; ring
      exact (mul_eq_zero.1 this).resolve_right hv
    rw [this]; ring
  · refine ⟨a / u, by field_simp, ?_⟩
    field_simp
    linear_combination -h

lemma ne2 {f : Fin 2 → ℂ} (h : f ≠ 0) : ¬ (f 0 = 0 ∧ f 1 = 0) := by
  rintro ⟨h0, h1⟩
  apply h; funext i; fin_cases i <;> assumption

lemma ne5 {f : Fin 5 → ℂ} (h : f ≠ 0) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ¬ (f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0) := by
  rintro ⟨h2, h3, h4⟩
  apply h; funext i; fin_cases i <;> assumption

lemma smX : IsSmoothVariety F₁ F₂ := by
  rintro p ⟨hx, hy, h1, h2⟩
  rw [eF1] at h1
  rw [eF2, eQ, eR] at h2
  have hy' := ne2 hy
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hF : ∀ i, eval p (pderiv i F₁) = (if i = .inl 0 then 1 else 0) * p (.inr 1) +
      p (.inl 0) * (if i = .inr 1 then 1 else 0) - ((if i = .inl 1 then 1 else 0) * p (.inr 0) +
      p (.inl 1) * (if i = .inr 0 then 1 else 0)) := fun i => by
    simp only [F₁, map_sub, pderiv_mul, map_add, map_mul, dx, dy, ex, ey]
  have hG : ∀ i, eval p (pderiv i F₂) = (if i = .inr 0 then 1 else 0) * eval p Q +
      p (.inr 0) * eval p (pderiv i Q) + ((if i = .inr 1 then 1 else 0) * eval p R +
      p (.inr 1) * eval p (pderiv i R)) := fun i => by
    simp only [F₂, pderiv_mul, map_add, map_mul, dy, ey]
  have hQ := fun i => congrFun (dQ p) i
  have hR := fun i => congrFun (dR p) i
  try dsimp only at hQ hR
  have key : ∀ i, s * eval p (pderiv i F₁) + t * eval p (pderiv i F₂) = 0 := fun i => congrFun h i
  simp only [hF, hG, hQ, hR, eQ, eR] at key
  have k0 := key (.inl 0)
  have k1 := key (.inl 1)
  have k2 := key (.inl 2)
  have k3 := key (.inl 3)
  have k4 := key (.inl 4)
  have k5 := key (.inr 0)
  have k6 := key (.inr 1)
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    if_true, if_false, Fin.isValue, Fin.reduceEq] at k0 k1 k2 k3 k4 k5 k6
  obtain ⟨k, hk0, hk1⟩ := par hy' (by linear_combination h1 : p (.inl 0) * p (.inr 1) = p (.inl 1) * p (.inr 0))
  have ht : t = 0 := by
    by_contra ht
    refine core (k := k) (a := p (.inl 2)) (b := p (.inl 3)) (c := p (.inl 4)) hy' ?_ ?_ ?_ ?_ ?_ ?_
    · apply mul_left_cancel₀ ht; linear_combination k2 / 4
    · apply mul_left_cancel₀ ht; linear_combination k3 / 4
    · apply mul_left_cancel₀ ht; linear_combination k4 / 4
    · apply mul_left_cancel₀ ht
      rw [hk0, hk1] at k5
      rw [hk0] at k0
      linear_combination k5 + k * k0
    · apply mul_left_cancel₀ ht
      rw [hk0, hk1] at k5 k6
      rw [hk0] at k0
      rw [hk1] at k1
      rw [hk0, hk1] at h2
      linear_combination (-t / 4) * h2 + (p (.inr 0) / 4) * (k5 + k * k0) + (p (.inr 1) / 4) * (k6 + k * k1) - (p (.inr 0) / 4) * (k * k0) - (p (.inr 1) / 4) * (k * k1) + (k * p (.inr 0) / 4) * k0 + (k * p (.inr 1) / 4) * k1
    · intro hk
      exact ne5 hx (by show p (.inl 0) = 0; rw [hk0, hk]; ring) (by show p (.inl 1) = 0; rw [hk1, hk]; ring)
  subst ht
  refine ⟨?_, rfl⟩
  by_contra hs
  exact hy' ⟨mul_left_cancel₀ hs (by linear_combination -k1), mul_left_cancel₀ hs (by linear_combination k0)⟩

lemma smX' : IsSmoothVariety G₁ G₂ := by
  rintro p ⟨hx, hy, h1, h2⟩
  rw [eG1, eR] at h1
  rw [eG2, eQ] at h2
  have hy' := ne2 hy
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hF : ∀ i, eval p (pderiv i G₁) = (if i = .inl 0 then 1 else 0) * p (.inr 0) +
      p (.inl 0) * (if i = .inr 0 then 1 else 0) - ((if i = .inr 1 then 1 else 0) * eval p R +
      p (.inr 1) * eval p (pderiv i R)) := fun i => by
    simp only [G₁, map_sub, pderiv_mul, map_add, map_mul, dx, dy, ex, ey]
  have hG : ∀ i, eval p (pderiv i G₂) = (if i = .inl 1 then 1 else 0) * p (.inr 0) +
      p (.inl 1) * (if i = .inr 0 then 1 else 0) + ((if i = .inr 1 then 1 else 0) * eval p Q +
      p (.inr 1) * eval p (pderiv i Q)) := fun i => by
    simp only [G₂, pderiv_mul, map_add, map_mul, dx, dy, ex, ey]
  have hQ := fun i => congrFun (dQ p) i
  have hR := fun i => congrFun (dR p) i
  try dsimp only at hQ hR
  have key : ∀ i, s * eval p (pderiv i G₁) + t * eval p (pderiv i G₂) = 0 := fun i => congrFun h i
  simp only [hF, hG, hQ, hR, eQ, eR] at key
  have k0 := key (.inl 0)
  have k1 := key (.inl 1)
  have k2 := key (.inl 2)
  have k3 := key (.inl 3)
  have k4 := key (.inl 4)
  have k5 := key (.inr 0)
  have k6 := key (.inr 1)
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    if_true, if_false, Fin.isValue, Fin.reduceEq] at k0 k1 k2 k3 k4 k5 k6
  by_cases hz : p (.inr 1) = 0
  · have hz0 : p (.inr 0) ≠ 0 := fun h => hy' ⟨h, hz⟩
    rw [hz] at k0 k1
    exact ⟨mul_right_cancel₀ hz0 (by linear_combination k0), mul_right_cancel₀ hz0 (by linear_combination k1)⟩
  by_contra hst
  have hst' : ¬ (t = 0 ∧ -s = 0) := fun h => hst ⟨neg_eq_zero.1 h.2, h.1⟩
  obtain ⟨k, hk0, hk1⟩ := par hst' (by linear_combination -k5 : p (.inl 0) * -s = p (.inl 1) * t)
  rw [hk0] at k0 h1
  rw [hk1] at k1 h2
  rw [hk1] at h1
  rw [hk0] at h2
  refine core (k := k) (a := p (.inl 2)) (b := p (.inl 3)) (c := p (.inl 4)) hst' ?_ ?_ ?_ ?_ ?_ ?_
  · apply mul_left_cancel₀ hz; linear_combination k2 / 4
  · apply mul_left_cancel₀ hz; linear_combination k3 / 4
  · apply mul_left_cancel₀ hz; linear_combination k4 / 4
  · apply mul_left_cancel₀ hz
    linear_combination h2 + k * k0
  · apply mul_left_cancel₀ hz
    linear_combination (t / 4) * k * k0 - (s / 4) * k * (-1) * k1 - (t / 4) * k * k0 + (t * k) * k0 / 4 - (s * k) * k1 / 4 * 2
  · intro hk
    exact ne5 hx (by show p (.inl 0) = 0; rw [hk0, hk]; ring) (by show p (.inl 1) = 0; rw [hk1, hk]; ring)

/-- a homogeneous linear system of rank one in two unknowns -/
lemma line {a b c d : ℂ} (hdet : a * d = b * c) (h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ v : Fin 2 → ℂ,
      (a * v 0 + b * v 1 = 0 ∧ c * v 0 + d * v 1 = 0) ↔ ∃ t : ℂ, v = t • w := by
  have mk : ∀ {a b c d : ℂ}, a * d = b * c → ¬ (a = 0 ∧ b = 0) → ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      ∀ v : Fin 2 → ℂ, (a * v 0 + b * v 1 = 0 ∧ c * v 0 + d * v 1 = 0) ↔ ∃ t : ℂ, v = t • w := by
    intro a b c d hdet hab
    refine ⟨![b, -a], ?_, fun v => ⟨?_, ?_⟩⟩
    · intro h
      exact hab ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
    · rintro ⟨h1, -⟩
      have hab' : ¬ (b = 0 ∧ -a = 0) := fun h => hab ⟨neg_eq_zero.1 h.2, h.1⟩
      obtain ⟨t, h3, h4⟩ := par hab' (by linear_combination -h1 : v 0 * -a = v 1 * b)
      refine ⟨t, ?_⟩
      funext i
      fin_cases i
      · simpa using h3
      · simpa using h4
    · rintro ⟨t, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by ring, by linear_combination (-t) * hdet⟩
  by_cases hab : a = 0 ∧ b = 0
  · have hcd : ¬ (c = 0 ∧ d = 0) := fun h => h0 ⟨hab.1, hab.2, h.1, h.2⟩
    obtain ⟨w, hw, H⟩ := mk (a := c) (b := d) (c := a) (d := b) (by linear_combination -hdet) hcd
    exact ⟨w, hw, fun v => and_comm.trans (H v)⟩
  · exact mk hdet hab

lemma evQ (a : Fin 5 → ℂ) (c : Fin 2 → ℂ) : eval (Sum.elim a c) Q = eval (Sum.elim a 0) Q := by
  simp only [eQ, Sum.elim_inl]
lemma evR (a : Fin 5 → ℂ) (c : Fin 2 → ℂ) : eval (Sum.elim a c) R = eval (Sum.elim a 0) R := by
  simp only [eR, Sum.elim_inl]

lemma biX : IsBirationalToQuintic F₁ F₂ := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨-, hy, h1, h2⟩
    rw [eF1] at h1
    rw [eF2] at h2
    rw [eY]
    obtain ⟨k, hk0, hk1⟩ := par (ne2 hy) (by linear_combination h1 : p (.inl 0) * p (.inr 1) = p (.inl 1) * p (.inr 0))
    try dsimp only at hk0 hk1
    rw [hk0, hk1]
    linear_combination k * h2
  · intro a _ hY hn
    rw [eY] at hY
    simp only [Sum.elim_inl] at hY
    obtain ⟨w, hw, H⟩ := line (a := -a 1) (b := a 0) (c := eval (Sum.elim a 0) Q)
      (d := eval (Sum.elim a 0) R) (by linear_combination -hY)
      (fun h => hn ⟨h.2.1, neg_eq_zero.1 h.1, h.2.2.1, h.2.2.2⟩)
    refine ⟨w, hw, fun c => ?_⟩
    rw [← H c, eF1, eF2, evQ, evR]
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩

lemma biX' : IsBirationalToQuintic G₁ G₂ := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨-, hy, h1, h2⟩
    rw [eG1] at h1
    rw [eG2] at h2
    rw [eY]
    by_cases hz : p (.inr 1) = 0
    · have hz0 : p (.inr 0) ≠ 0 := fun h => ne2 hy ⟨h, hz⟩
      rw [hz] at h1 h2
      have e0 : p (.inl 0) = 0 := mul_right_cancel₀ hz0 (by linear_combination h1)
      have e1 : p (.inl 1) = 0 := mul_right_cancel₀ hz0 (by linear_combination h2)
      rw [e0, e1]; ring
    · apply mul_left_cancel₀ hz
      linear_combination p (.inl 0) * h2 - p (.inl 1) * h1
  · intro a _ hY hn
    rw [eY] at hY
    simp only [Sum.elim_inl] at hY
    obtain ⟨w, hw, H⟩ := line (a := a 0) (b := -eval (Sum.elim a 0) R) (c := a 1)
      (d := eval (Sum.elim a 0) Q) (by linear_combination hY)
      (fun h => hn ⟨h.1, h.2.2.1, h.2.2.2, neg_eq_zero.1 h.2.1⟩)
    refine ⟨w, hw, fun c => ?_⟩
    rw [← H c, eG1, eG2, evQ, evR]
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩

noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

lemma mon0 (a b : ℕ) : mon a b 0 = a := by simp [mon]
lemma mon1 (a b : ℕ) : mon a b 1 = b := by simp [mon]

lemma co (a b c d : ℕ) (r : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    coeff (mon a b) (monomial (mon c d) r * p) =
      if c ≤ a ∧ d ≤ b then r * coeff (mon (a - c) (b - d)) p else 0 := by
  classical
  rw [coeff_monomial_mul']
  have h1 : mon c d ≤ mon a b ↔ c ≤ a ∧ d ≤ b := by
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      rw [mon0, mon0] at h0
      rw [mon1, mon1] at h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · show mon c d 0 ≤ mon a b 0
        rwa [mon0, mon0]
      · show mon c d 1 ≤ mon a b 1
        rwa [mon1, mon1]
  have h2 : mon a b - mon c d = mon (a - c) (b - d) := by
    ext i
    rw [Finsupp.tsub_apply]
    fin_cases i
    · show mon a b 0 - mon c d 0 = mon (a - c) (b - d) 0
      rw [mon0, mon0, mon0]
    · show mon a b 1 - mon c d 1 = mon (a - c) (b - d) 1
      rw [mon1, mon1, mon1]
  simp only [h1, h2]

lemma mk (c d : ℕ) (r : ℂ) : (monomial (mon c d) r : MvPolynomial (Fin 2) ℂ) = C r * X 0 ^ c * X 1 ^ d := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one, mon]

lemma mon_one (a b : ℕ) : coeff (mon a b) (1 : MvPolynomial (Fin 2) ℂ) = if a = 0 ∧ b = 0 then 1 else 0 := by
  classical
  rw [coeff_one]
  have : (0 : Fin 2 →₀ ℕ) = mon a b ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      rw [mon0] at h0
      rw [mon1] at h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨rfl, rfl⟩; simp [mon]
  simp only [this]

lemma exI : ∃ I, IsIntegral I := by
  refine ⟨lcoeff ℂ (mon 4 1), fun p => ?_, fun p => ?_, ?_⟩
  · have := co 4 1 5 0 1 p
    rw [mk] at this
    simpa using this
  · have := co 4 1 0 2 1 p
    rw [mk] at this
    simpa using this
  · have := co 4 1 4 1 1 1
    rw [mk, mon_one] at this
    simpa using this

lemma exI' : ∃ I, IsIntegral' I := by
  let I : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ := lcoeff ℂ (mon 4 1) - (3 : ℂ) • lcoeff ℂ (mon 3 2) +
    (9 : ℂ) • lcoeff ℂ (mon 2 3) - (27 : ℂ) • lcoeff ℂ (mon 1 4) + (81 : ℂ) • lcoeff ℂ (mon 0 5)
  have hI : ∀ p, I p = coeff (mon 4 1) p - 3 * coeff (mon 3 2) p + 9 * coeff (mon 2 3) p -
      27 * coeff (mon 1 4) p + 81 * coeff (mon 0 5) p := fun p => rfl
  refine ⟨I, fun p => ?_, fun p => ?_, ?_⟩
  · have : (X 0 ^ 5 * p : MvPolynomial (Fin 2) ℂ) = monomial (mon 5 0) 1 * p := by rw [mk]; simp
    rw [this, hI, co, co, co, co, co]
    norm_num
  · have : (X 1 * (X 1 + 3 * X 0) * p : MvPolynomial (Fin 2) ℂ) =
        monomial (mon 0 2) 1 * p + monomial (mon 1 1) 3 * p := by
      rw [mk, mk, map_one, map_ofNat]; ring
    rw [this, map_add, hI, hI]
    simp only [co]
    norm_num
    ring
  · have : (X 0 ^ 4 * X 1 : MvPolynomial (Fin 2) ℂ) = monomial (mon 4 1) 1 * 1 := by rw [mk]; simp
    rw [this, hI]
    simp only [co, mon_one]
    norm_num

lemma cubeX {I} (h : IsIntegral I) (v : ℂ × ℂ) :
    cube I (X 0 + X 1) (4 * X 0 + X 1) v = 5 * v.1 ^ 3 + 12 * v.1 ^ 2 * v.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b⟩ := v
  have e : ((C a * X 0 + C b * X 1) ^ 3 * (X 0 + X 1) * (4 * X 0 + X 1) : MvPolynomial (Fin 2) ℂ) =
      (5 * a ^ 3 + 12 * a ^ 2 * b) • (X 0 ^ 4 * X 1) + X 0 ^ 5 * (4 * C a ^ 3) +
      X 1 ^ 2 * ((C a ^ 3 + 15 * C a ^ 2 * C b + 12 * C a * C b ^ 2) * X 0 ^ 3 +
        (3 * C a ^ 2 * C b + 15 * C a * C b ^ 2 + 4 * C b ^ 3) * X 0 ^ 2 * X 1 +
        (3 * C a * C b ^ 2 + 5 * C b ^ 3) * X 0 * X 1 ^ 2 + C b ^ 3 * X 1 ^ 3) := by
    rw [smul_eq_C_mul]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  show I _ = _
  dsimp only
  rw [e, map_add, map_add, h1, h2, map_smul, h3]
  simp

lemma cubeX' {I} (h : IsIntegral' I) (v : ℂ × ℂ) :
    cube I (4 * X 0 + X 1) (4 * X 0 + X 1) v =
      5 * v.1 ^ 3 + 3 * v.1 ^ 2 * v.2 - 9 * v.1 * v.2 ^ 2 + 9 * v.2 ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b⟩ := v
  have e : ((C a * X 0 + C b * X 1) ^ 3 * (4 * X 0 + X 1) * (4 * X 0 + X 1) : MvPolynomial (Fin 2) ℂ) =
      (5 * a ^ 3 + 3 * a ^ 2 * b - 9 * a * b ^ 2 + 9 * b ^ 3) • (X 0 ^ 4 * X 1) +
      X 0 ^ 5 * (16 * C a ^ 3) +
      X 1 * (X 1 + 3 * X 0) * (C b ^ 3 * X 1 ^ 3 + (3 * C a * C b ^ 2 + 5 * C b ^ 3) * X 0 * X 1 ^ 2 +
        (3 * C a ^ 2 * C b + 15 * C a * C b ^ 2 + C b ^ 3) * X 0 ^ 2 * X 1 +
        (C a ^ 3 + 15 * C a ^ 2 * C b + 3 * C a * C b ^ 2 - 3 * C b ^ 3) * X 0 ^ 3) := by
    rw [smul_eq_C_mul]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  show I _ = _
  dsimp only
  rw [e, map_add, map_add, h1, h2, map_smul, h3]
  simp

lemma noniso (g : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (c : ℂ)
    (h : ∀ v : ℂ × ℂ, 5 * (g v).1 ^ 3 + 3 * (g v).1 ^ 2 * (g v).2 - 9 * (g v).1 * (g v).2 ^ 2 +
      9 * (g v).2 ^ 3 = c * (5 * v.1 ^ 3 + 12 * v.1 ^ 2 * v.2)) : False := by
  obtain ⟨p, s, hu⟩ : ∃ p s, g (0, 1) = (p, s) := ⟨_, _, rfl⟩
  have key : ∀ (w : ℂ × ℂ) (t : ℂ),
      5 * (p + t * w.1) ^ 3 + 3 * (p + t * w.1) ^ 2 * (s + t * w.2) -
        9 * (p + t * w.1) * (s + t * w.2) ^ 2 + 9 * (s + t * w.2) ^ 3 =
      c * (5 * (t * (g.symm w).1) ^ 3 + 12 * (t * (g.symm w).1) ^ 2 * (1 + t * (g.symm w).2)) := by
    intro w t
    have := h ((0, 1) + t • g.symm w)
    rw [map_add, map_smul, hu, g.apply_symm_apply] at this
    simpa using this
  have d : ∀ w : ℂ × ℂ, (15 * p ^ 2 + 6 * p * s - 9 * s ^ 2) * w.1 +
      (3 * p ^ 2 - 18 * p * s + 27 * s ^ 2) * w.2 = 0 := by
    intro w
    linear_combination (8 / 12) * key w 1 - (8 / 12) * key w (-1) - (1 / 12) * key w 2 + (1 / 12) * key w (-2)
  have d1 := d (1, 0)
  have d2 := d (0, 1)
  simp only [mul_one, mul_zero, add_zero, zero_add] at d1 d2
  have e1 : p - 3 * s = 0 := by
    have : (p - 3 * s) ^ 2 = 0 := by linear_combination d2 / 3
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have e2 : p = 3 * s := by linear_combination e1
  have e3 : s = 0 := by
    have : s ^ 2 = 0 := by rw [e2] at d1; linear_combination d1 / 144
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  rw [e2, e3, mul_zero] at hu
  have := g.injective (hu.trans (map_zero g).symm)
  simpa using congrArg Prod.snd this

end W289445

open W289445 in
theorem OMA.solution : type_of% @OMA.S_mo_289445.main := by
  refine ⟨smX, smX', biX, biX', exI, exI', fun I I' h h' => ⟨cubeX h, cubeX' h', ?_⟩⟩
  rintro ⟨g, c, -, hg⟩
  refine noniso g c fun v => ?_
  have := hg v
  rwa [cubeX h, cubeX' h'] at this
