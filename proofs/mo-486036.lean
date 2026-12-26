import OMAStatements.S_mo_486036

namespace OMA.S_mo_486036

lemma coaction_of (s : G) (h0 : ∀ v1 v2, s v1 v2 0 0 = 0)
    (h : ∀ v1 v2 t1 t2 s1 s2, cop s v1 v2 t1 t2 s1 s2 =
      s v1 v2 t1 t2 + (v1 * t1 + t1 ^ 2) * s1 + s (r1 v1 t1) (r2 v1 v2 t1 t2) s1 s2) :
    IsCoaction (Q s) := by
  refine ⟨?_, ?_⟩
  · intro i j v1 v2
    fin_cases i <;> fin_cases j <;> simp [Q, h0]
  · intro i j
    funext v1 v2 t1 t2 s1 s2
    have := h v1 v2 t1 t2 s1 s2
    simp only [cop] at this
    fin_cases i <;> fin_cases j <;>
      simp [Q, cop, tens, Fin.sum_univ_three, this, r1] <;> ring

lemma of_coaction (s : G) (h : IsCoaction (Q s)) : (∀ v1 v2, s v1 v2 0 0 = 0) ∧
    (∀ v1 v2 t1 t2 s1 s2, cop s v1 v2 t1 t2 s1 s2 =
      s v1 v2 t1 t2 + (v1 * t1 + t1 ^ 2) * s1 + s (r1 v1 t1) (r2 v1 v2 t1 t2) s1 s2) := by
  refine ⟨fun v1 v2 => ?_, fun v1 v2 t1 t2 s1 s2 => ?_⟩
  · simpa [Q] using h.1 2 0 v1 v2
  · have := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (h.2 2 0) v1) v2) t1) t2) s1) s2
    simpa [Q, tens, Fin.sum_univ_three] using this

lemma map_iff (s s' : G) (x y z k l p q : ℤ) : IsMap (Q s) (Q s') (F x y z k l p q) ↔
    ∀ v1 v2 t1 t2, (t1 * x + k * r1 v1 t1 = k * v1 + y * t1) ∧
      ((v1 * t1 + t1 ^ 2) * y + l * r1 v1 t1 ^ 2 = l * v1 ^ 2 + z * (v1 * t1 + t1 ^ 2)) ∧
      (s v1 v2 t1 t2 * x + (v1 * t1 + t1 ^ 2) * (k * r1 v1 t1) +
          (p * r1 v1 t1 ^ 3 + q * r2 v1 v2 t1 t2) =
        p * v1 ^ 3 + q * v2 + l * v1 ^ 2 * t1 + z * s' v1 v2 t1 t2) := by
  constructor
  · intro h v1 v2 t1 t2
    have e := fun i k => congrFun (congrFun (congrFun (congrFun (h i k) v1) v2) t1) t2
    have e1 := e 1 0
    have e2 := e 2 1
    have e3 := e 2 0
    simp [Q, F, etaR, etaL, Fin.sum_univ_three] at e1 e2 e3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h i k
    funext v1 v2 t1 t2
    obtain ⟨e1, e2, e3⟩ := h v1 v2 t1 t2
    fin_cases i <;> fin_cases k <;> simp [Q, F, etaR, etaL, Fin.sum_univ_three] <;> linarith

end OMA.S_mo_486036

open OMA.S_mo_486036 in
theorem OMA.solution : type_of% @OMA.S_mo_486036.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v1 v2 t1 t2 s1 s2
    constructor
    · simp only [r1]; ring
    · simp only [r1, r2, c2]; ring
  · intro v1 t1 t2 s1 s2 u1 u2
    simp only [r1, c2]; ring
  · intro v1 v2 t1 t2
    simp only [a3, r1]; ring
  · intro a b c d e f
    constructor
    · intro h
      obtain ⟨h0, h1⟩ := of_coaction _ h
      have a0 := h0 1 0
      have b0 := h0 0 1
      have p1 := h1 0 0 1 0 1 0
      have p2 := h1 0 0 1 0 (-1) 0
      have p3 := h1 1 0 1 0 1 0
      simp only [G6, cop, c2, r1, r2] at a0 b0 p1 p2 p3
      ring_nf at a0 b0 p1 p2 p3
      subst a0 b0
      obtain ⟨m, n, hc, hd, he, hf⟩ : ∃ m n : ℤ, c = -1 + 3 * m - 3 * n ∧ d = 6 * m - 5 * n ∧
          e = -1 + 4 * m - 4 * n ∧ f = 3 + 2 * n :=
        ⟨(c + 1) / 3 + (f - 3) / 2, (f - 3) / 2, by omega, by omega, by omega, by omega⟩
      refine ⟨m, n, ?_⟩
      funext v1 v2 t1 t2
      simp only [G6, sol, s0, a3, dv2, r2, hc, hd, he, hf]
      ring
    · rintro ⟨m, n, h⟩
      rw [h]
      apply coaction_of
      · intro v1 v2
        simp [sol, s0, a3, dv2, r2]
      · intro v1 v2 t1 t2 s1 s2
        simp only [cop, sol, s0, a3, dv2, r1, r2, c2]
        ring
  · intro m n m' n'
    constructor
    · rintro ⟨x, y, z, k, l, p, q, hx, hy, hz, h⟩
      rw [map_iff] at h
      have e1 := (h 0 0 1 0).1
      have e2 := (h 0 0 1 0).2.1
      have f1 := (h 0 0 0 1).2.2
      have f2 := (h 0 0 1 0).2.2
      have f3 := (h 1 0 1 0).2.2
      have f4 := (h 1 0 (-1) 0).2.2
      simp only [sol, s0, a3, dv2, r1, r2] at e1 e2 f1 f2 f3 f4
      rw [Int.isUnit_iff] at hx hy hz
      rw [Int.ModEq]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        ring_nf at e1 e2 f1 f2 f3 f4 <;> omega
    · intro h
      obtain ⟨p, hp⟩ : ∃ p, m' - m = 2 * p := ⟨(m' - m) / 2, by rw [Int.ModEq] at h; omega⟩
      refine ⟨1, 1, 1, 0, 0, p, n' - n, isUnit_one, isUnit_one, isUnit_one, ?_⟩
      rw [map_iff]
      intro v1 v2 t1 t2
      obtain rfl : m' = m + 2 * p := by linarith
      simp only [sol, s0, a3, dv2, r1, r2]
      exact ⟨by ring, by ring, by ring⟩
  · intro m n m' n'
    rcases Int.even_or_odd (m' - m) with ⟨p, hp⟩ | ⟨p, hp⟩
    · refine ⟨1, 1, 1, 0, 0, p, n' - n, odd_one, odd_one, odd_one, ?_⟩
      rw [map_iff]
      intro v1 v2 t1 t2
      obtain rfl : m' = m + 2 * p := by linarith
      simp only [sol, s0, a3, dv2, r1, r2]
      exact ⟨by ring, by ring, by ring⟩
    · refine ⟨1, 1, 5, 0, 1, 2 * m + 5 * p + 5, 5 * n' + 6 - n, odd_one, odd_one, ⟨2, rfl⟩, ?_⟩
      rw [map_iff]
      intro v1 v2 t1 t2
      obtain rfl : m' = m + 2 * p + 1 := by linarith
      simp only [sol, s0, a3, dv2, r1, r2]
      exact ⟨by ring, by ring, by ring⟩
