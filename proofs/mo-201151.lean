import OMAStatements.S_mo_201151

open AlgebraicGeometry

namespace OMA.S_mo_201151

theorem cone0 (x : Fin 3 → ℝ) (h0 : 0 ≤ (5) * x 0 + (2) * x 1 + (-3) * x 2) (h1 : 0 ≤ (1) * x 0 + (1) * x 1 + (0) * x 2)
    (h2 : 0 ≤ (1) * x 0 + (0) * x 1 + (1) * x 2) (h3 : 0 ≤ (5) * x 0 + (-4) * x 1 + (1) * x 2) : x ∈ cone (face 0) := by
  rcases le_total 0 ((-1) * x 0 + (-4) * x 1 + (3) * x 2) with h | h
  · refine ⟨![((2) * x 0 + (2) * x 1 + (0) * x 2) / 6, 0, ((-1) * x 0 + (-4) * x 1 + (3) * x 2) / 6, 0, 0, 0, ((5) * x 0 + (2) * x 1 + (-3) * x 2) / 6, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring
  · refine ⟨![((2) * x 0 + (0) * x 1 + (2) * x 2) / 8, 0, 0, 0, ((1) * x 0 + (4) * x 1 + (-3) * x 2) / 8, 0, ((5) * x 0 + (-4) * x 1 + (1) * x 2) / 8, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring

theorem cone1 (x : Fin 3 → ℝ) (h0 : 0 ≤ (-1) * x 0 + (0) * x 1 + (-1) * x 2) (h1 : 0 ≤ (-1) * x 0 + (1) * x 1 + (0) * x 2)
    (h2 : 0 ≤ (-1) * x 0 + (0) * x 1 + (1) * x 2) (h3 : 0 ≤ (-1) * x 0 + (-1) * x 1 + (0) * x 2) : x ∈ cone (face 1) := by
  rcases le_total 0 ((0) * x 0 + (-1) * x 1 + (1) * x 2) with h | h
  · refine ⟨![0, ((-2) * x 0 + (2) * x 1 + (0) * x 2) / 4, 0, ((0) * x 0 + (-2) * x 1 + (2) * x 2) / 4, 0, 0, 0, ((-2) * x 0 + (0) * x 1 + (-2) * x 2) / 4], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring
  · refine ⟨![0, ((-2) * x 0 + (0) * x 1 + (2) * x 2) / 4, 0, 0, 0, ((0) * x 0 + (2) * x 1 + (-2) * x 2) / 4, 0, ((-2) * x 0 + (-2) * x 1 + (0) * x 2) / 4], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring

theorem cone2 (x : Fin 3 → ℝ) (h0 : 0 ≤ (1) * x 0 + (4) * x 1 + (-3) * x 2) (h1 : 0 ≤ (1) * x 0 + (1) * x 1 + (0) * x 2)
    (h2 : 0 ≤ (0) * x 0 + (1) * x 1 + (1) * x 2) (h3 : 0 ≤ (-5) * x 0 + (4) * x 1 + (-1) * x 2) : x ∈ cone (face 2) := by
  rcases le_total 0 ((-5) * x 0 + (-2) * x 1 + (3) * x 2) with h | h
  · refine ⟨![((2) * x 0 + (2) * x 1 + (0) * x 2) / 6, ((-5) * x 0 + (-2) * x 1 + (3) * x 2) / 6, 0, 0, 0, ((1) * x 0 + (4) * x 1 + (-3) * x 2) / 6, 0, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring
  · refine ⟨![((0) * x 0 + (2) * x 1 + (2) * x 2) / 10, 0, 0, 0, ((5) * x 0 + (2) * x 1 + (-3) * x 2) / 10, ((-5) * x 0 + (4) * x 1 + (-1) * x 2) / 10, 0, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring

theorem cone3 (x : Fin 3 → ℝ) (h0 : 0 ≤ (0) * x 0 + (-1) * x 1 + (-1) * x 2) (h1 : 0 ≤ (1) * x 0 + (-1) * x 1 + (0) * x 2)
    (h2 : 0 ≤ (0) * x 0 + (-1) * x 1 + (1) * x 2) (h3 : 0 ≤ (-1) * x 0 + (-1) * x 1 + (0) * x 2) : x ∈ cone (face 3) := by
  rcases le_total 0 ((-1) * x 0 + (0) * x 1 + (1) * x 2) with h | h
  · refine ⟨![0, 0, ((2) * x 0 + (-2) * x 1 + (0) * x 2) / 4, ((-2) * x 0 + (0) * x 1 + (2) * x 2) / 4, 0, 0, 0, ((0) * x 0 + (-2) * x 1 + (-2) * x 2) / 4], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring
  · refine ⟨![0, 0, ((0) * x 0 + (-2) * x 1 + (2) * x 2) / 4, 0, 0, 0, ((2) * x 0 + (0) * x 1 + (-2) * x 2) / 4, ((-2) * x 0 + (-2) * x 1 + (0) * x 2) / 4], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring

theorem cone4 (x : Fin 3 → ℝ) (h0 : 0 ≤ (-1) * x 0 + (-4) * x 1 + (3) * x 2) (h1 : 0 ≤ (1) * x 0 + (0) * x 1 + (1) * x 2)
    (h2 : 0 ≤ (0) * x 0 + (1) * x 1 + (1) * x 2) (h3 : 0 ≤ (-5) * x 0 + (-2) * x 1 + (3) * x 2) : x ∈ cone (face 4) := by
  rcases le_total 0 ((-5) * x 0 + (4) * x 1 + (-1) * x 2) with h | h
  · refine ⟨![((2) * x 0 + (0) * x 1 + (2) * x 2) / 8, ((-5) * x 0 + (4) * x 1 + (-1) * x 2) / 8, 0, ((-1) * x 0 + (-4) * x 1 + (3) * x 2) / 8, 0, 0, 0, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring
  · refine ⟨![((0) * x 0 + (2) * x 1 + (2) * x 2) / 10, 0, ((5) * x 0 + (-4) * x 1 + (1) * x 2) / 10, ((-5) * x 0 + (-2) * x 1 + (3) * x 2) / 10, 0, 0, 0, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring

theorem cone5 (x : Fin 3 → ℝ) (h0 : 0 ≤ (0) * x 0 + (-1) * x 1 + (-1) * x 2) (h1 : 0 ≤ (1) * x 0 + (0) * x 1 + (-1) * x 2)
    (h2 : 0 ≤ (0) * x 0 + (1) * x 1 + (-1) * x 2) (h3 : 0 ≤ (-1) * x 0 + (0) * x 1 + (-1) * x 2) : x ∈ cone (face 5) := by
  rcases le_total 0 ((-1) * x 0 + (1) * x 1 + (0) * x 2) with h | h
  · refine ⟨![0, 0, 0, 0, ((2) * x 0 + (0) * x 1 + (-2) * x 2) / 4, ((-2) * x 0 + (2) * x 1 + (0) * x 2) / 4, 0, ((0) * x 0 + (-2) * x 1 + (-2) * x 2) / 4], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring
  · refine ⟨![0, 0, 0, 0, ((0) * x 0 + (2) * x 1 + (-2) * x 2) / 4, 0, ((2) * x 0 + (-2) * x 1 + (0) * x 2) / 4, ((-2) * x 0 + (0) * x 1 + (-2) * x 2) / 4], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i hi; fin_cases i <;> simp [face] at hi ⊢
    · intro j; fin_cases j <;> simp [ray, Fin.sum_univ_eight] <;> ring

def sep : Fin 6 → Fin 6 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![1, 0, 0], ![5, -4, 1], ![1, 1, 0], ![5, 2, -3], ![1, 0, 1]],
    ![![-1, 0, 0], ![0, 0, 0], ![-1, -1, 0], ![-1, 1, 0], ![-1, 0, -1], ![-1, 0, 1]],
    ![![-5, 4, -1], ![1, 1, 0], ![0, 0, 0], ![0, 1, 0], ![1, 4, -3], ![0, 1, 1]],
    ![![-1, -1, 0], ![1, -1, 0], ![0, -1, 0], ![0, 0, 0], ![0, -1, -1], ![0, -1, 1]],
    ![![-5, -2, 3], ![1, 0, 1], ![-1, -4, 3], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]],
    ![![-1, 0, -1], ![1, 0, -1], ![0, -1, -1], ![0, 1, -1], ![0, 0, -1], ![0, 0, 0]]]

def pos : Fin 6 → Fin 3 → ℤ := ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

theorem sep_left : ∀ f g, ∀ i ∈ face f, 0 ≤ ∑ j, sep f g j * ray i j := by decide
theorem sep_right : ∀ f g, ∀ i ∈ face g, ∑ j, sep f g j * ray i j ≤ 0 := by decide
theorem sep_strict : ∀ f g, ∀ i ∈ face f, i ∉ face g → 0 < ∑ j, sep f g j * ray i j := by decide
theorem pos_strict : ∀ f, ∀ i ∈ face f, 0 < ∑ j, pos f j * ray i j := by decide

theorem pair (u : Fin 3 → ℤ) (c : Fin 8 → ℝ) (x : Fin 3 → ℝ)
    (hx : ∀ j, x j = ∑ i, c i * (ray i j : ℝ)) :
    ∑ j, (u j : ℝ) * x j = ∑ i, c i * ((∑ j, u j * ray i j : ℤ) : ℝ) := by
  simp only [hx, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cover (x : Fin 3 → ℝ) : ∃ f, x ∈ cone (face f) := by
    rcases le_total 0 ((1) * x 0 + (1) * x 1 + (0) * x 2) with h | h
    · rcases le_total 0 ((5) * x 0 + (2) * x 1 + (-3) * x 2) with h | h
      · rcases le_total 0 ((1) * x 0 + (0) * x 1 + (1) * x 2) with h | h
        · rcases le_total 0 ((5) * x 0 + (-4) * x 1 + (1) * x 2) with h | h
          · exact ⟨0, cone0 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
          · exact ⟨2, cone2 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
        · rcases le_total 0 ((0) * x 0 + (1) * x 1 + (1) * x 2) with h | h
          · exact ⟨2, cone2 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
          · exact ⟨5, cone5 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
      · rcases le_total 0 ((1) * x 0 + (4) * x 1 + (-3) * x 2) with h | h
        · exact ⟨2, cone2 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
        · exact ⟨4, cone4 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · rcases le_total 0 ((1) * x 0 + (0) * x 1 + (1) * x 2) with h | h
      · rcases le_total 0 ((0) * x 0 + (1) * x 1 + (1) * x 2) with h | h
        · exact ⟨4, cone4 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
        · exact ⟨3, cone3 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
      · rcases le_total 0 ((-1) * x 0 + (1) * x 1 + (0) * x 2) with h | h
        · rcases le_total 0 ((-1) * x 0 + (0) * x 1 + (1) * x 2) with h | h
          · exact ⟨1, cone1 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
          · exact ⟨5, cone5 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
        · rcases le_total 0 ((0) * x 0 + (-1) * x 1 + (1) * x 2) with h | h
          · exact ⟨3, cone3 x (by linarith) (by linarith) (by linarith) (by linarith)⟩
          · exact ⟨5, cone5 x (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem inter (f g : Fin 6) : cone (face f) ∩ cone (face g) = cone (face f ∩ face g) := by
  ext x
  constructor
  · rintro ⟨⟨c, hc, hcs, hcx⟩, ⟨d, hd, hds, hdx⟩⟩
    refine ⟨c, hc, ?_, hcx⟩
    have e1 := pair (sep f g) c x hcx
    have e2 := pair (sep f g) d x hdx
    have t1 : ∀ i ∈ Finset.univ, 0 ≤ c i * ((∑ j, sep f g j * ray i j : ℤ) : ℝ) := by
      intro i _
      by_cases hi : i ∈ face f
      · exact mul_nonneg (hc i) (by exact_mod_cast sep_left f g i hi)
      · rw [hcs i hi, zero_mul]
    have t2 : ∑ i, d i * ((∑ j, sep f g j * ray i j : ℤ) : ℝ) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : i ∈ face g
      · exact mul_nonpos_of_nonneg_of_nonpos (hd i) (by exact_mod_cast sep_right f g i hi)
      · rw [hds i hi, zero_mul]
    have t3 : ∑ i, c i * ((∑ j, sep f g j * ray i j : ℤ) : ℝ) = 0 :=
      le_antisymm (by rw [← e1, e2]; exact t2) (Finset.sum_nonneg t1)
    have t4 := (Finset.sum_eq_zero_iff_of_nonneg t1).1 t3
    intro i hi
    by_cases hf : i ∈ face f
    · have hg : i ∉ face g := fun h => hi (Finset.mem_inter.2 ⟨hf, h⟩)
      have hp : (0 : ℝ) < ((∑ j, sep f g j * ray i j : ℤ) : ℝ) := by
        exact_mod_cast sep_strict f g i hf hg
      exact (mul_eq_zero.1 (t4 i (Finset.mem_univ i))).resolve_right hp.ne'
    · exact hcs i hf
  · rintro ⟨c, hc, hcs, hcx⟩
    exact ⟨⟨c, hc, fun i hi => hcs i fun h => hi (Finset.mem_inter.1 h).1, hcx⟩,
      ⟨c, hc, fun i hi => hcs i fun h => hi (Finset.mem_inter.1 h).2, hcx⟩⟩

theorem strong (f : Fin 6) (x : Fin 3 → ℝ) (h1 : x ∈ cone (face f)) (h2 : -x ∈ cone (face f)) :
    x = 0 := by
  obtain ⟨c, hc, hcs, hcx⟩ := h1
  obtain ⟨d, hd, hds, hdx⟩ := h2
  have key : ∀ (c : Fin 8 → ℝ), (∀ i, 0 ≤ c i) → (∀ i, i ∉ face f → c i = 0) →
      ∀ i ∈ Finset.univ, 0 ≤ c i * ((∑ j, pos f j * ray i j : ℤ) : ℝ) := by
    intro c hc hcs i _
    by_cases hi : i ∈ face f
    · exact mul_nonneg (hc i) (by exact_mod_cast (pos_strict f i hi).le)
    · rw [hcs i hi, zero_mul]
  have e1 := pair (pos f) c x hcx
  have e2 := pair (pos f) d (-x) hdx
  have n1 := Finset.sum_nonneg (key c hc hcs)
  have n2 := Finset.sum_nonneg (key d hd hds)
  have e3 : ∑ j, (pos f j : ℝ) * (-x) j = -∑ j, (pos f j : ℝ) * x j := by
    simp [Finset.sum_neg_distrib]
  have t3 : ∑ i, c i * ((∑ j, pos f j * ray i j : ℤ) : ℝ) = 0 := by
    rw [← e2, e3, e1] at n2
    linarith
  have t4 := (Finset.sum_eq_zero_iff_of_nonneg (key c hc hcs)).1 t3
  have c0 : ∀ i, c i = 0 := by
    intro i
    by_cases hi : i ∈ face f
    · have hp : (0 : ℝ) < ((∑ j, pos f j * ray i j : ℤ) : ℝ) := by
        exact_mod_cast pos_strict f i hi
      exact (mul_eq_zero.1 (t4 i (Finset.mem_univ i))).resolve_right hp.ne'
    · exact hcs i hi
  funext j
  simp [hcx j, c0]

theorem cartier (m : Fin 6 → Fin 3 → ℝ)
    (h : ∀ f g, ∀ i ∈ face f ∩ face g,
      ∑ j, m f j * (ray i j : ℝ) = ∑ j, m g j * (ray i j : ℝ)) : ∀ f g, m f = m g := by
  have e0 := h 0 2 0 (by decide)
  have e1 := h 0 2 4 (by decide)
  have e2 := h 0 3 2 (by decide)
  have e3 := h 0 3 6 (by decide)
  have e4 := h 0 4 0 (by decide)
  have e5 := h 0 4 2 (by decide)
  have e6 := h 0 5 4 (by decide)
  have e7 := h 0 5 6 (by decide)
  have e8 := h 1 2 1 (by decide)
  have e9 := h 1 2 5 (by decide)
  have e10 := h 1 3 3 (by decide)
  have e11 := h 1 3 7 (by decide)
  have e12 := h 1 4 1 (by decide)
  have e13 := h 1 4 3 (by decide)
  have e14 := h 1 5 5 (by decide)
  have e15 := h 1 5 7 (by decide)
  have e16 := h 2 4 0 (by decide)
  have e17 := h 2 4 1 (by decide)
  have e18 := h 2 5 4 (by decide)
  have e19 := h 2 5 5 (by decide)
  have e20 := h 3 4 2 (by decide)
  have e21 := h 3 4 3 (by decide)
  have e22 := h 3 5 6 (by decide)
  have e23 := h 3 5 7 (by decide)
  simp [ray, Fin.sum_univ_three] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23
  have key : ∀ f, m f = m 0 := by
    intro f
    funext j
    fin_cases f <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> linarith
  intro f g
  rw [key f, key g]

theorem point (X : Scheme.{0}) (hF : IsField Γ(X, ⊤))
    (h : ∀ x : X, ∃ s : Γ(X, ⊤), x ∈ X.basicOpen s ∧ IsAffineOpen (X.basicOpen s)) :
    Subsingleton X := by
  constructor
  intro x y
  obtain ⟨s, hs, ha⟩ := h x
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  obtain ⟨t, ht⟩ := hF.mul_inv_cancel hs0
  have hu : IsUnit s := IsUnit.of_mul_eq_one t ht
  rw [Scheme.basicOpen_of_isUnit _ hu] at ha
  haveI : IsAffine (⊤ : X.Opens).toScheme := ha
  have : IsAffine X := IsAffine.of_isIso X.topIso.inv
  let _ := hF.toField
  have hsub : Subsingleton (PrimeSpectrum Γ(X, ⊤)) := inferInstance
  have hinj : Function.Injective X.isoSpec.hom := X.isoSpec.hom.homeomorph.injective
  exact hinj (Subsingleton.elim (α := PrimeSpectrum Γ(X, ⊤)) _ _)

end OMA.S_mo_201151

theorem OMA.solution : type_of% @OMA.S_mo_201151.main := by
  refine ⟨OMA.S_mo_201151.cover, OMA.S_mo_201151.inter, OMA.S_mo_201151.strong,
    OMA.S_mo_201151.cartier, ?_, OMA.S_mo_201151.point⟩
  intro m h f g
  have := OMA.S_mo_201151.cartier (fun f j => (m f j : ℝ))
    (fun f g i hi => by exact_mod_cast h f g i hi) f g
  funext j
  exact_mod_cast congrFun this j
