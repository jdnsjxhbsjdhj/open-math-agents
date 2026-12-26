import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Order the two right-hand classes by size. In each of the 19 size cases,
test rational weights of mass equal to the integer half-order. If all
the tested cuts exceed the threshold, a rational linear combination
contradicts the two left degree bounds or the total edge bound.
-/

open scoped BigOperators

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  have certify (N A B C D : ℕ) (AB AC AD BC BD CD : ℚ)
      (hNlo : 21 ≤ N) (hNhi : N < 24) (hsum : A+B+C+D=N)
      (hA : 41*N < 250*A) (hAB : A ≤ B) (hB : 1000*B < 312*N)
      (hRlo : N ≤ 2*(C+D)) (hRhi : 9*(C+D) < 5*N)
      (hC : 8*C < 3*N) (hD : 8*D < 3*N) (hCD : C ≤ D)
      (hdegA : AB+AC+AD ≤ (A : ℚ)*B) (hdegB : AB+BC+BD ≤ (A : ℚ)*B)
      (htot4 : 4*(AB+AC+AD+BC+BD+CD) ≤ (N : ℚ)*((A : ℚ)+B))
      (hbad : ∀ x y z t : ℚ, 0 ≤ x ∧ x ≤ 1 → 0 ≤ y ∧ y ≤ 1 →
        0 ≤ z ∧ z ≤ 1 → 0 ≤ t ∧ t ≤ 1 →
        ((N/2 : ℕ) : ℚ) ≤ A*x+B*y+C*z+D*t →
        (N : ℚ)^2 < 50*(AB*x*y+AC*x*z+AD*x*t+BC*y*z+BD*y*t+CD*z*t)) : False := by
    have sizeCases :
        (N = 21 ∧ A = 4 ∧ B = 6 ∧ C = 4 ∧ D = 7) ∨
        (N = 21 ∧ A = 4 ∧ B = 6 ∧ C = 5 ∧ D = 6) ∨
        (N = 21 ∧ A = 5 ∧ B = 5 ∧ C = 4 ∧ D = 7) ∨
        (N = 21 ∧ A = 5 ∧ B = 5 ∧ C = 5 ∧ D = 6) ∨
        (N = 22 ∧ A = 4 ∧ B = 6 ∧ C = 4 ∧ D = 8) ∨
        (N = 22 ∧ A = 4 ∧ B = 6 ∧ C = 5 ∧ D = 7) ∨
        (N = 22 ∧ A = 4 ∧ B = 6 ∧ C = 6 ∧ D = 6) ∨
        (N = 22 ∧ A = 5 ∧ B = 5 ∧ C = 4 ∧ D = 8) ∨
        (N = 22 ∧ A = 5 ∧ B = 5 ∧ C = 5 ∧ D = 7) ∨
        (N = 22 ∧ A = 5 ∧ B = 5 ∧ C = 6 ∧ D = 6) ∨
        (N = 22 ∧ A = 5 ∧ B = 6 ∧ C = 3 ∧ D = 8) ∨
        (N = 22 ∧ A = 5 ∧ B = 6 ∧ C = 4 ∧ D = 7) ∨
        (N = 22 ∧ A = 5 ∧ B = 6 ∧ C = 5 ∧ D = 6) ∨
        (N = 23 ∧ A = 4 ∧ B = 7 ∧ C = 4 ∧ D = 8) ∨
        (N = 23 ∧ A = 4 ∧ B = 7 ∧ C = 5 ∧ D = 7) ∨
        (N = 23 ∧ A = 4 ∧ B = 7 ∧ C = 6 ∧ D = 6) ∨
        (N = 23 ∧ A = 5 ∧ B = 6 ∧ C = 4 ∧ D = 8) ∨
        (N = 23 ∧ A = 5 ∧ B = 6 ∧ C = 5 ∧ D = 7) ∨
        (N = 23 ∧ A = 5 ∧ B = 6 ∧ C = 6 ∧ D = 6) := by
      have hn : N = 21 ∨ N = 22 ∨ N = 23 := by omega
      have ha : A = 4 ∨ A = 5 := by omega
      have hb : B = 5 ∨ B = 6 ∨ B = 7 := by omega
      rcases hn with rfl | rfl | rfl <;>
        rcases ha with rfl | rfl <;>
        rcases hb with rfl | rfl | rfl <;>
        norm_num <;> omega
    rcases sizeCases with ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    · -- 21, (4, 6, 4, 7). Weighted edge bound 6.
      have cut1 := hbad 0 (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegB
      linarith only [cut1, cut2, cut3, hdegB]
    · -- 21, (4, 6, 5, 6). Weighted edge bound 32/5.
      have cut1 := hbad 0 (2/3) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 (4/5) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegB
      linarith only [cut1, cut2, cut3, hdegB]
    · -- 21, (5, 5, 4, 7). Weighted edge bound 15/2.
      have cut1 := hbad 0 (3/5) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad (1/5) 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad (3/5) 0 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 hdegA hdegB
      linarith only [cut1, cut2, cut3, cut4, hdegA, hdegB]
    · -- 21, (5, 5, 5, 6). Weighted edge bound 100/13.
      have cut1 := hbad (4/5) 0 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegA
      linarith only [cut1, cut2, cut3, hdegA]
    · -- 22, (4, 6, 4, 8). Weighted edge bound 818/107.
      have cut1 := hbad 0 (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 1 (1/8) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad (1/4) 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 1 0 (1/8) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 hdegA hdegB htot4
      linarith only [cut1, cut2, cut3, cut4, hdegA, hdegB, htot4]
    · -- 22, (4, 6, 5, 7). Weighted edge bound 288/37.
      have cut1 := hbad 0 (2/3) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 (1/7) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 1 (1/5) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 hdegA hdegB
      linarith only [cut1, cut2, cut3, cut4, hdegA, hdegB]
    · -- 22, (4, 6, 6, 6). Weighted edge bound 8.
      have cut1 := hbad 0 (5/6) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 (5/6) 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 (1/6) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 1 (1/6) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 hdegA hdegB
      linarith only [cut1, cut2, cut3, cut4, hdegA, hdegB]
    · -- 22, (5, 5, 4, 8). Weighted edge bound 60/7.
      have cut1 := hbad 0 0 (3/4) 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 (3/5) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad (3/5) 0 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 (2/5) 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut5 := hbad 1 1 (1/4) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 cut5 hdegA htot4
      linarith only [cut1, cut2, cut3, cut4, cut5, hdegA, htot4]
    · -- 22, (5, 5, 5, 7). Weighted edge bound 28/3.
      have cut1 := hbad 0 (4/5) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad (4/5) 0 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 (1/5) 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 1 (1/5) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 hdegA hdegB
      linarith only [cut1, cut2, cut3, cut4, hdegA, hdegB]
    · -- 22, (5, 5, 6, 6). Weighted edge bound 75/8.
      have cut1 := hbad 0 1 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 (1/6) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 1 (1/6) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 hdegA hdegB
      linarith only [cut1, cut2, cut3, cut4, hdegA, hdegB]
    · -- 22, (5, 6, 3, 8). Weighted edge bound 9.
      have cut1 := hbad 0 (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad (2/5) 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad (3/5) 0 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 hdegA hdegB
      linarith only [cut1, cut2, cut3, cut4, hdegA, hdegB]
    · -- 22, (5, 6, 4, 7). Weighted edge bound 1562/163.
      have cut1 := hbad 0 (2/3) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 1 (1/7) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad (1/5) 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad (4/5) 0 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut5 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 cut5 hdegB htot4
      linarith only [cut1, cut2, cut3, cut4, cut5, hdegB, htot4]
    · -- 22, (5, 6, 5, 6). Weighted edge bound 75/8.
      have cut1 := hbad 0 (5/6) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegB
      linarith only [cut1, cut2, cut3, hdegB]
    · -- 23, (4, 7, 4, 8). Weighted edge bound 84/13.
      have cut1 := hbad 0 (3/7) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegB
      linarith only [cut1, cut2, cut3, hdegB]
    · -- 23, (4, 7, 5, 7). Weighted edge bound 7.
      have cut1 := hbad 0 (4/7) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 (4/5) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegB
      linarith only [cut1, cut2, cut3, hdegB]
    · -- 23, (4, 7, 6, 6). Weighted edge bound 7.
      have cut1 := hbad 0 1 0 (2/3) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 (2/3) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegB
      linarith only [cut1, cut2, cut3, hdegB]
    · -- 23, (5, 6, 4, 8). Weighted edge bound 108/13.
      have cut1 := hbad 0 (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad (1/5) 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad (3/5) 0 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut4 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 cut4 hdegA hdegB
      linarith only [cut1, cut2, cut3, cut4, hdegA, hdegB]
    · -- 23, (5, 6, 5, 7). Weighted edge bound 60/7.
      have cut1 := hbad 0 (2/3) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegB
      linarith only [cut1, cut2, cut3, hdegB]
    · -- 23, (5, 6, 6, 6). Weighted edge bound 150/17.
      have cut1 := hbad 0 (5/6) 0 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut2 := hbad 0 (5/6) 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have cut3 := hbad 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      norm_num at cut1 cut2 cut3 hdegB
      linarith only [cut1, cut2, cut3, hdegB]
  classical
  intro n e s m
  dsimp only
  intro hnlo hnhi hs ha hab hb hrlo hrhi hright _ _ htight
    hdiag hsym hdegA hdegB htot
  let a := s (.inl 0)
  let b := s (.inl 1)
  let c := s (.inr 0)
  let d := s (.inr 1)
  let ab : ℚ := m (.inl 0) (.inl 1)
  let ac : ℚ := m (.inl 0) (.inr 0)
  let ad : ℚ := m (.inl 0) (.inr 1)
  let bc : ℚ := m (.inl 1) (.inr 0)
  let bd : ℚ := m (.inl 1) (.inr 1)
  let cd : ℚ := m (.inr 0) (.inr 1)
  have hsizes : a + b + c + d = n := by
    simpa [Fintype.sum_sum_type, Fin.sum_univ_two, a, b, c, d, add_assoc] using hs
  have h10 := (hsym (.inl 1) (.inl 0)).1
  have h20 := (hsym (.inr 0) (.inl 0)).1
  have h21 := (hsym (.inr 0) (.inl 1)).1
  have h30 := (hsym (.inr 1) (.inl 0)).1
  have h31 := (hsym (.inr 1) (.inl 1)).1
  have h32 := (hsym (.inr 1) (.inr 0)).1
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, hdiag, h10, h20, h21,
    h30, h31, h32, zero_add, add_zero] at hdegA hdegB htot
  have degA : ab + ac + ad ≤ (a : ℚ) * b := by
    dsimp [ab, ac, ad, a, b]
    exact_mod_cast (show m (.inl 0) (.inl 1) + m (.inl 0) (.inr 0) + m (.inl 0) (.inr 1)
        ≤ s (.inl 0) * s (.inl 1) by omega)
  have degB : ab + bc + bd ≤ (a : ℚ) * b := by
    dsimp [ab, bc, bd, a, b]
    exact_mod_cast (show m (.inl 0) (.inl 1) + m (.inl 1) (.inr 0) + m (.inl 1) (.inr 1)
        ≤ s (.inl 0) * s (.inl 1) by omega)
  have edgeSum : ab + ac + ad + bc + bd + cd = (e : ℚ) := by
    dsimp [ab, ac, ad, bc, bd, cd]
    exact_mod_cast (show m (.inl 0) (.inl 1) + m (.inl 0) (.inr 0) + m (.inl 0) (.inr 1)
      + m (.inl 1) (.inr 0) + m (.inl 1) (.inr 1) + m (.inr 0) (.inr 1) = e by omega)
  have edge4 : 4 * (e : ℚ) ≤ (n : ℚ) * ((a : ℚ) + b) := by exact_mod_cast htight
  by_contra noCut
  have badCut (x y z t : ℚ)
      (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
      (hz : 0 ≤ z ∧ z ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
      (hmass : ((n/2 : ℕ) : ℚ) ≤ a*x + b*y + c*z + d*t) :
      (n : ℚ)^2 < 50 * (ab*x*y + ac*x*z + ad*x*t + bc*y*z + bd*y*t + cd*z*t) := by
    let w : Fin 2 ⊕ Fin 2 → ℚ := Sum.elim ![x,y] ![z,t]
    have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := by
      intro i
      rcases i with i | i <;> fin_cases i <;> assumption
    have hm : ((n/2 : ℕ) : ℚ) ≤ ∑ i, s i * w i := by
      simpa [Fintype.sum_sum_type, Fin.sum_univ_two, w, a, b, c, d, add_assoc] using hmass
    by_contra! hcost
    apply noCut
    refine ⟨w, hw, hm, ?_⟩
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, w, hdiag, h10, h20, h21, h30, h31, h32]
    dsimp [ab, ac, ad, bc, bd, cd] at hcost
    linarith only [hcost]
  have hc : 8*c < 3*n := hright 0
  have hd : 8*d < 3*n := hright 1
  rcases le_total c d with hcd | hdc
  · exact certify n a b c d ab ac ad bc bd cd hnlo hnhi hsizes ha hab hb
      hrlo hrhi hc hd hcd degA degB
      (by simpa only [edgeSum] using edge4) badCut
  · refine certify n a b d c ab ad ac bd bc cd hnlo hnhi (by omega) ha hab hb
      (by change n ≤ 2*(c+d) at hrlo; omega)
      (by change 9*(c+d) < 5*n at hrhi; omega) hd hc hdc ?_ ?_ ?_ ?_
    · linarith only [degA]
    · linarith only [degB]
    · linarith only [edgeSum, edge4]
    · intro x y z t hx hy hz ht hm
      have mass : ((n/2 : ℕ) : ℚ) ≤ a*x+b*y+c*t+d*z := by linarith only [hm]
      have cut := badCut x y t z hx hy ht hz mass
      linarith only [cut]
