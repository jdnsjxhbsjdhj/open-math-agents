import OMAStatements.S_mo_255140

namespace W_mo_255140

def NZ (p q : ℤ × ℤ) : ℤ := |p.1 - q.1| + |p.2 - q.2|

noncomputable def P {V : Type} (d : V → V → ℝ) (w x y : V) : ℝ := (d w x + d w y - d x y) / 2

theorem prod_ineq {V : Type} (d : V → V → ℝ) (hsym : ∀ a b, d a b = d b a) (δ : ℝ)
    (h4 : ∀ x y z w, d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ)
    (w x y z : V) : min (P d w x y) (P d w y z) - δ ≤ P d w x z := by
  have h := h4 x z y w
  have e1 := hsym z w
  have e2 := hsym y w
  have e3 := hsym z y
  have e4 := hsym x w
  have m1 := min_le_left (P d w x y) (P d w y z)
  have m2 := min_le_right (P d w x y) (P d w y z)
  unfold P at *
  rcases le_total (d x y + d z w) (d x w + d z y) with hc | hc
  · rw [max_eq_right hc] at h
    linarith
  · rw [max_eq_left hc] at h
    linarith

theorem chain {V : Type} (d : V → V → ℝ) (hsym : ∀ a b, d a b = d b a) (δ : ℝ) (hδ : 0 ≤ δ)
    (h4 : ∀ x y z w, d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ)
    (f : ℕ → V) (w : V) (c : ℝ) :
    ∀ k a m : ℕ, 1 ≤ m → m ≤ 2 ^ k → (∀ i < m, c ≤ P d w (f (a + i)) (f (a + i + 1))) →
      c - k * δ ≤ P d w (f a) (f (a + m)) := by
  intro k
  induction k with
  | zero =>
    intro a m h1 h2 h
    rw [pow_zero] at h2
    have hm : m = 1 := by omega
    subst hm
    have := h 0 (by norm_num)
    simpa using this
  | succ k ih =>
    intro a m h1 h2 h
    push_cast
    by_cases hm : m ≤ 2 ^ k
    · have := ih a m h1 hm h
      linarith
    · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hA := ih a (2 ^ k) hk1 le_rfl (fun i hi => h i (by omega))
      have hB := ih (a + 2 ^ k) (m - 2 ^ k) (by omega) (by omega) (fun i hi => by
        have := h (2 ^ k + i) (by omega)
        rw [show a + (2 ^ k + i) = a + 2 ^ k + i by ring] at this
        exact this)
      rw [show a + 2 ^ k + (m - 2 ^ k) = a + m by omega] at hB
      have hP := prod_ineq d hsym δ h4 w (f a) (f (a + 2 ^ k)) (f (a + m))
      have := le_min hA hB
      linarith

theorem walk_mid {V : Type} (G : SimpleGraph V) (hG : G.Connected) :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), i ≤ p.length →
      ∃ y, G.dist u y ≤ i ∧ G.dist y v ≤ p.length - i := by
  intro u v p
  induction p with
  | @nil a =>
    intro i hi
    refine ⟨a, ?_, ?_⟩ <;> simp
  | @cons a b c h p ih =>
    intro i hi
    rcases i with _ | j
    · refine ⟨a, by simp, ?_⟩
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h p)
      simpa using this
    · rw [SimpleGraph.Walk.length_cons] at hi
      obtain ⟨y, hy1, hy2⟩ := ih j (by omega)
      refine ⟨y, ?_, ?_⟩
      · have t1 : G.dist a y ≤ G.dist a b + G.dist b y := hG.dist_triangle
        have t2 : G.dist a b ≤ 1 := by
          have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
          simpa using this
        omega
      · rw [SimpleGraph.Walk.length_cons]
        omega

theorem graph_mid {V : Type} (G : SimpleGraph V) (hG : G.Connected) (u v : V) :
    ∃ y, 2 * (G.dist u y : ℝ) ≤ G.dist u v + 1 ∧ 2 * (G.dist y v : ℝ) ≤ G.dist u v + 1 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨y, h1, h2⟩ := walk_mid G hG p (G.dist u v / 2) (by rw [hp]; exact Nat.div_le_self _ _)
  rw [hp] at h2
  refine ⟨y, ?_, ?_⟩
  · have : 2 * G.dist u y ≤ G.dist u v + 1 := by omega
    exact_mod_cast this
  · have : 2 * G.dist y v ≤ G.dist u v + 1 := by omega
    exact_mod_cast this

def U1 (n i : ℕ) : ℤ := if i ≤ n then (n : ℤ) else if i ≤ 3 * n then 2 * (n : ℤ) - i else -(n : ℤ)
def U2 (n i : ℕ) : ℤ := if i ≤ n then (i : ℤ) else if i ≤ 3 * n then (n : ℤ) else 4 * (n : ℤ) - i
def Up (n i : ℕ) : ℤ × ℤ := (U1 n i, U2 n i)
def Lo (n i : ℕ) : ℤ × ℤ := (U1 n i, -U2 n i)

theorem abs_two (a b : ℤ) (h1 : -1 ≤ a) (h2 : a ≤ 1) (h3 : -1 ≤ b) (h4 : b ≤ 1)
    (h5 : a = 0 ∨ b = 0) : |a| + |b| ≤ 1 := by
  rcases h5 with rfl | rfl
  · simp only [abs_zero, zero_add]; exact abs_le.mpr ⟨h3, h4⟩
  · simp only [abs_zero, add_zero]; exact abs_le.mpr ⟨h1, h2⟩

theorem up_step (n i : ℕ) : NZ (Up n i) (Up n (i + 1)) ≤ 1 := by
  unfold NZ Up
  dsimp only
  apply abs_two <;> (simp only [U1, U2]; split_ifs <;> omega)

theorem lo_step (n i : ℕ) : NZ (Lo n i) (Lo n (i + 1)) ≤ 1 := by
  unfold NZ Lo
  dsimp only
  apply abs_two <;> (simp only [U1, U2]; split_ifs <;> omega)

theorem up0 (n : ℕ) : Up n 0 = ((n : ℤ), (0 : ℤ)) := by simp [Up, U1, U2]
theorem lo0 (n : ℕ) : Lo n 0 = ((n : ℤ), (0 : ℤ)) := by simp [Lo, U1, U2]

theorem up4 (n : ℕ) (hn : 1 ≤ n) : Up n (4 * n) = (-(n : ℤ), (0 : ℤ)) := by
  unfold Up U1 U2
  split_ifs <;> (refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)

theorem lo4 (n : ℕ) (hn : 1 ≤ n) : Lo n (4 * n) = (-(n : ℤ), (0 : ℤ)) := by
  unfold Lo U1 U2
  split_ifs <;> (refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)

theorem u2_nonneg (n i : ℕ) (hi : i ≤ 4 * n) : 0 ≤ U2 n i := by
  unfold U2; split_ifs <;> omega

theorem endpt (n i : ℕ) (hi : i ≤ 4 * n) :
    ∃ t : ℤ, (t = n ∨ t = -n) ∧ |U1 n i - t| ≤ U2 n i := by
  by_cases h : i ≤ 2 * n
  · refine ⟨n, Or.inl rfl, abs_le.mpr ⟨?_, ?_⟩⟩ <;> (simp only [U1, U2]; split_ifs <;> omega)
  · refine ⟨-n, Or.inr rfl, abs_le.mpr ⟨?_, ?_⟩⟩ <;> (simp only [U1, U2]; split_ifs <;> omega)

theorem sep (n i j : ℕ) (hi : i ≤ 4 * n) (hj : j ≤ 4 * n) :
    ∃ t : ℤ, (t = n ∨ t = -n) ∧ NZ (Up n i) (t, 0) ≤ 2 * NZ (Up n i) (Lo n j) := by
  obtain ⟨t, ht, hle⟩ := endpt n i hi
  refine ⟨t, ht, ?_⟩
  have a1 := u2_nonneg n i hi
  have a2 := u2_nonneg n j hj
  unfold NZ Up Lo
  dsimp only
  rw [sub_zero, abs_of_nonneg a1, sub_neg_eq_add,
    abs_of_nonneg (by linarith : (0 : ℤ) ≤ U2 n i + U2 n j)]
  have := abs_nonneg (U1 n i - U1 n j)
  linarith

theorem nz_e (n : ℕ) : NZ ((n : ℤ), (0 : ℤ)) (-(n : ℤ), (0 : ℤ)) = 2 * n := by
  unfold NZ
  dsimp only
  rw [sub_self, abs_zero, add_zero, sub_neg_eq_add, abs_of_nonneg (by positivity)]
  ring

theorem core {V : Type} (d : V → V → ℝ) (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hmid : ∀ a b, ∃ y, 2 * d a y ≤ d a b + 1 ∧ 2 * d y b ≤ d a b + 1)
    (g : ℤ × ℤ → V) (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hU : ∀ p q, d (g p) (g q) ≤ L * (NZ p q : ℝ) + C)
    (hD : ∀ p q, (NZ p q : ℝ) ≤ L * d (g p) (g q) + C)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h4 : ∀ x y z w, d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ) : False := by
  have hL0 : 0 < L := by linarith
  have hden : 0 < 2 * L * (1 + 4 * L ^ 2) := mul_pos (mul_pos two_pos hL0) (by positivity)
  obtain ⟨a, hapos, ha1⟩ : ∃ a : ℝ, 0 < a ∧ 2 * L * (1 + 4 * L ^ 2) * a = 1 :=
    ⟨1 / (2 * L * (1 + 4 * L ^ 2)), one_div_pos.mpr hden, mul_one_div_cancel hden.ne'⟩
  have hK1 : 0 ≤ 4 * L ^ 2 * C + 2 * L * C + C + L := by
    have := mul_nonneg (mul_nonneg hL0.le hL0.le) hC
    have := mul_nonneg hL0.le hC
    nlinarith
  obtain ⟨s, hs⟩ := exists_nat_gt
    ((3 / 2 + (L + C) / 2 + 4 * δ) / a + (4 * L ^ 2 * C + 2 * L * C + C + L) + 1)
  have hX : 0 ≤ (3 / 2 + (L + C) / 2 + 4 * δ) / a := div_nonneg (by linarith) hapos.le
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have has : 3 / 2 + (L + C) / 2 + 4 * δ < a * s := by
    have h1 : (3 / 2 + (L + C) / 2 + 4 * δ) / a < s := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hapos
    have h3 : a * ((3 / 2 + (L + C) / 2 + 4 * δ) / a) = 3 / 2 + (L + C) / 2 + 4 * δ := by
      field_simp
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ (2 * s) := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.one_le_two_pow
  have hnR : (n : ℝ) = ((2 : ℝ) ^ s) ^ 2 := by rw [hn]; push_cast; ring
  have hs2 : (s : ℝ) < 2 ^ s := by
    exact_mod_cast (Nat.lt_two_pow_self (n := s))
  have hsq : (s : ℝ) * s ≤ n := by
    rw [hnR, sq]; exact mul_self_le_mul_self (Nat.cast_nonneg s) hs2.le
  have hss : (s : ℝ) ≤ s * s := by nlinarith
  have hA : 4 * L ^ 2 * C + 2 * L * C + C + L < n := by linarith
  have hB : 1 / 2 + (L + C) / 2 + 2 * δ + 2 * s * δ < a * n := by
    have b1 : a * (s * s) ≤ a * n := mul_le_mul_of_nonneg_left hsq hapos.le
    have b2 : (3 / 2 + (L + C) / 2 + 4 * δ) * s < a * s * s :=
      mul_lt_mul_of_pos_right has (by linarith)
    have b3 : 1 / 2 + (L + C) / 2 + 2 * δ ≤ (1 / 2 + (L + C) / 2 + 2 * δ) * s :=
      le_mul_of_one_le_right (by linarith) hs1
    nlinarith
  have hr : 2 * L * (1 + 4 * L ^ 2) * (a * n) = n := by rw [← mul_assoc, ha1, one_mul]
  have hDlow : 2 * (n : ℝ) ≤ L * d (g ((n : ℤ), (0 : ℤ))) (g (-(n : ℤ), (0 : ℤ))) + C := by
    have := hD ((n : ℤ), (0 : ℤ)) (-(n : ℤ), (0 : ℤ))
    rw [nz_e] at this
    push_cast at this
    linarith
  obtain ⟨y, hy1, hy2⟩ := hmid (g ((n : ℤ), (0 : ℤ))) (g (-(n : ℤ), (0 : ℤ)))
  have hfp : d (g ((n : ℤ), (0 : ℤ))) (g (-(n : ℤ), (0 : ℤ))) - 1 ≤
      2 * d y (g ((n : ℤ), (0 : ℤ))) := by
    have := htri (g ((n : ℤ), (0 : ℤ))) y (g (-(n : ℤ), (0 : ℤ)))
    have := hsym y (g ((n : ℤ), (0 : ℤ)))
    linarith
  have hfm : d (g ((n : ℤ), (0 : ℤ))) (g (-(n : ℤ), (0 : ℤ))) - 1 ≤
      2 * d y (g (-(n : ℤ), (0 : ℤ))) := by
    have := htri (g ((n : ℤ), (0 : ℤ))) y (g (-(n : ℤ), (0 : ℤ)))
    linarith
  have key : ∃ F : ℕ → ℤ × ℤ, F 0 = ((n : ℤ), (0 : ℤ)) ∧ F (4 * n) = (-(n : ℤ), (0 : ℤ)) ∧
      (∀ i, NZ (F i) (F (i + 1)) ≤ 1) ∧ ∀ i ≤ 4 * n, a * n ≤ d y (g (F i)) := by
    by_cases hA2 : ∀ i ≤ 4 * n, a * n ≤ d y (g (Up n i))
    · exact ⟨Up n, up0 n, up4 n hn1, up_step n, hA2⟩
    by_cases hB2 : ∀ i ≤ 4 * n, a * n ≤ d y (g (Lo n i))
    · exact ⟨Lo n, lo0 n, lo4 n hn1, lo_step n, hB2⟩
    exfalso
    simp only [not_forall, not_le, exists_prop] at hA2 hB2
    obtain ⟨i, hi, hi'⟩ := hA2
    obtain ⟨j, hj, hj'⟩ := hB2
    obtain ⟨t, ht, hle⟩ := sep n i j hi hj
    have e1 : d (g ((n : ℤ), (0 : ℤ))) (g (-(n : ℤ), (0 : ℤ))) - 1 ≤ 2 * d y (g (t, 0)) := by
      rcases ht with rfl | rfl
      · exact hfp
      · exact hfm
    have q1 := hD (Up n i) (Lo n j)
    have q2 := hU (Up n i) (t, 0)
    have q3 := htri (g (Up n i)) y (g (Lo n j))
    have q4 := htri y (g (Up n i)) (g (t, 0))
    have s1 := hsym (g (Up n i)) y
    have hle' : (NZ (Up n i) (t, 0) : ℝ) ≤ 2 * (NZ (Up n i) (Lo n j) : ℝ) := by
      exact_mod_cast hle
    have c1 : d (g (Up n i)) (g (Lo n j)) < 2 * (a * n) := by linarith
    have c2 : (NZ (Up n i) (Lo n j) : ℝ) ≤ L * (2 * (a * n)) + C := by
      have := mul_le_mul_of_nonneg_left c1.le hL0.le
      linarith
    have c3 : (NZ (Up n i) (t, 0) : ℝ) ≤ 2 * (L * (2 * (a * n)) + C) := by linarith
    have c4 : d (g (Up n i)) (g (t, 0)) ≤ L * (2 * (L * (2 * (a * n)) + C)) + C := by
      have := mul_le_mul_of_nonneg_left c3 hL0.le
      linarith
    have c5 : d y (g (t, 0)) < a * n + (L * (2 * (L * (2 * (a * n)) + C)) + C) := by linarith
    have c6 := mul_le_mul_of_nonneg_left e1 hL0.le
    have c7 : L * (2 * d y (g (t, 0))) <
        L * (2 * (a * n + (L * (2 * (L * (2 * (a * n)) + C)) + C))) :=
      mul_lt_mul_of_pos_left (by linarith) hL0
    nlinarith
  obtain ⟨F, hF0, hF4, hFs, hFf⟩ := key
  have hstep : ∀ i < 4 * n, a * n - (L + C) / 2 ≤
      P d y ((fun i => g (F i)) (0 + i)) ((fun i => g (F i)) (0 + i + 1)) := by
    intro i hi
    simp only [zero_add]
    have e1 := hFf i (by omega)
    have e2 := hFf (i + 1) (by omega)
    have e3 := hU (F i) (F (i + 1))
    have e4 : (NZ (F i) (F (i + 1)) : ℝ) ≤ 1 := by exact_mod_cast hFs i
    have e5 : L * (NZ (F i) (F (i + 1)) : ℝ) ≤ L * 1 := mul_le_mul_of_nonneg_left e4 hL0.le
    unfold P
    linarith
  have h1 : 1 ≤ 4 * n := by omega
  have h2 : 4 * n ≤ 2 ^ (2 * s + 2) := le_of_eq (by rw [hn, pow_add]; ring)
  have hch := chain d hsym δ hδ h4 (fun i => g (F i)) y (a * n - (L + C) / 2) (2 * s + 2) 0
    (4 * n) h1 h2 hstep
  simp only [zero_add] at hch
  rw [hF0, hF4] at hch
  unfold P at hch
  push_cast at hch
  have := hsym y (g ((n : ℤ), (0 : ℤ)))
  linarith

end W_mo_255140

theorem OMA.solution : type_of% @OMA.S_mo_255140.main := by
  intro V G hG g L C hL hC hU hD δ
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  refine W_mo_255140.core (fun a b => (G.dist a b : ℝ)) ?_ ?_ ?_ g L C hL hC hU hD (max δ 0)
    (le_max_right _ _) ?_
  · intro a b
    show (G.dist a b : ℝ) = G.dist b a
    rw [SimpleGraph.dist_comm]
  · intro a b c
    show (G.dist a c : ℝ) ≤ G.dist a b + G.dist b c
    exact_mod_cast hG.dist_triangle
  · intro a b
    exact W_mo_255140.graph_mid G hG a b
  · intro x y z w
    have := hcon x y z w
    have := le_max_left δ 0
    show (G.dist x y : ℝ) + G.dist z w ≤ max ((G.dist x z : ℝ) + G.dist y w) ((G.dist x w : ℝ) + G.dist y z) + 2 * max δ 0
    linarith
