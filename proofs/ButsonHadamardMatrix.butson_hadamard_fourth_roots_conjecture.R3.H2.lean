import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3

-- Credit: @josephabickel

open Complex

namespace OMA.ButsonR3H2Proof

open ButsonHadamardMatrix

lemma of_index {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (hc : Fintype.card ι = n)
    (N : Matrix ι ι ℂ) (h4 : ∀ x y, N x y ^ 4 = 1)
    (hG : ∀ x y, (∑ z, N x z * star (N y z)) = if x = y then (n : ℂ) else 0) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨N.submatrix e e, by norm_num, fun i j => h4 _ _, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Equiv.sum_comp e (fun z => N (e i) z * star (N (e j) z)), hG]
  by_cases h : i = j
  · subst h; simp
  · have : e i ≠ e j := e.injective.ne h
    simp [h, this]

lemma sum_four {m : ℕ} (f g1 g2 h1 h2 : Fin m → ℂ) (α β γ δ : ℂ)
    (H : ∀ j, f j = α * g1 j + β * g2 j + γ * h1 j + δ * h2 j) :
    (∑ j, f j) = α * (∑ j, g1 j) + β * (∑ j, g2 j) + γ * (∑ j, h1 j) + δ * (∑ j, h2 j) := by
  simp only [H, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma four_root_cases {z : ℂ} (h : z = 1 ∨ z = -1 ∨ z = I ∨ z = -I) : z ^ 4 = 1 := by
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · norm_num
  · exact Complex.I_pow_four
  · rw [neg_pow, Complex.I_pow_four]; norm_num

lemma quarter (u v : ℤ) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    let z : ℂ := ((u : ℂ) + I * v) * ((1 - I) / 2)
    z = 1 ∨ z = -1 ∨ z = I ∨ z = -I := by
  intro z
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · left; apply Complex.ext <;> simp [z] <;> norm_num
  · right; right; right; apply Complex.ext <;> simp [z] <;> norm_num
  · right; right; left; apply Complex.ext <;> simp [z] <;> norm_num
  · right; left; apply Complex.ext <;> simp [z] <;> norm_num

theorem turyn (m : ℕ) (W : Fin 4 → Matrix (Fin m) (Fin m) ℤ)
    (hW : ∀ a i j, W a i j = 1 ∨ W a i j = -1)
    (hA : ∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j)
    (hD : ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) = if i = k then 4 * (m : ℤ) else 0) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  classical
  let w : Fin 4 → Fin m → Fin m → ℂ := fun a i j => ((W a i j : ℤ) : ℂ)
  have hstar : ∀ a i j, star (w a i j) = w a i j := fun a i j => by simp [w]
  -- antisymmetric parts vanish
  let d : Fin 4 → Fin 4 → Fin m → Fin m → Fin m → ℂ := fun a b i k j =>
    w a i j * w b k j - w b i j * w a k j
  have hd : ∀ a b i k, (∑ j, d a b i k j) = 0 := by
    intro a b i k
    have h := congrArg (fun t : ℤ => (t : ℂ)) (hA a b i k)
    simp only [Int.cast_sum, Int.cast_mul] at h
    simp only [d, Finset.sum_sub_distrib, w]
    rw [h, sub_self]
  let s : Fin m → Fin m → Fin m → ℂ := fun i k j =>
    (w 0 i j * w 0 k j + w 1 i j * w 1 k j) + (w 2 i j * w 2 k j + w 3 i j * w 3 k j)
  have hs : ∀ i k, (∑ j, s i k j) = if i = k then 4 * (m : ℂ) else 0 := by
    intro i k
    have h := congrArg (fun t : ℤ => (t : ℂ)) (hD i k)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add] at h
    rw [show (∑ j, s i k j) = _ from h]
    split_ifs <;> simp
  let c : ℂ := (1 - I) / 2
  let X : Fin m → Fin m → ℂ := fun i j => (w 0 i j + I * w 1 i j) * c
  let Y : Fin m → Fin m → ℂ := fun i j => (w 2 i j + I * w 3 i j) * c
  have hX : ∀ i j, star (X i j) = (w 0 i j - I * w 1 i j) * ((1 + I) / 2) := by
    intro i j
    apply Complex.ext <;> simp [X, c, w]
  have hY : ∀ i j, star (Y i j) = (w 2 i j - I * w 3 i j) * ((1 + I) / 2) := by
    intro i j
    apply Complex.ext <;> simp [Y, c, w]
  let N : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ := fun x y =>
    if x.1 = 0 then (if y.1 = 0 then X x.2 y.2 else Y x.2 y.2)
    else (if y.1 = 0 then star (Y x.2 y.2) else - star (X x.2 y.2))
  apply of_index (2 * m) (by simp) N
  · rintro ⟨r, i⟩ ⟨c', j⟩
    have hx := quarter (W 0 i j) (W 1 i j) (hW 0 i j) (hW 1 i j)
    have hy := quarter (W 2 i j) (W 3 i j) (hW 2 i j) (hW 3 i j)
    have h1 : X i j ^ 4 = 1 := four_root_cases hx
    have h2 : Y i j ^ 4 = 1 := four_root_cases hy
    have h3 : star (X i j) ^ 4 = 1 := by rw [← star_pow, h1, star_one]
    have h4 : star (Y i j) ^ 4 = 1 := by rw [← star_pow, h2, star_one]
    have h5 : (-star (X i j)) ^ 4 = 1 := by rw [Even.neg_pow ⟨2, rfl⟩, h3]
    have key : N (r, i) (c', j) = X i j ∨ N (r, i) (c', j) = Y i j ∨
        N (r, i) (c', j) = star (Y i j) ∨ N (r, i) (c', j) = -star (X i j) := by
      by_cases hr : r = 0 <;> by_cases hc : c' = 0 <;> simp [N, hr, hc]
    rcases key with h | h | h | h <;> rw [h]
    · exact h1
    · exact h2
    · exact h4
    · exact h5
  · rintro ⟨r, i⟩ ⟨r', k⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [← Finset.sum_add_distrib]
    fin_cases r <;> fin_cases r'
    · simp only [N, Fin.zero_eta, Fin.isValue, if_true, Fin.mk_one, one_ne_zero, if_false]
      rw [sum_four _ (s i k) (d 1 0 i k) (d 3 2 i k) (s i k) (1/2) (I/2) (I/2) 0 (fun j => by
        rw [hX, hY]; apply Complex.ext <;> simp [X, Y, c, s, d, w] <;> ring)]
      rw [hs, hd, hd]
      by_cases h : i = k
      · subst h; simp; ring
      · simp [h]
    · simp only [N, Fin.zero_eta, Fin.isValue, if_true, Fin.mk_one, one_ne_zero, if_false]
      rw [sum_four _ (d 0 2 i k) (d 1 3 i k) (d 0 3 i k) (d 1 2 i k) (-I/2) (I/2) (1/2) (1/2) (fun j => by
        rw [star_neg, star_star, star_star]; apply Complex.ext <;> simp [X, Y, c, d, w] <;> ring)]
      rw [hd, hd, hd, hd]; simp
    · simp only [N, Fin.zero_eta, Fin.isValue, if_true, Fin.mk_one, one_ne_zero, if_false]
      rw [sum_four _ (d 0 2 i k) (d 1 3 i k) (d 0 3 i k) (d 1 2 i k) (-I/2) (I/2) (-1/2) (-1/2) (fun j => by
        rw [hX, hY, hX]; apply Complex.ext <;> simp [X, Y, c, d, w] <;> ring)]
      rw [hd, hd, hd, hd]; simp
    · simp only [N, Fin.zero_eta, Fin.isValue, if_true, Fin.mk_one, one_ne_zero, if_false]
      rw [sum_four _ (s i k) (d 0 1 i k) (d 2 3 i k) (s i k) (1/2) (I/2) (I/2) 0 (fun j => by
        simp only [star_neg, star_star]; rw [hX, hY]; apply Complex.ext <;> simp [X, Y, c, s, d, w] <;> ring)]
      rw [hs, hd, hd]
      by_cases h : i = k
      · subst h; simp; ring
      · simp [h]

lemma unit_of_four {z : ℂ} (h : z ^ 4 = 1) : z * star z = 1 := by
  have hn : ‖z‖ ^ 4 = 1 := by rw [← norm_pow, h, norm_one]
  have h1 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp hn
  have : z * star z = ((Complex.normSq z : ℝ) : ℂ) := Complex.mul_conj z
  rw [this, Complex.normSq_eq_norm_sq, h1]; simp

theorem bordered (m : ℕ) (hm : 1 < m) (a b : Fin (m - 1) → ℂ)
    (h4 : ∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) (hsa : (∑ j, a j) = 0) (hsb : (∑ j, b j) = 1 + I)
    (hpaf : ∀ i k : Fin (m - 1), i ≠ k →
      (∑ j : Fin (m - 1), (a (j + i) * star (a (j + k)) + b (j + i) * star (b (j + k)))) = -2) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  classical
  have : NeZero (m - 1) := ⟨by omega⟩
  have sAdd : ∀ (f : Fin (m - 1) → ℂ) (k : Fin (m - 1)), (∑ j, f (j + k)) = ∑ j, f j :=
    fun f k => Equiv.sum_comp (Equiv.addRight k) f
  have sSub : ∀ (f : Fin (m - 1) → ℂ) (k : Fin (m - 1)), (∑ j, f (k - j)) = ∑ j, f j :=
    fun f k => Equiv.sum_comp (Equiv.subLeft k) f
  have hA1 : ∀ k, (∑ j, a (j + k)) = 0 := fun k => by rw [sAdd a k, hsa]
  have hA2 : ∀ k, (∑ j, star (a (j + k))) = 0 := fun k => by
    rw [sAdd (fun j => star (a j)) k, ← star_sum, hsa, star_zero]
  have hA3 : ∀ k, (∑ j, star (a (k - j))) = 0 := fun k => by
    rw [sSub (fun j => star (a j)) k, ← star_sum, hsa, star_zero]
  have hB1 : ∀ k, (∑ j, b (j + k)) = 1 + I := fun k => by rw [sAdd b k, hsb]
  have hB2 : ∀ k, (∑ j, star (b (j + k))) = 1 - I := fun k => by
    rw [sAdd (fun j => star (b j)) k, ← star_sum, hsb]; apply Complex.ext <;> simp
  have hB3 : ∀ k, (∑ j, b (k - j)) = 1 + I := fun k => by rw [sSub b k, hsb]
  have hB4 : ∀ k, (∑ j, star (b (k - j))) = 1 - I := fun k => by
    rw [sSub (fun j => star (b j)) k, ← star_sum, hsb]; apply Complex.ext <;> simp
  have hua : ∀ j, a j * star (a j) = 1 := fun j => unit_of_four (h4 j).1
  have hub : ∀ j, b j * star (b j) = 1 := fun j => unit_of_four (h4 j).2
  let N : Matrix (Fin 2 ⊕ (Fin 2 × Fin (m - 1))) (Fin 2 ⊕ (Fin 2 × Fin (m - 1))) ℂ
    | .inl r, .inl c => if r = c then -1 else I
    | .inl r, .inr (c, _) => if r = 0 then 1 else (if c = 0 then -1 else 1)
    | .inr (r, _), .inl c => if r = 0 then 1 else (if c = 0 then 1 else -1)
    | .inr (r, i), .inr (c, j) => if r = 0 then (if c = 0 then a (j + i) else b (j + i))
        else (if c = 0 then star (b (i - j)) else -star (a (i - j)))
  have hpaf' : ∀ i k : Fin (m - 1), i ≠ k →
      (∑ x : Fin (m - 1), (a (x + i) * (starRingEnd ℂ) (a (x + k)) +
        b (x + i) * (starRingEnd ℂ) (b (x + k)))) = -2 := hpaf
  have hua' : ∀ j, a j * (starRingEnd ℂ) (a j) = 1 := hua
  have hub' : ∀ j, b j * (starRingEnd ℂ) (b j) = 1 := hub
  have hcast : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hG00 : ∀ i k : Fin (m - 1), 1 + 1 + (∑ x, (a (x + i) * (starRingEnd ℂ) (a (x + k)) +
      b (x + i) * (starRingEnd ℂ) (b (x + k)))) = if i = k then 2 * (m : ℂ) else 0 := by
    intro i k
    by_cases h : i = k
    · subst h
      simp only [hua', hub', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        if_true, hcast]
      ring
    · rw [hpaf' i k h, if_neg h]; ring
  have hcross : ∀ (F : Fin (m - 1) → Fin (m - 1) → ℂ) (i k : Fin (m - 1)),
      (∑ x, F (x + i) (k - x)) = ∑ x, F (k - x) (x + i) := by
    intro F i k
    exact (Fintype.sum_equiv (Equiv.subLeft (k - i)) (fun x => F (k - x) (x + i))
      (fun x => F (x + i) (k - x)) (fun x => by
        simp only [Equiv.subLeft_apply]
        rw [show k - i - x + i = k - x by abel, show k - (k - i - x) = x + i by abel])).symm
  have hneg : ∀ (F : Fin (m - 1) → Fin (m - 1) → ℂ) (i k : Fin (m - 1)),
      (∑ x, F (i - x) (k - x)) = ∑ x, F (x + i) (x + k) := by
    intro F i k
    exact Fintype.sum_equiv (Equiv.neg _) (fun x => F (i - x) (k - x))
      (fun x => F (x + i) (x + k)) (fun x => by
        simp only [Equiv.neg_apply]
        rw [show -x + i = i - x by abel, show -x + k = k - x by abel])
  have sA2 : ∀ k, (∑ j, (starRingEnd ℂ) (a (j + k))) = 0 := hA2
  have sA3 : ∀ k, (∑ j, (starRingEnd ℂ) (a (k - j))) = 0 := hA3
  have sB2 : ∀ k, (∑ j, (starRingEnd ℂ) (b (j + k))) = 1 - I := hB2
  have sB4 : ∀ k, (∑ j, (starRingEnd ℂ) (b (k - j))) = 1 - I := hB4
  have hA4 : ∀ k, (∑ j, a (k - j)) = 0 := fun k => by rw [sSub a k, hsa]
  apply of_index (2 * m) (by simp; omega) N
  · have ea : ∀ x, a x ^ 4 = 1 := fun x => (h4 x).1
    have eb : ∀ x, b x ^ 4 = 1 := fun x => (h4 x).2
    have eb' : ∀ x, ((starRingEnd ℂ) (b x)) ^ 4 = 1 := fun x => by rw [← map_pow, eb, map_one]
    have ea' : ∀ x, (-(starRingEnd ℂ) (a x)) ^ 4 = 1 := fun x => by
      rw [Even.neg_pow ⟨2, rfl⟩, ← map_pow, ea, map_one]
    rintro (r | ⟨r, i⟩) (c | ⟨c, j⟩) <;> fin_cases r <;> fin_cases c <;>
      simp [N, ea, eb, eb', ea', Complex.I_pow_four] <;> norm_num
  · rintro (r | ⟨r, i⟩) (r' | ⟨r', k⟩) <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib] <;>
      fin_cases r <;> fin_cases r' <;> simp [N]
    all_goals try (rw [hcast]; ring)
    all_goals try (simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib, hA1, sA2, sA3,
        hB1, sB2, hB3, sB4, hA4]; ring)
    · have h0 := hG00 i k
      rw [Finset.sum_add_distrib] at h0
      by_cases h : i = k <;> simp only [h, eq_self_iff_true, if_true, if_false] at h0 ⊢ <;>
        linear_combination h0
    · have hc := hcross (fun u v => a u * b v) i k
      try simp only at hc
      rw [hc, sub_eq_zero]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    · have hc := hcross (fun u v => (starRingEnd ℂ) (a u) * (starRingEnd ℂ) (b v)) k i
      try simp only at hc
      rw [← hc, sub_eq_zero]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    · have e1 := hneg (fun u v => (starRingEnd ℂ) (b u) * b v) i k
      have e2 := hneg (fun u v => (starRingEnd ℂ) (a u) * a v) i k
      try simp only at e1 e2
      rw [e1, e2]
      have h0 := hG00 k i
      rw [Finset.sum_add_distrib] at h0
      have f1 : (∑ x, (starRingEnd ℂ) (b (x + i)) * b (x + k)) =
          ∑ x, b (x + k) * (starRingEnd ℂ) (b (x + i)) := Finset.sum_congr rfl (fun x _ => by ring)
      have f2 : (∑ x, (starRingEnd ℂ) (a (x + i)) * a (x + k)) =
          ∑ x, a (x + k) * (starRingEnd ℂ) (a (x + i)) := Finset.sum_congr rfl (fun x _ => by ring)
      rw [f1, f2]
      by_cases h : i = k
      · subst h
        simp only [eq_self_iff_true, if_true] at h0 ⊢
        linear_combination h0
      · simp only [h, Ne.symm h, if_false] at h0 ⊢
        linear_combination h0

end OMA.ButsonR3H2Proof

open OMA.ButsonR3H2Proof in
theorem OMA.solution :
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3.H2 := by
  intro m hm h
  rcases h with ⟨W, hW, hA, hD⟩ | ⟨a, b, h4, hsa, hsb, hpaf⟩
  · exact turyn m W hW hA hD
  · exact bordered m hm a b h4 hsa hsb hpaf
