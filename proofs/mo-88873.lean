import OMAStatements.S_mo_88873

open OMA.S_mo_88873

namespace OMA.P88873

/-- the residue mod 140 of the coordinate with index i -/
def res (S : ℤ) (i : ℕ) : ℤ := ((70 - (i : ℤ)) * S) % 140

/-- the least square in the residue class -/
def low (S : ℤ) (i : ℕ) : ℤ := if res S i ≤ 70 then res S i * res S i else (140 - res S i) * (140 - res S i)

/-- true if no choice of the coordinates with index below n uses up the slack and the linear sum -/
def chk (S : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, sl, l => !(decide (sl = 0) && decide (l = 0))
  | n + 1, sl, l =>
    let r := res S n
    let m := low S n
    let go := fun b : ℤ => if b * b - m ≤ sl then chk S n (sl - (b * b - m)) (l + (n : ℤ) * b) else true
    go r && go (r - 140) && go (r + 140) && go (r - 280)

theorem low_le (S : ℤ) (i : ℕ) (b : ℤ) (h : b % 140 = res S i) : low S i ≤ b * b := by
  have h0 : 0 ≤ res S i := Int.emod_nonneg _ (by norm_num)
  have h1 : res S i < 140 := Int.emod_lt_of_pos _ (by norm_num)
  have h2 : ∃ k : ℤ, b = res S i + 140 * k := ⟨b / 140, by omega⟩
  obtain ⟨k, hk⟩ := h2
  unfold low
  generalize res S i = r at *
  subst hk
  rcases le_or_gt 0 k with h3 | h3
  · split_ifs <;> nlinarith [mul_nonneg h3 h0, mul_nonneg h3 h3]
  · have h4 : 140 - r ≤ -(r + 140 * k) := by linarith [show k ≤ -1 by omega]
    have h5 : (140 - r) * (140 - r) ≤ (r + 140 * k) * (r + 140 * k) := by nlinarith
    split_ifs with h6
    · nlinarith
    · exact h5

theorem cand (S : ℤ) (i : ℕ) (b sl : ℤ) (h : b % 140 = res S i) (hs : sl ≤ 39200) (hb : b * b - low S i ≤ sl) :
    b = res S i ∨ b = res S i - 140 ∨ b = res S i + 140 ∨ b = res S i - 280 := by
  have h0 : 0 ≤ res S i := Int.emod_nonneg _ (by norm_num)
  have h1 : res S i < 140 := Int.emod_lt_of_pos _ (by norm_num)
  have h3 : low S i ≤ 4900 := by
    unfold low
    split_ifs <;> nlinarith
  have h4 : b * b ≤ 210 * 210 := by linarith
  have h5 : b ≤ 210 := by nlinarith
  have h6 : -210 ≤ b := by nlinarith
  omega

theorem chk_sound (S : ℤ) : ∀ (n : ℕ) (sl l : ℤ), sl ≤ 39200 → chk S n sl l = true → ∀ b : Fin n → ℤ,
    (∀ i, b i % 140 = res S i) → ∑ i, (b i * b i - low S i) = sl → l + ∑ i : Fin n, ((i : ℕ) : ℤ) * b i = 0 → False := by
  intro n
  induction n with
  | zero =>
    intro sl l _ h b _ h1 h2
    simp at h1 h2
    simp [chk, ← h1, h2] at h
  | succ n ih =>
    intro sl l hs h b hb h1 h2
    rw [Fin.sum_univ_castSucc] at h1 h2
    simp only [Fin.val_castSucc, Fin.val_last] at h1 h2
    have h3 : 0 ≤ ∑ i : Fin n, (b i.castSucc * b i.castSucc - low S i) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.2 (low_le S i _ (hb i.castSucc))
    have hl := hb (Fin.last n)
    simp only [Fin.val_last] at hl
    have h4 : b (Fin.last n) * b (Fin.last n) - low S n ≤ sl := by linarith
    have h5 := low_le S n _ hl
    have h6 : chk S n (sl - (b (Fin.last n) * b (Fin.last n) - low S n)) (l + (n : ℤ) * b (Fin.last n)) = true := by
      have hc := cand S n _ sl hl hs h4
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h
      rcases hc with hc | hc | hc | hc
      · rw [← hc, if_pos h4] at e1
        exact e1
      · rw [← hc, if_pos h4] at e2
        exact e2
      · rw [← hc, if_pos h4] at e3
        exact e3
      · rw [← hc, if_pos h4] at e4
        exact e4
    exact ih _ _ (by linarith) h6 (fun i => b i.castSucc) (fun i => hb i.castSucc) (by linarith) (by linarith)

/-- the total of the least squares -/
def tot (S : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => tot S n + low S n

theorem tot_eq (S : ℤ) (n : ℕ) : ∑ i : Fin n, low S i = tot S n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, tot, ← ih]; rfl

theorem all_chk : ∀ S : Fin 140, chk ((S : ℕ) : ℤ) 25 (39200 - tot ((S : ℕ) : ℤ) 25) 0 = true := by
  decide +kernel

theorem tot_nonneg (S : ℤ) (n : ℕ) : 0 ≤ tot S n := by
  rw [← tot_eq]
  refine Finset.sum_nonneg fun i _ => ?_
  unfold low
  split_ifs <;> exact mul_self_nonneg _

theorem sq_sum : ∑ i : Fin 25, ((i : ℕ) : ℤ) * ((i : ℕ) : ℤ) = 4900 := by decide

theorem no_root (a : Fin 25 → ℤ) (S : ℤ) (hp : ∀ i, a i % 2 = S % 2) (h1 : ∑ i : Fin 25, ((i : ℕ) : ℤ) * a i = 70 * S)
    (h2 : ∑ i, a i * a i - S * S = 8) : False := by
  have hS0 : 0 ≤ S % 140 := Int.emod_nonneg _ (by norm_num)
  have hS1 : S % 140 < 140 := Int.emod_lt_of_pos _ (by norm_num)
  have hc := all_chk ⟨(S % 140).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg hS0] at hc
  refine chk_sound (S % 140) 25 _ 0 (by linarith [tot_nonneg (S % 140) 25]) hc
    (fun i => 70 * a i - ((i : ℕ) : ℤ) * S) ?_ ?_ ?_
  · intro i
    have h3 := hp i
    unfold res
    obtain ⟨q, hq⟩ : ∃ q, a i = S + 2 * q := ⟨(a i - S) / 2, by omega⟩
    have h4 : 70 * a i - ((i : ℕ) : ℤ) * S = (70 - ((i : ℕ) : ℤ)) * S + 140 * q := by rw [hq]; ring
    show (70 * a i - ((i : ℕ) : ℤ) * S) % 140 = _
    rw [h4, Int.add_mul_emod_self_left]
    exact (Int.mod_modEq S 140).symm.mul_left _
  · rw [Finset.sum_sub_distrib, tot_eq]
    have h5 : ∀ i : Fin 25, (70 * a i - ((i : ℕ) : ℤ) * S) * (70 * a i - ((i : ℕ) : ℤ) * S) =
        4900 * (a i * a i) - 140 * S * (((i : ℕ) : ℤ) * a i) + S * S * (((i : ℕ) : ℤ) * ((i : ℕ) : ℤ)) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, h1, sq_sum]
    linarith
  · have h5 : ∀ i : Fin 25, ((i : ℕ) : ℤ) * (70 * a i - ((i : ℕ) : ℤ) * S) =
        70 * (((i : ℕ) : ℤ) * a i) - S * (((i : ℕ) : ℤ) * ((i : ℕ) : ℤ)) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, sq_sum]
    ring

theorem weyl_cast (i : Fin 25) : weyl i.castSucc = ((i : ℕ) : ℚ) := by
  simp [weyl]

theorem weyl_last : weyl (Fin.last 25) = 70 := by
  unfold weyl
  exact Fin.snoc_last (α := fun _ : Fin 26 => ℚ) _ _

theorem sq_sumQ : ∑ i : Fin 25, ((i : ℕ) : ℚ) * ((i : ℕ) : ℚ) = 4900 := by
  have h := sq_sum
  exact_mod_cast h

theorem lin_sumQ : ∑ i : Fin 25, ((i : ℕ) : ℚ) = 300 := by
  have h : ∑ i : Fin 25, ((i : ℕ) : ℤ) = 300 := by decide
  exact_mod_cast h

theorem form_weyl (v : Fin 26 → ℚ) :
    form v weyl = (∑ i : Fin 25, v i.castSucc * ((i : ℕ) : ℚ)) - v (Fin.last 25) * 70 := by
  simp only [form, weyl_cast, weyl_last]

theorem weyl_in : InII weyl := by
  refine ⟨Or.inl fun i => ?_, 115, ?_⟩
  · refine Fin.lastCases ⟨70, by rw [weyl_last]; norm_num⟩ (fun i => ⟨(i : ℕ), by rw [weyl_cast]; norm_num⟩) i
  · simp only [weyl_cast, weyl_last, lin_sumQ]
    norm_num

theorem weyl_null : form weyl weyl = 0 := by
  rw [form_weyl]
  simp only [weyl_cast, weyl_last, sq_sumQ]
  norm_num

theorem complete (v : Fin 26 → ℚ) (h : form v weyl = 0) :
    form v v = ∑ i : Fin 25, (v i.castSucc - v (Fin.last 25) / 70 * ((i : ℕ) : ℚ)) ^ 2 := by
  rw [form_weyl] at h
  have h5 : ∀ i : Fin 25, (v i.castSucc - v (Fin.last 25) / 70 * ((i : ℕ) : ℚ)) ^ 2 =
      v i.castSucc * v i.castSucc - 2 * (v (Fin.last 25) / 70) * (v i.castSucc * ((i : ℕ) : ℚ)) +
        (v (Fin.last 25) / 70) ^ 2 * (((i : ℕ) : ℚ) * ((i : ℕ) : ℚ)) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sq_sumQ, sub_eq_zero.1 h, form]
  ring

theorem semidef (v : Fin 26 → ℚ) (h : form v weyl = 0) : 0 ≤ form v v := by
  rw [complete v h]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem null (v : Fin 26 → ℚ) (hv : InII v) (h : form v weyl = 0) (h0 : form v v = 0) : ∃ n : ℤ, v = (n : ℚ) • weyl := by
  rw [complete v h, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h0
  have h1 : ∀ i : Fin 25, v i.castSucc = v (Fin.last 25) / 70 * ((i : ℕ) : ℚ) := fun i =>
    sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (h0 i (Finset.mem_univ i)))
  have a0 := h1 0
  have a1 := h1 1
  simp at a0
  rcases hv.1 with h2 | h2
  · obtain ⟨n, hn⟩ := h2 (Fin.castSucc 1)
    refine ⟨n, ?_⟩
    have a2 : v (Fin.last 25) / 70 = n := by
      rw [← hn, a1]
      norm_num
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Pi.smul_apply, weyl_last, smul_eq_mul, ← a2]
      ring
    · rw [Pi.smul_apply, weyl_cast, smul_eq_mul, ← a2, h1]
  · exfalso
    obtain ⟨n, hn⟩ := h2 0
    rw [a0] at hn
    have h3 : (2 * n + 1 : ℚ) = 0 := by linarith
    have h4 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h3
    omega

theorem half_sq (n : ℤ) : ∃ m : ℤ, ((n : ℚ) + 1 / 2) * ((n : ℚ) + 1 / 2) = 2 * m + 1 / 4 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self n).two_dvd
  refine ⟨m, ?_⟩
  have h : (n : ℚ) * (n + 1) = 2 * m := by exact_mod_cast hm
  linear_combination h

theorem int_sq (n : ℤ) : ∃ m : ℤ, (n : ℚ) * n = n + 2 * m := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
  refine ⟨m, ?_⟩
  have h : (n : ℚ) * (n - 1) = 2 * m := by exact_mod_cast hm
  linear_combination h

theorem even (v : Fin 26 → ℚ) (hv : InII v) : ∃ k : ℤ, form v v = 2 * k := by
  obtain ⟨h, k, hk⟩ := hv
  rcases h with h | h
  · have h1 : ∀ i, ∃ m : ℤ, v i * v i = v i + 2 * m := fun i => by
      obtain ⟨n, hn⟩ := h i
      rw [hn]
      exact int_sq n
    choose m hm using h1
    refine ⟨k + ∑ i : Fin 25, m i.castSucc - m (Fin.last 25), ?_⟩
    rw [form, Finset.sum_congr rfl fun i _ => hm i.castSucc, hm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_sum]
    linear_combination hk
  · have h1 : ∀ i, ∃ m : ℤ, v i * v i = 2 * m + 1 / 4 := fun i => by
      obtain ⟨n, hn⟩ := h i
      rw [hn]
      exact half_sq n
    choose m hm using h1
    refine ⟨3 + ∑ i : Fin 25, m i.castSucc - m (Fin.last 25), ?_⟩
    rw [form, Finset.sum_congr rfl fun i _ => hm i.castSucc, hm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring

theorem dbl (v : Fin 26 → ℚ) (hv : InII v) : ∃ a : Fin 26 → ℤ, (∀ i j, a i % 2 = a j % 2) ∧ ∀ i, v i = a i / 2 := by
  rcases hv.1 with h | h
  · choose n hn using h
    refine ⟨fun i => 2 * n i, fun i j => ?_, fun i => ?_⟩
    · show 2 * n i % 2 = 2 * n j % 2
      omega
    · rw [hn]
      push_cast
      ring
  · choose n hn using h
    refine ⟨fun i => 2 * n i + 1, fun i j => ?_, fun i => ?_⟩
    · show (2 * n i + 1) % 2 = (2 * n j + 1) % 2
      omega
    · rw [hn]
      push_cast
      ring

theorem no_two (v : Fin 26 → ℚ) (hv : InII v) (h : form v weyl = 0) (h2 : form v v = 2) : False := by
  obtain ⟨a, hp, ha⟩ := dbl v hv
  refine no_root (fun i => a i.castSucc) (a (Fin.last 25)) (fun i => hp _ _) ?_ ?_
  · rw [form_weyl] at h
    simp only [ha] at h
    have h3 : ∑ i : Fin 25, ((i : ℕ) : ℚ) * (a i.castSucc : ℚ) = 70 * a (Fin.last 25) := by
      have h4 : ∀ i : Fin 25, ((i : ℕ) : ℚ) * (a i.castSucc : ℚ) = 2 * ((a i.castSucc : ℚ) / 2 * ((i : ℕ) : ℚ)) :=
        fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.mul_sum]
      linear_combination 2 * h
    exact_mod_cast h3
  · rw [form] at h2
    simp only [ha] at h2
    have h3 : ∑ i : Fin 25, (a i.castSucc : ℚ) * (a i.castSucc : ℚ) - a (Fin.last 25) * a (Fin.last 25) = 8 := by
      have h4 : ∀ i : Fin 25, (a i.castSucc : ℚ) * (a i.castSucc : ℚ) =
          4 * ((a i.castSucc : ℚ) / 2 * ((a i.castSucc : ℚ) / 2)) := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.mul_sum]
      linear_combination 4 * h2
    exact_mod_cast h3

theorem four (v : Fin 26 → ℚ) (hv : InII v) (h : form v weyl = 0) (hn : ∀ n : ℤ, v ≠ (n : ℚ) • weyl) :
    4 ≤ form v v := by
  obtain ⟨k, hk⟩ := even v hv
  have h0 := semidef v h
  have h1 : form v v ≠ 0 := fun h1 => by
    obtain ⟨n, hn'⟩ := null v hv h h1
    exact hn n hn'
  have h2 : form v v ≠ 2 := no_two v hv h
  rw [hk] at h0 h1 h2 ⊢
  have k0 : 0 ≤ k := by
    have : (0 : ℚ) ≤ k := by linarith
    exact_mod_cast this
  have k1 : k ≠ 0 := by
    rintro rfl
    simp at h1
  have k2 : k ≠ 1 := by
    rintro rfl
    simp at h2
  have k3 : (2 : ℤ) ≤ k := by omega
  have k4 : (2 : ℚ) ≤ k := by exact_mod_cast k3
  linarith

/-- an integer vector of norm 4 -/
def ex : Fin 26 → ℤ := fun i => if i = 1 ∨ i = 4 then 1 else if i = 2 ∨ i = 3 then -1 else 0

theorem ex_four : ∃ v, InII v ∧ form v weyl = 0 ∧ form v v = 4 := by
  refine ⟨fun i => ex i, ⟨Or.inl fun i => ⟨ex i, rfl⟩, 0, ?_⟩, ?_, ?_⟩
  · have h : ∑ i : Fin 25, ex i.castSucc - ex (Fin.last 25) = 2 * 0 := by decide
    have h' : ∑ i : Fin 25, (ex i.castSucc : ℚ) - (ex (Fin.last 25) : ℚ) = 2 * ((0 : ℤ) : ℚ) := by exact_mod_cast h
    exact h'
  · rw [form_weyl]
    have h : ∑ i : Fin 25, ex i.castSucc * ((i : ℕ) : ℤ) - ex (Fin.last 25) * 70 = 0 := by decide
    exact_mod_cast h
  · rw [form]
    have h : ∑ i : Fin 25, ex i.castSucc * ex i.castSucc - ex (Fin.last 25) * ex (Fin.last 25) = 4 := by decide
    exact_mod_cast h

theorem refl (v : Fin 26 → ℚ) (hv : InII v) (h : form v weyl = 0) (hn : ∃ n : ℤ, v - (-v) = (n : ℚ) • weyl) :
    ∃ n : ℤ, v = (n : ℚ) • weyl := by
  obtain ⟨n, hn⟩ := hn
  refine null v hv h ?_
  have h1 : ∀ i, v i = n / 2 * weyl i := fun i => by
    have h2 := congrFun hn i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h2
    linear_combination h2 / 2
  have h3 : form v v = n / 2 * form v weyl := by
    unfold form
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [h1 i.castSucc]
      ring
    · rw [h1 (Fin.last 25)]
      ring
  rw [h3, h, mul_zero]

end OMA.P88873

theorem OMA.solution : type_of% @OMA.S_mo_88873.main :=
  ⟨⟨OMA.P88873.weyl_in, OMA.P88873.weyl_null⟩, OMA.P88873.even, OMA.P88873.semidef, OMA.P88873.null, OMA.P88873.four,
    OMA.P88873.ex_four, OMA.P88873.refl⟩
