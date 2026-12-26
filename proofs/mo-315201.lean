import OMAStatements.S_mo_315201

open OMA.S_mo_315201

def H (s : Bool) (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 + x 1 + x 2 + x 3, x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3,
    (if s then -1 else 1) * (x 0 - x 1 - x 2 + x 3)]

lemma par (x : Fin 4 → ℤ) : (∑ i, x i) % 2 = (∑ i, x i ^ 2) % 2 := by
  have h : ∀ a : ℤ, a ^ 2 % 2 = a % 2 := by
    intro a
    rcases Int.even_or_odd a with h | h
    · rw [Int.even_iff.1 h, Int.even_iff.1 (h.pow_of_ne_zero two_ne_zero)]
    · rw [Int.odd_iff.1 h, Int.odd_iff.1 h.pow]
  simp only [Fin.sum_univ_four]
  have h0 := h (x 0)
  have h1 := h (x 1)
  have h2 := h (x 2)
  have h3 := h (x 3)
  omega

lemma bound (x : Fin 4 → ℤ) (N : ℤ) (h : ∑ i, x i ^ 2 = N) :
    x ∈ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-N) N) := by
  intro i _
  have h1 : x i ^ 2 ≤ N := h ▸ Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : x i ≤ x i ^ 2 := Int.le_self_sq _
  have h3 : -x i ≤ x i ^ 2 := by simpa using Int.le_self_sq (-x i)
  exact ⟨by omega, by omega⟩

lemma finV (n : ℕ) : (V n).Finite :=
  (Set.Finite.pi (fun _ => Set.finite_Icc _ _)).subset (fun x hx => bound x n hx)

lemma finW (n : ℕ) : (W n).Finite :=
  (Set.Finite.pi (fun _ => Set.finite_Icc _ _)).subset (fun x hx => bound x (4 * n) hx.2)

lemma Wodd (n : ℕ) (y : Fin 4 → ℤ) (hy : y ∈ W n) : Odd n := by
  obtain ⟨h1, h2⟩ := hy
  have e : ∀ i, (y i ^ 2) % 8 = 1 := fun i => Int.sq_mod_four_eq_one_of_odd (h1 i) |> fun _ => by
    exact Int.emod_emod_of_dvd _ (dvd_refl 8) ▸ (Int.eight_dvd_sq_sub_one_of_odd (h1 i) |> fun h => by omega)
  simp only [Fin.sum_univ_four] at h2
  have := e 0
  have := e 1
  have := e 2
  have := e 3
  rw [Nat.odd_iff]
  omega

lemma key (n : ℕ) (hn : Odd n) : (W n).ncard = 2 * (V n).ncard := by
  have hn' : (n : ℤ) % 2 = 1 := by
    have := Nat.odd_iff.1 hn
    omega
  have hodd : ∀ x ∈ V n, (x 0 + x 1 + x 2 + x 3) % 2 = 1 := by
    intro x hx
    have := par x
    rw [show (∑ i, x i ^ 2) = (n : ℤ) from hx, hn'] at this
    simpa [Fin.sum_univ_four] using this
  have himg : W n = H false '' V n ∪ H true '' V n := by
    apply Set.Subset.antisymm
    · rintro y ⟨h1, h2⟩
      have o0 := Int.odd_iff.1 (h1 0)
      have o1 := Int.odd_iff.1 (h1 1)
      have o2 := Int.odd_iff.1 (h1 2)
      have o3 := Int.odd_iff.1 (h1 3)
      simp only [Fin.sum_univ_four] at h2
      have main : ∀ (s : Bool) (t : ℤ), t = (if s then -1 else 1) * y 3 →
          (y 0 + y 1 + y 2 + t) % 4 = 0 → y ∈ H s '' V n := by
        intro s t ht h4
        have ot : t % 2 = 1 := by
          rw [ht]
          cases s <;> simp <;> omega
        have ht2 : t ^ 2 = y 3 ^ 2 := by
          rw [ht]
          cases s <;> simp
        obtain ⟨a, ha⟩ : ∃ a, y 0 + y 1 + y 2 + t = 4 * a := ⟨(y 0 + y 1 + y 2 + t) / 4, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, y 0 + y 1 - y 2 - t = 4 * b := ⟨(y 0 + y 1 - y 2 - t) / 4, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, y 0 - y 1 + y 2 - t = 4 * c := ⟨(y 0 - y 1 + y 2 - t) / 4, by omega⟩
        obtain ⟨e, he⟩ : ∃ e, y 0 - y 1 - y 2 + t = 4 * e := ⟨(y 0 - y 1 - y 2 + t) / 4, by omega⟩
        refine ⟨![a, b, c, e], ?_, ?_⟩
        · show ∑ i, (![a, b, c, e]) i ^ 2 = (n : ℤ)
          simp only [Fin.sum_univ_four, Matrix.cons_val]
          have key : (4 * a) ^ 2 + (4 * b) ^ 2 + (4 * c) ^ 2 + (4 * e) ^ 2
              = 4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + t ^ 2) := by
            rw [← ha, ← hb, ← hc, ← he]
            ring
          rw [ht2, h2] at key
          linarith
        · funext i
          fin_cases i <;> simp [H]
          · omega
          · omega
          · omega
          · cases s <;> simp at ht ⊢ <;> omega
      rcases (show (y 0 + y 1 + y 2 + y 3) % 4 = 0 ∨ (y 0 + y 1 + y 2 + -y 3) % 4 = 0 by omega)
        with h | h
      · exact Or.inl (main false (y 3) (by simp) h)
      · exact Or.inr (main true (-y 3) (by simp) h)
    · rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      all_goals
        have ho := hodd x hx
        have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (n : ℤ) := by
          simpa [V, Fin.sum_univ_four] using hx
        refine ⟨fun i => ?_, ?_⟩
        · rw [Int.odd_iff]
          fin_cases i <;> simp [H] <;> omega
        · simp only [Fin.sum_univ_four, H, Matrix.cons_val, ← hx']
          simp
          ring
  have inj : ∀ s, Function.Injective (H s) := by
    intro s x x' h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    cases s <;> simp [H] at h0 h1 h2 h3 <;>
      (funext i; fin_cases i <;> simp <;> omega)
  have dis : Disjoint (H false '' V n) (H true '' V n) := by
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [H] at h0 h1 h2 h3
    have := hodd x hx
    have := hodd x' hx'
    omega
  rw [himg, Set.ncard_union_eq dis ((finV n).image _) ((finV n).image _),
    Set.ncard_image_of_injective _ (inj false), Set.ncard_image_of_injective _ (inj true), two_mul]

theorem OMA.solution : type_of% @OMA.S_mo_315201.main := by
  have empty : ∀ n : ℕ, Even n → W n = ∅ := by
    intro n hn
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    exact Nat.not_odd_iff_even.2 hn (Wodd n y hy)
  refine ⟨fun n => ⟨finV n, finW n⟩, key, empty, fun n => ?_⟩
  have sgn : ∀ x ∈ V n, (-1 : ℤ) ^ (∑ i, x i).natAbs = (-1) ^ n := by
    intro x hx
    have h := par x
    rw [show (∑ i, x i ^ 2) = (n : ℤ) from hx] at h
    have h' : (∑ i, x i).natAbs % 2 = n % 2 := by omega
    rw [neg_one_pow_eq_pow_mod_two, h', ← neg_one_pow_eq_pow_mod_two]
  rw [finsum_mem_congr rfl sgn, finsum_mem_eq_finite_toFinset_sum _ (finV n), Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ (finV n), nsmul_eq_mul]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, empty n h]
    simp
  · rw [h.neg_one_pow, key n h]
    push_cast
    ring
