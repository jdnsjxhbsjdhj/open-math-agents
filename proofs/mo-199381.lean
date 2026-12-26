import OMAStatements.S_mo_199381

open OMA.S_mo_199381

theorem OMA.solution : type_of% @OMA.S_mo_199381.main := by
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  let S : Set (FreeGroup (Fin 2)) := {x, x⁻¹, x ^ 2, x⁻¹ ^ 2, y, y⁻¹}
  let IsLen : FreeGroup (Fin 2) → ℕ → Prop := fun g L =>
    (∃ l : List (FreeGroup (Fin 2)), (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = L) ∧
    ∀ l : List (FreeGroup (Fin 2)), (∀ s ∈ l, s ∈ S) → l.prod = g → L ≤ l.length
  change (∀ k : ℕ, 1 ≤ k → IsLen (x ^ (2 * k)) k ∧ IsLen (x⁻¹ * x ^ (2 * k)) k) ∧
    (∀ n m : ℕ, IsLen (x ^ (2 * n + 1) * y ^ m) (n + 1 + m) ∧
      IsLen (x⁻¹ * (x ^ (2 * n + 1) * y ^ m)) (n + m))
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then 1 else 2))
  have hx : (f x).toAdd = 1 := by simp [f, x]
  have hy : (f y).toAdd = 2 := by simp [f, y]
  have hs : ∀ s ∈ S, (f s).toAdd ≤ 2 := by
    intro s h
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h | h <;>
      rw [h] <;>
      norm_num [map_pow, map_inv, toAdd_pow, toAdd_inv, hx, hy]
  have hl : ∀ l : List (FreeGroup (Fin 2)), (∀ s ∈ l, s ∈ S) →
      (f l.prod).toAdd ≤ 2 * (l.length : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have ha := hs a (h a (by simp))
      have ht := ih (fun s hsl => h s (by simp [hsl]))
      simp only [List.prod_cons, map_mul, toAdd_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  have even : ∀ n m : ℕ, IsLen (x ^ (2 * n) * y ^ m) (n + m) := by
    intro n m
    constructor
    · refine ⟨List.replicate n (x ^ 2) ++ List.replicate m y, ?_, ?_, ?_⟩
      · intro s h
        simp only [List.mem_append, List.mem_replicate] at h
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [S]
      · simp [List.prod_append, List.prod_replicate, pow_mul]
      · simp
    · intro l h hp
      have hb := hl l h
      rw [hp] at hb
      simp [map_mul, map_pow, toAdd_mul, toAdd_pow,
        hx, hy, nsmul_eq_mul] at hb
      omega
  have odd : ∀ n m : ℕ, IsLen (x ^ (2 * n + 1) * y ^ m) (n + 1 + m) := by
    intro n m
    constructor
    · refine ⟨(List.replicate n (x ^ 2) ++ [x]) ++ List.replicate m y, ?_, ?_, ?_⟩
      · intro s h
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at h
        rcases h with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> simp [S]
      · simp [List.prod_append, List.prod_replicate, pow_add, pow_mul, mul_assoc]
      · simp <;> omega
    · intro l h hp
      have hb := hl l h
      rw [hp] at hb
      simp [map_mul, map_pow, toAdd_mul, toAdd_pow,
        hx, hy, nsmul_eq_mul] at hb
      omega
  have hc (t : ℕ) : x⁻¹ * x ^ (t + 1) = x ^ t := by
    rw [pow_succ', inv_mul_cancel_left]
  constructor
  · intro k hk
    constructor
    · simpa using even k 0
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have he : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [show n.succ = n + 1 by rfl, he, hc]
      simpa using odd n 0
  · intro n m
    refine ⟨odd n m, ?_⟩
    rw [← mul_assoc, hc]
    exact even n m
