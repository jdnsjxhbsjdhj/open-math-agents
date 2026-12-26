import OMAStatements.S_mo_292600

/-!
# Proof for mo-292600
-/

open OMA.S_mo_292600 Module

private lemma exact_seq_alt_sum_zero {K : Type} [Field K] (m : ℕ)
    (V : Fin (m + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (f : ∀ i : Fin m, V i.castSucc →ₗ[K] V i.succ)
    (h0 : m = 0 → finrank K (V 0) = 0)
    (hinj : ∀ (hm : 0 < m), Function.Injective (f ⟨0, hm⟩))
    (hsurj : ∀ (hm : 0 < m), Function.Surjective (f ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩))
    (hex : ∀ i : ℕ, (hi : i + 1 < m) →
      LinearMap.range (f ⟨i, Nat.lt_of_succ_lt hi⟩) = LinearMap.ker (f ⟨i + 1, hi⟩)) :
    (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) * (finrank K (V i) : ℤ)) = 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [h0 rfl]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    -- For each i : Fin m, let r i = finrank (range (f i))
    let r : Fin m → ℤ := fun i => (finrank K (LinearMap.range (f i)) : ℤ)
    -- Rank-nullity on V (i.castSucc):
    -- dim V_i = dim ker(f_i) + dim range(f_i)
    have hrn : ∀ i : Fin m,
        (finrank K (V i.castSucc) : ℤ) =
          (finrank K (LinearMap.ker (f i)) : ℤ) + r i := by
      intro i
      have h := LinearMap.finrank_range_add_finrank_ker (f i)
      dsimp only [r]
      omega
    -- Express dim V_i in terms of r:
    have hV_first : (finrank K (V 0) : ℤ) = r ⟨0, hm⟩ := by
      have h := hrn ⟨0, hm⟩
      have hker : finrank K (LinearMap.ker (f ⟨0, hm⟩)) = 0 := by
        rw [LinearMap.ker_eq_bot.mpr (hinj hm), finrank_bot]
      rw [hker] at h
      simp only [Nat.cast_zero, zero_add] at h
      have haux : ∀ j : Fin (m + 1), j = (⟨0, hm⟩ : Fin m).castSucc →
          (finrank K (V j) : ℤ) = r ⟨0, hm⟩ := by
        intro j hj
        subst hj
        exact h
      exact haux 0 (by ext; simp)
    have hV_last : (finrank K (V (Fin.last m)) : ℤ) = r ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
      have hrange : LinearMap.range (f ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) = ⊤ :=
        LinearMap.range_eq_top.mpr (hsurj hm)
      have hlast_eq : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ = Fin.last m := by
        ext; simp; omega
      rw [← hlast_eq]
      change (finrank K (V (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ) : ℤ) =
        (finrank K (LinearMap.range (f ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)) : ℤ)
      rw [hrange, finrank_top]
    have hV_mid : ∀ i : ℕ, (hi : i + 1 < m) →
        (finrank K (V ⟨i + 1, by omega⟩) : ℤ) =
          r ⟨i, Nat.lt_of_succ_lt hi⟩ + r ⟨i + 1, hi⟩ := by
      intro i hi
      have h := hrn ⟨i + 1, hi⟩
      have heq := hex i hi
      have hfin : finrank K (LinearMap.ker (f ⟨i + 1, hi⟩)) =
          finrank K (LinearMap.range (f ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
        exact (LinearEquiv.ofEq _ _ heq.symm).finrank_eq
      change (finrank K (V ⟨i + 1, by omega⟩) : ℤ) =
        (finrank K (LinearMap.ker (f ⟨i + 1, hi⟩)) : ℤ) + r ⟨i + 1, hi⟩ at h
      rw [hfin] at h
      exact h
    -- Now telescope the sum using r_ext : Fin (m + 2) → ℤ with r_ext 0 = 0, r_ext (m+1) = 0
    let re : ℕ → ℤ := fun k =>
      if hk : 1 ≤ k ∧ k ≤ m then r ⟨k - 1, by omega⟩ else 0
    have hV_all : ∀ i : Fin (m + 1),
        (finrank K (V i) : ℤ) = re i.val + re (i.val + 1) := by
      intro i
      by_cases hi0 : i.val = 0
      · have hieq : i = 0 := Fin.ext hi0
        rw [hieq, hV_first]
        simp [re, show 1 ≤ m by omega]
      · by_cases hilast : i.val = m
        · have hieq : i = Fin.last m := Fin.ext hilast
          rw [hieq, hV_last]
          have h1 : re m = r ⟨m - 1, by omega⟩ := by
            simp [re, show 1 ≤ m by omega]
          have h2 : re (m + 1) = 0 := by
            simp [re]
          simp [h1, h2]
        · have hlt : i.val < m := by omega
          have hge : 1 ≤ i.val := by omega
          have hmid := hV_mid (i.val - 1) (by omega)
          have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := by
            ext; dsimp; omega
          rw [hidx] at hmid
          have h1 : re i.val = r ⟨i.val - 1, by omega⟩ := by
            simp [re, hge, Nat.le_of_lt hlt]
          have h2 : re (i.val + 1) = r ⟨i.val, hlt⟩ := by
            have : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m := by omega
            simp [re, this]
          have hidx2 : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = ⟨i.val, hlt⟩ := by
            ext; dsimp; omega
          rw [hidx2] at hmid
          rw [h1, h2, hmid]
    calc (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) * (finrank K (V i) : ℤ))
        = ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) * (re i.val + re (i.val + 1)) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hV_all i]
      _ = ∑ i ∈ Finset.range (m + 1), ((-1 : ℤ) ^ i * re i - (-1 : ℤ) ^ (i + 1) * re (i + 1)) := by
            rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i * (re i + re (i + 1)))]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = (-1 : ℤ) ^ 0 * re 0 - (-1 : ℤ) ^ (m + 1) * re (m + 1) := by
            exact Finset.sum_range_sub' (fun i => (-1 : ℤ) ^ i * re i) (m + 1)
      _ = 0 := by
            have hre0 : re 0 = 0 := by simp [re]
            have hrem : re (m + 1) = 0 := by simp [re]
            simp [hre0, hrem]

theorem OMA.solution : type_of% @OMA.S_mo_292600.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ m V _ _ _ f h0 hinj hsurj hex
    exact exact_seq_alt_sum_zero m V f h0 hinj hsurj hex
  · intro K _ n a b c hbc
    have hsum :
        (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ)) =
          (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ)) +
          (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbc i]
      push_cast
      ring
    rw [hsum]
    omega
  · intro r hr
    constructor
    · simp [Fin.sum_univ_two]
      ring
    · simp only [Module.finrank_fin_fun]
      omega
