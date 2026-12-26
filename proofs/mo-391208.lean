import OMAStatements.S_mo_391208

section

open OMA.S_mo_391208

private theorem exactAge (n r : ℕ) (a : Fin n → ℕ) (h : isSL r a) (k : ℕ) :
    r ∣ weightSum r a k ∧ r * age r a k = weightSum r a k := by
  refine ⟨?_, Nat.mul_div_cancel' ?_⟩ <;>
    simpa [Nat.dvd_iff_mod_eq_zero, weightSum, nWeight, ← Finset.sum_nat_mod, ← Finset.mul_sum]
      using dvd_mul_of_dvd_right h k

private theorem residuePair {r x y : ℕ} (hr : 0 < r) (h : (x + y) % r = 0) :
    x % r + y % r = r * if x % r ≠ 0 then 1 else 0 := by
  have := Nat.add_mod_add_ite x y r
  have := Nat.mod_lt y hr
  split_ifs at * <;> omega

private theorem agePair (n r : ℕ) (a : Fin n → ℕ) (hr : 0 < r) (ha : isSL r a)
    (k : ℕ) (_ : 0 < k) (hk : k < r) :
    age r a k + age r a (r - k) =
      (Finset.univ.filter fun i : Fin n => nWeight r a k i ≠ 0).card := by
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [Finset.card_filter, Finset.mul_sum]
  simp only [Nat.mul_add, fun k => (exactAge n r a ha k).2, weightSum, nWeight,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => residuePair hr
    (by rw [← Nat.add_mul, Nat.add_sub_of_le hk.le, Nat.mul_mod_right])

private theorem ageIff {n r : ℕ} {a : Fin n → ℕ} (k : ℕ) (hr : 0 < r) (ha : isSL r a) :
    (weightSum r a k ≠ 0 → weightSum r a k < 2 * r → weightSum r a k = r) ∧
      (age r a k = 1 ↔ weightSum r a k = r) := by
  have := (Nat.eq_of_dvd_of_lt_two_mul · (exactAge n r a ha k).1)
  rw [age, Nat.div_eq_iff hr]
  omega

private theorem countRange {r m : ℕ} (hm : m < r) (p : Fin r → Prop) [DecidablePred p]
    (hp : ∀ k : Fin r, k.val ≠ 0 → (p k ↔ k.val ≤ m)) :
    (Finset.univ.filter fun k : Fin r => k.val ≠ 0 ∧ p k).card = m := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [Fin.card_filter_univ_succ]
  simp [hp, Fin.card_filter_val_lt]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_391208.main := by
  refine ⟨exactAge, agePair, fun n => by simp [isSL, isTerminal, age, weightSum, nWeight] <;> omega,
    fun r hr => ?_, fun r hr => ?_, fun n r a hr ha hc k hk hlt => by
      simp [agePair n r a hr ha k hk hlt, nWeight, fun i => mt (fun h =>
        (hc i).symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)) (Nat.not_dvd_of_pos_of_lt hk hlt)]⟩
  · have hs : isSL r ![1, r - 1] := by simp [isSL, show 1 + (r - 1) = r by omega]
    have ha (k : Fin r) (hk : k.val ≠ 0) : age r ![1, r - 1] k = 1 := by
      have h := ageIff k (by omega) hs
      have := Nat.mod_lt (k * (r - 1)) (by omega : 0 < r)
      simp [weightSum, nWeight, Nat.mod_eq_of_lt k.isLt] at h
      omega
    exact ⟨hs, ha, countRange (by omega) _ fun k hk => iff_of_true (ha k hk) (by omega)⟩
  · have hs : isSL r ![1, 1, r - 2] := by
      simp [isSL, Fin.sum_univ_succ, show 1 + (1 + (r - 2)) = r by omega]
    refine ⟨hs, countRange (by omega) _ fun k hk => ?_, by rintro rfl; unfold isTerminal; decide⟩
    have h := ageIff k (by omega) hs
    have := Nat.mod_lt (k * (r - 2)) (by omega : 0 < r)
    simp [weightSum, nWeight, Fin.sum_univ_succ, Nat.mod_eq_of_lt k.isLt] at h
    omega

end
