import OMAStatements.S_mo_463772

open OMA.S_mo_463772

namespace OMA.P463772

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (D : DoubleCover A B)

theorem ker_two (x : A) (h : D.res x = 0) : 2 • x = 0 := by
  rw [← D.cor_res, h, map_zero]

theorem inv_two (y : B) (h : D.σ y = y) : ∃ x, D.res x = 2 • y :=
  ⟨D.cor y, by rw [D.res_cor, h, two_nsmul]⟩

/-- For `n = 2m+1`, `(m+1) • 2 • a = a` on `n`-torsion. -/
theorem half {G : Type} [AddCommGroup G] (m : ℕ) (a : G) (h : (2 * m + 1) • a = 0) :
    (m + 1) • (2 • a) = a := by
  rw [smul_smul, show (m + 1) * 2 = (2 * m + 1) + 1 by ring, add_nsmul, h, zero_add, one_nsmul]

theorem odd_part (n : ℕ) (hn : Odd n) :
    (∀ x, n • x = 0 → D.res x = 0 → x = 0) ∧
    (∀ y, n • y = 0 → D.σ y = y → ∃ x, n • x = 0 ∧ D.res x = y) ∧
    (∀ y, n • y = 0 → ∃ x z, n • x = 0 ∧ n • z = 0 ∧ D.σ z = -z ∧ y = D.res x + z) ∧
    (∀ x z x' z', n • x = 0 → n • x' = 0 → D.σ z = -z → D.σ z' = -z' →
      D.res x + z = D.res x' + z' → x = x' ∧ z = z') := by
  obtain ⟨m, rfl⟩ := hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h0
    rw [← half m x hx, ker_two D x h0, nsmul_zero]
  · intro y hy hs
    refine ⟨(m + 1) • D.cor y, ?_, ?_⟩
    · rw [smul_comm, ← map_nsmul, hy, map_zero, nsmul_zero]
    · rw [map_nsmul, D.res_cor, hs, ← two_nsmul, half m y hy]
  · intro y hy
    refine ⟨(m + 1) • D.cor y, (m + 1) • (y - D.σ y), ?_, ?_, ?_, ?_⟩
    · rw [smul_comm, ← map_nsmul, hy, map_zero, nsmul_zero]
    · rw [smul_comm, nsmul_sub, hy, ← map_nsmul, hy, map_zero, sub_zero, nsmul_zero]
    · rw [map_nsmul, map_sub, D.σ_σ, ← neg_sub, smul_neg]
    · rw [map_nsmul, D.res_cor, ← nsmul_add]
      have : y + D.σ y + (y - D.σ y) = 2 • y := by rw [two_nsmul]; abel
      rw [this, half m y hy]
  · intro x z x' z' hx hx' hz hz' he
    -- apply σ and compare
    have hs := congrArg D.σ he
    rw [map_add, map_add, D.σ_res, D.σ_res, hz, hz'] at hs
    have h2 : 2 • D.res x = 2 • D.res x' := by
      rw [two_nsmul, two_nsmul]
      calc D.res x + D.res x = (D.res x + z) + (D.res x + -z) := by abel
        _ = (D.res x' + z') + (D.res x' + -z') := by rw [he, hs]
        _ = D.res x' + D.res x' := by abel
    have hxx : D.res (x - x') = 0 := by
      have : 2 • D.res (x - x') = 0 := by rw [map_sub, nsmul_sub, h2, sub_self]
      have hn : (2 * m + 1) • D.res (x - x') = 0 := by
        rw [← map_nsmul, nsmul_sub, hx, hx', sub_self, map_zero]
      rw [← half m _ hn, this, nsmul_zero]
    have hd : (2 * m + 1) • (x - x') = 0 := by rw [nsmul_sub, hx, hx', sub_self]
    have hx0 : x - x' = 0 := by
      rw [← half m _ hd, ker_two D _ hxx, nsmul_zero]
    have hxe : x = x' := sub_eq_zero.mp hx0
    refine ⟨hxe, ?_⟩
    rw [hxe] at he
    exact add_left_cancel he

/-- The data for `Spec C → Spec R`. -/
def realCover : DoubleCover (ZMod 2) PUnit where
  res := 0
  cor := 0
  σ := AddMonoidHom.id _
  σ_σ := fun _ => rfl
  σ_res := fun _ => rfl
  cor_res := fun x => by
    show (0 : ZMod 2) = 2 • x
    rw [two_nsmul]
    fin_cases x <;> decide
  res_cor := fun _ => rfl

end OMA.P463772

open OMA.P463772 in
theorem OMA.solution : type_of% @OMA.S_mo_463772.main := by
  refine ⟨fun A B _ _ D => ⟨ker_two D, inv_two D, odd_part D⟩, realCover, 1, by decide, rfl⟩
