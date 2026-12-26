import OMAStatements.S_mo_187167

open OMA.S_mo_187167

private theorem char_iff (n : ℕ) (ε c : Fin n → ℤ)
    (hs : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsDiagChar n ε c ↔ ∀ i, Odd (c i) := by
  classical
  constructor
  · intro h i
    let x : Fin n → ℤ := fun j => if i = j then 1 else 0
    have hi := h x
    have hq : diagForm n ε x = ε i := by
      simp [diagForm, x, mul_ite, Finset.sum_ite_eq']
    have hl : (∑ j : Fin n, ε j * c j * x j) = ε i * c i := by
      simp [x, mul_ite, Finset.sum_ite_eq']
    rw [hq, hl] at hi
    rw [Int.ModEq] at hi
    have hm : c i % 2 = 1 := by
      rcases hs i with he | he <;> rw [he] at hi <;> omega
    exact ⟨c i / 2, by omega⟩
  · intro h x
    unfold diagForm
    apply Int.ModEq.sum
    intro i hi
    rw [mul_assoc]
    apply Int.ModEq.mul (Int.ModEq.refl (ε i))
    have hc : c i ≡ 1 [ZMOD 2] := by
      obtain ⟨k, hk⟩ := h i
      change c i % 2 = 1 % 2
      omega
    have hx : x i ^ 2 ≡ x i [ZMOD 2] := by
      have hr : x i % 2 = 0 ∨ x i % 2 = 1 := by omega
      rw [pow_two, Int.ModEq, Int.mul_emod]
      rcases hr with hr | hr <;> rw [hr] <;> norm_num
    have hcx : c i * x i ≡ x i [ZMOD 2] := by
      simpa using hc.mul (Int.ModEq.refl (x i))
    exact hx.trans hcx.symm

theorem OMA.solution : type_of% @OMA.S_mo_187167.main := by
  refine ⟨?_, ?_, ?_, ?_, char_iff, ?_, ?_⟩
  · intro a b c
    constructor <;> simp only [gompfTheta, gompfD3] <;> push_cast <;> ring
  · refine ⟨by norm_num [gompfTheta], by norm_num [gompfTheta],
      by norm_num [gompfTheta], ?_⟩
    intro m
    unfold gompfTheta
    ring
  · intro a b c d e f
    constructor <;> simp only [gompfTheta, gompfD3] <;> push_cast <;> ring
  · norm_num [gompfD3]
  · intro n ε c hs h
    unfold diagForm
    apply Int.ModEq.sum
    intro i hi
    obtain ⟨k, hk⟩ := (char_iff n ε c hs).mp h i
    have hk2 : k * (k + 1) ≡ 0 [ZMOD 2] := by
      have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rw [Int.ModEq, Int.mul_emod, Int.add_emod]
      rcases hr with hr | hr <;> rw [hr] <;> norm_num
    have hsq : c i ^ 2 ≡ 1 [ZMOD 8] := by
      have he : c i ^ 2 = 1 + 4 * (k * (k + 1)) := by rw [hk]; ring
      have hh : k * (k + 1) % 2 = 0 := hk2
      rw [Int.ModEq, he]
      omega
    simpa using (Int.ModEq.refl (ε i)).mul hsq
  · intro a bp bm h
    have hh : a % 8 = (bp - bm) % 8 := h
    let k : ℤ := 2 * (a / 8 - (bp - bm) / 8) - bp - 1
    have he : gompfTheta a (1 + bp + bm) (bp - bm) = 4 * k + 2 := by
      unfold gompfTheta k
      omega
    constructor
    · rw [Int.ModEq, he]
      omega
    · refine ⟨k, ?_⟩
      have he' : a - 3 * (bp - bm) - 2 * (1 + bp + bm) = 4 * k + 2 := by
        unfold gompfTheta at he
        linarith
      rw [gompfD3, he']
      push_cast
      ring
