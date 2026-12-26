import OMAReductions.R_oeis_a397445_R1_H1_R1

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2833da5d70141cffbd22a21785cca59d7592a5cc/reductions/oeis-a397445.R2.lean
-- Credit: @ordinarybob (signedAssignments, signExpansion and restrictMask)

/-!
Order 4m. The parent supplies paired blocks with every selected column
repeated twice. Apply the sign formula to each block separately, so the
column sums are squared. Opposite masks agree, and complementary column
sets contribute the same product. Fix one bit and one column to remove
both duplications. The resulting expression uses only 2m rows and 2m
columns, and gives the exact value at order 12.
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H1_R2

open Finset Matrix Equiv Function OMA.S_oeis_a397445

def H1 : Prop :=
  ∀ (m : ℕ) (hm : 3 < m), m % 4 = 1 →
  let first : Fin (2*m) := ⟨0, by omega⟩
  let sign (b : Bool) : ℤ := if b then -1 else 1
  let W (i j : Fin (2*m)) := krawtchouk (4*m) ⟨2*i.val, by omega⟩ (j.castLE (by omega))
  let A (S : Finset (Fin (2*m))) := ∑ b : Fin (2*m) → Bool,
    if b first then (0 : ℤ) else
      (∏ i, sign (b i)) * ∏ j ∈ S, (∑ i, sign (b i) * W i j)^2
  (∑ S : Finset (Fin (2*m)) with S.card = m ∧ first ∈ S, A S * A Sᶜ) ≠ 0

def H2 : Prop :=
  ∀ (m : ℕ) (hm : 3 < m), m % 4 = 3 →
  let first : Fin (2*m) := ⟨0, by omega⟩
  let sign (b : Bool) : ℤ := if b then -1 else 1
  let W (i j : Fin (2*m)) := krawtchouk (4*m) ⟨2*i.val, by omega⟩ (j.castLE (by omega))
  let A (S : Finset (Fin (2*m))) := ∑ b : Fin (2*m) → Bool,
    if b first then (0 : ℤ) else
      (∏ i, sign (b i)) * ∏ j ∈ S, (∑ i, sign (b i) * W i j)^2
  (∑ S : Finset (Fin (2*m)) with S.card = m ∧ first ∈ S, A S * A Sᶜ) ≠ 0

theorem signedAssignments {size : ℕ} (sign : Bool → ℤ) (square : ∀ bit, sign bit * sign bit = 1)
    (anti : ∀ bit, sign (!bit) = -sign bit) (assignment : Fin size → Fin size) :
    (∑ mask : Fin size → Bool, (∏ row, sign (mask row)) * ∏ col, sign (mask (assignment col))) =
      if Bijective assignment then (2 : ℤ) ^ size else 0 := by
  classical
  by_cases bij : Bijective assignment
  · rw [if_pos bij]
    have one (mask : Fin size → Bool) :
        (∏ row, sign (mask row)) * ∏ col, sign (mask (assignment col)) = 1 := by
      have reordered : (∏ col, sign (mask (assignment col))) = ∏ row, sign (mask row) :=
        (Equiv.ofBijective assignment bij).prod_comp (fun row => sign (mask row))
      rw [reordered, ← prod_mul_distrib]
      simp [square]
    simp [one]
  · rw [if_neg bij]
    have missed : ¬ Surjective assignment := fun onto =>
      bij ((Fintype.bijective_iff_surjective_and_card assignment).2 ⟨onto, rfl⟩)
    obtain ⟨missing, absent⟩ : ∃ missing, ∀ col, assignment col ≠ missing := by
      simpa [Surjective] using missed
    let flip : (Fin size → Bool) ≃ (Fin size → Bool) :=
      Equiv.piCongrRight (fun row => if row = missing then Equiv.boolNot else Equiv.refl Bool)
    have flips (mask : Fin size → Bool) : (∏ row, sign (flip mask row)) = -(∏ row, sign (mask row)) := by
      calc
        _ = ∏ row, (if row = missing then (-1 : ℤ) else 1) * sign (mask row) := by
          apply prod_congr rfl
          intro row _
          by_cases equal : row = missing <;> simp [flip, equal, anti]
        _ = _ := by rw [prod_mul_distrib]; simp
    have untouched (mask : Fin size → Bool) (col : Fin size) :
        flip mask (assignment col) = mask (assignment col) := by simp [flip, absent]
    have cancel := flip.sum_comp (fun mask => (∏ row, sign (mask row)) * ∏ col, sign (mask (assignment col)))
    simp only [flips, untouched, neg_mul, sum_neg_distrib] at cancel
    omega

theorem signExpansion {size : ℕ} (matrix : Matrix (Fin size) (Fin size) ℤ)
    (sign : Bool → ℤ) (square : ∀ bit, sign bit * sign bit = 1) (anti : ∀ bit, sign (!bit) = - sign bit) :
    (∑ mask : Fin size → Bool, (∏ row, sign (mask row)) * ∏ col, ∑ row, sign (mask row) * matrix row col) =
      (2 : ℤ) ^ size * matrix.permanent := by
  classical
  let term (assignment : Fin size → Fin size) := ∏ col, matrix (assignment col) col
  simp_rw [Fintype.prod_sum, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ assignment : Fin size → Fin size,
        (∑ mask : Fin size → Bool, (∏ row, sign (mask row)) * ∏ col, sign (mask (assignment col))) * term assignment := by
      apply sum_congr rfl
      intro assignment _
      rw [sum_mul]
      apply sum_congr rfl
      intro mask _
      dsimp [term]
      ring
    _ = (2 : ℤ) ^ size * ∑ assignment : {f : Fin size → Fin size // Bijective f}, term assignment := by
      simp_rw [signedAssignments sign square anti]
      have restricted := Finset.sum_subtype (F := inferInstance) (p := fun assignment : Fin size → Fin size => Bijective assignment)
        (univ.filter (fun assignment : Fin size → Fin size => Bijective assignment))
        (fun assignment => by simp only [mem_filter, mem_univ, true_and]) (fun assignment => (2 : ℤ) ^ size * term assignment)
      rw [Finset.mul_sum, ← restricted]
      simp [Finset.sum_filter, ite_mul]
    _ = _ := by
      congr 1
      exact Equiv.bijectiveEquiv.sum_comp (fun perm : Equiv.Perm (Fin size) => ∏ col, matrix (perm col) col)

theorem restrictMask {index : Type*} [Fintype index] (value : index → ℤ) (slot : index → Bool)
    (flip : index ≃ index) (invariant : ∀ mask, value (flip mask) = value mask)
    (flipped : ∀ mask, slot (flip mask) = !(slot mask)) :
    (∑ mask, value mask) = 2 * ∑ mask, if slot mask then 0 else value mask := by
  have balance : (∑ mask, if slot mask then value mask else 0) =
      ∑ mask, if slot mask then 0 else value mask := by
    calc
      _ = ∑ mask, if slot (flip mask) then 0 else value (flip mask) := by
        apply sum_congr rfl
        intro mask _
        rw [invariant, flipped]; cases slot mask <;> rfl
      _ = _ := flip.sum_comp (fun mask => if slot mask then 0 else value mask)
  calc
    _ = (∑ mask, if slot mask then value mask else 0) + ∑ mask, if slot mask then 0 else value mask := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro mask _
      cases slot mask <;> simp
    _ = _ := by rw [balance, two_mul]


theorem doubled_block {d : ℕ} (W : Fin d → Fin d → ℤ) (first : Fin d)
    (S : Finset (Fin d)) (e : {j // j ∈ S} × Fin 2 ≃ Fin d) :
    let sign (b : Bool) : ℤ := if b then -1 else 1
    2 * (∑ b : Fin d → Bool, if b first then (0 : ℤ) else
      (∏ i, sign (b i)) * ∏ j ∈ S, (∑ i, sign (b i) * W i j)^2) =
      2^d * (Matrix.of fun (i j : Fin d) => W i (e.symm j).1.val).permanent := by
  intro sign
  let M := Matrix.of fun (i j : Fin d) => W i (e.symm j).1.val
  let V (b : Fin d → Bool) := (∏ i, sign (b i)) * ∏ j, ∑ i, sign (b i) * M i j
  let flip : (Fin d → Bool) ≃ (Fin d → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have fs (b : Fin d → Bool) (i : Fin d) : sign (flip b i) = -sign (b i) := by
    change sign (!(b i)) = _
    cases b i <;> rfl
  have inv (b : Fin d → Bool) : V (flip b) = V b := by
    unfold V
    simp only [fs, neg_mul, sum_neg_distrib, prod_neg, card_univ, Fintype.card_fin]
    rw [mul_mul_mul_comm, ← mul_pow]
    simp
  have sq : ∀ bit, sign bit * sign bit = 1 := by rintro (_|_) <;> decide
  have anti : ∀ bit, sign (!bit) = - sign bit := by rintro (_|_) <;> decide
  have h : (∑ b, V b) = (2 : ℤ)^d * M.permanent := signExpansion M sign sq anti
  rw [← h, restrictMask V (fun b => b first) flip inv (fun _ => rfl)]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  unfold V
  rw [← e.prod_comp (fun j => ∑ i, sign (b i) * M i j), Fintype.prod_prod_type]
  simp only [M, Matrix.of_apply, Equiv.symm_apply_apply, prod_const, card_univ, Fintype.card_fin]
  rw [← Finset.prod_attach S (fun j => (∑ i, sign (b i) * W i j)^2)]
  rfl

/-- Retain exactly one term of each complementary pair. -/
theorem half_sum (m : ℕ) (first : Fin (2*m)) (A : Finset (Fin (2*m)) → ℤ) :
    (∑ S : Finset (Fin (2*m)) with S.card = m, A S * A Sᶜ) =
    2 * (∑ S : Finset (Fin (2*m)) with S.card = m ∧ first ∈ S, A S * A Sᶜ) := by
  let U := univ.filter (fun S : Finset (Fin (2*m)) => S.card = m)
  have hc (S : Finset (Fin (2*m))) (h : S ∈ U) : Sᶜ ∈ U := by
    have hS : S.card = m := (mem_filter.mp h).2
    have hcard := card_compl_add_card S
    rw [Fintype.card_fin] at hcard
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have balance :
      (∑ S ∈ U with first ∈ S, A S * A Sᶜ) =
      (∑ S ∈ U with first ∉ S, A S * A Sᶜ) := by
    refine sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_
      (fun S _ => compl_compl S) (fun S _ => compl_compl S) ?_
    · intro S h
      obtain ⟨hu, hs⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hc S hu, by simpa using hs⟩
    · intro S h
      obtain ⟨hu, hs⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hc S hu, mem_compl.mpr hs⟩
    · intro S _
      rw [compl_compl, mul_comm]
  have both := sum_filter_add_sum_filter_not U (fun S => first ∈ S) (fun S => A S * A Sᶜ)
  rw [← balance, ← two_mul] at both
  simpa only [U, filter_filter] using both.symm

theorem half_transform (m : ℕ) (hm : 0 < m) :
  let first : Fin (2*m) := ⟨0, by omega⟩
  let sign (b : Bool) : ℤ := if b then -1 else 1
  let W (i j : Fin (2*m)) := krawtchouk (4*m) ⟨2*i.val, by omega⟩ (j.castLE (by omega))
  let A (S : Finset (Fin (2*m))) := ∑ b : Fin (2*m) → Bool,
    if b first then (0 : ℤ) else
      (∏ i, sign (b i)) * ∏ j ∈ S, (∑ i, sign (b i) * W i j)^2
  (2 : ℤ)^(4*m) * (krawtchouk (4*m)).permanent =
    (-1 : ℤ)^m * 8 * (∑ S : Finset (Fin (2*m)) with S.card = m ∧ first ∈ S, A S * A Sᶜ) := by
  intro first sign W A
  obtain ⟨f, hf, he⟩ := OMA.R_oeis_a397445_R1_H1_R1.paired_blocks_cert m
  have eval (S : Finset (Fin (2*m))) (h : S.card = m) :
      2 * A S = 2^(2*m) * f S := by
    let e : {j // j ∈ S} × Fin 2 ≃ Fin (2*m) := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_coe, h, Fintype.card_fin, Fintype.card_fin, mul_comm])
    rw [he S h e]
    exact doubled_block W first S e
  have con : (2 : ℤ)^(4*m) * (∑ S : Finset (Fin (2*m)) with S.card = m, f S * f Sᶜ) =
      4 * (∑ S : Finset (Fin (2*m)) with S.card = m, A S * A Sᶜ) := by
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro S h
    have hs := (mem_filter.mp h).2
    have hc : Sᶜ.card = m := by
      have c := card_compl_add_card S
      rw [Fintype.card_fin] at c
      omega
    rw [show 4*m = 2*m + 2*m by omega, pow_add, mul_mul_mul_comm,
      ← eval S hs, ← eval Sᶜ hc]
    ring
  rw [hf, mul_left_comm, con, half_sum m first A]
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twelve_sum :
  let m : ℕ := 3
  let first : Fin (2*m) := ⟨0, by omega⟩
  let sign (b : Bool) : ℤ := if b then -1 else 1
  let W (i j : Fin (2*m)) := krawtchouk (4*m) ⟨2*i.val, by omega⟩ (j.castLE (by omega))
  let A (S : Finset (Fin (2*m))) := ∑ b : Fin (2*m) → Bool,
    if b first then (0 : ℤ) else
      (∏ i, sign (b i)) * ∏ j ∈ S, (∑ i, sign (b i) * W i j)^2
  (∑ S : Finset (Fin (2*m)) with S.card = m ∧ first ∈ S, A S * A Sᶜ) = 7477261171037306880 := by
  decide +kernel

theorem order_twelve : (krawtchouk 12).permanent = -14604025724682240 := by
  have h := half_transform 3 (by decide)
  have s := twelve_sum
  dsimp only at h s
  rw [s] at h
  change (4096 : ℤ) * (krawtchouk 12).permanent = -59818089368298455040 at h
  omega

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H1_R1.H1 := by
  intro h1 h2 n hn hmod
  obtain ⟨m,rfl⟩ : ∃ m, n = 4*m := ⟨n/4, by omega⟩
  by_cases base : m = 3
  · subst m
    change (krawtchouk 12).permanent ≠ 0
    rw [order_twelve]
    decide
  have hm : 3 < m := by omega
  have eq := half_transform m (by omega)
  intro van
  rw [van, mul_zero] at eq
  have nz : (-1 : ℤ)^m * 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)
  have z := (mul_eq_zero.mp eq.symm).resolve_left nz
  rcases show m % 4 = 1 ∨ m % 4 = 3 by omega with r|r
  · exact h1 m hm r z
  · exact h2 m hm r z

end OMA.R_oeis_a397445_R1_H1_R1_H1_R2
