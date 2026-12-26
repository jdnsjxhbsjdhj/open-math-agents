import OMAStatements.S_mo_100140
import Mathlib

open OMA.S_mo_100140
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_100140.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Lie algebra closure and tracelessness of so(p, q)
    intro n η A B hsym hinv hA hB
    constructor
    · have hAt : Aᵀ * η = -(η * A) := eq_neg_of_add_eq_zero_left hA
      have hBt : Bᵀ * η = -(η * B) := eq_neg_of_add_eq_zero_left hB
      have hAB : (A * B)ᵀ * η = η * (B * A) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, hAt, Matrix.mul_neg, ← Matrix.mul_assoc,
            hBt, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      have hBA : (B * A)ᵀ * η = η * (A * B) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, hBt, Matrix.mul_neg, ← Matrix.mul_assoc,
            hAt, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      rw [Matrix.transpose_sub, Matrix.sub_mul, hAB, hBA, Matrix.mul_sub]
      abel
    · have htr1 : Matrix.trace (η * (Aᵀ * η)) = Matrix.trace A := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
            Matrix.trace_transpose]
      have htr2 : Matrix.trace (η * (Aᵀ * η)) = -Matrix.trace A := by
        have hAt : Aᵀ * η = -(η * A) := eq_neg_of_add_eq_zero_left hA
        rw [hAt, Matrix.mul_neg, ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.trace_neg]
      linarith
  · -- (2) Negative-definite trace form for compact so(n)
    intro n A hskew
    have htr : Matrix.trace (A * A) = -∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
      have h1 : Matrix.trace (A * A) = ∑ i : Fin n, ∑ j : Fin n, A i j * A j i := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : A j i = -A i j := by
        have := congr_fun (congr_fun hskew i) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
        linarith
      rw [hji]; ring
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨htr, by linarith, ?_⟩
    constructor
    · intro h0
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 = 0 := by linarith
      ext i j
      have hi0 : ∑ k : Fin n, A i k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      have hij0 : A i j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hij0
    · intro h0; subst h0; simp
  · -- (3) Indefinite boost generator in so(1, 1)
    let η : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, -1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
    have hηt : ηᵀ = η := by
      ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [η]
    have hη2 : η * η = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [η]
    have hBtη : Bᵀ * η + η * B = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [η, B]
    have htrB2 : Matrix.trace (B * B) = 2 := by
      have hB2 : B * B = 1 := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [B]
      rw [hB2]; simp [Matrix.trace, Matrix.diag]
    exact ⟨hηt, hη2, hBtη, htrB2⟩
  · -- (4) 4D Clifford chirality operator gamma_5
    intro R _ γ hsq hanti
    have hc : ∀ i j : Fin 4, i ≠ j → γ i * γ j = -(γ j * γ i) := hanti
    dsimp only
    constructor
    · -- gamma_5^2 = 1 via 6 swaps (even sign)
      have hswap : ∀ a b : Fin 4, a ≠ b → γ b * γ a = -(γ a * γ b) := fun a b hab => by
        rw [hc a b hab]; abel
      calc (γ 0 * γ 1 * γ 2 * γ 3) * (γ 0 * γ 1 * γ 2 * γ 3)
          = γ 0 * γ 1 * γ 2 * (γ 3 * γ 0) * γ 1 * γ 2 * γ 3 := by noncomm_ring
        _ = -(γ 0 * γ 1 * (γ 2 * γ 0) * γ 3 * γ 1 * γ 2 * γ 3) := by
            rw [hswap 0 3 (by decide)]; noncomm_ring
        _ = γ 0 * (γ 1 * γ 0) * γ 2 * γ 3 * γ 1 * γ 2 * γ 3 := by
            rw [hswap 0 2 (by decide)]; noncomm_ring
        _ = -(γ 0 * γ 0 * γ 1 * γ 2 * γ 3 * γ 1 * γ 2 * γ 3) := by
            rw [hswap 0 1 (by decide)]; noncomm_ring
        _ = -(γ 1 * γ 2 * (γ 3 * γ 1) * γ 2 * γ 3) := by rw [hsq 0]; noncomm_ring
        _ = γ 1 * (γ 2 * γ 1) * γ 3 * γ 2 * γ 3 := by
            rw [hswap 1 3 (by decide)]; noncomm_ring
        _ = -(γ 1 * γ 1 * γ 2 * γ 3 * γ 2 * γ 3) := by
            rw [hswap 1 2 (by decide)]; noncomm_ring
        _ = -(γ 2 * (γ 3 * γ 2) * γ 3) := by rw [hsq 1]; noncomm_ring
        _ = γ 2 * γ 2 * (γ 3 * γ 3) := by
            rw [hswap 2 3 (by decide)]; noncomm_ring
        _ = 1 := by rw [hsq 2, hsq 3, mul_one]
    · intro i
      have hswap : ∀ a b : Fin 4, a ≠ b → γ b * γ a = -(γ a * γ b) := fun a b hab => by
        rw [hc a b hab]; abel
      fin_cases i
      · calc γ 0 * γ 1 * γ 2 * γ 3 * γ 0
            = γ 0 * γ 1 * γ 2 * (γ 3 * γ 0) := by noncomm_ring
          _ = -(γ 0 * γ 1 * (γ 2 * γ 0) * γ 3) := by rw [hswap 0 3 (by decide)]; noncomm_ring
          _ = γ 0 * (γ 1 * γ 0) * γ 2 * γ 3 := by rw [hswap 0 2 (by decide)]; noncomm_ring
          _ = -(γ 0 * (γ 0 * γ 1 * γ 2 * γ 3)) := by rw [hswap 0 1 (by decide)]; noncomm_ring
      · calc γ 0 * γ 1 * γ 2 * γ 3 * γ 1
            = γ 0 * γ 1 * γ 2 * (γ 3 * γ 1) := by noncomm_ring
          _ = -(γ 0 * γ 1 * (γ 2 * γ 1) * γ 3) := by rw [hswap 1 3 (by decide)]; noncomm_ring
          _ = γ 0 * (γ 1 * γ 1) * γ 2 * γ 3 := by rw [hswap 1 2 (by decide)]; noncomm_ring
          _ = γ 0 * γ 2 * γ 3 := by rw [hsq 1]; noncomm_ring
          _ = (γ 1 * γ 1) * γ 0 * γ 2 * γ 3 := by rw [hsq 1]; noncomm_ring
          _ = γ 1 * (γ 1 * γ 0) * γ 2 * γ 3 := by noncomm_ring
          _ = -(γ 1 * (γ 0 * γ 1 * γ 2 * γ 3)) := by rw [hswap 0 1 (by decide)]; noncomm_ring
      · calc γ 0 * γ 1 * γ 2 * γ 3 * γ 2
            = γ 0 * γ 1 * γ 2 * (γ 3 * γ 2) := by noncomm_ring
          _ = -(γ 0 * γ 1 * (γ 2 * γ 2) * γ 3) := by rw [hswap 2 3 (by decide)]; noncomm_ring
          _ = -(γ 0 * γ 1 * γ 3) := by rw [hsq 2]; noncomm_ring
          _ = -(γ 0 * γ 1 * (γ 2 * γ 2) * γ 3) := by rw [hsq 2]; noncomm_ring
          _ = γ 0 * (γ 2 * γ 1) * γ 2 * γ 3 := by
              rw [show γ 0 * γ 1 * (γ 2 * γ 2) * γ 3 = γ 0 * (γ 1 * γ 2) * γ 2 * γ 3 by noncomm_ring,
                  hc 1 2 (by decide)]
              noncomm_ring
          _ = -(γ 2 * (γ 0 * γ 1 * γ 2 * γ 3)) := by
              have h02 : γ 0 * γ 2 = -(γ 2 * γ 0) := hc 0 2 (by decide)
              calc γ 0 * (γ 2 * γ 1) * γ 2 * γ 3
                  = (γ 0 * γ 2) * γ 1 * γ 2 * γ 3 := by noncomm_ring
                _ = -(γ 2 * (γ 0 * γ 1 * γ 2 * γ 3)) := by rw [h02]; noncomm_ring
      · calc γ 0 * γ 1 * γ 2 * γ 3 * γ 3
            = γ 0 * γ 1 * γ 2 := by rw [mul_assoc, hsq 3, mul_one]
          _ = γ 0 * γ 1 * γ 2 * (γ 3 * γ 3) := by rw [hsq 3, mul_one]
          _ = -(γ 0 * γ 1 * (γ 3 * γ 2) * γ 3) := by rw [hswap 2 3 (by decide)]; noncomm_ring
          _ = γ 0 * (γ 3 * γ 1) * γ 2 * γ 3 := by rw [hswap 1 3 (by decide)]; noncomm_ring
          _ = (γ 0 * γ 3) * γ 1 * γ 2 * γ 3 := by noncomm_ring
          _ = -(γ 3 * (γ 0 * γ 1 * γ 2 * γ 3)) := by rw [hc 0 3 (by decide)]; noncomm_ring
  · -- (5) Degree-4 A-hat * ch term
    intro r p1 ch2
    constructor
    · ring
    · constructor
      · intro h
        have hmul : r * p1 = 0 := by linarith
        exact mul_eq_zero.mp hmul
      · rintro (rfl | rfl) <;> ring
