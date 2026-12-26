import OMAStatements.S_mo_277768
import Mathlib

open OMA.S_mo_277768

private lemma quadVal_add_even {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (hQ : Q.IsSymm)
    (v w : Fin n → ℤ) :
    quadVal Q (v + w) = quadVal Q v + quadVal Q w + 2 * (∑ i : Fin n, ∑ j : Fin n, v i * Q i j * w j) := by
  unfold quadVal
  have hcross : ∑ i : Fin n, ∑ j : Fin n, w i * Q i j * v j =
      ∑ i : Fin n, ∑ j : Fin n, v i * Q i j * w j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : Q j i = Q i j := by
      have := congrFun (congrFun hQ i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (v i + w i) * Q i j * (v j + w j) =
      (∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j) +
      (∑ i : Fin n, ∑ j : Fin n, w i * Q i j * w j) +
      (∑ i : Fin n, ∑ j : Fin n, v i * Q i j * w j) +
      (∑ i : Fin n, ∑ j : Fin n, w i * Q i j * v j) := by
    calc _ = ∑ i : Fin n, ∑ j : Fin n,
            (v i * Q i j * v j + w i * Q i j * w j + v i * Q i j * w j + w i * Q i j * v j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib]
  change ∑ i : Fin n, ∑ j : Fin n, (v i + w i) * Q i j * (v j + w j) = _
  rw [hexp, hcross]; ring

private lemma quadVal_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (v : Fin n → ℤ) :
    quadVal Q (c • v) = c ^ 2 * quadVal Q v := by
  unfold quadVal
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma quadVal_single {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    quadVal Q (Pi.single i 1) = Q i i := by
  unfold quadVal
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma isEvenForm_iff_diag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (hQ : Q.IsSymm) :
    isEvenForm Q ↔ ∀ i : Fin n, Even (Q i i) := by
  constructor
  · intro he i
    rw [← quadVal_single Q i]
    exact he (Pi.single i 1)
  · intro hdiag v
    have haux : ∀ S : Finset (Fin n), Even (quadVal Q (∑ i ∈ S, v i • Pi.single i (1 : ℤ))) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp [quadVal]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, quadVal_add_even Q hQ]
        have h1 : Even (quadVal Q (v a • Pi.single a 1)) := by
          rw [quadVal_smul, quadVal_single]
          obtain ⟨k, hk⟩ := hdiag a
          exact ⟨v a ^ 2 * k, by rw [hk]; ring⟩
        have h3 : Even (2 * ∑ i : Fin n, ∑ j : Fin n,
            (v a • (Pi.single a (1 : ℤ) : Fin n → ℤ)) i * Q i j *
              (∑ k ∈ s, v k • (Pi.single k (1 : ℤ) : Fin n → ℤ)) j) :=
          ⟨_, by ring⟩
        exact (h1.add ih).add h3
    have hdecomp : v = ∑ i ∈ Finset.univ, v i • Pi.single i (1 : ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    exact haux Finset.univ

theorem OMA.solution : type_of% @OMA.S_mo_277768.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Euler characteristic and signature invariance
    intro chiX sigX; norm_num
  · -- (2) Parity criterion for symmetric Z-bilinear forms
    exact fun n => isEvenForm_iff_diag (n := n)
  · -- (3) Column primitivity for GL(3, Z)
    intro M hdet j
    let adjM := M.adjugate
    have hmul : adjM * M = M.det • (1 : Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul M
    have hdiag := congrFun (congrFun hmul j) j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    refine ⟨fun i => M.det * adjM j i, ?_, ?_⟩
    · have hsum : ∑ i : Fin 3, M.det * adjM j i * M i j = M.det * ∑ i : Fin 3, adjM j i * M i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hdiag]
      rcases hdet with h | h <;> (rw [h]; norm_num)
    · intro d hd
      have h1 : (d : ℤ) ∣ 1 := by
        have hsum : ∑ i : Fin 3, M.det * adjM j i * M i j = 1 := by
          have : ∑ i : Fin 3, M.det * adjM j i * M i j = M.det * ∑ i : Fin 3, adjM j i * M i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hdiag]
          rcases hdet with h | h <;> (rw [h]; norm_num)
        rw [← hsum]
        exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hd i) _
      exact Nat.dvd_one.mp (Int.ofNat_dvd.mp h1)
  · -- (4) Hyperbolic plane (even) vs diagonal odd plane (odd)
    have hsymH : hypPlane.IsSymm := by
      ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [hypPlane]
    have hsymO : oddPlane.IsSymm := by
      ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [oddPlane]
    have hdetH : hypPlane.det = -1 := by rw [Matrix.det_fin_two]; simp [hypPlane]
    have hdetO : oddPlane.det = -1 := by rw [Matrix.det_fin_two]; simp [oddPlane]
    have hevenH : isEvenForm hypPlane :=
      (isEvenForm_iff_diag hypPlane hsymH).mpr fun i => by fin_cases i <;> simp [hypPlane]
    have hoddO : ¬ isEvenForm oddPlane := by
      intro he
      have h0 := (isEvenForm_iff_diag oddPlane hsymO).mp he 0
      simp [oddPlane] at h0
    exact ⟨hsymH, hsymO, hdetH, hdetO, hevenH, hoddO⟩
