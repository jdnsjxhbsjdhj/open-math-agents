import OMAStatements.S_minc_wang_nonsingular_sign_matrices_per_eq_det

/-!
# Wang's problem via exact-value constructions and a bordered 0–1 core

@lania980 with OpenAI Codex (GPT-6)
The formal statement is due to @cenyejinxi. See @Harry-Jing's notes
3079984 and 3083418 on Left to Solve for the even-order construction.

H1 and H2 prescribe both signed values. H3 asks for a smaller 0–1 core
and does not mention Mersenne numbers. Its parameters range freely.
One may work with any determinant of the core as long as it is nonzero.
-/

namespace OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 2 = 0 →
    let z : ℤ := 2 ^ (if n = 6 ∨ n = 14 then n-1 else n)
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A.permanent = (if n = 14 then -z else z) ∧ A.det = z

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ A : Matrix (Fin (4*k+1)) (Fin (4*k+1)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A.permanent = 2^(4*k) ∧ A.det = 2^(4*k)

def H3 : Prop :=
  ∀ a b : ℕ,
    let m := 4 * (2^a * (2*b+3)) - 2
    ∃ B : Matrix (Fin m) (Fin m) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B.det ≠ 0 ∧
      |(Matrix.fromBlocks (Matrix.of fun i j => 1 - 2 * B i j)
        (Matrix.of fun _ (_ : Unit) => 1)
        (Matrix.of fun (_ : Unit) _ => 1) 1).permanent| = 2^m * |B.det|

theorem odd_part (u : ℕ) (hu : 0 < u) :
    (∃ a : ℕ, u = 2^a) ∨ (∃ a b : ℕ, u = 2^a * (2*b+3)) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases e : u = 1
    · exact Or.inl ⟨0, by omega⟩
    by_cases he : u % 2 = 0
    · rcases ih (u/2) (by omega) (by omega) with ⟨a,h⟩ | ⟨a,b,h⟩
      · exact Or.inl ⟨a+1, by rw [pow_succ]; omega⟩
      · refine Or.inr ⟨a+1,b,?_⟩
        rw [pow_succ', mul_assoc, ← h]
        omega
    · exact Or.inr ⟨0, (u-3)/2, by simp; omega⟩

theorem parameterize (n : ℕ) (hn : 5 ≤ n) (hr : n % 4 = 3)
    (hx : ¬ ∃ k : ℕ, 3 ≤ k ∧ n = 2^k - 1) :
    ∃ a b : ℕ, n+1 = 4 * (2^a * (2*b+3)) := by
  rcases odd_part ((n+1)/4) (by omega) with ⟨a,h⟩ | ⟨a,b,h⟩
  · have ha : a ≠ 0 := by intro e; subst a; simp at h; omega
    exact (hx ⟨a+2, by omega, by rw [pow_add, ← h]; norm_num; omega⟩).elim
  · exact ⟨a,b, by omega⟩

theorem reindex_per {α β : Type} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (e : α ≃ β) (A : Matrix α α ℤ) :
    (Matrix.reindex e e A).permanent = A.permanent := by
  symm
  unfold Matrix.permanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply]

theorem border_det {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (Matrix.fromBlocks (Matrix.of fun i j => 1 - 2 * B i j)
      (Matrix.of fun _ (_ : Unit) => 1)
      (Matrix.of fun (_ : Unit) _ => 1) 1).det = (-2)^m * B.det := by
  rw [Matrix.det_fromBlocks_one₂₂]
  have e : (Matrix.of fun i j => 1 - 2 * B i j) -
      (Matrix.of fun (_ : Fin m) (_ : Unit) => (1 : ℤ)) *
      (Matrix.of fun (_ : Unit) (_ : Fin m) => (1 : ℤ)) =
      (-2 : ℤ) • B := by
    ext i j
    simp [Matrix.mul_apply]
  rw [e, Matrix.det_smul, Fintype.card_fin]

/-- The parameters cannot give an excluded order. -/
theorem admissible (a b : ℕ) :
    let m := 4 * (2^a * (2*b+3)) - 2
    5 ≤ m+1 ∧ ¬ ∃ k : ℕ, 3 ≤ k ∧ m+1 = 2^k - 1 := by
  let m := 4 * (2^a * (2*b+3)) - 2
  have ha : 0 < (2 : ℕ)^a := by positivity
  have hb : 3 ≤ 2^a * (2*b+3) := by
    exact le_trans (by omega : 3 ≤ 2*b+3) (Nat.le_mul_of_pos_left _ ha)
  change 5 ≤ m+1 ∧ _
  refine ⟨by unfold m; omega, ?_⟩
  rintro ⟨k,_,hk⟩
  have hc : 2^k = 4 * (2^a * (2*b+3)) := by omega
  have hd : 2*b+3 ∣ 2^k := by
    rw [hc, ← mul_assoc]
    exact dvd_mul_left _ _
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases l with
  | zero => simp at hl
  | succ l => rw [pow_succ] at hl; omega

/-- Multiplying the rows and columns of an integer matrix by signs
preserves the absolute values of its permanent and determinant. -/
theorem scale {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (u v : α → ℤ) (hu : ∀ i, |u i| = 1) (hv : ∀ j, |v j| = 1) :
    let C := Matrix.diagonal u * A * Matrix.diagonal v
    |C.permanent| = |A.permanent| ∧ |C.det| = |A.det| := by
  let C := Matrix.diagonal u * A * Matrix.diagonal v
  have hp : C.permanent = (∏ i, u i) * A.permanent * (∏ j, v j) := by
    unfold Matrix.permanent
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hu' : (∏ i, u (σ i)) = ∏ i, u i := Fintype.prod_equiv σ _ _ (fun _ => rfl)
    simp only [C, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.prod_mul_distrib, hu']
  have ha : |∏ i, u i| = 1 := by rw [Finset.abs_prod]; simp [hu]
  have hb : |∏ j, v j| = 1 := by rw [Finset.abs_prod]; simp [hv]
  change |C.permanent| = _ ∧ |C.det| = _
  rw [hp, abs_mul, abs_mul, ha, hb, mul_one, one_mul]
  refine ⟨rfl,?_⟩
  unfold C
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    abs_mul, abs_mul, ha, hb, mul_one, one_mul]

theorem recover_core (h : type_of% @OMA.S_minc_wang_nonsingular_sign_matrices_per_eq_det.main) : H3 := by
  intro a b
  let m := 4 * (2^a * (2*b+3)) - 2
  obtain ⟨hn,hx⟩ := admissible a b
  obtain ⟨D,hD,hd,hp⟩ := h (m+1) hn hx
  let e : Fin (m+1) ≃ Fin m ⊕ Unit := Fintype.equivOfCardEq (by simp)
  let A := Matrix.reindex e e D
  let t : Fin m ⊕ Unit := .inr ()
  have hs : ∀ i j, |A i j| = 1 := by
    intro i j
    rcases hD (e.symm i) (e.symm j) with h | h <;> simp [A,h]
  let u := fun i => A i t
  let v := fun j => A t j * A t t
  let C := Matrix.diagonal u * A * Matrix.diagonal v
  have hh : |C.permanent| = |A.permanent| ∧ |C.det| = |A.det| :=
    scale A u v (fun i => hs i t) (fun j => by simp [v,abs_mul,hs])
  have hsign : ∀ i j, C i j = 1 ∨ C i j = -1 := by
    intro i j
    have hn : |C i j| = 1 := by
      simp [C, Matrix.mul_diagonal, Matrix.diagonal_mul, u,v,abs_mul,hs]
    exact (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hn
  have hsq : ∀ i j, A i j * A i j = 1 := by
    intro i j
    rw [← sq, ← sq_abs, hs, one_pow]
  have hr : ∀ i, C i t = 1 := by
    intro i
    simp [C,Matrix.mul_diagonal, Matrix.diagonal_mul, u,v,hsq]
  have hc : ∀ j, C t j = 1 := by
    intro j
    simp only [C,Matrix.mul_diagonal, Matrix.diagonal_mul, u,v]
    rw [show A t t * A t j * (A t j * A t t) =
      A t j * A t j * (A t t * A t t) by ring, hsq, hsq, mul_one]
  let B : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i j => if C (.inl i) (.inl j) = 1 then 0 else 1
  have hb : C = Matrix.fromBlocks (Matrix.of fun i j => 1 - 2 * B i j)
      (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) 1 := by
    ext (i|⟨⟩) (j|⟨⟩)
    · rcases hsign (.inl i) (.inl j) with h | h <;> norm_num [B,h]
    · exact hr _
    · exact hc _
    · simpa [t] using hr t
  have hdet : C.det = (-2)^m * B.det := by rw [hb,border_det]
  have hp' : |C.permanent| = |C.det| := by
    rw [hh.1,hh.2]
    unfold A
    rw [reindex_per,Matrix.det_reindex_self,hp]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j
    simp only [B, Matrix.of_apply]
    split <;> simp
  · intro hz
    have hd' := hh.2
    rw [hdet,hz,mul_zero,abs_zero] at hd'
    unfold A at hd'
    rw [Matrix.det_reindex_self] at hd'
    exact hd (abs_eq_zero.mp hd'.symm)
  · rw [← hb, hp',hdet,abs_mul,abs_pow]
    norm_num [m]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_minc_wang_nonsingular_sign_matrices_per_eq_det.main := by
  intro h₁ h₂ h₃ n hn hx
  by_cases he : n % 2 = 0
  · obtain ⟨A,hs,hp,hd⟩ := h₁ n (by omega) he
    refine ⟨A,hs,by rw [hd]; exact pow_ne_zero _ (by decide), ?_⟩
    rw [hp,hd]
    split <;> simp
  by_cases h : n % 4 = 1
  · obtain ⟨k,hk,rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ n = 4*k+1 := ⟨n/4, by omega, by omega⟩
    obtain ⟨A,hs,hp,hd⟩ := h₂ k hk
    exact ⟨A,hs,by rw [hd]; exact pow_ne_zero _ (by decide), by rw [hp,hd]⟩
  obtain ⟨a,b,hp⟩ := parameterize n hn (by omega) hx
  let m := 4 * (2^a * (2*b+3)) - 2
  have hm : m+1 = n := by unfold m; omega
  obtain ⟨B,hB,hd,hq⟩ := h₃ a b
  let A : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℤ :=
    Matrix.fromBlocks (Matrix.of fun i j => 1 - 2 * B i j)
      (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) 1
  let e : Fin m ⊕ Unit ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hm])
  have hs : ∀ i j, A i j = 1 ∨ A i j = -1 := by
    rintro (i|⟨⟩) (j|⟨⟩)
    · rcases hB i j with h | h <;> simp [A,h]
    all_goals simp [A]
  have ha : A.det = (-2)^m * B.det := border_det B
  have hq' : |A.permanent| = 2^m * |B.det| := hq
  refine ⟨Matrix.reindex e e A, fun i j => hs (e.symm i) (e.symm j), ?_, ?_⟩
  · rw [Matrix.det_reindex_self, ha]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hd
  · rw [Matrix.det_reindex_self, reindex_per, ha, hq', abs_mul, abs_pow]
    norm_num

end OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1
