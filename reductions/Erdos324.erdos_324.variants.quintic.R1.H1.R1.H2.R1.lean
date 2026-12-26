import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1_H2_R1

/-- An elementary bound for the smaller factor. First use A ≤ Q to
get 5P < A, then Q ≥ 2A - P gives 5Q > 9A. -/
def H1 : Prop :=
  ∀ A P Q : ℤ, 0 < A → P ≤ Q → 2*A ≤ P+Q → 5*P*Q < A^2 → 9*P < A

/-- For each fixed triple, enumerate the small positive divisors P.
The complementary factor Q is unique. The two resulting square roots
would have to be separated by more than the sum of the gaps. -/
def H2 : Prop :=
  ∀ d a b : ℕ, 0 < d → 0 < b → b < a → a.Coprime b → (d : ZMod 5) = 0 →
    ∀ P Q : ℤ, 0 < P → 9*P < (d:ℤ)^2 * (a:ℤ)^5 →
      5*P*Q = (d:ℤ)^4 * ((a:ℤ)^10 - (b:ℤ)^10) →
      ¬ ∃ X Y : ℤ, (d:ℤ)*a^2 ≤ X ∧ X + (d:ℤ)*(a^2 + b^2) < Y ∧
        P+Q - (d:ℤ)^2*a^5 = (a:ℤ)*X^2 ∧
        Q-P - (d:ℤ)^2*b^5 = (b:ℤ)*Y^2

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1.H2 := by
  intro bound exclude d a b hd hb hba cop hd5 x y hx hxy _ e
  let h := (d:ℤ)*a^2
  let k := (d:ℤ)*b^2
  let U := (x+h)^2 + x^2
  let V := (y+k)^2 + y^2
  let P := (a:ℤ)*U - (b:ℤ)*V
  let Q := (a:ℤ)*U + (b:ℤ)*V
  let A := (d:ℤ)^2*(a:ℤ)^5
  have da : 0 < (d:ℤ) := by omega
  have aa : 0 < (a:ℤ) := by omega
  have ba : (b:ℤ) < a := by omega
  have ap : 0 < A := by unfold A; positivity
  have prod : 5*P*Q = (d:ℤ)^4 * ((a:ℤ)^10 - (b:ℤ)^10) := by
    apply mul_left_cancel₀ da.ne'
    dsimp [P,Q,U,V,h,k]
    linear_combination 4 * e
  have pq : P ≤ Q := by
    have bv : 0 ≤ (b:ℤ)*V := by unfold V; positivity
    unfold P Q
    omega
  have sum : 2*A ≤ P+Q := by
    have hu : h^2 ≤ U := by
      unfold U
      nlinarith [mul_nonneg hx (show 0 ≤ h by unfold h; positivity)]
    have au := mul_le_mul_of_nonneg_left hu aa.le
    unfold P Q A
    unfold h at au
    linarith
  have pp : 0 < P := by
    have diff : 0 < (a:ℤ)^10 - (b:ℤ)^10 := sub_pos.mpr (by gcongr)
    have pos : 0 < 5*P*Q := prod.symm ▸ by positivity
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (show 5*P ≤ 0 by omega) (show 0 ≤ Q by omega))) pos
  have small : 9*P < A := by
    apply bound A P Q ap pq sum
    rw [prod]
    unfold A
    have pos : 0 < (d:ℤ)^4 * (b:ℤ)^10 := by positivity
    linarith
  apply exclude d a b hd hb hba cop hd5 P Q pp small prod
  refine ⟨2*x+h, 2*y+k, ?_, ?_, ?_, ?_⟩
  · unfold h
    omega
  · unfold h k
    linarith
  · dsimp [P,Q,U,h]
    ring
  · dsimp [P,Q,V,k]
    ring

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1_H2_R1
