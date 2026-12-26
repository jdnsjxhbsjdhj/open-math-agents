import OMAStatements.S_mo_288180

open OMA.S_mo_288180

namespace OMA.P288180

abbrev V := Fin 7 → ℝ

theorem dot_expand (a b : V) : dot a b =
    a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 + a 5 * b 5 + a 6 * b 6 := by
  simp [dot, Fin.sum_univ_seven]

theorem algebra_part (x v : V) :
    dot x (cross x v) = 0 ∧ cross x (cross x v) = dot x v • x - dot x x • v ∧
      dot (cross x v) (cross x v) = dot x x * dot v v - dot x v ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dot_expand, cross, Fin.reduceAdd]
    ring
  · funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dot_expand]
    fin_cases i <;> simp [cross] <;> ring
  · simp only [dot_expand, cross, Fin.reduceAdd]
    ring

theorem cross_add_smul (x v y w : V) (t : ℝ) :
    cross (x + t • v) (y + t • w) =
      cross x y + t • (cross v y + cross x w) + t ^ 2 • cross v w := by
  funext i
  simp only [cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ld_of (f : V → V) (x v a b c : V)
    (h : ∀ t : ℝ, f (x + t • v) = a + t • b + t ^ 2 • c) : lineDeriv ℝ f x v = b := by
  have h1 : HasDerivAt (fun t : ℝ => t • b) ((1 : ℝ) • b) 0 := (hasDerivAt_id' 0).smul_const b
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).smul_const c
  have h3 := (h1.const_add a).add h2
  have hd : HasDerivAt (fun t : ℝ => a + t • b + t ^ 2 • c) b 0 := by
    refine h3.congr_deriv ?_
    simp
  have hl : HasLineDerivAt ℝ f b x v := by
    unfold HasLineDerivAt
    rw [show (fun t : ℝ => f (x + t • v)) = fun t => a + t • b + t ^ 2 • c from funext h]
    exact hd
  exact hl.lineDeriv

theorem ld_lin (X : V → V) (hX : ∀ (x v : V) (t : ℝ), X (x + t • v) = X x + t • X v)
    (x v : V) : lineDeriv ℝ X x v = X v :=
  ld_of X x v (X x) (X v) 0 (fun t => by rw [hX]; simp)

theorem ld_J (X : V → V) (hX : ∀ (x v : V) (t : ℝ), X (x + t • v) = X x + t • X v)
    (x v : V) : lineDeriv ℝ (Jf X) x v = cross v (X x) + cross x (X v) :=
  ld_of (Jf X) x v (cross x (X x)) _ (cross v (X v))
    (fun t => by simp only [Jf]; rw [hX, cross_add_smul])

theorem nij_lin (X Y : V → V) (hX : ∀ (x v : V) (t : ℝ), X (x + t • v) = X x + t • X v)
    (hY : ∀ (x v : V) (t : ℝ), Y (x + t • v) = Y x + t • Y v) (x : V) :
    nijenhuis X Y x =
      (cross (cross x (X x)) (Y x) + cross x (Y (cross x (X x)))
        - (cross (cross x (Y x)) (X x) + cross x (X (cross x (Y x)))))
      - cross x (Y (cross x (X x)) - (cross (Y x) (X x) + cross x (X (Y x))))
      - cross x (cross (X x) (Y x) + cross x (Y (X x)) - X (cross x (Y x)))
      - (Y (X x) - X (Y x)) := by
  simp only [nijenhuis, bracket, ld_lin X hX, ld_lin Y hY, ld_J X hX, ld_J Y hY, Jf]

def X1 (x : V) : V := fun i => if i = 1 then x 0 else if i = 0 then -x 1 else 0

def Y1 (x : V) : V := fun i => if i = 2 then x 0 else if i = 0 then -x 2 else 0

theorem X1_lin (x v : V) (t : ℝ) : X1 (x + t • v) = X1 x + t • X1 v := by
  funext i
  fin_cases i <;> simp [X1] <;> ring

theorem Y1_lin (x v : V) (t : ℝ) : Y1 (x + t • v) = Y1 x + t • Y1 v := by
  funext i
  fin_cases i <;> simp [Y1] <;> ring

end OMA.P288180

open OMA.P288180 in
theorem OMA.solution : type_of% @OMA.S_mo_288180.main := by
  refine ⟨algebra_part, X1, Y1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [dot_expand, X1]
    ring
  · intro x
    simp [dot_expand, Y1]
    ring
  · funext i
    fin_cases i <;> simp [X1]
  · funext i
    fin_cases i <;> simp [Y1]
  · rw [nij_lin X1 Y1 X1_lin Y1_lin]
    funext i
    fin_cases i <;> simp [cross, X1, Y1] <;> norm_num
