import OMAStatements.S_mo_248852

/-!
Source: https://mathoverflow.net/questions/248852
Credit: @Kay0k1

Zeroth Postnikov invariant only. On the fixed additive group of integers underlying π₀ MU, classify all biadditive unital multiplications including variable unit. Both signs yield the ordinary ring up to additive change of coordinates. Higher coherences remain unresolved.
-/

open OMA.S_mo_248852

theorem OMA.solution : type_of% @OMA.S_mo_248852.main := by
  intro m e l r u
  have lin (f : ℤ → ℤ) (h : ∀ a b, f (a+b) = f a + f b) (x : ℤ) : f x = x*f 1 := by
    induction x using Int.induction_on with
    | zero => have := h 0 0; simp at this; simp [this]
    | succ n ih => rw [h,ih]; ring
    | pred n ih =>
      have q := h (-(n : ℤ)-1) 1
      rw [sub_add_cancel,ih] at q
      linarith
  have form (a b : ℤ) : m a b = a*(b*m 1 1) := by
    rw [lin (fun x => m x b) (fun x y => l x y b) a, lin (m 1) (r 1) b]
  have k := form e 1
  rw [u,one_mul] at k
  have s : e = 1 ∨ e = -1 := by
    have d : e ∣ (1 : ℤ) := ⟨_, k⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one d)
  refine ⟨s,?_,?_,?_⟩
  · intro a b
    rw [form]
    have z : m 1 1 = e := by rcases s with h|h <;> rw [h] at k ⊢ <;> linarith
    rw [z]
    rcases s with h|h <;> rw [h] <;> ring
  · exact Function.Involutive.bijective (show Function.Involutive (fun a : ℤ => e*a) from by
      intro a; rcases s with h|h <;> simp [h])
  · intro a b
    rw [form]
    have z : m 1 1 = e := by rcases s with h|h <;> rw [h] at k ⊢ <;> linarith
    rw [z]
    rcases s with h|h <;> rw [h] <;> ring
