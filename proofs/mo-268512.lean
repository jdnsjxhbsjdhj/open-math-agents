import OMAStatements.S_mo_268512
import Mathlib

open OMA.S_mo_268512

theorem OMA.solution : type_of% @OMA.S_mo_268512.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M op1 op2 e hu hi
    have h12 : ∀ a b : M, op1 a b = op2 a b := fun a b => by
      have h := hi a e e b
      rw [(hu a).2.1, (hu b).1, (hu a).2.2.2, (hu b).2.2.1] at h
      exact h.symm
    have hcomm : ∀ a b : M, op1 a b = op1 b a := fun a b => by
      have h := hi e a b e
      rw [(hu a).1, (hu b).2.1, (hu b).2.2.1, (hu a).2.2.2] at h
      rw [h12, h]
    have hassoc : ∀ a b c : M, op1 (op1 a b) c = op1 a (op1 b c) := fun a b c => by
      have h := hi a b e c
      rw [(hu c).1, (hu a).2.2.2] at h
      rw [h12 (op1 a b) c, h, ← h12 b c]
    exact ⟨h12, hcomm, hassoc⟩
  · intro M X N ev Φ x y
    exact ⟨{
      toFun := fun ⟨m, hm⟩ => ⟨m, (Prod.mk.inj hm).1, (Prod.mk.inj hm).2⟩
      invFun := fun ⟨m, h1, h2⟩ => ⟨m, Prod.ext h1 h2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
    }⟩
  · intro k _ d f hd
    refine ⟨?_, ?_⟩
    · intro z
      by_contra h
      push Not at h
      obtain ⟨a, b, hab⟩ := f.coprime
      have hev := congrArg (Polynomial.eval z) hab
      simp only [Polynomial.eval_add, Polynomial.eval_mul, h.1, h.2, mul_zero, add_zero,
        Polynomial.eval_one] at hev
      exact zero_ne_one hev
    · have hden_ne : f.den ≠ 0 := f.den_monic.ne_zero
      rw [Polynomial.degree_eq_natDegree hden_ne, f.den_deg]
      by_cases hn : f.num = 0
      · rw [hn, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe d
      · rw [Polynomial.degree_eq_natDegree hn]
        exact WithBot.coe_lt_coe.mpr f.num_deg_lt
  · intro dX g n c1
    unfold vdimStable dimMgn
    ring
