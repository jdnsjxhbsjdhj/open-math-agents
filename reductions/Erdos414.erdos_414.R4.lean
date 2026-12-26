import FormalConjectures.ErdosProblems.«414»

/-!
Unconditionally reduces pairwise orbit coalescence `∀ m > 0, ∀ n > 0, ∃ i j, h^[i] m = h^[j] n`
to coalescence of every positive integer with `1`, split across even (`H1`) and odd (`H2`)
starting values.
-/

namespace OMA.R_Erdos414_erdos_414_R4

open Erdos414

/-- Every positive even integer merges with the orbit of `1`. -/
def H1 : Prop :=
  ∀ m > 0, Even m → ∃ i j, h^[i] m = h^[j] 1

/-- Every positive odd integer merges with the orbit of `1`. -/
def H2 : Prop :=
  ∀ m > 0, Odd m → ∃ i j, h^[i] m = h^[j] 1

theorem main : H1 → H2 → type_of% @Erdos414.erdos_414 := by
  intro h1 h2 m hm n hn
  have hmerge : ∀ x > 0, ∃ i j, h^[i] x = h^[j] 1 := by
    intro x hx
    rcases Nat.even_or_odd x with hev | hodd
    · have ⟨_m_eo, _hm_eo⟩ := hev
      exact h1 x hx hev
    · have ⟨_m_eo, _hm_eo⟩ := hodd
      exact h2 x hx hodd
  obtain ⟨i1, j1, hij1⟩ := hmerge m hm
  obtain ⟨i2, j2, hij2⟩ := hmerge n hn
  rcases le_total j1 j2 with hle | hle
  · refine ⟨(j2 - j1) + i1, i2, ?_⟩
    rw [Function.iterate_add_apply, hij1, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hle, hij2]
  · refine ⟨i1, (j1 - j2) + i2, ?_⟩
    rw [Function.iterate_add_apply, hij2, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hle, hij1]

end OMA.R_Erdos414_erdos_414_R4
