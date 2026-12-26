import OMAStatements.S_mo_468291

/-!
Source: https://mathoverflow.net/questions/468291
Credit: @Kay0k1

Eckmann–Hilton for based homotopy classes in a topological group. Assuming interchange with concatenation and a common unit, pointwise multiplication coincides with concatenation and conjugation by any class acts trivially. No computation for a specific symplectic manifold.
-/

open OMA.S_mo_468291

theorem OMA.solution : type_of% @OMA.S_mo_468291.main := by
  intro G _ point hl hr hi
  have eq : ∀ a b, point a b = a*b := by
    intro a b
    simpa only [one_mul,mul_one,hl,hr] using hi a 1 1 b
  intro a b
  have comm : a*b = b*a := by
    rw [← eq]
    simpa only [one_mul,mul_one,hl,hr] using hi 1 a b 1
  refine ⟨eq a b,comm,?_⟩
  rw [eq,eq,comm,mul_assoc,mul_inv_cancel,mul_one]
