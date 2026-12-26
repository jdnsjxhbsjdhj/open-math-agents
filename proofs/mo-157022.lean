import OMAStatements.S_mo_157022

open OMA.S_mo_157022

/- Pontryagin detection in positive degree 4n. Given a cyclic source, a nonzero rational characteristic number on a generator and factorization through the topological map, the map is injective. Bott periodicity, the number calculation and invariance are inputs. -/

theorem OMA.solution : type_of% @OMA.S_mo_157022.main := by
  intro A B _ _ f p q g gen nz fac a b h
  obtain ⟨m, rfl⟩ := gen a
  obtain ⟨n, rfl⟩ := gen b
  have e : p (m • g) = p (n • g) := by rw [fac, fac, h]
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at e
  have mn : m = n := by exact_mod_cast mul_right_cancel₀ nz e
  rw [mn]
