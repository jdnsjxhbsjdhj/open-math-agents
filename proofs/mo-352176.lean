import OMAStatements.S_mo_352176

/-!
Source: https://mathoverflow.net/questions/352176
Credit: @Kay0k1

Homology level criterion via a one-dimensional module such as a candidate zero-section Floer module. A unital action linear in the module variable yields a unique multiplicative character describing the entire action, independent of generator. The geometric action and higher operations remain inputs.
-/

open OMA.S_mo_352176

theorem OMA.solution : type_of% @OMA.S_mo_352176.main := by
  intro k A V _ _ _ _ ρ v hv span
  choose e he using fun a => span (ρ a v)
  have inj : Function.Injective (fun t : k => t • v) := by
    intro x y h
    change x • v = y • v at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp (show (x-y) • v = 0 by
      rw [sub_smul,h,sub_self])).resolve_right hv)
  have act (a : A) (w : V) : ρ a w = e a • w := by
    obtain ⟨t,rfl⟩ := span w
    rw [map_smul, ← he, smul_comm]
  let ε : A →+* k := {
    toFun := e
    map_zero' := by apply inj; change e 0 • v = (0:k) • v; rw [he,map_zero,zero_smul]; rfl
    map_one' := by apply inj; change e 1 • v = (1:k) • v; rw [he,map_one,one_smul]; rfl
    map_add' := by
      intro a b
      apply inj
      change e (a+b) • v = (e a + e b) • v
      rw [he,map_add,add_smul,he,he]; rfl
    map_mul' := by
      intro a b
      apply inj
      change e (a*b) • v = (e a * e b) • v
      rw [he,map_mul,mul_smul,he b]
      exact act a (ρ b v) }
  refine ⟨ε,act,?_⟩
  intro χ hχ
  ext a
  exact inj ((hχ a v).symm.trans (act a v))
