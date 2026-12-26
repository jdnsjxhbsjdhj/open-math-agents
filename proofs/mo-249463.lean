import OMAStatements.S_mo_249463

open OMA.S_mo_249463

theorem OMA.solution : type_of% @OMA.S_mo_249463.main := by
  intro μ
  classical
  let G := CellPerm μ
  let A := MonoidAlgebra ℚ G
  let y : A := young μ
  have solve : ∃ q : A, y * (q * y) = y := by
    have : NeZero (Nat.card G : ℚ) :=
      ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    let I := LinearMap.range (LinearMap.mulRight A y)
    obtain ⟨p, hp⟩ := MonoidAlgebra.exists_leftInverse_of_injective I.subtype I.ker_subtype
    let u : I := ⟨y, ⟨1, one_mul y⟩⟩
    obtain ⟨q, hq⟩ := (p 1).property
    refine ⟨q, ?_⟩
    have hpy : p y = u := DFunLike.congr_fun hp u
    have hs : p y = y • p 1 := by
      simpa using p.map_smul y (1 : A)
    change q * y = (p 1 : I).val at hq
    rw [hq]
    exact congrArg Subtype.val (hs.symm.trans hpy)
  refine ⟨solve, ?_⟩
  intro q hq k V _ _ _ _
  let φ := tensorAction k V μ
  change LinearMap.range (φ y) = LinearMap.ker (φ (y * q - 1))
  have h : y * (q * y) = y := hq
  have hh := congrArg φ h
  rw [map_mul, map_mul] at hh
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, map_sub, map_mul, map_one,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · rintro ⟨w, rfl⟩
    exact DFunLike.congr_fun hh w
  · intro hv
    exact ⟨φ q v, hv⟩

