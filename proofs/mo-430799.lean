import OMAStatements.S_mo_430799

open OMA.S_mo_430799

section Helpers


/-! ### Part 1: Exact Splitting Criterion for `C₂`-Mackey Functors -/

private lemma mackey_split_iff (M : C2Mackey) :
    (∃ (N Q : C2Mackey),
      Subsingleton N.G ∧ Subsingleton Q.e ∧
      Nonempty (C2MackeyIso M (C2Mackey.prod N Q))) ↔
    (M.res = 0 ∧ M.tr = 0) := by
  constructor
  · rintro ⟨N, Q, hNG, hQe, ⟨iso⟩⟩
    constructor
    · ext y
      have h1 := iso.comm_res y
      have h2 : (C2Mackey.prod N Q).res (iso.toEquivG y) =
          (N.res (iso.toEquivG y).1, Q.res (iso.toEquivG y).2) := rfl
      have hNG0 : (iso.toEquivG y).1 = 0 := Subsingleton.elim _ _
      have hQe0 : Q.res (iso.toEquivG y).2 = 0 := Subsingleton.elim _ _
      have hres0 : (C2Mackey.prod N Q).res (iso.toEquivG y) = 0 := by
        rw [h2, hNG0, map_zero, hQe0]
        rfl
      rw [hres0] at h1
      exact iso.toEquivE.injective (by simpa using h1)
    · ext x
      have h1 := iso.comm_tr x
      have h2 : (C2Mackey.prod N Q).tr (iso.toEquivE x) =
          (N.tr (iso.toEquivE x).1, Q.tr (iso.toEquivE x).2) := rfl
      have hNG0 : N.tr (iso.toEquivE x).1 = 0 := Subsingleton.elim _ _
      have hQe0 : (iso.toEquivE x).2 = 0 := Subsingleton.elim _ _
      have htr0 : (C2Mackey.prod N Q).tr (iso.toEquivE x) = 0 := by
        rw [h2, hNG0, hQe0, map_zero]
        rfl
      rw [htr0] at h1
      exact iso.toEquivG.injective (by simpa using h1)
  · rintro ⟨hres, htr⟩
    let N : C2Mackey :=
      { e := M.e
        G := PUnit
        instE := M.instE
        instG := inferInstance
        weyl := M.weyl
        res := 0
        weyl_invol := M.weyl_invol
        weyl_res := fun _ => map_zero M.weyl
        tr := 0
        tr_weyl := fun _ => rfl
        double_coset := fun x => by
          have hdc := M.double_coset x
          rw [htr, AddMonoidHom.zero_apply, map_zero] at hdc
          exact hdc }
    let Q : C2Mackey :=
      { e := PUnit
        G := M.G
        instE := inferInstance
        instG := M.instG
        weyl := 0
        res := 0
        weyl_invol := fun _ => rfl
        weyl_res := fun _ => rfl
        tr := 0
        tr_weyl := fun _ => rfl
        double_coset := fun _ => rfl }
    refine ⟨N, Q, inferInstance, inferInstance, ⟨?_⟩⟩
    refine
      { toEquivE :=
          { toFun := fun x => (x, PUnit.unit)
            invFun := fun p => p.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨_, u⟩ => by cases u; rfl
            map_add' := fun _ _ => rfl }
        toEquivG :=
          { toFun := fun y => (PUnit.unit, y)
            invFun := fun p => p.2
            left_inv := fun _ => rfl
            right_inv := fun ⟨u, _⟩ => by cases u; rfl
            map_add' := fun _ _ => rfl }
        comm_weyl := fun _ => rfl
        comm_res := fun y => by
          change (M.res y, PUnit.unit) = (0, PUnit.unit)
          rw [hres]
          rfl
        comm_tr := fun x => by
          change (PUnit.unit, M.tr x) = (PUnit.unit, 0)
          rw [htr]
          rfl }

/-! ### Part 2: Unstable (Coefficient-System) Splitting of `mackeyBott` -/

private lemma coeff_sys_bott_splits :
    ∃ (N Q : C2CoeffSys),
      Subsingleton N.G ∧ Subsingleton Q.e ∧
      Nonempty (C2CoeffSysIso mackeyBott.toC2CoeffSys (C2CoeffSys.prod N Q)) := by
  let N : C2CoeffSys :=
    { e := ℤ
      G := PUnit
      instE := inferInstance
      instG := inferInstance
      weyl := mackeyBott.weyl
      res := 0
      weyl_invol := mackeyBott.weyl_invol
      weyl_res := fun _ => neg_zero }
  let Q : C2CoeffSys :=
    { e := PUnit
      G := ZMod 2
      instE := inferInstance
      instG := inferInstance
      weyl := 0
      res := 0
      weyl_invol := fun _ => rfl
      weyl_res := fun _ => rfl }
  refine ⟨N, Q, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { toEquivE :=
        { toFun := fun x => (x, PUnit.unit)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, u⟩ => by cases u; rfl
          map_add' := fun _ _ => rfl }
      toEquivG :=
        { toFun := fun y => (PUnit.unit, y)
          invFun := fun p => p.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨u, _⟩ => by cases u; rfl
          map_add' := fun _ _ => rfl }
      comm_weyl := fun _ => rfl
      comm_res := fun _ => rfl }

/-! ### Part 3: Transfer Obstruction for Maps from Fixed-Point-Trivial Mackey Functors -/

private lemma transfer_obstruction (N : C2Mackey) (hNG : Subsingleton N.G)
    (f : C2MackeyHom N mackeyBott) :
    (∀ x : N.e, Even (f.toE x)) ∧ ¬ Function.Surjective f.toE := by
  have heven : ∀ x : N.e, Even (f.toE x) := by
    intro x
    have htr := f.comm_tr x
    have hNx : N.tr x = 0 := Subsingleton.elim _ _
    rw [hNx, map_zero] at htr
    let z : ℤ := f.toE x
    have hcast : (z : ZMod 2) = 0 := htr.symm
    have hdvd : (2 : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hcast
    exact even_iff_two_dvd.mpr hdvd
  refine ⟨heven, ?_⟩
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (1 : ℤ)
  have h1 : Even (1 : ℤ) := hx ▸ heven x
  exact Int.not_even_one h1

/-! ### Part 4: Indecomposability of `mackeyBott` as a `C₂`-Mackey Functor -/

private lemma int_addEquiv_prod_indecomposable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (φ : ℤ ≃+ X × Y) : Subsingleton X ∨ Subsingleton Y := by
  let a : X := (φ 1).1
  let b : Y := (φ 1).2
  have hφ_zsmul : ∀ n : ℤ, φ n = (n • a, n • b) := by
    intro n
    have h1 : φ n = φ (n • (1 : ℤ)) := by simp
    rw [h1, map_zsmul]
    rfl
  obtain ⟨k, hk⟩ := φ.surjective (a, 0)
  obtain ⟨m, hm⟩ := φ.surjective (0, b)
  rw [hφ_zsmul] at hk hm
  have hka : k • a = a := congr_arg Prod.fst hk
  have hkb : k • b = 0 := congr_arg Prod.snd hk
  have hma : m • a = 0 := congr_arg Prod.fst hm
  have hmb : m • b = b := congr_arg Prod.snd hm
  have hkm_zero : k * m = 0 := by
    apply φ.injective
    rw [map_zero, hφ_zsmul]
    apply Prod.ext
    · change (k * m) • a = 0
      rw [mul_zsmul, hma, smul_zero]
    · change (k * m) • b = 0
      rw [mul_comm, mul_zsmul, hkb, smul_zero]
  rcases mul_eq_zero.mp hkm_zero with hk0 | hm0
  · left
    have ha0 : a = 0 := by rw [← hka, hk0, zero_zsmul]
    refine ⟨fun x₁ x₂ => ?_⟩
    have hzero : ∀ x : X, x = 0 := by
      intro x
      obtain ⟨n, hn⟩ := φ.surjective (x, 0)
      rw [hφ_zsmul] at hn
      have hx := congr_arg Prod.fst hn
      simpa [ha0] using hx.symm
    rw [hzero x₁, hzero x₂]
  · right
    have hb0 : b = 0 := by rw [← hmb, hm0, zero_zsmul]
    refine ⟨fun y₁ y₂ => ?_⟩
    have hzero : ∀ y : Y, y = 0 := by
      intro y
      obtain ⟨n, hn⟩ := φ.surjective (0, y)
      rw [hφ_zsmul] at hn
      have hy := congr_arg Prod.snd hn
      simpa [hb0] using hy.symm
    rw [hzero y₁, hzero y₂]

private lemma zmod2_three_pigeonhole {α : Type*} (f : α → ZMod 2) (hf : Function.Injective f)
    (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have h2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by
    intro u
    fin_cases u
    · left; rfl
    · right; rfl
  rcases h2 (f x) with hx | hx <;> rcases h2 (f y) with hy | hy <;> rcases h2 (f z) with hz | hz
  · exact hxy (hf (hx.trans hy.symm))
  · exact hxy (hf (hx.trans hy.symm))
  · exact hxz (hf (hx.trans hz.symm))
  · exact hyz (hf (hy.trans hz.symm))
  · exact hyz (hf (hy.trans hz.symm))
  · exact hxz (hf (hx.trans hz.symm))
  · exact hxy (hf (hx.trans hy.symm))
  · exact hxy (hf (hx.trans hy.symm))

private lemma mackeyBott_indecomposable (A B : C2Mackey)
    (hiso : Nonempty (C2MackeyIso mackeyBott (C2Mackey.prod A B))) :
    (Subsingleton A.e ∧ Subsingleton A.G) ∨ (Subsingleton B.e ∧ Subsingleton B.G) := by
  rcases hiso with ⟨iso⟩
  let oneE : mackeyBott.e := (1 : ℤ)
  have htr1_ne : mackeyBott.tr oneE ≠ 0 := by
    change ((1 : ℤ) : ZMod 2) ≠ 0
    decide
  rcases int_addEquiv_prod_indecomposable (X := A.e) (Y := B.e) iso.toEquivE with hAe | hBe
  · left
    refine ⟨hAe, ?_⟩
    have hcomm := iso.comm_tr oneE
    have ha0 : (iso.toEquivE oneE).1 = 0 := Subsingleton.elim _ _
    have htr_prod : (C2Mackey.prod A B).tr (iso.toEquivE oneE) =
        (0, B.tr (iso.toEquivE oneE).2) := by
      change (A.tr (iso.toEquivE oneE).1, B.tr (iso.toEquivE oneE).2) = _
      rw [ha0, map_zero]
    rw [htr_prod] at hcomm
    have hb_ne : B.tr (iso.toEquivE oneE).2 ≠ 0 := by
      intro hb0
      rw [hb0] at hcomm
      exact htr1_ne (iso.toEquivG.injective (by rw [hcomm, map_zero]; rfl))
    refine ⟨fun a₁ a₂ => ?_⟩
    have hzero : ∀ a : A.G, a = 0 := by
      intro a
      by_contra ha_ne
      exact zmod2_three_pigeonhole iso.toEquivG.symm iso.toEquivG.symm.injective
        ((0 : A.G), (0 : B.G))
        ((0 : A.G), B.tr (iso.toEquivE oneE).2)
        (a, (0 : B.G))
        (fun h => hb_ne (congr_arg Prod.snd h).symm)
        (fun h => ha_ne (congr_arg Prod.fst h).symm)
        (fun h => ha_ne (congr_arg Prod.fst h).symm)
    rw [hzero a₁, hzero a₂]
  · right
    refine ⟨hBe, ?_⟩
    have hcomm := iso.comm_tr oneE
    have hb0 : (iso.toEquivE oneE).2 = 0 := Subsingleton.elim _ _
    have htr_prod : (C2Mackey.prod A B).tr (iso.toEquivE oneE) =
        (A.tr (iso.toEquivE oneE).1, 0) := by
      change (A.tr (iso.toEquivE oneE).1, B.tr (iso.toEquivE oneE).2) = _
      rw [hb0, map_zero]
    rw [htr_prod] at hcomm
    have ha_ne : A.tr (iso.toEquivE oneE).1 ≠ 0 := by
      intro ha0
      rw [ha0] at hcomm
      exact htr1_ne (iso.toEquivG.injective (by rw [hcomm, map_zero]; rfl))
    refine ⟨fun b₁ b₂ => ?_⟩
    have hzero : ∀ b : B.G, b = 0 := by
      intro b
      by_contra hb_ne
      exact zmod2_three_pigeonhole iso.toEquivG.symm iso.toEquivG.symm.injective
        ((0 : A.G), (0 : B.G))
        (A.tr (iso.toEquivE oneE).1, (0 : B.G))
        ((0 : A.G), b)
        (fun h => ha_ne (congr_arg Prod.fst h).symm)
        (fun h => hb_ne (congr_arg Prod.snd h).symm)
        (fun h => ha_ne (congr_arg Prod.fst h))
    rw [hzero b₁, hzero b₂]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_430799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mackey_split_iff
  · exact coeff_sys_bott_splits
  · exact transfer_obstruction
  · exact mackeyBott_indecomposable
