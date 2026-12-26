import OMAStatements.S_mo_250653

open OMA.S_mo_250653

private def geomImg (p : ℕ) (i : Fin (p + 1)) : FreeGroup (Fin p) :=
  if h : i.val < p then FreeGroup.of ⟨i.val, h⟩
  else (List.ofFn (fun j : Fin p => FreeGroup.of j)).prod⁻¹

private def geomToFree (p : ℕ) : GeomPi1 p →* FreeGroup (Fin p) :=
  PresentedGroup.toGroup (f := geomImg p)
    (by
      intro r hr
      simp only [geomRels, Set.mem_singleton_iff] at hr
      subst hr
      rw [map_list_prod, List.map_ofFn]
      have hsplit :
          List.ofFn (fun i : Fin (p + 1) => FreeGroup.lift (geomImg p) (FreeGroup.of i)) =
          List.ofFn (fun j : Fin p => FreeGroup.of j) ++
            [(List.ofFn (fun j : Fin p => FreeGroup.of j)).prod⁻¹] := by
        rw [List.ofFn_succ']
        have hinit : List.ofFn (fun j : Fin p =>
            FreeGroup.lift (geomImg p) (FreeGroup.of j.castSucc)) =
            List.ofFn (fun j : Fin p => FreeGroup.of j) := by
          congr 1; funext j
          simp [FreeGroup.lift_apply_of, geomImg, j.isLt]
        have hlast :
            FreeGroup.lift (geomImg p) (FreeGroup.of (Fin.last p)) =
            (List.ofFn (fun j : Fin p => FreeGroup.of j)).prod⁻¹ := by
          simp [FreeGroup.lift_apply_of, geomImg]
        rw [List.concat_eq_append, hinit, hlast]
      rw [Function.comp_def, hsplit, List.prod_append, List.prod_singleton, mul_inv_cancel])

private def freeToGeom (p : ℕ) : FreeGroup (Fin p) →* GeomPi1 p :=
  FreeGroup.lift (fun j : Fin p => PresentedGroup.of j.castSucc)

private lemma presented_hom_ext {α G : Type*} {rels : Set (FreeGroup α)} [Group G]
    {f g : PresentedGroup rels →* G}
    (h : ∀ a : α, f (PresentedGroup.of a) = g (PresentedGroup.of a)) : f = g := by
  have hmk : f.comp (QuotientGroup.mk' (Subgroup.normalClosure rels)) =
      g.comp (QuotientGroup.mk' (Subgroup.normalClosure rels)) := by
    apply FreeGroup.ext_hom
    intro a
    exact h a
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | H w => exact DFunLike.congr_fun hmk w

private lemma ofAdd_one_zpow (n : ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n := by
  apply Multiplicative.toAdd.injective
  simp [toAdd_zpow]

theorem OMA.solution : type_of% @OMA.S_mo_250653.main := by
  intro p hp
  have hp1 : p = (p - 1) + 1 := by omega
  haveI : NeZero (p - 1) := ⟨by omega⟩
  have hgeom : GeomPi1 p ≃* FreeGroup (Fin p) := by
    let toF := geomToFree p
    let invF := freeToGeom p
    have hcomp1 : toF.comp invF = MonoidHom.id (FreeGroup (Fin p)) := by
      apply FreeGroup.ext_hom
      intro j
      simp [toF, invF, freeToGeom, geomToFree, geomImg, FreeGroup.lift_apply_of,
        PresentedGroup.toGroup.of, j.isLt]
    have hcomp2 : invF.comp toF = MonoidHom.id (GeomPi1 p) := by
      apply presented_hom_ext
      intro i
      by_cases hi : i.val < p
      · have hi' : i = (⟨i.val, hi⟩ : Fin p).castSucc := by ext; rfl
        rw [hi']
        simp [toF, invF, freeToGeom, geomToFree, geomImg, FreeGroup.lift_apply_of,
          PresentedGroup.toGroup.of, hi]
      · have hlast : i = Fin.last p := by
          apply Fin.ext
          have := i.isLt
          simp only [Fin.val_last]
          omega
        rw [hlast]
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toF, geomToFree,
          PresentedGroup.toGroup.of, geomImg, Fin.val_last, lt_irrefl, dite_false,
          map_inv, map_list_prod, List.map_ofFn]
        have hrel : (List.ofFn (fun k : Fin (p + 1) =>
            PresentedGroup.of (rels := geomRels p) k)).prod = 1 := by
          have h1 := PresentedGroup.one_of_mem (rels := geomRels p)
            (Set.mem_singleton (List.ofFn (fun k : Fin (p + 1) => FreeGroup.of k)).prod)
          have h2 : (QuotientGroup.mk' (Subgroup.normalClosure (geomRels p)))
              (List.ofFn (fun k : Fin (p + 1) => FreeGroup.of k)).prod = 1 := h1
          rw [map_list_prod, List.map_ofFn] at h2
          exact h2
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at hrel
        have hinv_eq :
            (List.ofFn (fun j : Fin p =>
              PresentedGroup.of (rels := geomRels p) j.castSucc)).prod⁻¹ =
            PresentedGroup.of (rels := geomRels p) (Fin.last p) :=
          inv_eq_of_mul_eq_one_right hrel
        simpa [invF, freeToGeom, Function.comp_def, FreeGroup.lift_apply_of] using hinv_eq
    exact
      { toFun := toF
        invFun := invF
        left_inv := fun x => DFunLike.congr_fun hcomp2 x
        right_inv := fun y => DFunLike.congr_fun hcomp1 y
        map_mul' := toF.map_mul' }
  have harith : Abelianization (ArithPi1 p) ≃*
      Multiplicative ℤ × (Fin p → Multiplicative (ZMod (p - 1))) := by
    let target := Multiplicative ℤ × (Fin p → Multiplicative (ZMod (p - 1)))
    let genImg : Fin p ⊕ Unit → target := fun s =>
      match s with
      | Sum.inr () => (Multiplicative.ofAdd (1 : ℤ), 1)
      | Sum.inl i => (1, Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p - 1))))
    let fwd0 : ArithPi1 p →* target :=
      PresentedGroup.toGroup (f := genImg)
        (by
          intro r hr
          rcases hr with ⟨i, rfl⟩
          simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genImg]
          apply Prod.ext
          · change (Multiplicative.ofAdd (1 : ℤ) * 1 * (Multiplicative.ofAdd (1 : ℤ))⁻¹ *
              ((1 : Multiplicative ℤ) ^ p)⁻¹) = 1
            rw [one_pow, inv_one, mul_one, mul_one, mul_inv_cancel]
          · funext j
            let e : Fin p → Multiplicative (ZMod (p - 1)) :=
              Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p - 1)))
            change ((1 : Fin p → Multiplicative (ZMod (p - 1))) * e * 1⁻¹ * (e ^ p)⁻¹) j = 1
            simp only [e, one_mul, inv_one, mul_one, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
            by_cases hj : j = i
            · subst hj
              simp only [Pi.mulSingle_eq_same]
              have hpow : (Multiplicative.ofAdd (1 : ZMod (p - 1))) ^ p =
                  Multiplicative.ofAdd (1 : ZMod (p - 1)) := by
                apply Multiplicative.toAdd.injective
                simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
                have : (p : ZMod (p - 1)) = 1 := by
                  have hcast : (p : ZMod (p - 1)) = (((p - 1) + 1 : ℕ) : ZMod (p - 1)) :=
                    congr_arg Nat.cast hp1
                  rw [hcast, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
                exact this
              rw [hpow, mul_inv_cancel]
            · simp [Pi.mulSingle_eq_of_ne hj])
    let fwd : Abelianization (ArithPi1 p) →* target := Abelianization.lift fwd0
    have hgi_pow : ∀ i : Fin p,
        (Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inl i))) ^ (p - 1) = 1 := by
      intro i
      have hrel :
          PresentedGroup.of (rels := arithRels p) (Sum.inr ()) *
            PresentedGroup.of (rels := arithRels p) (Sum.inl i) *
            (PresentedGroup.of (rels := arithRels p) (Sum.inr ()))⁻¹ *
            ((PresentedGroup.of (rels := arithRels p) (Sum.inl i)) ^ p)⁻¹ = 1 := by
        have h1 := PresentedGroup.one_of_mem (rels := arithRels p)
          (⟨i, rfl⟩ : _ ∈ arithRels p)
        simpa only [map_mul, map_inv, map_pow, PresentedGroup.of] using h1
      have hab : Abelianization.of
          (PresentedGroup.of (rels := arithRels p) (Sum.inr ()) *
            PresentedGroup.of (rels := arithRels p) (Sum.inl i) *
            (PresentedGroup.of (rels := arithRels p) (Sum.inr ()))⁻¹ *
            ((PresentedGroup.of (rels := arithRels p) (Sum.inl i)) ^ p)⁻¹) = 1 := by
        rw [hrel, map_one]
      simp only [map_mul, map_inv, map_pow] at hab
      let F := Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inr ()))
      let g := Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inl i))
      change F * g * F⁻¹ * (g ^ p)⁻¹ = 1 at hab
      have hcancel : F * g * F⁻¹ = g := by
        rw [mul_comm F g, mul_assoc, mul_inv_cancel, mul_one]
      rw [hcancel] at hab
      have hgp : g ^ p = g := (eq_of_mul_inv_eq_one hab).symm
      have hgp' : g ^ (p - 1) * g = 1 * g := by
        calc g ^ (p - 1) * g = g ^ ((p - 1) + 1) := (pow_succ g (p - 1)).symm
          _ = g ^ p := by rw [← hp1]
          _ = g := hgp
          _ = 1 * g := (one_mul g).symm
      exact mul_right_cancel hgp'
    have hfactor : ∀ i : Fin p,
        ∃ φ : Multiplicative (ZMod (p - 1)) →* Abelianization (ArithPi1 p),
          ∀ x : ZMod (p - 1),
            φ (Multiplicative.ofAdd x) =
              (Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inl i))) ^ x.val := by
      intro i
      let g := Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inl i))
      have hpow_i : g ^ (p - 1) = 1 := hgi_pow i
      let intHom : ℤ →+ Additive (Abelianization (ArithPi1 p)) :=
        { toFun := fun n => Additive.ofMul (g ^ n)
          map_zero' := by simp
          map_add' := fun a b => by
            change Additive.ofMul (g ^ (a + b)) = Additive.ofMul (g ^ a) + Additive.ofMul (g ^ b)
            rw [zpow_add]
            rfl }
      have hkill : intHom (p - 1 : ℕ) = 0 := by
        change Additive.ofMul (g ^ ((p - 1 : ℕ) : ℤ)) = 0
        rw [zpow_natCast, hpow_i]
        rfl
      let zmodHom : ZMod (p - 1) →+ Additive (Abelianization (ArithPi1 p)) :=
        ZMod.lift (p - 1) ⟨intHom, hkill⟩
      refine ⟨{ toFun := fun a => Additive.toMul (zmodHom (Multiplicative.toAdd a))
                map_one' := by simp
                map_mul' := fun a b => by simp [map_add] }, ?_⟩
      intro x
      change Additive.toMul (zmodHom x) = g ^ x.val
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      dsimp only [zmodHom]
      rw [← Int.cast_natCast (R := ZMod (p - 1)) x.val, ZMod.lift_coe]
      change g ^ ((x.val : ℕ) : ℤ) = g ^ x.val
      exact zpow_natCast g x.val
    let compHom : ∀ i : Fin p, Multiplicative (ZMod (p - 1)) →* Abelianization (ArithPi1 p) :=
      fun i => (hfactor i).choose
    have hcomp_spec : ∀ i : Fin p, ∀ x : ZMod (p - 1),
        compHom i (Multiplicative.ofAdd x) =
          (Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inl i))) ^ x.val :=
      fun i => (hfactor i).choose_spec
    let zHom : Multiplicative ℤ →* Abelianization (ArithPi1 p) :=
      { toFun := fun n =>
          (Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inr ()))) ^
            (Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun a b => by simp [zpow_add] }
    let vecHom : (Fin p → Multiplicative (ZMod (p - 1))) →* Abelianization (ArithPi1 p) :=
      { toFun := fun v => ∏ i : Fin p, compHom i (v i)
        map_one' := by simp
        map_mul' := fun u v => by
          simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }
    let inv : target →* Abelianization (ArithPi1 p) :=
      { toFun := fun t => zHom t.1 * vecHom t.2
        map_one' := by simp
        map_mul' := fun a b => by
          rw [Prod.fst_mul, Prod.snd_mul, zHom.map_mul, vecHom.map_mul]
          ac_rfl }
    have hfwd_of : ∀ s : Fin p ⊕ Unit,
        fwd (Abelianization.of (PresentedGroup.of (rels := arithRels p) s)) = genImg s := by
      intro s
      change (Abelianization.lift fwd0) (Abelianization.of (PresentedGroup.of (rels := arithRels p) s)) = genImg s
      rw [Abelianization.lift_apply_of]
      exact PresentedGroup.toGroup.of _
    have hfwd_inv : fwd.comp inv = MonoidHom.id target := by
      ext t
      · rcases t with ⟨n, v⟩
        change (fwd (zHom n * vecHom v)).1 = n
        rw [map_mul]
        have h1 : (fwd (zHom n)).1 = n := by
          change (fwd ((Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inr ()))) ^
            (Multiplicative.toAdd n))).1 = n
          rw [map_zpow, hfwd_of]
          change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd n) = n
          rw [ofAdd_one_zpow, ofAdd_toAdd]
        have h2 : (fwd (vecHom v)).1 = 1 := by
          change (fwd (∏ i : Fin p, compHom i (v i))).1 = 1
          rw [map_prod, Prod.fst_prod]
          have hterm : ∀ i : Fin p, (fwd (compHom i (v i))).1 = 1 := by
            intro i
            have hvi : v i = Multiplicative.ofAdd (Multiplicative.toAdd (v i)) := rfl
            rw [hvi, hcomp_spec i (Multiplicative.toAdd (v i)), map_pow, hfwd_of]
            change (1 : Multiplicative ℤ) ^ (Multiplicative.toAdd (v i)).val = 1
            exact one_pow _
          simp [hterm]
        change (fwd (zHom n)).1 * (fwd (vecHom v)).1 = n
        rw [h1, h2, mul_one]
      · rcases t with ⟨n, v⟩
        rename_i j
        change (fwd (zHom n * vecHom v)).2 j = v j
        rw [map_mul]
        have h1 : (fwd (zHom n)).2 j = 1 := by
          change (fwd ((Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inr ()))) ^
            (Multiplicative.toAdd n))).2 j = 1
          rw [map_zpow, hfwd_of]
          change ((1 : Fin p → Multiplicative (ZMod (p - 1))) ^ (Multiplicative.toAdd n)) j = 1
          rw [one_zpow]
          rfl
        have h2 : (fwd (vecHom v)).2 j = v j := by
          change (fwd (∏ i : Fin p, compHom i (v i))).2 j = v j
          rw [map_prod, Prod.snd_prod, Finset.prod_apply]
          have hterm : ∀ i : Fin p, (fwd (compHom i (v i))).2 j =
              (Pi.mulSingle i (v i) : Fin p → Multiplicative (ZMod (p - 1))) j := by
            intro i
            have h1 : (fwd (compHom i (v i))).2 j =
                (Pi.mulSingle i (v i) : Fin p → Multiplicative (ZMod (p - 1))) j := by
              have hvi : v i = Multiplicative.ofAdd (Multiplicative.toAdd (v i)) := rfl
              rw [hvi, hcomp_spec i (Multiplicative.toAdd (v i)), map_pow, hfwd_of]
              change ((Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p - 1))) :
                Fin p → Multiplicative (ZMod (p - 1))) j) ^
                (Multiplicative.toAdd (v i)).val =
                (Pi.mulSingle i (v i) : Fin p → Multiplicative (ZMod (p - 1))) j
              by_cases hij : j = i
              · subst hij
                simp only [Pi.mulSingle_eq_same]
                apply Multiplicative.toAdd.injective
                simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
              · simp [Pi.mulSingle_eq_of_ne hij]
            exact h1
          simp_rw [hterm]
          rw [Finset.prod_eq_single j]
          · simp
          · intro i _ hij
            simp [Pi.mulSingle_eq_of_ne hij.symm]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        change (fwd (zHom n)).2 j * (fwd (vecHom v)).2 j = v j
        rw [h1, h2, one_mul]
    have hinv_fwd : inv.comp fwd = MonoidHom.id (Abelianization (ArithPi1 p)) := by
      apply Abelianization.hom_ext
      apply presented_hom_ext
      intro s
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hfwd_of]
      rcases s with i | ⟨⟩
      · change zHom 1 * vecHom (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p - 1)))) =
          Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inl i))
        rw [zHom.map_one, one_mul]
        change ∏ j : Fin p, compHom j ((Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p - 1))) :
          Fin p → Multiplicative (ZMod (p - 1))) j) = _
        rw [Finset.prod_eq_single i]
        · rw [Pi.mulSingle_eq_same, hcomp_spec i 1]
          by_cases hp2 : p = 2
          · subst hp2
            have h1 : (Abelianization.of (PresentedGroup.of (rels := arithRels 2) (Sum.inl i))) = 1 := by
              simpa using hgi_pow i
            simp [h1]
          · have hval : (1 : ZMod (p - 1)).val = 1 := by
              have : Fact (1 < p - 1) := ⟨by omega⟩
              exact ZMod.val_one (p - 1)
            rw [hval, pow_one]
        · intro j _ hji
          rw [Pi.mulSingle_eq_of_ne hji, map_one]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · change zHom (Multiplicative.ofAdd (1 : ℤ)) * vecHom 1 =
          Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inr ()))
        rw [vecHom.map_one, mul_one]
        change (Abelianization.of (PresentedGroup.of (rels := arithRels p) (Sum.inr ()))) ^ (1 : ℤ) = _
        exact zpow_one _
    exact
      { toFun := fwd
        invFun := inv
        left_inv := fun x => DFunLike.congr_fun hinv_fwd x
        right_inv := fun y => DFunLike.congr_fun hfwd_inv y
        map_mul' := fwd.map_mul' }
  have hcop : Nat.Coprime p (p - 1) := by
    rw [hp1]
    simpa [Nat.add_comm] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p - 1))
  have hcop_pow : Nat.Coprime p ((p - 1) ^ p) := hcop.pow_right p
  have hbij : ∀ m : ℕ, Nat.Coprime p m →
      Function.Bijective (fun x : ZMod m => (p : ZMod m) * x) := by
    intro m hm
    have hunit : IsUnit (p : ZMod m) := (ZMod.isUnit_iff_coprime p m).mpr hm
    exact hunit.unit.mulLeft_bijective
  exact ⟨⟨hgeom⟩, ⟨harith⟩, hcop, hcop_pow, hbij⟩
