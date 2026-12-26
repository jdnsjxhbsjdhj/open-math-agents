import OMAStatements.S_mo_385131

open CategoryTheory Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_385131.main := by
  refine ⟨?_, ?_⟩
  · intro G _ F
    let A : MulAction G G :=
      { smul := fun g x => g * x * (F g)⁻¹
        one_smul := fun x => by
          change 1 * x * (F 1)⁻¹ = x
          simp
        mul_smul := fun a b x => by
          change a * b * x * (F (a * b))⁻¹ = a * (b * x * (F b)⁻¹) * (F a)⁻¹
          simp [mul_assoc] }
    have hs : ∀ g x : G, A.smul g x = g * x * (F g)⁻¹ := fun _ _ => rfl
    have trans_iff : (∀ x : G, ∃ g : G, A.smul g 1 = x) ↔ Function.Surjective (fun g : G => g⁻¹ * F g) := by
      constructor
      · intro h x
        obtain ⟨g, hg⟩ := h x
        rw [hs, mul_one] at hg
        exact ⟨g⁻¹, by simpa using hg⟩
      · intro h x
        obtain ⟨g, hg⟩ := h x
        refine ⟨g⁻¹, ?_⟩
        rw [hs, mul_one, map_inv, inv_inv]
        exact hg
    refine ⟨A, hs, trans_iff, fun hL C _ => ?_⟩
    have tr := trans_iff.2 hL
    let base : @ActionCategory G _ G A := by
      letI := A
      exact ((1 : G) : ActionCategory G G)
    have fix : ∀ h : F.eqLocus (MonoidHom.id G), A.smul (h : G) (1 : G) = 1 := by
      intro h
      have e : F h.1 = h.1 := h.2
      rw [hs, e, mul_one, mul_inv_cancel]
    let Φ : SingleObj (F.eqLocus (MonoidHom.id G)) ⥤ @ActionCategory G _ G A :=
      { obj := fun _ => base
        map := fun h => ⟨(h : F.eqLocus (MonoidHom.id G)).1, fix h⟩
        map_id := fun _ => Subtype.ext rfl
        map_comp := fun _ _ => Subtype.ext rfl }
    have : Φ.Faithful := ⟨fun {X Y} a b h => by
      have h' := congrArg (fun f : base ⟶ base => (f.1 : G)) h
      exact Subtype.ext h'⟩
    have : Φ.Full := ⟨fun {X Y} f => by
      have h1 : A.smul f.1 (1 : G) = 1 := f.2
      rw [hs, mul_one, mul_inv_eq_one] at h1
      exact ⟨⟨f.1, h1.symm⟩, Subtype.ext rfl⟩⟩
    have : Φ.EssSurj := ⟨fun Y => by
      letI := A
      obtain ⟨g, hg⟩ := tr Y.back
      let f : base ⟶ Y := ⟨g, hg⟩
      exact ⟨SingleObj.star _, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩⟩
    have : Φ.IsEquivalence := { }
    exact ⟨(Φ.asEquivalence.congrLeft (E := C)).symm⟩
  · intro K _ _ q hq
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · have hd : (X ^ q - X - C a : K[X]).degree ≠ 0 := by
        have h1 : (X ^ q - X - C a : K[X]).degree = q := by
          have hX : (X + C a : K[X]).degree < (X ^ q : K[X]).degree := by
            rw [degree_X_add_C, degree_X_pow]
            exact_mod_cast hq
          rw [sub_sub, degree_sub_eq_left_of_degree_lt hX, degree_X_pow]
        rw [h1]
        exact_mod_cast (by omega : q ≠ 0)
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hd
      refine ⟨t, ?_⟩
      have : t ^ q - t - a = 0 := by simpa using ht
      exact sub_eq_zero.1 this
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < q - 1 by omega)
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega)] at ht
        exact ha ht.symm
      refine ⟨t, ht0, ?_⟩
      have : t ^ q = t * a := by
        rw [← ht, ← pow_succ']
        congr 1
        omega
      rw [this, inv_mul_cancel_left₀ ht0]
