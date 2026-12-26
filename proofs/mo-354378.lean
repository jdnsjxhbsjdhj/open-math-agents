import OMAStatements.S_mo_354378

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_354378

namespace OMA.P_mo_354378

variable {k : Type} [CommRing k] {C D : CochainComplex k}

abbrev cls (C : CochainComplex k) (n : ℕ) := (coboundaries C n).mkQ

lemma zero0 (z : cocycles C 0) : cls C 0 z = 0 ↔ z.val = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [coboundaries, Submodule.mem_bot]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

lemma eqSucc {n : ℕ} (z w : cocycles C (n + 1)) :
    cls C (n + 1) z = cls C (n + 1) w ↔ ∃ a, C.d n a = z.val - w.val := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (∃ a, dToCocycles C n a = z - w) ↔ _
  exact exists_congr fun a => ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

lemma zeroSucc {n : ℕ} (z : cocycles C (n + 1)) :
    cls C (n + 1) z = 0 ↔ ∃ a, C.d n a = z.val := by
  simpa only [map_zero, Submodule.coe_zero, sub_zero] using eqSucc z 0

@[simp] lemma cm_cls (f : CochainMap C D) (n : ℕ) (z : cocycles C n) :
    cohomMap f n (cls C n z) = cls D n (cocyclesMap f n z) := rfl

variable (f : CochainMap C D)

def relZ {n : ℕ} (x : (C.obj n).carrier) (hx : C.d n x = 0) (h : f.map n x = 0) :
    cocycles (relComplex f) n :=
  ⟨⟨x, h⟩, Subtype.ext hx⟩

def dx {n : ℕ} (z : cocycles D n) (a : (C.obj n).carrier) (ha : f.map n a = z.val) :
    cocycles (relComplex f) (n + 1) :=
  relZ f (C.d n a) (C.d_comp_d n a) (by rw [f.comm, ha]; exact z.property)

lemma dx_eq {n : ℕ} {z w : cocycles D n} {a b : (C.obj n).carrier}
    (ha : f.map n a = z.val) (hb : f.map n b = w.val)
    (u : cocycles (relComplex f) (n + 1)) (hu : u.val.val = C.d n b)
    (h : z.val = w.val) :
    cls (relComplex f) (n + 1) (dx f z a ha) = cls (relComplex f) (n + 1) u := by
  apply (eqSucc _ _).2
  refine ⟨⟨a - b, by change f.map n (a - b) = 0; rw [map_sub, ha, hb, h, sub_self]⟩, ?_⟩
  apply Subtype.ext
  change C.d n (a - b) = C.d n a - u.val.val
  rw [map_sub, hu]

variable (s : ∀ n, Function.Surjective (f.map n))

noncomputable def connectingZ (n : ℕ) :
    cocycles D n →ₗ[k] Cohom (relComplex f) (n + 1) where
  toFun z := cls (relComplex f) (n + 1) (dx f z (s n z.val).choose (s n z.val).choose_spec)
  map_add' z w := by
    rw [← map_add]
    exact dx_eq f _ (show f.map n ((s n z.val).choose + (s n w.val).choose) = (z + w).val by
      rw [map_add, (s n z.val).choose_spec, (s n w.val).choose_spec]; rfl) _
      (by change C.d n _ + C.d n _ = C.d n (_ + _); rw [map_add]) rfl
  map_smul' c z := by
    rw [← map_smul]
    exact dx_eq f _ (show f.map n (c • (s n z.val).choose) = (c • z).val by
      rw [map_smul, (s n z.val).choose_spec]; rfl) _
      (by change c • C.d n _ = C.d n (c • _); rw [map_smul]) rfl

lemma connectingZ_apply {n : ℕ} (z : cocycles D n) (a : (C.obj n).carrier)
    (ha : f.map n a = z.val) :
    connectingZ f s n z = cls (relComplex f) (n + 1) (dx f z a ha) :=
  dx_eq f (s n z.val).choose_spec ha _ rfl rfl

noncomputable def connecting (n : ℕ) : Cohom D n →ₗ[k] Cohom (relComplex f) (n + 1) :=
  (coboundaries D n).liftQ (connectingZ f s n) (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      rintro z ⟨y, rfl⟩
      obtain ⟨a, ha⟩ := s n y
      rw [LinearMap.mem_ker, connectingZ_apply f s _ (C.d n a) (by
        change f.map (n + 1) (C.d n a) = D.d n y; rw [f.comm, ha])]
      apply (zeroSucc _).2
      exact ⟨0, by rw [map_zero]; exact Subtype.ext (C.d_comp_d n a).symm⟩)

lemma connecting_apply {n : ℕ} (z : cocycles D n) (a : (C.obj n).carrier)
    (ha : f.map n a = z.val) :
    connecting f s n (cls D n z) = cls (relComplex f) (n + 1) (dx f z a ha) :=
  connectingZ_apply f s z a ha

lemma incl_inj0 : Function.Injective (cohomMap (relIncl f) 0) := by
  apply (injective_iff_map_eq_zero _).2
  intro u hu
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
  exact (zero0 z).2 (Subtype.ext ((zero0 _).1 (by simpa only [cm_cls] using hu)))

lemma exact_middle (s : ∀ n, Function.Surjective (f.map n)) (n : ℕ) :
    LinearMap.ker (cohomMap f n) = LinearMap.range (cohomMap (relIncl f) n) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
  constructor
  · rw [cm_cls]
    cases n with
    | zero =>
      intro h
      exact ⟨cls _ _ (relZ f z.val z.property ((zero0 _).1 h)), rfl⟩
    | succ n =>
      intro h
      obtain ⟨y, hy⟩ := (zeroSucc _).1 h
      obtain ⟨a, ha⟩ := s n y
      have hz : C.d (n + 1) (z.val - C.d n a) = 0 := by
        rw [map_sub, C.d_comp_d, sub_zero]; exact z.property
      have hf : f.map (n + 1) (z.val - C.d n a) = 0 := by
        change D.d n y = f.map (n + 1) z.val at hy
        rw [map_sub, f.comm, ha, hy, sub_self]
      refine ⟨cls _ _ (relZ f _ hz hf), ?_⟩
      rw [cm_cls]
      exact (eqSucc _ _).2 ⟨-a, by change C.d n (-a) = z.val - C.d n a - z.val; rw [map_neg]; abel⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
    rw [← hv, cm_cls, cm_cls]
    have h : cocyclesMap f n (cocyclesMap (relIncl f) n w) = 0 :=
      Subtype.ext w.val.property
    rw [h, map_zero]

lemma exact_target (n : ℕ) :
    LinearMap.ker (connecting f s n) = LinearMap.range (cohomMap f n) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
  obtain ⟨a, ha⟩ := s n z.val
  rw [connecting_apply f s z a ha]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (zeroSucc _).1 h
    have hb' : C.d n b.val = C.d n a := congrArg Subtype.val hb
    have hz : C.d n (a - b.val) = 0 := by rw [map_sub, hb', sub_self]
    refine ⟨cls C n ⟨a - b.val, hz⟩, ?_⟩
    rw [cm_cls]
    congr 1
    apply Subtype.ext
    change f.map n (a - b.val) = z.val
    rw [map_sub, ha, show f.map n b.val = 0 from b.property, sub_zero]
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
    have he := connecting_apply f s (cocyclesMap f n w) w.val rfl
    rw [← cm_cls, hv, connecting_apply f s z a ha] at he
    rw [he]
    exact (zeroSucc _).2 ⟨0, by rw [map_zero]; exact Subtype.ext w.property.symm⟩

lemma exact_rel (n : ℕ) :
    LinearMap.ker (cohomMap (relIncl f) (n + 1)) = LinearMap.range (connecting f s n) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
  constructor
  · rw [cm_cls]
    intro h
    obtain ⟨a, ha⟩ := (zeroSucc _).1 h
    change C.d n a = z.val.val at ha
    have hz : D.d n (f.map n a) = 0 := by rw [← f.comm, ha]; exact z.val.property
    refine ⟨cls D n ⟨f.map n a, hz⟩, ?_⟩
    rw [connecting_apply f s _ a rfl]
    congr 1
    exact Subtype.ext (Subtype.ext ha)
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨a, ha⟩ := s n w.val
    rw [← hv, connecting_apply f s w a ha, cm_cls]
    exact (zeroSucc _).2 ⟨a, rfl⟩

lemma cohom_bij (s : ∀ n, Function.Surjective (f.map n)) (i : ∀ n, Function.Injective (f.map n)) :
    ∀ n, Function.Bijective (cohomMap f n) := by
  intro n
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro u hu
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    rw [cm_cls] at hu
    cases n with
    | zero => exact (zero0 _).2 (i 0 ((zero0 _).1 hu |>.trans (map_zero _).symm))
    | succ n =>
      obtain ⟨y, hy⟩ := (zeroSucc _).1 hu
      obtain ⟨a, ha⟩ := s n y
      exact (zeroSucc _).2 ⟨a, i _ (by change _ = f.map (n + 1) z.val; rw [f.comm, ha]; exact hy)⟩
  · intro u
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨a, ha⟩ := s n z.val
    have hz : C.d n a = 0 := i _ (by rw [map_zero, f.comm, ha]; exact z.property)
    exact ⟨cls C n ⟨a, hz⟩, congrArg (cls D n) (Subtype.ext ha)⟩

lemma fiber_bij (s : ∀ n, Function.Surjective (f.map n)) (n : ℕ) : Function.Bijective (cohomMap (fiberIncl f) n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro u hu
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    rw [cm_cls] at hu
    cases n with
    | zero => exact (zero0 _).2 (Subtype.ext ((zero0 _).1 hu))
    | succ n =>
      obtain ⟨p, hp⟩ := (zeroSucc _).1 hu
      cases n with
      | zero =>
        change (C.d 0 p, f.map 0 p) = (z.val.val, 0) at hp
        exact (zeroSucc _).2 ⟨⟨p, congrArg Prod.snd hp⟩, Subtype.ext (congrArg Prod.fst hp)⟩
      | succ n =>
        change (C.d (n + 1) p.1, f.map (n + 1) p.1 - D.d n p.2) = (z.val.val, 0) at hp
        obtain ⟨a, ha⟩ := s n p.2
        have hk : f.map (n + 1) (p.1 - C.d n a) = 0 := by
          rw [map_sub, f.comm, ha]; exact congrArg Prod.snd hp
        refine (zeroSucc _).2 ⟨⟨_, hk⟩, Subtype.ext ?_⟩
        change C.d (n + 1) (p.1 - C.d n a) = z.val.val
        rw [map_sub, C.d_comp_d, sub_zero]; exact congrArg Prod.fst hp
  · intro u
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    cases n with
    | zero =>
      have hz : (C.d 0 z.val, f.map 0 z.val) = (0, 0) := z.property
      exact ⟨cls _ _ (relZ f z.val (congrArg Prod.fst hz) (congrArg Prod.snd hz)), rfl⟩
    | succ n =>
      have hz : (C.d (n + 1) z.val.1, f.map (n + 1) z.val.1 - D.d n z.val.2) = (0, 0) :=
        z.property
      obtain ⟨a, ha⟩ := s n z.val.2
      have hd : C.d (n + 1) (z.val.1 - C.d n a) = 0 := by
        rw [map_sub, C.d_comp_d, sub_zero]; exact congrArg Prod.fst hz
      have hf : f.map (n + 1) (z.val.1 - C.d n a) = 0 := by
        rw [map_sub, f.comm, ha]; exact congrArg Prod.snd hz
      refine ⟨cls _ _ (relZ f _ hd hf), ?_⟩
      rw [cm_cls, eq_comm]
      apply (eqSucc _ _).2
      have hfst : z.val.1 - (z.val.1 - C.d n a) = C.d n a := by abel
      cases n with
      | zero =>
        exact ⟨a, Prod.ext hfst.symm (by change f.map 0 a = z.val.2 - 0; rw [sub_zero, ha])⟩
      | succ n =>
        refine ⟨(a, 0), Prod.ext hfst.symm ?_⟩
        change f.map (n + 1) a - D.d n 0 = z.val.2 - 0
        rw [map_zero, ha]

end OMA.P_mo_354378

open OMA.P_mo_354378

theorem OMA.solution : type_of% @OMA.S_mo_354378.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ I ΩA ΩQ q
    refine ⟨fun n => ⟨(LinearMap.ker _).injective_subtype, q.surj n, Submodule.range_subtype _⟩,
      fun a => ?_, ?_, fun a b ha hda hdb => ⟨I.mul_mem_right b ha, ?_⟩⟩
    · change q.toCochainMap.map 0 a = 0 ↔ a ∈ I
      rw [q.deg0_mk]
      exact Ideal.Quotient.eq_zero_iff_mem
    · have h := ΩA.leibniz 1 1
      rw [one_mul, one_smul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    · simp [ΩA.leibniz, hda, hdb]
  · intro k A _ _ _ I ΩA ΩQ q
    exact ⟨connecting q.toCochainMap q.surj, incl_inj0 _, fun n =>
      ⟨exact_middle _ q.surj n, exact_target _ q.surj n, exact_rel _ q.surj n⟩⟩
  · intro k A _ _ _ I ΩA ΩQ q n
    exact fiber_bij _ q.surj n
  · intro k A _ _ _ I ΩA ΩQ q
    let f := q.toCochainMap
    constructor
    · intro h
      exact cohom_bij (relIncl f) (fun n x => ⟨⟨x, (h n).allEq _ _⟩, rfl⟩)
        (fun n => (LinearMap.ker (f.map n)).injective_subtype)
    · intro h n
      have carrier : Subsingleton ((relComplex f).obj n).carrier :=
        ⟨fun a b => Subtype.ext (h n (a.property.trans b.property.symm))⟩
      refine ⟨⟨fun a b => ?_⟩, cohom_bij f q.surj h n⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
      exact congrArg (cls _ _) (Subtype.ext (carrier.allEq x.val y.val))
