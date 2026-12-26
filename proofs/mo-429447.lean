import OMAStatements.S_mo_429447

open OMA.S_mo_429447

namespace OMA.P_mo_429447
open OMA.S_mo_429447

section Alg
variable {R : CommRing}

theorem add_zero' (M : RMod R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm]; exact M.zero_add x

theorem add_right_neg' (M : RMod R) (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm]; exact M.add_left_neg x

theorem add_left_cancel' (M : RMod R) {x y z : M.Carrier} (h : M.add x y = M.add x z) :
    y = z := by
  have h2 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
  exact h2

theorem map_zero' {M N : RMod R} (f : RLinearMap M N) : f.toFun M.zero = N.zero := by
  have h : f.toFun (M.add M.zero M.zero) = N.add (f.toFun M.zero) (f.toFun M.zero) :=
    f.map_add _ _
  rw [M.zero_add] at h
  apply add_left_cancel' N (x := f.toFun M.zero)
  rw [← h, add_zero']

theorem neg_unique' (M : RMod R) {x y : M.Carrier} (h : M.add x y = M.zero) : y = M.neg x := by
  apply add_left_cancel' M (x := x); rw [h, add_right_neg']

theorem neg_zero' (M : RMod R) : M.neg M.zero = M.zero :=
  (neg_unique' M (M.zero_add M.zero)).symm

theorem map_neg' {M N : RMod R} (f : RLinearMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply neg_unique'; rw [← f.map_add, add_right_neg', map_zero']

theorem smul_zero' (M : RMod R) (r : R.Carrier) : M.smul r M.zero = M.zero := by
  have h : M.smul r (M.add M.zero M.zero) = M.add (M.smul r M.zero) (M.smul r M.zero) :=
    M.smul_add _ _ _
  rw [M.zero_add] at h
  apply add_left_cancel' M (x := M.smul r M.zero)
  rw [← h, add_zero']

theorem neg_add' (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm; apply neg_unique'
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y, M.add_assoc, add_right_neg', add_zero',
    add_right_neg']

theorem add4' (M : RMod R) (p q r s : M.Carrier) :
    M.add (M.add p q) (M.add r s) = M.add (M.add p r) (M.add q s) := by
  rw [M.add_assoc, ← M.add_assoc q, M.add_comm q r, M.add_assoc, ← M.add_assoc p]

/-- kernel submodule -/
def kerMod {M N : RMod R} (f : RLinearMap M N) : RMod R where
  Carrier := {x : M.Carrier // f.toFun x = N.zero}
  zero := ⟨M.zero, map_zero' f⟩
  add x y := ⟨M.add x.1 y.1, by rw [f.map_add, x.2, y.2, N.zero_add]⟩
  neg x := ⟨M.neg x.1, by rw [map_neg', x.2, neg_zero']⟩
  smul r x := ⟨M.smul r x.1, by rw [f.map_smul, x.2, smul_zero']⟩
  add_assoc x y z := Subtype.ext (M.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (M.zero_add x.1)
  add_comm x y := Subtype.ext (M.add_comm x.1 y.1)
  add_left_neg x := Subtype.ext (M.add_left_neg x.1)
  one_smul x := Subtype.ext (M.one_smul x.1)
  mul_smul r s x := Subtype.ext (M.mul_smul r s x.1)
  smul_add r x y := Subtype.ext (M.smul_add r x.1 y.1)
  add_smul r s x := Subtype.ext (M.add_smul r s x.1)

def kerRestr {M N M' N' : RMod R} {f : RLinearMap M N} {f' : RLinearMap M' N'}
    (φ : RLinearMap M M') (hφ : ∀ x, f.toFun x = N.zero → f'.toFun (φ.toFun x) = N'.zero) :
    RLinearMap (kerMod f) (kerMod f') where
  toFun x := ⟨φ.toFun x.1, hφ x.1 x.2⟩
  map_add x y := Subtype.ext (φ.map_add x.1 y.1)
  map_smul r x := Subtype.ext (φ.map_smul r x.1)

@[simp] theorem kerRestr_val {M N M' N' : RMod R} {f : RLinearMap M N} {f' : RLinearMap M' N'}
    (φ : RLinearMap M M') (hφ : ∀ x, f.toFun x = N.zero → f'.toFun (φ.toFun x) = N'.zero)
    (x : (kerMod f).Carrier) : ((kerRestr φ hφ).toFun x).1 = φ.toFun x.1 := rfl

/-- cokernel quotient module -/
def cokSetoid {M N : RMod R} (f : RLinearMap M N) : Setoid N.Carrier where
  r b b' := ∃ a, b = N.add b' (f.toFun a)
  iseqv :=
    { refl := fun b => ⟨M.zero, by rw [map_zero', add_zero']⟩
      symm := fun {b b'} h => by
        obtain ⟨a, h⟩ := h
        exact ⟨M.neg a, by rw [h, map_neg', N.add_assoc, add_right_neg', add_zero']⟩
      trans := fun {b b' b''} h h' => by
        obtain ⟨a, h⟩ := h
        obtain ⟨a', h'⟩ := h'
        exact ⟨M.add a' a, by rw [h, h', f.map_add, N.add_assoc]⟩ }

theorem cok_sound {M N : RMod R} (f : RLinearMap M N) {b b' : N.Carrier} (a : M.Carrier)
    (h : b = N.add b' (f.toFun a)) :
    (Quotient.mk (cokSetoid f) b) = Quotient.mk (cokSetoid f) b' :=
  Quotient.sound ⟨a, h⟩

def cokMod {M N : RMod R} (f : RLinearMap M N) : RMod R where
  Carrier := Quotient (cokSetoid f)
  zero := Quotient.mk _ N.zero
  add := Quotient.lift₂ (fun b c => Quotient.mk (cokSetoid f) (N.add b c))
    (fun b1 c1 b2 c2 h1 h2 => by
      obtain ⟨a1, h1⟩ := h1
      obtain ⟨a2, h2⟩ := h2
      exact cok_sound f (M.add a1 a2) (by rw [h1, h2, f.map_add, add4']))
  neg := Quotient.lift (fun b => Quotient.mk (cokSetoid f) (N.neg b))
    (fun b b' h => by
      obtain ⟨a, h⟩ := h
      exact cok_sound f (M.neg a) (by rw [h, neg_add', map_neg']))
  smul r := Quotient.lift (fun b => Quotient.mk (cokSetoid f) (N.smul r b))
    (fun b b' h => by
      obtain ⟨a, h⟩ := h
      exact cok_sound f (M.smul r a) (by rw [h, N.smul_add, f.map_smul]))
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c =>
    congrArg (Quotient.mk _) (N.add_assoc a b c)
  zero_add x := Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (N.zero_add a)
  add_comm x y := Quotient.inductionOn₂ x y fun a b => congrArg (Quotient.mk _) (N.add_comm a b)
  add_left_neg x := Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (N.add_left_neg a)
  one_smul x := Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (N.one_smul a)
  mul_smul r s x := Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (N.mul_smul r s a)
  smul_add r x y := Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk _) (N.smul_add r a b)
  add_smul r s x := Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (N.add_smul r s a)

def cokInd {M N M' N' : RMod R} {f : RLinearMap M N} {f' : RLinearMap M' N'}
    (φ : RLinearMap N N') (hφ : ∀ a, ∃ a', φ.toFun (f.toFun a) = f'.toFun a') :
    RLinearMap (cokMod f) (cokMod f') where
  toFun := Quotient.lift (fun b => Quotient.mk (cokSetoid f') (φ.toFun b))
    (fun b b' h => by
      obtain ⟨a, h⟩ := h
      obtain ⟨a', h'⟩ := hφ a
      exact cok_sound f' a' (by rw [h, φ.map_add, h']))
  map_add x y := Quotient.inductionOn₂ x y fun b c => congrArg (Quotient.mk _) (φ.map_add b c)
  map_smul r x := Quotient.inductionOn x fun b => congrArg (Quotient.mk _) (φ.map_smul r b)

@[simp] theorem cokInd_mk {M N M' N' : RMod R} {f : RLinearMap M N} {f' : RLinearMap M' N'}
    (φ : RLinearMap N N') (hφ : ∀ a, ∃ a', φ.toFun (f.toFun a) = f'.toFun a') (b : N.Carrier) :
    (cokInd φ hφ).toFun (Quotient.mk (cokSetoid f) b) = Quotient.mk (cokSetoid f') (φ.toFun b) :=
  rfl

end Alg

section GGM
variable {R : CommRing} {n : Nat}

theorem mor_inv0 {A B : PervGGM R n} (f : PervGGMMor A B) (I : CubeIdx n) (i : Fin n)
    (x : (A.stalk (cubeSet I i false)).Carrier) :
    (f.comp (cubeSet I i false)).toFun ((A.invMon0 I i).toFun x) =
      (B.invMon0 I i).toFun ((f.comp (cubeSet I i false)).toFun x) := by
  rw [← B.mon0_left I i ((f.comp (cubeSet I i false)).toFun ((A.invMon0 I i).toFun x))]
  rw [← f.comm_can, ← f.comm_var, ← (f.comp _).map_add, A.mon0_right]

theorem mor_inv1 {A B : PervGGM R n} (f : PervGGMMor A B) (I : CubeIdx n) (i : Fin n)
    (y : (A.stalk (cubeSet I i true)).Carrier) :
    (f.comp (cubeSet I i true)).toFun ((A.invMon1 I i).toFun y) =
      (B.invMon1 I i).toFun ((f.comp (cubeSet I i true)).toFun y) := by
  rw [← B.mon1_left I i ((f.comp (cubeSet I i true)).toFun ((A.invMon1 I i).toFun y))]
  rw [← f.comm_var, ← f.comm_can, ← (f.comp _).map_add, A.mon1_right]

@[simp] theorem kerCast {A B : PervGGM R n} (f : PervGGMMor A B) {P Q : CubeIdx n} (e : P = Q)
    (y : (kerMod (f.comp P)).Carrier) :
    (@Eq.rec (CubeIdx n) P (fun x _ => (kerMod (f.comp x)).Carrier) y Q e).1 =
      @Eq.rec (CubeIdx n) P (fun x _ => (A.stalk x).Carrier) y.1 Q e := by
  subst e; rfl

@[simp] theorem cokCast {A B : PervGGM R n} (f : PervGGMMor A B) {P Q : CubeIdx n} (e : P = Q)
    (b : (B.stalk P).Carrier) :
    (@Eq.rec (CubeIdx n) P (fun x _ => (cokMod (f.comp x)).Carrier)
      (Quotient.mk (cokSetoid (f.comp P)) b) Q e) =
      Quotient.mk (cokSetoid (f.comp Q)) (@Eq.rec (CubeIdx n) P (fun x _ => (B.stalk x).Carrier) b Q e) := by
  subst e; rfl

def kerObj {A B : PervGGM R n} (f : PervGGMMor A B) : PervGGM R n where
  stalk I := kerMod (f.comp I)
  can I i := kerRestr (A.can I i) (fun x hx => by rw [f.comm_can, hx, map_zero'])
  var I i := kerRestr (A.var I i) (fun x hx => by rw [f.comm_var, hx, map_zero'])
  can_congr I J i h0 h1 x := by
    apply Subtype.ext
    simp only [kerCast, kerRestr_val]
    exact A.can_congr I J i h0 h1 x.1
  var_congr I J i h1 h0 x := by
    apply Subtype.ext
    simp only [kerCast, kerRestr_val]
    exact A.var_congr I J i h1 h0 x.1
  invMon0 I i := kerRestr (A.invMon0 I i) (fun x hx => by rw [mor_inv0, hx, map_zero'])
  invMon1 I i := kerRestr (A.invMon1 I i) (fun x hx => by rw [mor_inv1, hx, map_zero'])
  mon0_left I i x := Subtype.ext (A.mon0_left I i x.1)
  mon0_right I i x := Subtype.ext (A.mon0_right I i x.1)
  mon1_left I i x := Subtype.ext (A.mon1_left I i x.1)
  mon1_right I i x := Subtype.ext (A.mon1_right I i x.1)
  can_can_comm I i j hij h00 h01 h10 h11 x := by
    apply Subtype.ext
    simp only [kerCast, kerRestr_val]
    exact A.can_can_comm I i j hij h00 h01 h10 h11 x.1
  var_var_comm I i j hij h11 h10 h01 h00 x := by
    apply Subtype.ext
    simp only [kerCast, kerRestr_val]
    exact A.var_var_comm I i j hij h11 h10 h01 h00 x.1
  can_var_comm I i j hij h01 h00 h11 h10 x := by
    apply Subtype.ext
    simp only [kerCast, kerRestr_val]
    exact A.can_var_comm I i j hij h01 h00 h11 h10 x.1

def kerι {A B : PervGGM R n} (f : PervGGMMor A B) : PervGGMMor (kerObj f) A where
  comp I := ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩
  comm_can _ _ _ := rfl
  comm_var _ _ _ := rfl

theorem kerι_isKer {A B : PervGGM R n} (f : PervGGMMor A B) : IsKernelGGM f (kerObj f) (kerι f) :=
  fun _ => ⟨fun _ _ h => Subtype.ext h, fun a => ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩⟩

def cokObj {A B : PervGGM R n} (f : PervGGMMor A B) : PervGGM R n where
  stalk I := cokMod (f.comp I)
  can I i := cokInd (B.can I i) (fun a => ⟨(A.can I i).toFun a, (f.comm_can I i a).symm⟩)
  var I i := cokInd (B.var I i) (fun a => ⟨(A.var I i).toFun a, (f.comm_var I i a).symm⟩)
  can_congr I J i h0 h1 x := by
    refine Quotient.inductionOn x (fun b => ?_)
    simp only [cokCast, cokInd_mk]
    exact congrArg (Quotient.mk _) (B.can_congr I J i h0 h1 b)
  var_congr I J i h1 h0 x := by
    refine Quotient.inductionOn x (fun b => ?_)
    simp only [cokCast, cokInd_mk]
    exact congrArg (Quotient.mk _) (B.var_congr I J i h1 h0 b)
  invMon0 I i := cokInd (B.invMon0 I i)
    (fun a => ⟨(A.invMon0 I i).toFun a, (mor_inv0 f I i a).symm⟩)
  invMon1 I i := cokInd (B.invMon1 I i)
    (fun a => ⟨(A.invMon1 I i).toFun a, (mor_inv1 f I i a).symm⟩)
  mon0_left I i x := Quotient.inductionOn x fun b => congrArg (Quotient.mk _) (B.mon0_left I i b)
  mon0_right I i x := Quotient.inductionOn x fun b => congrArg (Quotient.mk _) (B.mon0_right I i b)
  mon1_left I i x := Quotient.inductionOn x fun b => congrArg (Quotient.mk _) (B.mon1_left I i b)
  mon1_right I i x := Quotient.inductionOn x fun b => congrArg (Quotient.mk _) (B.mon1_right I i b)
  can_can_comm I i j hij h00 h01 h10 h11 x := by
    refine Quotient.inductionOn x (fun b => ?_)
    simp only [cokCast, cokInd_mk]
    exact congrArg (Quotient.mk _) (B.can_can_comm I i j hij h00 h01 h10 h11 b)
  var_var_comm I i j hij h11 h10 h01 h00 x := by
    refine Quotient.inductionOn x (fun b => ?_)
    simp only [cokCast, cokInd_mk]
    exact congrArg (Quotient.mk _) (B.var_var_comm I i j hij h11 h10 h01 h00 b)
  can_var_comm I i j hij h01 h00 h11 h10 x := by
    refine Quotient.inductionOn x (fun b => ?_)
    simp only [cokCast, cokInd_mk]
    exact congrArg (Quotient.mk _) (B.can_var_comm I i j hij h01 h00 h11 h10 b)

def cokπ {A B : PervGGM R n} (f : PervGGMMor A B) : PervGGMMor B (cokObj f) where
  comp I := ⟨fun b => Quotient.mk (cokSetoid (f.comp I)) b, fun _ _ => rfl, fun _ _ => rfl⟩
  comm_can _ _ _ := rfl
  comm_var _ _ _ := rfl

theorem cokπ_isCok {A B : PervGGM R n} (f : PervGGMMor A B) :
    IsCokernelGGM f (cokObj f) (cokπ f) := by
  intro I
  refine ⟨fun q => Quotient.inductionOn q (fun b => ⟨b, rfl⟩), fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, ha⟩ := Quotient.exact h
    exact ⟨a, by rw [ha, (B.stalk I).zero_add]⟩
  · obtain ⟨a, ha⟩ := h
    exact cok_sound (f.comp I) a (by rw [(B.stalk I).zero_add, ha])

theorem ses_iff {A B C : PervGGM R n} (f : PervGGMMor A B) (g : PervGGMMor B C)
    (h : IsShortExactGGM f g) :
    IsLocalSystemGGM B ↔ (IsLocalSystemGGM A ∧ IsLocalSystemGGM C) := by
  constructor
  · intro hB
    refine ⟨fun I hI a => ?_, fun I hI c => ?_⟩
    · exact (h I).1 _ _ ((hB I hI _).trans ((hB I hI _).symm))
    · obtain ⟨b, rfl⟩ := (h I).2.1 c
      rw [hB I hI b, map_zero']
  · rintro ⟨hA, hC⟩ I hI b
    obtain ⟨a, rfl⟩ := ((h I).2.2 b).1 (hC I hI _)
    rw [hA I hI a, map_zero']

theorem kc_loc {A B : PervGGM R n} (f : PervGGMMor A B)
    (K : PervGGM R n) (ι : PervGGMMor K A) (Q : PervGGM R n) (π : PervGGMMor B Q)
    (hA : IsLocalSystemGGM A) (hB : IsLocalSystemGGM B)
    (hK : IsKernelGGM f K ι) (hQ : IsCokernelGGM f Q π) :
    IsLocalSystemGGM K ∧ IsLocalSystemGGM Q := by
  refine ⟨fun I hI k => ?_, fun I hI q => ?_⟩
  · exact (hK I).1 _ _ ((hA I hI _).trans (map_zero' _).symm)
  · obtain ⟨b, rfl⟩ := (hQ I).1 q
    rw [hB I hI b, map_zero']

theorem triv_mon {M : PervGGM R n} (h : IsLocalSystemGGM M) : HasTrivialMonodromy M := by
  intro i x
  have hne : cubeSet (cubeEmpty n) i true ≠ cubeEmpty n := by
    intro e; have := congrFun e i; simp [cubeSet, cubeEmpty] at this
  rw [h _ hne ((M.can (cubeEmpty n) i).toFun x), map_zero', add_zero']

end GGM

section KS

theorem hart (K : KSContext) {S L HB : K.ShObj} (α : K.ShHom S L) (p : K.ShHom L HB)
    (hk : K.IsKerOf α p) (hL : K.IsLocSys L) (hmono : K.IsMono (K.eta HB)) : K.IsLocSys S := by
  obtain ⟨inv, hi1, hi2⟩ := K.hartogs_iso L hL
  have hαm : K.IsMono α := K.ker_mono hk
  apply K.hartogs_sub_loc α hL hαm
  have hz : K.sComp p (K.sComp inv (K.jPushMor α)) = K.sZero _ _ := by
    apply K.mono_cancel hmono
    rw [K.sComp_zero, ← K.sComp_assoc, ← K.eta_nat, K.sComp_assoc, ← K.sComp_assoc (K.eta L), hi2,
      K.sId_comp, ← K.jPush_comp, K.ker_comp_zero hk, K.jPush_zero]
  obtain ⟨γ, hγ⟩ := K.ker_lift _ hk hz
  refine ⟨γ, ?_, ?_⟩
  · apply K.mono_cancel hαm
    rw [← K.sComp_assoc, hγ, K.sComp_assoc, K.eta_nat, ← K.sComp_assoc, hi1, K.sId_comp,
      K.sComp_id]
  · apply K.mono_cancel (K.jPush_mono hαm)
    rw [← K.sComp_assoc, K.eta_nat, K.sComp_assoc, hγ, ← K.sComp_assoc, hi2, K.sId_comp,
      K.sComp_id]

theorem part2 (K : KSContext) :
      (∀ (L1 L2 : K.ShObj) (E : K.DObj)
        (f : K.DHom (K.locObj L1) E) (g : K.DHom E (K.locObj L2))
        (h : K.DHom (K.locObj L2) (K.shift (K.locObj L1))),
        K.DistTri f g h → K.IsLocSys L1 → K.IsLocSys L2 → K.IsInLoc E) ∧
      (∀ (A B : K.DObj) (L : K.ShObj)
        (f : K.DHom A (K.locObj L)) (g : K.DHom (K.locObj L) B)
        (h : K.DHom B (K.shift A)),
        K.DistTri f g h → K.InPerv A → K.InPerv B → K.IsLocSys L →
        K.IsInLoc A ∧ K.IsInLoc B) := by
  constructor
  · intro L1 L2 E f g h hT h1 h2
    obtain ⟨hk, hex⟩ := K.les_ext_loc hT h1 h2
    have hloc : K.IsLocSys (K.H (-K.dimX) E) := K.isLocSys_ext _ _ h1 h2 hex
    obtain ⟨φ, ψ, e1, e2⟩ := K.iso_locObj_of_concentrated E hloc hk
    exact ⟨_, hloc, φ, ψ, e1, e2⟩
  · intro A B L f g h hT hA hB hL
    have hker := K.les_perv_bot hT hA.1 hB.1
    have hSA : K.IsLocSys (K.H (-K.dimX) A) := hart K _ _ hker hL (K.cosupport_eta_mono B hB.2)
    obtain ⟨C, LB, u, q1, h1, q2, h2, hLB, hT1, hT2, hC, hz⟩ :=
      K.trunc_and_purity f hA.1 hA.2 hL hSA
    obtain ⟨c, lb, bsc, hT3⟩ := K.octahedral hT1 hT2 hT
    have hc := hz c
    subst hc
    obtain ⟨⟨s, hs⟩, hiso⟩ := K.split_zero hT3
    have hle : K.InPervLE 0 (K.shift C) := K.perv_retract_le bsc s hs hB.1
    have hid : K.dId C = K.dZero C C := K.perv_ortho C (K.perv_shift_le C hle) hC
    obtain ⟨gInv, hg1, hg2⟩ := hiso hid
    obtain ⟨fInv, hf1, hf2⟩ := K.iso_of_zero_cone hT1 hid
    exact ⟨⟨_, hSA, fInv, u, hf2, hf1⟩, ⟨LB, hLB, gInv, lb, hg2, hg1⟩⟩

end KS

section P3

def evB (N : Nat) : freeInfZMod.Carrier → Int :=
  Quotient.lift (fun a : FinSuppZ => a.val N) (fun _ _ h => h N)

theorem evB_add (N : Nat) (x y : freeInfZMod.Carrier) :
    evB N (freeInfZMod.add x y) = evB N x + evB N y :=
  Quotient.inductionOn₂ x y fun _ _ => rfl

theorem evB_smul (N : Nat) (r : Int) (x : freeInfZMod.Carrier) :
    evB N (freeInfZMod.smul r x) = r * evB N x :=
  Quotient.inductionOn x fun _ => rfl

theorem evB_bnd (x : freeInfZMod.Carrier) : ∃ N, ∀ k, N ≤ k → evB k x = 0 :=
  Quotient.inductionOn x fun a => ⟨a.bound, a.vanish⟩

theorem evB_bndList (l : List freeInfZMod.Carrier) :
    ∃ N, ∀ g ∈ l, ∀ k, N ≤ k → evB k g = 0 := by
  induction l with
  | nil => exact ⟨0, fun g hg => absurd hg (List.not_mem_nil)⟩
  | cons g l ih =>
    obtain ⟨N1, h1⟩ := evB_bnd g
    obtain ⟨N2, h2⟩ := ih
    refine ⟨max N1 N2, fun x hx k hk => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
    · exact h2 x hx k (Nat.le_trans (Nat.le_max_right _ _) hk)

theorem evB_combo (N : Nat) (gs : List freeInfZMod.Carrier) (h : ∀ g ∈ gs, evB N g = 0) :
    ∀ cs : List Int,
      evB N ((List.zipWith freeInfZMod.smul cs gs).foldr freeInfZMod.add freeInfZMod.zero) = 0 := by
  induction gs with
  | nil => intro cs; cases cs <;> rfl
  | cons g gs ih =>
    intro cs
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.foldr_cons]
      rw [evB_add, evB_smul, h g (List.mem_cons_self ..),
        ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) cs]
      simp

theorem notFG : ¬ freeInfZMod.IsFinitelyGenerated := by
  rintro ⟨gens, hg⟩
  obtain ⟨N, hN⟩ := evB_bndList gens
  let e : freeInfZMod.Carrier := Quotient.mk finSuppZSetoid
    ⟨fun k => if k = N then 1 else 0, N + 1, fun k hk => by
      show (if k = N then (1 : Int) else 0) = 0
      rw [if_neg (by omega)]⟩
  obtain ⟨cs, _, he⟩ := hg e
  have h0 := congrArg (evB N) he
  rw [evB_combo N gens (fun g hg => hN g hg N (Nat.le_refl _)) cs] at h0
  have h1 : evB N e = 1 := by
    show (if N = N then (1 : Int) else 0) = 1
    rw [if_pos rfl]
  rw [h1] at h0
  exact absurd h0 (by decide)

theorem ne_empty1 : (fun _ : Fin 1 => true) ≠ cubeEmpty 1 :=
  fun h => absurd (congrFun h ⟨0, Nat.zero_lt_one⟩) (by decide)

theorem loc1 {R : CommRing} (M : PervGGM R 1) (h : (M.stalk (fun _ => true)).IsZero) :
    IsLocalSystemGGM M := by
  intro I hI
  have hI' : I = fun _ => true := by
    funext j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := j.2; omega)
    subst hj
    cases hI0 : I ⟨0, Nat.zero_lt_one⟩
    · exact absurd (funext fun k => by
        have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.2; omega)
        subst hk; exact hI0) hI
    · rfl
  subst hI'
  exact h

theorem nonloc1 {R : CommRing} (M : PervGGM R 1) (x : (M.stalk (fun _ => true)).Carrier)
    (hx : x ≠ (M.stalk (fun _ => true)).zero) : ¬ IsLocalSystemGGM M :=
  fun h => hx (h _ ne_empty1 x)

def bmap {R : CommRing} {Ψ Φ Ψ' Φ' : RMod R} (fΨ : RLinearMap Ψ Ψ') (fΦ : RLinearMap Φ Φ') :
    (b : Bool) → RLinearMap (if b = true then Φ else Ψ) (if b = true then Φ' else Ψ')
  | true => fΦ
  | false => fΨ

theorem bses {R : CommRing} {Ψ Φ Ψ' Φ' Ψ'' Φ'' : RMod R}
    (fΨ : RLinearMap Ψ Ψ') (fΦ : RLinearMap Φ Φ') (gΨ : RLinearMap Ψ' Ψ'') (gΦ : RLinearMap Φ' Φ'')
    (hΨ : IsShortExactMod fΨ gΨ) (hΦ : IsShortExactMod fΦ gΦ) (b : Bool) :
    IsShortExactMod (bmap fΨ fΦ b) (bmap gΨ gΦ b) := by
  cases b
  · exact hΨ
  · exact hΦ

def zToInt : RLinearMap (zeroRMod intRing) intMod :=
  ⟨fun _ => 0, fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩

def intToZ : RLinearMap intMod (zeroRMod intRing) :=
  ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩

def inl2 : RLinearMap intMod int2Mod :=
  ⟨fun a => (a, 0), fun _ _ => rfl, fun r _ => Prod.ext rfl (Int.mul_zero r).symm⟩

def snd2 : RLinearMap int2Mod intMod :=
  ⟨fun p => p.2, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ses_zid : IsShortExactMod zToInt (RLinearMap.id intMod) :=
  ⟨fun _ _ _ => rfl, fun z => ⟨z, rfl⟩,
    fun y => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩⟩

theorem ses_idz : IsShortExactMod (RLinearMap.id intMod) intToZ :=
  ⟨fun _ _ h => h, fun _ => ⟨0, rfl⟩, fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩⟩

theorem ses_2 : IsShortExactMod inl2 snd2 :=
  ⟨fun _ _ h => congrArg Prod.fst h, fun z => ⟨(0, z), rfl⟩,
    fun p => ⟨fun h => ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨x, h⟩ => by subst h; rfl⟩⟩

def f1 : PervGGMMor skyZPerv jShriekZPerv where
  comp I := bmap zToInt (RLinearMap.id intMod) (I ⟨0, Nat.zero_lt_one⟩)
  comm_can := by
    rintro I ⟨_ | k, hk⟩ x
    · rfl
    · exact absurd hk (by omega)
  comm_var := by
    rintro I ⟨_ | k, hk⟩ x
    · rfl
    · exact absurd hk (by omega)

def g1 : PervGGMMor jShriekZPerv constZLoc where
  comp I := bmap (RLinearMap.id intMod) intToZ (I ⟨0, Nat.zero_lt_one⟩)
  comm_can := by
    rintro I ⟨_ | k, hk⟩ x
    · rfl
    · exact absurd hk (by omega)
  comm_var := by
    rintro I ⟨_ | k, hk⟩ x
    · rfl
    · exact absurd hk (by omega)

def f2 : PervGGMMor constZLoc unipICPerv where
  comp I := bmap inl2 zToInt (I ⟨0, Nat.zero_lt_one⟩)
  comm_can := by
    rintro I ⟨_ | k, hk⟩ x
    · rfl
    · exact absurd hk (by omega)
  comm_var := by
    rintro I ⟨_ | k, hk⟩ x
    · rfl
    · exact absurd hk (by omega)

def g2 : PervGGMMor unipICPerv jShriekZPerv where
  comp I := bmap snd2 (RLinearMap.id intMod) (I ⟨0, Nat.zero_lt_one⟩)
  comm_can := by
    rintro I ⟨_ | k, hk⟩ x
    · rfl
    · exact absurd hk (by omega)
  comm_var := by
    rintro I ⟨_ | k, hk⟩ x
    · rfl
    · exact absurd hk (by omega)

theorem jS_nonloc : ¬ IsLocalSystemGGM jShriekZPerv :=
  nonloc1 jShriekZPerv (show (jShriekZPerv.stalk fun _ => true).Carrier from (1 : Int))
    (fun h => by have h' : (1 : Int) = 0 := h; exact absurd h' (by decide))

theorem unip_nonloc : ¬ IsLocalSystemGGM unipICPerv :=
  nonloc1 unipICPerv (show (unipICPerv.stalk fun _ => true).Carrier from (1 : Int))
    (fun h => by have h' : (1 : Int) = 0 := h; exact absurd h' (by decide))

theorem constZ_loc : IsLocalSystemGGM constZLoc := loc1 _ (fun _ => rfl)

theorem infRank_loc : IsLocalSystemGGM infRankLoc := loc1 _ (fun _ => rfl)

end P3

end OMA.P_mo_429447

theorem OMA.solution : type_of% @OMA.S_mo_429447.main := by
  refine ⟨fun R n => ⟨fun A B f => ⟨⟨_, _, OMA.P_mo_429447.kerι_isKer f⟩,
      ⟨_, _, OMA.P_mo_429447.cokπ_isCok f⟩⟩,
    fun A B C f g h => OMA.P_mo_429447.ses_iff f g h,
    fun A B f K ι Q π hA hB hK hQ => OMA.P_mo_429447.kc_loc f K ι Q π hA hB hK hQ,
    fun M hM => OMA.P_mo_429447.triv_mon hM⟩,
    fun K => OMA.P_mo_429447.part2 K, ?_⟩
  refine ⟨OMA.P_mo_429447.infRank_loc, OMA.P_mo_429447.notFG,
    ⟨OMA.P_mo_429447.f1, OMA.P_mo_429447.g1, ?_, OMA.P_mo_429447.jS_nonloc,
      OMA.P_mo_429447.constZ_loc⟩,
    ⟨OMA.P_mo_429447.f2, OMA.P_mo_429447.g2, ?_, OMA.P_mo_429447.constZ_loc,
      OMA.P_mo_429447.unip_nonloc, OMA.P_mo_429447.jS_nonloc⟩⟩
  · exact fun I => OMA.P_mo_429447.bses OMA.P_mo_429447.zToInt (OMA.S_mo_429447.RLinearMap.id _)
      (OMA.S_mo_429447.RLinearMap.id _) OMA.P_mo_429447.intToZ OMA.P_mo_429447.ses_zid
      OMA.P_mo_429447.ses_idz (I ⟨0, Nat.zero_lt_one⟩)
  · exact fun I => OMA.P_mo_429447.bses OMA.P_mo_429447.inl2 OMA.P_mo_429447.zToInt
      OMA.P_mo_429447.snd2 (OMA.S_mo_429447.RLinearMap.id _) OMA.P_mo_429447.ses_2
      OMA.P_mo_429447.ses_zid (I ⟨0, Nat.zero_lt_one⟩)
