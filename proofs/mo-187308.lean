import OMAStatements.S_mo_187308

open OMA.S_mo_187308

namespace W187308

variable {n : ℕ} [NeZero n] {H : AddSubgroup (ZMod n)}

lemma quotEquiv {A T : Type} [AddCommGroup A] [AddCommGroup T] (Z B : AddSubgroup A) (φ : A →+ T)
    (hs : ∀ t, ∃ z ∈ Z, φ z = t) (hk : ∀ z ∈ Z, φ z = 0 ↔ z ∈ B) :
    Nonempty (Z ⧸ B.addSubgroupOf Z ≃+ T) := by
  have h1 : B.addSubgroupOf Z = (φ.comp Z.subtype).ker := by
    ext z
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    exact (hk z z.2).symm
  rw [h1]
  refine ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ ?_⟩
  intro t
  obtain ⟨z, hz, h⟩ := hs t
  exact ⟨⟨z, hz⟩, h⟩

lemma quotTriv {A : Type} [AddCommGroup A] (Z B : AddSubgroup A) (h : Z ≤ B) :
    Subsingleton (Z ⧸ B.addSubgroupOf Z) := by
  rw [QuotientAddGroup.subsingleton_iff]
  exact AddSubgroup.addSubgroupOf_eq_top.2 h

/-- Invariant functions. -/
def Inv (f : Fn H) : Prop := ∀ (g : ZMod n) c x, f ((g : ZMod n ⧸ H) + c) (g + x) = f c x

def cst (a : ℤ) : Fn H := fun _ _ => a

lemma mem_mid {k j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * k) (f : Fn H) : f ∈ Ch H k j ↔ Inv f := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  constructor
  · exact fun h => h.1
  · refine fun h => ⟨h, ?_, fun h3 => by omega⟩
    intro c x y hy
    have : y = 0 := hy
    simp [this]

lemma mem_zero {k : ℕ} (f : Fn H) : f ∈ Ch H k 0 ↔ ∃ a, f = cst a := by
  constructor
  · rintro ⟨h, h2, -⟩
    refine ⟨f 0 0, ?_⟩
    funext c x
    induction c using QuotientAddGroup.induction_on with
    | H g =>
      have e1 := h g 0 0
      have e2 := h2 (g : ZMod n ⧸ H) g (x - g) trivial
      rw [add_sub_cancel] at e2
      rw [e2]
      have e3 : f (g : ZMod n ⧸ H) g = f 0 0 := by simpa using e1
      exact e3
  · rintro ⟨a, rfl⟩
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun h => by omega⟩

lemma mem_high {k j : ℕ} (h : 2 * k < j) (f : Fn H) : f ∈ Ch H k j ↔ f = 0 := by
  constructor
  · exact fun hf => hf.2.2 h
  · rintro rfl; exact zero_mem _

lemma inv_cst (a : ℤ) : Inv (cst a : Fn H) := fun _ _ _ => rfl

lemma inv_eq {f : Fn H} (h : Inv f) (c : ZMod n ⧸ H) (x : ZMod n) :
    f c x = f (c - (x : ZMod n ⧸ H)) 0 := by
  have := h x (c - x) 0
  rw [add_sub_cancel, add_zero] at this
  exact this

/-- The invariant function with prescribed values on `x = 0`. -/
def ext0 (ψ : ZMod n ⧸ H → ℤ) : Fn H := fun c x => ψ (c - (x : ZMod n ⧸ H))

lemma inv_ext0 (ψ : ZMod n ⧸ H → ℤ) : Inv (ext0 ψ : Fn H) := by
  intro g c x
  simp only [ext0, QuotientAddGroup.mk_add]
  congr 1
  abel

noncomputable instance : Fintype (ZMod n ⧸ H) := Fintype.ofFinite _

instance : One (ZMod n ⧸ H) := ⟨((1 : ZMod n) : ZMod n ⧸ H)⟩

lemma one_eq : ((1 : ZMod n) : ZMod n ⧸ H) = 1 := rfl

/-- Total mass of an invariant function. -/
noncomputable def S : Fn H →+ ℤ := AddMonoidHom.mk' (fun f => ∑ c, f c 0) fun a b => by
  simp [Finset.sum_add_distrib]

lemma S_apply (f : Fn H) : S f = ∑ c, f c 0 := rfl

lemma sum_quot (ψ : ZMod n ⧸ H → ℤ) :
    ∑ x : ZMod n, ψ (x : ZMod n ⧸ H) = Nat.card H * ∑ c, ψ c := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun x : ZMod n => (x : ZMod n ⧸ H)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => ψ c) (by
    intro x hx; rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]
  congr 2
  induction c using QuotientAddGroup.induction_on with
  | H g =>
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.subtypeEquiv (Equiv.addLeft (-g)) (q := fun x => x ∈ H) ?_))
    intro x
    rw [Finset.mem_filter, Equiv.coe_addLeft, ← QuotientAddGroup.eq]
    simp [eq_comm]

lemma norm_eq {f : Fn H} (h : Inv f) : norm H f = cst (Nat.card H * S f) := by
  funext c x
  change ∑ y, f c y = Nat.card H * ∑ c, f c 0
  rw [← sum_quot (fun q => f q 0)]
  induction c using QuotientAddGroup.induction_on with
  | H g =>
    rw [← Equiv.sum_comp (Equiv.subLeft g)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inv_eq h]
    simp

lemma step {ψ : ZMod n ⧸ H → ℤ} (h : ∀ c, ψ (c + 1) = ψ c) (c : ZMod n ⧸ H) : ψ c = ψ 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H g =>
    have key : ∀ m : ℕ, ψ (((m : ZMod n)) : ZMod n ⧸ H) = ψ 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← ih, ← h (((m : ZMod n)) : ZMod n ⧸ H)]
        congr 1
        push_cast
        rfl
    simpa using key g.val

lemma shift_zero {f : Fn H} (h : Inv f) (h0 : shift H f = 0 ∨ coshift H f = 0) :
    ∃ a, f = cst a := by
  refine ⟨f 0 0, ?_⟩
  have key : ∀ c, f (c + 1) 0 = f c 0 := by
    intro c
    rcases h0 with h0 | h0
    · have e := congrFun (congrFun h0 c) 0
      change f c 0 - f c (0 - 1) = 0 at e
      rw [inv_eq h c (0 - 1)] at e
      have e2 : c - ((0 - 1 : ZMod n) : ZMod n ⧸ H) = c + 1 := by
        rw [QuotientAddGroup.mk_sub]; simp [one_eq]
      rw [e2] at e
      linarith
    · have e := congrFun (congrFun h0 (c + 1)) 0
      change f (c + 1) 0 - f (c + 1) (0 + 1) = 0 at e
      rw [inv_eq h (c + 1) (0 + 1)] at e
      have e2 : c + 1 - ((0 + 1 : ZMod n) : ZMod n ⧸ H) = c := by
        rw [zero_add, one_eq]; abel
      rw [e2] at e
      linarith
  funext c x
  rw [inv_eq h]
  exact step (ψ := fun c => f c 0) key _

/-- A function of mass zero on `G/H` is a difference. -/
lemma sum_zero (ψ : ZMod n ⧸ H → ℤ) (h : ∑ c, ψ c = 0) :
    ∃ χ : ZMod n ⧸ H → ℤ, ∀ c, ψ c = χ c - χ (c - 1) := by
  classical
  let D : (ZMod n ⧸ H → ℤ) →+ (ZMod n ⧸ H → ℤ) :=
    AddMonoidHom.mk' (fun χ c => χ c - χ (c - 1)) fun a b => by
      funext c; simp only [Pi.add_apply]; ring
  have single : ∀ a : ZMod n ⧸ H, (Pi.single a 1 - Pi.single 0 1 : ZMod n ⧸ H → ℤ) ∈ D.range := by
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H g =>
      have key : ∀ m : ℕ, (Pi.single (((m : ZMod n)) : ZMod n ⧸ H) 1 - Pi.single 0 1 :
          ZMod n ⧸ H → ℤ) ∈ D.range := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have e : (Pi.single (((m + 1 : ℕ) : ZMod n) : ZMod n ⧸ H) 1 - Pi.single 0 1 :
              ZMod n ⧸ H → ℤ) = (Pi.single (((m : ZMod n)) : ZMod n ⧸ H) 1 - Pi.single 0 1) -
              D (Pi.single (((m : ZMod n)) : ZMod n ⧸ H) 1) := by
            have e3 : (((m + 1 : ℕ) : ZMod n) : ZMod n ⧸ H) = ((m : ZMod n) : ZMod n ⧸ H) + 1 := by
              push_cast; rfl
            funext c
            change _ = _ - (_ - Pi.single (M := fun _ => ℤ) _ _ (c - 1))
            simp only [Pi.sub_apply, e3, Pi.single_apply, sub_eq_iff_eq_add]
            ring
          rw [e]
          exact sub_mem ih ⟨_, rfl⟩
      simpa using key g.val
  have : ψ ∈ D.range := by
    have e : ψ = ∑ a, ψ a • (Pi.single a 1 - Pi.single 0 1 : ZMod n ⧸ H → ℤ) := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]
      simp [Pi.single_apply]
    rw [e]
    exact sum_mem fun a _ => zsmul_mem (single a) _
  obtain ⟨χ, hχ⟩ := this
  exact ⟨χ, fun c => (congrFun hχ c).symm⟩

lemma S_shift {f : Fn H} (h : Inv f) : S (shift H f) = 0 := by
  change ∑ c, (f c 0 - f c (0 - 1)) = 0
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n ⧸ H))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inv_eq h c (0 - 1), QuotientAddGroup.mk_sub]
  simp [one_eq]

lemma S_coshift {f : Fn H} (h : Inv f) : S (coshift H f) = 0 := by
  change ∑ c, (f c 0 - f c (0 + 1)) = 0
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod n ⧸ H))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inv_eq h c (0 + 1), zero_add, one_eq]
  simp

lemma inv_shift {f : Fn H} (h : Inv f) : Inv (shift H f) := by
  intro g c x
  change f _ (g + x) - f _ (g + x - 1) = f c x - f c (x - 1)
  rw [h, add_sub_assoc, h]

lemma inv_coshift {f : Fn H} (h : Inv f) : Inv (coshift H f) := by
  intro g c x
  change f _ (g + x) - f _ (g + x + 1) = f c x - f c (x + 1)
  rw [h, add_assoc, h]

lemma ex_shift {f : Fn H} (h : Inv f) (h0 : S f = 0) : ∃ f', Inv f' ∧ shift H f' = f := by
  obtain ⟨χ, hχ⟩ := sum_zero (fun c => f c 0) h0
  refine ⟨ext0 (fun c => - χ (c - 1)), inv_ext0 _, ?_⟩
  funext c x
  change (- χ (c - x - 1)) - (- χ (c - ((x - 1 : ZMod n) : ZMod n ⧸ H) - 1)) = f c x
  rw [inv_eq h, hχ, QuotientAddGroup.mk_sub, one_eq]
  have : c - ((x : ZMod n ⧸ H) - 1) - 1 = c - x := by abel
  rw [this]; ring

lemma ex_coshift {f : Fn H} (h : Inv f) (h0 : S f = 0) : ∃ f', Inv f' ∧ coshift H f' = f := by
  obtain ⟨χ, hχ⟩ := sum_zero (fun c => f c 0) h0
  refine ⟨ext0 χ, inv_ext0 _, ?_⟩
  funext c x
  change χ (c - x) - χ (c - ((x + 1 : ZMod n) : ZMod n ⧸ H)) = f c x
  rw [inv_eq h, hχ, QuotientAddGroup.mk_add, one_eq, sub_add_eq_sub_sub]

lemma S_surj (t : ℤ) : ∃ f : Fn H, Inv f ∧ S f = t := by
  classical
  refine ⟨ext0 (Pi.single 0 t), inv_ext0 _, ?_⟩
  rw [S_apply]
  simp [ext0]

lemma card_pos : (Nat.card H : ℤ) ≠ 0 := by
  have : 0 < Nat.card H := Nat.card_pos
  exact_mod_cast this.ne'

lemma S_of_norm {f : Fn H} (h : Inv f) (h0 : norm H f = 0) : S f = 0 := by
  rw [norm_eq h] at h0
  have := congrFun (congrFun h0 0) 0
  exact (mul_eq_zero.1 this).resolve_left card_pos

lemma norm_of_S {f : Fn H} (h : Inv f) (h0 : S f = 0) : norm H f = 0 := by
  rw [norm_eq h, h0, mul_zero]; rfl

lemma shift_cst (a : ℤ) : shift H (cst a) = 0 := by funext c x; exact sub_self a
lemma coshift_cst (a : ℤ) : coshift H (cst a) = 0 := by funext c x; exact sub_self a

lemma up_zero : up H 0 = AddMonoidHom.id _ := rfl
lemma up_odd {j : ℕ} (h : Odd j) : up H j = coshift H := by
  rw [up, if_neg (by rintro rfl; simp at h), if_pos h]
lemma up_even {j : ℕ} (h : Even j) (h0 : j ≠ 0) : up H j = norm H := by
  rw [up, if_neg h0, if_neg (by simpa using h)]
lemma down_odd {j : ℕ} (h : Odd j) : down H j = shift H := by
  rw [down, if_neg (by rintro rfl; simp at h), if_pos h]
lemma down_even {j : ℕ} (h : Even j) : down H j = norm H := by
  rw [down]; split_ifs with h1 h2
  · rfl
  · exact absurd h (by simpa using h2)
  · rfl

/-- Evaluation at the base point, modulo the order of `H`. -/
noncomputable def ev : Fn H →+ ZMod (Nat.card H) := AddMonoidHom.mk' (fun f => ((f 0 0 : ℤ) : ZMod _)) fun a b => by
  simp

lemma ev_cst (a : ℤ) : ev (cst a : Fn H) = a := rfl

/-- Constants modulo norms. -/
lemma cst_mod (Z B : AddSubgroup (Fn H)) (hZ : ∀ f, f ∈ Z ↔ ∃ a, f = cst a)
    (hB : ∀ f, f ∈ B ↔ ∃ g, Inv g ∧ norm H g = f) :
    Nonempty (Z ⧸ B.addSubgroupOf Z ≃+ ZMod (Nat.card H)) := by
  refine quotEquiv Z B ev ?_ ?_
  · intro t
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective t
    exact ⟨cst a, (hZ _).2 ⟨a, rfl⟩, rfl⟩
  · intro z hz
    obtain ⟨a, rfl⟩ := (hZ z).1 hz
    rw [ev_cst, ZMod.intCast_zmod_eq_zero_iff_dvd, hB]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨g, hg, hS⟩ := S_surj (H := H) b
      exact ⟨g, hg, by rw [norm_eq hg, hS]⟩
    · rintro ⟨g, hg, h⟩
      rw [norm_eq hg] at h
      exact ⟨S g, (congrFun (congrFun h 0) 0).symm⟩

lemma mem_coboundaries {k j : ℕ} (h : j < 2 * k) (f : Fn H) :
    f ∈ coboundaries H k (j + 1) ↔ ∃ g ∈ Ch H k j, up H j g = f := by
  simp [coboundaries, h]

lemma mem_cocycles {k j : ℕ} (h : j < 2 * k) (f : Fn H) :
    f ∈ cocycles H k j ↔ f ∈ Ch H k j ∧ up H j f = 0 := by
  simp [cocycles, h, AddSubgroup.mem_inf]

lemma mem_cycles {k j : ℕ} (f : Fn H) :
    f ∈ cycles H k (j + 1) ↔ f ∈ Ch H k (j + 1) ∧ down H j f = 0 := by
  simp [cycles, AddSubgroup.mem_inf]

lemma mem_boundaries {k j : ℕ} (f : Fn H) :
    f ∈ boundaries H k j ↔ ∃ g ∈ Ch H k (j + 1), down H j g = f := by
  simp [boundaries]

theorem coh (k : ℕ) (hk : 1 ≤ k) (j : ℕ) : coboundaries H k j ≤ cocycles H k j ∧
    ((j = 2 * k → Nonempty (Coh H k j ≃+ ℤ)) ∧
      (Odd j → 3 ≤ j → j < 2 * k → Nonempty (Coh H k j ≃+ ZMod (Nat.card H))) ∧
      (j ≠ 2 * k → ¬ (Odd j ∧ 3 ≤ j ∧ j < 2 * k) → Subsingleton (Coh H k j))) := by
  rcases j with _ | i
  · refine ⟨bot_le, fun h => by omega, fun _ h => by omega, fun _ _ => quotTriv _ _ ?_⟩
    intro f hf
    rw [mem_cocycles (by omega)] at hf
    exact hf.2
  rcases lt_or_ge (2 * k) (i + 1) with hi | hi
  · have hz : cocycles H k (i + 1) ≤ ⊥ := by
      intro f hf
      rw [cocycles, if_neg (by omega)] at hf
      exact (mem_high hi f).1 hf
    refine ⟨?_, fun h => by omega, fun _ _ h => by omega, fun _ _ => quotTriv _ _ (hz.trans bot_le)⟩
    rw [coboundaries, if_neg (by omega)]
    exact bot_le
  have hB := mem_coboundaries (H := H) (k := k) (j := i) (by omega)
  -- top dimension
  rcases hi.eq_or_lt with ht | hi
  · have hodd : Odd i := by
      rcases Nat.even_or_odd i with h | h
      · obtain ⟨r, hr⟩ := h; omega
      · exact h
    have hi1 : 1 ≤ i := hodd.pos
    have hZ : ∀ f, f ∈ cocycles H k (i + 1) ↔ Inv f := by
      intro f
      rw [cocycles, if_neg (by omega), mem_mid (by omega) (by omega)]
    refine ⟨?_, fun _ => ?_, fun _ _ h => by omega, fun h => by omega⟩
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := (hB f).1 hf
      rw [mem_mid (by omega) (by omega)] at hg
      rw [hZ, up_odd hodd]
      exact inv_coshift hg
    · refine quotEquiv _ _ S ?_ ?_
      · intro t
        obtain ⟨f, hf, h⟩ := S_surj (H := H) t
        exact ⟨f, (hZ f).2 hf, h⟩
      · intro z hz
        rw [hZ] at hz
        rw [hB, up_odd hodd]
        constructor
        · intro h
          obtain ⟨g, hg, h⟩ := ex_coshift hz h
          exact ⟨g, (mem_mid (by omega) (by omega) g).2 hg, h⟩
        · rintro ⟨g, hg, rfl⟩
          exact S_coshift ((mem_mid (by omega) (by omega) g).1 hg)
  have hZ := mem_cocycles (H := H) hi
  rcases Nat.even_or_odd i with he | ho
  · -- odd dimension
    have ho : Odd (i + 1) := he.add_one
    have hZ' : ∀ f, f ∈ cocycles H k (i + 1) ↔ ∃ a, f = cst a := by
      intro f
      rw [hZ, up_odd ho, mem_mid (by omega) (by omega)]
      constructor
      · rintro ⟨h1, h2⟩; exact shift_zero h1 (Or.inr h2)
      · rintro ⟨a, rfl⟩; exact ⟨inv_cst a, coshift_cst a⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hB' : ∀ f, f ∈ coboundaries H k (0 + 1) ↔ ∃ a, f = cst a := by
        intro f
        rw [hB, up_zero]
        constructor
        · rintro ⟨g, hg, rfl⟩; exact (mem_zero g).1 hg
        · intro h; exact ⟨f, (mem_zero f).2 h, rfl⟩
      exact ⟨fun f hf => (hZ' f).2 ((hB' f).1 hf), fun h => by omega, fun _ h => by omega,
        fun _ _ => quotTriv _ _ fun f hf => (hB' f).2 ((hZ' f).1 hf)⟩
    · have hB' : ∀ f, f ∈ coboundaries H k (i + 1) ↔ ∃ g, Inv g ∧ norm H g = f := by
        intro f
        rw [hB, up_even he (by omega)]
        exact exists_congr fun g => and_congr_left fun _ => mem_mid (by omega) (by omega) g
      refine ⟨?_, fun h => by omega, fun _ _ _ => cst_mod _ _ hZ' hB', ?_⟩
      · intro f hf
        obtain ⟨g, hg, rfl⟩ := (hB' f).1 hf
        exact (hZ' _).2 ⟨_, norm_eq hg⟩
      · intro _ h
        obtain ⟨r, hr⟩ := he
        exact absurd ⟨ho, by omega, hi⟩ h
  · -- even dimension
    have he : Even (i + 1) := ho.add_one
    have hi1 : 1 ≤ i := ho.pos
    have hZ' : ∀ f, f ∈ cocycles H k (i + 1) ↔ Inv f ∧ norm H f = 0 := by
      intro f
      rw [hZ, up_even he (by omega), mem_mid (by omega) (by omega)]
    have hB' : ∀ f, f ∈ coboundaries H k (i + 1) ↔ ∃ g, Inv g ∧ coshift H g = f := by
      intro f
      rw [hB, up_odd ho]
      exact exists_congr fun g => and_congr_left fun _ => mem_mid (by omega) (by omega) g
    refine ⟨?_, fun h => by omega, fun h => absurd he (by simpa using h),
      fun _ _ => quotTriv _ _ ?_⟩
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := (hB' f).1 hf
      exact (hZ' _).2 ⟨inv_coshift hg, norm_of_S (inv_coshift hg) (S_coshift hg)⟩
    · intro f hf
      obtain ⟨h1, h2⟩ := (hZ' f).1 hf
      exact (hB' f).2 (ex_coshift h1 (S_of_norm h1 h2))

theorem hom (k : ℕ) (hk : 1 ≤ k) (j : ℕ) : boundaries H k j ≤ cycles H k j ∧
    ((j = 2 * k → Nonempty (Hom H k j ≃+ ℤ)) ∧
      (Even j → j < 2 * k → Nonempty (Hom H k j ≃+ ZMod (Nat.card H))) ∧
      (j ≠ 2 * k → ¬ (Even j ∧ j < 2 * k) → Subsingleton (Hom H k j))) := by
  -- cycles
  have hcyc : ∀ j ≤ 2 * k, Even j → j < 2 * k → ∀ f, f ∈ cycles H k j ↔ ∃ a, f = cst a := by
    intro j hj he hlt f
    rcases j with _ | i
    · exact mem_zero f
    · have ho : Odd i := by
        rcases Nat.even_or_odd i with h | h
        · exact absurd he (by simpa using h.add_one)
        · exact h
      rw [mem_cycles, down_odd ho, mem_mid (by omega) hj]
      constructor
      · rintro ⟨h1, h2⟩; exact shift_zero h1 (Or.inl h2)
      · rintro ⟨a, rfl⟩; exact ⟨inv_cst a, shift_cst a⟩
  rcases lt_or_ge (2 * k) j with hj | hj
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine ⟨?_, fun h => by omega, fun _ h => by omega, fun _ _ => quotTriv _ _ ?_⟩
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := (mem_boundaries f).1 hf
      rw [(mem_high (by omega) g).1 hg, map_zero]
      exact zero_mem _
    · intro f hf
      rw [(mem_high hj f).1 ((mem_cycles f).1 hf).1]
      exact zero_mem _
  rcases hj.eq_or_lt with ht | hlt
  · -- top dimension
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have ho : Odd i := by
      rcases Nat.even_or_odd i with h | h
      · obtain ⟨r, hr⟩ := h; omega
      · exact h
    have hB : ∀ f, f ∈ boundaries H k (i + 1) ↔ f = 0 := by
      intro f
      rw [mem_boundaries]
      constructor
      · rintro ⟨g, hg, rfl⟩
        rw [(mem_high (by omega) g).1 hg, map_zero]
      · rintro rfl; exact ⟨0, zero_mem _, map_zero _⟩
    have hZ : ∀ f, f ∈ cycles H k (i + 1) ↔ ∃ a, f = cst a := by
      intro f
      rw [mem_cycles, down_odd ho, mem_mid (by omega) hj]
      constructor
      · rintro ⟨h1, h2⟩; exact shift_zero h1 (Or.inl h2)
      · rintro ⟨a, rfl⟩; exact ⟨inv_cst a, shift_cst a⟩
    refine ⟨?_, fun _ => ?_, fun _ h => by omega, fun h => by omega⟩
    · intro f hf
      rw [(hB f).1 hf]; exact zero_mem _
    · refine quotEquiv _ _ (AddMonoidHom.mk' (fun f : Fn H => f 0 0) fun _ _ => rfl) ?_ ?_
      · intro t; exact ⟨cst t, (hZ _).2 ⟨t, rfl⟩, rfl⟩
      · intro z hz
        obtain ⟨a, rfl⟩ := (hZ z).1 hz
        rw [hB]
        constructor
        · intro h
          have h : a = 0 := h
          rw [h]; rfl
        · intro h; exact congrFun (congrFun h 0) 0
  rcases Nat.even_or_odd j with he | ho
  · have hZ := hcyc j hj he hlt
    have hB : ∀ f, f ∈ boundaries H k j ↔ ∃ g, Inv g ∧ norm H g = f := by
      intro f
      rw [mem_boundaries, down_even he]
      exact exists_congr fun g => and_congr_left fun _ => mem_mid (by omega) (by omega) g
    refine ⟨?_, fun h => by omega, fun _ _ => cst_mod _ _ hZ hB, fun _ h => absurd ⟨he, hlt⟩ h⟩
    intro f hf
    obtain ⟨g, hg, rfl⟩ := (hB f).1 hf
    exact (hZ _).2 ⟨_, norm_eq hg⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := ho.pos; omega⟩
    have he : Even i := by
      rcases Nat.even_or_odd i with h | h
      · exact h
      · exact absurd ho (by simpa using h.add_one)
    have hZ : ∀ f, f ∈ cycles H k (i + 1) ↔ Inv f ∧ norm H f = 0 := by
      intro f
      rw [mem_cycles, down_even he, mem_mid (by omega) hj]
    have hB : ∀ f, f ∈ boundaries H k (i + 1) ↔ ∃ g, Inv g ∧ shift H g = f := by
      intro f
      rw [mem_boundaries, down_odd ho]
      exact exists_congr fun g => and_congr_left fun _ => mem_mid (by omega) (by omega) g
    refine ⟨?_, fun h => by omega, fun h => absurd ho (by simpa using h),
      fun _ _ => quotTriv _ _ ?_⟩
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := (hB f).1 hf
      exact (hZ _).2 ⟨inv_shift hg, norm_of_S (inv_shift hg) (S_shift hg)⟩
    · intro f hf
      obtain ⟨h1, h2⟩ := (hZ f).1 hf
      exact (hB f).2 (ex_shift h1 (S_of_norm h1 h2))

end W187308

theorem OMA.solution : type_of% @OMA.S_mo_187308.main := by
  intro n _ H k hk j
  exact ⟨⟨(W187308.coh k hk j).1, (W187308.hom k hk j).1⟩, (W187308.coh k hk j).2,
    (W187308.hom k hk j).2⟩
