import OMAStatements.S_mo_63964

noncomputable section
open OMA.S_mo_63964.BranchCycle HahnSeries
open scoped WithZero Pointwise

namespace OMA_Helpers

variable {k L : Type} [Field k] [Field L] [Algebra (RatFunc k) L]
  {a : Option k} {n : ℕ}

def twist (z : kˣ) (x : LaurentSeries k) : LaurentSeries k where
  coeff j := ↑(z ^ j) * x.coeff j
  isPWO_support' := x.isPWO_support.mono (by
    intro i hi
    exact fun h => hi (mul_eq_zero_of_right _ h))

lemma tmul (z : kˣ) (x y : LaurentSeries k) :
    twist z (x*y) = twist z x * twist z y := by
  ext i
  have sup (u : LaurentSeries k) : (twist z u).support = u.support := by
    ext j
    simp [mem_support, twist, zpow_ne_zero]
  change ↑(z ^ i) * (x*y).coeff i = _
  rw [coeff_mul, coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr
  · congr 1 <;> simp [sup]
  intro j hj
  have e := (Finset.mem_antidiagonal.mp hj).2.2
  simp only [twist, ← e, zpow_add, Units.val_mul]
  ring

lemma prim {R : Type} [CommRing R] [IsDomain R] (f : R →+* k)
    {w : Rˣ} (hw : IsPrimitiveRoot w n) (hn : (n : k) ≠ 0) :
    IsPrimitiveRoot (Units.map f.toMonoidHom w) n := by
  refine ⟨by rw [← map_pow, hw.pow_eq_one, map_one], fun m hm => hw.dvd_of_pow_eq_one m ?_⟩
  by_contra he
  have h : (↑(w ^ m) : R) ≠ 1 := fun h => he (Units.ext h)
  have heq : f ↑(w ^ m) = 1 := by
    rw [← map_pow] at hm
    exact congrArg Units.val hm
  have ez := geom_sum_mul (↑(w ^ m) : R) n
  rw [← Units.val_pow_eq_pow_val, pow_right_comm, hw.pow_eq_one, one_pow, Units.val_one,
    sub_self] at ez
  have hh := congrArg f ((mul_eq_zero.mp ez).resolve_right (sub_ne_zero.mpr h))
  exact hn (by simp only [map_sum, map_pow, heq, one_pow, map_zero] at hh; simpa using hh)

variable {P : Type} [Group P] {μ : P →* (L ≃ₐ[RatFunc k] L)}
    (D : Comparison k L P μ a n)

lemma chartExists : ∃ C : Chart k L a n, ∀ f,
    C.emb (algebraMap D.B L (D.reduce f)) = (D.expand (D.path.symm 1) f).map D.red := by
  let F : D.A →+* LaurentSeries k :=
    { toFun := fun f => (D.expand (D.path.symm 1) f).map D.red
      map_zero' := by ext; simp
      map_one' := by ext; simp [coeff_one]
      map_add' := by intros; ext; simp
      map_mul' := by
        intro x y
        rw [map_mul]
        exact HahnSeries.map_mul D.red.toNonUnitalRingHom }
  have hk (f) : D.reduce f = 0 ↔ F f = 0 := by
    rw [D.vertical]
    constructor
    · intro h; ext j; exact (h j).trans coeff_zero.symm
    · intro h j; change (F f).coeff j = 0; rw [h]; simp
  let G := RingHom.liftOfSurjective D.reduce D.onto
    (C := LaurentSeries k) ⟨F, fun {f} h => (hk f).mp h⟩
  have hg (f) : G (D.reduce f) = F f := by
    exact RingHom.liftOfSurjective_comp_apply D.reduce D.onto ⟨F, fun {x} h => (hk x).mp h⟩ f
  have inj : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro b hb
    obtain ⟨f,rfl⟩ := D.onto b
    exact (hk f).mpr ((hg f).symm.trans hb)
  let E : L →+* LaurentSeries k := IsFractionRing.lift inj
  have he (f) : E (algebraMap D.B L (D.reduce f)) =
      (D.expand (D.path.symm 1) f).map D.red :=
    (IsFractionRing.lift_algebraMap inj _).trans (hg f)
  refine ⟨⟨E, ?_, ?_⟩, he⟩
  · intro c
    obtain ⟨r,f,rfl,h,hf⟩ := D.constant c
    rw [← h, he, hf]
    exact HahnSeries.map_single D.red.toZeroHom
  · obtain ⟨f,h,hf⟩ := D.uniformizer
    rw [← h, he, hf]
    exact (HahnSeries.map_single D.red.toZeroHom).trans (by simp)

variable (C : Chart k L a n) (g : L ≃ₐ[RatFunc k] L) (z : kˣ)

lemma mem (x : L) : x ∈ C.point ↔ ∀ i : ℤ, i < 0 → (C.emb x).coeff i = 0 := by
  change Valued.v (C.emb x) ≤ 1 ↔ _
  simpa using LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0) (f := C.emb x)

lemma preserve (hg : g ∈ C.point.decompositionSubgroup (RatFunc k)) (x : L) :
    g x ∈ C.point ↔ x ∈ C.point := by
  have e : g • C.point = C.point := hg
  have h : g • x ∈ g • C.point ↔ x ∈ C.point :=
    ValuationSubring.smul_mem_pointwise_smul_iff
  rw [e] at h
  exact h

lemma inertia : C.point.inertiaSubgroup (RatFunc k) = ⊤ := by
  apply top_unique
  intro σ _
  apply MonoidHom.mem_ker.mpr
  ext r
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective r
  let c := (C.emb x).coeff 0
  let b := algebraMap (RatFunc k) L (RatFunc.C c)
  have eb : C.emb b = single 0 c := C.constants c
  let y : C.point := ⟨b, (mem C b).mpr (by
    intro i hi
    simp [eb, hi.ne])⟩
  have eq : IsLocalRing.residue C.point x = IsLocalRing.residue C.point y := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (x-y)
    rintro ⟨u,hu⟩
    have hz (i : ℤ) (hi : i ≤ 0) : (C.emb (u.val : L)).coeff i = 0 := by
      rw [hu]
      rcases hi.eq_or_lt with rfl | hi
      · change (C.emb ((x : L) - b)).coeff 0 = 0
        simp [eb, c]
      exact (mem C _).mp (x-y).property i hi
    have h1 : C.emb (u.val : L) * C.emb (u.inv : L) = 1 := by
      rw [← map_mul, show (u.val : L) * (u.inv : L) = 1 from
        congrArg Subtype.val u.val_inv, map_one]
    have h0 := congrArg (fun t : LaurentSeries k => t.coeff 0) h1
    simp only [coeff_mul, coeff_one, if_true] at h0
    refine one_ne_zero (h0.symm.trans (Finset.sum_eq_zero fun j hj => ?_))
    have hj' := (Finset.mem_antidiagonal.mp hj).2.2
    by_cases h : j.1 ≤ 0
    · rw [hz _ h, zero_mul]
    rw [(mem C _).mp u.inv.property j.2 (by omega), mul_zero]
  change σ • IsLocalRing.residue C.point x = IsLocalRing.residue C.point x
  rw [eq]
  have hy : σ • y = y := Subtype.ext (σ.val.commutes (RatFunc.C c))
  change IsLocalRing.residue C.point (σ • y) = _
  rw [hy]

lemma decomp [FiniteDimensional (RatFunc k) L] (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (ht : ∀ x j, (C.emb (g x)).coeff j = ↑(z ^ j) * (C.emb x).coeff j) :
    C.point.decompositionSubgroup (RatFunc k) = Subgroup.zpowers g := by
  apply le_antisymm
  · intro σ hσ
    have step (x : L) (hx : x ∈ C.point) (fx : g x = x) :
        ∃ y : L, y ∈ C.point ∧ g y = y ∧
          C.emb (σ x - x) = single (n : ℤ) 1 * C.emb (σ y - y) := by
      let c := (C.emb x).coeff 0
      let b := algebraMap (RatFunc k) L (RatFunc.C c)
      let t := algebraMap (RatFunc k) L (parameter a)
      have et : C.emb t = single (n : ℤ) 1 := C.localParam
      have eb : C.emb b = single 0 c := C.constants c
      have nt : t ≠ 0 := by
        intro h
        rw [h, map_zero] at et
        simpa using congrArg (fun u : LaurentSeries k => u.coeff n) et
      let y := (x-b)/t
      have ey : t*y = x-b := mul_div_cancel₀ _ nt
      refine ⟨y, (mem C _).mpr ?_, ?_, ?_⟩
      · intro i hi
        have h := congrArg (fun u : L => (C.emb u).coeff (i+n)) ey
        simp only [map_mul, et, coeff_single_mul, add_sub_cancel_right, one_mul, map_sub,
          coeff_sub, eb] at h
        rw [h]
        rcases lt_trichotomy (i+(n:ℤ)) 0 with hl|hl|hl
        · simp [(mem C _).mp hx _ hl, hl.ne]
        · simp [hl, c]
        have ne : z ^ (i+(n:ℤ)) ≠ 1 := by
          rw [Ne, hz.zpow_eq_one_iff_dvd]
          intro hd
          have := Int.le_of_dvd hl hd
          omega
        have he := ht x (i+n)
        rw [fx] at he
        have zero := (mul_eq_zero.mp (show (↑(z ^ (i+(n:ℤ))) - 1 : k) *
            (C.emb x).coeff (i+n) = 0 by rw [sub_mul, one_mul, ← he, sub_self])).resolve_left
          (sub_ne_zero.mpr (fun e => ne (Units.ext e)))
        simp [zero, hl.ne']
      · simp [y, b, t, fx]
      · rw [← et, ← map_mul, mul_sub, ← show σ t = t from σ.commutes _, ← map_mul]
        simp only [show σ t = t from σ.commutes _, ey, map_sub, show σ b = b from σ.commutes _]
        ring
    have vanish (m : ℕ) (x : L) (hx : x ∈ C.point) (fx : g x = x)
        (i : ℤ) (hi : i < m) : (C.emb (σ x - x)).coeff i = 0 := by
      induction m generalizing x i with
      | zero => exact (mem C _).mp (C.point.sub_mem ((preserve C σ hσ x).mpr hx) hx) i hi
      | succ m ih =>
        obtain ⟨y,hy,fy,e⟩ := step x hx fx
        rw [e, coeff_single_mul, one_mul]
        exact ih y hy fy _ (by omega)
    have fix (x : L) (hx : x ∈ C.point) (fx : g x = x) : σ x = x := by
      apply sub_eq_zero.mp
      apply C.emb.injective
      rw [map_zero]
      ext i
      exact vanish (i.toNat+1) x hx fx i (by omega)
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers g),
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have fx := (IntermediateField.mem_fixedField_iff _ _).mp hx g (Subgroup.mem_zpowers g)
    rcases C.point.mem_or_inv_mem x with h|h
    · exact fix x h fx
    simpa using fix x⁻¹ h (by rw [map_inv₀, fx])
  · apply Subgroup.zpowers_le.mpr
    change g • C.point = C.point
    ext x
    obtain ⟨x,rfl⟩ := g.surjective x
    change g • x ∈ g • C.point ↔ g x ∈ C.point
    rw [ValuationSubring.smul_mem_pointwise_smul_iff, mem, mem]
    simp only [ht, mul_eq_zero, Units.ne_zero, false_or]

lemma rotate (d : D.Δ) (he : ∀ f, C.emb (algebraMap D.B L (D.reduce f)) =
    (D.expand (D.path.symm 1) f).map D.red) (x : L) :
    C.emb (D.generic (D.incl d) x) =
      twist (Units.map D.red.toMonoidHom (D.χ d : D.Rˣ)) (C.emb x) := by
  let z := Units.map D.red.toMonoidHom (D.χ d : D.Rˣ)
  let s := D.path.symm 1
  have ep : D.path (D.branch s (D.χ d)) = D.generic (D.incl d) := by
    have e := D.natural d s 1
    rw [D.initial, mul_one] at e
    rw [← e, D.transport, show D.path s = 1 from D.path.apply_symm_apply _, mul_one]
  have base (b : D.B) : C.emb (D.generic (D.incl d) (algebraMap D.B L b)) =
      twist z (C.emb (algebraMap D.B L b)) := by
    obtain ⟨f,rfl⟩ := D.onto b
    rw [← D.deck_reduce, he, he, ← ep, ← D.deck_expand]
    ext i
    change D.red ((D.expand (D.branch s (D.χ d)) f).coeff i) =
      ↑(z ^ i) * D.red ((D.expand s f).coeff i)
    rw [D.substitute, map_mul]
    dsimp only [z]
    rw [← map_zpow]
    rfl
  obtain ⟨u,v,hv,rfl⟩ := IsFractionRing.div_surjective D.B x
  have nz : algebraMap D.B L v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D.B L)).mpr (nonZeroDivisors.ne_zero hv)
  rw [map_div₀, map_div₀,
    div_eq_iff ((map_ne_zero C.emb).mpr ((map_ne_zero (D.generic (D.incl d))).mpr nz)),
    base, base, ← tmul, ← map_mul, div_mul_cancel₀ _ nz]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_63964.main := by
  intro p hp k _ _ _ L _ _ _ _ _ P _ μ _ a n hn hnp D α hα
  obtain ⟨b,d,hd,rfl⟩ := hα
  obtain ⟨C,he⟩ := chartExists D
  let z := Units.map D.red.toMonoidHom (D.χ d : D.Rˣ)
  have hz : IsPrimitiveRoot z n := prim D.red hd (by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp hnp.symm)
  let F : Chart k L a n :=
    { emb := C.emb.comp (D.generic b⁻¹).toRingEquiv.toRingHom
      constants := by intro c; simpa using C.constants c
      localParam := by simpa using C.localParam }
  have ht (x : L) (j : ℤ) :
      (F.emb (μ (D.sp (b * D.incl d * b⁻¹)) x)).coeff j =
        ↑(z ^ j) * (F.emb x).coeff j := by
    rw [D.specialize]
    change (C.emb (D.generic b⁻¹ (D.generic _ x))).coeff j =
      (twist z (C.emb (D.generic b⁻¹ x))).coeff j
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_assoc b, inv_mul_cancel_left,
      map_mul, AlgEquiv.mul_apply, rotate D C d he]
  exact ⟨F,z,hz,ht,decomp F _ z hn hz ht,inertia F⟩
