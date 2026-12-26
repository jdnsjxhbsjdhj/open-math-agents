import OMAStatements.S_mo_255850
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_255850

abbrev NZ := {v : Fin 2 → ℂ // v ≠ 0}

noncomputable def mk' (v : NZ) : P1 := Projectivization.mk ℂ v.1 v.2

lemma co (j : Fin 2) : Continuous fun v : NZ => v.1 j :=
  (continuous_apply j).comp continuous_subtype_val

lemma mk_eq (v w : Fin 2 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw ↔ v 0 * w 1 = v 1 * w 0 := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := by
        intro h1
        apply hw
        ext i
        fin_cases i <;> simp [h0, h1]
      refine ⟨v 1 / w 1, ?_⟩
      have h2 : v 0 = 0 := by simpa [h0, h1] using h
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · refine ⟨v 0 / w 0, ?_⟩
      ext i
      fin_cases i
      · simp [h0]
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
        field_simp
        linear_combination h

lemma mk'_cont : Continuous mk' := continuous_coinduced_rng

lemma mk'_surj : Function.Surjective mk' := by
  intro l
  exact ⟨⟨l.rep, l.rep_nonzero⟩, l.mk_rep⟩

lemma mk'_open : IsOpenMap mk' := by
  intro U hU
  change IsOpen (mk' ⁻¹' (mk' '' U))
  have : mk' ⁻¹' (mk' '' U) = ⋃ c : ℂˣ, (fun w : NZ =>
      (⟨(c : ℂ) • w.1, smul_ne_zero c.ne_zero w.2⟩ : NZ)) ⁻¹' U := by
    ext w
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ v.2 w.2).1 h
      refine ⟨a, ?_⟩
      convert hv using 1
      exact Subtype.ext ha
    · rintro ⟨c, hc⟩
      exact ⟨_, hc, (Projectivization.mk_eq_mk_iff ℂ _ _ _ w.2).2 ⟨c, rfl⟩⟩
  rw [this]
  refine isOpen_iUnion fun c => hU.preimage ?_
  have h : Continuous fun w : NZ => (c : ℂ) • w.1 := continuous_subtype_val.const_smul (c : ℂ)
  exact Continuous.subtype_mk h _

lemma mk'_oq : IsOpenQuotientMap mk' := ⟨mk'_surj, mk'_cont, mk'_open⟩

instance : CompactSpace P1 := by
  let S := Metric.sphere (0 : Fin 2 → ℂ) 1
  have hS : ∀ v : S, v.1 ≠ 0 := fun v => ne_zero_of_mem_unit_sphere v
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hc : Continuous (fun v : S => mk' ⟨v.1, hS v⟩) :=
    mk'_cont.comp (Continuous.subtype_mk continuous_subtype_val _)
  refine Function.Surjective.compactSpace (f := fun v : S => mk' ⟨v.1, hS v⟩) hc ?_
  intro l
  obtain ⟨v, rfl⟩ := mk'_surj l
  have hn : (‖v.1‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 v.2
  refine ⟨⟨(‖v.1‖ : ℂ)⁻¹ • v.1, ?_⟩, ?_⟩
  · have := norm_ne_zero_iff.2 v.2
    simp [S, norm_smul, this]
  · refine (mk_eq _ _ _ _).2 ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

def Q (p : C3 × ℂ) (v : Fin 2 → ℂ) : Prop :=
  p.1.1 * v 1 = (p.2 - p.1.2.2) * v 0 ∧ (p.2 + p.1.2.2) * v 1 = p.1.2.1 * v 0

lemma Q_all (p : C3 × ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0) (h : Q p v) (w : Fin 2 → ℂ) (hw : w ≠ 0)
    (e : Projectivization.mk ℂ w hw = Projectivization.mk ℂ v hv) : Q p w := by
  obtain ⟨a, rfl⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 e
  obtain ⟨h1, h2⟩ := h
  constructor <;> simp only [Pi.smul_apply, smul_eq_mul]
  · linear_combination a * h1
  · linear_combination a * h2

noncomputable def mkR (p : C3 × ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0) (h0 : fam p.1 = p.2 ^ 2)
    (h : Q p v) : R :=
  ⟨(p, Projectivization.mk ℂ v hv), h0, Q_all p v hv h⟩

lemma R_closed : IsClosed {r : (C3 × ℂ) × P1 | fam r.1.1 = r.1.2 ^ 2 ∧
    ∀ (v : Fin 2 → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = r.2 → r.1.1.1 * v 1 = (r.1.2 - r.1.1.2.2) * v 0 ∧
    (r.1.2 + r.1.1.2.2) * v 1 = r.1.1.2.1 * v 0} := by
  have hq : IsOpenQuotientMap (Prod.map (id : C3 × ℂ → C3 × ℂ) mk') :=
    IsOpenQuotientMap.id.prodMap mk'_oq
  rw [← hq.isQuotientMap.isClosed_preimage]
  have : (Prod.map (id : C3 × ℂ → C3 × ℂ) mk') ⁻¹' {r : (C3 × ℂ) × P1 | fam r.1.1 = r.1.2 ^ 2 ∧
    ∀ (v : Fin 2 → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = r.2 → r.1.1.1 * v 1 = (r.1.2 - r.1.1.2.2) * v 0 ∧
    (r.1.2 + r.1.1.2.2) * v 1 = r.1.1.2.1 * v 0} =
    {q : (C3 × ℂ) × NZ | fam q.1.1 = q.1.2 ^ 2 ∧ q.1.1.1 * q.2.1 1 = (q.1.2 - q.1.1.2.2) * q.2.1 0 ∧
    (q.1.2 + q.1.1.2.2) * q.2.1 1 = q.1.1.2.1 * q.2.1 0} := by
    ext ⟨p, v⟩
    exact ⟨fun h => ⟨h.1, h.2 v.1 v.2 rfl⟩, fun h => ⟨h.1, Q_all p v.1 v.2 h.2⟩⟩
  rw [this]
  unfold fam
  have e0 : Continuous fun q : (C3 × ℂ) × NZ => q.2.1 0 := (co 0).comp continuous_snd
  have e1 : Continuous fun q : (C3 × ℂ) × NZ => q.2.1 1 := (co 1).comp continuous_snd
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_eq (Continuous.mul (by fun_prop) e1) (Continuous.mul (by fun_prop) e0)).inter
     (isClosed_eq (Continuous.mul (by fun_prop) e1) (Continuous.mul (by fun_prop) e0)))

lemma toW_cont : Continuous toW :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

lemma toW_proper : IsProperMap toW := by
  have h1 : IsProperMap (fun r : R => r.1.1) :=
    (isProperMap_fst_of_compactSpace (X := C3 × ℂ) (Y := P1)).comp
      R_closed.isClosedEmbedding_subtypeVal.isProperMap
  exact isProperMap_of_comp_of_inj toW_cont continuous_subtype_val h1 Subtype.val_injective

lemma toW_surj : Function.Surjective toW := by
  rintro ⟨⟨⟨x, y, z⟩, s⟩, h⟩
  have h' : x * y + z ^ 2 = s ^ 2 := h
  suffices ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ Q ((x, y, z), s) v by
    obtain ⟨v, hv, hQ⟩ := this
    exact ⟨mkR _ v hv h hQ, rfl⟩
  by_cases h1 : (![x, s - z] : Fin 2 → ℂ) = 0
  · have a0 : x = 0 := congrFun h1 0
    have a1 : s - z = 0 := congrFun h1 1
    by_cases h2 : (![s + z, y] : Fin 2 → ℂ) = 0
    · have b0 : s + z = 0 := congrFun h2 0
      have b1 : y = 0 := congrFun h2 1
      refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
      simp [Q, a0, a1, b1]
    · refine ⟨_, h2, ?_⟩
      constructor
      · change x * y = (s - z) * (s + z)
        linear_combination h'
      · change (s + z) * y = y * (s + z)
        ring
  · refine ⟨_, h1, ?_⟩
    constructor
    · change x * (s - z) = (s - z) * x
      ring
    · change (s + z) * (s - z) = y * x
      linear_combination -h'

lemma toW_inj (r r' : R) (h : toW r = toW r') (h0 : (toW r).1.1 ≠ 0) : r = r' := by
  obtain ⟨⟨⟨⟨x, y, z⟩, s⟩, l⟩, h1, h2⟩ := r
  obtain ⟨⟨p, l'⟩, h1', h2'⟩ := r'
  have hp : ((x, y, z), s) = p := congrArg Subtype.val h
  subst hp
  obtain ⟨v, rfl⟩ := mk'_surj l
  obtain ⟨w, rfl⟩ := mk'_surj l'
  obtain ⟨a, b⟩ := h2 v.1 v.2 rfl
  obtain ⟨c, d⟩ := h2' w.1 w.2 rfl
  dsimp only at a b c d
  have : mk' v = mk' w := by
    refine (mk_eq _ _ _ _).2 ?_
    by_contra hD
    have hD := sub_ne_zero.2 hD
    apply h0
    have e1 : x = 0 := (mul_eq_zero.1 (show x * _ = 0 by
      linear_combination v.1 0 * c - w.1 0 * a)).resolve_right hD
    have e2 : y = 0 := (mul_eq_zero.1 (show y * _ = 0 by
      linear_combination v.1 1 * d - w.1 1 * b)).resolve_right hD
    have e3 : s - z = 0 := (mul_eq_zero.1 (show (s - z) * _ = 0 by
      linear_combination v.1 1 * c - w.1 1 * a)).resolve_right hD
    have e4 : s + z = 0 := (mul_eq_zero.1 (show (s + z) * _ = 0 by
      linear_combination v.1 0 * d - w.1 0 * b)).resolve_right hD
    have e5 : z = 0 := by linear_combination (e4 - e3) / 2
    change (x, y, z) = 0
    rw [e1, e2, e5]; rfl
  exact Subtype.ext (Prod.ext rfl this)

lemma oe {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (g : Y → X)
    (hf : Continuous f) (ho : IsOpen (Set.range f)) (hg : ContinuousOn g (Set.range f))
    (h : ∀ x, g (f x) = x) : Topology.IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf (Function.LeftInverse.injective h) ?_
  intro U hU
  have : f '' U = Set.range f ∩ g ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, by simpa [h] using hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, by simpa [h] using hx, rfl⟩
  rw [this]
  exact hg.isOpen_inter_preimage ho hU

/-- ratio of coordinates -/
noncomputable def rat (i j : Fin 2) (l : P1) : ℂ := l.rep i / l.rep j

lemma rat_mk (i j : Fin 2) (v : NZ) : rat i j (mk' v) = v.1 i / v.1 j := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
  unfold rat mk'
  rw [← ha]
  have := a.ne_zero
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
  exact mul_div_mul_left _ _ this

def U (j : Fin 2) : Set P1 := {l | l.rep j ≠ 0}

lemma mem_U (j : Fin 2) (v : NZ) : mk' v ∈ U j ↔ v.1 j ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
  unfold U mk'
  rw [Set.mem_setOf_eq, ← ha]
  simp [Units.smul_def]

lemma U_open (j : Fin 2) : IsOpen (U j) := by
  rw [← mk'_oq.isQuotientMap.isOpen_preimage]
  have : mk' ⁻¹' U j = {v : NZ | v.1 j ≠ 0} := by ext v; exact mem_U j v
  rw [this]
  exact isOpen_ne_fun (co j) continuous_const

lemma rat_cont (i j : Fin 2) : ContinuousOn (rat i j) (U j) := by
  intro l hl
  obtain ⟨v, rfl⟩ := mk'_surj l
  apply ContinuousAt.continuousWithinAt
  rw [← mk'_oq.continuousAt_comp_iff]
  have : rat i j ∘ mk' = fun v : NZ => v.1 i / v.1 j := funext (rat_mk i j)
  rw [this]
  exact ContinuousAt.div (co i).continuousAt (co j).continuousAt ((mem_U j v).1 hl)

lemma ne1 (a : ℂ) : (![a, 1] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
lemma ne2 (a : ℂ) : (![1, a] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)

noncomputable def phi (q : ℂ × ℂ × ℂ) : R :=
  mkR ((q.1 * (2 * q.2.2 - q.1 * q.2.1), q.2.1, q.1 * q.2.1 - q.2.2), q.2.2) ![q.1, 1] (ne1 _)
    (by simp only [fam]; ring) (by constructor <;> simp <;> ring)

noncomputable def psi (q : ℂ × ℂ × ℂ) : R :=
  mkR ((q.2.1, q.1 * (2 * q.2.2 - q.1 * q.2.1), q.2.2 - q.1 * q.2.1), q.2.2) ![1, q.1] (ne2 _)
    (by simp only [fam]; ring) (by constructor <;> simp <;> ring)

lemma phi_cont : Continuous phi := by
  have h : Continuous fun q : ℂ × ℂ × ℂ => (![q.1, 1] : Fin 2 → ℂ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_const
  exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
    (mk'_cont.comp (Continuous.subtype_mk h fun q => ne1 q.1))) _

lemma psi_cont : Continuous psi := by
  have h : Continuous fun q : ℂ × ℂ × ℂ => (![1, q.1] : Fin 2 → ℂ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
  exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
    (mk'_cont.comp (Continuous.subtype_mk h fun q => ne2 q.1))) _

lemma phi_range : Set.range phi = {r : R | r.1.2 ∈ U 1} := by
  ext r
  constructor
  · rintro ⟨q, rfl⟩
    exact (mem_U 1 ⟨_, ne1 q.1⟩).2 (by simp)
  · intro hr
    obtain ⟨⟨⟨⟨x, y, z⟩, s⟩, l⟩, h1, h2⟩ := r
    obtain ⟨v, rfl⟩ := mk'_surj l
    have hv : v.1 1 ≠ 0 := (mem_U 1 v).1 hr
    obtain ⟨a, b⟩ := h2 v.1 v.2 rfl
    dsimp only at a b
    have hz : v.1 0 / v.1 1 * y - s = z := by field_simp; linear_combination -b
    refine ⟨(v.1 0 / v.1 1, y, s), Subtype.ext (Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext rfl hz)) rfl) ?_)⟩
    · change v.1 0 / v.1 1 * (2 * s - v.1 0 / v.1 1 * y) = x
      have : 2 * s - v.1 0 / v.1 1 * y = s - z := by linear_combination -hz
      rw [this]; field_simp; linear_combination -a
    · refine (mk_eq _ _ _ _).2 ?_
      simp [hv]

lemma psi_range : Set.range psi = {r : R | r.1.2 ∈ U 0} := by
  ext r
  constructor
  · rintro ⟨q, rfl⟩
    exact (mem_U 0 ⟨_, ne2 q.1⟩).2 (by simp)
  · intro hr
    obtain ⟨⟨⟨⟨x, y, z⟩, s⟩, l⟩, h1, h2⟩ := r
    obtain ⟨v, rfl⟩ := mk'_surj l
    have hv : v.1 0 ≠ 0 := (mem_U 0 v).1 hr
    obtain ⟨a, b⟩ := h2 v.1 v.2 rfl
    dsimp only at a b
    have hz : s - v.1 1 / v.1 0 * x = z := by field_simp; linear_combination -a
    refine ⟨(v.1 1 / v.1 0, x, s), Subtype.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ hz)) rfl) ?_)⟩
    · change v.1 1 / v.1 0 * (2 * s - v.1 1 / v.1 0 * x) = y
      have : 2 * s - v.1 1 / v.1 0 * x = s + z := by linear_combination hz
      rw [this]; field_simp; linear_combination b
    · refine (mk_eq _ _ _ _).2 ?_
      simp [hv]

lemma sec_cont : Continuous fun r : R => r.1.2 := continuous_snd.comp continuous_subtype_val

lemma phi_oe : Topology.IsOpenEmbedding phi := by
  refine oe phi (fun r => (rat 0 1 r.1.2, r.1.1.1.2.1, r.1.1.2)) phi_cont ?_ ?_ ?_
  · rw [phi_range]; exact (U_open 1).preimage sec_cont
  · rw [phi_range]
    refine ContinuousOn.prodMk ((rat_cont 0 1).comp sec_cont.continuousOn fun r hr => hr) ?_
    exact Continuous.continuousOn (by fun_prop)
  · intro q
    refine Prod.ext ((rat_mk 0 1 ⟨_, ne1 q.1⟩).trans (by simp)) rfl

lemma psi_oe : Topology.IsOpenEmbedding psi := by
  refine oe psi (fun r => (rat 1 0 r.1.2, r.1.1.1.1, r.1.1.2)) psi_cont ?_ ?_ ?_
  · rw [psi_range]; exact (U_open 0).preimage sec_cont
  · rw [psi_range]
    refine ContinuousOn.prodMk ((rat_cont 1 0).comp sec_cont.continuousOn fun r hr => hr) ?_
    exact Continuous.continuousOn (by fun_prop)
  · intro q
    refine Prod.ext ((rat_mk 1 0 ⟨_, ne2 q.1⟩).trans (by simp)) rfl

lemma fam_fderiv (p : C3) : fderiv ℂ fam p = 0 ↔ p = 0 := by
  obtain ⟨x, y, z⟩ := p
  have h1 : HasFDerivAt (fun p : C3 => p.1) (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)) (x, y, z) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : C3 => p.2.1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) (x, y, z) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).hasFDerivAt
  have h3 : HasFDerivAt (fun p : C3 => p.2.2) ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) (x, y, z) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).hasFDerivAt
  have h : HasFDerivAt fam _ (x, y, z) := (h1.mul h2).add (h3.pow 2)
  rw [h.fderiv]
  constructor
  · intro h
    have a := DFunLike.congr_fun h ((1, 0, 0) : C3)
    have b := DFunLike.congr_fun h ((0, 1, 0) : C3)
    have c := DFunLike.congr_fun h ((0, 0, 1) : C3)
    simp at a b c
    simp [a, b, c]
  · intro h
    simp only [Prod.mk_eq_zero] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    ext <;> simp

lemma fibre (s : ℂ) (hs : s ≠ 0) :
    ∃ h : {r : R // r.1.1.2 = s} ≃ₜ {p : C3 // fam p = s ^ 2}, ∀ r, (h r).1 = r.1.1.1.1 := by
  let f : {r : R // r.1.1.2 = s} → {p : C3 // fam p = s ^ 2} :=
    fun r => ⟨r.1.1.1.1, by rw [r.1.2.1, r.2]⟩
  let j : {p : C3 // fam p = s ^ 2} → W := fun p => ⟨(p.1, s), p.2⟩
  have hj : Continuous j := Continuous.subtype_mk (by fun_prop) _
  have hji : Function.Injective j := fun p q h =>
    Subtype.ext (congrArg (fun w : W => w.1.1) h)
  have hjf : ∀ r, j (f r) = toW r.1 := fun r => Subtype.ext (Prod.ext rfl r.2.symm)
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hcl : IsClosedMap f := by
    intro C hC
    have h1 : IsClosed {r : R | r.1.1.2 = s} := isClosed_eq (by fun_prop) (by fun_prop)
    have h2 := toW_proper.isClosedMap _ (h1.isClosedEmbedding_subtypeVal.isClosedMap _ hC)
    convert h2.preimage hj using 1
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.1, ⟨r, hr, rfl⟩, (hjf r).symm⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩
      exact ⟨r, hr, hji ((hjf r).trans h)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro r r' h
      have h' := congrArg j h
      rw [hjf, hjf] at h'
      refine Subtype.ext (toW_inj _ _ h' ?_)
      intro h0
      have h1 := r.1.2.1
      have h0 : r.1.1.1.1 = 0 := h0
      rw [h0, r.2] at h1
      apply hs
      simpa [fam] using h1.symm
    · intro p
      obtain ⟨r, hr⟩ := toW_surj (j p)
      have : r.1.1 = (p.1, s) := congrArg Subtype.val hr
      exact ⟨⟨r, by rw [this]⟩, Subtype.ext (by change r.1.1.1 = p.1; rw [this])⟩
  exact ⟨(Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf hcl, fun r => rfl⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_255850.main := by
  refine ⟨fam_fderiv, ⟨phi, psi, phi_oe, psi_oe, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩,
    ⟨toW_proper, toW_surj, toW_inj, ?_⟩, fibre⟩
  · rw [phi_range, psi_range, Set.eq_univ_iff_forall]
    intro r
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, U, not_or, not_not] at h
    apply r.1.2.rep_nonzero
    ext i
    fin_cases i
    · exact h.2
    · exact h.1
  · intro a y s ha
    refine Subtype.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl) ?_)
    · change y = a⁻¹ * (2 * s - a⁻¹ * (a * (2 * s - a * y)))
      field_simp; ring
    · change a * y - s = s - a⁻¹ * (a * (2 * s - a * y))
      field_simp; ring
    · refine (mk_eq _ _ _ _).2 ?_
      simp [ha]
  · intro q q' h h0
    have h1 := (mk_eq _ _ (ne1 q.1) (ne2 q'.1)).1 (congrArg (fun r : OMA.S_mo_255850.R => r.1.2) h)
    simp [h0] at h1
  · intro l
    obtain ⟨v, rfl⟩ := mk'_surj l
    exact ⟨mkR ((0, 0) : OMA.S_mo_255850.C3 × ℂ) v.1 v.2 (by simp [OMA.S_mo_255850.fam]) (by simp [Q]), rfl⟩
