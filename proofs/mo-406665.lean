import OMAStatements.S_mo_406665

/-!
Source: https://mathoverflow.net/questions/406665
Credit: @Cameron-Lyons (Codex)

When h(1,1)=1 and the top intersection vanishes on W, this is the
unique hyperplane on which it vanishes. On w+W the restriction has
a unique center of symmetry, since a second one would give a period
and hence a radical vector for the quadratic term. This recovers the
Kähler line intrinsically over the rationals. We carry out the descent,
including the fixed field calculation for arbitrary automorphisms of C.
-/

namespace OMA.S_mo_406665
noncomputable section
open Module

variable {b : ℕ}

open MvPolynomial

/-- Extend a change of coordinates on the pure transcendental algebra to ℂ. -/
lemma extendPolynomial {K : Type} [Field K] [Algebra K ℂ] {ι : Type} {v : ι → ℂ}
    (h : IsTranscendenceBasis K v) (σ : MvPolynomial ι K ≃+* MvPolynomial ι K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ p, τ (aeval v p) = aeval v (σ p) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let e := h.1.aevalEquiv.toRingEquiv
  have hm (q) : algebraMap _ ℂ (e q) = aeval v q := rfl
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ ((e.symm.trans σ).trans e),fun p => ?_⟩
  rw [← hm,IsAlgClosure.equivOfEquiv_algebraMap]
  simpa using hm (σ p)

lemma extendSubfield (K : Type) [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ (σ x) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨τ,hτ⟩ := extendPolynomial hs (mapEquiv s σ)
  exact ⟨τ,fun x => by simpa using hτ (C x)⟩

/-- A number fixed by every automorphism of ℂ lies in the base field: it is algebraic
(otherwise negate a transcendence basis through it), hence Galois descent applies. -/
lemma fixed_rational {F : Type} [Field F] [CharZero F] [Algebra F ℂ] (z : ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ r : F, algebraMap F ℂ r = z := by
  have hz : IsAlgebraic F z := by
    by_contra ht
    obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset (s := {z})
      (algebraicIndependent_unique_type_iff.mpr ht)
    let f := bind₁ (R := F) fun i : s => -X i
    have hff : f.comp f = AlgHom.id F _ := by ext; simp [f]
    obtain ⟨τ,hτ⟩ := extendPolynomial hb (AlgEquiv.ofAlgHom f f hff hff)
    have hx : _ = aeval _ (f _) := hτ (X ⟨z,hs rfl⟩)
    simp [f,h,self_eq_neg] at hx
    exact ht (hx ▸ isAlgebraic_zero)
  let K := algebraicClosure F ℂ
  let x : K := ⟨z,hz.isIntegral⟩
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).mpr fun σ => by
    obtain ⟨τ,hτ⟩ := extendSubfield K σ
    exact Subtype.ext ((hτ x).symm.trans (h τ))
  exact ⟨r,congrArg Subtype.val hr⟩

variable {n : ℕ} {D : Data b} {u v x y z : V b}

def twist (σ : ℂ ≃+* ℂ) : V b ≃+* V b := RingEquiv.piCongrRight fun _ => σ

@[simp] lemma twist_smul (σ : ℂ ≃+* ℂ) (c : ℂ) (x : V b) :
    twist σ (c • x) = σ c • twist σ x := by ext; simp [twist]

@[simp] lemma twist_symm (σ : ℂ ≃+* ℂ) (x : V b) :
    twist σ (twist σ.symm x) = x := by ext; simp [twist]

lemma twist_vol (D : Data b) (σ : ℂ ≃+* ℂ) (x : V b) :
    D.vol (twist σ x) = σ (D.vol x) :=
  (comp_aeval_apply x σ.toRingHom.toRatAlgHom D.P).symm

lemma eval_line (D : Data b) (x u : V b) (t : ℂ) :
    Polynomial.eval t (D.line x u) = D.vol (x + t • u) := by
  unfold Data.vol Data.line
  induction D.P using MvPolynomial.induction_on <;> simp [*,-Polynomial.X_mul_C]

namespace Kahler

lemma vol_ne (h : Kahler D n) : D.vol D.w ≠ 0 := fun he => by simpa [he] using h.positive

lemma reflect (h : Kahler D n) (hx : x ∈ D.H) (hv : v ∈ D.W) :
    D.vol (x-v) = D.vol (x+v) := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  simpa only [sub_eq_add_neg,neg_add,inv_neg,inv_one,neg_one_smul] using h.types x hx y hy z hz (-1) (by norm_num)

lemma zero_W (h : Kahler D n) (ho : Odd n) (hv : v ∈ D.W) : D.vol v = 0 := by
  have he := h.reflect D.H.zero_mem hv
  rw [zero_sub,zero_add,← neg_one_smul ℂ v,h.homogeneous,ho.neg_one_pow,neg_one_mul] at he
  exact neg_eq_self.1 he

lemma pure (h : Kahler D n) (hx : x ∈ D.H) (hu : u ∈ D.A ∨ u ∈ D.B) :
    D.vol (x+u) = D.vol x := by
  have step (t : ℂ) (ht : t ≠ 0) : D.vol (x+t • u) = D.vol (x+u) := by
    rcases hu with hy|hz
    · simpa using h.types x hx u hy 0 D.B.zero_mem t ht
    · simpa using h.types x hx 0 D.A.zero_mem u hz t⁻¹ (inv_ne_zero ht)
  have he : D.line x u = Polynomial.C (D.vol (x+u)) := Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun t ht => by simp [eval_line,step t ht])
  simpa [he] using eval_line D x u 0

lemma w_ne (h : Kahler D n) (ho : ∀ v ∈ D.W, D.vol v = 0) : D.w ≠ 0 :=
  fun he => h.vol_ne (ho _ (he ▸ D.W.zero_mem))

lemma split (h : Kahler D n) (ho : ∀ v ∈ D.W, D.vol v = 0) (one : finrank ℂ D.H = 1) (x : V b) :
    ∃ a : ℂ, x - a • D.w ∈ D.W := by
  obtain ⟨y,z,hy,hz,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h.decompose.2 x
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨D.w,h.type11⟩ : D.H)
    fun e => h.w_ne ho (congrArg Subtype.val e)).mp one ⟨y,hy⟩
  have hy' : a • D.w = y := congrArg Subtype.val ha
  exact ⟨a,by rwa [← hy',add_sub_cancel_left]⟩

lemma descend_W (h : Kahler D n) (ho : ∀ v ∈ D.W, D.vol v = 0) (one : finrank ℂ D.H = 1)
    (σ : ℂ ≃+* ℂ) (hu : u ∈ D.W) : twist σ u ∈ D.W := by
  have key (u : V b) (hu : u ∈ D.A ∨ u ∈ D.B) : twist σ u ∈ D.W := by
    obtain ⟨a,ha⟩ := h.split ho one (twist σ u)
    by_cases he : a = 0
    · simpa [he] using ha
    obtain ⟨c,hc⟩ := h.split ho one (twist σ D.w)
    let d := -(c/a)
    have hm := D.W.add_mem hc (D.W.smul_mem d ha)
    rw [smul_sub,smul_smul,sub_add_sub_comm,← add_smul,show c + d*a = 0 by unfold d;field_simp;ring,
      zero_smul,sub_zero,show twist σ D.w + d • twist σ u = twist σ (D.w + σ.symm d • u) by simp] at hm
    have := ho _ hm
    rw [twist_vol,h.pure h.type11 (hu.imp (D.A.smul_mem _) (D.B.smul_mem _))] at this
    simp [h.vol_ne] at this
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add]
  exact D.W.add_mem (key y (.inl hy)) (key z (.inr hz))

/-- A polynomial periodic under a translation is constant along every
parallel affine line. Here all the lines are in w + W. -/
lemma period_second (D : Data b) (hu : u ∈ D.W)
    (hp : ∀ z ∈ D.W, D.vol (D.w + (z+u)) = D.vol (D.w+z))
    (hv : v ∈ D.W) : D.second (u+v) = D.second v := by
  have ht (z : V b) (hz : z ∈ D.W) (t : ℂ) : D.vol (D.w + z + t • u) = D.vol (D.w + z) := by
    have mul (k : ℕ) : D.vol (D.w + (z+(k:ℂ) • u)) = D.vol (D.w+z) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,add_smul,one_smul,← add_assoc z]
        exact (hp _ (D.W.add_mem hz (D.W.smul_mem _ hu))).trans ih
    have he : D.line (D.w+z) u = Polynomial.C (D.vol (D.w+z)) := Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective Nat.cast_injective).mono
        (by rintro _ ⟨k,rfl⟩; simp [eval_line,add_assoc,mul]))
    rw [← eval_line,he,Polynomial.eval_C]
  rw [Data.second,Data.second,show D.line D.w (u+v) = D.line D.w v from Polynomial.funext fun t => by
    rw [eval_line,eval_line,smul_add,add_comm (_ • u),← add_assoc]
    exact ht _ (D.W.smul_mem _ hv) _]

lemma second_zero (D : Data b) : D.second 0 = 0 := by
  simp [Data.second,show D.line D.w 0 = Polynomial.C (D.vol D.w) from
    Polynomial.funext fun t => by simp [eval_line]]

lemma center_unique (h : Kahler D n) (hn : 2 ≤ n) (hu : u ∈ D.W)
    (he : ∀ v ∈ D.W, D.vol ((D.w+u)-v) = D.vol ((D.w+u)+v)) : u = 0 := by
  have hp (z : V b) (hz : z ∈ D.W) : D.vol (D.w + (z+(u+u))) = D.vol (D.w+z) := by
    rw [show D.w + (z+(u+u)) = D.w + u + (u+z) by abel,
      ← he _ (D.W.add_mem hu hz),show D.w + u - (u+z) = D.w - z by abel,h.reflect h.type11 hz]
  have hh (v : V b) (hv : v ∈ D.W) := period_second D (D.W.add_mem hu hu) hp hv
  have h0 := hh 0 D.W.zero_mem
  rw [add_zero,second_zero] at h0
  exact two_nsmul_eq_zero.1 ((two_nsmul u).trans
    (h.lefschetz hn _ (D.W.add_mem hu hu) fun v hv => by rw [hh v hv,h0,zero_add]))

lemma descend_axis (h : Kahler D n) (hn : 2 ≤ n) (ho : ∀ v ∈ D.W, D.vol v = 0) (one : finrank ℂ D.H = 1)
    (σ : ℂ ≃+* ℂ) : ∃ c : ℂ, c ≠ 0 ∧ twist σ D.w = c • D.w := by
  obtain ⟨c,hc⟩ := h.split ho one (twist σ D.w)
  have hc' : c ≠ 0 := by
    rintro rfl
    simpa [twist_vol,h.vol_ne] using ho (twist σ D.w) (by simpa using hc)
  have hz := h.center_unique hn (u := c⁻¹ • twist σ D.w - D.w) (by
    have := D.W.smul_mem c⁻¹ hc
    rwa [smul_sub,inv_smul_smul₀ hc'] at this) fun v hv => by
    simpa only [add_sub_cancel,← twist_vol,map_sub,map_add,twist_smul,RingEquiv.apply_symm_apply,
      twist_symm] using congrArg σ (h.reflect (D.H.smul_mem (σ.symm c⁻¹) h.type11)
        (h.descend_W ho one σ.symm hv))
  exact ⟨c,hc',(inv_smul_eq_iff₀ hc').mp (sub_eq_zero.mp hz)⟩

lemma approx_line {r : Fin b → ℚ} {t : ℝ}
    (hr : rat r ∈ D.H) (ht : ∀ i, D.base i = t * (r i:ℝ)) : kodaira D := by
  intro ε hε
  obtain ⟨B,hB⟩ := Finite.exists_le fun i => |(r i : ℝ)|
  obtain ⟨q,hq⟩ := exists_rat_near t (div_pos hε (by positivity : (0:ℝ) < |B|+1))
  refine ⟨fun i => q * r i,by convert D.H.smul_mem (q:ℂ) hr; ext; simp [rat],fun i => ?_⟩
  have : |(r i : ℝ)| ≤ B := hB i
  rw [lt_div_iff₀ (by positivity)] at hq
  rw [Rat.cast_mul,ht,← sub_mul,abs_mul,abs_sub_comm]
  nlinarith [abs_nonneg (t - q),le_abs_self B]

lemma basic (h : Kahler D n) (hz : D.A = ⊥) : kodaira D := by
  have hb : D.B = ⊥ := eq_bot_iff.2 fun x hx => by
    simpa [conjugate,funext_iff,hz] using (h.opposite x).1 hx
  have ht : D.H = ⊤ := by
    simpa only [Data.W,hz,hb,sup_bot_eq] using h.decompose.sup_eq_top
  intro ε hε
  choose r hr using fun i => exists_rat_near (D.base i) hε
  exact ⟨r,ht ▸ trivial,fun i => (abs_sub_comm _ _).trans_lt (hr i)⟩

lemma rational_axis (h : Kahler D n) (hn : 2 ≤ n) (one : finrank ℂ D.H = 1)
    (ho : ∀ v ∈ D.W, D.vol v = 0) : kodaira D := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (h.w_ne ho)
  have hq (i : Fin b) : ∃ r : ℚ, (r:ℂ) = D.w i / D.w j := by
    apply fixed_rational (F := ℚ)
    intro σ
    obtain ⟨c,hc,he⟩ := h.descend_axis hn ho one σ
    have hf (k : Fin b) : σ (D.w k) = c * D.w k := congrFun he k
    rw [map_div₀,hf,hf,mul_div_mul_left _ _ hc]
  choose r hr using hq
  refine approx_line (t := D.base j) (r := r) ?_ fun i => Complex.ofReal_injective ?_
  · rw [show rat r = (D.w j)⁻¹ • D.w from funext fun i => (hr i).trans (div_eq_inv_mul _ _)]
    exact D.H.smul_mem _ h.type11
  rw [Complex.ofReal_mul,Complex.ofReal_ratCast,hr]
  exact (mul_div_cancel₀ _ hj).symm

lemma criterion (h : Kahler D n) (hc : test n (finrank ℂ D.A) (finrank ℂ D.H)) :
    kodaira D := by
  rcases hc with hz|⟨ho,one⟩
  · exact h.basic (Submodule.finrank_eq_zero.mp hz)
  by_cases hn : 2 ≤ n
  · exact h.rational_axis hn one fun _ => h.zero_W ho
  exact h.basic (h.curves (by omega))

end Kahler

def origin : Cube := fun _ => false

lemma shift_origin (x : Cube) : shift x origin = x := by
  funext i
  simp [shift,origin]

lemma flip_shift (a x : Cube) : shift a (flip x) = flip (shift a x) := by
  funext i
  simp [shift,flip]

lemma flip_flip (x : Cube) : flip (flip x) = x := by
  funext i
  simp [flip]

lemma shift_injective (a : Cube) : Function.Injective (shift a) :=
  fun x y h => funext fun i => by simpa [shift] using congrFun h i

lemma sign_shift (a x : Cube) : sign (shift a x) = sign a * sign x := by
  have hp : parity (shift a x) = xor (parity a) (parity x) := by
    simp only [parity,shift,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  unfold sign
  rw [hp]
  cases parity a <;> cases parity x <;> simp

lemma sign_flip (x : Cube) : sign (flip x) = - sign x := by
  have hp : parity (flip x) = !(parity x) := by
    unfold parity flip
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  unfold sign
  rw [hp]
  cases parity x <;> simp

lemma invariants11 (T : Entries) :
    fixed11 T ↔ ∃ c : ℂ, T = c • identityForm := by
  constructor
  · rintro ⟨hd,ht⟩
    refine ⟨T origin origin,?_⟩
    funext x y
    by_cases hx : y = x
    · subst y
      simpa [identityForm,shift_origin] using ht x origin origin
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hx)
    simp [identityForm,hx,hd x y i hi]
  · rintro ⟨c,rfl⟩
    exact ⟨fun x y i hi => by simp [identityForm,show y ≠ x from fun he => hi (congrFun he.symm i)],
      fun a x y => by simp only [Pi.smul_apply,identityForm,(shift_injective a).eq_iff]⟩

lemma invariants20 (T : Entries) :
    fixed20 T ↔ ∃ c : ℂ, T = c • pairedForm := by
  constructor
  · rintro ⟨_,hd,ht⟩
    refine ⟨T origin (flip origin),?_⟩
    funext x y
    by_cases hx : y = flip x
    · subst y
      simpa [pairedForm,flip_shift,shift_origin,mul_comm] using ht x origin (flip origin)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have he : x i = y i := by
      unfold flip at hi
      cases h₁ : x i <;> cases h₂ : y i <;> simp [h₁,h₂] at hi ⊢
    simp [pairedForm,hx,hd x y i he]
  · rintro ⟨c,rfl⟩
    refine ⟨fun x y => ?_,fun x y i hi => ?_,fun a x y => ?_⟩
    · by_cases hx : y = flip x
      · subst y
        simp [pairedForm,flip_flip,sign_flip]
      simp [pairedForm,hx,show x ≠ flip y from fun he => hx (by rw [he,flip_flip])]
    · simp [pairedForm,show y ≠ flip x from fun he => by simp [he,flip] at hi]
    · simp only [Pi.smul_apply,smul_eq_mul,pairedForm,← flip_shift,
        (shift_injective a).eq_iff,sign_shift]
      split <;> ring

lemma one_fixed (L : Entries → Prop) (T : Entries) (hn : T ≠ 0)
    (ht : ∀ A, L A ↔ ∃ c : ℂ, A = c • T) :
    finrank ℂ (Submodule.span ℂ {A : Entries | L A}) = 1 := by
  rw [show {A | L A} = (Submodule.span ℂ {T} : Set Entries) by
    ext; simp [ht,Submodule.mem_span_singleton,eq_comm],Submodule.span_eq,finrank_span_singleton hn]

lemma ex11 : dim11 = 1 :=
  one_fixed _ _ (fun hz => by simpa [identityForm] using congr_fun₂ hz origin origin) invariants11

lemma ex20 : dim20 = 1 :=
  one_fixed _ _ (fun hz => by
    simpa [pairedForm,sign,parity,origin] using congr_fun₂ hz origin (flip origin)) invariants20

end
end OMA.S_mo_406665

theorem OMA.solution : type_of% @OMA.S_mo_406665.main := by
  exact ⟨fun _ _ _ => OMA.S_mo_406665.Kahler.criterion,
    fun _ _ _ => OMA.S_mo_406665.Kahler.rational_axis,fun _ _ => Or.inl rfl,
    fun T => ⟨OMA.S_mo_406665.invariants11 T,OMA.S_mo_406665.invariants20 T⟩,
    OMA.S_mo_406665.ex11,OMA.S_mo_406665.ex20,Or.inr ⟨⟨1,rfl⟩,OMA.S_mo_406665.ex11⟩,
    by simp [OMA.S_mo_406665.ex20]⟩
