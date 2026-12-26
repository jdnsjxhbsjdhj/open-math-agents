import OMAStatements.S_mo_327031

-- Reduction mo-327031.R2 of On the definition of regular (non-noetherian, commutative) rings
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_327031_R2

open CategoryTheory Filter

universe u v

/-- For a fixed matrix size, assign a bound to each ideal of the integer
polynomial ring in the entries. For any finite collection of these tests and
any threshold, find a matrix over a ring of finite global dimension which
passes the tests but whose column span exceeds the threshold. -/
def H1 : Prop :=
  ∃ (m r : ℕ) (b : Ideal (MvPolynomial (Fin m × Fin r) ℤ) → ℕ),
    ∀ (T : Finset (Ideal (MvPolynomial (Fin m × Fin r) ℤ))) (n : ℕ),
    ∃ (S : CommRingCat.{0}) (f : MvPolynomial (Fin m × Fin r) ℤ →+* S),
      (∃ d : ℕ, ∀ X : ModuleCat.{0} S, HasProjectiveDimensionLE X d) ∧
      (∀ J ∈ T, HasProjectiveDimensionLE (ModuleCat.of S ↥(Ideal.map f J)) (b J)) ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of S
        ↥(Submodule.span S (Set.range fun j k => f (MvPolynomial.X (j, k))))) n

/-- The special case of the Hilbert syzygy theorem needed at infinity. -/
def H2 : Prop :=
  ∀ (m r : ℕ) (I : Ideal (MvPolynomial (Fin m × Fin r) ℤ)), I.FG →
    projectiveDimension (ModuleCat.of (MvPolynomial (Fin m × Fin r) ℤ) ↥I) < ⊤

section

private theorem sumStep {R : Type} [CommRing R] {K F M : ℕ → Type}
    [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (a : ∀ i, K i →ₗ[R] F i) (b : ∀ i, F i →ₗ[R] M i)
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Surjective (b i))
    (he : ∀ i, (a i).range = (b i).ker)
    (hp : ∀ i, Module.Projective R (F i)) (n : ℕ)
    (hk : HasProjectiveDimensionLE (ModuleCat.of R (Π₀ i, K i)) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (Π₀ i, M i)) (n+1) := by
  let g : (Π₀ i, F i) →ₗ[R] (Π₀ i, M i) := DFinsupp.mapRange.linearMap b
  let j : (Π₀ i, K i) →ₗ[R] (Π₀ i, F i) := DFinsupp.mapRange.linearMap a
  have hg : Function.Surjective g :=
    (DFinsupp.mapRange_surjective (fun i => ⇑(b i)) (fun i => map_zero (b i))).mpr hb
  have hj : Function.Injective j :=
    (DFinsupp.mapRange_injective (fun i => ⇑(a i)) (fun i => map_zero (a i))).mpr ha
  have hx : Function.Exact j g := by
    rw [LinearMap.exact_iff]
    unfold j g
    rw [DFinsupp.range_mapRangeLinearMap, DFinsupp.ker_mapRangeLinearMap]
    simp only [he]
  let C := ModuleCat.shortComplexOfCompEqZero j g (LinearMap.ext fun x =>
    (hx (j x)).mpr ⟨x, rfl⟩)
  have hs : C.ShortExact := ModuleCat.shortComplex_shortExact C hx hj hg
  have hh : Projective (ModuleCat.of R (Π₀ i, F i)) :=
    (IsProjective.iff_projective _).mp (Module.Projective.directSum_iff.mpr hp)
  exact (hs.hasProjectiveDimensionLT_X₃_iff n hh).mpr hk

private theorem sumBound {R : Type} [CommRing R] (M : ℕ → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (n : ℕ)
    (h : ∀ i, HasProjectiveDimensionLE (ModuleCat.of R (M i)) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (Π₀ i, M i)) n := by
  induction n generalizing M with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    have hp (i : ℕ) : Module.Projective R (M i) :=
      (IsProjective.iff_projective _).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr (h i))
    exact Module.Projective.directSum_iff.mpr hp
  | succ n ih =>
    let f (i : ℕ) := Finsupp.linearCombination R (id : M i → M i)
    have hf (i) : Function.Surjective (f i) :=
      Finsupp.linearCombination_surjective R Function.surjective_id
    have hk (i) : HasProjectiveDimensionLE (ModuleCat.of R ↥(f i).ker) n :=
      ((LinearMap.shortExact_shortComplexKer (hf i)).hasProjectiveDimensionLT_X₃_iff n
        (by infer_instance)).mp (h i)
    exact sumStep (K := fun i => ↥(f i).ker) (F := fun i => M i →₀ R)
      (fun i => (f i).ker.subtype) f (fun i => (f i).ker.injective_subtype) hf
      (fun i => Submodule.range_subtype _) (fun i => by infer_instance) n
      (ih (fun i => ↥(f i).ker) hk)

private theorem orthogonalBound :
  ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (e : ℕ → R),
    (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) →
    (∀ x : M, ∀ᶠ i in atTop, e i • x = 0) →
    (∀ x : M, (∀ i, e i • x = 0) → x = 0) →
    ∀ n : ℕ, (∀ i, HasProjectiveDimensionLE
      (ModuleCat.of R ↥(LinearMap.range (e i • (LinearMap.id : M →ₗ[R] M)))) n) →
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  intro R _ M _ _ e hid ho hfin hsep n h
  let P (i : ℕ) := e i • (LinearMap.id : M →ₗ[R] M)
  let L (i : ℕ) := (P i).range
  let u : (Π₀ i, ↥(L i)) →ₗ[R] M := DFinsupp.lsum ℕ fun i => (L i).subtype
  have he (i : ℕ) : (P i).comp u = (L i).subtype.comp (DFinsupp.lapply i) := by
    apply DFinsupp.lhom_ext
    intro j y
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    unfold u
    rw [DFinsupp.lsum_single]
    change e i • y.val = ((DFinsupp.single j y : Π₀ k, ↥(L k)) i).val
    rcases y with ⟨_, z, rfl⟩
    by_cases hij : i = j
    · subst i
      rw [DFinsupp.single_eq_same]
      change e j • e j • z = e j • z
      rw [← mul_smul, hid]
    · rw [DFinsupp.single_eq_of_ne hij]
      change e i • e j • z = 0
      rw [← mul_smul, ho _ _ hij, zero_smul]
  have hu : Function.Bijective u := by
    constructor
    · intro x y hxy
      apply DFinsupp.ext
      intro i
      apply (L i).injective_subtype
      exact (DFunLike.congr_fun (he i) x).symm.trans
        ((congrArg (P i) hxy).trans (DFunLike.congr_fun (he i) y))
    · intro y
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hfin y)
      let x : Π₀ i, ↥(L i) :=
        DFinsupp.mk (Finset.range k) fun i => ⟨P i y, y, rfl⟩
      refine ⟨x, sub_eq_zero.mp (hsep _ ?_)⟩
      intro i
      rw [smul_sub, sub_eq_zero]
      apply (DFunLike.congr_fun (he i) x).trans
      change (x i).val = e i • y
      unfold x
      rw [DFinsupp.mk_apply]
      split
      · rfl
      · rename_i hnot
        exact (hk i (le_of_not_gt (mt Finset.mem_range.mpr hnot))).symm
  rw [← projectiveDimension_le_iff, ← ModuleCat.projectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of R (Π₀ i, ↥(L i))) (N := ModuleCat.of R M)
    (LinearEquiv.ofBijective u hu), projectiveDimension_le_iff]
  exact sumBound (fun i => ↥(L i)) n h

end

section
variable {R S : Type} [CommRing R] [CommRing S]

private theorem projectiveFinsupp (ι P : Type) [AddCommGroup P] [Module R P]
    (h : Module.Projective R P) : Module.Projective R (ι →₀ P) := by
  classical
  exact Module.Projective.of_equiv' (finsuppLequivDFinsupp R).symm

private theorem freeQuotientBound (q : R →+* S) (hq : Function.Surjective q)
    (hk : Module.Projective R ↥(RingHom.ker q)) (ι : Type) :
    letI := Module.compHom (ι →₀ S) q
    HasProjectiveDimensionLE (ModuleCat.of R (ι →₀ S)) 1 := by
  let _ := Module.compHom S q
  let l : R →ₗ[R] S :=
    { toFun := q
      map_add' := map_add q
      map_smul' := map_mul q }
  let d : (ι →₀ R) →ₗ[R] (ι →₀ S) := Finsupp.mapRange.linearMap l
  have hd : Function.Surjective d := Finsupp.mapRange_surjective l (map_zero l) hq
  let j : (ι →₀ ↥l.ker) →ₗ[R] (ι →₀ R) := Finsupp.mapRange.linearMap l.ker.subtype
  have hj : Function.Injective j :=
    Finsupp.mapRange_injective _ (map_zero l.ker.subtype) l.ker.injective_subtype
  have he : j.range = d.ker := by
    rw [show j = Finsupp.mapRange.linearMap l.ker.subtype from rfl,
      Finsupp.range_mapRange_linearMap _ l.ker.ker_subtype, Submodule.range_subtype,
      show d = Finsupp.mapRange.linearMap l from rfl, Finsupp.ker_mapRange]
  have : Module.Projective R (ι →₀ ↥l.ker) := projectiveFinsupp ι _ hk
  have h : Module.Projective R ↥d.ker := by
    rw [← he]
    exact Module.Projective.of_equiv' (LinearEquiv.ofInjective j hj)
  have ht := LinearMap.shortExact_shortComplexKer hd
  exact ht.hasProjectiveDimensionLT_X₃ 1
    (projective_iff_hasProjectiveDimensionLT_one.mp ((IsProjective.iff_projective _).mp h))
    (by infer_instance)

private theorem transferBound (p : R →+* S) (d : ℕ)
    (hf : ∀ ι : Type, letI := Module.compHom (ι →₀ S) p;
                       HasProjectiveDimensionLE (ModuleCat.of R (ι →₀ S)) d)
    (N : Type) [AddCommGroup N] [Module S N] (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of S N) n) :
    letI := Module.compHom N p
    HasProjectiveDimensionLE (ModuleCat.of R N) (d + n) := by
  induction n generalizing N with
  | zero =>
    let _ := Module.compHom N p
    let _ := Module.compHom (N →₀ S) p
    have hP := (IsProjective.iff_projective N).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
    let f := Finsupp.linearCombination S (id : N → N)
    let i : N →ₗ[R] (N →₀ S) :=
      { toFun := s
        map_add' := map_add s
        map_smul' := fun r x => map_smul s (p r) x }
    let g : (N →₀ S) →ₗ[R] N :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun r x => map_smul f (p r) x }
    let t : Retract (ModuleCat.of R N) (ModuleCat.of R (N →₀ S)) :=
      { i := ModuleCat.ofHom i
        r := ModuleCat.ofHom g
        retract := ModuleCat.hom_ext (LinearMap.ext fun x => DFunLike.congr_fun hs x) }
    have : HasProjectiveDimensionLE (ModuleCat.of R (N →₀ S)) d := hf N
    exact t.hasProjectiveDimensionLT (d+1)
  | succ n ih =>
    let _ := Module.compHom N p
    let _ := Module.compHom (N →₀ S) p
    let f := Finsupp.linearCombination S (id : N → N)
    have fs : Function.Surjective f := Finsupp.linearCombination_surjective S Function.surjective_id
    let g : (N →₀ S) →ₗ[R] N :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun r x => map_smul f (p r) x }
    have hx : HasProjectiveDimensionLE (ModuleCat.of S ↥f.ker) n :=
      ((LinearMap.shortExact_shortComplexKer fs).hasProjectiveDimensionLT_X₃_iff n
        (by infer_instance)).mp h
    have hy : HasProjectiveDimensionLE (ModuleCat.of R ↥g.ker) (d+n) := ih _ hx
    have hu : HasProjectiveDimensionLE (ModuleCat.of R (N →₀ S)) d := hf N
    exact (LinearMap.shortExact_shortComplexKer (f := g) fs).hasProjectiveDimensionLT_X₃
      (d+n+1) hy (hasProjectiveDimensionLT_of_ge (ModuleCat.of R (N →₀ S))
        (d+1) (d+n+1+1) (by omega))

private theorem quotientLift (q : R →+* S) (hq : Function.Surjective q)
    (hk : Module.Projective R ↥(RingHom.ker q)) (N : Type) [AddCommGroup N] [Module S N]
    (h : projectiveDimension (ModuleCat.of S N) < ⊤) :
    letI := Module.compHom N q
    projectiveDimension (ModuleCat.of R N) < ⊤ := by
  let _ := Module.compHom N q
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp h.ne
  exact lt_top_iff_ne_top.mpr ((projectiveDimension_ne_top_iff _).mpr
    ⟨1+n, transferBound q 1 (freeQuotientBound q hq hk) N n hn⟩)

private theorem projFactor (p : R →+* S) (e : R) (hp : Function.Surjective p)
    (he : p e = 1) (hk : ∀ x, p x = 0 → e * x = 0) :
    letI := Module.compHom S p
    Module.Projective R S := by
  let _ := Module.compHom S p
  let u : R →ₗ[R] S :=
    { toFun := p
      map_add' := map_add p
      map_smul' := map_mul p }
  let v := e • (LinearMap.id : R →ₗ[R] R)
  have hker : u.ker ≤ v.ker := fun x hx => hk x hx
  let s := (u.ker.liftQ v hker).comp (u.quotKerEquivOfSurjective hp).symm.toLinearMap
  apply Module.Projective.of_split s u
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hp y
  change u (u.ker.liftQ v hker ((u.quotKerEquivOfSurjective hp).symm
    (u.quotKerEquivOfSurjective hp (u.ker.mkQ x)))) = p x
  rw [LinearEquiv.symm_apply_apply]
  change p (e * x) = p x
  rw [map_mul, he, one_mul]

private theorem descentBound (p : R →+* S) (hp : Function.Surjective p)
    (hP : letI := Module.compHom S p; Module.Projective R S)
    (N : Type) [AddCommGroup N] [Module S N] (n : ℕ)
    (h : letI := Module.compHom N p; HasProjectiveDimensionLE (ModuleCat.of R N) n) :
    HasProjectiveDimensionLE (ModuleCat.of S N) n := by
  induction n generalizing N with
  | zero =>
    let _ := Module.compHom N p
    have h' : Module.Projective R N :=
      (IsProjective.iff_projective N).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    apply Module.Projective.of_lifting_property
    intro M X _ _ _ _ f g hf
    let _ := Module.compHom M p
    let _ := Module.compHom X p
    let fr : M →ₗ[R] X :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun a x => map_smul f (p a) x }
    let gr : N →ₗ[R] X :=
      { toFun := g
        map_add' := map_add g
        map_smul' := fun a x => map_smul g (p a) x }
    obtain ⟨w, hw⟩ := Module.projective_lifting_property fr gr hf
    let l : N →ₗ[S] M :=
      { toFun := w
        map_add' := map_add w
        map_smul' := by
          intro a x
          obtain ⟨b, rfl⟩ := hp a
          exact map_smul w b x }
    exact ⟨l, LinearMap.ext fun x => DFunLike.congr_fun hw x⟩
  | succ n ih =>
    let _ := Module.compHom S p
    let _ := Module.compHom N p
    let _ := Module.compHom (N →₀ S) p
    let f := Finsupp.linearCombination S (id : N → N)
    have fs : Function.Surjective f := Finsupp.linearCombination_surjective S Function.surjective_id
    let g : (N →₀ S) →ₗ[R] N :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun r x => map_smul f (p r) x }
    have hpr : Projective (ModuleCat.of R (N →₀ S)) :=
      (IsProjective.iff_projective _).mp (projectiveFinsupp N S hP)
    have hx : HasProjectiveDimensionLE (ModuleCat.of R ↥g.ker) n :=
      ((LinearMap.shortExact_shortComplexKer (f := g) fs).hasProjectiveDimensionLT_X₃_iff n hpr).mp h
    exact ((LinearMap.shortExact_shortComplexKer fs).hasProjectiveDimensionLT_X₃_iff
      n (by infer_instance)).mpr (ih ↥f.ker hx)

private theorem factorBound (p : R →+* S) (e : R) (hp : Function.Surjective p)
    (he : p e = 1) (hk : ∀ x, p x = 0 → e * x = 0)
    (M : Type) [AddCommGroup M] [Module R M] (N : Type) [AddCommGroup N] [Module S N]
    (g : M →ₛₗ[p] N) (hg : Function.Surjective g) (hz : ∀ x, g x = 0 ↔ e • x = 0) (n : ℕ) :
    HasProjectiveDimensionLE
      (ModuleCat.of R ↥(LinearMap.range (e • (LinearMap.id : M →ₗ[R] M)))) n ↔
    HasProjectiveDimensionLE (ModuleCat.of S N) n := by
  let _ := Module.compHom S p
  let _ := Module.compHom N p
  let L := LinearMap.range (e • (LinearMap.id : M →ₗ[R] M))
  let u : L →ₗ[R] N :=
    { toFun := fun x => g x
      map_add' := fun x y => map_add g x.val y.val
      map_smul' := fun a x => map_smulₛₗ g a x.val }
  have hb : Function.Bijective u := by
    constructor
    · apply (injective_iff_map_eq_zero u).mpr
      rintro ⟨_, x, rfl⟩ hx
      change g (e • x) = 0 at hx
      rw [map_smulₛₗ, he, one_smul] at hx
      exact Subtype.ext ((hz x).mp hx)
    · intro y
      obtain ⟨x, rfl⟩ := hg y
      refine ⟨⟨e • x, x, rfl⟩, ?_⟩
      change g (e • x) = g x
      rw [map_smulₛₗ, he, one_smul]
  have hd := ModuleCat.projectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of R ↥L) (N := ModuleCat.of R N) (LinearEquiv.ofBijective u hb)
  rw [← projectiveDimension_le_iff, hd, projectiveDimension_le_iff]
  have hs := projFactor p e hp he hk
  refine ⟨descentBound p hp hs N n, fun h => ?_⟩
  have hf (ι : Type) : letI := Module.compHom (ι →₀ S) p;
      HasProjectiveDimensionLE (ModuleCat.of R (ι →₀ S)) 0 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective _).mp (projectiveFinsupp ι S hs))
  have h' := transferBound p 0 hf N n h
  rw [zero_add] at h'
  exact h'

end

section

private theorem rangeBound {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (e : R) (he : e * e = e) (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of R M) n) :
    HasProjectiveDimensionLE
      (ModuleCat.of R ↥(LinearMap.range (e • (LinearMap.id : M →ₗ[R] M)))) n := by
  let p := e • (LinearMap.id : M →ₗ[R] M)
  let t : Retract (ModuleCat.of R ↥p.range) (ModuleCat.of R M) :=
    { i := ModuleCat.ofHom p.range.subtype
      r := ModuleCat.ofHom p.rangeRestrict
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨x, y, rfl⟩
        apply Subtype.ext
        change e • e • y = e • y
        rw [← mul_smul, he] }
  exact t.hasProjectiveDimensionLT (n+1)

private theorem pdQuotient {R : Type} [CommRing R] {r : ℕ}
    (P : Submodule R (Fin r → R)) (hp : projectiveDimension (ModuleCat.of R ↥P) = ⊤) :
    projectiveDimension (ModuleCat.of R ((Fin r → R) ⧸ P)) = ⊤ := by
  by_contra h
  obtain ⟨n, h⟩ := (projectiveDimension_ne_top_iff _).mp h
  have H := LinearMap.shortExact_shortComplexKer P.mkQ_surjective
  have h₀ : HasProjectiveDimensionLT (ModuleCat.of R (Fin r → R)) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (by infer_instance)
  have h₁ := hasProjectiveDimensionLT_of_ge (ModuleCat.of R (Fin r → R)) 1 (n+1) (by omega)
  have h₂ := hasProjectiveDimensionLT_of_ge (ModuleCat.of R ((Fin r → R) ⧸ P)) (n+1)
    (n+1+1) (by omega)
  have hk : HasProjectiveDimensionLE (ModuleCat.of R ↥(LinearMap.ker P.mkQ)) n :=
    H.hasProjectiveDimensionLT_X₁ (n+1) h₁ h₂
  rw [Submodule.ker_mkQ] at hk
  exact (projectiveDimension_ne_top_iff _).mpr ⟨n, hk⟩ hp

-- Universe transport adapted from the rank-two case by @para1lel,
-- https://github.com/lefttosolve2/open-math-agents/pull/257569
private theorem liftSequence (R : Type) [CommRing R] {r : ℕ}
    (L : Submodule R (Fin r → R)) (hL : L.FG)
    (hIdeals : ∀ I : Ideal R, I.FG → projectiveDimension (ModuleCat.of R ↥I) < ⊤)
    (hCoker : projectiveDimension (ModuleCat.of R ((Fin r → R) ⧸ L)) = ⊤) :
    type_of% @OMA.S_mo_327031.main.{u,v} := by
  let S := CommRingCat.of (ULift.{u} R)
  let e : R ≃+* S := ULift.ringEquiv.symm
  let _ : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  let _ : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let _ : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  let e₂ : (Fin r → R) ≃ₛₗ[e.toRingHom] (Fin r → S) :=
    { toEquiv := Equiv.piCongrRight fun _ => e.toEquiv
      map_add' x y := funext fun i => e.map_add (x i) (y i)
      map_smul' a x := funext fun i => e.map_mul a (x i) }
  let P : Submodule S (Fin r → S) := L.map e₂.toLinearMap
  let q := Submodule.Quotient.equiv L P e₂ rfl
  let _ : Small.{v} S := small_of_injective e.symm.injective
  let _ : Small.{v} ((Fin r → S) ⧸ P) := small_of_injective q.symm.injective
  let M := ModuleCat.of S (Shrink.{v} ((Fin r → S) ⧸ P))
  refine ⟨S, ?_, M, ?_, ?_⟩
  · intro I hI
    let e₁ : S ≃ₛₗ[e.symm.toRingHom] R := { e.symm with map_smul' := e.symm.map_mul }
    let J : Ideal R := Submodule.map e₁.toLinearMap (I : Submodule S S)
    have hJ : J.FG := Submodule.FG.map e₁.toLinearMap hI
    let iso := e₁.submoduleMap I
    have hDim := ModuleCat.projectiveDimension_eq_of_semiLinearEquiv
      (M := ModuleCat.of S ↥I) (N := ModuleCat.of R ↥J) e.symm iso
    exact hDim.trans_lt (hIdeals J hJ)
  · have : Module.FinitePresentation S ((Fin r → S) ⧸ P) := by
      apply Module.finitePresentation_of_free_of_surjective P.mkQ P.mkQ_surjective
      rw [Submodule.ker_mkQ]
      exact hL.map e₂.toLinearMap
    exact Module.FinitePresentation.of_equiv (Shrink.linearEquiv S _).symm
  · let q' := q.trans (Shrink.linearEquiv S _).symm
    exact (ModuleCat.projectiveDimension_eq_of_semiLinearEquiv
      (M := ModuleCat.of R ((Fin r → R) ⧸ L)) (N := M) e q').symm.trans hCoker

section

variable {R A : Type} [CommRing R] [CommRing A] {B : ℕ → CommRingCat.{0}}
    (q : R →+* A) (p : ∀ i, R →+* B i) (e : ℕ → R)
    (hq : Function.Surjective q) (hp : ∀ i, Function.Surjective (p i))
    (hqe : ∀ i, q (e i) = 0) (hpe : ∀ i, p i (e i) = 1)
    (hkill : ∀ i x, p i x = 0 → e i * x = 0)
    (hid : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (hsep : ∀ x, q x = 0 → (∀ i, p i x = 0) → x = 0)
    (hfin : ∀ x, q x = 0 → ∀ᶠ i in atTop, p i x = 0)

include hp hpe hkill hid horth hsep hfin in
private theorem supported (J : Ideal R)
    (hj : ∀ x ∈ J, q x = 0) (n : ℕ)
    (hb : ∀ i, HasProjectiveDimensionLE (ModuleCat.of (B i) ↥(Ideal.map (p i) J)) n) :
    HasProjectiveDimensionLE (ModuleCat.of R ↥J) n := by
  have hiff (i : ℕ) (x : J) : p i x = 0 ↔ e i • x = 0 := by
    constructor
    · intro h
      exact Subtype.ext (hkill i x h)
    · intro h
      have h' : e i * (x : R) = 0 := congrArg Subtype.val h
      simpa only [map_mul, hpe i, one_mul, map_zero] using congrArg (p i) h'
  apply orthogonalBound R J e hid horth
  · intro x
    filter_upwards [hfin x (hj x x.property)] with i hi using (hiff i x).mp hi
  · intro x hx
    exact Subtype.ext (hsep x (hj x x.property) (fun i => (hiff i x).mpr (hx i)))
  intro i
  let g : J →ₛₗ[p i] ↥(Ideal.map (p i) J) :=
    { toFun := fun x => ⟨p i x, Ideal.mem_map_of_mem (p i) x.property⟩
      map_add' := fun x y => Subtype.ext (map_add (p i) (x : R) (y : R))
      map_smul' := fun a x => Subtype.ext (map_mul (p i) a (x : R)) }
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, h⟩ := (Ideal.mem_map_iff_of_surjective (p i) (hp i)).mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  have hz (x : J) : g x = 0 ↔ e i • x = 0 := by
    rw [← hiff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  exact (factorBound (p i) (e i) (hp i) (hpe i) (hkill i) J _ g hg hz n).mpr (hb i)

include hp hpe hkill hid horth hsep hfin hqe in
private theorem projKer : Module.Projective R ↥(RingHom.ker q) := by
  rw [IsProjective.iff_projective, projective_iff_hasProjectiveDimensionLE_zero]
  apply supported q p e hp hpe hkill hid horth hsep hfin _ (fun _ hx => hx)
  intro i
  have ht : Ideal.map (p i) (RingHom.ker q) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    exact (Ideal.mem_map_iff_of_surjective (p i) (hp i)).mpr ⟨e i, hqe i, hpe i⟩
  rw [ht, ← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
  exact Module.Projective.of_equiv (Submodule.topEquiv (R := B i) (M := B i)).symm

include hp hpe hkill hid horth hsep hfin hqe hq in
private theorem liftIdeal
    (I : Ideal R) (ha : projectiveDimension (ModuleCat.of A ↥(Ideal.map q I)) < ⊤)
    (n : ℕ) (hb : ∀ i, HasProjectiveDimensionLE
      (ModuleCat.of (B i) ↥(Ideal.map (p i) I)) n) :
    projectiveDimension (ModuleCat.of R ↥I) < ⊤ := by
  let := Module.compHom ↥(Ideal.map q I) q
  let u : I →ₗ[R] ↥(Ideal.map q I) :=
    { toFun := fun x => ⟨q x, Ideal.mem_map_of_mem q x.property⟩
      map_add' := fun x y => Subtype.ext (map_add q (x : R) (y : R))
      map_smul' := fun a x => Subtype.ext (map_mul q a (x : R)) }
  have hu : Function.Surjective u := by
    intro y
    obtain ⟨x, hx, h⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  let J := I ⊓ RingHom.ker q
  have hj : ∀ x ∈ J, q x = 0 := fun _ hx => hx.2
  have heq (i : ℕ) : Ideal.map (p i) J = Ideal.map (p i) I := by
    apply le_antisymm (Ideal.map_mono (show J ≤ I from inf_le_left))
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (Ideal.mem_map_iff_of_surjective (p i) (hp i)).mpr
      ⟨e i * x, ⟨I.mul_mem_left _ hx, show q (e i * x) = 0 by rw [map_mul, hqe, zero_mul]⟩,
        by rw [map_mul, hpe, one_mul]⟩
  have hjn := supported q p e hp hpe hkill hid horth hsep hfin J hj n
    (fun i => by rw [heq i]; exact hb i)
  let f : J →ₗ[R] I := Submodule.inclusion (show J ≤ I from inf_le_left)
  have hf : u.comp f = 0 := by
    ext x
    exact hj x x.property
  let C := ModuleCat.shortComplexOfCompEqZero f u hf
  have hs : C.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro x
      change u x = 0 ↔ ∃ y, f y = x
      constructor
      · intro hx
        have hx' : q (x : R) = 0 := congrArg Subtype.val hx
        exact ⟨⟨x, x.property, hx'⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact Subtype.ext (hj y y.property)
    · exact Submodule.inclusion_injective (show J ≤ I from inf_le_left)
    · exact hu
  have hk := projKer q p e hp hqe hpe hkill hid horth hsep hfin
  have hqa := quotientLift q hq hk _ ha
  obtain ⟨m, hm⟩ := (projectiveDimension_ne_top_iff _).mp hqa.ne
  apply lt_top_iff_ne_top.mpr
  apply (projectiveDimension_ne_top_iff _).mpr
  refine ⟨max n m, hs.hasProjectiveDimensionLT_X₂ _ ?_ ?_⟩
  · exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R ↥J) (n+1) (max n m+1) (by omega)
  · exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R ↥(Ideal.map q I))
      (m+1) (max n m+1) (by omega)

include hp hpe hkill hid in
private theorem vectorBound {r m : ℕ} (w : Fin m → Fin r → R) (n : ℕ)
    (hb : HasProjectiveDimensionLE
      (ModuleCat.of R ↥(Submodule.span R (Set.range w))) n) (i : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of (B i)
      ↥(Submodule.span (B i) (Set.range fun j k => p i (w j k)))) n := by
  let _ : RingHomSurjective (p i) := ⟨hp i⟩
  let d : (Fin r → R) →ₛₗ[p i] (Fin r → B i) :=
    { toFun := fun x k => p i (x k)
      map_add' := fun x y => funext fun k => map_add (p i) (x k) (y k)
      map_smul' := fun a x => funext fun k => map_mul (p i) a (x k) }
  let L := Submodule.span R (Set.range w)
  let N := Submodule.map d L
  have hn : N = Submodule.span (B i) (Set.range fun j k => p i (w j k)) := by
    unfold N L
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let g : L →ₛₗ[p i] N :=
    { toFun := fun x => ⟨d x, Submodule.mem_map.mpr ⟨x, x.property, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add d x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smulₛₗ d a x.val) }
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, h⟩ := Submodule.mem_map.mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  have hz (x : L) : g x = 0 ↔ e i • x = 0 := by
    constructor
    · intro h
      have h' : d x.val = 0 := congrArg Subtype.val h
      exact Subtype.ext (funext fun k => hkill i (x.val k) (congrFun h' k))
    · intro h
      have h' : e i • x.val = 0 := congrArg Subtype.val h
      apply Subtype.ext
      funext k
      have hk : e i * x.val k = 0 := congrFun h' k
      change p i (x.val k) = 0
      simpa only [map_mul, hpe i, one_mul, map_zero] using congrArg (p i) hk
  rw [← hn, ← factorBound (p i) (e i) (hp i) (hpe i) (hkill i) L N g hg hz n]
  exact rangeBound (e i) (hid i) n hb

end

private theorem allBound {C : ℕ → Type 1} [∀ i, Category.{0} (C i)] [∀ i, Abelian (C i)]
    (X : ∀ i, C i) (h : ∀ i, projectiveDimension (X i) < ⊤)
    (k : ℕ) (hk : ∀ᶠ i in atTop, HasProjectiveDimensionLE (X i) k) :
    ∃ n : ℕ, ∀ i, HasProjectiveDimensionLE (X i) n := by
  choose b hb using fun i => (projectiveDimension_ne_top_iff _).mp (h i).ne
  obtain ⟨a, ha⟩ := eventually_atTop.mp hk
  let n := max k ((Finset.range a).sup b)
  refine ⟨n, fun i => ?_⟩
  by_cases hi : a ≤ i
  · have := ha i hi
    exact hasProjectiveDimensionLT_of_ge (X i) (k+1) (n+1)
      (Nat.succ_le_succ (le_max_left _ _))
  · have := hb i
    have hbi : b i ≤ n := le_trans (Finset.le_sup (f := b)
      (Finset.mem_range.mpr (lt_of_not_ge hi))) (le_max_right _ _)
    exact hasProjectiveDimensionLT_of_ge (X i) (b i+1) (n+1) (Nat.succ_le_succ hbi)

end

/- The ring consists of a value at infinity and a sequence agreeing eventually
with its specializations. A finite set of generators admits a common cutoff. -/
set_option maxHeartbeats 1600000 in
theorem ofSequence (A : CommRingCat.{0}) (tests : ℕ → Ideal A) (b : ℕ → ℕ)
    (r m : ℕ) (w : Fin m → Fin r → A)
    (ha : ∀ J : Ideal A, J.FG → projectiveDimension (ModuleCat.of A ↥J) < ⊤)
    (hlist : ∀ J : Ideal A, J.FG → ∃ j, tests j = J)
    (htests : ∀ n : ℕ, ∃ (S : CommRingCat.{0}) (f : A →+* S),
      (∃ d : ℕ, ∀ X : ModuleCat.{0} S, HasProjectiveDimensionLE X d) ∧
      (∀ j < n, HasProjectiveDimensionLE (ModuleCat.of S ↥(Ideal.map f (tests j))) (b j)) ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of S
        ↥(Submodule.span S (Set.range fun j k => f (w j k)))) n) :
    type_of% @OMA.S_mo_327031.main := by
  choose B f hB using htests
  let R : Subring (A × (∀ i, B i)) :=
    { carrier := {x | ∀ᶠ i in atTop, x.2 i = f i x.1}
      zero_mem' := Eventually.of_forall fun i => (map_zero (f i)).symm
      one_mem' := Eventually.of_forall fun i => (map_one (f i)).symm
      add_mem' := by
        intro x y hx hy
        filter_upwards [hx, hy] with i hi hj
        change x.2 i + y.2 i = f i (x.1 + y.1)
        rw [hi, hj, map_add]
      neg_mem' := by
        intro x hx
        filter_upwards [hx] with i hi
        change -x.2 i = f i (-x.1)
        rw [hi, map_neg]
      mul_mem' := by
        intro x y hx hy
        filter_upwards [hx, hy] with i hi hj
        change x.2 i * y.2 i = f i (x.1 * y.1)
        rw [hi, hj, map_mul] }
  let q : R →+* A := (RingHom.fst _ _).comp R.subtype
  let p : ∀ i, R →+* B i := fun i =>
    (Pi.evalRingHom (fun j => ↥(B j)) i).comp ((RingHom.snd _ _).comp R.subtype)
  let diag : A → R := fun a => ⟨(a, fun i => f i a), Eventually.of_forall fun _ => rfl⟩
  let spike : ∀ i, B i → R := fun i b =>
    ⟨(0, Pi.single i b), by
      change ∀ᶠ j in atTop, (Pi.single i b : ∀ k, B k) j = f j 0
      filter_upwards [eventually_ne_atTop i] with j hj
      rw [Pi.single_eq_of_ne hj, map_zero]⟩
  let e : ℕ → R := fun i => spike i 1
  have hq : Function.Surjective q := fun a => ⟨diag a, rfl⟩
  have hp : ∀ i, Function.Surjective (p i) :=
    fun i b => ⟨spike i b, by change (Pi.single i b : ∀ k, B k) i = b; rw [Pi.single_eq_same]⟩
  have hqe (i) : q (e i) = 0 := rfl
  have hpe (i) : p i (e i) = 1 := Pi.single_eq_same i 1
  have hpe' (i j : ℕ) (h : i ≠ j) : p i (e j) = 0 := Pi.single_eq_of_ne h 1
  have hsep (x : R) (h : q x = 0) (g : ∀ i, p i x = 0) : x = 0 :=
    Subtype.ext (Prod.ext h (funext g))
  have hkill (i : ℕ) (x : R) (h : p i x = 0) : e i * x = 0 := by
    apply hsep
    · rw [map_mul, hqe, zero_mul]
    intro j
    rw [map_mul]
    by_cases hj : j = i
    · rw [hj, h, mul_zero]
    · rw [hpe' _ _ hj, zero_mul]
  have hid (i) : e i * e i = e i := by
    have t := hkill i (e i - 1) (by rw [map_sub, hpe, map_one, sub_self])
    rwa [mul_sub, mul_one, sub_eq_zero] at t
  have horth (i j) (h : i ≠ j) : e i * e j = 0 := hkill i _ (hpe' i j h)
  have hevent (x : R) : ∀ᶠ i in atTop, p i x = f i (q x) := x.property
  have hfin (x : R) (h : q x = 0) : ∀ᶠ i in atTop, p i x = 0 := by
    filter_upwards [hevent x] with i hi
    rw [hi, h, map_zero]
  let z : Fin m → Fin r → R := fun j k => diag (w j k)
  let L := Submodule.span R (Set.range z)
  have hL : L.FG := Submodule.fg_span (Set.finite_range z)
  have htop : projectiveDimension (ModuleCat.of R ↥L) = ⊤ := by
    by_contra h
    obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp h
    exact (hB n).2.2 (vectorBound p e hp hpe hkill hid z n hn n)
  refine liftSequence R L hL ?_ (pdQuotient L htop)
  intro I hI
  obtain ⟨j, hj⟩ := hlist _ (hI.map q)
  have heq : ∀ᶠ i in atTop, Ideal.map (p i) I = Ideal.map (f i) (Ideal.map q I) := by
    obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp hI
    have hs' : Ideal.span s = I := hspan
    have hall : ∀ᶠ i in atTop, ∀ x ∈ s, p i x = f i (q x) :=
      (eventually_all_finite hs).mpr fun x _ => hevent x
    filter_upwards [hall] with i hi
    rw [Ideal.map_map, ← hs', Ideal.map_span, Ideal.map_span]
    exact congrArg Ideal.span (Set.EqOn.image_eq hi)
  obtain ⟨k, hk⟩ := allBound (C := fun i => ModuleCat.{0} (B i))
    (fun i => ModuleCat.of (B i) ↥(Ideal.map (p i) I))
    (fun i => by
      obtain ⟨k, hk⟩ := (hB i).1
      exact lt_top_iff_ne_top.mpr ((projectiveDimension_ne_top_iff _).mpr ⟨k, hk _⟩))
    (b j) (by
      filter_upwards [heq, eventually_gt_atTop j] with i hi hij
      rw [hi, ← hj]
      exact (hB i).2.1 j hij)
  exact liftIdeal q p e hq hp hqe hpe hkill hid horth hsep hfin I
    (ha _ (hI.map q)) k hk

theorem main : H1 → H2 → type_of% @OMA.S_mo_327031.main := by
  classical
  rintro ⟨m, r, b, h⟩ hreg
  let A := MvPolynomial (Fin m × Fin r) ℤ
  have hc : Countable A := by
    exact (show Function.Injective (AddMonoidAlgebra.coeff : A → ((Fin m × Fin r) →₀ ℕ) →₀ ℤ) from
      AddMonoidAlgebra.coeff_injective).countable
  obtain ⟨s, hs⟩ := exists_surjective_nat (Finset A)
  let tests : ℕ → Ideal A := fun j => Ideal.span (s j : Set A)
  refine ofSequence (CommRingCat.of A) tests (fun j => b (tests j)) r m
    (fun j k => MvPolynomial.X (j, k)) (hreg m r) ?_ ?_
  · intro J hJ
    obtain ⟨t, ht⟩ := hJ
    obtain ⟨j, hj⟩ := hs t
    exact ⟨j, by unfold tests; rw [hj]; exact ht⟩
  · intro n
    obtain ⟨S, f, hS, hT, hw⟩ := h ((Finset.range n).image tests) n
    exact ⟨S, f, hS, fun j hj => hT _ (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr hj, rfl⟩), hw⟩

end OMA.R_mo_327031_R2
