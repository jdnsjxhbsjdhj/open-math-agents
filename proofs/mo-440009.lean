import OMAStatements.S_mo_440009
open OMA.S_mo_440009.AffineMO
noncomputable section
lemma nilAdd {L : Type} [LieRing L] [LieAlgebra ℂ L] (x y z : L)
    (hy : ∃ n : ℕ, (fun t : L => ⁅x,t⁆)^[n] y = 0)
    (hz : ∃ n : ℕ, (fun t : L => ⁅x,t⁆)^[n] z = 0) :
    ∃ n : ℕ, (fun t : L => ⁅x,t⁆)^[n] (y + z) = 0 := by
  let D : L → L := fun t => ⁅x,t⁆
  have h0 : D 0 = 0 := lie_zero x
  have hadd (k : ℕ) : D^[k] (y + z) = D^[k] y + D^[k] z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact lie_add x _ _
  obtain ⟨m, hm⟩ := hy
  obtain ⟨n, hn⟩ := hz
  have hmy : D^[m+n] y = 0 := by
    rw [Nat.add_comm, Function.iterate_add_apply, show D^[m] y = 0 from hm]
    exact Function.iterate_fixed h0 _
  have hnz : D^[m+n] z = 0 := by
    rw [Function.iterate_add_apply, show D^[n] z = 0 from hn]
    exact Function.iterate_fixed h0 _
  refine ⟨m+n, ?_⟩
  change D^[m+n] (y + z) = 0
  rw [hadd, hmy, hnz, add_zero]

lemma nilBracket {L : Type} [LieRing L] [LieAlgebra ℂ L] (x y z : L)
    (hy : ∃ n : ℕ, (fun t : L => ⁅x,t⁆)^[n] y = 0)
    (hz : ∃ n : ℕ, (fun t : L => ⁅x,t⁆)^[n] z = 0) :
    ∃ n : ℕ, (fun t : L => ⁅x,t⁆)^[n] ⁅y,z⁆ = 0 := by
  obtain ⟨m, hm⟩ := hy
  induction m generalizing y z with
  | zero =>
    change y = 0 at hm
    subst y
    exact ⟨0, zero_lie z⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := hz
    induction n generalizing z with
    | zero =>
      change z = 0 at hn
      subst z
      exact ⟨0, lie_zero y⟩
    | succ n jh =>
      have hleft : ∃ k : ℕ, (fun t : L => ⁅x,t⁆)^[k] ⁅⁅x,y⁆,z⁆ = 0 := by
        apply ih <;> first | exact hm | exact ⟨n+1, hn⟩
      have hright := jh ⁅x,z⁆ hn
      obtain ⟨k, hk⟩ := nilAdd x _ _ hleft hright
      refine ⟨k+1, ?_⟩
      rw [Function.iterate_succ_apply]
      simp only [leibniz_lie x y z]
      exact hk

variable {L V : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {n : ℕ} (G : Affine L n)

def kills (x y : L) := ∃ k : ℕ, (fun t : L => ⁅x,t⁆)^[k] y = 0

lemma nilScale (x y : L) (c : ℂ) (h : kills x y) : kills x (c • y) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k, ?_⟩
  have aux (m : ℕ) : (fun t : L => ⁅x,t⁆)^[m] (c • y) =
      c • (fun t : L => ⁅x,t⁆)^[m] y := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', ih, lie_smul]
  rw [aux, hk, smul_zero]

lemma nilNext (x y : L) (h : kills x ⁅x,y⁆) : kills x y := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,hk⟩

lemma nilCartan (x h : L) (c : ℂ) (hc : ⁅h,x⁆ = c • x) : kills x h := by
  apply nilNext
  rw [← lie_skew, hc, ← neg_smul]
  exact nilScale _ _ _ ⟨1,lie_self x⟩

lemma nilE (i : Fin n) : ∀ y, kills (G.e i) y := by
  have H (j) : kills (G.e i) (G.h j) := by
    cases j with
    | none => exact nilCartan _ _ 1 (by rw [one_smul, G.de])
    | some j => exact nilCartan _ _ _ (G.he j i)
  refine G.generated (kills (G.e i)) ⟨0,rfl⟩ H ?_ ?_ (nilAdd _) (fun c x => nilScale _ x c) (nilBracket _)
  · intro j
    by_cases h : i = j
    · subst j; exact ⟨1,lie_self _⟩
    exact ⟨_,G.serreE i j h⟩
  · intro j
    by_cases h : i = j
    · subst j; apply nilNext; rw [G.ef]; exact H _
    exact ⟨1,G.cross i j h⟩

lemma nilF (i : Fin n) : ∀ y, kills (G.f i) y := by
  have H (j) : kills (G.f i) (G.h j) := by
    cases j with
    | none => exact nilCartan _ _ (-1) (by rw [neg_one_smul, G.df])
    | some j => exact nilCartan _ _ _ (G.hf j i)
  refine G.generated (kills (G.f i)) ⟨0,rfl⟩ H ?_ ?_ (nilAdd _) (fun c x => nilScale _ x c) (nilBracket _)
  · intro j
    apply nilNext
    rw [← lie_skew]
    by_cases h : j = i
    · subst j; rw [G.ef, ← neg_one_smul ℂ]; exact nilScale _ _ _ (H _)
    rw [G.cross j i h, neg_zero]
    exact ⟨0,rfl⟩
  · intro j
    by_cases h : i = j
    · subst j; exact ⟨1,lie_self _⟩
    exact ⟨_,G.serreF i j h⟩

def projD : L →ₗ[ℂ] L := LinearMap.id - G.degree.smulRight (G.h none)

lemma projBracket (x y : L) : projD G ⁅x,y⁆ = ⁅x,y⁆ := by
  change ⁅x,y⁆ - G.degree ⁅x,y⁆ • G.h none = _
  rw [G.derived, zero_smul, sub_zero]

def splitAct : Action L L where
  act := {
    toFun := fun x => ((adj L).act x).comp (projD G)
    map_add' := by intros; ext; apply add_lie
    map_smul' := by intros; ext; apply smul_lie }
  jac := by
    intro x y v
    change ⁅⁅x,y⁆,projD G v⁆ = ⁅x,projD G ⁅y,projD G v⁆⁆ - ⁅y,projD G ⁅x,projD G v⁆⁆
    rw [projBracket, projBracket, lie_lie]

lemma splitKills (x v : L) (h : kills x (projD G v)) :
    ∃ k : ℕ, ((splitAct G).act x)^[k] v = 0 := by
  obtain ⟨k,hk⟩ := h
  have aux (m : ℕ) : ((splitAct G).act x)^[m+1] v =
      ⁅x,(fun t : L => ⁅x,t⁆)^[m] (projD G v)⁆ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact congrArg (fun t : L => ⁅x,t⁆) (projBracket G x _)
  exact ⟨k+1, by rw [aux, hk, lie_zero]⟩

lemma wtEq : wt G.h (splitAct G) = wt G.h (adj L) := by
  have H (i) : (splitAct G).act (G.h i) = (adj L).act (G.h i) := by
    ext v
    change ⁅G.h i,v - G.degree v • G.h none⁆ = ⁅G.h i,v⁆
    rw [lie_sub, lie_smul, G.hh, smul_zero, sub_zero]
  funext μ
  ext v
  change (∀ i, (splitAct G).act (G.h i) v = μ i • v) ↔
    (∀ i, (adj L).act (G.h i) v = μ i • v)
  simp only [H]

lemma central (z : L) (hz : ∀ x : L, ⁅x,z⁆ = 0) :
    ∃ b : Fin n → ℂ, z = ∑ i, b i • G.h (some i) := by
  obtain ⟨a,b,hab⟩ := G.gradeZero z (hz _)
  have eq (j : Fin n) : a + ∑ i, b i * (G.A i j : ℂ) = 0 := by
    have ne : G.e j ≠ 0 := by
      intro he
      apply G.basisH.ne_zero (some j)
      rw [← G.ef, he, zero_lie]
    have he : ⁅z,G.e j⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
    rw [hab, add_lie, smul_lie, G.de, sum_lie] at he
    simp only [smul_lie, G.he, smul_smul, ← Finset.sum_smul, ← add_smul] at he
    exact (smul_eq_zero.mp he).resolve_right ne
  have ha : a = 0 := by
    have H : ∑ j, (a + ∑ i, b i * (G.A i j : ℂ)) * (G.marks j : ℂ) = 0 := by simp [eq]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul] at H
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => b i * (G.A i j : ℂ) * (G.marks j : ℂ))] at H
    have null (i) : ∑ j, (G.A i j : ℂ) * (G.marks j : ℂ) = 0 := by exact_mod_cast G.null i
    simp only [mul_assoc, ← Finset.mul_sum, null, mul_zero, Finset.sum_const_zero, add_zero] at H
    have hn : ∑ j, (G.marks j : ℂ) ≠ 0 := by exact_mod_cast G.total.ne'
    exact (mul_eq_zero.mp H).resolve_right hn
  exact ⟨b, by rw [hab, ha, zero_smul, zero_add]⟩

lemma notIso : ¬ isoAdj (splitAct G) := by
  rintro ⟨T,hT⟩
  obtain ⟨z,hz⟩ := T.surjective (G.h none)
  have h (x : L) : ⁅x,z⁆ = 0 := by
    apply T.injective
    rw [hT,hz,map_zero]
    change ⁅x,G.h none - G.degree (G.h none) • G.h none⁆ = 0
    rw [G.degreeD, one_smul, sub_self, lie_zero]
  obtain ⟨b,hb⟩ := central G z h
  have kill (i) : G.degree (T (G.h (some i))) = 0 := by
    rw [← G.ef, hT]
    exact G.derived _ _
  have H : G.degree (T z) = 0 := by simp [hb, map_sum, kill]
  rw [hz,G.degreeD] at H
  exact one_ne_zero H

variable {R : Action L V} {d : L} {v : V}

lemma more {k x w} (h : Words R d v k x w) : Words R d v (k+1) x w := by
  induction h with
  | gen => exact .gen _
  | zero => exact .zero _
  | add _ _ ih jh => exact .add ih jh
  | scale c _ ih => exact .scale c ih
  | step a _ ih => exact .step a ih

lemma evalWords (T : L →ₗ[ℂ] V) (hd : T d = v)
    (hT : ∀ x y, T ⁅x,y⁆ = R.act x (T y)) {k x w} (h : Words R d v k x w) : T x = w := by
  induction h with
  | gen => exact hd
  | zero => exact map_zero _
  | add _ _ ih jh => rw [map_add, ih, jh]
  | scale c _ ih => rw [map_smul, ih]
  | step a _ ih => rw [hT, ih]

lemma cover (R : Action L V) (v : V) (x : L) :
    ∃ w, Words R (G.h none) v 2 x w := by
  let P := fun y => ∃ w, Words R (G.h none) v 2 y w
  have add (y z) (hy : P y) (hz : P z) : P (y+z) := by
    obtain ⟨u,hu⟩ := hy
    obtain ⟨w,hw⟩ := hz
    exact ⟨_, .add hu hw⟩
  have zero : P 0 := ⟨_, .zero _⟩
  have hx : x ∈ ⨆ μ, wt G.h (adj L) μ := by rw [G.roots.1]; trivial
  refine Submodule.iSup_induction _ (motive := P) hx ?_ zero add
  intro μ y hy
  have hd : ⁅G.h none,y⁆ = μ none • y := hy none
  by_cases h : μ none = 0
  · rw [h,zero_smul] at hd
    obtain ⟨a,b,hab⟩ := G.gradeZero y hd
    rw [hab]
    apply add
    · exact ⟨_, .scale a (.gen _)⟩
    suffices ∀ s : Finset (Fin n), P (∑ i ∈ s, b i • G.h (some i)) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine add _ _ ?_ ih
      have hf : ⁅G.f i,G.h none⁆ = G.f i := by rw [← lie_skew, G.df, neg_neg]
      have hw := Words.step (G.e i) (Words.step (G.f i) (Words.gen (R := R) (d := G.h none) (v := v) 0))
      rw [hf, G.ef] at hw
      exact ⟨_, .scale (b i) hw⟩
  · have hw := Words.scale (-(μ none)⁻¹) (Words.step y (Words.gen (R := R) (d := G.h none) (v := v) 1))
    rw [← lie_skew, hd, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ h] at hw
    exact ⟨_, hw⟩

lemma present (R : Action L V) (v : V) :
    (∀ w, Words R (G.h none) v 3 0 w → w = 0) ↔
    ∃! T : L →ₗ[ℂ] V, T (G.h none) = v ∧ ∀ x y, T ⁅x,y⁆ = R.act x (T y) := by
  constructor
  · intro rel
    choose t ht using cover G R v
    have single (x w) (hw : Words R (G.h none) v 3 x w) : t x = w := by
      have h := Words.add (more (ht x)) (Words.scale (-1) hw)
      rw [neg_one_smul, neg_one_smul, add_neg_cancel] at h
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact rel _ h)
    let T : L →ₗ[ℂ] V := {
      toFun := t
      map_add' := fun x y => single _ _ (more (.add (ht x) (ht y)))
      map_smul' := fun c x => single _ _ (more (.scale c (ht x))) }
    refine ⟨T, ⟨single _ _ (.gen _), fun x y => single _ _ (.step x (ht y))⟩, ?_⟩
    intro S hS
    ext x
    exact evalWords S hS.1 hS.2 (ht x)
  · rintro ⟨T,⟨hd,hT⟩,_⟩ w hw
    exact (evalWords T hd hT hw).symm.trans (map_zero _)

lemma testIso (R : Action L V) :
    isoAdj R ↔ ∃ v, (∀ w, ∃ x, Words R (G.h none) v 2 x w) ∧
      ∀ x w, Words R (G.h none) v 3 x w → (x = 0 ↔ w = 0) := by
  constructor
  · rintro ⟨T,hT⟩
    have eval {k x w} (h : Words R (G.h none) (T (G.h none)) k x w) : T x = w :=
      evalWords T.toLinearMap rfl hT h
    refine ⟨T (G.h none), ?_, ?_⟩
    · intro w
      obtain ⟨x,rfl⟩ := T.surjective w
      obtain ⟨u,hu⟩ := cover G R (T (G.h none)) x
      exact ⟨x, by rw [eval hu]; exact hu⟩
    · intro x w hw
      rw [← eval hw, map_eq_zero_iff T T.injective]
  · rintro ⟨v,span,rel⟩
    obtain ⟨T,⟨hd,hT⟩,_⟩ := (present G R v).mp (fun w h => (rel _ _ h).mp rfl)
    have inj : Function.Injective T := by
      intro x y hxy
      obtain ⟨w,hw⟩ := cover G R v (x-y)
      have h : T (x-y) = w := evalWords T hd hT hw
      rw [map_sub,hxy,sub_self] at h
      exact sub_eq_zero.mp ((rel _ _ (more hw)).mpr h.symm)
    have surj : Function.Surjective T := by
      intro w
      obtain ⟨x,hx⟩ := span w
      exact ⟨x,evalWords T hd hT hx⟩
    exact ⟨LinearEquiv.ofBijective T ⟨inj,surj⟩, hT⟩

theorem OMA.solution : type_of% @OMA.S_mo_440009.main := by
  intro L _ _ n G
  refine ⟨⟨splitAct G, ⟨?_, ?_⟩, ?_, notIso G⟩, ?_⟩
  · unfold weightModule
    rw [wtEq]
    exact G.roots
  · exact fun i v => ⟨splitKills G _ v (nilE G i _), splitKills G _ v (nilF G i _)⟩
  · unfold sameCharacter
    rw [wtEq]
    intro μ
    rfl
  · intro W _ _ R
    exact ⟨present G R, testIso G R⟩
