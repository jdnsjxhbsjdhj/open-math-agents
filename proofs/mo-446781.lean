import OMAStatements.S_mo_446781

open OMA.S_mo_446781

section
variable {A : Type} [CommRing A] [Algebra ℝ A]

@[simp] lemma d_app (f : A) (X : VF A) : d f X = X f := rfl
@[simp] lemma lieForm_app (X : VF A) (b : Form A) (Z : VF A) :
    lieForm X b Z = X (b Z) - b ⁅X, Z⁆ := rfl
@[simp] lemma contrD_app (Y : VF A) (a : Form A) (Z : VF A) :
    contrD Y a Z = Y (a Z) - Z (a Y) - a ⁅Y, Z⁆ := rfl

lemma lie_smul' (X Z : VF A) (a : A) : ⁅X, a • Z⁆ = X a • Z + a • ⁅X, Z⁆ := by
  ext f; simp only [Derivation.commutator_apply, Derivation.add_apply, Derivation.smul_apply,
    smul_eq_mul, Derivation.leibniz]; ring

lemma smul_lie' (X Z : VF A) (a : A) : ⁅a • X, Z⁆ = a • ⁅X, Z⁆ - Z a • X := by
  ext f; simp only [Derivation.commutator_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul, Derivation.leibniz]; ring

lemma dorf_smul_right (u v : E A) (a : A) : dorf u (a • v) = a • dorf u v + (u.1 a) • v := by
  refine Prod.ext ?_ ?_
  · simp only [dorf, Prod.smul_fst, Prod.fst_add, lie_smul']; abel
  · ext Z
    simp only [dorf, Prod.smul_snd, Prod.smul_fst, Prod.snd_add, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, lieForm_app, contrD_app, smul_eq_mul,
      Derivation.leibniz, smul_lie', map_sub, map_smul, Derivation.smul_apply]
    ring

lemma dorf_smul_left (u v : E A) (a : A) :
    dorf (a • u) v = a • dorf u v - (v.1 a) • u + pair u v • ((0 : VF A), d a) := by
  refine Prod.ext ?_ ?_
  · simp only [dorf, Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_lie', smul_zero, add_zero]
  · ext Z
    simp only [dorf, pair, Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.snd_sub,
      LinearMap.sub_apply, d_app,
      LinearMap.add_apply, LinearMap.smul_apply, lieForm_app, contrD_app, smul_eq_mul,
      Derivation.leibniz, smul_lie', map_sub, map_smul, Derivation.smul_apply]
    ring

lemma dorf_add_right (u v w : E A) : dorf u (v + w) = dorf u v + dorf u w := by
  refine Prod.ext ?_ ?_
  · simp only [dorf, Prod.fst_add, lie_add]
  · ext Z
    simp only [dorf, Prod.snd_add, Prod.fst_add, LinearMap.sub_apply,
      LinearMap.add_apply, lieForm_app, contrD_app, add_lie, map_add, Derivation.add_apply]
    ring

lemma dorf_add_left (u v w : E A) : dorf (u + v) w = dorf u w + dorf v w := by
  refine Prod.ext ?_ ?_
  · simp only [dorf, Prod.fst_add, add_lie]
  · ext Z
    simp only [dorf, Prod.snd_add, Prod.fst_add, LinearMap.sub_apply,
      LinearMap.add_apply, lieForm_app, contrD_app, add_lie, map_add, Derivation.add_apply]
    ring

lemma dorf_skew (u v : E A) : dorf u v + dorf v u = ((0 : VF A), d (pair u v)) := by
  refine Prod.ext ?_ ?_
  · simp only [dorf, Prod.fst_add]
    rw [← lie_skew]; abel
  · ext Z
    simp only [dorf, pair, Prod.snd_add, LinearMap.sub_apply, d_app,
      LinearMap.add_apply, lieForm_app, contrD_app, map_add]
    ring

lemma dorf_jac (u v w : E A) :
    dorf u (dorf v w) = dorf (dorf u v) w + dorf v (dorf u w) := by
  refine Prod.ext ?_ ?_
  · simp only [dorf, Prod.fst_add]
    exact leibniz_lie _ _ _
  · ext Z
    have e1 : ⁅⁅u.1, v.1⁆, Z⁆ = ⁅u.1, ⁅v.1, Z⁆⁆ - ⁅v.1, ⁅u.1, Z⁆⁆ := lie_lie _ _ _
    have e2 : ⁅⁅u.1, w.1⁆, Z⁆ = ⁅u.1, ⁅w.1, Z⁆⁆ - ⁅w.1, ⁅u.1, Z⁆⁆ := lie_lie _ _ _
    have e3 : ⁅⁅v.1, w.1⁆, Z⁆ = ⁅v.1, ⁅w.1, Z⁆⁆ - ⁅w.1, ⁅v.1, Z⁆⁆ := lie_lie _ _ _
    have e4 : ⁅w.1, u.1⁆ = - ⁅u.1, w.1⁆ := (lie_skew _ _).symm
    have e5 : ⁅w.1, v.1⁆ = - ⁅v.1, w.1⁆ := (lie_skew _ _).symm
    have e6 : ⁅v.1, u.1⁆ = - ⁅u.1, v.1⁆ := (lie_skew _ _).symm
    simp only [dorf, Prod.snd_add, LinearMap.sub_apply,
      LinearMap.add_apply, lieForm_app, contrD_app, map_sub, e1, e2, e3, e4, e5, e6, map_neg,
      Derivation.commutator_apply]
    ring

lemma B1_le (L : Submodule A (E A)) : B1 L ≤ Z1 L := by
  rintro _ ⟨f, rfl⟩ u v w e
  change (w : E A).1 f = (u : E A).1 ((v : E A).1 f) - (v : E A).1 ((u : E A).1 f)
  rw [e]
  simp [dorf, Derivation.commutator_apply]

lemma dorf_neg (L : Submodule A (E A)) (hL : IsDirac L) (u v : E A) (hu : u ∈ L) (hv : v ∈ L) :
    dorf u v = - dorf v u := by
  have h := dorf_skew u v
  rw [(hL.1 u).1 hu v hv, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma mem_gf (w : VF A →ₗ[A] Form A) (u : E A) : u ∈ graphForm w ↔ u.2 = w u.1 := by
  constructor
  · rintro ⟨X, rfl⟩; rfl
  · intro h; exact ⟨u.1, Prod.ext rfl h.symm⟩

lemma mem_gb (p : Form A →ₗ[A] VF A) (u : E A) : u ∈ graphBiv p ↔ u.1 = p u.2 := by
  constructor
  · rintro ⟨X, rfl⟩; rfl
  · intro h; exact ⟨u.2, Prod.ext h.symm rfl⟩

lemma gf_dirac (w : VF A →ₗ[A] Form A) (hw : ∀ X Y, w X Y = - w Y X) :
    IsDirac (graphForm w) ↔ ClosedForm w := by
  constructor
  · intro h X Y Z
    have h1 := h.2 (X, w X) ((mem_gf w _).2 rfl) (Y, w Y) ((mem_gf w _).2 rfl)
    have h2 := congrArg (fun a : Form A => a Z) ((mem_gf w _).1 h1)
    simp only [dorf, LinearMap.sub_apply, lieForm_app, contrD_app] at h2
    rw [hw ⁅X, Z⁆ Y, hw ⁅Y, Z⁆ X, ← h2]; ring
  · intro h
    refine ⟨fun u => ?_, ?_⟩
    · constructor
      · intro hu v hv
        rw [mem_gf] at hu hv
        rw [pair, hu, hv, hw]; ring
      · intro hu
        rw [mem_gf]
        ext Y
        have := hu (Y, w Y) ((mem_gf w _).2 rfl)
        simp only [pair] at this
        rw [hw]; exact eq_neg_of_add_eq_zero_left this
    · intro u hu v hv
      rw [mem_gf] at hu hv ⊢
      ext Z
      have := h u.1 v.1 Z
      rw [hw ⁅u.1, Z⁆ v.1, hw ⁅v.1, Z⁆ u.1] at this
      simp only [dorf, LinearMap.sub_apply, lieForm_app, contrD_app, hu, hv]
      linear_combination this

noncomputable def eqH {M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P B : Submodule ℝ M) (Q C : Submodule ℝ N) (e : P ≃ₗ[ℝ] Q)
    (h : ∀ x : P, (x : M) ∈ B ↔ (e x : N) ∈ C) :
    Coh P B ≃ₗ[ℝ] Coh Q C :=
  Submodule.Quotient.equiv _ _ e (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).1 hx
    · intro hy
      refine ⟨e.symm y, ?_, by simp⟩
      exact (h _).2 (by simpa using hy))

noncomputable def eForm (w : VF A →ₗ[A] Form A) (hD : IsDirac (graphForm w)) :
    Z1 (graphForm w) ≃ₗ[ℝ] Closed1 A where
  toFun φ := ⟨(φ : graphForm w →ₗ[A] A).comp
      (LinearMap.rangeRestrict (LinearMap.prod LinearMap.id w)), by
    intro X Y
    have h1 := hD.2 (X, w X) ((mem_gf w _).2 rfl) (Y, w Y) ((mem_gf w _).2 rfl)
    exact φ.2 ⟨(X, w X), (mem_gf w _).2 rfl⟩ ⟨(Y, w Y), (mem_gf w _).2 rfl⟩
      ⟨(⁅X, Y⁆, w ⁅X, Y⁆), (mem_gf w _).2 rfl⟩ (Prod.ext rfl ((mem_gf w _).1 h1).symm)⟩
  invFun a := ⟨(a : Form A).comp ((LinearMap.fst A _ _).comp (graphForm w).subtype), by
    intro u v z e
    change (a : Form A) (z : E A).1 = _
    rw [e]
    exact a.2 _ _⟩
  map_add' φ ψ := rfl
  map_smul' r φ := rfl
  left_inv φ := by
    ext u
    change (φ : graphForm w →ₗ[A] A) ⟨((u : E A).1, w (u : E A).1), _⟩ = _
    congr 1
    exact Subtype.ext (Prod.ext rfl ((mem_gf w _).1 u.2).symm)
  right_inv a := rfl

lemma pb_skew (p : Form A →ₗ[A] VF A) (hp : ∀ a b : Form A, b (p a) = - a (p b)) (f g : A) :
    pb p f g = - pb p g f := hp (d f) (d g)

lemma dorf_exact (p : Form A →ₗ[A] VF A) (f g : A) :
    (dorf (p (d f), d f) (p (d g), d g)).2 = d (pb p f g) := by
  ext Z
  simp only [dorf, LinearMap.sub_apply, lieForm_app, contrD_app, d_app,
    Derivation.commutator_apply, pb]
  ring

lemma d_mul (f g : A) : d (f * g) = f • d g + g • d f := by
  ext X; simp

lemma gb_iso (p : Form A →ₗ[A] VF A) (hp : ∀ a b : Form A, b (p a) = - a (p b)) (a b : Form A) :
    pair (p a, a) (p b, b) = 0 := by
  simp only [pair]; rw [hp a b]; ring

lemma gb_dirac (hs : Submodule.span A (Set.range (d (A := A))) = ⊤)
    (p : Form A →ₗ[A] VF A) (hp : ∀ a b : Form A, b (p a) = - a (p b)) :
    IsDirac (graphBiv p) ↔
      ∀ f g h, pb p f (pb p g h) + pb p g (pb p h f) + pb p h (pb p f g) = 0 := by
  have key : ∀ f g h, (⁅p (d f), p (d g)⁆ h = p (d (pb p f g)) h ↔
      pb p f (pb p g h) + pb p g (pb p h f) + pb p h (pb p f g) = 0) := by
    intro f g h
    have e1 : pb p h (pb p f g) = - p (d (pb p f g)) h := pb_skew p hp _ _
    have e2 : pb p g (pb p h f) = - p (d g) (p (d f) h) := by
      rw [pb_skew p hp h f]; simp [pb]
    rw [e1, e2, Derivation.commutator_apply]
    simp only [pb]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  constructor
  · intro h f g k
    have h1 := h.2 (p (d f), d f) ((mem_gb p _).2 rfl) (p (d g), d g) ((mem_gb p _).2 rfl)
    rw [mem_gb, dorf_exact] at h1
    exact (key f g k).1 (congrArg (fun X : VF A => X k) h1)
  · intro hJ
    refine ⟨fun u => ?_, ?_⟩
    · constructor
      · intro hu v hv
        rw [mem_gb] at hu hv
        have := gb_iso p hp u.2 v.2
        rwa [← hu, ← hv] at this
      · intro hu
        rw [mem_gb]
        ext f
        have := hu (p (d f), d f) ((mem_gb p _).2 rfl)
        simp only [pair, d_app] at this
        have h2 := hp u.2 (d f)
        rw [d_app] at h2
        rw [h2]; linear_combination this
    · have main : ∀ a b : Form A, dorf (p a, a) (p b, b) ∈ graphBiv p := by
        intro a b
        have ha : a ∈ Submodule.span A (Set.range (d (A := A))) := by rw [hs]; trivial
        have hb : b ∈ Submodule.span A (Set.range (d (A := A))) := by rw [hs]; trivial
        have hsm : ∀ (c : A) (a : Form A), ((p (c • a), c • a) : E A) = c • (p a, a) := by
          intro c a; rw [map_smul]; rfl
        have had : ∀ (a b : Form A), ((p (a + b), a + b) : E A) = (p a, a) + (p b, b) := by
          intro c a; rw [map_add]; rfl
        have hm : ∀ a : Form A, ((p a, a) : E A) ∈ graphBiv p := fun a => (mem_gb p _).2 rfl
        induction ha using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨f, rfl⟩ := ha
          induction hb using Submodule.span_induction with
          | mem b hb =>
            obtain ⟨g, rfl⟩ := hb
            rw [mem_gb, dorf_exact]
            ext k
            exact (key f g k).2 (hJ f g k)
          | zero =>
            have := dorf_smul_right (p (d f), d f) (p 0, 0) 0
            rw [zero_smul, zero_smul, zero_add] at this
            have h0 : ((p (0 : Form A), 0) : E A) = 0 := by rw [map_zero]; rfl
            rw [h0] at this ⊢
            rw [this]; simp
          | add x y _ _ hx hy =>
            rw [had, dorf_add_right]; exact add_mem hx hy
          | smul c x _ hx =>
            rw [hsm, dorf_smul_right]
            exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ (hm _))
        | zero =>
          have := dorf_smul_left ((p 0, 0) : E A) (p b, b) 0
          have h0 : ((p (0 : Form A), 0) : E A) = 0 := by rw [map_zero]; rfl
          rw [zero_smul, gb_iso p hp, zero_smul, zero_smul, map_zero, zero_smul] at this
          rw [h0, this]; simp
        | add x y _ _ hx hy =>
          rw [had, dorf_add_left]; exact add_mem hx hy
        | smul c x _ hx =>
          rw [hsm, dorf_smul_left, gb_iso p hp, zero_smul, add_zero]
          exact sub_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ (hm _))
      intro u hu v hv
      rw [mem_gb] at hu hv
      have := main u.2 v.2
      rwa [← hu, ← hv] at this

lemma pv_tensor (hs : Submodule.span A (Set.range (d (A := A))) = ⊤)
    (p : Form A →ₗ[A] VF A) (hp : ∀ a b : Form A, b (p a) = - a (p b))
    (X : VF A) (hX : X ∈ PoissonVF p) (a b : Form A) :
    X (a (p b)) - b ⁅p a, X⁆ + a ⁅p b, X⁆ = 0 := by
  have ha : a ∈ Submodule.span A (Set.range (d (A := A))) := by rw [hs]; trivial
  have hb : b ∈ Submodule.span A (Set.range (d (A := A))) := by rw [hs]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨g, rfl⟩ := hb
      have h1 := hX f g
      have h2 := pb_skew p hp (X f) g
      simp only [pb] at h1 h2
      simp only [d_app, Derivation.commutator_apply]
      linear_combination h1 + h2
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add, LinearMap.add_apply, add_lie] at *
      linear_combination hx + hy
    | smul c x _ hx =>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_lie', map_sub,
        Derivation.leibniz] at *
      linear_combination c * hx
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, add_lie] at *
    linear_combination hx + hy
  | smul c x _ hx =>
    have h3 := hp x b
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_lie', map_sub,
      Derivation.leibniz] at *
    linear_combination c * hx + X c * h3

/-- The element of the graph attached to a one form. -/
def gel (p : Form A →ₗ[A] VF A) : Form A →ₗ[A] graphBiv p :=
  LinearMap.rangeRestrict (LinearMap.prod p LinearMap.id)

lemma gel_eq (p : Form A →ₗ[A] VF A) (u : graphBiv p) : gel p (u : E A).2 = u :=
  Subtype.ext (Prod.ext ((mem_gb p _).1 u.2).symm rfl)

noncomputable def eBiv (hs : Submodule.span A (Set.range (d (A := A))) = ⊤)
    (p : Form A →ₗ[A] VF A) (hp : ∀ a b : Form A, b (p a) = - a (p b))
    (hD : IsDirac (graphBiv p)) :
    Z1 (graphBiv p) ≃ₗ[ℝ] PoissonVF p where
  toFun φ := ⟨Derivation.mk' (((φ : graphBiv p →ₗ[A] A).comp (gel p)).restrictScalars ℝ ∘ₗ d) (by
      intro f g
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, d_mul, map_add, map_smul]),
    by
      intro f g
      have h1 := hD.2 (p (d f), d f) ((mem_gb p _).2 rfl) (p (d g), d g) ((mem_gb p _).2 rfl)
      have h2 := φ.2 (gel p (d f)) (gel p (d g)) (gel p (d (pb p f g)))
        (by
          rw [mem_gb, dorf_exact] at h1
          exact Prod.ext h1.symm (dorf_exact p f g).symm)
      refine h2.trans ?_
      have h3 := pb_skew p hp ((φ : graphBiv p →ₗ[A] A) (gel p (d f))) g
      change _ = pb p ((φ : graphBiv p →ₗ[A] A) (gel p (d f))) g +
        p (d f) ((φ : graphBiv p →ₗ[A] A) (gel p (d g)))
      rw [h3]
      change p (d f) _ - p (d g) _ = - p (d g) _ + _
      ring⟩
  invFun X := ⟨{ toFun := fun u => (u : E A).2 X, map_add' := by simp, map_smul' := by simp }, by
      intro u v z e
      change (z : E A).2 (X : VF A) = (u : E A).1 ((v : E A).2 (X : VF A)) -
        (v : E A).1 ((u : E A).2 (X : VF A))
      have h := pv_tensor hs p hp X X.2 (u : E A).2 (v : E A).2
      rw [← (mem_gb p _).1 u.2, ← (mem_gb p _).1 v.2] at h
      rw [e]
      simp only [dorf, LinearMap.sub_apply, lieForm_app, contrD_app]
      linear_combination h⟩
  map_add' φ ψ := rfl
  map_smul' r φ := rfl
  left_inv φ := by
    apply Subtype.ext
    ext u
    change (u : E A).2 (Derivation.mk' _ _) = _
    have ha : (u : E A).2 ∈ Submodule.span A (Set.range (d (A := A))) := by rw [hs]; trivial
    conv_rhs => rw [← gel_eq p u]
    generalize (u : E A).2 = a at ha ⊢
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨f, rfl⟩ := ha; rfl
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.add_apply, map_add, map_add, hx, hy]
    | smul c x _ hx => rw [LinearMap.smul_apply, map_smul, map_smul, hx]
  right_inv X := by
    apply Subtype.ext
    ext f
    rfl

end

theorem OMA.solution : type_of% @OMA.S_mo_446781.main := by
  intro A _ _
  refine ⟨fun L hL => ⟨fun u hu v hv => dorf_neg L hL u v hu hv,
    fun u _ v _ a => dorf_smul_right u v a, fun u _ v _ w _ => dorf_jac u v w, B1_le L⟩,
    fun w hw => ⟨gf_dirac w hw, fun hc => ⟨?_, ?_⟩⟩, fun hs p hp => ⟨gb_dirac hs p hp, fun hD => ?_⟩⟩
  · ext f
    constructor
    · intro h
      ext X
      exact h (X, w X) ((mem_gf w _).2 rfl)
    · intro h u _
      exact congrArg (fun a : Form A => a u.1) h
  · have hD := (gf_dirac w hw).2 hc
    refine ⟨eqH _ _ _ _ (eForm w hD) ?_⟩
    intro φ
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      ext X
      change X f = (φ : graphForm w →ₗ[A] A) ⟨(X, w X), _⟩
      rw [← hf]; rfl
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      have : (φ : graphForm w →ₗ[A] A) = ((eForm w hD).symm (eForm w hD φ) : graphForm w →ₗ[A] A) := by
        rw [LinearEquiv.symm_apply_apply]
      rw [this]
      ext u
      change (u : E A).1 f = (eForm w hD φ : Form A) (u : E A).1
      rw [← hf]; rfl
  · have hB : ∀ φ : Z1 (graphBiv p), (φ : graphBiv p →ₗ[A] A) ∈ B1 (graphBiv p) ↔
        (eBiv hs p hp hD φ : VF A) ∈ Ham p := by
      intro φ
      constructor
      · rintro ⟨f, hf⟩
        refine ⟨-f, ?_⟩
        ext g
        change p (d (-f)) g = (φ : graphBiv p →ₗ[A] A) (gel p (d g))
        rw [← hf]
        change _ = p (d g) f
        have := pb_skew p hp f g
        simp only [pb] at this
        rw [map_neg, map_neg, Derivation.neg_apply, this, neg_neg]
      · rintro ⟨f, hf⟩
        refine ⟨-f, ?_⟩
        have : (φ : graphBiv p →ₗ[A] A) =
            ((eBiv hs p hp hD).symm (eBiv hs p hp hD φ) : graphBiv p →ₗ[A] A) := by
          rw [LinearEquiv.symm_apply_apply]
        rw [this]
        ext u
        change (u : E A).1 (-f) = (u : E A).2 (eBiv hs p hp hD φ : VF A)
        rw [← hf]
        change _ = (u : E A).2 (p (d f))
        have h2 := hp (d f) (u : E A).2
        rw [h2, d_app, ← (mem_gb p _).1 u.2, map_neg]
    refine ⟨?_, ⟨eBiv hs p hp hD, fun φ f => rfl, hB⟩, ⟨eqH _ _ _ _ (eBiv hs p hp hD) hB⟩⟩
    ext f
    constructor
    · intro h g
      have h1 := h (p (d g), d g) ((mem_gb p _).2 rfl)
      change p (d g) f = 0 at h1
      rw [pb_skew p hp]; simp only [pb]; rw [h1, neg_zero]
    · intro h u hu
      rw [mem_gb] at hu
      have h1 := hp u.2 (d f)
      have h2 : p (d f) = 0 := by ext g; exact h g
      rw [d_app, h2, map_zero, neg_zero] at h1
      rw [hu]; exact h1
