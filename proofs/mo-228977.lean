import OMAStatements.S_mo_228977

open OMA.S_mo_228977 CategoryTheory Opposite TopologicalSpace

namespace OMA.P228977

noncomputable section

/-! ### The embedding -/

theorem embed_full : embed.Full where
  map_surjective {M N} φ := by
    choose f0 hf using φ.2
    let f : M.U → N.U := f0
    have hc : ∀ (h : Hol N) (u : M.U), (φ.1 h).1 u = h.1 (f u) :=
      fun h u => AlgHom.congr_fun (hf u) h
    refine ⟨⟨f, fun i => ?_⟩, ?_⟩
    · have : (fun u => (f u : Fin N.n → ℂ) i) = (φ.1 (coord N i)).1 :=
        funext fun u => (hc (coord N i) u).symm
      rw [this]
      exact (φ.1 (coord N i)).2
    · refine Subtype.ext (AlgHom.ext fun h => Subtype.ext (funext fun u => ?_))
      exact (hc h u).symm

theorem embed_faithful : embed.Faithful where
  map_injective {M N} f g h := by
    refine Subtype.ext (funext fun u => Subtype.ext (funext fun i => ?_))
    have h1 := AlgHom.congr_fun (congrArg Subtype.val h) (coord N i)
    exact congrFun (congrArg Subtype.val h1) u

/-! ### Entire functions -/

abbrev E : Type := Hol plane

def zz : E := coord plane ⟨0, Nat.one_pos⟩

def pnt (t : ℂ) : plane.U := ⟨fun _ => t, trivial⟩

def one (g : E) (t : ℂ) : ℂ := g.1 (pnt t)

theorem one_diff (g : E) : Differentiable ℂ (one g) := by
  obtain ⟨G, hG, hg⟩ := g.2
  have h1 : Differentiable ℂ G := fun z => (hG z trivial).differentiableAt (by
    exact (plane.U.isOpen).mem_nhds trivial)
  have h2 : one g = fun t => G (fun _ => t) := funext fun t => (hg (pnt t)).symm
  rw [h2]
  exact h1.comp (differentiable_pi.2 fun _ => differentiable_id)

theorem one_inj {g h : E} (H : ∀ t, one g t = one h t) : g = h := by
  refine Subtype.ext (funext fun u => ?_)
  have hu : u = pnt (u.1 ⟨0, Nat.one_pos⟩) := by
    refine Subtype.ext (funext fun i => ?_)
    exact congrArg u.1 (Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩)
  rw [hu]
  exact H _

def mkE (f : ℂ → ℂ) (hf : Differentiable ℂ f) : E :=
  ⟨fun u => f (u.1 ⟨0, Nat.one_pos⟩), fun z => f (z ⟨0, Nat.one_pos⟩),
    (hf.comp (differentiable_apply _)).differentiableOn, fun _ => rfl⟩

theorem one_mkE (f : ℂ → ℂ) (hf : Differentiable ℂ f) (t : ℂ) : one (mkE f hf) t = f t := rfl

theorem hadamard (g : E) (c : ℂ) :
    ∃ h : E, g = algebraMap ℂ E (one g c) + (zz - algebraMap ℂ E c) * h := by
  have hd : Differentiable ℂ (dslope (one g) c) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 (one_diff g).differentiableOn
  refine ⟨mkE _ hd, one_inj fun t => ?_⟩
  have h1 := sub_smul_dslope (one g) c t
  rw [smul_eq_mul] at h1
  show one g t = one g c + (t - c) * dslope (one g) c t
  rw [h1]; ring

theorem deriv_diff (g : E) : Differentiable ℂ (deriv (one g)) := by
  rw [← differentiableOn_univ]
  exact (one_diff g).differentiableOn.deriv isOpen_univ

def dd (g : E) : E := mkE (deriv (one g)) (deriv_diff g)

theorem dd_add (g h : E) : dd (g + h) = dd g + dd h :=
  one_inj fun t => deriv_add (one_diff g t) (one_diff h t)

theorem dd_mul (g h : E) : dd (g * h) = dd g * h + g * dd h :=
  one_inj fun t => deriv_mul (one_diff g t) (one_diff h t)

theorem dd_const (r : ℂ) : dd (algebraMap ℂ E r) = 0 :=
  one_inj fun t => deriv_const t r

theorem dd_zz : dd zz = 1 := one_inj fun t => deriv_id t

/-! ### Separation and functional calculus -/

def Sep (A : Type) [CommRing A] [Algebra ℂ A] : Prop :=
  ∀ a x : A, (∀ (c : ℂ) (m : ℕ), ∃ y, x = (a - algebraMap ℂ A c) ^ m * y) → x = 0

def Calc (A : Type) [CommRing A] [Algebra ℂ A] : Prop := ∀ a : A, ∃ Φ : E →ₐ[ℂ] A, Φ zz = a

theorem snd_pow_dvd {A : Type} [CommRing A] (b : DualNumber A) (m : ℕ) :
    ∃ w, TrivSqZeroExt.snd (b ^ (m + 1)) = TrivSqZeroExt.fst b ^ m * w := by
  induction m with
  | zero => exact ⟨TrivSqZeroExt.snd b, by rw [zero_add, pow_one, pow_zero, one_mul]⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨TrivSqZeroExt.snd b + w, ?_⟩
    rw [pow_succ b (m + 1), DualNumber.snd_mul, hw, TrivSqZeroExt.fst_pow]
    ring

theorem sep_step {A : Type} [CommRing A] [Algebra ℂ A] (h : Sep A) : Sep (DualNumber A) := by
  intro a x hx
  have hb : ∀ c : ℂ, TrivSqZeroExt.fst (a - algebraMap ℂ (DualNumber A) c) =
      TrivSqZeroExt.fst a - algebraMap ℂ A c := fun c => rfl
  have h0 : TrivSqZeroExt.fst x = 0 := by
    refine h (TrivSqZeroExt.fst a) _ fun c m => ?_
    obtain ⟨y, hy⟩ := hx c m
    refine ⟨TrivSqZeroExt.fst y, ?_⟩
    rw [hy, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, hb]
  have h1 : TrivSqZeroExt.snd x = 0 := by
    refine h (TrivSqZeroExt.fst a) _ fun c m => ?_
    obtain ⟨y, hy⟩ := hx c (m + 1)
    obtain ⟨w, hw⟩ := snd_pow_dvd (a - algebraMap ℂ (DualNumber A) c) m
    refine ⟨(TrivSqZeroExt.fst a - algebraMap ℂ A c) * TrivSqZeroExt.snd y +
      w * TrivSqZeroExt.fst y, ?_⟩
    rw [hy, DualNumber.snd_mul, hw, TrivSqZeroExt.fst_pow, hb]
    ring
  exact TrivSqZeroExt.ext h0 h1

theorem calc_step {A : Type} [CommRing A] [Algebra ℂ A] (h : Calc A) : Calc (DualNumber A) := by
  intro a
  obtain ⟨Φ, hΦ⟩ := h (TrivSqZeroExt.fst a)
  have d1 : dd (1 : E) = 0 := by
    have := dd_const 1
    rwa [map_one] at this
  have d0 : dd (0 : E) = 0 := by
    have := dd_const 0
    rwa [map_zero] at this
  let F : E → DualNumber A := fun g =>
    TrivSqZeroExt.inl (Φ g) + TrivSqZeroExt.inr (TrivSqZeroExt.snd a * Φ (dd g))
  have f1 : ∀ g, TrivSqZeroExt.fst (F g) = Φ g := fun g => add_zero _
  have f2 : ∀ g, TrivSqZeroExt.snd (F g) = TrivSqZeroExt.snd a * Φ (dd g) := fun g => zero_add _
  refine ⟨{ toFun := F
            map_one' := ?_
            map_mul' := fun g k => ?_
            map_zero' := ?_
            map_add' := fun g k => ?_
            commutes' := fun r => ?_ }, ?_⟩
  · refine TrivSqZeroExt.ext ?_ ?_
    · rw [f1, map_one, TrivSqZeroExt.fst_one]
    · rw [f2, d1, map_zero, mul_zero, TrivSqZeroExt.snd_one]
  · refine TrivSqZeroExt.ext ?_ ?_
    · rw [f1, TrivSqZeroExt.fst_mul, f1, f1, map_mul]
    · rw [f2, DualNumber.snd_mul, f1, f1, f2, f2, dd_mul, map_add, map_mul, map_mul]
      ring
  · refine TrivSqZeroExt.ext ?_ ?_
    · show TrivSqZeroExt.fst (F 0) = _
      rw [f1, map_zero, TrivSqZeroExt.fst_zero]
    · show TrivSqZeroExt.snd (F 0) = _
      rw [f2, d0, map_zero, mul_zero, TrivSqZeroExt.snd_zero]
  · refine TrivSqZeroExt.ext ?_ ?_
    · show TrivSqZeroExt.fst (F (g + k)) = TrivSqZeroExt.fst (F g + F k)
      rw [f1, TrivSqZeroExt.fst_add, f1, f1, map_add]
    · show TrivSqZeroExt.snd (F (g + k)) = TrivSqZeroExt.snd (F g + F k)
      rw [f2, TrivSqZeroExt.snd_add, f2, f2, dd_add, map_add, mul_add]
  · refine TrivSqZeroExt.ext ?_ ?_
    · show TrivSqZeroExt.fst (F (algebraMap ℂ E r)) = algebraMap ℂ A r
      rw [f1, AlgHom.commutes]
    · show TrivSqZeroExt.snd (F (algebraMap ℂ E r)) = 0
      rw [f2, dd_const, map_zero, mul_zero]
  · refine TrivSqZeroExt.ext ?_ ?_
    · show TrivSqZeroExt.fst (F zz) = _
      rw [f1, hΦ]
    · show TrivSqZeroExt.snd (F zz) = _
      rw [f2, dd_zz, map_one, mul_one]

theorem sep_fn (M : Dom) : ∀ k, Sep (functions M k).carrier
  | 0 => by
    intro a x hx
    refine Subtype.ext (funext fun u => ?_)
    obtain ⟨y, hy⟩ := hx (a.1 u) 1
    have h1 : x.1 u = (a.1 u - a.1 u) ^ 1 * y.1 u := congrFun (congrArg Subtype.val hy) u
    rw [h1, sub_self, pow_one, zero_mul]
    rfl
  | k + 1 => sep_step (sep_fn M k)

theorem calc_fn (M : Dom) : ∀ k, Calc (functions M k).carrier
  | 0 => fun a => ⟨pull (M := M) (N := plane) ⟨fun u => pnt (a.1 u), fun _ => a.2⟩, rfl⟩
  | k + 1 => calc_step (calc_fn M k)

theorem hom_unique {A : Type} [CommRing A] [Algebra ℂ A] (hA : Sep A) (Φ Ψ : E →ₐ[ℂ] A)
    (h : Φ zz = Ψ zz) : Φ = Ψ := by
  have key : ∀ (c : ℂ) (m : ℕ) (g : E), ∃ y, Φ g - Ψ g = (Φ zz - algebraMap ℂ A c) ^ m * y := by
    intro c m
    induction m with
    | zero => exact fun g => ⟨Φ g - Ψ g, by rw [pow_zero, one_mul]⟩
    | succ m ih =>
      intro g
      obtain ⟨k, hk⟩ := hadamard g c
      obtain ⟨y, hy⟩ := ih k
      refine ⟨y, ?_⟩
      have e1 : Φ g = algebraMap ℂ A (one g c) + (Φ zz - algebraMap ℂ A c) * Φ k := by
        conv_lhs => rw [hk]
        rw [map_add, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes]
      have e2 : Ψ g = algebraMap ℂ A (one g c) + (Φ zz - algebraMap ℂ A c) * Ψ k := by
        conv_lhs => rw [hk]
        rw [map_add, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, h]
      rw [e1, e2, pow_succ]
      linear_combination (Φ zz - algebraMap ℂ A c) * hy
  exact AlgHom.ext fun g => sub_eq_zero.1 (hA (Φ zz) _ fun c m => key c m g)

theorem char_point (χ : E →ₐ[ℂ] ℂ) : χ = (functions plane 0).ev (pnt (χ zz)) := by
  refine AlgHom.ext fun g => ?_
  obtain ⟨k, hk⟩ := hadamard g (χ zz)
  have e1 : χ g = one g (χ zz) + (χ zz - χ zz) * χ k := by
    conv_lhs => rw [hk]
    rw [map_add, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes]
    rfl
  rw [e1, sub_self, zero_mul, add_zero]
  rfl

theorem plane_bij (Y : Thick) :
    Function.Bijective (fun φ : Y ⟶ embed.obj plane => (φ.1 zz : Y.fn.carrier)) := by
  constructor
  · intro φ ψ h
    exact Subtype.ext (hom_unique (sep_fn Y.base Y.order) φ.1 ψ.1 h)
  · intro a
    obtain ⟨Φ, hΦ⟩ := calc_fn Y.base Y.order a
    exact ⟨⟨Φ, fun u => ⟨_, char_point ((Y.fn.ev u).comp Φ)⟩⟩, hΦ⟩

def planeIso : (embed ⋙ yoneda).obj plane ≅ line :=
  NatIso.ofComponents (fun Y => (Equiv.ofBijective _ (plane_bij Y.unop)).toIso)
    (fun {_ _} _ => rfl)

/-! ### The infinitesimal line -/

/-- The product of `X` with the infinitesimal line. -/
abbrev suc (X : Thick) : Thick := ⟨X.base, X.order + 1⟩

def proj (X : Thick) : suc X ⟶ X :=
  ⟨TrivSqZeroExt.inlAlgHom ℂ X.fn.carrier X.fn.carrier, fun u => ⟨u, rfl⟩⟩

def gen (X : Thick) : infinitesimals.obj (op (suc X)) :=
  ⟨(DualNumber.eps : DualNumber X.fn.carrier), DualNumber.eps_mul_eps⟩

def liftHom {X Y : Thick} (f : Y ⟶ X) (d : infinitesimals.obj (op Y)) : Y ⟶ suc X :=
  ⟨DualNumber.lift (R := ℂ) (A := X.fn.carrier) (B := Y.fn.carrier)
      ⟨(f.1, d.1), d.2, fun _ => Commute.all _ _⟩, fun u => by
    obtain ⟨v, hv⟩ := f.2 u
    refine ⟨v, AlgHom.ext fun x => ?_⟩
    have hd : Y.fn.ev u d.1 = 0 := by
      have h1 : Y.fn.ev u d.1 * Y.fn.ev u d.1 = 0 := by rw [← map_mul, d.2, map_zero]
      exact mul_self_eq_zero.1 h1
    have h2 : Y.fn.ev u (f.1 (TrivSqZeroExt.fst x) + f.1 (TrivSqZeroExt.snd x) * d.1) =
        X.fn.ev v (TrivSqZeroExt.fst x) := by
      rw [map_add, map_mul, hd, mul_zero, add_zero]
      exact AlgHom.congr_fun hv _
    exact h2⟩

theorem liftHom_apply {X Y : Thick} (f : Y ⟶ X) (d : infinitesimals.obj (op Y))
    (x : DualNumber X.fn.carrier) :
    (liftHom f d).1 x = f.1 (TrivSqZeroExt.fst x) + f.1 (TrivSqZeroExt.snd x) * d.1 := rfl

theorem liftHom_proj {X Y : Thick} (f : Y ⟶ X) (d : infinitesimals.obj (op Y)) :
    liftHom f d ≫ proj X = f := by
  refine Subtype.ext (AlgHom.ext fun x => ?_)
  have : f.1 x + f.1 0 * d.1 = f.1 x := by rw [map_zero, zero_mul, add_zero]
  exact this

theorem liftHom_gen {X Y : Thick} (f : Y ⟶ X) (d : infinitesimals.obj (op Y)) :
    infinitesimals.map (liftHom f d).op (gen X) = d := by
  refine Subtype.ext ?_
  have : f.1 0 + f.1 1 * d.1 = d.1 := by rw [map_zero, map_one, one_mul, zero_add]
  exact this

theorem decompose {A : Type} [CommRing A] (x : DualNumber A) :
    x = TrivSqZeroExt.inl (TrivSqZeroExt.fst x) +
      TrivSqZeroExt.inl (TrivSqZeroExt.snd x) * DualNumber.eps := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero, add_zero,
      TrivSqZeroExt.fst_inl]
  · rw [TrivSqZeroExt.snd_add, DualNumber.snd_mul, DualNumber.fst_eps, mul_zero, add_zero,
      DualNumber.snd_eps, mul_one, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, zero_add]

theorem dual_eta {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (G : DualNumber A →ₐ[ℂ] B) (x : DualNumber A) :
    G (TrivSqZeroExt.inl (TrivSqZeroExt.fst x)) +
      G (TrivSqZeroExt.inl (TrivSqZeroExt.snd x)) * G DualNumber.eps = G x := by
  conv_rhs => rw [decompose x]
  rw [map_add, map_mul]

theorem liftHom_eta {X Y : Thick} (F : Y ⟶ suc X) :
    liftHom (F ≫ proj X) (infinitesimals.map F.op (gen X)) = F :=
  Subtype.ext (AlgHom.ext fun x => dual_eta (A := X.fn.carrier) (B := Y.fn.carrier) F.1 x)

def prodIso (X : Thick) :
    yoneda.obj (suc X) ≅ FunctorToTypes.prod (yoneda.obj X) infinitesimals where
  hom := { app := fun Y => TypeCat.ofHom fun F => (F ≫ proj X, infinitesimals.map F.op (gen X))
           naturality := fun _ _ _ => rfl }
  inv := { app := fun Y => TypeCat.ofHom fun q => liftHom q.1 q.2
           naturality := fun Y Z u => by
             ext q
             refine Subtype.ext (AlgHom.ext fun x => ?_)
             exact (map_add u.unop.1 _ _).symm ▸ (map_mul u.unop.1 _ _).symm ▸ rfl }
  hom_inv_id := by
    ext Y F
    exact liftHom_eta F
  inv_hom_id := by
    refine NatTrans.ext (funext fun Y => ConcreteCategory.hom_ext _ _ fun q => ?_)
    exact congrArg₂ Prod.mk (liftHom_proj q.1 q.2) (liftHom_gen q.1 q.2)

theorem kock_lawvere (X : Thick)
    (τ : FunctorToTypes.prod (yoneda.obj X) infinitesimals ⟶ line) :
    ∃! p : X.fn.carrier × X.fn.carrier,
      ∀ (Y : Thick) (f : Y ⟶ X) (d : infinitesimals.obj (op Y)),
        τ.app (op Y) (f, d) = f.1 p.1 + f.1 p.2 * d.1 := by
  let t : DualNumber X.fn.carrier := τ.app (op (suc X)) (proj X, gen X)
  refine ⟨(TrivSqZeroExt.fst t, TrivSqZeroExt.snd t), ?_, ?_⟩
  · intro Y f d
    let q : (FunctorToTypes.prod (yoneda.obj X) infinitesimals).obj (op (suc X)) := (proj X, gen X)
    have h1 := ConcreteCategory.congr_hom (τ.naturality (liftHom f d).op) q
    have h2 : (FunctorToTypes.prod (yoneda.obj X) infinitesimals).map (liftHom f d).op q =
        (f, d) := congrArg₂ Prod.mk (liftHom_proj f d) (liftHom_gen f d)
    have h3 : τ.app (op Y) ((FunctorToTypes.prod (yoneda.obj X) infinitesimals).map
        (liftHom f d).op q) = (liftHom f d).1 t := h1
    rw [h2] at h3
    exact h3
  · rintro ⟨a, b⟩ h
    have h1 : t = TrivSqZeroExt.inl a + TrivSqZeroExt.inl b * DualNumber.eps :=
      h (suc X) (proj X) (gen X)
    refine Prod.ext ?_ ?_
    · show a = TrivSqZeroExt.fst t
      rw [h1, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero, add_zero,
        TrivSqZeroExt.fst_inl]
    · show b = TrivSqZeroExt.snd t
      rw [h1, TrivSqZeroExt.snd_add, DualNumber.snd_mul, DualNumber.fst_eps, mul_zero, add_zero,
        DualNumber.snd_eps, mul_one, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, zero_add]

end

end OMA.P228977

open OMA.P228977 in
theorem OMA.solution : type_of% @OMA.S_mo_228977.main := by
  have := embed_full
  have := embed_faithful
  exact ⟨inferInstance, inferInstance, ⟨planeIso⟩, fun M k => ⟨prodIso ⟨M, k⟩⟩, kock_lawvere⟩
