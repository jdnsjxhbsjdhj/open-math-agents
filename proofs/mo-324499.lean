import OMAStatements.S_mo_324499

/-!
# Gerbes over a point and over a classifying space

Source: https://mathoverflow.net/questions/324499
Credit: @Kay0k1
-/

open OMA.S_mo_324499
open CategoryTheory

namespace GerbeProof

lemma point (C : Type) [Groupoid.{0} C] (hC : IsGerbe C) (x : C) :
    Nonempty (SingleObj (Aut x) ≌ C) := by
  let F : SingleObj (Aut x) ⥤ C := SingleObj.functor (Aut.toEnd x)
  have h1 : F.Faithful := ⟨fun {a b} f g h => by
    apply Iso.ext
    exact h⟩
  have h2 : F.Full := ⟨fun {a b} f => ⟨(asIso (show x ⟶ x from f) : Aut x), rfl⟩⟩
  have h3 : F.EssSurj := ⟨fun y => ⟨SingleObj.star _, ⟨(Groupoid.isoEquivHom _ _).symm (hC.2 x y).some⟩⟩⟩
  have : F.IsEquivalence := { }
  exact ⟨F.asEquivalence⟩

lemma point2 (C D : Type) [Groupoid.{0} C] [Groupoid.{0} D] (hC : IsGerbe C) (hD : IsGerbe D)
    (x : C) (y : D) : Nonempty (C ≌ D) ↔ Nonempty (Aut x ≃* Aut y) := by
  constructor
  · rintro ⟨e⟩
    have i : e.functor.obj x ≅ y := (Groupoid.isoEquivHom _ _).symm (hD.2 (e.functor.obj x) y).some
    exact ⟨(e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful x).trans i.conjAut⟩
  · rintro ⟨e⟩
    exact ⟨(point C hC x).some.symm.trans (e.toSingleObjEquiv.trans (point D hD y).some)⟩

variable {G A : Type} [Group G] [CommGroup A]

lemma exists_class (X : BandedGerbe G A) : ∃ c, IsCocycle c ∧ X.HasClass c := by
  choose s hs using X.proj_surjective
  have h1 : ∀ g h, ∃ a, X.incl a = s g * s h * (s (g * h))⁻¹ := by
    intro g h
    rw [← X.exact]
    simp [hs]
  choose c hc using h1
  have hc' : ∀ g h, s g * s h = X.incl (c g h) * s (g * h) := by
    intro g h; rw [hc]; group
  refine ⟨c, fun g h k => ?_, s, hs, hc'⟩
  apply X.incl_injective
  have e1 : s g * s h * s k = X.incl (c g h * c (g * h) k) * s (g * h * k) := by
    rw [hc', mul_assoc, hc', ← mul_assoc, ← map_mul]
  have e2 : s g * s h * s k = X.incl (c h k * c g (h * k)) * s (g * h * k) := by
    rw [mul_assoc, hc', ← mul_assoc, ← X.central, mul_assoc, hc', ← mul_assoc, ← map_mul,
      mul_assoc g h k]
  exact mul_right_cancel (e1.symm.trans e2)

section construction
variable (c : G → G → A)

/-- The twisted product. -/
def Tw (_ : G → G → A) : Type := A × G

def mk (a : A) (g : G) : Tw c := (a, g)

lemma norm_left (hc : IsCocycle c) (k : G) : c 1 k = c 1 1 := by
  have := hc 1 1 k
  simp only [one_mul] at this
  exact (mul_right_cancel this).symm

lemma norm_right (hc : IsCocycle c) (g : G) : c g 1 = c 1 1 := by
  have := hc g 1 1
  simp only [mul_one] at this
  exact mul_right_cancel this

abbrev twGroup (hc : IsCocycle c) : Group (Tw c) :=
  letI : Mul (Tw c) := ⟨fun x y => (x.1 * y.1 * c x.2 y.2, x.2 * y.2)⟩
  letI : One (Tw c) := ⟨((c 1 1)⁻¹, 1)⟩
  letI : Inv (Tw c) := ⟨fun x => (x.1⁻¹ * (c x.2⁻¹ x.2)⁻¹ * (c 1 1)⁻¹, x.2⁻¹)⟩
  Group.ofLeftAxioms
    (by
      rintro ⟨a, g⟩ ⟨b, h⟩ ⟨d, k⟩
      refine Prod.ext ?_ (mul_assoc g h k)
      change a * b * c g h * d * c (g * h) k = a * (b * d * c h k) * c g (h * k)
      calc _ = a * b * d * (c g h * c (g * h) k) := by
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ = a * b * d * (c h k * c g (h * k)) := by rw [hc]
        _ = _ := by simp only [mul_assoc])
    (by
      rintro ⟨a, g⟩
      refine Prod.ext ?_ (one_mul g)
      change (c 1 1)⁻¹ * a * c 1 g = a
      rw [norm_left c hc g, mul_comm (c 1 1)⁻¹ a, inv_mul_cancel_right])
    (by
      rintro ⟨a, g⟩
      refine Prod.ext ?_ (inv_mul_cancel g)
      change a⁻¹ * (c g⁻¹ g)⁻¹ * (c 1 1)⁻¹ * a * c g⁻¹ g = (c 1 1)⁻¹
      calc _ = (a⁻¹ * a) * ((c g⁻¹ g)⁻¹ * c g⁻¹ g) * (c 1 1)⁻¹ := by
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ = _ := by simp)

lemma exists_gerbe (hc : IsCocycle c) : ∃ X : BandedGerbe G A, X.HasClass c := by
  letI := twGroup c hc
  have hmul : ∀ (a b : A) (g h : G), mk c a g * mk c b h = mk c (a * b * c g h) (g * h) :=
    fun _ _ _ _ => rfl
  let ι : A →* Tw c := MonoidHom.mk' (fun a => mk c (a * (c 1 1)⁻¹) 1) (by
    intro a b
    rw [hmul, one_mul]
    congr 1
    simp [mul_assoc, mul_comm, mul_left_comm])
  let π : Tw c →* G := MonoidHom.mk' (fun x => x.2) (fun _ _ => rfl)
  have hι : ∀ a, ι a = mk c (a * (c 1 1)⁻¹) 1 := fun _ => rfl
  have hπ : ∀ x, π x = x.2 := fun _ => rfl
  refine ⟨{ E := Tw c, incl := ι, proj := π, incl_injective := ?_, proj_surjective := ?_,
            exact := ?_, central := ?_ }, fun g => mk c 1 g, fun g => rfl, fun g h => ?_⟩
  · intro a b h
    exact mul_right_cancel (congrArg Prod.fst h)
  · intro g; exact ⟨mk c 1 g, rfl⟩
  · rintro ⟨a, g⟩
    constructor
    · intro h
      have h' : g = 1 := h
      subst h'
      exact ⟨a * c 1 1, by rw [hι, mul_inv_cancel_right]; rfl⟩
    · rintro ⟨b, hb⟩
      exact (congrArg Prod.snd hb).symm
  · rintro a ⟨b, g⟩
    change ι a * mk c b g = mk c b g * ι a
    rw [hι, hmul, hmul, norm_left c hc g, norm_right c hc g, mul_comm b, one_mul, mul_one]
  · change mk c 1 g * mk c 1 h = ι (c g h) * mk c 1 (g * h)
    rw [hι, hmul, hmul, norm_left c hc (g * h), one_mul (g * h)]
    congr 1
    simp

end construction

/-- A section gives the value at 1. -/
lemma section_one {X : BandedGerbe G A} {c : G → G → A} {s : G → X.E}
    (hs : ∀ g h, s g * s h = X.incl (c g h) * s (g * h)) : s 1 = X.incl (c 1 1) := by
  have := hs 1 1
  rw [one_mul] at this
  exact mul_right_cancel this

lemma swap4 {X : BandedGerbe G A} (a b : A) (x y : X.E) :
    X.incl a * x * (X.incl b * y) = X.incl (a * b) * (x * y) := by
  rw [map_mul, mul_assoc, ← mul_assoc x, ← X.central]
  simp only [mul_assoc]

lemma equiv_forward {X Y : BandedGerbe G A} {c c' : G → G → A} (hX : X.HasClass c)
    (hY : Y.HasClass c') (h : X.Equivalent Y) : Cohomologous c c' := by
  obtain ⟨s, hs, hsm⟩ := hX
  obtain ⟨t, ht, htm⟩ := hY
  obtain ⟨φ, h1, h2⟩ := h
  have hb : ∀ g, ∃ a, Y.incl a = t g * (φ (s g))⁻¹ := by
    intro g
    rw [← Y.exact]
    simp [ht, h2, hs]
  choose b hb using hb
  have hb' : ∀ g, t g = Y.incl (b g) * φ (s g) := by intro g; rw [hb]; group
  refine ⟨b, fun g h => ?_⟩
  apply Y.incl_injective
  have e : Y.incl (c' g h) * t (g * h) =
      Y.incl (c g h * (b g * b h * (b (g * h))⁻¹)) * t (g * h) := by
    rw [← htm, hb' g, hb' h, swap4, ← map_mul φ, hsm, map_mul φ, h1, hb' (g * h), ← mul_assoc,
      ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    calc b g * b h * c g h = c g h * (b g * b h) := mul_comm _ _
      _ = _ := by rw [mul_assoc, inv_mul_cancel_right]
  exact mul_right_cancel e

lemma equiv_backward {X Y : BandedGerbe G A} {c c' : G → G → A} (hX : X.HasClass c)
    (hY : Y.HasClass c') (h : Cohomologous c c') : X.Equivalent Y := by
  obtain ⟨s, hs, hsm⟩ := hX
  obtain ⟨t, ht, htm⟩ := hY
  obtain ⟨b, hb⟩ := h
  have ha : ∀ e : X.E, ∃ a, X.incl a = e * (s (X.proj e))⁻¹ := by
    intro e
    rw [← X.exact]
    simp [hs]
  choose α hα using ha
  have hα' : ∀ e, X.incl (α e) * s (X.proj e) = e := by intro e; rw [hα]; group
  have αmul : ∀ e f, α (e * f) = α e * α f * c (X.proj e) (X.proj f) := by
    intro e f
    apply X.incl_injective
    have : X.incl (α (e * f)) * s (X.proj (e * f)) =
        X.incl (α e * α f * c (X.proj e) (X.proj f)) * s (X.proj (e * f)) := by
      rw [hα']
      conv_lhs => rw [← hα' e, ← hα' f]
      rw [swap4, hsm, ← mul_assoc, ← map_mul, map_mul X.proj]
    exact mul_right_cancel this
  let φ : X.E →* Y.E := MonoidHom.mk'
    (fun e => Y.incl (α e * (b (X.proj e))⁻¹) * t (X.proj e)) (by
      intro e f
      rw [swap4, htm, ← mul_assoc, ← map_mul, αmul, map_mul X.proj, hb]
      congr 2
      generalize X.proj e = g
      generalize X.proj f = h
      calc α e * α f * c g h * (b (g * h))⁻¹
          = (b g)⁻¹ * b g * ((b h)⁻¹ * b h) * (α e * α f * c g h * (b (g * h))⁻¹) := by simp
        _ = _ := by simp only [mul_comm, mul_left_comm, mul_assoc])
  have hφ : ∀ e, φ e = Y.incl (α e * (b (X.proj e))⁻¹) * t (X.proj e) := fun _ => rfl
  have hinclY : ∀ a, Y.proj (Y.incl a) = 1 := fun a => (Y.exact _).2 ⟨a, rfl⟩
  have hinclX : ∀ a, X.proj (X.incl a) = 1 := fun a => (X.exact _).2 ⟨a, rfl⟩
  have hproj : ∀ e, Y.proj (φ e) = X.proj e := by
    intro e; rw [hφ, map_mul, hinclY, one_mul, ht]
  have hband : ∀ a, φ (X.incl a) = Y.incl a := by
    intro a
    have e1 : α (X.incl a) * c 1 1 = a := by
      apply X.incl_injective
      have := hα' (X.incl a)
      rwa [hinclX, section_one hsm, ← map_mul] at this
    rw [hφ, hinclX, section_one htm, ← map_mul, hb, one_mul]
    congr 1
    calc _ = α (X.incl a) * c 1 1 := by
          simp [mul_comm, mul_left_comm]
      _ = a := e1
  have hbij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro e he
      have h1 : X.proj e = 1 := by rw [← hproj, he, map_one]
      obtain ⟨a, rfl⟩ := (X.exact e).1 h1
      rw [hband] at he
      have : a = 1 := Y.incl_injective (by rw [he, map_one])
      rw [this, map_one]
    · intro y
      obtain ⟨e, he⟩ := X.proj_surjective (Y.proj y)
      obtain ⟨a, ha⟩ := (Y.exact ((φ e)⁻¹ * y)).1 (by rw [map_mul, map_inv, hproj, he]; group)
      exact ⟨e * X.incl a, by rw [map_mul, hband, ha]; group⟩
  exact ⟨MulEquiv.ofBijective φ hbij, hband, hproj⟩

lemma neutral_iff {X : BandedGerbe G A} {c : G → G → A} (hX : X.HasClass c) :
    X.Neutral ↔ Cohomologous c (fun _ _ => 1) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact equiv_forward hX ⟨σ, hσ, fun g h => by simp⟩ ⟨MulEquiv.refl _, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨b, hb⟩
    obtain ⟨s, hs, hsm⟩ := hX
    refine ⟨MonoidHom.mk' (fun g => X.incl (b g) * s g) (fun g h => ?_), fun g => ?_⟩
    · rw [swap4, hsm, ← mul_assoc, ← map_mul]
      congr 2
      have := hb g h
      rw [← mul_assoc, eq_mul_inv_iff_mul_eq, one_mul] at this
      rw [this, mul_comm]
    · change X.proj (X.incl (b g) * s g) = g
      rw [map_mul, (X.exact _).2 ⟨_, rfl⟩, one_mul, hs]

end GerbeProof

open GerbeProof in
theorem OMA.solution : type_of% @OMA.S_mo_324499.main := by
  refine ⟨fun C _ hC x => point C hC x, fun C D _ _ hC hD x y => point2 C D hC hD x y, ?_⟩
  intro G A _ _
  exact ⟨exists_class, exists_gerbe, fun X Y c c' hX hY =>
    ⟨equiv_forward hX hY, equiv_backward hX hY⟩, fun X c hX => neutral_iff hX⟩
