import OMAStatements.S_mo_390081
import Mathlib

open CategoryTheory OMA.S_mo_390081

namespace OMA_Helpers

variable {S : Type 1} [Category.{0} S] (K : SmoothSite S)

def st (s : S) : Setoid (Σ a : S, {p : a ⟶ s // K.P p}) where
  r x y := ∃ e : x.1 ≅ y.1, e.hom ≫ y.2.1 = x.2.1
  iseqv :=
    { refl := fun x => ⟨Iso.refl _, by simp⟩
      symm := by
        rintro x y ⟨e, he⟩
        exact ⟨e.symm, by simp [← he]⟩
      trans := by
        rintro x y z ⟨e, he⟩ ⟨e', he'⟩
        exact ⟨e ≪≫ e', by simp [← he, ← he']⟩ }

def Q (s : S) : Type 1 := Quotient (st K s)

variable {K}

def cl {a s : S} (p : a ⟶ s) (hp : K.P p) : Q K s := Quotient.mk (st K s) ⟨a, p, hp⟩

theorem cl_iff {a b s : S} (p : a ⟶ s) (q : b ⟶ s) (hp : K.P p) (hq : K.P q) :
    cl p hp = cl q hq ↔ ∃ e : a ≅ b, e.hom ≫ q = p :=
  ⟨fun h => Quotient.exact (s := st K s) h, fun h => Quotient.sound (s := st K s) h⟩

theorem cl_congr {a s : S} {p q : a ⟶ s} (h : p = q) (hp : K.P p) (hq : K.P q) :
    cl p hp = cl q hq := by subst h; rfl

theorem cl_surj {s : S} (x : Q K s) : ∃ (a : S) (p : a ⟶ s) (hp : K.P p), x = cl p hp := by
  induction x using Quotient.inductionOn with
  | h x => exact ⟨x.1, x.2.1, x.2.2, rfl⟩

theorem cart_cl {a a' b c c' d : S} {u : a ⟶ b} {v : a ⟶ c} {u' : a' ⟶ b} {v' : a' ⟶ c'}
    {f : b ⟶ d} {p : c ⟶ d} {p' : c' ⟶ d} (h : K.Cart u v f p) (h' : K.Cart u' v' f p')
    (e : c ≅ c') (he : e.hom ≫ p' = p) (hu : K.P u) (hu' : K.P u') : cl u hu = cl u' hu' := by
  subst he
  obtain ⟨i, hi, _⟩ := K.unique_up_to_iso (K.replace_iso e p' h) h'
  exact (cl_iff _ _ _ _).2 ⟨i, hi⟩

noncomputable def pull {s t : S} (f : s ⟶ t) : Q K t → Q K s :=
  Quotient.lift (s := st K t)
    (fun x => cl (K.exists_cart f x.2.1 x.2.2).choose_spec.choose
      (K.stable (K.exists_cart f x.2.1 x.2.2).choose_spec.choose_spec.choose_spec x.2.2))
    (by
      rintro x y ⟨e, he⟩
      exact cart_cl (K.exists_cart f x.2.1 x.2.2).choose_spec.choose_spec.choose_spec
        (K.exists_cart f y.2.1 y.2.2).choose_spec.choose_spec.choose_spec e he _ _)

theorem pull_cl {a b c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {p : c ⟶ d}
    (h : K.Cart u v f p) (hp : K.P p) : pull f (cl p hp) = cl u (K.stable h hp) :=
  cart_cl (K.exists_cart f p hp).choose_spec.choose_spec.choose_spec h (Iso.refl _) (by simp) _ _

def sharp {s t : S} (p : s ⟶ t) (hp : K.P p) : Q K s → Q K t :=
  Quotient.lift (s := st K s) (fun x => cl (x.2.1 ≫ p) (K.P_comp _ _ x.2.2 hp))
    (by
      rintro x y ⟨e, he⟩
      exact (cl_iff _ _ _ _).2 ⟨e, by rw [← he, Category.assoc]⟩)

theorem sharp_cl {a s t : S} (q : a ⟶ s) (p : s ⟶ t) (hq : K.P q) (hp : K.P p) :
    sharp p hp (cl q hq) = cl (q ≫ p) (K.P_comp q p hq hp) := rfl

theorem P_id (s : S) : K.P (𝟙 s) := K.P_iso (Iso.refl s)

theorem pull_id (s : S) (x : Q K s) : pull (𝟙 s) x = x := by
  obtain ⟨a, p, hp, rfl⟩ := cl_surj x
  exact pull_cl (K.symm (K.id_cart p)) hp

theorem pull_comp {s t r : S} (f : s ⟶ t) (g : t ⟶ r) (x : Q K r) :
    pull (f ≫ g) x = pull f (pull g x) := by
  obtain ⟨a, p, hp, rfl⟩ := cl_surj x
  obtain ⟨b, u, v, h⟩ := K.exists_cart g p hp
  obtain ⟨b', u', v', h'⟩ := K.exists_cart f u (K.stable h hp)
  rw [pull_cl h hp, pull_cl h' _, pull_cl (K.paste h h') hp]

theorem sharp_id (s : S) (h : K.P (𝟙 s)) (x : Q K s) : sharp (𝟙 s) h x = x := by
  obtain ⟨a, p, hp, rfl⟩ := cl_surj x
  exact cl_congr (Category.comp_id p) _ _

theorem sharp_comp {s t r : S} (p : s ⟶ t) (q : t ⟶ r) (hp : K.P p) (hq : K.P q) (x : Q K s) :
    sharp (p ≫ q) (K.P_comp p q hp hq) x = sharp q hq (sharp p hp x) := by
  obtain ⟨a, l, hl, rfl⟩ := cl_surj x
  exact cl_congr (Category.assoc l p q).symm _ _

theorem base_change {a b c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {p : c ⟶ d}
    (h : K.Cart u v f p) (hp : K.P p) (x : Q K c) :
    pull f (sharp p hp x) = sharp u (K.stable h hp) (pull v x) := by
  obtain ⟨e, q, hq, rfl⟩ := cl_surj x
  obtain ⟨b', u', v', h'⟩ := K.exists_cart v q hq
  rw [pull_cl h' hq, sharp_cl, sharp_cl,
    pull_cl (K.symm (K.paste (K.symm h) (K.symm h'))) _]

noncomputable def mul {s : S} (x y : Q K s) : Q K s :=
  Quotient.lift (s := st K s) (fun x => sharp x.2.1 x.2.2 (pull x.2.1 y))
    (by
      rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩ ⟨e, he⟩
      dsimp only at e he ⊢
      obtain ⟨c, r, hr, rfl⟩ := cl_surj y
      obtain ⟨a', u, v, h⟩ := K.exists_cart p r hr
      obtain ⟨b', u', v', h'⟩ := K.exists_cart q r hr
      subst he
      obtain ⟨i, _, hi⟩ := K.unique_up_to_iso (K.replace_iso e q (K.symm h)) (K.symm h')
      rw [pull_cl h hr, pull_cl h' hr]
      exact (cl_iff _ _ _ _).2 ⟨i, by rw [← Category.assoc, hi, Category.assoc]⟩) x

theorem mul_cl {a s : S} (p : a ⟶ s) (hp : K.P p) (y : Q K s) :
    mul (cl p hp) y = sharp p hp (pull p y) := rfl

theorem mul_comm' {s : S} (x y : Q K s) : mul x y = mul y x := by
  obtain ⟨a, p, hp, rfl⟩ := cl_surj x
  obtain ⟨b, q, hq, rfl⟩ := cl_surj y
  obtain ⟨c, u, v, h⟩ := K.exists_cart p q hq
  rw [mul_cl, mul_cl, pull_cl h hq, pull_cl (K.symm h) hp]
  exact cl_congr (K.comm h) _ _

theorem pull_mul {s t : S} (f : s ⟶ t) (x y : Q K t) :
    pull f (mul x y) = mul (pull f x) (pull f y) := by
  obtain ⟨a, p, hp, rfl⟩ := cl_surj x
  obtain ⟨c, u, v, h⟩ := K.exists_cart f p hp
  rw [mul_cl, base_change h hp, pull_cl h hp, mul_cl, ← pull_comp, ← pull_comp, K.comm h]

theorem sharp_mul {s t : S} (p : s ⟶ t) (hp : K.P p) (x : Q K s) (y : Q K t) :
    sharp p hp (mul x (pull p y)) = mul (sharp p hp x) y := by
  obtain ⟨a, q, hq, rfl⟩ := cl_surj x
  rw [mul_cl, sharp_cl, mul_cl, ← pull_comp, sharp_comp]

theorem one_mul' {s : S} (x : Q K s) : mul (cl (𝟙 s) (P_id s)) x = x := by
  rw [mul_cl, pull_id, sharp_id]

noncomputable instance inst (s : S) : CommMonoid (Q K s) where
  mul := mul
  one := cl (𝟙 s) (P_id s)
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    obtain ⟨a, p, hp, rfl⟩ := cl_surj x
    rw [mul_cl, mul_cl, pull_mul, sharp_mul]
  one_mul := one_mul'
  mul_one x := (mul_comm' _ _).trans (one_mul' x)
  mul_comm := mul_comm'

variable (K) in
noncomputable def G : Formalism K where
  obj := Q K
  mon := inst
  pull f :=
    { toFun := pull f
      map_one' := pull_cl (K.id_cart f) (P_id _)
      map_mul' := pull_mul f }
  sharp := sharp
  pull_id := pull_id
  pull_comp := pull_comp
  sharp_id := sharp_id
  sharp_comp := sharp_comp
  base_change := base_change
  projection p hp x y := by
    change sharp p hp (mul (pull p y) x) = mul y (sharp p hp x)
    rw [mul_comm', sharp_mul, mul_comm']

theorem sharp_iso (C : Formalism K) {a b : S} (e : a ≅ b) :
    C.sharp e.hom (K.P_iso e) 1 = 1 := by
  have h1 : K.Cart (𝟙 a) (e.hom ≫ e.symm.hom) e.hom e.hom := by
    apply K.replace_iso e.symm e.hom
    have := K.id_cart e.hom
    simpa using this
  have h2 := C.base_change h1 (K.P_iso e) 1
  rw [map_one, C.sharp_id] at h2
  have h3 := C.pull_comp e.inv e.hom (C.sharp e.hom (K.P_iso e) 1)
  rw [h2, map_one, e.inv_hom_id, C.pull_id] at h3
  exact h3

theorem sharp_congr (C : Formalism K) {a b : S} {p q : a ⟶ b} (h : p = q) (hp : K.P p)
    (hq : K.P q) (x : C.obj a) : C.sharp p hp x = C.sharp q hq x := by subst h; rfl

def ph (C : Formalism K) (s : S) : Q K s → C.obj s :=
  Quotient.lift (s := st K s) (fun x => C.sharp x.2.1 x.2.2 1)
    (by
      rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩ ⟨e, he⟩
      dsimp only at e he ⊢
      rw [← sharp_congr C he (K.P_comp _ _ (K.P_iso e) hq) hp, C.sharp_comp _ _ (K.P_iso e) hq,
        sharp_iso])

theorem ph_cl (C : Formalism K) {a s : S} (p : a ⟶ s) (hp : K.P p) :
    ph C s (cl p hp) = C.sharp p hp 1 := rfl

theorem ph_pull (C : Formalism K) {s t : S} (f : s ⟶ t) (x : Q K t) :
    ph C s (pull f x) = C.pull f (ph C t x) := by
  obtain ⟨a, p, hp, rfl⟩ := cl_surj x
  obtain ⟨c, u, v, h⟩ := K.exists_cart f p hp
  rw [pull_cl h hp, ph_cl, ph_cl, C.base_change h hp, map_one]

theorem ph_sharp (C : Formalism K) {s t : S} (p : s ⟶ t) (hp : K.P p) (x : Q K s) :
    ph C t (sharp p hp x) = C.sharp p hp (ph C s x) := by
  obtain ⟨a, q, hq, rfl⟩ := cl_surj x
  rw [sharp_cl, ph_cl, ph_cl, C.sharp_comp]

theorem ph_mul (C : Formalism K) {s : S} (x y : Q K s) :
    ph C s (mul x y) = ph C s x * ph C s y := by
  obtain ⟨a, p, hp, rfl⟩ := cl_surj x
  rw [mul_cl, ph_sharp, ph_pull, ph_cl, mul_comm, ← C.projection, mul_one]

noncomputable def phi (C : Formalism K) : (G K).Hom C where
  app s :=
    { toFun := ph C s
      map_one' := C.sharp_id s _ 1
      map_mul' := ph_mul C }
  app_pull := ph_pull C
  app_sharp := ph_sharp C

theorem phi_unique (C : Formalism K) (ψ : (G K).Hom C) : ψ = phi C := by
  have key : ψ.app = (phi C).app := by
    funext s
    ext x
    obtain ⟨a, p, hp, rfl⟩ := cl_surj x
    have h1 : cl p hp = (G K).sharp p hp 1 := cl_congr (Category.id_comp p).symm _ _
    rw [h1, ψ.app_sharp, (phi C).app_sharp, map_one, map_one]
  cases ψ
  dsimp only at key
  subst key
  rfl

def site (P : MorphismProperty S) [P.IsMultiplicative] [P.RespectsIso]
    [P.IsStableUnderBaseChange]
    (H : ∀ {b c d : S} (f : b ⟶ d) (g : c ⟶ d), P g → Limits.HasPullback f g) :
    SmoothSite S where
  P f := P f
  Cart u v f g := IsPullback u v f g
  P_iso e := P.of_isIso e.hom
  P_comp f g := P.comp_mem f g
  comm h := h.w
  symm h := h.flip
  stable h hg := P.of_isPullback h.flip hg
  exists_cart f g hg := by
    haveI := H f g hg
    exact ⟨_, _, _, IsPullback.of_hasPullback f g⟩
  unique_up_to_iso h h' := ⟨h.isoIsPullback _ _ h', by simp, by simp⟩
  id_cart f := IsPullback.of_horiz_isIso ⟨by simp⟩
  replace_iso e g h := IsPullback.of_iso h (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)
  paste h h' := h'.paste_vert h

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_390081.main := by
  refine ⟨?_, ?_⟩
  · intro S _ K
    refine ⟨G K, fun p hp => cl p hp, fun s x => cl_surj x, fun p q hp hq => cl_iff p q hp hq,
      fun h hp => pull_cl h hp, fun q p hq hp => rfl, fun C => ⟨phi C, fun p hp => rfl,
      phi_unique C⟩⟩
  · intro S _ P _ _ _ H
    exact ⟨site P H, fun f => Iff.rfl, fun u v f g => Iff.rfl⟩
