import OMAStatements.S_mo_127862

open OMA.S_mo_127862

namespace OMA.P127862

universe u v

section general

variable {X : Type u} {A : Set X}

lemma gen_one {x : X} (hx : x ∈ A) : gen A x = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨x, hx, rfl⟩)

def lft {H : Type v} [Group H] (f : X → H) (hf : ∀ x ∈ A, f x = 1) : Fr X A →* H :=
  QuotientGroup.lift _ (FreeGroup.lift f) (by
    intro w hw
    have h : Subgroup.normalClosure (FreeGroup.of '' A) ≤ (FreeGroup.lift f).ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨x, hx, rfl⟩
      show FreeGroup.lift f (FreeGroup.of x) = 1
      rw [FreeGroup.lift_apply_of]
      exact hf x hx
    exact h hw)

lemma lft_gen {H : Type v} [Group H] (f : X → H) (hf : ∀ x ∈ A, f x = 1) (x : X) :
    lft f hf (gen A x) = f x := by
  show FreeGroup.lift f (FreeGroup.of x) = f x
  rw [FreeGroup.lift_apply_of]

lemma ind {P : Fr X A → Prop} (h1 : P 1) (hg : ∀ x, P (gen A x)) (hi : ∀ x, P (gen A x)⁻¹)
    (hm : ∀ a b, P a → P b → P (a * b)) (w : Fr X A) : P w := by
  induction w using QuotientGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | C1 => exact h1
    | of x => exact hg x
    | inv_of x _ => exact hi x
    | mul a b ha hb => exact hm _ _ ha hb

lemma hom_eq {H : Type v} [Group H] {f g : Fr X A →* H} (h : ∀ x, f (gen A x) = g (gen A x))
    (w : Fr X A) : f w = g w := by
  induction w using ind with
  | h1 => simp
  | hg x => exact h x
  | hi x => rw [map_inv, map_inv, h]
  | hm a b ha hb => rw [map_mul, map_mul, ha, hb]

end general

section core

variable (G : Type u) [Group G]

abbrev K := Fr (G × G) (wedge G)

def ε : Fr G {1} →* G := lft id (by rintro x rfl; rfl)

lemma ε_gen (g : G) : ε G (gen {1} g) = g := lft_gen _ _ _

lemma gen_unit : gen ({1} : Set G) 1 = 1 := gen_one rfl

def Phi : K G →* Fr G {1} :=
  lft (fun p => gen {1} p.1 * gen {1} p.2 * (gen {1} (p.1 * p.2))⁻¹) (by
    rintro ⟨g, h⟩ (h1 | h1)
    · simp only at h1
      subst h1
      simp [gen_unit]
    · simp only at h1
      subst h1
      simp [gen_unit])

lemma Phi_gen (g h : G) :
    Phi G (gen (wedge G) (g, h)) = gen {1} g * gen {1} h * (gen {1} (g * h))⁻¹ := lft_gen _ _ _

/-- Right multiplication by the generator `h` in the coordinates `K × G`. -/
def step (h : G) : Equiv.Perm (K G × G) where
  toFun p := (p.1 * gen (wedge G) (p.2, h), p.2 * h)
  invFun p := (p.1 * (gen (wedge G) (p.2 * h⁻¹, h))⁻¹, p.2 * h⁻¹)
  left_inv p := by simp
  right_inv p := by simp

lemma step_one : step G 1 = 1 := by
  ext1 p
  show (p.1 * gen (wedge G) (p.2, 1), p.2 * 1) = p
  rw [gen_one (show (p.2, (1 : G)) ∈ wedge G from Or.inr rfl), mul_one, mul_one]

def A : Fr G {1} →* (Equiv.Perm (K G × G))ᵐᵒᵖ :=
  lft (fun h => MulOpposite.op (step G h)) (by rintro x rfl; rw [step_one]; rfl)

def act (w : Fr G {1}) : Equiv.Perm (K G × G) := (A G w).unop

lemma act_gen (h : G) : act G (gen {1} h) = step G h := by
  unfold act A; rw [lft_gen]; rfl

lemma act_mul (w v : Fr G {1}) (p : K G × G) : act G (w * v) p = act G v (act G w p) := by
  unfold act; rw [map_mul]; rfl

lemma act_one (p : K G × G) : act G 1 p = p := by
  unfold act; rw [map_one]; rfl

lemma act_inv (w : Fr G {1}) (p q : K G × G) (h : act G w q = p) : act G w⁻¹ p = q := by
  rw [← h, ← act_mul, mul_inv_cancel, act_one]

lemma act_Phi (k : K G) : ∀ k' : K G, act G (Phi G k) (k', 1) = (k' * k, 1) := by
  have hgen : ∀ (x : G × G) (k' : K G),
      act G (Phi G (gen (wedge G) x)) (k', 1) = (k' * gen (wedge G) x, 1) := by
    rintro ⟨g, h⟩ k'
    have e : ∀ (a : K G) (x : G), step G x (a, 1) = (a, x) := by
      intro a x
      show (a * gen (wedge G) (1, x), 1 * x) = _
      rw [gen_one (show ((1 : G), x) ∈ wedge G from Or.inl rfl), mul_one, one_mul]
    rw [Phi_gen, act_mul, act_mul, act_gen, act_gen, e]
    apply act_inv
    rw [act_gen, e]
    rfl
  induction k using ind with
  | h1 => intro k'; rw [map_one, act_one, mul_one]
  | hg x => exact hgen x
  | hi x =>
    intro k'
    rw [map_inv]
    apply act_inv
    rw [hgen, inv_mul_cancel_right]
  | hm a b ha hb => intro k'; rw [map_mul, act_mul, ha, hb, mul_assoc]

lemma Phi_inj : Function.Injective (Phi G) := by
  intro a b h
  have := act_Phi G a 1
  rw [h, act_Phi] at this
  simpa using (congrArg Prod.fst this).symm

lemma normal_form (w : Fr G {1}) : ∀ p : K G × G,
    Phi G p.1 * gen {1} p.2 * w = Phi G (act G w p).1 * gen {1} (act G w p).2 := by
  have hgen : ∀ (h : G) (p : K G × G), Phi G p.1 * gen {1} p.2 * gen {1} h =
      Phi G (act G (gen {1} h) p).1 * gen {1} (act G (gen {1} h) p).2 := by
    intro h p
    rw [act_gen]
    show _ = Phi G (p.1 * gen (wedge G) (p.2, h)) * gen {1} (p.2 * h)
    rw [map_mul, Phi_gen]
    group
  induction w using ind with
  | h1 => intro p; rw [act_one, mul_one]
  | hg x => exact hgen x
  | hi x =>
    intro p
    have h := hgen x (act G (gen {1} x)⁻¹ p)
    rw [← act_mul, inv_mul_cancel, act_one] at h
    rw [← h, mul_inv_cancel_right]
  | hm a b ha hb => intro p; rw [← mul_assoc, ha, hb, act_mul]

lemma ε_Phi (k : K G) : ε G (Phi G k) = 1 := by
  have : ∀ k, ((ε G).comp (Phi G)) k = (1 : K G →* G) k := hom_eq (by
    rintro ⟨g, h⟩
    rw [MonoidHom.comp_apply, MonoidHom.one_apply, Phi_gen, map_mul, map_mul, map_inv, ε_gen, ε_gen, ε_gen, mul_inv_cancel])
  exact this k

lemma exists_form (w : Fr G {1}) : ∃ k g, Phi G k * gen {1} g = w := by
  have := normal_form G w (1, 1)
  rw [map_one, gen_unit, one_mul, one_mul] at this
  exact ⟨_, _, this.symm⟩

end core

end OMA.P127862

open OMA.P127862

theorem OMA.solution : type_of% @OMA.S_mo_127862.main := by
  refine ⟨fun G _ => ε G, fun G _ => Phi G, fun G _ g => ε_gen G g, fun G _ g h => Phi_gen G g h,
    fun G _ => ⟨Phi_inj G, ?_⟩, fun G _ => ⟨?_, ?_⟩, fun G H _ _ f => ?_⟩
  · ext w
    constructor
    · rintro ⟨k, rfl⟩
      exact ε_Phi G k
    · intro hw
      obtain ⟨k, g, rfl⟩ := exists_form G w
      have hw : ε G (Phi G k * gen {1} g) = 1 := hw
      rw [map_mul, ε_Phi, ε_gen, one_mul] at hw
      subst hw
      exact ⟨k, by rw [gen_unit, mul_one]⟩
  · rintro ⟨g, k⟩ ⟨g', k'⟩ h
    have h : Phi G k * gen {1} g = Phi G k' * gen {1} g' := h
    have h2 := congrArg (ε G) h
    rw [map_mul, map_mul, ε_Phi, ε_Phi, ε_gen, ε_gen, one_mul, one_mul] at h2
    subst h2
    rw [Phi_inj G (mul_right_cancel h)]
  · intro w
    obtain ⟨k, g, h⟩ := exists_form G w
    exact ⟨(g, k), h⟩
  · have h1 : ∀ x ∈ ({1} : Set G), gen ({1} : Set H) (f x) = 1 := by
      rintro x rfl
      rw [map_one, gen_unit]
    have h2 : ∀ p ∈ wedge G, gen (wedge H) (f p.1, f p.2) = 1 := by
      rintro p (hp | hp)
      · exact gen_one (Or.inl (by simp [hp]))
      · exact gen_one (Or.inr (by simp [hp]))
    refine ⟨lft (fun g => gen {1} (f g)) h1, lft (fun p => gen (wedge H) (f p.1, f p.2)) h2,
      fun g => lft_gen _ _ _, fun g h => lft_gen _ _ _, fun w => ?_, fun w => ?_⟩
    · refine hom_eq (f := f.comp (ε G)) (g := (ε H).comp (lft _ h1)) (fun x => ?_) w
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ε_gen, lft_gen, ε_gen]
    · refine hom_eq (f := (lft _ h1).comp (Phi G)) (g := (Phi H).comp (lft _ h2)) ?_ w
      rintro ⟨g, h⟩
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Phi_gen, map_mul, map_mul, map_inv, lft_gen, lft_gen, lft_gen, lft_gen, Phi_gen, map_mul]
