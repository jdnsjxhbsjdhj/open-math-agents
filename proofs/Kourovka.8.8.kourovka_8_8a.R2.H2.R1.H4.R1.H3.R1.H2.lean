import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H2
open Monoid.Coprod

def TF (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1

def word {W A : Type} [Group W] (letter : A → W) (l : List (A × Bool)) : W :=
  (l.map fun (s, b) => cond b (letter s) (letter s)⁻¹).prod

def area {W G A : Type} [Group W] [Group G] (p : W →* G) (letter : A → W) : Prop :=
  ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
    ∀ l : List (A × Bool), p (word letter l) = 1 →
      ∃ L : List (W × W), L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
        word letter l = (L.map fun (u, r) => u * r * u⁻¹).prod

abbrev W (m : ℕ) {G : Type} [Group G] (H : Subgroup G) :=
  Monoid.Coprod (FreeGroup (Fin m)) H

def baseLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (s : Fin m ⊕ H) : W m H :=
  s.elim (fun i => inl (FreeGroup.of i)) inr
abbrev W₂ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x : G) :=
  Monoid.Coprod (W m H) (Subgroup.zpowers x)

abbrev W₃ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  Monoid.Coprod (W₂ m H x) (Subgroup.zpowers y)

def tripleLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (s : ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y) : W₃ m H x y :=
  s.elim (fun z => inl (z.elim (fun a => inl (baseLetter m H a)) inr)) inr

abbrev Letters (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y

abbrev SignedWord (A : Type) := List (A × Bool)

def presentation {m : ℕ} {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (X : Fin m → G) : W₃ m H x y →* G :=
  lift (lift (lift (FreeGroup.lift X) H.subtype) (Subgroup.zpowers x).subtype)
    (Subgroup.zpowers y).subtype

abbrev Weight {G : Type} [Group G] (C : Subgroup G) :=
  {f : G → ℤ // (∀ g, |f g| ≤ 1) ∧ ∀ g c, c ∈ C → f (g * c) = f g}

theorem weight_small {G : Type} [Group G] {C : Subgroup G} (w : Weight C) (g : G) :
    |w.val g| ≤ 1 := w.property.1 g

theorem weight_invariant {G : Type} [Group G] {C : Subgroup G} (w : Weight C) (g c : G)
    (hc : c ∈ C) : w.val (g * c) = w.val g := w.property.2 g c hc

def signed {G A : Type} [Group G] (f : A → G) (a : A × Bool) : G :=
  cond a.2 (f a.1) (f a.1)⁻¹

def signedExp {A : Type} (e : A → ℤ) (a : A × Bool) : ℤ :=
  cond a.2 (e a.1) (-e a.1)

def charge {G A : Type} [Group G] (f : A → G) (e : A → ℤ)
    (w : G → ℤ) (g : G) (l : List (A × Bool)) : ℤ :=
  List.rec (motive := fun _ => G → ℤ) (fun _ => 0)
    (fun a _ ih h => w h * signedExp e a + ih (h * signed f a)) l g

theorem charge_cons {G A : Type} [Group G] (f : A → G) (e : A → ℤ)
    (w : G → ℤ) (g : G) (a : A × Bool) (l : List (A × Bool)) :
    charge f e w g (a :: l) = w g * signedExp e a + charge f e w (g * signed f a) l := rfl

def BoundedCharge {G A : Type} [Group G] (C : Subgroup G) (f : A → G) (e : A → ℤ) : Prop :=
  ∃ B : ℕ, ∀ v q : List (A × Bool), word f v = word f q →
    ∀ (w : Weight C) (g : G),
      |charge f e w.val g v - charge f e w.val g q| ≤ (B : ℤ) * (v.length + q.length)

-- Keep the bound uniform over the starting vertex and the coset weight.
private def bounded (D : Type) : AddSubgroup (D → ℤ) where
  carrier := {f | ∃ B : ℕ, ∀ d, |f d| ≤ B}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨B, hB⟩ ⟨C, hC⟩
    exact ⟨B + C, fun d => (abs_add_le (f d) (g d)).trans (by push_cast; exact add_le_add (hB d) (hC d))⟩
  neg_mem' := by
    rintro f ⟨B, hB⟩
    exact ⟨B, fun d => by simpa using hB d⟩

private abbrev N {G : Type} [Group G] (C : Subgroup G) :=
  Multiplicative (bounded (Weight C × G))

private def value {G : Type} [Group G] {C : Subgroup G} (u : N C) (w : Weight C) (g : G) : ℤ :=
  u.toAdd.val (w, g)

private def shift {G : Type} [Group G] (C : Subgroup G) (g : G) : MulAut (N C) where
  toFun u := Multiplicative.ofAdd ⟨fun d => value (C := C) u d.1 (d.2 * g), by
    obtain ⟨B, hB⟩ := u.toAdd.property
    exact ⟨B, fun d => hB (d.1, d.2 * g)⟩⟩
  invFun u := Multiplicative.ofAdd ⟨fun d => value (C := C) u d.1 (d.2 * g⁻¹), by
    obtain ⟨B, hB⟩ := u.toAdd.property
    exact ⟨B, fun d => hB (d.1, d.2 * g⁻¹)⟩⟩
  left_inv u := by
    apply Subtype.ext
    funext d
    change value (C := C) u d.1 (d.2 * g⁻¹ * g) = value (C := C) u d.1 d.2
    rw [inv_mul_cancel_right]
  right_inv u := by
    apply Subtype.ext
    funext d
    change value (C := C) u d.1 (d.2 * g * g⁻¹) = value (C := C) u d.1 d.2
    rw [mul_inv_cancel_right]
  map_mul' _ _ := rfl

private def shiftHom {G : Type} [Group G] (C : Subgroup G) : G →* MulAut (N C) where
  toFun := shift C
  map_one' := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    funext d
    change value (C := C) u d.1 (d.2 * 1) = value (C := C) u d.1 d.2
    rw [mul_one]
  map_mul' g h := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    funext d
    change value (C := C) u d.1 (d.2 * (g * h)) = value (C := C) u d.1 (d.2 * g * h)
    rw [mul_assoc]

private abbrev Target {G : Type} [Group G] (C : Subgroup G) := SemidirectProduct (N C) G (shiftHom C)

private theorem value_product {G : Type} [Group G] {C : Subgroup G}
    (u v : Target C) (w : Weight C) (g : G) :
    value (C := C) (u * v).left w g = value (C := C) u.left w g + value (C := C) v.left w (g * u.right) := rfl

private def weighted {G : Type} [Group G] (C : Subgroup G)
    (k : ℤ) : N C :=
  Multiplicative.ofAdd ⟨fun d => d.1.val d.2 * k, ⟨k.natAbs, fun d => by
    rw [abs_mul, Int.natCast_natAbs]
    exact mul_le_of_le_one_left (abs_nonneg _) (weight_small d.1 _)⟩⟩

private def scored {G K : Type} [Group G] [Group K] {C : Subgroup G}
    (q : K →* C) (e : K →* Multiplicative ℤ) : K →* Target C where
  toFun k := ⟨weighted C (e k).toAdd, q k⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      funext d
      change d.1.val d.2 * (e 1).toAdd = 0
      rw [map_one]
      exact mul_zero _
    · simp
  map_mul' a b := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      funext d
      change d.1.val d.2 * (e (a * b)).toAdd =
        d.1.val d.2 * (e a).toAdd + d.1.val (d.2 * (q a : G)) * (e b).toAdd
      rw [weight_invariant d.1 _ _ (q a).property, map_mul]
      exact mul_add _ _ _
    · simp

-- When the relator has trivial image, the conjugator only translates the starting vertex.
private theorem kernel_product {G : Type} [Group G] {C : Subgroup G}
    (u r : Target C) (hr : r.right = 1) (w : Weight C) (g : G) :
    value (C := C) (u * r * u⁻¹).left w g = value (C := C) r.left w (g * u.right) := by
  rw [value_product, value_product, SemidirectProduct.mul_right, hr, mul_one]
  change value (C := C) u.left w g + value (C := C) r.left w (g * u.right) +
    -value (C := C) u.left w ((g * u.right) * u.right⁻¹) = _
  rw [mul_inv_cancel_right]
  omega

private theorem eval_score {W G A : Type} [Group W] [Group G] {C : Subgroup G}
    (p : W →* G) (a : A → W) (f : W →* Target C) (e : A → ℤ)
    (hp : ∀ v, (f v).right = p v)
    (he : ∀ (i : A) (w : Weight C) (g : G), value (C := C) (f (a i)).left w g = w.val g * e i)
    (hc : ∀ i, e i ≠ 0 → p (a i) ∈ C)
    (l : List (A × Bool)) (w : Weight C) (g : G) :
    value (C := C) (f (word a l)).left w g = charge (p ∘ a) e w.val g l := by
  induction l generalizing g with
  | nil => simp [word, charge, value]
  | cons i l ih =>
    have hl : word a (i :: l) = signed a i * word a l := rfl
    have hr : p (signed a i) = signed (p ∘ a) i := by
      rcases i with ⟨i, b⟩
      cases b <;> simp [signed]
    rw [hl, map_mul, value_product, hp, hr, ih]
    congr 1
    rcases i with ⟨i, b⟩
    cases b
    · change value (C := C) (f (a i)⁻¹).left w g = w.val g * (-e i)
      rw [map_inv]
      change -value (C := C) (f (a i)).left w (g * (f (a i)).right⁻¹) = _
      rw [he, hp]
      by_cases hz : e i = 0
      · simp [hz]
      · rw [weight_invariant w _ _ (C.inv_mem (hc i hz))]
        exact (mul_neg _ _).symm
    · exact he i w g

def invWord {A : Type} (w : List (A × Bool)) : List (A × Bool) :=
  w.reverse.map fun a => (a.1, !a.2)

theorem word_append {A G : Type} [Group G] (f : A → G) (u v : List (A × Bool)) :
    word f (u ++ v) = word f u * word f v := by
  simp [word, List.map_append, List.prod_append]

theorem word_inv {A G : Type} [Group G] (f : A → G) (u : List (A × Bool)) :
    word f (invWord u) = (word f u)⁻¹ := by
  induction u with
  | nil => simp [invWord, word]
  | cons a u ih =>
    have h : invWord (a :: u) = invWord u ++ [(a.1, !a.2)] := by simp [invWord]
    rw [h, word_append, ih]
    rcases a with ⟨a, b⟩
    cases b <;> simp [word]

private theorem area_charge {W G A : Type} [Group W] [Group G] {C : Subgroup G}
    (p : W →* G) (a : A → W) (f : W →* Target C) (e : A → ℤ)
    (hp : ∀ v, (f v).right = p v)
    (he : ∀ (i : A) (w : Weight C) (g : G), value (C := C) (f (a i)).left w g = w.val g * e i)
    (hc : ∀ i, e i ≠ 0 → p (a i) ∈ C)
    (ha : area p a) : BoundedCharge C (p ∘ a) e := by
  classical
  obtain ⟨R, K, _, hR, hrel, hfill⟩ := ha
  have hex (r : W) : ∃ B : ℕ, ∀ (w : Weight C) (g : G), |value (C := C) (f r).left w g| ≤ B := by
    obtain ⟨B, hB⟩ := (f r).left.toAdd.property
    exact ⟨B, fun w g => hB (w, g)⟩
  let bound (r : W) := (hex r).choose
  let B := ∑ r ∈ hR.toFinset, bound r
  have hbound (r : W) (hr : r ∈ R) (w : Weight C) (g : G) :
      |value (C := C) (f r).left w g| ≤ (B : ℤ) := by
    apply ((hex r).choose_spec w g).trans
    exact_mod_cast (Finset.single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) (hR.mem_toFinset.mpr hr) :
      bound r ≤ B)
  have hpow (r : W) (hr : r ∈ R ∨ r⁻¹ ∈ R) :
      p r = 1 ∧ ∀ (w : Weight C) (g : G), |value (C := C) (f r).left w g| ≤ (B : ℤ) := by
    rcases hr with hr | hr
    · exact ⟨hrel _ hr, hbound _ hr⟩
    · have hi : p r = 1 := by simpa using hrel _ hr
      have hi' : (f r).right = 1 := (hp _).trans hi
      refine ⟨hi, fun w g => ?_⟩
      have hb := hbound _ hr w g
      rw [map_inv] at hb
      change |(-value (C := C) (f r).left w (g * (f r).right⁻¹))| ≤ _ at hb
      simpa [hi'] using hb
  have hprod (L : List (W × W)) (hmem : ∀ z ∈ L, z.2 ∈ R ∨ z.2⁻¹ ∈ R)
      (w : Weight C) (g : G) :
      |value (C := C) (f ((L.map fun (u, r) => u * r * u⁻¹).prod)).left w g| ≤ (B : ℤ) * L.length := by
    induction L generalizing g with
    | nil => simp [value]
    | cons z L ih =>
      rcases z with ⟨u, r⟩
      obtain ⟨hp', hb⟩ := hpow r (hmem _ (List.mem_cons_self))
      simp only [List.map_cons, List.prod_cons, map_mul, map_inv, List.length_cons]
      rw [value_product, kernel_product _ _ ((hp _).trans hp')]
      refine (abs_add_le _ _).trans ?_
      have hi := ih (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) (g * (f u * f r * (f u)⁻¹).right)
      have hsum := add_le_add (hb w (g * (f u).right)) hi
      convert hsum using 1 <;> push_cast <;> ring
  refine ⟨B * K, fun v q heq w g => ?_⟩
  have hmap (l : List (A × Bool)) : p (word a l) = word (p ∘ a) l := by
    simp only [word, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨i, b⟩ _
    cases b <;> simp
  have hvq : p (word a v) = p (word a q) := by simpa only [hmap] using heq
  let l := v ++ invWord q
  have hl : p (word a l) = 1 := by
    rw [word_append, word_inv, map_mul, map_inv, hvq, mul_inv_cancel]
  obtain ⟨L, hL, hmem, hEq⟩ := hfill l hl
  have hc' :
      value (C := C) (f (word a l)).left w g = charge (p ∘ a) e w.val g v - charge (p ∘ a) e w.val g q := by
    rw [word_append, word_inv, map_mul, map_inv, value_product]
    change value (C := C) (f (word a v)).left w g +
      -value (C := C) (f (word a q)).left w ((g * (f (word a v)).right) * (f (word a q)).right⁻¹) = _
    rw [hp, hp, hvq, mul_inv_cancel_right, eval_score p a f e hp he hc, eval_score p a f e hp he hc]
    rfl
  rw [← hc', hEq]
  have hb := (hprod L hmem w g).trans (mul_le_mul_of_nonneg_left
    (show (L.length : ℤ) ≤ K * l.length by exact_mod_cast hL) (by positivity : 0 ≤ (B : ℤ)))
  simpa [l, invWord, Nat.cast_mul, mul_assoc] using hb

noncomputable def exponents {G : Type} [Group G] (ht : TF G) (x : G) (hx : x ≠ 1) :
    Subgroup.zpowers x ≃* Multiplicative ℤ := by
  have hinj : Function.Injective (fun i : ℤ => x ^ i) := by
    rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hpow⟩
    exact hx (ht x n hn.ne' hpow)
  have hk : Function.Injective ((zpowersHom G x).rangeRestrict) := by
    intro a b h
    show a.toAdd = b.toAdd
    exact hinj (congrArg Subtype.val h)
  let e : Multiplicative ℤ ≃* Subgroup.zpowers x :=
    MulEquiv.ofBijective (zpowersHom G x).rangeRestrict
      ⟨hk, MonoidHom.rangeRestrict_surjective _⟩
  exact e.symm

theorem exponents_zpow {G : Type} [Group G] (ht : TF G) (x : G) (hx : x ≠ 1) (n : ℤ) :
    (exponents ht x hx ⟨x ^ n, Subgroup.zpow_mem_zpowers x n⟩).toAdd = n := by
  change exponents ht x hx _ = Multiplicative.ofAdd n
  apply (exponents ht x hx).symm.injective
  rw [MulEquiv.symm_apply_apply] <;> rfl

def expX {G : Type} [Group G] {m : ℕ} {H : Subgroup G} {x y : G}
    (ex : Subgroup.zpowers x →* Multiplicative ℤ) : Letters m H x y → ℤ
  | .inl (.inr u) => (ex u).toAdd
  | _ => 0

def expY {G : Type} [Group G] {m : ℕ} {H : Subgroup G} {x y : G}
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) : Letters m H x y → ℤ
  | .inr u => (ey u).toAdd
  | _ => 0

def SignedBounds {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) : Prop :=
  BoundedCharge (Subgroup.zpowers x) (presentation H x y X ∘ tripleLetter m H x y) (expX ex) ∧
  BoundedCharge (Subgroup.zpowers y) (presentation H x y X ∘ tripleLetter m H x y) (expY ey)

theorem signedBounds_of_area {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ)
    (ha : area (presentation H x y X) (tripleLetter m H x y)) : SignedBounds H x y X ex ey := by
  let P := presentation H x y X
  let a := tripleLetter m H x y
  let p₀ := lift (FreeGroup.lift X) H.subtype
  let zx := Subgroup.zpowers x
  let zy := Subgroup.zpowers y
  let fx : W₃ m H x y →* Target zx :=
    lift (lift (SemidirectProduct.inr.comp p₀) (scored (MonoidHom.id zx) ex))
      (SemidirectProduct.inr.comp zy.subtype)
  let fy : W₃ m H x y →* Target zy :=
    lift (SemidirectProduct.inr.comp (lift p₀ zx.subtype)) (scored (MonoidHom.id zy) ey)
  have hx : SemidirectProduct.rightHom.comp fx = P := by
    ext i <;> simp [fx, scored, P, p₀, zx, zy, presentation]
  have hy : SemidirectProduct.rightHom.comp fy = P := by
    ext i <;> simp [fy, scored, P, p₀, zx, zy, presentation]
  constructor
  · apply area_charge P a fx (expX ex) (DFunLike.congr_fun hx) _ _ ha
    · intro i w g
      rcases i with (((i | i) | i) | i)
      all_goals simp [a, tripleLetter, baseLetter, fx, scored, p₀, expX, value, weighted]
      all_goals rfl
    · rintro (((i | i) | i) | i) hi
      · exact (hi rfl).elim
      · exact (hi rfl).elim
      · simpa [P, a, presentation, tripleLetter] using i.property
      · exact (hi rfl).elim
  · apply area_charge P a fy (expY ey) (DFunLike.congr_fun hy) _ _ ha
    · intro i w g
      rcases i with (((i | i) | i) | i)
      all_goals simp [a, tripleLetter, baseLetter, fy, scored, p₀, expY, value, weighted]
      all_goals rfl
    · rintro (((i | i) | i) | i) hi
      · exact (hi rfl).elim
      · exact (hi rfl).elim
      · exact (hi rfl).elim
      · simpa [P, a, presentation, tripleLetter] using i.property

section Geometry

open scoped Classical

variable {G A : Type} [Group G]

structure PeripheralData (G A : Type) [Group G] where
  eval : A → G
  tag : A → Option Bool
  subgroup : Bool → Subgroup G
  exponent : Bool → A → ℤ
  zero_of_not_tag : ∀ b a, tag a ≠ some b → exponent b a = 0
  encode : ∀ b (c : G), c ∈ subgroup b → ∃ a : A × Bool, tag a.1 = some b ∧ signed eval a = c

namespace PeripheralData

variable (D : PeripheralData G A)

def tally (b : Bool) (l : SignedWord A) : ℕ :=
  (l.filter fun a => D.tag a.1 == some b).length

def Regular (l : SignedWord A) : Prop :=
  (∀ v : SignedWord A, v <:+: l → ∀ b, v.length ≤ 2 * D.tally b v + 2) ∧
  (∀ (u : SignedWord A) a c b, (a :: u ++ [c]) <:+: l →
    D.tag a.1 = some b → D.tag c.1 = some b → 0 < D.tally (!b) u)

theorem regular_infix {u l : SignedWord A} (h : D.Regular l) (hu : u <:+: l) : D.Regular u :=
  ⟨fun v hv => h.1 v (hv.trans hu), fun v a c b hv => h.2 v a c b (hv.trans hu)⟩

def Large (l : SignedWord A) (M : ℕ) (forward : Bool) : Prop :=
  ∀ a ∈ l, ∀ b, D.tag a.1 = some b →
    (M : ℤ) ≤ (if forward then 1 else -1) * signedExp (D.exponent b) a

private def cls (b : Bool) (g : G) : G ⧸ D.subgroup b := QuotientGroup.mk g

private theorem cls_eq {b : Bool} {g h : G} :
    D.cls b g = D.cls b h ↔ g⁻¹ * h ∈ D.subgroup b :=
  QuotientGroup.eq

private def footprints (b : Bool) : G → SignedWord A → List ((G ⧸ D.subgroup b) × ℤ)
  | _, [] => []
  | g, a :: l =>
    let t := footprints b (g * signed D.eval a) l
    if D.tag a.1 = some b then (D.cls b g, signedExp (D.exponent b) a) :: t else t

private def keys (b : Bool) (g : G) (l : SignedWord A) : List (G ⧸ D.subgroup b) :=
  (D.footprints b g l).map Prod.fst

private theorem footprint_length (b : Bool) (g : G) (l : SignedWord A) :
    (D.footprints b g l).length = D.tally b l := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    by_cases h : D.tag a.1 = some b
    · simpa [footprints, tally, h] using ih (g * signed D.eval a)
    · simpa [footprints, tally, h] using ih (g * signed D.eval a)

private theorem keys_length (b : Bool) (g : G) (l : SignedWord A) :
    (D.keys b g l).length = D.tally b l := by
  simp [keys, footprint_length]

private theorem footprint_mem (b : Bool) (g : G) (l : SignedWord A)
    (z : (G ⧸ D.subgroup b) × ℤ) (hz : z ∈ D.footprints b g l) :
    ∃ a ∈ l, D.tag a.1 = some b ∧ z.2 = signedExp (D.exponent b) a := by
  induction l generalizing g with
  | nil => simp [footprints] at hz
  | cons a l ih =>
    by_cases h : D.tag a.1 = some b
    · simp only [footprints, h, if_true, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, List.mem_cons_self, h, rfl⟩
      · obtain ⟨c, hc, ht, he⟩ := ih (g * signed D.eval a) hz
        exact ⟨c, List.mem_cons_of_mem _ hc, ht, he⟩
    · simp only [footprints, h, if_false] at hz
      obtain ⟨c, hc, ht, he⟩ := ih (g * signed D.eval a) hz
      exact ⟨c, List.mem_cons_of_mem _ hc, ht, he⟩

private theorem key_occurs (b : Bool) (g : G) (l : SignedWord A)
    (k : G ⧸ D.subgroup b) (hk : k ∈ D.keys b g l) :
    ∃ u a v, l = u ++ a :: v ∧ D.tag a.1 = some b ∧
      D.cls b (g * word D.eval u) = k := by
  induction l generalizing g with
  | nil => simp [keys, footprints] at hk
  | cons a l ih =>
    have htail (h : k ∈ D.keys b (g * signed D.eval a) l) :
        ∃ u c v, a :: l = u ++ c :: v ∧ D.tag c.1 = some b ∧
          D.cls b (g * word D.eval u) = k := by
      obtain ⟨u, c, v, rfl, ht, he⟩ := ih _ h
      exact ⟨a :: u, c, v, rfl, ht, by
        change D.cls b (g * (signed D.eval a * word D.eval u)) = k
        simpa only [mul_assoc] using he⟩
    by_cases h : D.tag a.1 = some b
    · simp only [keys, footprints, h, if_true, List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact ⟨[], a, l, rfl, h, by simp [word]⟩
      · exact htail hk
    · apply htail
      simpa only [keys, footprints, h, if_false] using hk

private noncomputable def indicator (b : Bool) (S : Finset (G ⧸ D.subgroup b)) :
    Weight (D.subgroup b) := by
  classical
  refine ⟨fun g => if D.cls b g ∈ S then 1 else 0, ?_, ?_⟩
  · intro g
    by_cases h : D.cls b g ∈ S <;> simp [h]
  · intro g c hc
    have he : D.cls b (g * c) = D.cls b g := (D.cls_eq.mpr (by simpa using hc)).symm
    simp only [he]

private theorem charge_indicator (b : Bool) (S : Finset (G ⧸ D.subgroup b))
    (g : G) (l : SignedWord A) :
    charge D.eval (D.exponent b) (D.indicator b S).val g l =
      (((D.footprints b g l).filter fun a => decide (a.1 ∈ S)).map Prod.snd).sum := by
  classical
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    rw [charge_cons, ih]
    by_cases h : D.tag a.1 = some b
    · by_cases hs : D.cls b g ∈ S <;> simp [footprints, h, hs, indicator]
    · simp [footprints, h, signedExp, D.zero_of_not_tag _ _ h]

private theorem large_sum (m : ℕ) (ε : ℤ) (L : List ℤ)
    (h : ∀ z ∈ L, (m : ℤ) ≤ ε * z) : (m : ℤ) * L.length ≤ ε * L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add (ih fun z hz => h z (List.mem_cons_of_mem _ hz)) (h a List.mem_cons_self)
      |>.trans_eq (add_comm _ _)

-- Count only cosets visited by the first path and missed by its competitor.
private theorem estimate (b : Bool) (B M : ℕ) (forward : Bool)
    (hb : ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (v q : SignedWord A) (g : G) (he : word D.eval v = word D.eval q)
    (hv : D.Large v M forward) (hn : (D.keys b g v).Nodup) :
    ∃ k : ℕ, D.tally b v ≤ k + D.tally b q ∧
      (M : ℤ) * k ≤ (B : ℤ) * (v.length + q.length) := by
  classical
  let V := D.footprints b g v
  let Q := D.footprints b g q
  let S := (V.map Prod.fst).toFinset \ (Q.map Prod.fst).toFinset
  let V' := V.filter fun a => decide (a.1 ∈ S)
  have hkeys : V'.map Prod.fst = (V.map Prod.fst).filter (fun i => decide (i ∈ S)) := by
    dsimp [V']
    simp only [List.filter_map, Function.comp_def]
  have hcard : V'.length = S.card := by
    have hN : (V'.map Prod.fst).Nodup := by
      rw [hkeys]
      exact hn.filter _
    have hset : (V'.map Prod.fst).toFinset = S := by
      rw [hkeys]
      ext i
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (Finset.mem_sdiff.mp hi).1, hi⟩⟩
    rw [← hset, List.toFinset_card_of_nodup hN, List.length_map]
  refine ⟨V'.length, ?_, ?_⟩
  · have hsub : (V.map Prod.fst).toFinset ⊆ S ∪ (Q.map Prod.fst).toFinset := by
      intro i hi
      by_cases hq : i ∈ (Q.map Prod.fst).toFinset
      · exact Finset.mem_union_right _ hq
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hq⟩)
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hn' : (V.map Prod.fst).Nodup := hn
    have hq : (Q.map Prod.fst).toFinset.card ≤ D.tally b q := by
      simpa [Q, D.footprint_length] using (List.toFinset_card_le (l := Q.map Prod.fst))
    calc
      D.tally b v = (V.map Prod.fst).length := by simp [V, D.footprint_length]
      _ = (V.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hn').symm
      _ ≤ S.card + (Q.map Prod.fst).toFinset.card := h
      _ ≤ V'.length + D.tally b q := add_le_add (le_of_eq hcard.symm) hq
  · have hzero : (Q.filter fun a => decide (a.1 ∈ S)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have hm : a.1 ∈ (Q.map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem ha)
      simp only [decide_eq_true_eq]
      exact fun h => (Finset.mem_sdiff.mp h).2 hm
    have h := hb v q he (D.indicator b S) g
    rw [D.charge_indicator, D.charge_indicator] at h
    change |(V'.map Prod.snd).sum - ((Q.filter fun a => decide (a.1 ∈ S)).map Prod.snd).sum| ≤ _ at h
    simp only [hzero, List.map_nil, List.sum_nil, sub_zero] at h
    have hm := large_sum M (if forward then 1 else -1) (V'.map Prod.snd) (by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      obtain ⟨c, hc, ht, he'⟩ := D.footprint_mem b g v a (List.mem_filter.mp ha).1
      rw [he']
      exact hv c hc b ht)
    simp only [List.length_map] at hm
    exact hm.trans ((show (if forward then 1 else -1) * (V'.map Prod.snd).sum ≤
      |(V'.map Prod.snd).sum| by cases forward <;> simp [le_abs_self, neg_le_abs]).trans h)

-- A first repeated coset closes a shorter interval with one peripheral letter.
-- The opposite colour on that interval has distinct cosets by induction.
private theorem nodup_of_regular (B : ℕ)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (v : SignedWord A) (hr : D.Regular v) (forward : Bool) (hl : D.Large v (8 * B + 1) forward) :
    ∀ b g, (D.keys b g v).Nodup := by
  classical
  induction v using (measure List.length).wf.induction with
  | h v ih =>
    obtain _ | ⟨a, l⟩ := v
    · simp [keys, footprints]
    intro b g
    have hl' : D.Large l (8 * B + 1) forward := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    have ht := ih l (show l.length < (a :: l).length by simp) (D.regular_infix hr ⟨[a], [], by simp⟩) hl' b (g * signed D.eval a)
    by_cases htag : D.tag a.1 = some b
    · simp only [keys, footprints, htag, if_true, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ht⟩
      obtain ⟨u, c, rest, rfl, htag', he⟩ := D.key_occurs b _ l _ h
      let w := a :: u
      have hw : word D.eval w ∈ D.subgroup b := by
        have he' := D.cls_eq.mp he.symm
        change g⁻¹ * (g * signed D.eval a * word D.eval u) ∈ D.subgroup b at he'
        simpa only [w, show word D.eval (a :: u) = signed D.eval a * word D.eval u from rfl,
          mul_assoc, inv_mul_cancel_left] using he'
      obtain ⟨c', hc', he'⟩ := D.encode b _ hw
      have hpre : w <:+: (a :: u ++ c :: rest) := ⟨[], c :: rest, rfl⟩
      have hlen : w.length < (a :: u ++ c :: rest).length := by simp [w]
      have hw' : D.Large w (8 * B + 1) forward := fun x hx => hl x (hpre.sublist.subset hx)
      obtain ⟨k, hcnt, hcost⟩ := D.estimate (!b) B (8 * B + 1) forward (hb (!b))
        w [c'] g (by simpa [word, signed] using he'.symm) hw'
        (ih w hlen (D.regular_infix hr hpre) hw' (!b) g)
      have hz : D.tally (!b) [c'] = 0 := by cases b <;> simp [tally, hc']
      rw [hz, add_zero] at hcnt
      have hpos := hr.2 u a c b ⟨[], rest, by simp [List.append_assoc]⟩ htag htag'
      have heOpp : D.tally (!b) w = D.tally (!b) u := by cases b <;> simp [tally, w, htag]
      have hbal := hr.1 w hpre (!b)
      have hbudget : w.length + [c'].length ≤ 5 * k := by
        simp only [List.length_singleton]
        omega
      have hkp : 0 < k := by omega
      have hh := hcost.trans (mul_le_mul_of_nonneg_left
        (show (w.length : ℤ) + [c'].length ≤ 5 * k by exact_mod_cast hbudget) (by positivity : 0 ≤ (B : ℤ)))
      push_cast at hh
      have hk' : (0 : ℤ) < k := by exact_mod_cast hkp
      have hp : 0 ≤ (B : ℤ) * k := by positivity
      nlinarith
    · simpa only [keys, footprints, htag, if_false] using ht

theorem regular_quasigeodesic (B : ℕ)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (v q : SignedWord A) (hr : D.Regular v) (forward : Bool) (hl : D.Large v (8 * B + 1) forward)
    (he : word D.eval v = word D.eval q) : v.length ≤ 3 * (q.length + 2) := by
  by_contra! hn
  obtain ⟨k, hcnt, hcost⟩ := D.estimate false B (8 * B + 1) forward (hb false) v q 1 he hl
    (D.nodup_of_regular B hb v hr forward hl false 1)
  have hq : D.tally false q ≤ q.length := List.length_filter_le _ _
  have hbal := hr.1 v ⟨[], [], by simp⟩ false
  have hbudget : v.length + q.length ≤ 8 * k := by omega
  have hkp : 0 < k := by omega
  have hh := hcost.trans (mul_le_mul_of_nonneg_left
    (show (v.length : ℤ) + q.length ≤ 8 * k by exact_mod_cast hbudget) (by positivity : 0 ≤ (B : ℤ)))
  push_cast at hh
  have hk' : (0 : ℤ) < k := by exact_mod_cast hkp
  nlinarith

end PeripheralData

end Geometry
def cyclicWords {A : Type} (r : SignedWord A) : Set (SignedWord A) :=
  {s | ∃ u v, (u ++ v = r ∨ u ++ v = invWord r) ∧ s = v ++ u}

def RelativeQuasigeodesic {G A : Type} [Group G] (eval : SignedWord A → G)
    (r : SignedWord A) : Prop :=
  ∀ s ∈ cyclicWords r,
    ∀ u v w q, s = u ++ v ++ w → eval v = eval q → v.length ≤ 3 * (q.length + 2)

def CyclicDisjoint {G : Type} [Group G] (x y : G) : Prop :=
  ∀ u ∈ Subgroup.zpowers x, u ∈ Subgroup.zpowers y → u = 1

def TailDistinct {G : Type} [Group G] (x : G) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < n → j < n →
    (x ^ (n + i) = x ^ (n + j) → i = j) ∧ x ^ (n + i) ≠ (x ^ (n + j))⁻¹

def CleanTail {G : Type} [Group G] (x y : G) (F : Set G) (n : ℕ) : Prop :=
  (∀ j < n, x ^ (n + j) ∉ F ∧ y ^ (n + j) ∉ F) ∧
    0 < n ∧ TailDistinct x n ∧ TailDistinct y n


def tailRelator {G : Type} [Group G] {m : ℕ}
    (H : Subgroup G) (x y : G) (j : Fin m) (n : ℕ) : SignedWord (Letters m H x y) :=
  (Sum.inl (Sum.inl (Sum.inl j)), true) ::
    ((List.range n).flatMap fun i =>
      [(Sum.inl (Sum.inr ⟨x ^ (n + i),
        (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) _⟩), true),
       (Sum.inr ⟨y ^ (n + i),
        (Subgroup.zpowers y).pow_mem (Subgroup.mem_zpowers y) _⟩, true)])

section Tail

open PeripheralData

variable {G : Type} [Group G] {m : ℕ} (H : Subgroup G) (x y : G) (X : Fin m → G)

def tagOf : Letters m H x y → Option Bool
  | .inl (.inl _) => none
  | .inl (.inr _) => some false
  | .inr _ => some true

def dataOf (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) : PeripheralData G (Letters m H x y) where
  eval := presentation H x y X ∘ tripleLetter m H x y
  tag := tagOf H x y
  subgroup b := cond b (Subgroup.zpowers y) (Subgroup.zpowers x)
  exponent b := cond b (expY ey) (expX ex)
  zero_of_not_tag := by
    rintro b (((i | i) | i) | i) h
    all_goals cases b <;> first | rfl | exact (h rfl).elim
  encode := by
    rintro (_ | _) c hc
    · exact ⟨(.inl (.inr ⟨c, hc⟩), true), rfl, by
        simp [signed, presentation, tripleLetter]⟩
    · exact ⟨(.inr ⟨c, hc⟩, true), rfl, by
        simp [signed, presentation, tripleLetter]⟩

private def colours (l : SignedWord (Letters m H x y)) : List Bool :=
  l.filterMap fun a => tagOf H x y a.1

private theorem colours_append (u v : SignedWord (Letters m H x y)) :
    colours H x y (u ++ v) = colours H x y u ++ colours H x y v :=
  List.filterMap_append

private theorem colours_inv (u : SignedWord (Letters m H x y)) :
    colours H x y (invWord u) = (colours H x y u).reverse := by
  simp [colours, invWord, List.filterMap_map, List.filterMap_reverse, Function.comp_def]

private theorem colours_tally (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) (l : SignedWord (Letters m H x y)) (b : Bool) :
    ((colours H x y l).filter (· == b)).length = (dataOf H x y X ex ey).tally b l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ht : tagOf H x y a.1 with
    | none => simpa [colours, tally, dataOf, ht] using ih
    | some c =>
      by_cases hc : c = b
      · subst c
        simp [colours, tally, dataOf, ht, colours, tally] at ih ⊢
        exact ih
      · simp [colours, tally, dataOf, ht, hc] at ih ⊢
        exact ih

private theorem colours_infix {v l : SignedWord (Letters m H x y)} (hv : v <:+: l) :
    colours H x y v <:+: colours H x y l := by
  obtain ⟨u, w, rfl⟩ := hv
  exact ⟨colours H x y u, colours H x y w, by simp [colours_append]⟩

private theorem colours_len (v : SignedWord (Letters m H x y)) :
    (colours H x y v).length ≤ v.length := List.length_filterMap_le _ _

private theorem chain_subword {u v : List Bool} (h : v.IsChain (· ≠ ·))
    (hu : u <:+: v) : u.IsChain (· ≠ ·) := by
  obtain ⟨p, q, rfl⟩ := hu
  exact h.left_of_append.right_of_append

private theorem chain_length (l : List Bool) (h : l.IsChain (· ≠ ·)) (b : Bool) :
    l.length ≤ 2 * (l.filter (· == b)).length + 1 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    obtain _ | ⟨a, _ | ⟨c, l⟩⟩ := l
    · simp
    · simp
    have hac := h.rel
    have hh := ih l (show l.length < (a :: c :: l).length by simp) h.tail.tail
    cases a <;> cases c <;> cases b <;> simp_all <;> omega

private theorem regular_of_colours (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) (l : SignedWord (Letters m H x y))
    (hc : (colours H x y l).IsChain (· ≠ ·)) (hcount : l.length ≤ (colours H x y l).length + 1) :
    (dataOf H x y X ex ey).Regular l := by
  constructor
  · intro v hv b
    have hchain := chain_length _ (chain_subword hc (colours_infix H x y hv)) b
    rw [colours_tally H x y X ex ey] at hchain
    obtain ⟨u, w, rfl⟩ := hv
    simp only [colours_append, List.length_append] at hcount
    have hu := colours_len H x y u
    have hw := colours_len H x y w
    omega
  · intro u a c b hu ha hct
    have hh := chain_subword hc (colours_infix H x y hu)
    change tagOf H x y a.1 = some b at ha
    change tagOf H x y c.1 = some b at hct
    rw [← colours_tally]
    change (colours H x y (a :: (u ++ [c]))).IsChain (· ≠ ·) at hh
    have hc' : colours H x y (a :: (u ++ [c])) = b :: (colours H x y u ++ [b]) := by
      simp [colours, ha, hct, List.filterMap_append]
    rw [hc'] at hh
    cases h : colours H x y u with
    | nil => simp [h] at hh
    | cons p P =>
      rw [h] at hh
      have hp : b ≠ p := hh.rel
      cases b <;> cases p <;> simp_all

private def pairColours (b : Bool) (l : List ℕ) : List Bool :=
  l.flatMap fun _ => [b, !b]

private theorem pair_chain' (b : Bool) (l : List ℕ) :
    (pairColours b l).IsChain (· ≠ ·) := by
  induction l with
  | nil => simp [pairColours]
  | cons i l ih =>
    cases l <;> cases b <;> simp_all [pairColours, List.isChain_cons_cons]

private theorem pair_reverse (b : Bool) (l : List ℕ) :
    (pairColours b l).reverse = pairColours (!b) l.reverse := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp [pairColours, List.reverse_cons, List.flatMap_append] at ih ⊢
    simp [ih]

private theorem tail_colours (j : Fin m) (n : ℕ) :
    colours H x y (tailRelator H x y j n) = pairColours false (List.range n) := by
  change (_ :: _).filterMap _ = _
  simp only [List.filterMap_cons, tagOf, List.filterMap_flatMap]
  congr 1

private theorem tail_lengths (j : Fin m) (n : ℕ) :
    (tailRelator H x y j n).length = (colours H x y (tailRelator H x y j n)).length + 1 := by
  rw [tail_colours]
  simp [tailRelator, pairColours, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

-- Every rotation lies inside two copies of the original signed word.
-- Deleting the ordinary letter leaves complete alternating pairs.
private theorem rotated_regular (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) (j : Fin m) (n : ℕ)
    (s : SignedWord (Letters m H x y)) (hs : s ∈ cyclicWords (tailRelator H x y j n)) :
    (dataOf H x y X ex ey).Regular s := by
  obtain ⟨u, v, hbase, rfl⟩ := hs
  have hlen : (u ++ v).length = (colours H x y (u ++ v)).length + 1 := by
    rcases hbase with h | h
    · rw [h, tail_lengths]
    · rw [h, colours_inv]
      simpa [invWord] using tail_lengths H x y j n
  have hd : (colours H x y ((u ++ v) ++ (u ++ v))).IsChain (· ≠ ·) := by
    rw [colours_append]
    rcases hbase with h | h
    · rw [h, tail_colours]
      simp only [pairColours, ← List.flatMap_append]
      exact pair_chain' _ _
    · rw [h, colours_inv, tail_colours, pair_reverse]
      simp only [pairColours, ← List.flatMap_append]
      exact pair_chain' _ _
  apply regular_of_colours H x y X ex ey
  · exact chain_subword hd (colours_infix H x y ⟨u, v, by simp [List.append_assoc]⟩)
  · simp only [colours_append, List.length_append] at hlen ⊢
    omega

private theorem tail_large (ht : TF G) (hx : x ≠ 1) (hy : y ≠ 1)
    (j : Fin m) (n M : ℕ) (hn : M ≤ n) :
    (dataOf H x y X (exponents ht x hx).toMonoidHom (exponents ht y hy).toMonoidHom).Large
      (tailRelator H x y j n) M true := by
  intro a ha b htag
  simp only [tailRelator, List.mem_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | ⟨i, _, rfl | rfl⟩
  · cases b <;> simp [dataOf, tagOf] at htag
  · cases b
    · change (M : ℤ) ≤ 1 * ((exponents ht x hx) ⟨x ^ (n + i), _⟩).toAdd
      have he := exponents_zpow ht x hx ((n + i : ℕ) : ℤ)
      simp only [zpow_natCast] at he
      rw [he, one_mul]
      omega
    · simp [dataOf, tagOf] at htag
  · cases b
    · simp [dataOf, tagOf] at htag
    · change (M : ℤ) ≤ 1 * ((exponents ht y hy) ⟨y ^ (n + i), _⟩).toAdd
      have he := exponents_zpow ht y hy ((n + i : ℕ) : ℤ)
      simp only [zpow_natCast] at he
      rw [he, one_mul]
      omega

private theorem large_inv (D : PeripheralData G (Letters m H x y))
    (l : SignedWord (Letters m H x y)) (M : ℕ) (hl : D.Large l M true) :
    D.Large (invWord l) M false := by
  intro a ha b ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  have hh := hl c (List.mem_reverse.mp hc) b ht
  rcases c with ⟨c, sign⟩
  cases sign <;> simpa [signedExp] using hh

theorem tail_quasigeodesic (ht : TF G) (hx : x ≠ 1) (hy : y ≠ 1)
    (j : Fin m)
    (hb : SignedBounds H x y X (exponents ht x hx).toMonoidHom (exponents ht y hy).toMonoidHom) :
    ∃ (F : Set G), F.Finite ∧ ∀ n, CleanTail x y F n →
      RelativeQuasigeodesic (fun w => presentation H x y X (word (tripleLetter m H x y) w))
        (tailRelator H x y j n) := by
  let D := dataOf H x y X (exponents ht x hx).toMonoidHom (exponents ht y hy).toMonoidHom
  obtain ⟨⟨Bx, hBx⟩, ⟨By, hBy⟩⟩ := hb
  let B := max Bx By
  let M := 8 * B + 1
  let F : Set G := (fun i : ℕ => x ^ i) '' ↑(Finset.range M)
  refine ⟨F, (Finset.range M).finite_toSet.image _, fun n hn s hs u v w q he heq => ?_⟩
  have hM : M ≤ n := by
    by_contra! hh
    apply (hn.1 0 hn.2.1).1
    exact ⟨n, Finset.mem_range.mpr hh, by simp⟩
  have hb b : ∀ v q : SignedWord (Letters m H x y), word D.eval v = word D.eval q →
      ∀ (z : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) z.val g v - charge D.eval (D.exponent b) z.val g q| ≤
          (B : ℤ) * (v.length + q.length) := by
    intro v q heq z g
    cases b
    · exact (hBx v q heq z g).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_left Bx By) (by positivity))
    · exact (hBy v q heq z g).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right Bx By) (by positivity))
  have hv : v <:+: s := ⟨u, w, he.symm⟩
  have hregular := D.regular_infix (rotated_regular H x y X _ _ j n s hs) hv
  have hl := tail_large H x y X ht hx hy j n M hM
  have heval (l : SignedWord (Letters m H x y)) :
      word D.eval l = presentation H x y X (word (tripleLetter m H x y) l) := by
    simp only [word, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨a, b⟩ _
    cases b <;> simp [D, dataOf]
  have hcompare : word D.eval v = word D.eval q := by simpa only [heval] using heq
  obtain ⟨p, z, hr | hr, rfl⟩ := hs
  · apply D.regular_quasigeodesic B hb v q hregular true _ hcompare
    intro a ha b htag
    apply hl a _ b htag
    rw [← hr, List.mem_append, or_comm, ← List.mem_append]
    exact hv.sublist.subset ha
  · apply D.regular_quasigeodesic B hb v q hregular false _ hcompare
    intro a ha b htag
    apply large_inv H x y D _ M hl a _ b htag
    rw [← hr, List.mem_append, or_comm, ← List.mem_append]
    exact hv.sublist.subset ha

end Tail

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H2

open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro G instG H x y m X j ht hx hy hd ha
  exact tail_quasigeodesic H x y X ht hx hy j
    (signedBounds_of_area H x y X _ _ ha)
