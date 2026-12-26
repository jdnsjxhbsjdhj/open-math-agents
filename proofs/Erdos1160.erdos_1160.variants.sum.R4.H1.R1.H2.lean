import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R4_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Proof of Erdos1160.erdos_1160.variants.sum.R4.H1.R1.H2:
eventually in m, every prime, prime-square, or semiprime order 
 satisfies
2 ^ m * g n ≤ g (2 ^ m).

Combines g p ≤ 1, g (p ^ 2) ≤ 2, and g (p * q) ≤ 2 (all primes p < q) with
Higman's lower bound 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2), which gives
2 * 2 ^ m ≤ g (2 ^ m) for all m ≥ 12.

Credits:
- g_prime_le_one, g_prime_sq_le_two, and g_semiprime_le_two: adapted from
  
eductions/Erdos1160.erdos_1160.R1.H1.R1.lean and
  
eductions/Erdos1160.erdos_1160.R1.H1.R1.H3.R1.lean (@wojcik-kacper).
- Higman lower bound higman_lower: adapted from
  proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean (@jakearlen879).
-/

open CategoryTheory Filter Finset Erdos1160
open scoped BigOperators commutatorElement

namespace Erdos1160.R4H1H2

lemma nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) :
    Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

lemma finiteGrp_iso_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) :
    Nonempty (X ≅ Y) :=
  ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := X.toGrp) (Y := Y.toGrp) e)⟩

lemma card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv f)
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

lemma card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ g n * Nat.card C := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let : Finite S := (classes_finite n).to_subtype
  let cls (a : A) : S := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let representative (c : Set.range cls) : A := c.property.choose
  let mark (c : Set.range cls) (a : A) (h : cls a = c.val) : C :=
    code a (representative c) (((inducedFunctor FiniteGrp.toGrp).mapIso
      (Classical.choice (Quotient.exact (congrArg Subtype.val
        (h.trans c.property.choose_spec.symm))))).groupIsoToMulEquiv)
  let encode (a : A) : S × C := (cls a, mark ⟨cls a, a, rfl⟩ a rfl)
  have injective : Function.Injective encode := by
    intro a b h
    have hc : cls a = cls b := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    change mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls b, b, rfl⟩ b rfl at hm
    have hr : (⟨cls a, a, rfl⟩ : Set.range cls) = ⟨cls b, b, rfl⟩ := Subtype.ext hc
    have hm' : mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls a, a, rfl⟩ b hc.symm := by
      have step (c : Set.range cls) (he : (⟨cls a, a, rfl⟩ : Set.range cls) = c)
          (hb : cls b = c.val) : mark ⟨cls a, a, rfl⟩ b hc.symm = mark c b hb := by
        subst c; rfl
      exact hm.trans (step _ hr rfl).symm
    exact sep _ _ _ _ _ hm'
  change Nat.card A ≤ S.ncard * Nat.card C
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective encode injective

lemma triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

set_option maxHeartbeats 800000 in
lemma sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤ g (2 ^ (d + s)) * 2 ^ (d * d) := by
  let Slot := (Σ i : Fin d, Fin i.val) ⊕ Fin (d - s)
  let Param := Slot → (Fin s → ZMod 2)
  let basis {k : ℕ} (i : Fin k) : Fin k → ZMod 2 := Pi.single i 1
  let entry (t : Param) (i j : Fin d) : Fin s → ZMod 2 :=
    if h : j < i then t (.inl ⟨i, ⟨j.val, h⟩⟩)
    else if i = j then
      if hl : i.val < s then basis ⟨i.val, hl⟩
      else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
    else 0
  let form (t : Param) (a b : Fin d → ZMod 2) : Fin s → ZMod 2 :=
    fun k => ∑ i, ∑ j, a i * b j * entry t i j k
  have form_zero_left (t : Param) (b : Fin d → ZMod 2) : form t 0 b = 0 := by
    funext k; simp [form]
  have form_zero_right (t : Param) (a : Fin d → ZMod 2) : form t a 0 = 0 := by
    funext k; simp [form]
  have form_add_left (t : Param) (a₁ a₂ b : Fin d → ZMod 2) :
      form t (a₁ + a₂) b = form t a₁ b + form t a₂ b := by
    funext k; simp [form, add_mul, Finset.sum_add_distrib]
  have form_add_right (t : Param) (a b₁ b₂ : Fin d → ZMod 2) :
      form t a (b₁ + b₂) = form t a b₁ + form t a b₂ := by
    funext k; simp [form, mul_add, add_mul, Finset.sum_add_distrib]
  have form_neg_left (t : Param) (a b : Fin d → ZMod 2) : form t (-a) b = -form t a b := by
    funext k; simp [form]
  have form_neg_right (t : Param) (a b : Fin d → ZMod 2) : form t a (-b) = -form t a b := by
    funext k; simp [form]
  have double_zero {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 := by
    funext j; exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)
  let Carrier := PProd (Fin d → ZMod 2) (Fin s → ZMod 2)
  have pprod_ext {x y : Carrier} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
    cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
  let equivProd : Carrier ≃ (Fin d → ZMod 2) × (Fin s → ZMod 2) :=
    { toFun := fun x => (x.1, x.2)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let hfin : Finite Carrier := Finite.of_equiv _ equivProd.symm
  let grp (t : Param) : Group Carrier :=
    letI : Mul Carrier := ⟨fun x y => ⟨x.1 + y.1, x.2 + y.2 + form t x.1 y.1⟩⟩
    letI : One Carrier := ⟨⟨0, 0⟩⟩
    letI : Inv Carrier := ⟨fun x => ⟨-x.1, -x.2 + form t x.1 x.1⟩⟩
    { mul_assoc := fun x y z => pprod_ext
        (by change (x.1 + y.1) + z.1 = x.1 + (y.1 + z.1); abel)
        (by change (x.2 + y.2 + form t x.1 y.1) + z.2 + form t (x.1 + y.1) z.1 =
              x.2 + (y.2 + z.2 + form t y.1 z.1) + form t x.1 (y.1 + z.1)
            rw [form_add_left, form_add_right]; abel)
      one_mul := fun x => pprod_ext
        (by change 0 + x.1 = x.1; simp)
        (by change 0 + x.2 + form t 0 x.1 = x.2; simp [form_zero_left])
      mul_one := fun x => pprod_ext
        (by change x.1 + 0 = x.1; simp)
        (by change x.2 + 0 + form t x.1 0 = x.2; simp [form_zero_right])
      inv_mul_cancel := fun x => pprod_ext
        (by change -x.1 + x.1 = 0; abel)
        (by change (-x.2 + form t x.1 x.1) + x.2 + form t (-x.1) x.1 = 0
            rw [form_neg_left]; abel) }
  let bundled (t : Param) : FiniteGrp.{0} :=
    @FiniteGrp.of Carrier (grp t) hfin
  have hord (t : Param) : Nat.card (bundled t) = 2 ^ (d + s) := by
    change Nat.card Carrier = 2 ^ (d + s)
    rw [Nat.card_congr equivProd]
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
  have eval_basis (t : Param) (i j : Fin d) : form t (basis i) (basis j) = entry t i j := by
    funext k
    change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
    simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']
  have entry_fixed (t : Param) (i : Fin s) :
      entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
    simp [entry, i.isLt]
  have entry_upper (t : Param) {i j : Fin d} (h : i < j) : entry t i j = 0 := by
    simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]
  have entry_inj {t u : Param} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
    funext k
    rcases k with ⟨i, j⟩ | k
    · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
      have hj : j' < i := j.isLt
      simpa [entry, hj, j'] using h i j'
    · have hk : s + k.val < d := by have := k.isLt; omega
      let i : Fin d := ⟨s + k.val, hk⟩
      have hi : ¬ i.val < s := by simp [i]
      simpa [entry, hi, i] using h i i
  have comm_eq (t : Param) (x y : bundled t) :
      (⁅x, y⁆ : bundled t) = (⟨0, form t x.1 y.1 - form t y.1 x.1⟩ : Carrier) := by
    rw [commutatorElement_def]
    apply pprod_ext
    · change ((x.1 + y.1) + -x.1) + -y.1 = 0; abel
    · change (((x.2 + y.2 + form t x.1 y.1) + (-x.2 + form t x.1 x.1) + form t (x.1 + y.1) (-x.1))
        + (-y.2 + form t y.1 y.1) + form t ((x.1 + y.1) + -x.1) (-y.1)) =
        form t x.1 y.1 - form t y.1 x.1
      rw [form_add_left, form_neg_right, form_neg_right,
          show (x.1 + y.1) + -x.1 = y.1 by abel, form_neg_right]
      abel
  have sq_eq_of_base (t : Param) {a b : bundled t} (hab : a.1 = b.1) : a * a = b * b := by
    apply pprod_ext
    · change a.1 + a.1 = b.1 + b.1; rw [hab]
    · change a.2 + a.2 + form t a.1 a.1 = b.2 + b.2 + form t b.1 b.1
      rw [double_zero, double_zero, zero_add, zero_add, hab]
  let gen (t : Param) (i : Fin d) : bundled t := ⟨basis i, 0⟩
  let Z (t : Param) (z : Fin s → ZMod 2) : bundled t := ⟨0, z⟩
  have gen_sq (t : Param) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
    apply pprod_ext
    · exact double_zero (basis i)
    · change 0 + 0 + form t (basis i) (basis i) = entry t i i
      rw [zero_add, zero_add, eval_basis]
  have gen_comm (t : Param) (i j : Fin d) (h : j < i) :
      ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
    rw [comm_eq]
    apply pprod_ext
    · rfl
    · change form t (basis i) (basis j) - form t (basis j) (basis i) = entry t i j
      rw [eval_basis, eval_basis, entry_upper t h, sub_zero]
  have Z_add (t : Param) (u v : Fin s → ZMod 2) : Z t (u + v) = Z t u * Z t v := by
    apply pprod_ext
    · change 0 = (0 : Fin d → ZMod 2) + 0; simp
    · change u + v = u + v + form t 0 0; rw [form_zero_left, add_zero]
  let code (a r : Param) (e : bundled a ≃* bundled r) (i : Fin d) : Fin d → ZMod 2 :=
    (e (gen a i)).1
  have sep (a b r : Param) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b := by
    have hb : ∀ i : Fin d, (e (gen a i)).1 = (f (gen b i)).1 := congrFun h
    have hsquare (i : Fin d) : e (Z a (entry a i i)) = f (Z b (entry b i i)) := by
      rw [← gen_sq, ← gen_sq, map_mul, map_mul]
      exact sq_eq_of_base r (hb i)
    have hfix (i : Fin s) : e (Z a (basis i)) = f (Z b (basis i)) := by
      simpa only [entry_fixed a i, entry_fixed b i] using hsquare (Fin.castLE hs i)
    have hagree (w : Fin s → ZMod 2) : e (Z a w) = f (Z b w) := by
      have hz : e (Z a 0) = f (Z b 0) := e.map_one.trans f.map_one.symm
      induction w using Pi.single_induction with
      | zero => exact hz
      | add u v hu hv =>
        calc e (Z a (u + v)) = e (Z a u * Z a v) := congrArg e (Z_add a u v)
          _ = e (Z a u) * e (Z a v) := map_mul e _ _
          _ = f (Z b u) * f (Z b v) := by rw [hu, hv]
          _ = f (Z b u * Z b v) := (map_mul f _ _).symm
          _ = f (Z b (u + v)) := congrArg f (Z_add b u v).symm
      | single i x =>
        have bit : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
        rcases bit x with rfl | rfl
        · simpa only [Pi.single_zero] using hz
        · exact hfix i
    have recover {v w : Fin s → ZMod 2} (hv : e (Z a v) = f (Z b w)) : v = w :=
      congrArg PProd.snd (f.injective ((hagree v).symm.trans hv))
    apply entry_inj
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [entry_upper a hij, entry_upper b hij]
    · exact recover (hsquare i)
    · apply recover
      rw [← gen_comm a i j hji, ← gen_comm b i j hji, map_commutatorElement, map_commutatorElement,
          comm_eq, comm_eq, hb i, hb j]
  have hcount := card_le_of_relative_codes bundled hord code sep
  have hparam : Nat.card Param = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
    change Nat.card (Slot → Fin s → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
    dsimp only [Slot]
    rw [Nat.card_sum, triangular_card, Nat.card_fin]
    congr 2; omega
  rw [hparam] at hcount
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at hcount
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using hcount

lemma higman_converted (m d s : ℕ) (hs : s ≤ d) (horder : d + s = m)
    (hexp : 2 * m ^ 3 + (d * d) * 27 ≤ (s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :
    2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ ((d * d) * 27)) _ (Nat.pow_pos (by decide))
  calc
    2 ^ (2 * m ^ 3) * 2 ^ ((d * d) * 27) = 2 ^ (2 * m ^ 3 + (d * d) * 27) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (g (2 ^ m) ^ 27 * 2 ^ ((d * d) * 27)) * 2 ^ (12 * m ^ 2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

lemma higman_lower :
    ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  intro m hm
  let k := m / 3 - 1
  have cases_m : m = 3 * (k + 1) ∨ m = 3 * (k + 1) + 1 ∨ m = 3 * (k + 1) + 2 := by
    dsimp [k]; omega
  have teven (u : ℕ) : (2 * u) * (2 * u - 1) / 2 = u * (2 * u - 1) := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have todd (u : ℕ) : (2 * u + 1) * (2 * u + 1 - 1) / 2 = (2 * u + 1) * u := by
    rw [show 2 * u + 1 - 1 = 2 * u by omega,
        show (2 * u + 1) * (2 * u) = (2 * u + 1) * u * 2 by ring,
        Nat.mul_div_cancel _ (by decide)]
  have even_pred : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rcases cases_m with h | h | h
  · apply higman_converted m (2 * (k + 1)) (k + 1) (by omega) (by omega)
    rw [h, teven, even_pred,
        show (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 1) =
          (k + 1) * (2 * k + 1) + (k + 1) by omega]
    exact le_of_eq (by ring)
  · apply higman_converted m (2 * (k + 1)) (k + 2) (by omega) (by omega)
    rw [h, teven, even_pred,
        show (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 2) =
          (k + 1) * (2 * k + 1) + k by omega]
    exact Nat.le.intro (k := 27 * k + 10) (by ring)
  · apply higman_converted m (2 * (k + 1) + 1) (k + 2) (by omega) (by omega)
    rw [h, todd,
        show (2 * (k + 1) + 1) * (k + 1) + (2 * (k + 1) + 1) - (k + 2) =
          (2 * (k + 1) + 1) * (k + 1) + (k + 1) by omega]
    exact Nat.le.intro (k := 18 * k + 23) (by ring)


lemma g_prime_le_one {p : ℕ} (hp : p.Prime) : Erdos1160.g p ≤ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let M : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod p))
  let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M
  have hM : Nat.card M = p := by
    change Nat.card (Multiplicative (ZMod p)) = p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p} ⊆ {c₀} := by
    rintro _ ⟨G, hG, rfl⟩
    rw [Set.mem_singleton_iff]
    apply Quotient.sound
    exact finiteGrp_iso_of_mulEquiv (mulEquivOfPrimeCardEq hG hM)
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)

lemma g_prime_sq_le_two {p : ℕ} (hp : p.Prime) : Erdos1160.g (p ^ 2) ≤ 2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let M₁ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod (p ^ 2)))
  let M₂ : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod p) × Multiplicative (ZMod p))
  let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₁
  let c₂ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M₂
  have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = p ^ 2} ⊆ {c₁, c₂} := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hcyc : IsCyclic G
    · left
      apply Quotient.sound
      have e : Multiplicative (ZMod (p ^ 2)) ≃* G := hG ▸ zmodCyclicMulEquiv hcyc
      exact finiteGrp_iso_of_mulEquiv e.symm
    · right
      rw [Set.mem_singleton_iff]
      apply Quotient.sound
      letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hG
      have hexp : Monoid.exponent G = p := (not_isCyclic_iff_exponent_eq_prime hp hG).mp hcyc
      have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [hG]; exact one_lt_pow₀ hp.one_lt two_ne_zero)
      obtain ⟨a, ha1⟩ := exists_ne (1 : G)
      have hord_of_ne : ∀ x : G, x ≠ 1 → orderOf x = p := fun x hx => by
        have hdvd : orderOf x ∣ p := hexp ▸ Monoid.order_dvd_exponent x
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact False.elim (hx (orderOf_eq_one_iff.mp h1))
        · exact hp'
      have ha_ord : orderOf a = p := hord_of_ne a ha1
      have hcardA : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha_ord]
      have hAne_top : Subgroup.zpowers a ≠ ⊤ := by
        intro htop
        have hc : Nat.card (Subgroup.zpowers a) = p ^ 2 := by rw [htop, Subgroup.card_top, hG]
        have hp2 : p = p ^ 2 := hcardA.symm.trans hc
        have hp_gt : 1 < p := hp.one_lt
        nlinarith
      obtain ⟨b, hbA⟩ : ∃ b : G, b ∉ Subgroup.zpowers a := by
        by_contra! hall
        exact hAne_top (by ext x; simp [hall x])
      have hb1 : b ≠ 1 := fun h => hbA (h ▸ Subgroup.one_mem _)
      have hb_ord : orderOf b = p := hord_of_ne b hb1
      have hcardB : Nat.card (Subgroup.zpowers b) = p := by rw [Nat.card_zpowers, hb_ord]
      have hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
        have hdvd : Nat.card ↥(Subgroup.zpowers a ⊓ Subgroup.zpowers b) ∣ p := by
          rw [← hcardB]
          exact Subgroup.card_dvd_of_le inf_le_right
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · have heqB : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers b :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hcardB])
          have hle : Subgroup.zpowers b ≤ Subgroup.zpowers a := heqB ▸ inf_le_left
          exact False.elim (hbA (hle (Subgroup.mem_zpowers b)))
      have eA : Multiplicative (ZMod p) ≃* Subgroup.zpowers a :=
        hcardA ▸ zmodCyclicMulEquiv inferInstance
      have eB : Multiplicative (ZMod p) ≃* Subgroup.zpowers b :=
        hcardB ▸ zmodCyclicMulEquiv inferInstance
      let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G :=
        ((Subgroup.zpowers a).subtype.comp eA.toMonoidHom).coprod
          ((Subgroup.zpowers b).subtype.comp eB.toMonoidHom)
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change (eA u : G) * (eB v : G) = 1 at huv
        have heq_inv : (eA u : G) = ((eB v : G))⁻¹ := eq_inv_of_mul_eq_one_left huv
        have hmem : (eA u : G) ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b :=
          ⟨(eA u).2, heq_inv ▸ Subgroup.inv_mem _ (eB v).2⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        have hu1 : u = 1 := eA.injective (by ext; simpa using hmem)
        subst hu1
        simp only [map_one, Subgroup.coe_one, one_mul] at huv
        have hv1 : v = 1 := eB.injective (by ext; simpa using huv)
        subst hv1
        rfl
      have hbij : Function.Bijective φ := by
        letI : Fintype (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := Fintype.ofFinite _
        letI : Fintype G := Fintype.ofFinite G
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
          Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, sq]
      exact finiteGrp_iso_of_mulEquiv (MulEquiv.ofBijective φ hbij).symm
  exact (Set.ncard_le_ncard hsub (Set.toFinite {c₁, c₂})).trans
    ((Set.ncard_insert_le c₁ {c₂}).trans (by simp))


lemma pow_eq_pow_mod_orderOf {G : Type*} [Group G] (g : G) (b : ℕ) :
    g ^ b = g ^ (b % orderOf g) := by
  have hdiv := (Nat.div_add_mod b (orderOf g)).symm
  calc g ^ b
      = g ^ (orderOf g * (b / orderOf g) + b % orderOf g) := by rw [← hdiv]
    _ = (g ^ orderOf g) ^ (b / orderOf g) * g ^ (b % orderOf g) := by rw [pow_add, pow_mul]
    _ = g ^ (b % orderOf g) := by rw [pow_orderOf_eq_one, one_pow, one_mul]

lemma pow_mul_pow_rel {G : Type*} [Group G] {x y : G} {r : ℕ} (hxy : x * y = y ^ r * x) :
    ∀ a c : ℕ, x ^ a * y ^ c = y ^ (r ^ a * c) * x ^ a := by
  have hstep : ∀ c : ℕ, x * y ^ c = y ^ (r * c) * x := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      have he : r * c + r = r * (c + 1) := by ring
      calc x * y ^ (c + 1)
          = (x * y ^ c) * y := by rw [pow_succ, ← mul_assoc]
        _ = y ^ (r * c) * (x * y) := by rw [ih, mul_assoc]
        _ = y ^ (r * c) * (y ^ r * x) := by rw [hxy]
        _ = y ^ (r * c + r) * x := by rw [← mul_assoc, ← pow_add]
        _ = y ^ (r * (c + 1)) * x := by rw [he]
  intro a
  induction a with
  | zero => intro c; simp
  | succ a ih =>
    intro c
    have he : r ^ a * (r * c) = r ^ (a + 1) * c := by ring
    calc x ^ (a + 1) * y ^ c
        = (x ^ a * x) * y ^ c := by rw [pow_succ]
      _ = x ^ a * (x * y ^ c) := by rw [mul_assoc]
      _ = (x ^ a * y ^ (r * c)) * x := by rw [hstep, ← mul_assoc]
      _ = y ^ (r ^ a * (r * c)) * (x ^ a * x) := by rw [ih (r * c), mul_assoc]
      _ = y ^ (r ^ (a + 1) * c) * x ^ (a + 1) := by rw [he, ← pow_succ]

lemma fin_pow_injective {G : Type*} [Group G] {g : G} {n : ℕ} (hg : orderOf g = n) :
    Function.Injective (fun i : Fin n => g ^ (i : ℕ)) := by
  intro i₁ i₂ heq
  have haux : ∀ a b : Fin n, (a : ℕ) ≤ (b : ℕ) → g ^ (a : ℕ) = g ^ (b : ℕ) → a = b := by
    intro a b hle hab
    have hsplit : (b : ℕ) = ((b : ℕ) - (a : ℕ)) + (a : ℕ) := (Nat.sub_add_cancel hle).symm
    have hmul : 1 * g ^ (a : ℕ) = g ^ ((b : ℕ) - (a : ℕ)) * g ^ (a : ℕ) := by
      rw [one_mul, ← pow_add, ← hsplit, hab]
    have hpow1 : g ^ ((b : ℕ) - (a : ℕ)) = 1 := (mul_left_inj (g ^ (a : ℕ))).mp hmul.symm
    have hdvd : n ∣ (b : ℕ) - (a : ℕ) := by
      have hd := orderOf_dvd_of_pow_eq_one hpow1
      rwa [hg] at hd
    have hlt : (b : ℕ) - (a : ℕ) < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt
    have hzero : (b : ℕ) - (a : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  rcases le_total (i₁ : ℕ) (i₂ : ℕ) with hle | hle
  · exact haux i₁ i₂ hle heq
  · exact (haux i₂ i₁ hle heq.symm).symm

lemma prod_pow_bijective {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hc : Nat.card G = p * q) {x y : G} (hx : orderOf x = p) (hy : orderOf y = q)
    (hinf : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥) :
    Function.Bijective (fun z : Fin q × Fin p => y ^ (z.1 : ℕ) * x ^ (z.2 : ℕ)) := by
  have hinj : Function.Injective (fun z : Fin q × Fin p => y ^ (z.1 : ℕ) * x ^ (z.2 : ℕ)) := by
    intro z₁ z₂ heq
    dsimp only at heq
    have hrearrange : (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ) =
        x ^ (z₂.2 : ℕ) * (x ^ (z₁.2 : ℕ))⁻¹ := by
      calc (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ)
          = (y ^ (z₂.1 : ℕ))⁻¹ * (y ^ (z₁.1 : ℕ) * x ^ (z₁.2 : ℕ)) * (x ^ (z₁.2 : ℕ))⁻¹ := by
            group
        _ = (y ^ (z₂.1 : ℕ))⁻¹ * (y ^ (z₂.1 : ℕ) * x ^ (z₂.2 : ℕ)) * (x ^ (z₁.2 : ℕ))⁻¹ := by
            rw [heq]
        _ = x ^ (z₂.2 : ℕ) * (x ^ (z₁.2 : ℕ))⁻¹ := by group
    have hmemY : (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ) ∈ Subgroup.zpowers y :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _)
    have hmemX : (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ) ∈ Subgroup.zpowers x := by
      rw [hrearrange]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
    have hbot : (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ) = 1 :=
      Subgroup.mem_bot.mp (hinf ▸ ⟨hmemX, hmemY⟩)
    have hy_eq : y ^ (z₁.1 : ℕ) = y ^ (z₂.1 : ℕ) := by
      calc y ^ (z₁.1 : ℕ)
          = y ^ (z₂.1 : ℕ) * ((y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ)) := by group
        _ = y ^ (z₂.1 : ℕ) := by rw [hbot, mul_one]
    have hx_eq : x ^ (z₁.2 : ℕ) = x ^ (z₂.2 : ℕ) := by
      rw [hy_eq] at heq
      exact mul_left_cancel heq
    exact Prod.ext (fin_pow_injective hy hy_eq) (fin_pow_injective hx hx_eq)
  let _ : Fintype G := Fintype.ofFinite G
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, hc,
    Nat.mul_comm]

lemma mulEquiv_of_same_rel {p q r : ℕ} (hp : 0 < p) (hq : 0 < q)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hc₁ : Nat.card G₁ = p * q) {x₁ y₁ : G₁} (hx₁ : orderOf x₁ = p) (hy₁ : orderOf y₁ = q)
    (hinf₁ : Subgroup.zpowers x₁ ⊓ Subgroup.zpowers y₁ = ⊥) (hrel₁ : x₁ * y₁ = y₁ ^ r * x₁)
    (hc₂ : Nat.card G₂ = p * q) {x₂ y₂ : G₂} (hx₂ : orderOf x₂ = p) (hy₂ : orderOf y₂ = q)
    (hinf₂ : Subgroup.zpowers x₂ ⊓ Subgroup.zpowers y₂ = ⊥) (hrel₂ : x₂ * y₂ = y₂ ^ r * x₂) :
    Nonempty (G₁ ≃* G₂) := by
  let f₁ : Fin q × Fin p → G₁ := fun z => y₁ ^ (z.1 : ℕ) * x₁ ^ (z.2 : ℕ)
  let f₂ : Fin q × Fin p → G₂ := fun z => y₂ ^ (z.1 : ℕ) * x₂ ^ (z.2 : ℕ)
  have hb₁ : Function.Bijective f₁ := prod_pow_bijective hc₁ hx₁ hy₁ hinf₁
  have hb₂ : Function.Bijective f₂ := prod_pow_bijective hc₂ hx₂ hy₂ hinf₂
  let e₁ : Fin q × Fin p ≃ G₁ := Equiv.ofBijective f₁ hb₁
  let e₂ : Fin q × Fin p ≃ G₂ := Equiv.ofBijective f₂ hb₂
  let ψ : G₁ ≃ G₂ := e₁.symm.trans e₂
  have hψ_fin : ∀ z : Fin q × Fin p, ψ (f₁ z) = f₂ z := fun z => by
    change e₂ (e₁.symm (e₁ z)) = f₂ z
    rw [e₁.symm_apply_apply]
    rfl
  have hψ_nat : ∀ b a : ℕ, ψ (y₁ ^ b * x₁ ^ a) = y₂ ^ b * x₂ ^ a := fun b a => by
    let z : Fin q × Fin p := (⟨b % q, Nat.mod_lt b hq⟩, ⟨a % p, Nat.mod_lt a hp⟩)
    have h₁ : y₁ ^ b * x₁ ^ a = f₁ z := by
      dsimp [f₁, z]
      rw [pow_eq_pow_mod_orderOf y₁ b, pow_eq_pow_mod_orderOf x₁ a, hy₁, hx₁]
    have h₂ : y₂ ^ b * x₂ ^ a = f₂ z := by
      dsimp [f₂, z]
      rw [pow_eq_pow_mod_orderOf y₂ b, pow_eq_pow_mod_orderOf x₂ a, hy₂, hx₂]
    rw [h₁, h₂, hψ_fin]
  refine ⟨MulEquiv.mk ψ (fun g h => by
    obtain ⟨z₁, rfl⟩ := hb₁.2 g
    obtain ⟨z₂, rfl⟩ := hb₁.2 h
    change ψ (f₁ z₁ * f₁ z₂) = ψ (f₁ z₁) * ψ (f₁ z₂)
    rw [hψ_fin z₁, hψ_fin z₂]
    have hm₁ : f₁ z₁ * f₁ z₂ =
        y₁ ^ ((z₁.1 : ℕ) + r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) * x₁ ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
      dsimp [f₁]
      calc (y₁ ^ (z₁.1 : ℕ) * x₁ ^ (z₁.2 : ℕ)) * (y₁ ^ (z₂.1 : ℕ) * x₁ ^ (z₂.2 : ℕ))
          = y₁ ^ (z₁.1 : ℕ) * (x₁ ^ (z₁.2 : ℕ) * y₁ ^ (z₂.1 : ℕ)) * x₁ ^ (z₂.2 : ℕ) := by
            group
        _ = y₁ ^ (z₁.1 : ℕ) * (y₁ ^ (r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) * x₁ ^ (z₁.2 : ℕ)) *
            x₁ ^ (z₂.2 : ℕ) := by rw [pow_mul_pow_rel hrel₁]
        _ = y₁ ^ ((z₁.1 : ℕ) + r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) *
            x₁ ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
            rw [← mul_assoc (y₁ ^ (z₁.1 : ℕ)), ← pow_add, mul_assoc, ← pow_add]
    have hm₂ : f₂ z₁ * f₂ z₂ =
        y₂ ^ ((z₁.1 : ℕ) + r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) * x₂ ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
      dsimp [f₂]
      calc (y₂ ^ (z₁.1 : ℕ) * x₂ ^ (z₁.2 : ℕ)) * (y₂ ^ (z₂.1 : ℕ) * x₂ ^ (z₂.2 : ℕ))
          = y₂ ^ (z₁.1 : ℕ) * (x₂ ^ (z₁.2 : ℕ) * y₂ ^ (z₂.1 : ℕ)) * x₂ ^ (z₂.2 : ℕ) := by
            group
        _ = y₂ ^ (z₁.1 : ℕ) * (y₂ ^ (r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) * x₂ ^ (z₁.2 : ℕ)) *
            x₂ ^ (z₂.2 : ℕ) := by rw [pow_mul_pow_rel hrel₂]
        _ = y₂ ^ ((z₁.1 : ℕ) + r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) *
            x₂ ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
            rw [← mul_assoc (y₂ ^ (z₁.1 : ℕ)), ← pow_add, mul_assoc, ← pow_add]
    rw [hm₁, hm₂, hψ_nat])⟩

lemma nonabelian_semiprime_presentation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {G : Type*} [Group G] [Finite G] (hc : Nat.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) :
    ∃ (x y : G) (r : ℕ),
      orderOf x = p ∧ orderOf y = q ∧ Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ ∧
      0 < r ∧ r < q ∧ r ≠ 1 ∧ x * y = y ^ r * x ∧ r ^ p % q = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hne : p ≠ q := ne_of_lt hpq
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  let Q : Sylow q G := Classical.arbitrary (Sylow q G)
  have hcardP : Nat.card P = p := by
    rw [Sylow.card_eq_multiplicity, hc,
      Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
        ((hq.dvd_iff_eq hp.ne_one).not.mpr hne.symm), add_zero, pow_one]
  have hcardQ : Nat.card Q = q := by
    rw [Sylow.card_eq_multiplicity, hc,
      Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd
        ((hp.dvd_iff_eq hq.ne_one).not.mpr hne), zero_add, pow_one]
  have hindQ : Q.1.index = p := by
    have hm := Subgroup.index_mul_card Q.1
    rw [hc] at hm
    change Q.1.index * Nat.card Q = p * q at hm
    rw [hcardQ] at hm
    exact Nat.eq_of_mul_eq_mul_right hq.pos hm
  have hnQ : Nat.card (Sylow q G) = 1 := by
    have hdvd : Nat.card (Sylow q G) ∣ p := hindQ ▸ Sylow.card_dvd_index Q
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact h1
    · have hmod := card_sylow_modEq_one q G
      rw [hp'] at hmod
      have hdq : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
      have hle : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdq
      omega
  have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hnQ).1
  have hQN : Q.1.Normal := Sylow.normal_of_subsingleton Q
  have hcardP1 : Nat.card P.1 = p := hcardP
  have hcardQ1 : Nat.card Q.1 = q := hcardQ
  have hinfPQ : P.1 ⊓ Q.1 = ⊥ := by
    have hdP : Nat.card ↥(P.1 ⊓ Q.1) ∣ p := by
      have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card P.1 := Subgroup.card_dvd_of_le inf_le_left
      rwa [hcardP1] at h
    have hdQ : Nat.card ↥(P.1 ⊓ Q.1) ∣ q := by
      have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card Q.1 := Subgroup.card_dvd_of_le inf_le_right
      rwa [hcardQ1] at h
    rcases hp.eq_one_or_self_of_dvd _ hdP with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · rw [hp'] at hdQ
      exact False.elim (hne ((hq.dvd_iff_eq hp.ne_one).mp hdQ).symm)
  have hntP : Nontrivial P.1 :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardP1]; exact hp.one_lt)
  have hntQ : Nontrivial Q.1 :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardQ1]; exact hq.one_lt)
  obtain ⟨x₀, hx₀1⟩ := exists_ne (1 : P.1)
  obtain ⟨y₀, hy₀1⟩ := exists_ne (1 : Q.1)
  let x : G := x₀
  let y : G := y₀
  have hx1 : x ≠ 1 := fun h => hx₀1 (Subtype.ext h)
  have hy1 : y ≠ 1 := fun h => hy₀1 (Subtype.ext h)
  have hx : orderOf x = p := by
    have hdvd : orderOf x ∣ p := by
      have hd := orderOf_dvd_natCard x₀
      rw [hcardP1, ← Subgroup.orderOf_coe] at hd
      exact hd
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hy : orderOf y = q := by
    have hdvd : orderOf y ∣ q := by
      have hd := orderOf_dvd_natCard y₀
      rw [hcardQ1, ← Subgroup.orderOf_coe] at hd
      exact hd
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
    · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
    · exact hq'
  have hzP : Subgroup.zpowers x = P.1 :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x₀.2)
      (by rw [Nat.card_zpowers, hx, hcardP1])
  have hzQ : Subgroup.zpowers y = Q.1 :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y₀.2)
      (by rw [Nat.card_zpowers, hy, hcardQ1])
  have hinf : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ := by
    rw [hzP, hzQ]
    exact hinfPQ
  have hconj_mem : x * y * x⁻¹ ∈ Subgroup.zpowers y := by
    rw [hzQ]
    exact hQN.conj_mem y y₀.2 x
  let gQ : Fin q → Subgroup.zpowers y :=
    fun j => ⟨y ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _⟩
  have hgQ_bij : Function.Bijective gQ := by
    let _ : Fintype (Subgroup.zpowers y) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ hj => fin_pow_injective hy (Subtype.ext_iff.mp hj), ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hy]
  obtain ⟨j, hj⟩ := hgQ_bij.2 ⟨x * y * x⁻¹, hconj_mem⟩
  let r : ℕ := (j : ℕ)
  have hrq : r < q := j.isLt
  have hconj : y ^ r = x * y * x⁻¹ := Subtype.ext_iff.mp hj
  have hrel : x * y = y ^ r * x := by
    calc x * y
        = (x * y * x⁻¹) * x := by group
      _ = y ^ r * x := by rw [← hconj]
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr_zero | hr_pos
    · exfalso
      have hxy : x * y = x * 1 := by
        calc x * y = y ^ r * x := hrel
          _ = 1 * x := by rw [hr_zero, pow_zero]
          _ = x * 1 := by rw [one_mul, mul_one]
      exact hy1 (mul_left_cancel hxy)
    · exact hr_pos
  have hr1 : r ≠ 1 := by
    intro hr_one
    apply hnc
    intro a b
    have hbij := prod_pow_bijective hc hx hy hinf
    obtain ⟨z₁, rfl⟩ := hbij.2 a
    obtain ⟨z₂, rfl⟩ := hbij.2 b
    have hcomm_pow : ∀ u v : ℕ, x ^ u * y ^ v = y ^ v * x ^ u := fun u v => by
      have h := pow_mul_pow_rel hrel u v
      rwa [hr_one, one_pow, one_mul] at h
    calc (y ^ (z₁.1 : ℕ) * x ^ (z₁.2 : ℕ)) * (y ^ (z₂.1 : ℕ) * x ^ (z₂.2 : ℕ))
        = y ^ (z₁.1 : ℕ) * (x ^ (z₁.2 : ℕ) * y ^ (z₂.1 : ℕ)) * x ^ (z₂.2 : ℕ) := by group
      _ = y ^ ((z₁.1 : ℕ) + (z₂.1 : ℕ)) * x ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
          rw [hcomm_pow, ← mul_assoc (y ^ (z₁.1 : ℕ)), ← pow_add, mul_assoc, ← pow_add]
      _ = y ^ ((z₂.1 : ℕ) + (z₁.1 : ℕ)) * x ^ ((z₂.2 : ℕ) + (z₁.2 : ℕ)) := by
          rw [Nat.add_comm (z₁.1 : ℕ), Nat.add_comm (z₁.2 : ℕ)]
      _ = y ^ (z₂.1 : ℕ) * (x ^ (z₂.2 : ℕ) * y ^ (z₁.1 : ℕ)) * x ^ (z₁.2 : ℕ) := by
          rw [hcomm_pow, ← mul_assoc (y ^ (z₂.1 : ℕ)), ← pow_add, mul_assoc, ← pow_add]
      _ = (y ^ (z₂.1 : ℕ) * x ^ (z₂.2 : ℕ)) * (y ^ (z₁.1 : ℕ) * x ^ (z₁.2 : ℕ)) := by group
  have hrp : r ^ p % q = 1 := by
    have hxp : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
    have hyp : y ^ 1 = y ^ (r ^ p % q) := by
      calc y ^ 1
          = x ^ p * y ^ 1 := by rw [hxp, one_mul]
        _ = y ^ (r ^ p * 1) * x ^ p := pow_mul_pow_rel hrel p 1
        _ = y ^ (r ^ p) := by rw [Nat.mul_one, hxp, mul_one]
        _ = y ^ (r ^ p % q) := by rw [pow_eq_pow_mod_orderOf y (r ^ p), hy]
    have hfin := fin_pow_injective hy
      (a₁ := ⟨1, hq.one_lt⟩) (a₂ := ⟨r ^ p % q, Nat.mod_lt _ hq.pos⟩) hyp
    exact (congr_arg Fin.val hfin).symm
  exact ⟨x, y, r, hx, hy, hinf, hr0, hrq, hr1, hrel, hrp⟩

lemma zmod_prime_root_align {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {r₁ r₂ : ℕ} (hr₁0 : 0 < r₁) (hr₁q : r₁ < q) (hr₁1 : r₁ ≠ 1) (hr₁p : r₁ ^ p % q = 1)
    (hr₂0 : 0 < r₂) (hr₂q : r₂ < q) (hr₂1 : r₂ ≠ 1) (hr₂p : r₂ ^ p % q = 1) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (r₁ ^ k) % q = r₂ := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  let a₁ : ZMod q := r₁
  let a₂ : ZMod q := r₂
  have ha₁0 : a₁ ≠ 0 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁q, ZMod.val_zero] at hv
    omega
  have ha₁1 : a₁ ≠ 1 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁q, ZMod.val_one] at hv
    omega
  have ha₂0 : a₂ ≠ 0 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₂q, ZMod.val_zero] at hv
    omega
  have ha₂1 : a₂ ≠ 1 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₂q, ZMod.val_one] at hv
    omega
  have ha₁p : a₁ ^ p = 1 := by
    dsimp [a₁]
    rw [← Nat.cast_one, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, hr₁p, Nat.mod_eq_of_lt hq.one_lt]
  have ha₂p : a₂ ^ p = 1 := by
    dsimp [a₂]
    rw [← Nat.cast_one, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, hr₂p, Nat.mod_eq_of_lt hq.one_lt]
  let u₁ : (ZMod q)ˣ := Units.mk0 a₁ ha₁0
  let u₂ : (ZMod q)ˣ := Units.mk0 a₂ ha₂0
  have hu₁1 : u₁ ≠ 1 := fun h => ha₁1 (congr_arg Units.val h)
  have hu₂1 : u₂ ≠ 1 := fun h => ha₂1 (congr_arg Units.val h)
  have hu₁p : u₁ ^ p = 1 := Units.ext (by simp [u₁, ha₁p])
  have hu₂p : u₂ ^ p = 1 := Units.ext (by simp [u₂, ha₂p])
  have hord₁ : orderOf u₁ = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu₁p) with h1 | hp'
    · exact False.elim (hu₁1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  let φ : (ZMod q)ˣ →* (ZMod q)ˣ :=
    { toFun := fun u => u ^ p
      map_one' := one_pow p
      map_mul' := fun x y => mul_pow x y p }
  let K : Subgroup (ZMod q)ˣ := φ.ker
  obtain ⟨γ, hγ⟩ := (K.isCyclic_iff_exists_zpowers_eq_top).mp (isCyclic_subgroup_units K)
  have hγ_mem : γ ∈ K := hγ ▸ Subgroup.mem_zpowers γ
  have hγp : γ ^ p = 1 := MonoidHom.mem_ker.mp hγ_mem
  have hcardK : Nat.card K ≤ p := by
    have hc : Nat.card K = orderOf γ := by
      rw [← hγ, Nat.card_zpowers]
    rw [hc]
    exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hγp)
  have hu₁K : u₁ ∈ K := MonoidHom.mem_ker.mpr hu₁p
  have hu₂K : u₂ ∈ K := MonoidHom.mem_ker.mpr hu₂p
  have hzK : Subgroup.zpowers u₁ = K :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu₁K)
      (by rw [Nat.card_zpowers, hord₁]; exact hcardK)
  have hu₂_zpow : u₂ ∈ Subgroup.zpowers u₁ := hzK.symm ▸ hu₂K
  let gP : Fin p → Subgroup.zpowers u₁ :=
    fun k => ⟨u₁ ^ (k : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers u₁) _⟩
  have hgP_bij : Function.Bijective gP := by
    let _ : Fintype (Subgroup.zpowers u₁) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun k₁ k₂ hk => fin_pow_injective hord₁ (Subtype.ext_iff.mp hk), ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hord₁]
  obtain ⟨k, hk⟩ := hgP_bij.2 ⟨u₂, hu₂_zpow⟩
  have huk : u₁ ^ (k : ℕ) = u₂ := Subtype.ext_iff.mp hk
  have hk0 : 0 < (k : ℕ) := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with hzero | hpos
    · exfalso
      rw [hzero, pow_zero] at huk
      exact hu₂1 huk.symm
    · exact hpos
  have hcast : ((r₁ ^ (k : ℕ) : ℕ) : ZMod q) = (r₂ : ZMod q) := by
    have hv := congr_arg Units.val huk
    simpa [u₁, u₂, a₁, a₂, Nat.cast_pow] using hv
  have hmod : (r₁ ^ (k : ℕ)) % q = r₂ := by
    have hv := congr_arg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr₂q] at hv
  exact ⟨(k : ℕ), hk0, k.isLt, hmod⟩

lemma nonabelian_semiprime_mulEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hc₁ : Nat.card G₁ = p * q) (hnc₁ : ¬ ∀ a b : G₁, a * b = b * a)
    (hc₂ : Nat.card G₂ = p * q) (hnc₂ : ¬ ∀ a b : G₂, a * b = b * a) :
    Nonempty (G₁ ≃* G₂) := by
  obtain ⟨x₁, y₁, r₁, hx₁, hy₁, hinf₁, hr₁0, hr₁q, hr₁1, hrel₁, hr₁p⟩ :=
    nonabelian_semiprime_presentation hp hq hpq hc₁ hnc₁
  obtain ⟨x₂, y₂, r₂, hx₂, hy₂, hinf₂, hr₂0, hr₂q, hr₂1, hrel₂, hr₂p⟩ :=
    nonabelian_semiprime_presentation hp hq hpq hc₂ hnc₂
  obtain ⟨k, hk0, hkp, hkmod⟩ :=
    zmod_prime_root_align hp hq hr₁0 hr₁q hr₁1 hr₁p hr₂0 hr₂q hr₂1 hr₂p
  let x₁' : G₁ := x₁ ^ k
  have hx₁'1 : x₁' ≠ 1 := by
    intro h1
    have hdvd : p ∣ k := hx₁ ▸ orderOf_dvd_of_pow_eq_one h1
    exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le.mpr hkp)
  have hx₁' : orderOf x₁' = p := by
    have hdvd : orderOf x₁' ∣ p := orderOf_dvd_of_pow_eq_one (by
      dsimp [x₁']
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← hx₁, pow_orderOf_eq_one, one_pow])
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact False.elim (hx₁'1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hz₁' : Subgroup.zpowers x₁' = Subgroup.zpowers x₁ :=
    Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers x₁) k))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx₁', hx₁])
  have hinf₁' : Subgroup.zpowers x₁' ⊓ Subgroup.zpowers y₁ = ⊥ := by
    rw [hz₁']
    exact hinf₁
  have hrel₁' : x₁' * y₁ = y₁ ^ r₂ * x₁' := by
    calc x₁' * y₁
        = x₁ ^ k * y₁ ^ 1 := by rw [pow_one]
      _ = y₁ ^ (r₁ ^ k * 1) * x₁ ^ k := pow_mul_pow_rel hrel₁ k 1
      _ = y₁ ^ (r₁ ^ k % q) * x₁' := by
          rw [Nat.mul_one, pow_eq_pow_mod_orderOf y₁ (r₁ ^ k), hy₁]
      _ = y₁ ^ r₂ * x₁' := by rw [hkmod]
  exact mulEquiv_of_same_rel hp.pos hq.pos hc₁ hx₁' hy₁ hinf₁' hrel₁' hc₂ hx₂ hy₂ hinf₂ hrel₂

lemma g_semiprime_le_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Erdos1160.g (p * q) ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let S_ab : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p * q ∧ ∀ a b : G, a * b = b * a}
  let S_non : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p * q ∧ ¬ ∀ a b : G, a * b = b * a}
  have hunion : {G : FiniteGrp.{0} | Nat.card G = p * q} = S_ab ∪ S_non := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_union, S_ab, S_non]
    by_cases hab : ∀ a b : G, a * b = b * a <;> tauto
  have hab_le : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_ab).ncard ≤ 1 := by
    let M : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod p) × Multiplicative (ZMod q))
    let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M
    have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_ab ⊆ {c₀} := by
      rintro _ ⟨G, ⟨hG, hab⟩, rfl⟩
      rw [Set.mem_singleton_iff]
      apply Quotient.sound
      have hne : p ≠ q := ne_of_lt hpq
      let P : Sylow p G := Classical.arbitrary (Sylow p G)
      let Q : Sylow q G := Classical.arbitrary (Sylow q G)
      have hcardP1 : Nat.card P.1 = p := by
        rw [Sylow.card_eq_multiplicity, hG,
          Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            ((hq.dvd_iff_eq hp.ne_one).not.mpr hne.symm), add_zero, pow_one]
      have hcardQ1 : Nat.card Q.1 = q := by
        rw [Sylow.card_eq_multiplicity, hG,
          Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
          hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            ((hp.dvd_iff_eq hq.ne_one).not.mpr hne), zero_add, pow_one]
      have hinf : P.1 ⊓ Q.1 = ⊥ := by
        have hdP : Nat.card ↥(P.1 ⊓ Q.1) ∣ p := by
          have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card P.1 := Subgroup.card_dvd_of_le inf_le_left
          rwa [hcardP1] at h
        have hdQ : Nat.card ↥(P.1 ⊓ Q.1) ∣ q := by
          have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card Q.1 := Subgroup.card_dvd_of_le inf_le_right
          rwa [hcardQ1] at h
        rcases hp.eq_one_or_self_of_dvd _ hdP with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · rw [hp'] at hdQ
          exact False.elim (hne ((hq.dvd_iff_eq hp.ne_one).mp hdQ).symm)
      have zmodEq {a b : ℕ} (heq : a = b) :
          Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) :=
        heq ▸ MulEquiv.refl _
      have eP : Multiplicative (ZMod p) ≃* P.1 :=
        (zmodEq hcardP1.symm).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardP1))
      have eQ : Multiplicative (ZMod q) ≃* Q.1 :=
        (zmodEq hcardQ1.symm).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardQ1))
      let φ : Multiplicative (ZMod p) × Multiplicative (ZMod q) →* G :=
        { toFun := fun z => (eP z.1 : G) * (eQ z.2 : G)
          map_one' := by simp
          map_mul' := fun z₁ z₂ => by
            simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
            calc (eP z₁.1 : G) * (eP z₂.1 : G) * ((eQ z₁.2 : G) * (eQ z₂.2 : G))
                = (eP z₁.1 : G) * ((eP z₂.1 : G) * (eQ z₁.2 : G)) * (eQ z₂.2 : G) := by group
              _ = (eP z₁.1 : G) * ((eQ z₁.2 : G) * (eP z₂.1 : G)) * (eQ z₂.2 : G) := by
                  rw [hab (eP z₂.1 : G) (eQ z₁.2 : G)]
              _ = (eP z₁.1 : G) * (eQ z₁.2 : G) * ((eP z₂.1 : G) * (eQ z₂.2 : G)) := by group }
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change (eP u : G) * (eQ v : G) = 1 at huv
        have heq_inv : (eP u : G) = ((eQ v : G))⁻¹ := eq_inv_of_mul_eq_one_left huv
        have hmem : (eP u : G) ∈ P.1 ⊓ Q.1 := ⟨(eP u).2, heq_inv ▸ Subgroup.inv_mem _ (eQ v).2⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        have hu1 : u = 1 := eP.injective (by ext; simpa using hmem)
        subst hu1
        simp only [map_one, Subgroup.coe_one, one_mul] at huv
        have hv1 : v = 1 := eQ.injective (by ext; simpa using huv)
        subst hv1
        rfl
      have hbij : Function.Bijective φ := by
        let _ : Fintype (Multiplicative (ZMod p) × Multiplicative (ZMod q)) := Fintype.ofFinite _
        let _ : Fintype G := Fintype.ofFinite G
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
          Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod, Nat.card_zmod]
      exact finiteGrp_iso_of_mulEquiv
        (MulEquiv.ofBijective φ hbij).symm
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)
  have hnon_le :
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non).ncard ≤ 1 := by
    by_cases hne_set : S_non.Nonempty
    · obtain ⟨G₀, hG₀⟩ := hne_set
      let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₀
      have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non ⊆ {c₁} := by
        rintro _ ⟨G, hG, rfl⟩
        rw [Set.mem_singleton_iff]
        apply Quotient.sound
        obtain ⟨e⟩ := nonabelian_semiprime_mulEquiv hp hq hpq hG.1 hG.2 hG₀.1 hG₀.2
        exact finiteGrp_iso_of_mulEquiv e
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₁)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne_set, Set.image_empty, Set.ncard_empty]
      omega
  change (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = p * q}).ncard ≤ 2
  rw [hunion, Set.image_union]
  exact (Set.ncard_union_le _ _).trans (by omega)


end Erdos1160.R4H1H2

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R4_H1_R1.H2 := by
  refine Filter.eventually_atTop.mpr ⟨12, fun m hm n hcase => ?_⟩
  have hgn : Erdos1160.g n ≤ 2 := by
    rcases hcase with hpr | ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, hpq, rfl⟩
    · exact (Erdos1160.R4H1H2.g_prime_le_one hpr).trans (by decide)
    · exact Erdos1160.R4H1H2.g_prime_sq_le_two hp
    · exact Erdos1160.R4H1H2.g_semiprime_le_two hp hq hpq
  have hlow := Erdos1160.R4H1H2.higman_lower m (by omega)
  have hexp : 27 * (m + 1) + 12 * m ^ 2 ≤ 2 * m ^ 3 := by nlinarith
  have h2m : 2 ^ m * 2 ≤ Erdos1160.g (2 ^ m) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (12 * m ^ 2)) _ (Nat.two_pow_pos _)
    calc (2 ^ m * 2) ^ 27 * 2 ^ (12 * m ^ 2)
        = (2 ^ (m + 1)) ^ 27 * 2 ^ (12 * m ^ 2) := by rw [← pow_succ 2 m]
      _ = 2 ^ (27 * (m + 1) + 12 * m ^ 2) := by rw [← pow_mul, ← pow_add, Nat.mul_comm (m + 1) 27]
      _ ≤ 2 ^ (2 * m ^ 3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ Erdos1160.g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := hlow
  exact (Nat.mul_le_mul_left (2 ^ m) hgn).trans h2m
