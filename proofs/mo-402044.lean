import OMAStatements.S_mo_402044
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_402044

universe u

theorem hom_ext {n m : ℕ} {f g : FinPtHom n m} (h : ∀ i, f.toFun (some i) = g.toFun (some i)) :
    f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have : f = g := by
        funext x
        cases x with
        | none => rw [hf, hg]
        | some i => exact h i
      subst this
      rfl

theorem map_map (X : GammaSet.{u}) {n m k : ℕ} (g : FinPtHom m k) (f : FinPtHom n m)
    (h : FinPtHom n k) (x : X.obj n)
    (e : ∀ i, g.toFun (f.toFun (some i)) = h.toFun (some i)) :
    X.map g (X.map f x) = X.map h x := by
  rw [← X.map_comp]
  congr 1
  exact hom_ext e

theorem map_one (X : GammaSet.{u}) {n : ℕ} (f : FinPtHom n n) (x : X.obj n)
    (e : ∀ i, f.toFun (some i) = some i) : X.map f x = x := by
  have : f = FinPtHom.id n := hom_ext e
  rw [this, X.map_id]

theorem segal_left (X : GammaSet.{u}) (n m : ℕ) (x : X.obj (n + m)) (i : Fin n) :
    segalMap X n (X.map (wedgeLeft n m) x) i = segalMap X (n + m) x (Fin.castAdd m i) := by
  apply map_map
  intro j
  by_cases h : j.1 < n
  · simp [wedgeLeft, inertProj, h, Fin.ext_iff]
  · have : j.1 ≠ i.1 := by omega
    simp [wedgeLeft, inertProj, h, Fin.ext_iff, this]

theorem segal_right (X : GammaSet.{u}) (n m : ℕ) (x : X.obj (n + m)) (i : Fin m) :
    segalMap X m (X.map (wedgeRight n m) x) i = segalMap X (n + m) x (Fin.natAdd n i) := by
  apply map_map
  intro j
  by_cases h : n ≤ j.1
  · have : j.1 - n = i.1 ↔ j.1 = n + i.1 := by omega
    simp [wedgeRight, inertProj, h, Fin.ext_iff, this]
  · have : j.1 ≠ n + i.1 := by omega
    simp [wedgeRight, inertProj, h, Fin.ext_iff, this]

theorem segal_one (X : GammaSet.{u}) (x : X.obj 1) (i : Fin 1) : segalMap X 1 x i = x := by
  apply map_one
  intro j
  have : j = i := Subsingleton.elim _ _
  subst this
  simp [inertProj, Subsingleton.elim j 0]

theorem special_of (X : GammaSet.{u}) (h : ∀ n, Function.Bijective (segalMap X n)) :
    IsSpecial X := by
  intro n m
  constructor
  · intro x y hxy
    have h1 : X.map (wedgeLeft n m) x = X.map (wedgeLeft n m) y := congrArg Prod.fst hxy
    have h2 : X.map (wedgeRight n m) x = X.map (wedgeRight n m) y := congrArg Prod.snd hxy
    apply (h (n + m)).1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [← segal_left, ← segal_left, h1]
    · rw [← segal_right, ← segal_right, h2]
  · rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := (h (n + m)).2 (Fin.addCases (segalMap X n a) (segalMap X m b))
    refine ⟨x, Prod.ext ?_ ?_⟩
    · apply (h n).1
      funext i
      change segalMap X n (X.map (wedgeLeft n m) x) i = _
      rw [segal_left, hx]
      exact Fin.addCases_left i
    · apply (h m).1
      funext i
      change segalMap X m (X.map (wedgeRight n m) x) i = _
      rw [segal_right, hx]
      exact Fin.addCases_right i

theorem zero_of (X : GammaSet.{u}) (h : IsSpecial X) (x y : X.obj 0) : x = y := by
  obtain ⟨z, hz⟩ := (h 0 0).2 (x, y)
  have h1 : X.map (wedgeLeft 0 0) z = x := congrArg Prod.fst hz
  have h2 : X.map (wedgeRight 0 0) z = y := congrArg Prod.snd hz
  rw [← h1, ← h2]
  congr 1
  exact hom_ext (fun i => i.elim0)

theorem segal_of (X : GammaSet.{u}) (h : IsSpecial X) (n : ℕ) :
    Function.Bijective (segalMap X n) := by
  induction n with
  | zero => exact ⟨fun x y _ => zero_of X h x y, fun v => ⟨X.pt 0, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    constructor
    · intro x y hxy
      apply (h n 1).1
      refine Prod.ext ?_ ?_
      · apply ih.1
        funext i
        exact (segal_left X n 1 x i).trans ((congrFun hxy _).trans (segal_left X n 1 y i).symm)
      · have := (segal_right X n 1 x 0).trans
          ((congrFun hxy _).trans (segal_right X n 1 y 0).symm)
        rwa [segal_one, segal_one] at this
    · intro v
      obtain ⟨a, ha⟩ := ih.2 (fun i => v (Fin.castAdd 1 i))
      obtain ⟨x, hx⟩ := (h n 1).2 (a, v (Fin.natAdd n 0))
      have h1 : X.map (wedgeLeft n 1) x = a := congrArg Prod.fst hx
      have h2 : X.map (wedgeRight n 1) x = v (Fin.natAdd n 0) := congrArg Prod.snd hx
      refine ⟨x, funext fun i => ?_⟩
      refine Fin.addCases (m := n) (n := 1) (fun i => ?_) (fun i => ?_) i
      · rw [← segal_left, h1, ha]
      · rw [← segal_right, h2, segal_one, Subsingleton.elim i 0]

theorem mul_eq (X : GammaSet.{u}) (hX : ∀ n, Function.Bijective (segalMap X n)) (z : X.obj 2) :
    gammaMul X hX (X.map (inertProj 2 0) z) (X.map (inertProj 2 1) z) = X.map foldMap z := by
  unfold gammaMul
  congr 1
  apply (hX 2).1
  refine (Function.surjInv_eq (hX 2).2 _).trans ?_
  funext i
  fin_cases i <;> rfl

theorem mul_map (X : GammaSet.{u}) (hX : ∀ n, Function.Bijective (segalMap X n)) {n : ℕ}
    (w : X.obj n) (k : FinPtHom n 2) (f g h : FinPtHom n 1)
    (hf : ∀ i, (inertProj 2 0).toFun (k.toFun (some i)) = f.toFun (some i))
    (hg : ∀ i, (inertProj 2 1).toFun (k.toFun (some i)) = g.toFun (some i))
    (hh : ∀ i, foldMap.toFun (k.toFun (some i)) = h.toFun (some i)) :
    gammaMul X hX (X.map f w) (X.map g w) = X.map h w := by
  rw [← map_map X _ k f w hf, ← map_map X _ k g w hg, ← map_map X _ k h w hh, mul_eq]

theorem map_const (X : GammaSet.{u}) (hX : ∀ n, Function.Bijective (segalMap X n)) (x : X.obj 1) :
    X.map (⟨fun _ => none, rfl⟩ : FinPtHom 1 1) x = X.pt 1 := by
  rw [← map_map X (⟨fun _ => none, rfl⟩ : FinPtHom 0 1) (⟨fun _ => none, rfl⟩ : FinPtHom 1 0) _ x
    (fun _ => rfl)]
  have h : X.map (⟨fun _ => none, rfl⟩ : FinPtHom 1 0) x = X.pt 0 :=
    (hX 0).1 (funext fun i => i.elim0)
  rw [h, X.map_pt]

/-- A map out of three points given by its values. -/
def tri {m : ℕ} (a b c : Option (Fin m)) : FinPtHom 3 m :=
  ⟨fun x => x.elim none ![a, b, c], rfl⟩

/-- A map out of two points given by its values. -/
def duo {m : ℕ} (a b : Option (Fin m)) : FinPtHom 2 m :=
  ⟨fun x => x.elim none ![a, b], rfl⟩

/-- A map out of one point given by its value. -/
def uno {m : ℕ} (a : Option (Fin m)) : FinPtHom 1 m :=
  ⟨fun x => x.elim none ![a], rfl⟩

theorem one_mul' (X : GammaSet.{u}) (hX : ∀ n, Function.Bijective (segalMap X n)) (x : X.obj 1) :
    gammaMul X hX (X.pt 1) x = x := by
  have := mul_map X hX x (uno (some 1)) ⟨fun _ => none, rfl⟩ (FinPtHom.id 1) (FinPtHom.id 1)
    (by decide) (by decide) (by decide)
  rwa [map_const X hX, X.map_id] at this

theorem mul_comm' (X : GammaSet.{u}) (hX : ∀ n, Function.Bijective (segalMap X n))
    (x y : X.obj 1) : gammaMul X hX x y = gammaMul X hX y x := by
  obtain ⟨z, hz⟩ := (hX 2).2 ![x, y]
  have h0 : X.map (inertProj 2 0) z = x := congrFun hz 0
  have h1 : X.map (inertProj 2 1) z = y := congrFun hz 1
  rw [← h0, ← h1, mul_eq]
  exact (mul_map X hX z (duo (some 1) (some 0)) (inertProj 2 1) (inertProj 2 0) foldMap
    (by decide) (by decide) (by decide)).symm

theorem mul_assoc' (X : GammaSet.{u}) (hX : ∀ n, Function.Bijective (segalMap X n))
    (x y z : X.obj 1) :
    gammaMul X hX (gammaMul X hX x y) z = gammaMul X hX x (gammaMul X hX y z) := by
  obtain ⟨w, hw⟩ := (hX 3).2 ![x, y, z]
  have h0 : X.map (inertProj 3 0) w = x := congrFun hw 0
  have h1 : X.map (inertProj 3 1) w = y := congrFun hw 1
  have h2 : X.map (inertProj 3 2) w = z := congrFun hw 2
  rw [← h0, ← h1, ← h2,
    mul_map X hX w (tri (some 0) (some 1) none) (inertProj 3 0) (inertProj 3 1)
      (tri (some 0) (some 0) none) (by decide) (by decide) (by decide),
    mul_map X hX w (tri none (some 0) (some 1)) (inertProj 3 1) (inertProj 3 2)
      (tri none (some 0) (some 0)) (by decide) (by decide) (by decide),
    mul_map X hX w (tri (some 0) (some 0) (some 1)) (tri (some 0) (some 0) none) (inertProj 3 2)
      (tri (some 0) (some 0) (some 0)) (by decide) (by decide) (by decide),
    mul_map X hX w (tri (some 0) (some 1) (some 1)) (inertProj 3 0) (tri none (some 0) (some 0))
      (tri (some 0) (some 0) (some 0)) (by decide) (by decide) (by decide)]

theorem shear_iff (X : GammaSet.{u}) (hX : ∀ n, Function.Bijective (segalMap X n)) :
    Function.Bijective (shearMap X) ↔ ∀ x : X.obj 1, ∃ y : X.obj 1, gammaMul X hX x y = X.pt 1 := by
  constructor
  · intro h x
    obtain ⟨z, hz⟩ := h.2 (X.pt 1, x)
    have h1 : X.map foldMap z = X.pt 1 := congrArg Prod.fst hz
    have h2 : X.map (inertProj 2 0) z = x := congrArg Prod.snd hz
    exact ⟨X.map (inertProj 2 1) z, by rw [← h2, mul_eq, h1]⟩
  · intro h
    constructor
    · intro a b hab
      have h1 : X.map foldMap a = X.map foldMap b := congrArg Prod.fst hab
      have h2 : X.map (inertProj 2 0) a = X.map (inertProj 2 0) b := congrArg Prod.snd hab
      rw [← mul_eq X hX, ← mul_eq X hX, h2] at h1
      obtain ⟨y, hy⟩ := h (X.map (inertProj 2 0) b)
      rw [mul_comm'] at hy
      have h3 := congrArg (gammaMul X hX y) h1
      rw [← mul_assoc', ← mul_assoc', hy, one_mul', one_mul'] at h3
      apply (hX 2).1
      funext i
      fin_cases i
      · exact h2
      · exact h3
    · rintro ⟨p, x⟩
      obtain ⟨y, hy⟩ := h x
      obtain ⟨z, hz⟩ := (hX 2).2 ![x, gammaMul X hX y p]
      have h0 : X.map (inertProj 2 0) z = x := congrFun hz 0
      have h1 : X.map (inertProj 2 1) z = gammaMul X hX y p := congrFun hz 1
      refine ⟨z, Prod.ext ?_ h0⟩
      change X.map foldMap z = p
      rw [← mul_eq X hX, h0, h1, ← mul_assoc', hy, one_mul']

theorem monoid_inert (M : Type u) [AddCommMonoid M] (n : ℕ) (i : Fin n) (v : Fin n → M)
    (j : Fin 1) : (monoidGammaSet M).map (inertProj n i) v j = v i := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  change ∑ k ∈ Finset.univ.filter (fun k => (if k = i then some (0 : Fin 1) else none) = some 0),
    v k = v i
  have : Finset.univ.filter (fun k => (if k = i then some (0 : Fin 1) else none) = some 0)
      = {i} := by
    ext k
    by_cases h : k = i <;> simp [h]
  rw [this, Finset.sum_singleton]

theorem monoid_fold (M : Type u) [AddCommMonoid M] (v : Fin 2 → M)
    (j : Fin 1) : (monoidGammaSet M).map foldMap v j = v 0 + v 1 := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  change ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => some (0 : Fin 1) = some 0), v k = _
  simp

theorem monoid_segal (M : Type u) [AddCommMonoid M] (n : ℕ) :
    Function.Bijective (segalMap (monoidGammaSet M) n) := by
  constructor
  · intro v w h
    funext i
    have := congrFun (congrFun h i) (0 : Fin 1)
    exact (monoid_inert M n i v 0).symm.trans (this.trans (monoid_inert M n i w 0))
  · intro f
    refine ⟨fun i => f i (0 : Fin 1), ?_⟩
    funext i j
    refine (monoid_inert M n i _ j).trans ?_
    rw [Subsingleton.elim j 0]

theorem nat_shear : ¬ Function.Bijective (shearMap (monoidGammaSet (ULift.{u} ℕ))) := by
  intro h
  obtain ⟨z, hz⟩ := h.2 ((fun _ => ⟨0⟩ : Fin 1 → ULift.{u} ℕ), (fun _ => ⟨1⟩ : Fin 1 → ULift.{u} ℕ))
  have h1 := (monoid_fold _ z 0).symm.trans (congrFun (congrArg Prod.fst hz) (0 : Fin 1))
  have h2 := (monoid_inert _ 2 0 z 0).symm.trans (congrFun (congrArg Prod.snd hz) (0 : Fin 1))
  have h3 := congrArg ULift.down h1
  have h4 := congrArg ULift.down h2
  rw [ULift.add_down, h4] at h3
  change 1 + _ = 0 at h3
  omega

theorem int_shear : Function.Bijective (shearMap (monoidGammaSet (ULift.{u} ℤ))) := by
  rw [shear_iff _ (monoid_segal _)]
  intro x
  let w : Fin 2 → ULift.{u} ℤ := ![x (0 : Fin 1), - x (0 : Fin 1)]
  refine ⟨(monoidGammaSet (ULift.{u} ℤ)).map (inertProj 2 1) w, ?_⟩
  have hx : (monoidGammaSet (ULift.{u} ℤ)).map (inertProj 2 0) w = x := by
    funext j
    refine (monoid_inert _ 2 0 w j).trans ?_
    rw [Subsingleton.elim j 0]
    rfl
  have := mul_eq _ (monoid_segal (ULift.{u} ℤ)) w
  rw [hx] at this
  rw [this]
  funext j
  refine (monoid_fold _ w j).trans ?_
  exact add_neg_cancel (x (0 : Fin 1))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_402044.main := by
  refine ⟨fun X => ⟨⟨fun h => ⟨zero_of X h, segal_of X h⟩, fun h => special_of X h.2⟩,
    fun hX => ⟨one_mul' X hX, fun x => ?_, mul_comm' X hX, mul_assoc' X hX, shear_iff X hX⟩⟩,
    ⟨special_of _ (monoid_segal _), nat_shear⟩, ⟨special_of _ (monoid_segal _), int_shear⟩⟩
  rw [mul_comm', one_mul']
