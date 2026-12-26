import Mathlib

namespace OMA.S_mo_333179

variable (R : Type) [CommRing R] (P : Type) [SemilatticeInf P] [DecidableEq P]

/- A precosheaf of R modules on an intersection closed cover P: a functor from the poset P to modules. -/
structure Diagram where
  M : P → Type
  [acg : ∀ a, AddCommGroup (M a)]
  [mod : ∀ a, Module R (M a)]
  map : ∀ {a b : P}, a ≤ b → M a →ₗ[R] M b
  map_id : ∀ (a : P) (x : M a), map (le_refl a) x = x
  map_comp : ∀ {a b c : P} (h : a ≤ b) (k : b ≤ c) (x : M a), map k (map h x) = map (h.trans k) x

instance (D : Diagram R P) (a : P) : AddCommGroup (D.M a) := D.acg a
instance (D : Diagram R P) (a : P) : Module R (D.M a) := D.mod a

variable {R P}

/- The intersection of a tuple of cover members. -/
def meet {n : ℕ} (α : Fin (n + 1) → P) : P := Finset.univ.inf' Finset.univ_nonempty α

def le_meet {n : ℕ} {a : P} {α : Fin (n + 1) → P} (h : ∀ i, a ≤ α i) : a ≤ meet α :=
  Finset.le_inf' _ _ fun i _ => h i

def meet_le {n : ℕ} (α : Fin (n + 1) → P) (i : Fin (n + 1)) : meet α ≤ α i :=
  Finset.inf'_le _ (Finset.mem_univ i)

def face_le {n : ℕ} (α : Fin (n + 2) → P) (i : Fin (n + 2)) : meet α ≤ meet (α ∘ i.succAbove) :=
  le_meet fun j => meet_le α (i.succAbove j)

/- Cech chains in degree n. -/
abbrev Chains (D : Diagram R P) (n : ℕ) := Π₀ α : Fin (n + 1) → P, D.M (meet α)

/- The Cech differential, the alternating sum of faces. -/
noncomputable def d (D : Diagram R P) (n : ℕ) : Chains D (n + 1) →ₗ[R] Chains D n :=
  DFinsupp.lsum ℕ (fun α => ∑ i : Fin (n + 2),
    (-1 : R) ^ (i : ℕ) • (DFinsupp.lsingle (α ∘ i.succAbove)).comp (D.map (face_le α i)))

/- The inclusion of the value at a into degree zero chains. -/
noncomputable def incl (D : Diagram R P) (a : P) (x : D.M a) : Chains D 0 :=
  DFinsupp.single (fun _ => a) (D.map (le_meet (α := fun _ : Fin 1 => a) fun _ => le_refl a) x)

/- The values of the representable precosheaf at V: all of R above V, zero elsewhere. -/
def repSub (V a : P) : Submodule R R where
  carrier := {r | r = 0 ∨ V ≤ a}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (hx | hx) (hy | hy)
    · exact Or.inl (by simp [hx, hy])
    · exact Or.inr hy
    · exact Or.inr hx
    · exact Or.inr hx
  smul_mem' := by
    rintro c x (hx | hx)
    · exact Or.inl (by simp [hx])
    · exact Or.inr hx

def repSub_mono (V : P) {a b : P} (h : a ≤ b) : (repSub V a : Submodule R R) ≤ repSub V b := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr (hx.trans h)

abbrev rep (V : P) : Diagram R P where
  M a := repSub (R := R) V a
  map h := Submodule.inclusion (repSub_mono V h)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/- The augmentation of the representable Cech complex onto its colimit R. -/
noncomputable def aug (V : P) : Chains (rep (R := R) V) 0 →ₗ[R] R :=
  DFinsupp.lsum ℕ (fun α => (repSub (R := R) V (meet α)).subtype)

theorem main :
    ∀ (R : Type) [CommRing R] (P : Type) [SemilatticeInf P] [DecidableEq P],
      (∀ (D : Diagram R P),
        (∀ (a b : P) (h : a ≤ b) (x : D.M a),
          incl D b (D.map h x) - incl D a x ∈ LinearMap.range (d D 0)) ∧
        (∀ (N : Type) [AddCommGroup N] [Module R N] (g : ∀ a, D.M a →ₗ[R] N),
          (∀ (a b : P) (h : a ≤ b) (x : D.M a), g b (D.map h x) = g a x) →
          ∃! φ : Chains D 0 →ₗ[R] N,
            (∀ (α : Fin 1 → P) (x : D.M (meet α)), φ (DFinsupp.single α x) = g (meet α) x) ∧
            φ.comp (d D 0) = 0)) ∧
      (∀ V : P,
        Function.Surjective (aug (R := R) V) ∧
        LinearMap.ker (aug (R := R) V) = LinearMap.range (d (rep V) 0) ∧
        (∀ n : ℕ, LinearMap.ker (d (rep (R := R) V) n) ≤ LinearMap.range (d (rep V) (n + 1)))) := by
  sorry

end OMA.S_mo_333179
