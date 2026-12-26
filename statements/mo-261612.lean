import Mathlib

/-!
# Hodge structures of geometric origin and extensions

Source: https://mathoverflow.net/questions/261612
Credit: @Kay0k1

The post asks for the general definition of a mixed Hodge structure of geometric origin over a subfield `k`
of `ℂ`: it should contain the cohomology of varieties over `k`, all substructures, and also the
cohomology of `Y` with values in `R^n f_* ℚ`.

The usual proposal is: the smallest class that contains the cohomology of varieties over `k` and is closed under
subobjects, quotients and the natural constructions (sum, tensor product, dual, Tate twist).  The
cohomology with values in `R^n f_* ℚ` belongs to it, since it is a subquotient of cohomology of varieties by
the Leray spectral sequence.  The theorem decides a question about this definition: may one also require that the
class is closed under extensions?

* `MHS` is a rational mixed Hodge structure on `ℚ^n`: an increasing filtration `W` on `ℚ^n` and a
  decreasing filtration `F` on `ℂ^n` such that on the quotient `W_k / W_{k-1}` the filtration `F` and its complex
  conjugate are `k`-opposed.
* `IsSub`, `IsQuot`, `Iso`: injective, surjective and bijective maps such that both filtrations are the induced ones.
* `IsExt A E B`: a strict exact sequence `0 → A → E → B → 0`.
* `Origin S ops` is the smallest class that contains `S` and is closed under isomorphisms, subobjects,
  quotients and countably many binary constructions `ops i`, which respect isomorphisms.  A unary construction
  is a binary one which ignores one argument.
* `tate m` is the Tate structure `ℚ(m)`.

If `k` is countable, for example a number field, there are countably many varieties over `k` up to
isomorphism, so the generating class `S` is countable up to isomorphism.  Then:
(1) The class `Origin S ops` has only countably many isomorphism classes.
(2) The extensions of `ℚ(0)` by `ℚ(1)` have uncountably many isomorphism classes.
(3) So there is an extension of `ℚ(0)` by `ℚ(1)` which is not of geometric origin.  A class of geometric origin
    over a countable field which contains `ℚ(0)` and `ℚ(1)` is never closed under extensions in the category of
    mixed Hodge structures, whatever list of constructions is used.

Caveats: the cohomology of varieties, its mixed Hodge structure, the countability of the set of varieties,
and the statement on the Leray spectral sequence are cited and not formalized; `S` is any
countable set here.  The additional `k`-structure on the de Rham side is not part of `MHS`.  For uncountable
`k` such as `ℂ` the theorem says nothing.  It does not claim that there is one agreed definition.
-/

namespace OMA.S_mo_261612

/-- The complex span of a rational subspace. -/
def cx {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ ((fun (v : Fin n → ℚ) (i : Fin n) => (v i : ℂ)) '' (U : Set (Fin n → ℚ)))

/-- The complex conjugate of a complex subspace. -/
def conj {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | star v ∈ U}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_setOf_eq, star_add] at *
    exact U.add_mem hv hw
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_setOf_eq, star_smul] at *
    exact U.smul_mem _ hv

/-- The complexification of a rational linear map. -/
noncomputable def cmap {m n : ℕ} (f : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Matrix.toLin' ((LinearMap.toMatrix' f).map (algebraMap ℚ ℂ))

/-- A rational mixed Hodge structure on `ℚ^n`. -/
structure MHS where
  n : ℕ
  W : ℤ → Submodule ℚ (Fin n → ℚ)
  F : ℤ → Submodule ℂ (Fin n → ℂ)
  W_mono : Monotone W
  F_anti : Antitone F
  W_bot : ∃ k, W k = ⊥
  W_top : ∃ k, W k = ⊤
  F_bot : ∃ p, F p = ⊥
  F_top : ∃ p, F p = ⊤
  /-- On the quotient of `W k` by `W (k - 1)`, `F p` and the conjugate of `F (k + 1 - p)` span everything. -/
  span : ∀ k p, cx (W k) ≤ (F p ⊓ cx (W k)) ⊔ (conj (F (k + 1 - p)) ⊓ cx (W k)) ⊔ cx (W (k - 1))
  /-- On the quotient of `W k` by `W (k - 1)`, `F p` and the conjugate of `F (k + 1 - p)` meet in zero. -/
  disj : ∀ k p, ((F p ⊓ cx (W k)) ⊔ cx (W (k - 1))) ⊓
    ((conj (F (k + 1 - p)) ⊓ cx (W k)) ⊔ cx (W (k - 1))) ≤ cx (W (k - 1))

/-- `f` is injective and `A` has the filtrations induced from `B`. -/
def StrictInj (A B : MHS) (f : (Fin A.n → ℚ) →ₗ[ℚ] (Fin B.n → ℚ)) : Prop :=
  Function.Injective f ∧ (∀ k, A.W k = (B.W k).comap f) ∧ ∀ p, A.F p = (B.F p).comap (cmap f)

/-- `f` is surjective and `B` has the filtrations induced from `A`. -/
def StrictSurj (A B : MHS) (f : (Fin A.n → ℚ) →ₗ[ℚ] (Fin B.n → ℚ)) : Prop :=
  Function.Surjective f ∧ (∀ k, B.W k = (A.W k).map f) ∧ ∀ p, B.F p = (A.F p).map (cmap f)

/-- `A` is isomorphic to a subobject of `B`. -/
def IsSub (A B : MHS) : Prop := ∃ f, StrictInj A B f

/-- `B` is isomorphic to a quotient of `A`. -/
def IsQuot (A B : MHS) : Prop := ∃ f, StrictSurj A B f

/-- Isomorphism of mixed Hodge structures. -/
def Iso (A B : MHS) : Prop := ∃ f, StrictInj A B f ∧ Function.Surjective f

/-- `E` is an extension of `B` by `A`. -/
def IsExt (A E B : MHS) : Prop :=
  ∃ i q, StrictInj A E i ∧ StrictSurj E B q ∧ LinearMap.range i = LinearMap.ker q

/-- The smallest class that contains `S` and is closed under the listed constructions. -/
inductive Origin (S : Set MHS) (ops : ℕ → MHS → MHS → MHS) : MHS → Prop
  | base {A : MHS} : A ∈ S → Origin S ops A
  | iso {A B : MHS} : Iso A B → Origin S ops B → Origin S ops A
  | sub {A B : MHS} : IsSub A B → Origin S ops B → Origin S ops A
  | quot {A B : MHS} : IsQuot A B → Origin S ops A → Origin S ops B
  | op (i : ℕ) {A B : MHS} : Origin S ops A → Origin S ops B → Origin S ops (ops i A B)

/-- The Tate structure `ℚ(m)`, of dimension one, weight `-2 m` and type `(-m, -m)`. -/
noncomputable abbrev tate (m : ℤ) : MHS where
  n := 1
  W k := if -2 * m ≤ k then ⊤ else ⊥
  F p := if p ≤ -m then ⊤ else ⊥
  W_mono a b h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  F_anti a b h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  W_bot := ⟨-2 * m - 1, if_neg (by omega)⟩
  W_top := ⟨-2 * m, if_pos le_rfl⟩
  F_bot := ⟨-m + 1, if_neg (by omega)⟩
  F_top := ⟨-m, if_pos le_rfl⟩
  span k p := by
    have hb : cx (⊥ : Submodule ℚ (Fin 1 → ℚ)) = ⊥ := by
      unfold cx
      rw [Submodule.span_eq_bot]
      rintro _ ⟨v, hv, rfl⟩
      have : v = 0 := hv
      subst this
      funext i
      simp
    rcases lt_trichotomy k (-2 * m) with h | h | h
    · rw [if_neg (by omega), hb]
      exact bot_le
    · by_cases hp : p ≤ -m
      · rw [if_pos hp, top_inf_eq]
        exact le_sup_of_le_left le_sup_left
      · rw [if_pos (show k + 1 - p ≤ -m by omega)]
        refine le_sup_of_le_left (le_sup_of_le_right (le_inf (fun v _ => ?_) le_rfl))
        exact Submodule.mem_top
    · rw [if_pos (show -2 * m ≤ k by omega), if_pos (show -2 * m ≤ k - 1 by omega)]
      exact le_sup_right
  disj k p := by
    have hb : cx (⊥ : Submodule ℚ (Fin 1 → ℚ)) = ⊥ := by
      unfold cx
      rw [Submodule.span_eq_bot]
      rintro _ ⟨v, hv, rfl⟩
      have : v = 0 := hv
      subst this
      funext i
      simp
    have hc : conj (⊥ : Submodule ℂ (Fin 1 → ℂ)) = ⊥ := by
      refine le_bot_iff.1 fun v hv => ?_
      have h1 : star v = 0 := hv
      exact star_eq_zero.1 h1
    rcases lt_trichotomy k (-2 * m) with h | h | h
    · rw [if_neg (show ¬ -2 * m ≤ k by omega), hb, inf_bot_eq, bot_sup_eq]
      exact inf_le_left
    · by_cases hp : p ≤ -m
      · rw [if_neg (show ¬ k + 1 - p ≤ -m by omega), hc, bot_inf_eq, bot_sup_eq]
        exact inf_le_right
      · rw [if_neg hp, bot_inf_eq, bot_sup_eq]
        exact inf_le_left
    · rw [if_pos (show -2 * m ≤ k by omega), if_pos (show -2 * m ≤ k - 1 by omega)]
      exact inf_le_left.trans (sup_le inf_le_right le_rfl)

theorem main :
    ∀ (S : Set MHS), S.Countable → ∀ ops : ℕ → MHS → MHS → MHS,
      (∀ i A A' B B', Iso A A' → Iso B B' → Iso (ops i A B) (ops i A' B')) →
        -- (1)
        (∃ T : Set MHS, T.Countable ∧ ∀ A, Origin S ops A → ∃ B ∈ T, Iso A B) ∧
        -- (2)
        (¬ ∃ T : Set MHS, T.Countable ∧ ∀ E, IsExt (tate 1) E (tate 0) → ∃ B ∈ T, Iso E B) ∧
        -- (3)
        (∃ E, IsExt (tate 1) E (tate 0) ∧ ¬ Origin S ops E) := by
  sorry

end OMA.S_mo_261612
