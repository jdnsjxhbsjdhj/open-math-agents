import Mathlib

/-!
# Based `ℤ[π]`-Chain Complexes, Elementary Collapses, and Euler Characteristic

Source: https://mathoverflow.net/questions/509613

MathOverflow question 509613 considers a compact connected smooth manifold `M`
with fundamental group `π = π₁(M)` and compares the handle chain complex
`C_*^h(M̃)` and the cellular chain complex `C_*^{CW}(M̃)` as based chain
complexes of free left `ℤ[π]`-modules, noting chain homotopy equivalence over
`ℤ[π]` and simple homotopy equivalence via elementary expansions and collapses
(and Reidemeister torsion).

This statement formalizes the exact algebraic core over any group ring
`ℤ[G]` (`MonoidAlgebra ℤ G`):
1. Elementary collapse complex: given any chain complex `C` of free
   `ℤ[G]`-modules and an elementary acyclic pair `E = (0 → ℤ[G] →[id] ℤ[G] → 0)`
   in degrees `k + 1` and `k`, the projection `C ⊕ E → C` and inclusion
   `C → C ⊕ E` satisfy `proj ∘ inc = id` and `inc ∘ proj` is `ℤ[G]`-chain
   homotopic to `id` (with explicit chain homotopy `h`).
2. Invariance of the `ℤ[G]`-rank Euler characteristic: for any finite truncation
   `N ≥ k + 1`, attaching an elementary pair `(k+1, k)` leaves the alternating
   sum `∑_{n ≤ N} (-1)^n rank C_n` invariant (`(-1)^(k+1) + (-1)^k = 0`).
3. Trivial units `±g` (`g ∈ G`) in `(ℤ[G])ˣ` satisfy the multiplication rule
   `(s₁, g₁) * (s₂, g₂) = (s₁ == s₂, g₁ * g₂)`.
4. Orbit-representative splitting for free `G`-actions: if `G` acts freely on
   a type `S`, then `G × (S ⧸ G) ≃ S` as types (the basis-level fact behind
   freeness of `ℤ[S]` over `ℤ[G]`).

What is not stated: induced homology isomorphisms, the Whitehead group `Wh(G)`,
the `ℤ[G]`-module isomorphism `ℤ[S] ≅ ℤ[G] ⊗_ℤ ℤ[S ⧸ G]`, Cerf's theorem,
Chapman's theorem, or the full simple homotopy equivalence between `C_*^h(M̃)`
and `C_*^{CW}(M̃)` on smooth manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_509613

universe u

/-- Group ring `ℤ[G]`. -/
abbrev ZG (G : Type u) [Group G] : Type u := MonoidAlgebra ℤ G

/-- A bounded chain complex of free `ℤ[G]`-modules indexed by `ℕ`, with `d (n+1) : C (n+1) →ₗ C n`. -/
structure FreeZGCx (G : Type u) [Group G] where
  rank : ℕ → ℕ
  d : ∀ n : ℕ, (Fin (rank (n + 1)) → ZG G) →ₗ[ZG G] (Fin (rank n) → ZG G)
  d_sq : ∀ n : ℕ, (d n).comp (d (n + 1)) = 0

/-- A `ℤ[G]`-linear chain map between `FreeZGCx` complexes. -/
structure FreeZGMap {G : Type u} [Group G] (C D : FreeZGCx G) where
  f : ∀ n : ℕ, (Fin (C.rank n) → ZG G) →ₗ[ZG G] (Fin (D.rank n) → ZG G)
  comm : ∀ n : ℕ, (D.d n).comp (f (n + 1)) = (f n).comp (C.d n)

/-- Chain homotopy between `ℤ[G]`-linear chain maps. -/
def ZGHomotopic {G : Type u} [Group G] {C D : FreeZGCx G} (f g : FreeZGMap C D) : Prop :=
  ∃ h : ∀ n : ℕ, (Fin (C.rank n) → ZG G) →ₗ[ZG G] (Fin (D.rank (n + 1)) → ZG G),
    (∀ x, f.f 0 x - g.f 0 x = D.d 0 (h 0 x)) ∧
    (∀ n x, f.f (n + 1) x - g.f (n + 1) x = D.d (n + 1) (h (n + 1) x) + h n (C.d n x))

/-- Direct sum of `C` with an elementary acyclic pair `ℤ[G] →[id] ℤ[G]` in degrees `(k+1, k)`. -/
noncomputable def elemExpand {G : Type u} [Group G] (C : FreeZGCx G) (k : ℕ) : FreeZGCx G where
  rank n := C.rank n + if n = k ∨ n = k + 1 then 1 else 0
  d n :=
    { toFun := fun v i =>
        if hi : i.1 < C.rank n then
          C.d n (fun j => v ⟨j.1, by omega⟩) ⟨i.1, hi⟩
        else if hn : n = k then
          v ⟨C.rank (n + 1), by split_ifs <;> omega⟩
        else 0
      map_add' := fun u v => funext fun i => by
        change (if hi : i.1 < C.rank n then C.d n (fun j => (u + v) ⟨j.1, _⟩) ⟨i.1, hi⟩
          else if hn : n = k then (u + v) _ else 0) =
          (if hi : i.1 < C.rank n then C.d n (fun j => u ⟨j.1, _⟩) ⟨i.1, hi⟩
            else if hn : n = k then u _ else 0) +
          (if hi : i.1 < C.rank n then C.d n (fun j => v ⟨j.1, _⟩) ⟨i.1, hi⟩
            else if hn : n = k then v _ else 0)
        by_cases hi : i.1 < C.rank n
        · rw [dif_pos hi, dif_pos hi, dif_pos hi]
          exact congrFun (map_add (C.d n) (fun j => u ⟨j.1, by omega⟩) (fun j => v ⟨j.1, by omega⟩)) ⟨i.1, hi⟩
        · rw [dif_neg hi, dif_neg hi, dif_neg hi]
          by_cases hn : n = k
          · simp only [dif_pos hn]; rfl
          · simp only [dif_neg hn, add_zero]
      map_smul' := fun r v => funext fun i => by
        dsimp only [RingHom.id_apply, Pi.smul_apply]
        by_cases hi : i.1 < C.rank n
        · rw [dif_pos hi, dif_pos hi]
          have h := (C.d n).map_smul r (fun j : Fin (C.rank (n + 1)) => v ⟨j.1, by omega⟩)
          exact congrFun h ⟨i.1, hi⟩
        · rw [dif_neg hi, dif_neg hi]
          by_cases hn : n = k
          · simp only [dif_pos hn]
          · rw [dif_neg hn, dif_neg hn, smul_zero] }
  d_sq n := LinearMap.ext fun v => funext fun i => by
    change (if hi : i.1 < C.rank n then _ else if hn : n = k then _ else 0) = 0
    by_cases hi : i.1 < C.rank n
    · rw [dif_pos hi]
      have hc := congrFun (LinearMap.congr_fun (C.d_sq n) (fun j => v ⟨j.1, by omega⟩)) ⟨i.1, hi⟩
      rw [LinearMap.zero_apply, Pi.zero_apply] at hc
      convert hc using 1
      refine congrArg (fun w => C.d n w ⟨i.1, hi⟩) (funext fun j => ?_)
      change (if hj : j.1 < C.rank (n + 1) then _ else _) = _
      rw [dif_pos j.isLt]
    · rw [dif_neg hi]
      by_cases hn : n = k
      · rw [dif_pos hn]; subst hn
        change (if h' : C.rank (n + 1) < C.rank (n + 1) then _ else if h'' : n + 1 = n then _ else 0) = 0
        rw [dif_neg (lt_irrefl _), dif_neg (Nat.succ_ne_self n)]
      · rw [dif_neg hn]

/-- Trivial units `±g` in `ℤ[G]`. -/
noncomputable def trivUnit {G : Type u} [Group G] (sgn : Bool) (g : G) : (ZG G)ˣ where
  val := if sgn then MonoidAlgebra.single g 1 else -MonoidAlgebra.single g 1
  inv := if sgn then MonoidAlgebra.single g⁻¹ 1 else -MonoidAlgebra.single g⁻¹ 1
  val_inv := by cases sgn <;> simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
  inv_val := by cases sgn <;> simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]

/-- Alternating Euler characteristic of degrees `≤ N`. -/
def eulerChar {G : Type u} [Group G] (C : FreeZGCx G) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (C.rank n : ℤ)

/-- Free `G`-action on a type `S`. -/
def IsFreeGAct {G S : Type u} [Group G] (act : G → S → S) : Prop :=
  (∀ s, act 1 s = s) ∧ (∀ g h s, act (g * h) s = act g (act h s)) ∧ (∀ g s, act g s = s → g = 1)

theorem main : (∀ {G : Type u} [Group G] (C : FreeZGCx G) (k : ℕ), ∃ (inc : FreeZGMap C (elemExpand C k)) (proj : FreeZGMap (elemExpand C k) C), (∀ n x, proj.f n (inc.f n x) = x) ∧ ZGHomotopic ⟨fun n => (inc.f n).comp (proj.f n), fun n => by rw [← LinearMap.comp_assoc, inc.comm n, LinearMap.comp_assoc, proj.comm n, LinearMap.comp_assoc]⟩ ⟨fun _ => LinearMap.id, fun _ => rfl⟩) ∧ (∀ {G : Type u} [Group G] (C : FreeZGCx G) (k N : ℕ), k + 1 ≤ N → eulerChar (elemExpand C k) N = eulerChar C N) ∧ (∀ {G : Type u} [Group G] (s₁ s₂ : Bool) (g₁ g₂ : G), trivUnit s₁ g₁ * trivUnit s₂ g₂ = trivUnit (s₁ == s₂) (g₁ * g₂)) ∧ (∀ {G S : Type u} [Group G] (act : G → S → S) (hact : IsFreeGAct act), letI : Setoid S := ⟨fun s t => ∃ g : G, act g s = t, ⟨fun s => ⟨1, hact.1 s⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← hact.2.1, inv_mul_cancel, hact.1]⟩, fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [hact.2.1, hg, hh]⟩⟩⟩; Nonempty ((G × Quotient ‹Setoid S›) ≃ S)) := by sorry

end OMA.S_mo_509613
