import Mathlib

/-!
# Simplicial Contractibility of `EG` (`(EG)_n = G^{n+1}`) and Constant Simplicial Adjunction

Source: https://mathoverflow.net/questions/498465

MathOverflow question 498465 considers the simplicial object `EG : Δ^op → Sch`
modeling the total space of the universal bundle `EG → BG` with `(EG)_n = G^{n+1}`,
and recalls the intuition that `EG` is contractible and that `p^*` is fully
faithful for `p : EG → pt` (with Comment 1 cautioning that for sheaves on a
contractible simplex, `p_* p^*` need not be trivial).

This statement formalizes the exact simplicial structure of `EG` for any type
(or group) `G` and its canonical contracting homotopy (extra degeneracy):
1. `EG_n = Fin (n + 1) → G` is a simplicial set via precomposition along
   order-preserving maps `Δ(m, n)`, with explicit face maps `d_i` (deleting
   coordinate `i`) and degeneracy maps `s_i` (repeating coordinate `i`).
2. Whenever `G` is nonempty (e.g. any group `G` with identity `e = 1`), the
   extra degeneracy `s_{-1} : G^{n+1} → G^{n+2}` prepending `e` satisfies all
   exact simplicial contracting-homotopy identities:
   - `d_0 (s_{-1} x) = x`,
   - `d_{i+1} (s_{-1} x) = s_{-1} (d_i x)`,
   - `s_{i+1} (s_{-1} x) = s_{-1} (s_i x)`,
   - on `0`-simplices, `d_1 (s_{-1} x) = const e`.
3. Consequently, for every `n ≥ 1`, every normalized `n`-sphere in `EG`
   (i.e. `z ∈ G^{n+1}` with all faces equal) or matching `n`-boundary has a
   unique cone filler `s_{-1} z`; in particular, every horn `Λ^n_k` (for `n ≥ 1`)
   and every boundary `∂Δ^n` (for `n ≥ 1`) is filled in `EG`, and `π₀(EG)` is a
   singleton.
4. For the projection `p : EG → Δ^0` onto the constant simplicial set `const M`
   (for any type/group `M`), `p_* p^* M ≃ M` (the sections / simplicial maps
   `EG → const M` are in bijection with `M` whenever `G` is nonempty).

What is not stated: the motivic / `𝔸¹`-homotopy Quillen equivalence of
simplicial presheaves `PSh_Cart(Sm/EG) ≃ PSh(Sm/k)` (and see Comment 1 on why
non-constant sheaf pushforward fails even on `Δ²`).

Credit: @yhay81
-/

namespace OMA.S_mo_498465

universe u

/-- `n`-simplices of `EG`: `(n + 1)`-tuples `Fin (n + 1) → G`. -/
abbrev EGObj (G : Type u) (n : ℕ) : Type u := Fin (n + 1) → G

/-- Functorial action on `EG` induced by an order-preserving map `α : Fin (m + 1) →o Fin (n + 1)`. -/
def egMap {G : Type u} {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : EGObj G n) : EGObj G m :=
  fun i => x (α i)

/-- Face map `d_i : G^{n+2} → G^{n+1}` omitting coordinate `i`. -/
def egFace {G : Type u} {n : ℕ} (i : Fin (n + 2)) (x : EGObj G (n + 1)) : EGObj G n :=
  fun j => x (i.succAbove j)

/-- Degeneracy map `s_i : G^{n+1} → G^{n+2}` repeating coordinate `i`. -/
def egDegen {G : Type u} {n : ℕ} (i : Fin (n + 1)) (x : EGObj G n) : EGObj G (n + 1) :=
  fun j => x (i.predAbove j)

/-- Extra degeneracy `s_{-1} : G^{n+1} → G^{n+2}` prepending the basepoint `e : G`. -/
def egExtra {G : Type u} (e : G) {n : ℕ} (x : EGObj G n) : EGObj G (n + 1) :=
  Fin.cons e x

/-- Simplicial maps from `EG` to the constant simplicial set `const M`. -/
def SimpMapToConst (G M : Type u) : Type u :=
  { f : ∀ n : ℕ, EGObj G n → M //
    (∀ n (i : Fin (n + 2)) x, f n (egFace i x) = f (n + 1) x) ∧
    (∀ n (i : Fin (n + 1)) x, f (n + 1) (egDegen i x) = f n x) }

/-- Right `G`-action on `EG` by diagonal right translation (for a group `G`). -/
def egRightAct {G : Type u} [Group G] {n : ℕ} (g : G) (x : EGObj G n) : EGObj G n :=
  fun i => x i * g

theorem main : (∀ (G : Type u) (m n p : ℕ) (α : Fin (m + 1) →o Fin (n + 1)) (β : Fin (n + 1) →o Fin (p + 1)) (x : EGObj G p), egMap (OrderHom.id) x = x ∧ egMap (β.comp α) x = egMap α (egMap β x)) ∧ (∀ (G : Type u) (e : G) (n : ℕ) (x : EGObj G n), egFace 0 (egExtra e x) = x ∧ (∀ (i : Fin (n + 1)), egFace i.succ (egExtra e x) = (match n, x, i with | 0, _, _ => fun _ => e | m + 1, x, i => egExtra e (egFace i x))) ∧ (∀ (i : Fin (n + 1)), egDegen i.succ (egExtra e x) = egExtra e (egDegen i x)) ∧ (∀ (y : EGObj G 0), egFace 1 (egExtra e y) = fun _ => e)) ∧ (∀ (G : Type u) (e : G) (x y : EGObj G 0), ∃ z : EGObj G 1, egFace 1 z = x ∧ egFace 0 z = y) ∧ (∀ (G : Type u) (e : G) (n : ℕ) (f : ∀ i : Fin (n + 3), EGObj G (n + 1)), (∀ (i j : Fin (n + 3)) (hij : i < j), egFace ⟨i.1, by omega⟩ (f j) = egFace ⟨j.1 - 1, by omega⟩ (f i)) → ∃ z : EGObj G (n + 2), ∀ i : Fin (n + 3), egFace i z = f i) ∧ (∀ (G M : Type u) (e : G), Nonempty (SimpMapToConst G M ≃ M)) ∧ (∀ (G : Type u) [Group G] (n : ℕ) (g h : G) (x : EGObj G (n + 1)), (∀ i : Fin (n + 2), egFace i (egRightAct g x) = egRightAct g (egFace i x)) ∧ egRightAct (g * h) x = egRightAct h (egRightAct g x) ∧ (egRightAct g x = x → g = 1)) := by sorry

end OMA.S_mo_498465
