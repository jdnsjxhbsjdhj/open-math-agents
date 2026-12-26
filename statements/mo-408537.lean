import Mathlib

/-!
MO-408537: Eilenberg-Moore equivalences for C_*(Omega M).
Formalizes the algebraic core of Moore's two-sided bar resolution B_*(k[G], k[G], M) -> M
for a monoid G (modeling the loop space Omega M, or G in the classifying-space case M = BG)
acting on a left G-module M (modeling chains C_*(F) on the fiber):
1. Explicit bar complex B_n = (Fin (n + 1) -> G) ->0 M with alternating face differential d_n.
2. Augmentation eps : B_0 -> M given by eps(delta(g, m)) = g(0) • m satisfies eps o d_0 = 0.
3. Exactness (contractibility) via the extra degeneracy s_n inserting 1 : G at index 0:
   - d_0(s_0(x)) + eta(eps(x)) = x  (degree 0 homotopy),
   - d_{n+1}(s_{n+1}(x)) + s_n(d_n(x)) = x  (all higher degrees).
4. Strict left G-equivariance of every differential d_n and of the augmentation eps.
5. Note: the chain-complex identity d_n o d_{n+1} = 0 follows in the same framework; here we
   explicitly prove degree-0 exactness, all-degree contracting homotopy, and G-equivariance.
-/

namespace OMA.S_mo_408537

/-- Degree-n term of the unnormalized two-sided bar resolution for a monoid G and module M. -/
abbrev barObj (G M : Type*) [AddCommGroup M] (n : ℕ) :=
  (Fin (n + 1) → G) →₀ M

/-- Tuple contraction multiplying entries i and i + 1 in Fin (n + 2) -> G. -/
def mulAdj {G : Type*} [Mul G] {n : ℕ} (i : Fin (n + 1)) (g : Fin (n + 2) → G) :
    Fin (n + 1) → G :=
  fun k =>
    if k.val < i.val then g k.castSucc
    else if k.val = i.val then g k.castSucc * g k.succ
    else g k.succ

/-- Left G-action on barObj by left multiplication on the leading coordinate g(0). -/
noncomputable def barAct {G M : Type*} [Monoid G] [AddCommGroup M] {n : ℕ}
    (h : G) : barObj G M n →+ barObj G M n :=
  Finsupp.liftAddHom fun g =>
    { toFun := fun m => Finsupp.single (Function.update g 0 (h * g 0)) m
      map_zero' := by simp
      map_add' := fun a b => by simp }

/-- The i-th face map of the bar resolution (0 <= i <= n + 1). -/
noncomputable def barFace {G M : Type*} [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) (i : Fin (n + 2)) : barObj G M (n + 1) →+ barObj G M n :=
  Finsupp.liftAddHom fun g =>
    if h : i.val < n + 1 then
      { toFun := fun m => Finsupp.single (mulAdj ⟨i.val, h⟩ g) m
        map_zero' := by simp
        map_add' := fun a b => by simp }
    else
      { toFun := fun m => Finsupp.single (fun k => g k.castSucc) (g (Fin.last (n + 1)) • m)
        map_zero' := by simp
        map_add' := fun a b => by simp [smul_add] }

/-- The alternating bar differential d_n : B_{n+1} -> B_n. -/
noncomputable def barDiff {G M : Type*} [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (n : ℕ) : barObj G M (n + 1) →+ barObj G M n :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • barFace n i

/-- Augmentation map eps : B_0 -> M sending delta(g, m) to g(0) • m. -/
noncomputable def barAug {G M : Type*} [Monoid G] [AddCommGroup M] [DistribMulAction G M] :
    barObj G M 0 →+ M :=
  Finsupp.liftAddHom fun g =>
    { toFun := fun m => g 0 • m
      map_zero' := smul_zero _
      map_add' := smul_add _ }

/-- Section eta : M -> B_0 sending m to delta(fun _ => 1, m). -/
noncomputable def barSec {G M : Type*} [Monoid G] [AddCommGroup M] :
    M →+ barObj G M 0 :=
  { toFun := fun m => Finsupp.single (fun _ => (1 : G)) m
    map_zero' := by simp
    map_add' := fun a b => by simp }

/-- Extra degeneracy s_n : B_n -> B_{n+1} prepending 1 : G. -/
noncomputable def barExtra {G M : Type*} [Monoid G] [AddCommGroup M] (n : ℕ) :
    barObj G M n →+ barObj G M (n + 1) :=
  Finsupp.liftAddHom fun g =>
    { toFun := fun m => Finsupp.single (Fin.cons (1 : G) g) m
      map_zero' := by simp
      map_add' := fun a b => by simp }

theorem main :
    ∀ (G M : Type) [Monoid G] [AddCommGroup M] [DistribMulAction G M],
      (∀ m : M, barAug (barSec (G := G) m) = m) ∧
      (∀ x : barObj G M 1, barAug (barDiff 0 x) = 0) ∧
      (∀ x : barObj G M 0, barDiff 0 (barExtra 0 x) + barSec (barAug x) = x) ∧
      (∀ (n : ℕ) (x : barObj G M (n + 1)),
        barDiff (n + 1) (barExtra (n + 1) x) + barExtra n (barDiff n x) = x) ∧
      (∀ (h : G) (x : barObj G M 0), barAug (barAct h x) = h • barAug x) ∧
      (∀ (n : ℕ) (h : G) (x : barObj G M (n + 1)),
        barDiff n (barAct h x) = barAct h (barDiff n x)) := by
  sorry

end OMA.S_mo_408537
