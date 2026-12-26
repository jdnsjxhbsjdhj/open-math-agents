import Mathlib

/-!
# Formal Scheme Comparison Map, Milnor Exact Sequence, and Mittag-Leffler Criterion (MO 508784)

Source: https://mathoverflow.net/q/508784
Claim location: Question body (Q A): asking when the canonical comparison map
`H^q(𝔛, ℱ) → lim_n H^q(X_n, ℱ_n)` is an isomorphism, injective, or surjective, how this
relates to the Mittag-Leffler condition, and for standard criteria and a counterexample
when Mittag-Leffler fails. (Note: the question writes `\varinjlim_n` for the inverse limit
`\varprojlim_n` of the cohomology of the infinitesimal thickenings `X_n`.)

Given an inverse system `(C, t)` of cochain complexes `C : ℕ → CochainComplex AddCommGrpCat.{u} ℕ`
with degreewise surjective transition maps `t n : C (n + 1) ⟶ C n` (as arises on any affine
cover of a formal scheme from surjective reductions `ℱ_{n+1} ↠ ℱ_n`), write `C_∞` for the
degreewise inverse limit complex (`lim_n C_n`), and for any inverse system `(A, f)` of abelian
groups write `lim A := { a : ∀ n, A n // ∀ n, f n (a (n + 1)) = a n }` and
`lim¹ A := (∀ n, A n) ⧸ range (a ↦ fun n => a n - f n (a (n + 1)))`.

This formalizes:
1. **Degree-0 isomorphism:** `H⁰(C_∞) ≃+ lim_n H⁰(C_n)` unconditionally.
2. **Milnor exact sequence (all degrees `k + 1`):**
   There is a short exact sequence of abelian groups
   `0 → lim¹_n Hᵏ(C_n) → H^{k+1}(C_∞) → lim_n H^{k+1}(C_n) → 0`
   whose right map is the canonical comparison map `comp : H^{k+1}(C_∞) →+ lim_n H^{k+1}(C_n)`.
   In particular, `comp` is always surjective, and is injective (hence bijective) **if and only if**
   `lim¹_n Hᵏ(C_n)` is trivial (`Subsingleton`).
3. **Mittag-Leffler criterion (and surjective-transition corollary):**
   If an inverse system `(A, f)` satisfies the Mittag-Leffler condition
   (`∀ m, ∃ n ≥ m, ∀ k ≥ n, range (f_{k, m}) = range (f_{n, m})`), then `Subsingleton (lim¹ A)`.
   Consequently, if the induced cohomology system `(Hᵏ(C_n))` is Mittag-Leffler (in particular,
   if all transition maps `Hᵏ(C_{n+1}) → Hᵏ(C_n)` are surjective), then the comparison map
   `H^{k+1}(C_∞) →+ lim_n H^{k+1}(C_n)` is bijective.
4. **Explicit non-Mittag-Leffler counterexample:**
   For the degreewise-surjective inverse system `C_n = [ℤ → ℤ / 2ⁿ ℤ]` (with `d_n = Int.cast`,
   `t_n^0 = id`, `t_n^1` = reduction mod `2ⁿ`), we have `H¹(C_n) = 0` for all `n` (so
   `lim_n H¹(C_n)` is trivial), `H⁰(C_n) ≅ 2ⁿ ℤ` fails Mittag-Leffler, and `H¹(C_∞)` is
   nontrivial (`lim¹_n (ℤ, × 2) ≠ 0`, witnessed by `b_n = if 2 ∣ n then 1 else 0`, since
   `2^{2k} ∣ 3 x₀ + 1` fails for large `k`). Hence the comparison map `H¹(C_∞) → lim_n H¹(C_n)`
   is **not** injective.

Note: This formalizes the homological-algebraic engine behind the formal scheme comparison map
(Milnor exact sequence, Mittag-Leffler vanishing, and a concrete counterexample with
degreewise-surjective transitions); it does not construct EGA I formal schemes or prove
EGA III₁ 4.1.7 coherent sheaf cohomology finiteness.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_508784

open CategoryTheory CategoryTheory.Limits

theorem main : (∀ (C : ℕ → CochainComplex AddCommGrpCat.{u} ℕ) (t : ∀ n, C (n + 1) ⟶ C n), (∀ n q, Function.Surjective ((t n).f q)) → let subX : ∀ q : ℕ, AddSubgroup (∀ n, (C n).X q) := fun q => { carrier := { a | ∀ n, (t n).f q (a (n + 1)) = a n }, zero_mem' := fun _ => map_zero _, add_mem' := fun ha hb n => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha n) (hb n)), neg_mem' := fun ha n => (map_neg _ _).trans (congrArg Neg.neg (ha n)) }; let Cinf : CochainComplex AddCommGrpCat.{u} ℕ := { X := fun q => AddCommGrpCat.of (subX q), d := fun p q => AddCommGrpCat.ofHom { toFun := fun a => ⟨fun n => (C n).d p q (a.1 n), fun n => (congrArg (fun k => k (a.1 (n + 1))) ((t n).comm p q)).symm.trans (congrArg ((C n).d p q) (a.2 n))⟩, map_zero' := Subtype.ext (funext fun _ => map_zero _), map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }, shape := fun p q h => (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => Subtype.ext (funext fun n => (congrArg (fun k => k (a.1 n)) ((C n).shape p q h))))), d_comp_d' := fun p q r _ _ => (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => Subtype.ext (funext fun n => (congrArg (fun k => k (a.1 n)) ((C n).d_comp_d p q r))))) }; let limH : ∀ q : ℕ, AddSubgroup (∀ n, (C n).homology q) := fun q => { carrier := { a | ∀ n, HomologicalComplex.homologyMap (t n) q (a (n + 1)) = a n }, zero_mem' := fun _ => map_zero _, add_mem' := fun ha hb n => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha n) (hb n)), neg_mem' := fun ha n => (map_neg _ _).trans (congrArg Neg.neg (ha n)) }; let ΔH : ∀ q : ℕ, (∀ n, (C n).homology q) →+ (∀ n, (C n).homology q) := fun q => { toFun := fun a n => a n - HomologicalComplex.homologyMap (t n) q (a (n + 1)), map_zero' := funext fun _ => (by simp), map_add' := fun _ _ => funext fun _ => (by simp [map_add]; abel) }; let lim1H : ∀ q : ℕ, Type u := fun q => (∀ n, (C n).homology q) ⧸ (ΔH q).range; let proj : ∀ (n : ℕ), Cinf ⟶ C n := fun n => { f := fun q => AddCommGrpCat.ofHom { toFun := fun a => a.1 n, map_zero' := rfl, map_add' := fun _ _ => rfl }, comm' := fun _ _ _ => rfl }; let comp : ∀ q : ℕ, Cinf.homology q →+ AddCommGrpCat.of (limH q) := fun q => { toFun := fun z => ⟨fun n => HomologicalComplex.homologyMap (proj n) q z, fun n => (by have hcomp : proj (n + 1) ≫ t n = proj n := HomologicalComplex.hom_ext _ _ fun r => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => a.2 n); exact congrArg (fun φ => φ z) ((HomologicalComplex.homologyMap_comp (proj (n + 1)) (t n) q).symm.trans (congrArg (fun g => HomologicalComplex.homologyMap g q) hcomp)))⟩, map_zero' := Subtype.ext (funext fun _ => map_zero _), map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }; Nonempty (Cinf.homology 0 ≃+ limH 0) ∧ (∀ k : ℕ, Function.Surjective (comp (k + 1)) ∧ (∃ (ι : lim1H k →+ Cinf.homology (k + 1)), Function.Injective ι ∧ ι.range = (comp (k + 1)).ker) ∧ (Function.Bijective (comp (k + 1)) ↔ Subsingleton (lim1H k)))) ∧ (∀ (A : ℕ → Type u) [∀ n, AddCommGroup (A n)] (f : ∀ n, A (n + 1) →+ A n), let compF : ∀ {m k : ℕ}, m ≤ k → (A k →+ A m) := fun {m k} h => Nat.leRec (AddMonoidHom.id (A m)) (fun {j} _ g => g.comp (f j)) h; (∀ m : ℕ, ∃ n : ℕ, ∃ hmn : m ≤ n, ∀ (k : ℕ) (hmk : m ≤ k), n ≤ k → (compF hmk).range = (compF hmn).range) → ∀ b : ∀ n, A n, ∃ a : ∀ n, A n, ∀ n, a n - f n (a (n + 1)) = b n) ∧ (∃ (C : ℕ → CochainComplex AddCommGrpCat.{0} ℕ) (t : ∀ n, C (n + 1) ⟶ C n), (∀ n q, Function.Surjective ((t n).f q)) ∧ (∀ n, Subsingleton ((C n).homology 1)) ∧ ¬ Subsingleton ((let subX : ∀ q : ℕ, AddSubgroup (∀ n, (C n).X q) := fun q => { carrier := { a | ∀ n, (t n).f q (a (n + 1)) = a n }, zero_mem' := fun _ => map_zero _, add_mem' := fun ha hb n => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha n) (hb n)), neg_mem' := fun ha n => (map_neg _ _).trans (congrArg Neg.neg (ha n)) }; let Cinf : CochainComplex AddCommGrpCat.{0} ℕ := { X := fun q => AddCommGrpCat.of (subX q), d := fun p q => AddCommGrpCat.ofHom { toFun := fun a => ⟨fun n => (C n).d p q (a.1 n), fun n => (congrArg (fun k => k (a.1 (n + 1))) ((t n).comm p q)).symm.trans (congrArg ((C n).d p q) (a.2 n))⟩, map_zero' := Subtype.ext (funext fun _ => map_zero _), map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) }, shape := fun p q h => (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => Subtype.ext (funext fun n => (congrArg (fun k => k (a.1 n)) ((C n).shape p q h))))), d_comp_d' := fun p q r _ _ => (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => Subtype.ext (funext fun n => (congrArg (fun k => k (a.1 n)) ((C n).d_comp_d p q r))))) }; Cinf.homology 1))) := by sorry

end OMA.S_mo_508784
