import OMAStatements.S_zariski_closure_context_free
import Mathlib

/-!
# Computing the linear Zariski closure of a context-free matrix language

Credit: @mjkang-estrella

Problem from Benalioua, Lhote and Reynier, SAMSA 2026
(https://samsa-workshop.github.io/2026/), formalized by @nlhoahiep.
Thanks to @Harry-Jing's Left to Solve notes of 2026-12-24 for the
multilinearity, context monoid, and invertible case discussion.

This is a positive solution, including arbitrary singular matrices.
We enumerate finite lists spanning irreducible families of outputs.
A successful list of lists is recognized by checking closure under
the grammar productions. The main issue is proving the search stops.

* Powers of a rational linear operator along sufficiently late
  progressions with a common step are irreducible for finite covers
  by subspaces. We prove this using exterior powers, a torsion bound,
  and a minimum-dimension refinement of a cover of a tail.
* Use patterns of constant factors and such progressions. For units,
  take the span H of a maximal-dimensional pattern spanning 1.
  It is an algebra normalized by the units of the monoid. Their
  powers of the chosen exponent lie in H, even in the group they
  generate. A polynomial test coming from a telescoping difference
  of powers, nonzero at the identity, gives a finite coset cover.
* On a long path there are same-state cuts with consecutive factors
  P,g,Q such that P,Q,PgQ,QP have the same rank. This uses a finite
  rank obstruction to large triangular arrays of nonzero minors.
  A second finite rank argument selects an anchor E,A,B from a
  fixed finite set, with EPAE and EBQE retaining that rank.
  Restrict EPA, EPgQ, EBQ to the image of E, where they are units.
  Solve the sandwich equation there and lift a pattern back to
  replace g, preserving PgQ. This shortens even paths in which
  every factor is singular.
* Allow one step for any of the resulting finitely many patterns.
  A long branch of a tree can then be shortened at any concrete
  realization, using spans. Irreducibility turns the resulting finite
  covers back into single-span inclusions. This proves termination
  without needing to compute the anchors or a size bound.
* We formalize the search itself, including primitive recursive
  arithmetic with Mathlib's denumerable coding of the rationals.
-/

namespace OMA.S_zariski_closure_context_free
namespace Compression
noncomputable section
open scoped Classical
open Finset Module Submodule

/-! A uniform exponent for periodic subspaces over the rationals. -/

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

open Polynomial in
theorem order_bound (T : End ℚ V) {p a : ℕ} (hp : Nat.Prime p)
    (h : orderOf T = p ^ (a+1)) : p ^ (a+1) ≤ 2 * finrank ℚ V := by
  let f := cyclotomic (p ^ (a+1)) ℚ
  have hd : f ∣ minpoly ℚ T := by
    by_contra hnd
    have hh := (cyclotomic.irreducible_rat (pow_pos hp.pos (a+1))).coprime_iff_not_dvd.mpr hnd
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hm : minpoly ℚ T ∣ f * (X ^ (p ^ a) - 1) := by
      unfold f
      rw [cyclotomic_prime_pow_mul_X_pow_sub_one]
      exact minpoly.dvd _ _ (by simp [← h, pow_orderOf_eq_one])
    obtain ⟨q,hq⟩ := hh.symm.dvd_of_dvd_mul_left hm
    have hv : T ^ (p ^ a) = 1 := by
      have hq' := congrArg (aeval T) hq
      simpa [minpoly.aeval,sub_eq_zero] using hq'
    have hk := orderOf_dvd_iff_pow_eq_one.mpr hv
    rw [h] at hk
    exact (not_le.mpr (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self a)))
      (Nat.le_of_dvd (pow_pos hp.pos a) hk)
  have hdim := natDegree_le_of_dvd (hd.trans T.minpoly_dvd_charpoly) T.charpoly_monic.ne_zero
  rw [LinearMap.charpoly_natDegree, show f = _ from rfl, natDegree_cyclotomic,
    Nat.totient_prime_pow_succ hp] at hdim
  rw [pow_succ]
  have hm := Nat.mul_le_mul_left (p^a) (show p ≤ 2*(p-1) by have := hp.two_le; omega)
  nlinarith

def stepD (m : ℕ) := (2*m+1).factorial

theorem stepD_pos (m : ℕ) : 0 < stepD m := Nat.factorial_pos _

theorem torsion {m : ℕ} (hm : finrank ℚ V ≤ m) (T : End ℚ V)
    {k : ℕ} (hk : 0 < k) (he : T ^ k = 1) : T ^ stepD m = 1 := by
  have ho : orderOf T ≠ 0 := by
    have h := orderOf_dvd_iff_pow_eq_one.mpr he
    intro hzero; rw [hzero,zero_dvd_iff] at h; exact hk.ne' h
  rw [← orderOf_dvd_iff_pow_eq_one, ← Nat.factorization_le_iff_dvd ho (stepD_pos m).ne']
  intro p
  by_cases hp : Nat.Prime p
  · apply (hp.pow_dvd_iff_le_factorization (stepD_pos m).ne').mp
    have hd := Nat.ordProj_dvd (orderOf T) p
    generalize (orderOf T).factorization p = a at *
    cases a with
    | zero => simp
    | succ a =>
      have h := order_bound _ hp (orderOf_pow_orderOf_div ho hd)
      exact Nat.dvd_factorial (pow_pos hp.pos _) (by omega)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem scalar_power {m : ℕ} (hm : finrank ℚ V ≤ m) (T : End ℚ V)
    {k : ℕ} (hk : 0 < k) {c : ℚ} (hc : c ≠ 0) (he : T ^ k = c • (1 : End ℚ V)) :
    ∃ b : ℚ, b ≠ 0 ∧ T ^ (stepD m * stepD m) = b • (1 : End ℚ V) := by
  by_cases ht : finrank ℚ V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp ht
    exact ⟨1,one_ne_zero,Subsingleton.elim _ _⟩
  let d := finrank ℚ V
  have hdet : T.det ^ k = c ^ d := by
    simpa [LinearMap.det_smul,d] using congrArg (fun t : End ℚ V => t.det) he
  have hd : T.det ≠ 0 := by
    intro hz
    apply pow_ne_zero d hc
    rw [← hdet,hz,zero_pow hk.ne']
  have hpow : (T.det⁻¹ • T ^ d) ^ k = 1 := by
    rw [smul_pow, inv_pow, hdet, ← pow_mul, Nat.mul_comm, pow_mul, he, smul_pow, one_pow,
      inv_smul_smul₀ (pow_ne_zero _ hc)]
  have hT := torsion hm _ hk hpow
  rw [smul_pow, inv_pow, inv_smul_eq_iff₀ (pow_ne_zero _ hd), ← pow_mul] at hT
  obtain ⟨b,hb⟩ : d ∣ stepD m := Nat.dvd_factorial (Nat.pos_of_ne_zero ht) (by unfold d; omega)
  refine ⟨(T.det ^ stepD m)^b,by positivity,?_⟩
  rw [show stepD m * stepD m = d * stepD m * b by
    conv_lhs => lhs; rw [hb]
    ring, pow_mul, hT, smul_pow, one_pow]

end

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem line_period {m : ℕ} (hm : finrank ℚ V ≤ m)
    (T : End ℚ V) {x : V} {k : ℕ} (hk : 0 < k) {c : ℚ} (hc : c ≠ 0)
    (he : (T ^ k) x = c • x) :
    ∃ b : ℚ, b ≠ 0 ∧ (T ^ (stepD m * stepD m)) x = b • x := by
  let W := LinearMap.ker (T ^ k - c • (1 : End ℚ V))
  have hw (y : V) : y ∈ W ↔ (T ^ k) y = c • y := by
    simp [W,LinearMap.mem_ker,sub_eq_zero]
  have ht (y : V) (hy : y ∈ W) : T y ∈ W := by
    rw [hw] at hy ⊢
    rw [← End.mul_apply, ← pow_succ, pow_succ', End.mul_apply,hy,map_smul]
  let S : End ℚ W := T.restrict ht
  have hpow (j : ℕ) (y : W) : ((S ^ j) y : V) = (T ^ j) y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ', End.mul_apply, End.mul_apply, show ∀ z : W, (S z : V) = T z from
        fun _ => rfl, ih]
  have hS : S ^ k = c • (1 : End ℚ W) := by
    apply LinearMap.ext; intro y; apply Subtype.ext
    rw [hpow]
    exact (hw _).mp y.property
  obtain ⟨b,hb,hb'⟩ := scalar_power (W.finrank_le.trans hm) S hk hc hS
  exact ⟨b,hb,by simpa [hb'] using (hpow (stepD m * stepD m) ⟨x,(hw x).mpr he⟩).symm⟩

omit [FiniteDimensional ℚ V] in
theorem coord_det {ι : Type} [Fintype ι] [DecidableEq ι] (e : Basis ι ℚ V)
    (v : V) (i : ι) : e.det (Function.update e i v) = e.repr v i := by
  have h := e.det_smul_mk_coord_eq_det_update e.linearIndependent e.span_eq.ge i
  have he : Basis.mk e.linearIndependent e.span_eq.ge = e := by
    ext j; simp [Basis.coe_mk]
  rw [he,e.det_self,one_smul] at h
  exact (congrArg (fun f : V →ₗ[ℚ] ℚ => f v) h).symm

abbrev Forms (V : Type) [AddCommGroup V] [Module ℚ V] (r : ℕ) :=
  MultilinearMap ℚ (fun _ : Fin r => Dual ℚ V) ℚ

def formBound (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :=
  (range (finrank ℚ V + 1)).sup (fun r => finrank ℚ (Forms V r))

def periodD (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :=
  stepD (formBound V) * stepD (formBound V)

theorem periodD_pos (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :
    0 < periodD V := Nat.mul_pos (stepD_pos _) (stepD_pos _)

def shiftForm {r : ℕ} (T : End ℚ V) : End ℚ (Forms V r) :=
  MultilinearMap.compLinearMapₗ (fun _ => T.dualMap)

omit [FiniteDimensional ℚ V] in
theorem shiftForm_pow {r : ℕ} (T : End ℚ V) (k : ℕ) (f : Forms V r)
    (a : Fin r → Dual ℚ V) :
    ((shiftForm T ^ k) f) a = f (fun i => (a i).comp (T ^ k)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',End.mul_apply]
    change ((shiftForm T ^ k) f) (fun i => (a i).comp T) = _
    rw [ih,pow_succ']
    rfl

def vol (W : Submodule ℚ V) {r : ℕ} (e : Basis (Fin r) ℚ (Dual ℚ W)) : Forms V r :=
  e.det.toMultilinearMap.compLinearMap (fun _ => W.subtype.dualMap)

omit [FiniteDimensional ℚ V] in
theorem vol_zero (W : Submodule ℚ V) {r : ℕ} (e : Basis (Fin r) ℚ (Dual ℚ W))
    (u : Dual ℚ V) (hu : ∀ a : Fin r → Dual ℚ V, ∀ i, a i = u → vol W e a = 0) :
    W ≤ u.ker := by
  have hs := LinearMap.dualMap_surjective_of_injective W.injective_subtype
  choose g hg using fun i => hs (e i)
  have hh : W.subtype.dualMap u = 0 := by
    apply e.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply,← coord_det]
    have h := hu (Function.update g i u) i (Function.update_self _ _ _)
    change e.det (fun j => W.subtype.dualMap (Function.update g i u j)) = 0 at h
    convert h using 2
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [hji,hg]
  intro x hx
  exact congrArg (fun f : Dual ℚ W => f ⟨x,hx⟩) hh

theorem uniform_period (T : End ℚ V) {k : ℕ} (hk : 0 < k)
    (W : Submodule ℚ V) (h : W.map (T ^ k) = W) :
    W.map (T ^ periodD V) = W := by
  let r := finrank ℚ (Dual ℚ W)
  let e := finBasis ℚ (Dual ℚ W)
  have hr : r ≤ finrank ℚ V := by simpa [r] using W.finrank_le
  have hm : finrank ℚ (Forms V r) ≤ formBound V :=
    Finset.le_sup (f := fun i => finrank ℚ (Forms V i)) (mem_range.mpr (Nat.lt_succ_of_le hr))
  let A : End ℚ W := (T ^ k).restrict (show ∀ x ∈ W, (T ^ k) x ∈ W by
    intro x hx; exact h ▸ (show (T ^ k) x ∈ W.map (T ^ k) from ⟨x,hx,rfl⟩))
  have hsurj : Function.Surjective A := by
    intro x
    have hmem : (x : V) ∈ W.map (T ^ k) := h.symm ▸ x.property
    obtain ⟨y,hy,he⟩ := hmem
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  have hi := LinearMap.dualMap_injective_of_surjective hsurj
  have hb := LinearMap.injective_iff_surjective.mp hi
  have hdet : A.dualMap.det ≠ 0 :=
    (LinearEquiv.ofBijective _ ⟨hi,hb⟩).isUnit_det'.ne_zero
  have he : (shiftForm T ^ k) (vol W e) = A.dualMap.det • vol W e := by
    ext a
    rw [shiftForm_pow]
    exact e.det_comp A.dualMap (fun i => W.subtype.dualMap (a i))
  obtain ⟨b,hb,hline⟩ := line_period hm (shiftForm T) hk hdet he
  suffices hle : W ≤ W.map (T ^ periodD V) from
    (eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle)
      (finrank_map_le _ _))).symm
  intro x hx
  by_contra hn
  obtain ⟨u,hu,hker⟩ := exists_le_ker_of_notMem hn
  apply hu
  suffices hzero : W ≤ u.ker from hzero hx
  apply vol_zero W e
  intro a i hi
  apply (mul_eq_zero.mp (show b * vol W e a = 0 from ?_)).resolve_left hb
  change (b • vol W e) a = 0
  rw [← hline,shiftForm_pow]
  change e.det.toMultilinearMap _ = 0
  apply MultilinearMap.map_coord_zero _ i
  dsimp only
  rw [hi]
  apply LinearMap.ext
  intro y
  exact hker (show (T ^ periodD V) y ∈ W.map (T ^ periodD V) from ⟨_,y.property,rfl⟩)

end

/-! Progressions under a fixed linear operator. -/

def Whole {V : Type} [AddCommGroup V] [Module ℚ V] (S : Set V) : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : ι → Submodule ℚ V),
    (∀ x ∈ S, ∃ i, x ∈ U i) → ∃ i, ∀ x ∈ S, x ∈ U i

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

def tails (f : ℕ → V) (n : ℕ) := span ℚ (Set.range (fun m => f (n+m)))

def heads (f : ℕ → V) (n : ℕ) := span ℚ (f '' Set.Iio n)

omit [FiniteDimensional ℚ V] in
theorem tail_down (f : ℕ → V) (n : ℕ) : tails f (n+1) ≤ tails f n := by
  apply span_mono
  rintro _ ⟨m,rfl⟩
  exact ⟨1+m,by simp [Nat.add_assoc]⟩

omit [FiniteDimensional ℚ V] in
theorem tail_next (T : End ℚ V) {f : ℕ → V} (hf : ∀ n, f (n+1) = T (f n)) (n : ℕ) :
    tails f (n+1) = (tails f n).map T := by
  unfold tails
  rw [Submodule.map_span,← Set.range_comp]
  congr 2
  ext k
  simp [← hf, show n+1+k = n+k+1 by omega]

theorem tail_stable (T : End ℚ V) {f : ℕ → V} (hf : ∀ n, f (n+1) = T (f n))
    (m : ℕ) (hm : finrank ℚ V ≤ m) (k : ℕ) :
    tails f (m+k) = tails f m := by
  have he (n : ℕ) (h : tails f (n+1) ≠ tails f n) :
      finrank ℚ (tails f (n+1)) + (n+1) ≤ finrank ℚ V := by
    induction n with
    | zero =>
      have hx := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (tail_down f 0) h)
      have hh := (tails f 0).finrank_le
      omega
    | succ n ih =>
      have hh := ih (by
        intro hx
        apply h
        rw [tail_next T hf (n+1), hx, ← tail_next T hf, hx])
      have hx := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (tail_down f (n+1)) h)
      omega
  have hx (n : ℕ) (hn : m ≤ n) : tails f (n+1) = tails f n := by
    by_contra h
    have := he n h
    omega
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, hx _ (by omega),ih]

theorem head_bound (T : End ℚ V) {f : ℕ → V} (hf : ∀ n, f (n+1) = T (f n)) (k : ℕ) :
    f k ∈ heads f (finrank ℚ V + 1) := by
  have he : ∃ i ≤ finrank ℚ V, f i ∈ heads f i := by
    by_contra! hn
    have h (i : ℕ) (hi : i ≤ finrank ℚ V + 1) : i ≤ finrank ℚ (heads f i) := by
      induction i with
      | zero => omega
      | succ i ih =>
        have hh := ih (by omega)
        have hlt : heads f i < heads f (i+1) := by
          apply lt_of_le_of_ne (span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega))))
          intro h
          change heads f i = heads f (i+1) at h
          apply hn i (by omega)
          rw [h]
          exact subset_span ⟨i,by simp,rfl⟩
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
    exact (Nat.not_succ_le_self _) ((h _ le_rfl).trans (heads f _).finrank_le)
  obtain ⟨i,hi,hmem⟩ := he
  have hall (j : ℕ) (hj : j ≤ i) : f j ∈ heads f i := by
    rcases hj.eq_or_lt with rfl|h
    · exact hmem
    · exact subset_span ⟨_,h,rfl⟩
  have hstep : heads f i ≤ (heads f i).comap T := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change T (f j) ∈ heads f i
    rw [← hf]
    exact hall _ (show j < i from hj)
  have hk : f k ∈ heads f i := by
    induction k with
    | zero => exact hall _ (Nat.zero_le _)
    | succ k ih => rw [hf]; exact hstep ih
  exact (show heads f i ≤ heads f (finrank ℚ V + 1) from
    span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega)))) hk

omit [FiniteDimensional ℚ V] in
theorem iterate_orbit (T : End ℚ V) {f : ℕ → V} (hf : ∀ n, f (n+1) = T (f n))
    (n j : ℕ) : f (n+j) = (T^j) (f n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,hf,ih,pow_succ',End.mul_apply]

theorem same_shift (S : End ℚ V) {j k : ℕ} (hjk : j ≠ k)
    (U W : Submodule ℚ V) (h₁ : U = W.map ((S ^ periodD V)^j))
    (h₂ : U = W.map ((S ^ periodD V)^k)) :
    U.map (S ^ periodD V) = U := by
  wlog h : j < k generalizing j k
  · exact this hjk.symm h₂ h₁ (by omega)
  apply uniform_period S (k := periodD V * (k-j)) (Nat.mul_pos (periodD_pos _) (by omega))
  rw [pow_mul]
  calc
    _ = (W.map ((S ^ periodD V)^j)).map ((S ^ periodD V)^(k-j)) := by rw [← h₁]
    _ = W.map ((S ^ periodD V)^k) := by
      rw [← Submodule.map_comp, ← End.mul_eq_comp, ← pow_add, Nat.sub_add_cancel h.le]
    _ = _ := h₂.symm

end

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem eventual_piece (S : End ℚ V) {f : ℕ → V}
    (hf : ∀ n, f (n+1) = (S ^ periodD V) (f n))
    {ι : Type} [Fintype ι] (U : ι → Submodule ℚ V)
    (hu : ∃ m, ∀ n ≥ m, ∃ i, f n ∈ U i) :
    ∃ i m, ∀ n ≥ m, f n ∈ U i := by
  let T := S ^ periodD V
  let P := fun d : ℕ => ∃ (J : Type) (_ : Fintype J) (W : J → Submodule ℚ V),
    (∀ j, finrank ℚ (W j) ≤ d) ∧ (∀ j, ∃ i, W j ≤ U i) ∧
      ∃ m, ∀ n ≥ m, ∃ j, f n ∈ W j
  have hh : ∃ d, P d := ⟨finrank ℚ V,ι,inferInstance,U,fun i => (U i).finrank_le,
    fun i => ⟨i,le_rfl⟩,hu⟩
  let d := Nat.find hh
  obtain ⟨J,fj,W,hW,hsub,m,hm⟩ := Nat.find_spec hh
  let N := Fintype.card J
  let I := Fin (N+1)
  let Y := J × J × {t : I × I // t.1 ≠ t.2}
  let R := fun (t : Y) => W t.1 ⊓ (W t.2.1).map (T^t.2.2.val.1.val) ⊓
    (W t.2.1).map (T^t.2.2.val.2.val)
  let Z := {t : Y // ∃ n, f n ∈ R t}
  have hcov (n : ℕ) (hn : m+N ≤ n) : ∃ z : Z, f n ∈ R z.val := by
    obtain ⟨i,hi⟩ := hm n (by omega)
    choose a ha using fun j : I => hm (n-j.val) (by have := j.isLt; omega)
    obtain ⟨j,k,hjk,he⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by
      change N < Fintype.card (Fin (N+1))
      simp)
    have hback (l : I) : f n ∈ (W (a l)).map (T^l.val) :=
      ⟨_,ha l,by rw [← iterate_orbit T hf, Nat.sub_add_cancel (by have := l.isLt; omega)]⟩
    let y : Y := (i,a j,⟨(j,k),hjk⟩)
    have hmem : f n ∈ R y := ⟨⟨hi,hback j⟩,by change f n ∈ (W (a j)).map (T^k.val); rw [he]; exact hback k⟩
    exact ⟨⟨y,n,hmem⟩,hmem⟩
  have hlt : ∃ z : Z, d ≤ finrank ℚ (R z.val) := by
    by_contra! hno
    obtain ⟨z,_⟩ := hcov (m+N) le_rfl
    have hpos : 0 < d := Nat.zero_lt_of_lt (hno z)
    have hP : P (d-1) := by
      refine ⟨Z,inferInstance,fun z => R z.val,fun z => Nat.le_sub_one_of_lt (hno z),?_,m+N,hcov⟩
      intro z
      obtain ⟨i,hi⟩ := hsub z.val.1
      exact ⟨i,le_trans (inf_le_left.trans inf_le_left) hi⟩
    have h := Nat.find_min' hh hP
    change d ≤ _ at h
    omega
  obtain ⟨⟨⟨i,j,⟨⟨a,b⟩,hab⟩⟩,n,hn⟩,hd⟩ := hlt
  let W' := W i ⊓ (W j).map (T^a.val) ⊓ (W j).map (T^b.val)
  change d ≤ finrank ℚ W' at hd
  have eq {B : Submodule ℚ V} (hl : W' ≤ B) (hB : finrank ℚ B ≤ d) : W' = B :=
    eq_of_le_of_finrank_eq hl (le_antisymm (finrank_mono hl) (hB.trans hd))
  have he : W'.map T = W' := same_shift S (j := a.val) (k := b.val)
    (fun he => hab (Fin.ext he)) W' (W j)
    (eq (inf_le_left.trans inf_le_right) ((finrank_map_le _ _).trans (hW j)))
    (eq inf_le_right ((finrank_map_le _ _).trans (hW j)))
  obtain ⟨i',hi'⟩ := hsub i
  refine ⟨i',n,?_⟩
  intro l hl
  apply hi'
  apply (show W' ≤ W i from inf_le_left.trans inf_le_left)
  induction l,hl using Nat.le_induction with
  | base => exact hn
  | succ k _ ih =>
    rw [hf]
    exact he ▸ (show T (f k) ∈ W'.map T from ⟨_,ih,rfl⟩)

theorem orbit_whole (S : End ℚ V) {f : ℕ → V}
    (hf : ∀ n, f (n+1) = (S ^ periodD V) (f n))
    {m : ℕ} (hm : finrank ℚ V ≤ m) :
    Whole (Set.range fun k => f (m+k)) := by
  intro ι fi U hu
  obtain ⟨i,n,hi⟩ := eventual_piece S hf U ⟨m,fun l hl =>
    hu _ ⟨l-m,by simp [Nat.add_sub_of_le hl]⟩⟩
  have hsub : tails f (m+n) ≤ U i := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hi _ (by omega)
  rw [tail_stable _ hf m hm n] at hsub
  exact ⟨i,fun _ hx => hsub (subset_span hx)⟩

end

/-! A finite-rank test is a finite sum of separated functions.
These tests give both finite lists of witnesses and bounds on
triangular arrays. -/

def Sep {X Y : Type} (f : X → Y → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : X → ι → ℚ) (b : Y → ι → ℚ),
    ∀ x y, f x y = ∑ i, a x i * b y i

section
variable {X Y : Type} {f g : X → Y → ℚ}

theorem Sep.left (u : X → ℚ) : Sep (fun x (_ : Y) => u x) :=
  ⟨Unit,inferInstance,fun x _ => u x,fun _ _ => 1,by simp⟩

theorem Sep.right (u : Y → ℚ) : Sep (fun (_ : X) y => u y) :=
  ⟨Unit,inferInstance,fun _ _ => 1,fun y _ => u y,by simp⟩

theorem Sep.const (c : ℚ) : Sep (fun (_ : X) (_ : Y) => c) := Sep.left _

theorem Sep.add (hf : Sep f) (hg : Sep g) : Sep (fun x y => f x y + g x y) := by
  obtain ⟨I,fi,a,b,h⟩ := hf
  obtain ⟨J,fj,c,d,k⟩ := hg
  exact ⟨I ⊕ J,inferInstance,fun x => Sum.elim (a x) (c x),fun y => Sum.elim (b y) (d y),
    by simp [Fintype.sum_sum_type,h,k]⟩

theorem Sep.mul (hf : Sep f) (hg : Sep g) : Sep (fun x y => f x y * g x y) := by
  obtain ⟨I,fi,a,b,h⟩ := hf
  obtain ⟨J,fj,c,d,k⟩ := hg
  refine ⟨I × J,inferInstance,fun x i => a x i.1 * c x i.2,fun y i => b y i.1 * d y i.2,?_⟩
  intro x y
  dsimp only
  rw [h,k,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Sep.sub (hf : Sep f) (hg : Sep g) : Sep (fun x y => f x y - g x y) := by
  simpa [sub_eq_add_neg] using hf.add ((Sep.const (-1)).mul hg)

theorem Sep.sum {ι : Type} (s : Finset ι) (f : X → Y → ι → ℚ)
    (h : ∀ i, Sep fun x y => f x y i) : Sep (fun x y => ∑ i ∈ s, f x y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Sep.const (X := X) (Y := Y) 0)
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem Sep.prod {ι : Type} (s : Finset ι) (f : X → Y → ι → ℚ)
    (h : ∀ i, Sep fun x y => f x y i) : Sep (fun x y => ∏ i ∈ s, f x y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Sep.const (X := X) (Y := Y) 1)
  | @insert i s hi ih => simpa only [prod_insert hi] using (h i).mul ih

theorem Sep.det {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : X → Y → Matrix ι ι ℚ) (h : ∀ i j, Sep fun x y => M x y i j) :
    Sep (fun x y => (M x y).det) := by
  simp only [Matrix.det_apply']
  apply Sep.sum
  intro σ
  exact (Sep.const _).mul (Sep.prod _ _ fun i => h (σ i) i)

theorem Sep.linearize (hf : Sep f) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (_ : FiniteDimensional ℚ W)
      (a : X → W) (b : Y → Dual ℚ W), ∀ x y, f x y = b y (a x) := by
  obtain ⟨I,fi,a,b,h⟩ := hf
  exact ⟨I → ℚ,inferInstance,inferInstance,inferInstance,a,fun y =>
    { toFun := fun z => ∑ i, z i * b y i
      map_add' := by simp [add_mul,sum_add_distrib]
      map_smul' := by simp [mul_sum,mul_assoc] },h⟩

theorem finite_sample {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (a : X → W) : ∃ l : Finset X, ∀ x, a x ∈ span ℚ (a '' (l : Set X)) := by
  obtain ⟨s,hs,he⟩ := (fg_span_iff_fg_span_finset_subset (R := ℚ) (Set.range a)).mp
    (IsNoetherian.noetherian _)
  choose b hb using fun x : s => hs x.property
  refine ⟨univ.image b,fun x => ?_⟩
  have h : (s : Set W) ⊆ a '' ((univ.image b : Finset X) : Set X) := by
    intro y hy
    exact ⟨_,mem_image_of_mem b (mem_univ ⟨y,hy⟩),hb ⟨y,hy⟩⟩
  exact span_mono h (he ▸ (show a x ∈ span ℚ (Set.range a) from subset_span ⟨x,rfl⟩))

theorem Sep.sample (hf : Sep f) :
    ∃ l : Finset X, ∀ x y, f x y ≠ 0 → ∃ z ∈ l, f z y ≠ 0 := by
  obtain ⟨W,_,_,_,a,b,h⟩ := hf.linearize
  obtain ⟨l,hl⟩ := finite_sample a
  refine ⟨l,?_⟩
  intro x y hxy
  by_contra! hn
  have hle : span ℚ (a '' (l : Set X)) ≤ (b y).ker := by
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact (h z y).symm.trans (hn z hz)
  exact hxy ((h x y).trans (hle (hl x)))

theorem Sep.triangle (hf : Sep f) :
    ∃ n : ℕ, ∀ (x : Fin n → X) (y : Fin n → Y), (∀ i, f (x i) (y i) ≠ 0) →
      ∃ i j, i < j ∧ f (x j) (y i) ≠ 0 := by
  obtain ⟨W,_,_,_,a,b,h⟩ := hf.linearize
  refine ⟨finrank ℚ W + 1,?_⟩
  intro x y hd
  by_contra! hn
  have hh : LinearIndependent ℚ (fun i => a (x i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    by_contra hne
    let s := univ.filter (fun j => g j ≠ 0)
    have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
    let j := s.min' hs
    have hj : g j ≠ 0 := (mem_filter.mp (s.min'_mem hs)).2
    have he := congrArg (b (y j)) hg
    rw [map_sum,map_zero,sum_eq_single j] at he
    · rw [map_smul,smul_eq_mul,← h] at he
      exact (mul_ne_zero hj (hd j)) he
    · intro k _ hkj
      by_cases hk : g k = 0
      · simp [hk]
      have hjk : j < k := lt_of_le_of_ne
        (s.min'_le k (mem_filter.mpr ⟨mem_univ _,hk⟩)) (Ne.symm hkj)
      rw [map_smul,← h,hn j k hjk,smul_zero]
    · simp
  have hh' := hh.fintype_card_le_finrank
  simp at hh'

end

section
variable {X Y V W Z : Type}
variable [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup Z] [Module ℚ Z]

def Weak (f : X → Y → V) := ∀ l : Dual ℚ V, Sep fun x y => l (f x y)

theorem Weak.left (u : X → V) : Weak (fun x (_ : Y) => u x) :=
  fun l => Sep.left (fun x => l (u x))

theorem Weak.right (u : Y → V) : Weak (fun (_ : X) y => u y) :=
  fun l => Sep.right (fun y => l (u y))

theorem Weak.const (c : V) : Weak (fun (_ : X) (_ : Y) => c) := Weak.left _

theorem Weak.add {a b : X → Y → V} (ha : Weak a) (hb : Weak b) :
    Weak (fun x y => a x y + b x y) := by
  intro l
  simp only [map_add]
  exact (ha l).add (hb l)

theorem Weak.sub {a b : X → Y → V} (ha : Weak a) (hb : Weak b) :
    Weak (fun x y => a x y - b x y) := by
  intro l
  simp only [map_sub]
  exact (ha l).sub (hb l)

theorem Weak.linear (L : V →ₗ[ℚ] W) {a : X → Y → V} (ha : Weak a) :
    Weak (fun x y => L (a x y)) := fun l => ha (l.comp L)

theorem Weak.bilin [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] W →ₗ[ℚ] Z)
    {a : X → Y → V} {b : X → Y → W} (ha : Weak a) (hb : Weak b) :
    Weak (fun x y => B (a x y) (b x y)) := by
  intro l
  let e := finBasis ℚ V
  have h (x : X) (y : Y) : l (B (a x y) (b x y)) =
      ∑ i, e.repr (a x y) i * l (B (e i) (b x y)) := by
    conv => lhs; rw [← e.sum_repr (a x y)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only [h]
  exact Sep.sum _ _ fun i => (ha (e.coord i)).mul (hb (l.comp (B (e i))))

theorem Weak.mul {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    {a b : X → Y → A} (ha : Weak a) (hb : Weak b) :
    Weak (fun x y => a x y * b x y) := Weak.bilin (LinearMap.mul ℚ A) ha hb

theorem Weak.comp [FiniteDimensional ℚ W] [FiniteDimensional ℚ Z]
    {a : X → Y → W →ₗ[ℚ] Z} {b : X → Y → V →ₗ[ℚ] W} (ha : Weak a) (hb : Weak b) :
    Weak (fun x y => (a x y).comp (b x y)) := Weak.bilin (LinearMap.llcomp ℚ V W Z) ha hb

theorem Weak.eval {a : X → Y → V →ₗ[ℚ] W} (ha : Weak a) (v : V) :
    Weak (fun x y => a x y v) := Weak.linear (LinearMap.applyₗ (R := ℚ) (M₂ := W) v) ha

theorem Weak.lift {a : X → Y → V →ₗ[ℚ] W} [FiniteDimensional ℚ V]
    (ha : ∀ v, Weak (fun x y => a x y v)) : Weak a := by
  intro l
  let e := finBasis ℚ V
  let L (i : Fin (finrank ℚ V)) : W →ₗ[ℚ] (V →ₗ[ℚ] W) :=
    { toFun := fun w => (e.coord i).smulRight w
      map_add' := by intros; ext; simp [smul_add]
      map_smul' := by intros; ext; simp only [LinearMap.smulRight_apply,LinearMap.smul_apply,RingHom.id_apply]; exact smul_comm _ _ _ }
  have h (x : X) (y : Y) : l (a x y) =
      ∑ i, l (L i (a x y (e i))) := by
    rw [← map_sum]
    congr 1
    ext v
    conv => lhs; rw [← e.sum_repr v]
    simp only [map_sum,LinearMap.sum_apply,map_smul,L,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smulRight_apply,Basis.coord_apply]
  simp only [h]
  exact Sep.sum _ _ fun i => ha (e i) (l.comp (L i))

theorem Weak.pow {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    {a : X → Y → A} (ha : Weak a) (n : ℕ) : Weak (fun x y => a x y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Weak.const _
  | succ n ih => simp only [pow_succ]; exact ih.mul ha

theorem Weak.det [FiniteDimensional ℚ V] {a : X → Y → End ℚ V}
    (ha : Weak a) : Sep fun x y => LinearMap.det (a x y) := by
  let e := finBasis ℚ V
  simp only [← LinearMap.det_toMatrix e]
  apply Sep.det
  intro i j
  simp only [LinearMap.toMatrix_apply]
  exact ha.eval (e j) (e.coord i)

end

/-! Detecting fixed subspaces among subspaces of period dividing D.
The test is polynomial even though it detects *equality* on this locus.
We telescope the difference of powers at the off-diagonal block. -/

section
variable {V : Type} [AddCommGroup V] [Module ℚ V]

def diffP (P T : End ℚ V) : ℕ → End ℚ (End ℚ V)
  | 0 => 0
  | n+1 => LinearMap.mulLeft ℚ T * diffP P T n + LinearMap.mulRight ℚ ((P*T)^n * P)

def block (P T : End ℚ V) (D : ℕ) : End ℚ (End ℚ V) :=
  1 + LinearMap.mulLeft ℚ (1-P) * (diffP P T D - LinearMap.mulRight ℚ P)

theorem diffP_step (P T U : End ℚ V) (n : ℕ) :
    diffP P T (n+1) U = T * diffP P T n U + U * ((P*T)^n * P) := rfl

theorem diffP_one (P U : End ℚ V) (hp : P * P = P) (n : ℕ) :
    diffP P 1 n U = n • (U * P) := by
  have h (m : ℕ) : P^m * P = P := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_assoc,ih,hp]
  induction n with
  | zero => simp [diffP]
  | succ n ih => rw [diffP_step,one_mul,mul_one,h,ih,succ_nsmul]

theorem diffP_off (P T : End ℚ V) (hp : P * P = P) (n : ℕ) :
    diffP P T n ((1-P)*T*P) = T^n * P - (P*T)^n * P := by
  have h (m : ℕ) : P * ((P*T)^m * P) = (P*T)^m * P := by
    cases m with
    | zero => simp [hp]
    | succ m => rw [pow_succ',← mul_assoc,← mul_assoc,← mul_assoc,hp]
  induction n with
  | zero => simp [diffP]
  | succ n ih =>
    rw [diffP_step,ih,pow_succ' T,pow_succ' (P*T),mul_assoc ((1-P)*T),h]
    noncomm_ring

theorem block_at (P T U : End ℚ V) (D : ℕ) :
    block P T D U = U + (1-P) * (diffP P T D U - U*P) := rfl

variable [FiniteDimensional ℚ V]

theorem block_one (P : End ℚ V) (hp : P * P = P) {D : ℕ} (hd : 0 < D) :
    LinearMap.det (block P 1 D) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot,not_not]
  apply eq_bot_iff.mpr
  intro U hu
  change block P 1 D U = 0 at hu
  rw [block_at,diffP_one P U hp] at hu
  have hq : (1-P) * (1-P) = 1-P := by rw [mul_sub,mul_one,sub_mul,one_mul,hp]; abel
  have hh := congrArg (fun u : End ℚ V => (1-P)*u*P) hu
  rw [mul_zero,zero_mul,mul_add,← mul_assoc (1-P) (1-P),hq,add_mul,mul_sub,
    mul_smul_comm,sub_mul (D • _) _ _,smul_mul_assoc,mul_assoc (1-P) U,
    mul_assoc _ (U*P) P,mul_assoc U P P,hp] at hh
  have hz : (1-P)*(U*P) = 0 := by
    apply (smul_eq_zero.mp (show (D : ℚ) • ((1-P)*(U*P)) = 0 from by
      rw [Nat.cast_smul_eq_nsmul]
      convert hh using 1
      module)).resolve_left (by exact_mod_cast hd.ne')
  rw [mul_sub,mul_smul_comm,hz,smul_zero,sub_zero,add_zero] at hu
  exact hu

theorem block_fix (P T : End ℚ V) (hp : P * P = P) (D : ℕ)
    (h : (1-P) * (T^D * P) = 0) (hd : LinearMap.det (block P T D) ≠ 0) :
    (1-P)*T*P = 0 := by
  have hq : (1-P) * (1-P) = 1-P := by rw [mul_sub,mul_one,sub_mul,one_mul,hp]; abel
  have hz : (1-P) * ((P*T)^D * P) = 0 := by
    have he : (1-P) * P = 0 := by rw [sub_mul,one_mul,hp,sub_self]
    cases D with
    | zero => simpa using he
    | succ n => rw [pow_succ',← mul_assoc,← mul_assoc,← mul_assoc,he,zero_mul,zero_mul,zero_mul]
  apply (LinearMap.equivOfDetNeZero _ hd).injective
  rw [map_zero]
  change block P T D _ = _
  rw [block_at,diffP_off P T hp,mul_sub,mul_sub,h,hz,sub_zero,
    mul_assoc ((1-P)*T) P P,hp,← mul_assoc,← mul_assoc,hq]
  abel

theorem Weak.block {X Y : Type} {a : X → Y → End ℚ V} (ha : Weak a)
    (P : End ℚ V) (D : ℕ) : Weak fun x y => block P (a x y) D := by
  apply Weak.lift
  intro U
  simp only [block_at]
  apply (Weak.const _).add
  apply (Weak.const _).mul
  apply Weak.sub _ (Weak.const _)
  induction D with
  | zero => exact Weak.const _
  | succ d ih =>
    simp only [diffP_step]
    exact (ha.mul ih).add ((Weak.const U).mul ((((Weak.const P).mul ha).pow d).mul (Weak.const P)))

end

section
variable {R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R]

theorem sample_cosets (H : Submodule ℚ R) (h1 : (1 : R) ∈ H)
    (hm : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H) {D : ℕ} (hd : D > 0)
    (X : Type) (u v : X → R) (hi : ∀ x, u x * v x = 1)
    (hp : ∀ x y, (u y * v x)^D ∈ H) :
    ∃ l : Finset X, ∀ y, ∃ x ∈ l, u y * v x ∈ H := by
  obtain ⟨K,hk⟩ := H.exists_isCompl
  let P := H.projection K hk
  have hP : P * P = P := by
    ext x
    exact projection_apply_of_mem_left hk (projection_apply_mem hk x)
  let T := fun x y => LinearMap.mulRight ℚ (u y * v x)
  have ht : Weak T := by
    apply Weak.lift
    intro w
    exact (Weak.const w).mul ((Weak.right u).mul (Weak.left v))
  have hw := (ht.block P D).det
  obtain ⟨l,hl⟩ := hw.sample
  refine ⟨l,fun y => ?_⟩
  have hy : T y y = 1 := by
    have hey : u y * v y = 1 := hi y
    ext z
    change z * (u y * v y) = z
    rw [hey,mul_one]
  obtain ⟨x,hx,hxy⟩ := hl y y (by rw [hy]; exact block_one P hP hd)
  refine ⟨x,hx,?_⟩
  have hz : (1-P) * ((T x y)^D * P) = 0 := by
    ext z
    have he (n : ℕ) : ((T x y)^n) (P z) = P z * (u y * v x)^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',End.mul_apply,ih,pow_succ,← mul_assoc]; rfl
    simp only [End.mul_apply,LinearMap.sub_apply,End.one_apply,he,LinearMap.zero_apply]
    exact sub_eq_zero.mpr (projection_apply_of_mem_left hk
      (hm _ (projection_apply_mem hk z) _ (hp x y))).symm
  have he := LinearMap.congr_fun (block_fix P _ hP D hz hxy) 1
  change P 1 * (u y * v x) - P (P 1 * (u y * v x)) = 0 at he
  rw [show P 1 = 1 from projection_apply_of_mem_left hk h1,one_mul] at he
  exact (sub_eq_zero.mp he).symm ▸ (show P (u y * v x) ∈ H from projection_apply_mem hk _)

end

/-! The patterns that will be used to shorten paths. -/

section
variable {R : Type} [Ring R] [Algebra ℚ R]

def chain (A B : Set R) := {z | ∃ a ∈ A, ∃ b ∈ B, a*b = z}

def loopSet (D N : ℕ) (s : R) := Set.range (fun i => (s^D)^(N+i))

inductive Pattern (S : Submonoid R) (D N : ℕ) : Set R → Prop
  | single (s) (h : s ∈ S) : Pattern S D N {s}
  | loop (s) (h : s ∈ S) : Pattern S D N (loopSet D N s)
  | seq {A B} : Pattern S D N A → Pattern S D N B → Pattern S D N (chain A B)

theorem mulSpan {A B : Set R} {a b : R} (ha : a ∈ span ℚ A) (hb : b ∈ span ℚ B) :
    a*b ∈ span ℚ (chain A B) := by
  have hle : span ℚ A ≤ (span ℚ (chain A B)).comap (LinearMap.mulRight ℚ b) := by
    apply span_le.mpr
    intro x hx
    have h : span ℚ B ≤ (span ℚ (chain A B)).comap (LinearMap.mulLeft ℚ x) := by
      apply span_le.mpr
      intro y hy
      exact subset_span (s := chain A B) ⟨x,hx,y,hy,rfl⟩
    exact h hb
  exact hle ha

variable [FiniteDimensional ℚ R]

theorem loop_mem (s : Rˣ) (D N : ℕ) :
    1 ∈ span ℚ (loopSet D N (s : R)) ∧ (s : R)^D ∈ span ℚ (loopSet D N (s : R)) ∧
      ((↑((s^D)⁻¹) : R)) ∈ span ℚ (loopSet D N (s : R)) := by
  let W := span ℚ (loopSet D N (s : R))
  let t := s^D
  let f := LinearMap.mulLeft ℚ (t : R)
  let g := LinearMap.mulLeft ℚ (↑(t⁻¹) : R)
  have hgf (x : R) : g (f x) = x := by
    change (↑t⁻¹ : R) * ((t : R) * x) = x
    rw [← mul_assoc,Units.inv_mul,one_mul]
  have hsub : W.map f ≤ W := by
    rw [Submodule.map_le_iff_le_comap]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply subset_span (s := loopSet D N (s : R))
    exact ⟨i+1,by change ((s : R)^D)^(N+(i+1)) = (s : R)^D * (((s : R)^D)^(N+i))
                  rw [← Nat.add_assoc,pow_succ']⟩
  have he : W.map f = W := by
    apply eq_of_le_of_finrank_eq hsub
    apply le_antisymm (finrank_map_le _ _)
    have hl : W ≤ (W.map f).map g := fun x hx => ⟨_,⟨_,hx,rfl⟩,hgf x⟩
    exact (finrank_mono hl).trans (finrank_map_le _ _)
  have hback {x} (hx : x ∈ W) : g x ∈ W := by
    rw [← he] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rwa [hgf]
  have h (i : ℕ) (hi : i ≤ N) : (t : R)^(N-i) ∈ W := by
    induction i with
    | zero => exact subset_span (s := loopSet D N (s : R)) ⟨0,rfl⟩
    | succ i ih =>
      have hx := hback (ih (by omega))
      rw [show N-i=N-(i+1)+1 by omega,pow_succ'] at hx
      change g (f ((t : R)^(N-(i+1)))) ∈ W at hx
      rwa [hgf] at hx
  have h1 : (1 : R) ∈ W := by simpa using h N le_rfl
  have h2 : f 1 ∈ W := he ▸ (show f 1 ∈ W.map f from ⟨1,h1,rfl⟩)
  have h3 : g 1 ∈ W := hback h1
  change (t : R) * 1 ∈ W at h2
  change (↑t⁻¹ : R) * 1 ∈ W at h3
  rw [mul_one] at h2 h3
  exact ⟨h1,h2,h3⟩

theorem maximal_pattern (S : Submonoid R) (D N : ℕ) :
    ∃ A, Pattern S D N A ∧ 1 ∈ span ℚ A ∧
      ∀ B, Pattern S D N B → 1 ∈ span ℚ B → span ℚ B ≤ span ℚ A := by
  let p (d : ℕ) := ∃ A, Pattern S D N A ∧ 1 ∈ span ℚ A ∧ finrank ℚ (span ℚ A) = d
  have h1 : (1 : R) ∈ span ℚ ({1} : Set R) := subset_span rfl
  obtain ⟨A,ha,h1a,hd⟩ := Nat.findGreatest_spec (P := p) (n := finrank ℚ R)
    (finrank_le (span ℚ ({1} : Set R))) ⟨_,Pattern.single _ S.one_mem,h1,rfl⟩
  refine ⟨A,ha,h1a,fun B hb h1b => ?_⟩
  have hle : span ℚ A ≤ span ℚ (chain A B) := by
    intro x hx
    simpa using mulSpan hx h1b
  have hg : finrank ℚ (span ℚ (chain A B)) ≤ finrank ℚ (span ℚ A) := by
    rw [hd]
    exact Nat.le_findGreatest (finrank_le _) ⟨_,ha.seq hb,by simpa using mulSpan h1a h1b,rfl⟩
  rw [eq_of_le_of_finrank_eq hle (le_antisymm (finrank_mono hle) hg)]
  intro x hx
  simpa using mulSpan h1a hx

end

section
variable {R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R]

structure Packet (S : Submonoid R) (D : ℕ) (H : Submodule ℚ R) : Prop where
  one : 1 ∈ H
  mul : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H
  power : ∀ s : Rˣ, (s : R) ∈ S → (s : R)^D ∈ H
  ipower : ∀ s : Rˣ, (s : R) ∈ S → (↑((s^D)⁻¹) : R) ∈ H
  normal : ∀ s : Rˣ, (s : R) ∈ S → ∀ a ∈ H, (s : R)*a*↑s⁻¹ ∈ H

omit [Algebra ℚ R] [FiniteDimensional ℚ R] in
theorem neg_power {D : ℕ} (hd : 0 < D) (s : Rˣ) :
    (s : R)^(D-1) * (↑((s^D)⁻¹) : R) = ↑s⁻¹ := by
  apply_fun (fun x => (s : R) * x) using (show Function.Injective ((s : R) * ·) from
    fun a b he => by simpa [← mul_assoc] using congrArg ((↑s⁻¹ : R) * ·) he)
  change (s : R) * ((s : R)^(D-1) * _) = _
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hd,← Units.val_pow_eq_pow_val,Units.mul_inv]
  exact (Units.mul_inv s).symm

theorem has_packet (S : Submonoid R) {D : ℕ} (hd : 0 < D) (N : ℕ) :
    ∃ A, Pattern S D N A ∧ Packet S D (span ℚ A) := by
  obtain ⟨A,ha,h1,hmax⟩ := maximal_pattern S D N
  have hl (s : Rˣ) (hs : (s : R) ∈ S) :
      (s : R)^D ∈ span ℚ A ∧ (↑((s^D)⁻¹) : R) ∈ span ℚ A := by
    obtain ⟨hx,hy,hz⟩ := loop_mem s D N
    have hle := hmax _ (.loop _ hs) hx
    exact ⟨hle hy,hle hz⟩
  refine ⟨A,ha,h1,?_,fun s hs => (hl s hs).1,fun s hs => (hl s hs).2,?_⟩
  · have hle := hmax _ (ha.seq ha) (by simpa using mulSpan h1 h1)
    exact fun _ hx _ hy => hle (mulSpan hx hy)
  intro s hs
  let B := chain (chain {(s : R)} A) (chain {(s : R)^(D-1)} A)
  have hb : Pattern S D N B :=
    ((Pattern.single _ hs).seq ha).seq ((Pattern.single _ (S.pow_mem hs _)).seq ha)
  have hm (a) (h : a ∈ span ℚ A) : (s : R)*a*↑s⁻¹ ∈ span ℚ B := by
    rw [← neg_power hd]
    exact mulSpan (mulSpan (subset_span rfl) h) (mulSpan (subset_span rfl) (hl s hs).2)
  have hle := hmax _ hb (by simpa using hm 1 h1)
  exact fun a h => hle (hm a h)

end

section
variable {R : Type} [Ring R] [Algebra ℚ R]
variable {S : Submonoid R} {D : ℕ} {H : Submodule ℚ R}

def Represent (S : Submonoid R) (H : Submodule ℚ R) (x : R) : Prop :=
  ∃ s : Rˣ, (s : R) ∈ S ∧ ∃ a ∈ H, x = a*(s : R)

theorem Packet.ordinary (h : Packet S D H) (s : Rˣ) (hs : (s : R) ∈ S) :
    Represent S H (s : R) := ⟨s,hs,1,h.one,(one_mul _).symm⟩

theorem Packet.inverse (h : Packet S D H) (hd : 0 < D) (s : Rˣ) (hs : (s : R) ∈ S) :
    Represent S H (↑s⁻¹ : R) := by
  refine ⟨s^(D-1),S.pow_mem hs _,_,h.ipower s hs,?_⟩
  have hcomm := ((Commute.refl s).pow_pow D (D-1)).inv_left
  rw [← Units.val_mul,hcomm.eq,Units.val_mul]
  exact (neg_power hd s).symm

theorem Packet.product (h : Packet S D H) {x y : R}
    (hx : Represent S H x) (hy : Represent S H y) : Represent S H (x*y) := by
  obtain ⟨s,hs,a,ha,rfl⟩ := hx
  obtain ⟨t,ht,b,hb,rfl⟩ := hy
  refine ⟨s*t,S.mul_mem hs ht,_,h.mul _ ha _ (h.normal s hs b hb),?_⟩
  simp [mul_assoc]

theorem Packet.power_mem (h : Packet S D H) {x : R} (hx : Represent S H x) : x^D ∈ H := by
  obtain ⟨s,hs,a,ha,rfl⟩ := hx
  have he (n : ℕ) : ∃ b ∈ H, (a*(s : R))^n = b*(s : R)^n := by
    induction n with
    | zero => exact ⟨1,h.one,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb,he⟩ := ih
      refine ⟨_,h.mul _ ha _ (h.normal s hs b hb),?_⟩
      rw [pow_succ',he,pow_succ' (s : R)]
      simp [mul_assoc]
  obtain ⟨b,hb,hb'⟩ := he D
  rw [hb']
  exact h.mul b hb _ (h.power s hs)

variable [FiniteDimensional ℚ R]

/-- The three-factor expressions suffice for solving the sandwich equation. -/
theorem group_cover (S : Submonoid R) {D : ℕ} (hd : 0 < D) (N : ℕ) :
    ∃ l : Finset (Set R), (∀ A ∈ l, Pattern S D N A) ∧
      ∀ a b c : Rˣ, (a : R) ∈ S → (b : R) ∈ S → (c : R) ∈ S →
        ∃ A ∈ l, (↑a⁻¹ : R) * (b : R) * ↑c⁻¹ ∈ span ℚ A := by
  obtain ⟨A,hA,h⟩ := has_packet S hd N
  let X := {x : Rˣ // Represent S (span ℚ A) (x : R) ∧ Represent S (span ℚ A) (↑x⁻¹ : R)}
  let u := fun x : X => (↑x.val : R)
  let v := fun x : X => (↑x.val⁻¹ : R)
  obtain ⟨l,hl⟩ := sample_cosets _ h.one h.mul hd X u v
    (fun x => Units.mul_inv _) (fun x y => h.power_mem (h.product y.property.1 x.property.2))
  choose s hs g hg he using (fun x : X => x.property.1)
  let B := fun x => chain A {(s x : R)}
  refine ⟨l.image B,?_,?_⟩
  · intro b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    exact hA.seq (.single _ (hs x))
  intro a b c ha hb hc
  let w := a⁻¹*b*c⁻¹
  have hw : Represent S (span ℚ A) (w : R) :=
    h.product (h.product (h.inverse hd a ha) (h.ordinary b hb)) (h.inverse hd c hc)
  have hwi : Represent S (span ℚ A) (↑w⁻¹ : R) := by
    simp only [w,mul_inv_rev,inv_inv,Units.val_mul]
    exact h.product (h.ordinary c hc) (h.product (h.inverse hd b hb) (h.ordinary a ha))
  let y : X := ⟨w,hw,hwi⟩
  obtain ⟨x,hx,hy⟩ := hl y
  refine ⟨B x,mem_image_of_mem B hx,?_⟩
  have hy' : u y = u y * v x * g x * (s x : R) := by
    rw [mul_assoc,← he]
    change _ = _ * _ * (u x)
    rw [mul_assoc,show v x * u x = 1 from Units.inv_mul _,mul_one]
  change u y ∈ span ℚ (chain A {(s x : R)})
  rw [hy']
  exact mulSpan (h.mul _ hy _ (hg x)) (subset_span rfl)

end

/-! Ranks of concatenated contexts. -/

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

def rk (T : End ℚ V) := finrank ℚ (LinearMap.range T)

theorem rk_le (T : End ℚ V) : rk T ≤ finrank ℚ V := LinearMap.finrank_range_le _

theorem rk_left (T U : End ℚ V) : rk (T*U) ≤ rk T :=
  finrank_mono (LinearMap.range_comp_le_range U T)

theorem rk_right (T U : End ℚ V) : rk (T*U) ≤ rk U := by
  unfold rk
  rw [End.mul_eq_comp,LinearMap.range_comp]
  exact finrank_map_le _ _

theorem rk_range {T U : End ℚ V} (h : rk T ≤ rk (T*U)) :
    LinearMap.range (T*U) = LinearMap.range T :=
  eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range U T) (le_antisymm (rk_left _ _) h)

theorem rk_ker {T U : End ℚ V} (h : rk U ≤ rk (T*U)) :
    LinearMap.ker (T*U) = LinearMap.ker U := by
  symm
  apply eq_of_le_of_finrank_eq (LinearMap.ker_le_ker_comp U T)
  have h1 := LinearMap.finrank_range_add_finrank_ker U
  have h2 := LinearMap.finrank_range_add_finrank_ker (T*U)
  have h3 := rk_right T U
  unfold rk at h h3
  rw [← End.mul_eq_comp]
  omega

omit [FiniteDimensional ℚ V] in
theorem rk_replace (T : End ℚ V) {A B : End ℚ V}
    (h : LinearMap.range A = LinearMap.range B) : rk (T*A) = rk (T*B) := by
  unfold rk
  rw [End.mul_eq_comp,End.mul_eq_comp,LinearMap.range_comp,LinearMap.range_comp,h]

theorem rk_splice {A B C : End ℚ V} (h : rk B ≤ rk (B*C)) : rk (A*B*C) = rk (A*B) := by
  rw [mul_assoc]
  exact rk_replace _ (rk_range h)

abbrev Frame (r : ℕ) := Fin r → ℚ

theorem rk_test {A : End ℚ V} {r : ℕ} (h : rk A = r) :
    ∃ (L : V →ₗ[ℚ] Frame r) (J : Frame r →ₗ[ℚ] V),
      LinearMap.det (L.comp (A.comp J)) ≠ 0 := by
  let e := LinearEquiv.ofFinrankEq (LinearMap.range A) (Frame r)
    (R := ℚ) (by simpa [Frame,finrank_pi,rk] using h)
  obtain ⟨L,hL⟩ := LinearMap.exists_extend e.toLinearMap
  obtain ⟨J,hJ⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_rangeRestrict A)
  refine ⟨L,J.comp e.symm.toLinearMap,?_⟩
  have he : L.comp (A.comp (J.comp e.symm.toLinearMap)) = 1 := by
    apply LinearMap.ext
    intro v
    have hj : A.rangeRestrict (J (e.symm v)) = e.symm v :=
      LinearMap.congr_fun hJ (e.symm v)
    have hl := LinearMap.congr_fun hL (A.rangeRestrict (J (e.symm v)))
    exact hl.trans (show e (A.rangeRestrict (J (e.symm v))) = v by rw [hj,e.apply_symm_apply])
  rw [he]
  simp

theorem rk_of_test {A : End ℚ V} {r : ℕ} {L : V →ₗ[ℚ] Frame r} {J : Frame r →ₗ[ℚ] V}
    (h : LinearMap.det (L.comp (A.comp J)) ≠ 0) : r ≤ rk A := by
  let f := L.comp (A.comp J)
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.equivOfDetNeZero _ h).surjective
  have hle : finrank ℚ (LinearMap.range f) ≤ rk A := by
    unfold f
    rw [LinearMap.range_comp]
    exact (finrank_map_le _ _).trans (finrank_mono (LinearMap.range_comp_le_range J A))
  rw [hf, finrank_top] at hle
  simpa [Frame,finrank_pi] using hle

theorem triangular_rank (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (r : ℕ) : ∃ n : ℕ, ∀ (A B : Fin n → End ℚ V), (∀ i, rk (A i * B i) = r) →
      ∃ i j, i < j ∧ r ≤ rk (A j * B i) := by
  let X := End ℚ V × (V →ₗ[ℚ] Frame r)
  let Y := End ℚ V × (Frame r →ₗ[ℚ] V)
  let f := fun (x : X) (y : Y) => x.2.comp ((x.1*y.1).comp y.2)
  have hw : Weak f := (Weak.left Prod.snd).comp
    (((Weak.left Prod.fst).mul (Weak.right Prod.fst)).comp (Weak.right Prod.snd))
  obtain ⟨n,hn⟩ := hw.det.triangle
  refine ⟨n,fun A B h => ?_⟩
  choose L J hL using fun i => rk_test (h i)
  obtain ⟨i,j,hij,hne⟩ := hn (fun i => (A i,L i)) (fun i => (B i,J i)) hL
  exact ⟨i,j,hij,rk_of_test hne⟩

end

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

structure Anchor (M : Submonoid (End ℚ V)) (r : ℕ) where
  E : End ℚ V
  A : End ℚ V
  B : End ℚ V
  he : E ∈ M
  ha : A ∈ M
  hb : B ∈ M
  re : rk E = r

def Fits {M : Submonoid (End ℚ V)} {r : ℕ} (w : Anchor M r) (P Q : End ℚ V) :=
  r ≤ rk (w.E * P * w.A * w.E) ∧ r ≤ rk (w.E * w.B * Q * w.E)

theorem choose_anchors (M : Submonoid (End ℚ V)) (r : ℕ) :
    ∃ l : Finset (Anchor M r), ∀ P g Q, P ∈ M → g ∈ M → Q ∈ M →
      rk P = r → rk Q = r → rk (P*g*Q) = r → rk (Q*P) = r →
      ∃ w ∈ l, Fits w P Q := by
  let X := Anchor M r × (V →ₗ[ℚ] Frame r) × (Frame r →ₗ[ℚ] V)
  let Y := End ℚ V × End ℚ V
  let test := fun (x : X) (T : End ℚ V) => LinearMap.det (x.2.1.comp (T.comp x.2.2))
  let f := fun (x : X) (y : Y) => test x (x.1.E*y.1*x.1.A*x.1.E) * test x (x.1.E*x.1.B*y.2*x.1.E)
  have he : Weak (fun (x : X) (_ : Y) => x.1.E) := Weak.left _
  have ha : Weak (fun (x : X) (_ : Y) => x.1.A) := Weak.left _
  have hb : Weak (fun (x : X) (_ : Y) => x.1.B) := Weak.left _
  have hw {a : X → Y → End ℚ V} (ha : Weak a) : Sep fun x y => test x (a x y) :=
    ((Weak.left fun x : X => x.2.1).comp (ha.comp (Weak.left fun x : X => x.2.2))).det
  have hf : Sep f := (hw (((he.mul (Weak.right Prod.fst)).mul ha).mul he)).mul
    (hw (((he.mul hb).mul (Weak.right Prod.snd)).mul he))
  obtain ⟨l,hl⟩ := hf.sample
  refine ⟨l.image Prod.fst,fun P g Q hp hg hq hrp hrq hrz hqp => ?_⟩
  let Z := P*g*Q
  have hzp : rk (Z*P) = r := by
    unfold Z
    rw [rk_splice (hrq.trans hqp.symm).le,hrz]
  have hzz : rk (Z*Z) = r := by
    have h : LinearMap.range Z = LinearMap.range P := by
      unfold Z
      rw [mul_assoc] at hrz ⊢
      exact rk_range (hrp.trans hrz.symm).le
    rw [rk_replace _ h,hzp]
  have hzzz : rk (Z*Z*Z) = r := by
    rw [rk_splice (show rk Z ≤ rk (Z*Z) from (hrz.trans hzz.symm).le),hzz]
  obtain ⟨L,J,hL⟩ := rk_test hzzz
  let w : Anchor M r := ⟨Z,g*Q,P*g,M.mul_mem (M.mul_mem hp hg) hq,M.mul_mem hg hq,M.mul_mem hp hg,hrz⟩
  have hne : f (w,L,J) (P,Q) ≠ 0 := by
    apply mul_ne_zero
    · change test (w,L,J) (Z*P*(g*Q)*Z) ≠ 0
      rw [show Z*P*(g*Q)*Z = Z*Z*Z by unfold Z; simp [mul_assoc]]
      exact hL
    · change test (w,L,J) (Z*(P*g)*Q*Z) ≠ 0
      rw [show Z*(P*g)*Q*Z = Z*Z*Z by unfold Z; simp [mul_assoc]]
      exact hL
  obtain ⟨x,hx,hv⟩ := hl _ _ hne
  exact ⟨x.1,mem_image_of_mem Prod.fst hx,rk_of_test (left_ne_zero_of_mul hv),
    rk_of_test (right_ne_zero_of_mul hv)⟩

end

/-! Restricting contexts to a stable subspace, and lifting the patterns back. -/

section
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {W : Submodule ℚ V}

def Acts (T : End ℚ V) (U : End ℚ W) := ∀ w : W, T w = (U w : V)

theorem Acts.mul {T T' : End ℚ V} {U U' : End ℚ W} (h : Acts T U) (h' : Acts T' U') :
    Acts (T*T') (U*U') := by
  intro w
  rw [End.mul_apply,End.mul_apply,h',h]

theorem Acts.pow {T : End ℚ V} {U : End ℚ W} (h : Acts T U) (n : ℕ) :
    Acts (T^n) (U^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact fun _ => rfl
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

def actsOn (M : Submonoid (End ℚ V)) (W : Submodule ℚ V) : Submonoid (End ℚ W) where
  carrier := {U | ∃ T ∈ M, Acts T U}
  one_mem' := ⟨1,M.one_mem,fun _ => rfl⟩
  mul_mem' := by
    rintro U U' ⟨T,hT,h⟩ ⟨T',hT',h'⟩
    exact ⟨T*T',M.mul_mem hT hT',h.mul h'⟩

theorem lift_pattern {M : Submonoid (End ℚ V)} {D N : ℕ} {A : Set (End ℚ W)}
    (ha : Pattern (actsOn M W) D N A) :
    ∃ B, Pattern M D N B ∧ ∀ z ∈ A, ∃ x ∈ B, Acts x z := by
  induction ha with
  | single u hu =>
    obtain ⟨t,ht,he⟩ := hu
    refine ⟨_,.single t ht,?_⟩
    rintro z rfl
    exact ⟨_,rfl,he⟩
  | loop u hu =>
    obtain ⟨t,ht,he⟩ := hu
    refine ⟨_,.loop t ht,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,(he.pow _).pow _⟩
  | seq _ _ ih ih' =>
    obtain ⟨B,hb,h⟩ := ih
    obtain ⟨C,hc,h'⟩ := ih'
    refine ⟨_,hb.seq hc,?_⟩
    rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨x,hx,he⟩ := h u hu
    obtain ⟨y,hy,he'⟩ := h' v hv
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,he.mul he'⟩

theorem lift_span {A : Set (End ℚ W)} {B : Set (End ℚ V)}
    (h : ∀ z ∈ A, ∃ x ∈ B, Acts x z) {z : End ℚ W} (hz : z ∈ span ℚ A) :
    ∃ x ∈ span ℚ B, Acts x z := by
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,ht,he⟩ := h u hu
    exact ⟨_,subset_span ht,he⟩
  | zero => exact ⟨0,zero_mem _,fun _ => rfl⟩
  | add u v _ _ ih ih' =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,he'⟩ := ih'
    exact ⟨_,add_mem hx hy,fun w => by simp [he w,he' w]⟩
  | smul c u _ ih =>
    obtain ⟨x,hx,he⟩ := ih
    exact ⟨_,smul_mem _ c hx,fun w => by simp [he w]⟩

end

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem acts_unit (E A : End ℚ V) (h : rk E ≤ rk (E*A*E)) :
    ∃ u : (End ℚ (LinearMap.range E))ˣ, Acts (E*A) (u : End ℚ (LinearMap.range E)) := by
  let W := LinearMap.range E
  let T := E.rangeRestrict.comp (A.comp W.subtype)
  have hu : IsUnit T := by
    apply (LinearMap.isUnit_iff_range_eq_top _).mpr
    apply LinearMap.range_eq_top.mpr
    intro w
    have hr : LinearMap.range (E*A*E) = W := by
      rw [mul_assoc] at h ⊢
      exact rk_range h
    obtain ⟨v,hv⟩ := (show (w : V) ∈ LinearMap.range (E*A*E) from hr.symm ▸ w.property)
    exact ⟨E.rangeRestrict v,Subtype.ext hv⟩
  obtain ⟨u,hu⟩ := hu
  exact ⟨u,by rw [hu]; exact fun _ => rfl⟩

theorem strip {P Q E g x : End ℚ V}
    (hp : rk P ≤ rk (E*P)) (hq : rk Q ≤ rk (Q*E))
    (h : E*P*x*Q*E = E*P*g*Q*E) : P*x*Q = P*g*Q := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,hw⟩ := (show Q v ∈ LinearMap.range (Q*E) from by
    rw [rk_range hq]; exact ⟨v,rfl⟩)
  have he := LinearMap.congr_fun h w
  simp only [End.mul_apply] at he hw ⊢
  rw [hw] at he
  have hz : x (Q v) - g (Q v) ∈ LinearMap.ker (E*P) := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact he
  rwa [rk_ker hp,LinearMap.mem_ker,map_sub,sub_eq_zero] at hz

end

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : Submonoid (End ℚ V)} {D N r : ℕ}

structure Menu (M : Submonoid (End ℚ V)) (D N : ℕ) where
  items : Finset (Set (End ℚ V))
  ok : ∀ A ∈ items, Pattern M D N A

def Menu.merge {ι : Type} (s : Finset ι) (f : ι → Menu M D N) : Menu M D N :=
  ⟨s.biUnion fun i => (f i).items,by
    intro A h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (f i).ok _ hi⟩

def Allows (m : Menu M D N) (P g Q : End ℚ V) :=
  ∃ A ∈ m.items, ∃ x ∈ span ℚ A, P*x*Q = P*g*Q

omit [FiniteDimensional ℚ V] in
theorem Allows.merge {ι : Type} {s : Finset ι} {f : ι → Menu M D N} {i : ι}
    {P g Q : End ℚ V} (hi : i ∈ s) (h : Allows (f i) P g Q) :
    Allows (Menu.merge s f) P g Q := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,mem_biUnion.mpr ⟨i,hi,ha⟩,he⟩

set_option maxHeartbeats 800000 in
theorem shadows (M : Submonoid (End ℚ V)) (W : Submodule ℚ V) (hd : 0 < D) (N : ℕ) :
    ∃ m : Menu M D N, ∀ a b c : (End ℚ W)ˣ, (a : End ℚ W) ∈ actsOn M W →
      (b : End ℚ W) ∈ actsOn M W → (c : End ℚ W) ∈ actsOn M W →
      ∃ A ∈ m.items, ∃ x ∈ span ℚ A, Acts x ((↑a⁻¹ : End ℚ W) * (b : End ℚ W) * (↑c⁻¹ : End ℚ W)) := by
  obtain ⟨l,hl,hs⟩ := group_cover (actsOn M W) hd N
  choose f hf h using fun t : l => lift_pattern (hl t.val t.property)
  refine ⟨⟨univ.image f,?_⟩,fun a b c ha hb hc => ?_⟩
  · intro A hA
    obtain ⟨t,_,rfl⟩ := mem_image.mp hA
    exact hf t
  obtain ⟨T,hT,ht⟩ := hs a b c ha hb hc
  exact ⟨_,mem_image_of_mem f (mem_univ ⟨T,hT⟩),lift_span (h ⟨T,hT⟩) ht⟩

theorem anchor_cover (w : Anchor M r) (hd : 0 < D) (N : ℕ) :
    ∃ m : Menu M D N, ∀ P g Q, P ∈ M → g ∈ M → Q ∈ M →
      rk P = r → rk Q = r → rk (P*g*Q) = r → Fits w P Q → Allows m P g Q := by
  let E := w.E
  let W := LinearMap.range E
  obtain ⟨m,hm⟩ := shadows M W hd N
  let f := fun A => chain (chain {w.A} A) {E*w.B}
  refine ⟨⟨m.items.image f,?_⟩,fun P g Q hp hg hq rp rq rz hfit => ?_⟩
  · intro A hA
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
    exact ((Pattern.single _ w.ha).seq (m.ok _ hT)).seq (.single _ (M.mul_mem w.he w.hb))
  obtain ⟨hf,hf'⟩ := hfit
  have hep : rk P ≤ rk (E*P) := rp.le.trans
    (hf.trans ((rk_left _ _).trans (rk_left _ _)))
  have hqe : rk Q ≤ rk (Q*E) := by
    rw [mul_assoc (w.E*w.B)] at hf'
    exact rq.le.trans (hf'.trans (rk_right _ _))
  have hez : rk E ≤ rk (E*(P*g*Q)*E) := by
    have hr : LinearMap.range (P*g*Q) = LinearMap.range P := by
      rw [mul_assoc] at rz ⊢
      exact rk_range (rp.trans rz.symm).le
    rw [← mul_assoc E (P*g),rk_splice hqe,mul_assoc,rk_replace E hr]
    exact w.re.le.trans (rp.ge.trans hep)
  rw [mul_assoc w.E P] at hf
  rw [mul_assoc w.E w.B] at hf'
  obtain ⟨a,ha⟩ := acts_unit E (P*w.A) (w.re.le.trans hf)
  obtain ⟨b,hb⟩ := acts_unit E (P*g*Q) hez
  obtain ⟨c,hc⟩ := acts_unit E (w.B*Q) (w.re.le.trans hf')
  obtain ⟨T,hT,x,hx,he⟩ := hm a b c
    ⟨_,M.mul_mem w.he (M.mul_mem hp w.ha),ha⟩
    ⟨_,M.mul_mem w.he (M.mul_mem (M.mul_mem hp hg) hq),hb⟩
    ⟨_,M.mul_mem w.he (M.mul_mem w.hb hq),hc⟩
  refine ⟨f T,mem_image_of_mem f hT,_,mulSpan (mulSpan (subset_span rfl) hx) (subset_span rfl),?_⟩
  apply strip hep hqe
  have heq := (ha.mul he).mul hc
  have hcancel : (a : End ℚ W) * ((↑a⁻¹ : End ℚ W) * (b : End ℚ W) * (↑c⁻¹ : End ℚ W)) * (c : End ℚ W) = (b : End ℚ W) := by
    simp [← mul_assoc]
  rw [hcancel] at heq
  apply LinearMap.ext
  intro v
  have hh := (heq (E.rangeRestrict v)).trans (hb (E.rangeRestrict v)).symm
  exact hh

theorem fixed_menu (M : Submonoid (End ℚ V)) (hd : 0 < D) (N r : ℕ) :
    ∃ m : Menu M D N, ∀ P g Q, P ∈ M → g ∈ M → Q ∈ M →
      rk P = r → rk Q = r → rk (P*g*Q) = r → rk (Q*P) = r → Allows m P g Q := by
  obtain ⟨l,hl⟩ := choose_anchors M r
  choose f hf using fun w : Anchor M r => anchor_cover w hd N
  refine ⟨Menu.merge l f,fun P g Q hp hg hq rp rq rz hqp => ?_⟩
  obtain ⟨w,hw,he⟩ := hl P g Q hp hg hq rp rq rz hqp
  exact Allows.merge hw (hf w P g Q hp hg hq rp rq rz he)

end

/-! A block of constant rank can be closed into a cycle.
The triangular test is what allows this bound to be uniform. -/

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

def CycleAt (f : ℕ → ℕ → End ℚ V) (a b c d : ℕ) : Prop :=
  ∃ r, rk (f a b) = r ∧ rk (f c d) = r ∧ rk (f a d) = r ∧ rk (f c d * f a b) = r

def BlockBound (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (r n : ℕ) : Prop := ∀ (k : ℕ) (f : ℕ → ℕ → End ℚ V),
  (∀ a b c, k ≤ a → a < b → b < c → c ≤ k+n → f a b * f b c = f a c) →
  (∀ a b, k ≤ a → a < b → b ≤ k+n → r ≤ rk (f a b)) →
  ∃ a b c d, k ≤ a ∧ a < b ∧ b+2 ≤ c ∧ c < d ∧ d ≤ k+n ∧ CycleAt f a b c d

theorem block_bound (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (r : ℕ) (hr : r ≤ finrank ℚ V + 1) : ∃ n > 0, BlockBound V r n := by
  induction hr using Nat.decreasingInduction with
  | self =>
    refine ⟨1,by omega,fun k f _ hl => ?_⟩
    have := hl k (k+1) le_rfl (by omega) le_rfl
    have := rk_le (f k (k+1))
    omega
  | of_succ r _ ih =>
    obtain ⟨m,hm,hb⟩ := ih
    obtain ⟨n,hn⟩ := triangular_rank V r
    refine ⟨(4*n+1)*m,by positivity,?_⟩
    intro k f hf hl
    let p := fun i => k + i*m
    have hp : StrictMono p := fun _ _ hij => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hm) k
    have hp0 : p 0 = k := by simp [p]
    have hp1 (i : ℕ) : p (i+1) = p i + m := by simp [p,add_mul,Nat.add_assoc]
    have hlo (i : ℕ) : k ≤ p i := Nat.le_add_right _ _
    have hhi {i : ℕ} (hi : i ≤ 4*n+1) : p i ≤ k+(4*n+1)*m := hp.monotone hi
    by_cases hex : ∃ i ≤ 4*n, r < rk (f (p i) (p (i+1)))
    · obtain ⟨i,hi,hi'⟩ := hex
      have htop := hhi (i := i+1) (by omega)
      rw [hp1] at htop hi'
      have hbot := hlo i
      obtain ⟨a,b,c,d,ha,hab,hbc,hcd,hd,he⟩ := hb (p i) f
        (fun a b c ha hb hc hd => hf _ _ _ (by omega) hb hc (by omega)) (by
          intro a b ha hab hb
          have ha' : rk (f (p i) (p i + m)) ≤ rk (f a (p i + m)) := by
            rcases ha.eq_or_lt with h|h
            · rw [h]
            rw [← hf _ _ _ hbot h (by omega) htop]
            exact rk_right _ _
          apply (hi'.trans_le ha').trans_le
          rcases hb.eq_or_lt with h|h
          · rw [h]
          rw [← hf _ _ _ (by omega : k ≤ a) hab h htop]
          exact rk_left _ _)
      exact ⟨a,b,c,d,by omega,hab,hbc,hcd,by omega,he⟩
    push Not at hex
    have hseg (i j : ℕ) (hij : i < j) (hj : j ≤ 4*n+1) :
        rk (f (p i) (p j)) = r := by
      apply le_antisymm _ (hl _ _ (hlo i) (hp hij) (hhi hj))
      apply le_trans _ (hex i (by omega))
      rcases (show i+1 ≤ j from hij).eq_or_lt with h|h
      · rw [h]
      rw [← hf _ _ _ (hlo i) (hp (Nat.lt_succ_self i)) (hp h) (hhi hj)]
      exact rk_left _ _
    let A := fun i : Fin n => f (p (4*i.val)) (p (4*i.val+1))
    let B := fun i : Fin n => f (p (4*i.val+1)) (p (4*i.val+2))
    have hdiag (i : Fin n) : rk (A i * B i) = r := by
      unfold A B
      rw [hf _ _ _ (hlo _) (hp (by omega)) (hp (by omega)) (hhi (by omega))]
      exact hseg _ _ (by omega) (by omega)
    obtain ⟨i,j,hij,hr⟩ := hn A B hdiag
    have hgap : p (4*i.val+2) + 2 ≤ p (4*j.val) := by
      have h1 := hp (show 4*i.val+2 < 4*i.val+3 by omega)
      have h2 := hp (show 4*i.val+3 < 4*j.val by omega)
      omega
    have hx : rk (A j) = r := hseg _ _ (by omega) (by omega)
    exact ⟨p (4*i.val+1),p (4*i.val+2),p (4*j.val),p (4*j.val+1),hlo _,hp (by omega),
      hgap,hp (by omega),hhi (by omega),r,hseg _ _ (by omega) (by omega),hx,
      hseg _ _ (by omega) (by omega),le_antisymm ((rk_left _ _).trans hx.le) hr⟩

end

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {X : Type}

theorem path_menus (states : Finset X) (M : X → Submonoid (End ℚ V)) {D : ℕ} (hd : 0 < D) (N : ℕ) :
    ∃ (m : ∀ x, Menu (M x) D N) (n : ℕ), 0 < n ∧
    ∀ (u : ℕ → X) (f : ℕ → ℕ → End ℚ V),
    (∀ i, i < n → u i ∈ states) →
    (∀ i j k, i ≤ j → j ≤ k → k ≤ n → f i j * f j k = f i k) →
    (∀ i j, i < j → j ≤ n → u i = u j → f i j ∈ M (u i)) →
    ∃ b c, b+2 ≤ c ∧ c ≤ n ∧ u b = u c ∧
      ∃ A ∈ (m (u b)).items, ∃ z ∈ span ℚ A, f 0 b * z * f c n = f 0 n := by
  choose g hg using fun x r => fixed_menu (M x) hd N r
  let m := fun x => Menu.merge (range (finrank ℚ V+1)) (g x)
  obtain ⟨l,hl,hb⟩ := block_bound V 0 (by omega)
  let n := states.card * l + 1
  refine ⟨m,n,by omega,fun u f hstates hf hm => ?_⟩
  obtain ⟨x,_,hx⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := range n) (t := states) (f := u) (n := l) (fun i hi => hstates i (mem_range.mp hi))
    (by simp [n])
  let s := (range n).filter (fun i => u i = x)
  let p := fun i => if h : i < s.card then s.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have hpi (i : ℕ) (hi : i ≤ l) : p i ∈ s := by
    unfold p
    rw [dif_pos (show i < s.card from lt_of_le_of_lt hi hx)]
    exact s.orderEmbOfFin_mem rfl ⟨i,lt_of_le_of_lt hi hx⟩
  have hpu (i : ℕ) (hi : i ≤ l) : u (p i) = x := (mem_filter.mp (hpi i hi)).2
  have hpn (i : ℕ) (hi : i ≤ l) : p i ≤ n :=
    (mem_range.mp (mem_filter.mp (hpi i hi)).1).le
  have hlt {i j : ℕ} (h : i < j) (hj : j ≤ l) : p i < p j := by
    unfold p
    rw [dif_pos (show i < s.card from lt_trans h (lt_of_le_of_lt hj hx)),
      dif_pos (show j < s.card from lt_of_le_of_lt hj hx)]
    exact (s.orderEmbOfFin rfl).strictMono h
  have hmem {i j : ℕ} (h : i < j) (hj : j ≤ l) : f (p i) (p j) ∈ M x := by
    have hu := hpu i (by omega)
    have he := hm _ _ (hlt h hj) (hpn j hj) (hu.trans (hpu j hj).symm)
    rwa [hu] at he
  obtain ⟨a,b,c,d,_,hab,hbc,hcd,hd',r,hr,hq,hz,hrq⟩ := hb 0 (fun i j => f (p i) (p j))
    (fun i j k _ hij hjk hk => hf _ _ _ (hlt hij (by omega)).le (hlt hjk (by omega)).le
      (hpn k (by omega))) (fun _ _ _ _ _ => Nat.zero_le _)
  have h1 := hlt hab (by omega)
  have h2 := hlt (show b < b+1 by omega) (by omega)
  have h3 := hlt (show b+1 < c by omega) (by omega)
  have h4 := hlt hcd (by omega)
  have h5 := hpn d (by omega)
  have hu := hpu b (by omega)
  have hr' : r ∈ range (finrank ℚ V+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hr.ge.trans (rk_le _)))
  have hZ : rk (f (p a) (p b)*f (p b) (p c)*f (p c) (p d)) = r := by
    rw [hf _ _ _ h1.le (by omega) (by omega),hf _ _ _ (by omega) h4.le h5]
    exact hz
  have ha : Allows (m x) (f (p a) (p b)) (f (p b) (p c)) (f (p c) (p d)) :=
    Allows.merge hr' (hg x r _ _ _ (hmem hab (by omega)) (hmem (by omega) (by omega))
      (hmem hcd (by omega)) hr hq hZ hrq)
  obtain ⟨A,hA,z,hmem',he⟩ := ha
  refine ⟨p b,p c,by omega,by omega,hu.trans (hpu c (by omega)).symm,A,by rw [hu]; exact hA,z,hmem',?_⟩
  rw [← hf 0 (p a) (p b) (by omega) h1.le (by omega),
      ← hf (p c) (p d) n h4.le h5 le_rfl,
      mul_assoc (f 0 (p a)),← mul_assoc _ (f (p c) (p d)),
      mul_assoc (f 0 (p a)),he]
  simp only [mul_assoc]
  rw [hf _ _ _ h4.le h5 le_rfl,hf _ _ _ (by omega) (by omega) le_rfl,
    hf _ _ _ h1.le (by omega) le_rfl,hf _ _ _ (by omega) (by omega) le_rfl]

end

/-! Products and actions preserve irreducibility. -/

section
variable {V W Z : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup Z] [Module ℚ Z]

def comb (f : V →ₗ[ℚ] W →ₗ[ℚ] Z) (A : Set V) (B : Set W) : Set Z :=
  {z | ∃ a ∈ A, ∃ b ∈ B, f a b = z}

theorem span_comb (f : V →ₗ[ℚ] W →ₗ[ℚ] Z) {A : Set V} {B : Set W} {a b}
    (ha : a ∈ span ℚ A) (hb : b ∈ span ℚ B) :
    f a b ∈ span ℚ (comb f A B) := by
  have h : span ℚ A ≤ (span ℚ (comb f A B)).comap (f.flip b) := by
    apply span_le.mpr
    intro x hx
    have h' : span ℚ B ≤ (span ℚ (comb f A B)).comap (f x) := by
      apply span_le.mpr
      intro y hy
      exact subset_span (s := comb f A B) ⟨x,hx,y,hy,rfl⟩
    exact h' hb
  exact h ha

theorem span_comb_le (f : V →ₗ[ℚ] W →ₗ[ℚ] Z) {A A' : Set V} {B B' : Set W}
    (ha : span ℚ A ≤ span ℚ A') (hb : span ℚ B ≤ span ℚ B') :
    span ℚ (comb f A B) ≤ span ℚ (comb f A' B') := by
  apply span_le.mpr
  rintro _ ⟨a,h,b,k,rfl⟩
  exact span_comb f (ha (subset_span h)) (hb (subset_span k))

theorem span_comb_eq (f : V →ₗ[ℚ] W →ₗ[ℚ] Z) {A A' : Set V} {B B' : Set W}
    (ha : span ℚ A = span ℚ A') (hb : span ℚ B = span ℚ B') :
    span ℚ (comb f A B) = span ℚ (comb f A' B') :=
  le_antisymm (span_comb_le f ha.le hb.le) (span_comb_le f ha.ge hb.ge)

theorem Whole.single (v : V) : Whole ({v} : Set V) := by
  intro ι _ U h
  obtain ⟨i,hi⟩ := h v rfl
  exact ⟨i,by rintro _ rfl; exact hi⟩

theorem Whole.combine (f : V →ₗ[ℚ] W →ₗ[ℚ] Z) {A : Set V} {B : Set W}
    (ha : Whole A) (hb : Whole B) : Whole (comb f A B) := by
  intro ι _ U hu
  let D := fun i => ⨅ b : B, (U i).comap (f.flip b.val)
  obtain ⟨i,hi⟩ := ha ι D (by
    intro a h
    obtain ⟨i,hi⟩ := hb ι (fun i => (U i).comap (f a))
      (fun b k => hu _ ⟨a,h,b,k,rfl⟩)
    exact ⟨i,(Submodule.mem_iInf _).mpr fun b => hi b.val b.property⟩)
  refine ⟨i,?_⟩
  rintro _ ⟨a,h,b,k,rfl⟩
  exact (Submodule.mem_iInf _).mp (hi a h) ⟨b,k⟩

def useOn (A : Set (End ℚ V)) (B : Set V) : Set V := comb LinearMap.id A B

theorem useOn_span {A : Set (End ℚ V)} {B : Set V} {T v}
    (hT : T ∈ span ℚ A) (hv : v ∈ span ℚ B) :
    T v ∈ span ℚ (useOn A B) := span_comb LinearMap.id hT hv

end

section
variable {R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R]

def jump (R : Type) [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] :=
  periodD (End ℚ R)

def waitN (R : Type) [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] :=
  finrank ℚ (End ℚ R)

omit [FiniteDimensional ℚ R] in
theorem iter_pow (s : End ℚ R) (n : ℕ) :
    (LinearMap.mulLeft ℚ s)^n = LinearMap.mulLeft ℚ (s^n) := by
  induction n with
  | zero => ext w; simp
  | succ n ih =>
    rw [pow_succ',ih,pow_succ']
    apply LinearMap.ext
    intro v
    exact (mul_assoc _ _ _).symm

theorem loop_whole (s : End ℚ R) : Whole (loopSet (jump R) (waitN R) s) := by
  apply orbit_whole (LinearMap.mulLeft ℚ s) (f := fun i => (s ^ jump R) ^ i) (m := waitN R) _ le_rfl
  intro i
  rw [iter_pow,pow_succ']
  rfl

theorem pat_good {M : Submonoid (End ℚ R)} {A} (h : Pattern M (jump R) (waitN R) A) :
    Whole A ∧ ∀ x ∈ A, x ∈ M := by
  induction h with
  | single s hs => exact ⟨Whole.single _,by rintro _ rfl; exact hs⟩
  | loop s hs =>
    refine ⟨loop_whole _,?_⟩
    rintro _ ⟨i,rfl⟩
    exact M.pow_mem (M.pow_mem hs _) _
  | seq _ _ ih ih' =>
    refine ⟨Whole.combine (LinearMap.mul ℚ (End ℚ R)) ih.1 ih'.1,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact M.mul_mem (ih.2 _ hx) (ih'.2 _ hy)

end

/-! Binary systems with finitely many productions. -/

structure System (X R : Type) where
  seeds : List (X × R)
  rules : List (X × X × X)

namespace System

section
variable {X R : Type} [Ring R] [Algebra ℚ R]

inductive Value (G : System X R) : X → R → Prop
  | seed {x v} : (x,v) ∈ G.seeds → Value G x v
  | node {x y z a b} : (x,y,z) ∈ G.rules → Value G y a → Value G z b → Value G x (a*b)

inductive Link (G : System X R) : X → X → End ℚ R → Prop
  | refl (x) : Link G x x 1
  | trans {x y z T U} : Link G x y T → Link G y z U → Link G x z (T*U)
  | left {x y z b} : (x,y,z) ∈ G.rules → Value G z b → Link G x y (LinearMap.mulRight ℚ b)
  | right {x y z a} : (x,y,z) ∈ G.rules → Value G y a → Link G x z (LinearMap.mulLeft ℚ a)

def cycles (G : System X R) (x : X) : Submonoid (End ℚ R) where
  carrier := {T | G.Link x x T}
  one_mem' := .refl _
  mul_mem' h k := Link.trans h k

variable {G : System X R} {x y z : X} {T : End ℚ R} {v : R}

theorem Link.apply (h : G.Link x y T) (hv : G.Value y v) : G.Value x (T v) := by
  induction h generalizing v with
  | refl => exact hv
  | trans _ _ ih ih' => exact ih (ih' hv)
  | left h k => exact .node h hv k
  | right h k => exact .node h k hv

def states (G : System X R) : Finset X :=
  (G.seeds.map Prod.fst ++ G.rules.map Prod.fst).toFinset

omit [Algebra ℚ R] in
theorem Value.active (h : G.Value x v) : x ∈ G.states := by
  cases h with
  | seed h => exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem h))
  | node h _ _ => exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem h))

variable [FiniteDimensional ℚ R]

abbrev Choices (G : System X R) := ∀ x, Menu (G.cycles x) (jump R) (waitN R)

inductive Build (m : G.Choices) : X → ℕ → Set R → Prop
  | seed {x : X} {v : R} : (x,v) ∈ G.seeds → Build m x 1 {v}
  | node {x y z : X} {p q : ℕ} {A B : Set R} : (x,y,z) ∈ G.rules →
      Build m y p A → Build m z q B → Build m x (p+q+1) (chain A B)
  | jumpAt {x : X} {p : ℕ} {A : Set (End ℚ R)} {B : Set R} : A ∈ (m x).items → Build m x p B → Build m x (p+1) (useOn A B)

variable {m : G.Choices} {k : ℕ} {A : Set R}

theorem Build.good (h : Build m x k A) : Whole A ∧ ∀ v ∈ A, G.Value x v := by
  induction h with
  | seed h => exact ⟨Whole.single _,by rintro _ rfl; exact .seed h⟩
  | node h _ _ ih ih' =>
    refine ⟨Whole.combine (LinearMap.mul ℚ R) ih.1 ih'.1,?_⟩
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact .node h (ih.2 a ha) (ih'.2 b hb)
  | @jumpAt x p A B h _ ih =>
    obtain ⟨hw,ht⟩ := pat_good ((m x).ok _ h)
    refine ⟨Whole.combine LinearMap.id hw ih.1,?_⟩
    rintro _ ⟨T,hT,v,hv,rfl⟩
    exact Link.apply (ht _ hT) (ih.2 _ hv)

theorem Value.build (m : G.Choices) (h : G.Value x v) : ∃ k, Build m x k {v} := by
  induction h with
  | seed h => exact ⟨_,.seed h⟩
  | @node x y z a b h _ _ ih ih' =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ih'
    have he : chain {a} {b} = {a*b} := by ext t; simp [chain,eq_comm]
    exact ⟨_,he ▸ Build.node h hp hq⟩

end

section
variable {X R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] {G : System X R}

structure Slice (m : G.Choices) (x y : X) (k : ℕ) (T : End ℚ R) : Prop where
  path : G.Link x y T
  lift : ∀ q B, Build m y q B → ∃ A, Build m x (k+q) A ∧ ∀ b ∈ span ℚ B, T b ∈ span ℚ A

variable {m : G.Choices} {x y z : X} {k l : ℕ} {T U : End ℚ R} {A : Set R} {v : R}

theorem Slice.refl (m : G.Choices) (x : X) : Slice m x x 0 1 :=
  ⟨.refl x,fun q B h => ⟨B,by simpa using h,fun _ h => h⟩⟩

theorem Slice.trans (s : Slice m x y k T) (t : Slice m y z l U) :
    Slice m x z (k+l) (T*U) := by
  refine ⟨.trans s.path t.path,fun q C h => ?_⟩
  obtain ⟨B,hB,hU⟩ := t.lift _ _ h
  obtain ⟨A,hA,hT⟩ := s.lift _ _ hB
  exact ⟨A,by rwa [Nat.add_assoc],fun _ hc => hT _ (hU _ hc)⟩

theorem Build.split (h : Build m x k A) (hv : v ∈ A) {n : ℕ} (hn : 2^(n+1) ≤ k) :
    ∃ (y : X) (l : ℕ) (B : Set R) (w : R) (T : End ℚ R), 2^n ≤ l ∧ l < k ∧
      Build m y l B ∧ w ∈ B ∧ Slice m x y (k-l) T ∧ T w = v := by
  rw [pow_succ] at hn
  have hpos : 0 < 2^n := by positivity
  cases h with
  | seed => omega
  | @node _ y z p q B C hr hb hc =>
    obtain ⟨a,ha,b,hb',rfl⟩ := hv
    by_cases hp : 2^n ≤ p
    · refine ⟨y,p,B,a,LinearMap.mulRight ℚ b,hp,by omega,hb,ha,?_,rfl⟩
      refine ⟨.left hr (hc.good.2 _ hb'),fun j D hd => ?_⟩
      exact ⟨chain D C,by rw [show p+q+1-p+j = j+q+1 by omega]; exact .node hr hd hc,
        fun _ h => mulSpan h (subset_span hb')⟩
    · refine ⟨z,q,C,b,LinearMap.mulLeft ℚ a,by omega,by omega,hc,hb',?_,rfl⟩
      refine ⟨.right hr (hb.good.2 _ ha),fun j D hd => ?_⟩
      exact ⟨chain B D,by rw [show p+q+1-q+j = p+j+1 by omega]; exact .node hr hb hd,
        fun _ h => mulSpan (subset_span ha) h⟩
  | @jumpAt x p C B hr hb =>
    obtain ⟨T,hT,b,hb',rfl⟩ := hv
    refine ⟨x,p,B,b,T,by omega,by omega,hb,hb',?_,rfl⟩
    refine ⟨(pat_good ((m x).ok _ hr)).2 _ hT,fun j D hd => ?_⟩
    exact ⟨useOn C D,by rw [show p+1-p+j=j+1 by omega]; exact .jumpAt hr hd,
      fun _ h => useOn_span (subset_span hT) h⟩

end

section
variable {X R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] {G : System X R}
  {m : G.Choices} {x : X} {k : ℕ} {A : Set R} {v : R}

def push {α : Type} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | i+1 => f i

def pushEdge (T : End ℚ R) (f : ℕ → ℕ → End ℚ R) : ℕ → ℕ → End ℚ R
  | 0, 0 => 1
  | 0, j+1 => T * f 0 j
  | i+1, j+1 => f i j
  | _, 0 => 1

theorem Build.spine (h : Build m x k A) (hv : v ∈ A) {n : ℕ} (hn : 2^n ≤ k) :
    ∃ (u : ℕ → X) (c : ℕ → ℕ) (f : ℕ → ℕ → End ℚ R) (B : Set R) (w : R),
      u 0 = x ∧ c 0 = k ∧ Build m (u n) (c n) B ∧ w ∈ B ∧ f 0 n w = v ∧
      (∀ i, i ≤ n → u i ∈ G.states) ∧
      (∀ i j, i ≤ j → j ≤ n → c j + (j-i) ≤ c i ∧
        Slice m (u i) (u j) (c i-c j) (f i j)) ∧
      (∀ i j l, i ≤ j → j ≤ l → l ≤ n → f i j * f j l = f i l) := by
  induction n generalizing x k A v with
  | zero =>
    refine ⟨fun _ => x,fun _ => k,fun _ _ => 1,A,v,rfl,rfl,h,hv,rfl,
      fun _ _ => (h.good.2 _ hv).active,?_,fun _ _ _ _ _ _ => one_mul _⟩
    intro i j hij hj
    exact ⟨by simp [show j = i by omega],by rw [Nat.sub_self]; exact Slice.refl _ _⟩
  | succ n ih =>
    obtain ⟨y,l,C,z,T,hl,hlt,hC,hz,hT,rfl⟩ := h.split hv hn
    obtain ⟨u,c,f,B,w,hu,hc,hB,hw,hf,ha,hs,he⟩ := ih hC hz hl
    refine ⟨push x u,push k c,pushEdge T f,B,w,rfl,rfl,hB,hw,?_,?_,?_,?_⟩
    · rw [pushEdge,End.mul_apply,hf]
    · rintro (_|i) hi
      · exact (h.good.2 _ hv).active
      exact ha i (by omega)
    · rintro (_|i) (_|j) hij hj
      · simp only [push,pushEdge,Nat.sub_self,Nat.add_zero]
        exact ⟨le_rfl,Slice.refl _ _⟩
      · obtain ⟨h1,h2⟩ := hs 0 j (by omega) (by omega)
        rw [hc] at h1
        rw [hu,hc] at h2
        simp only [push,pushEdge]
        exact ⟨by omega,by rw [show k-c j=k-l+(l-c j) by omega]; exact hT.trans h2⟩
      · omega
      · simpa only [push,pushEdge,Nat.succ_sub_succ_eq_sub] using hs i j (by omega) (by omega)
    · rintro (_|i) (_|j) (_|p) hij hjp hp <;> try omega
      · exact one_mul _
      · exact one_mul _
      · simp only [pushEdge,mul_assoc,he 0 j p (by omega) (by omega) (by omega)]
      · exact he i j p (by omega) (by omega) (by omega)

end

section
variable {X R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] {G : System X R}

theorem shorter (G : System X R) :
    ∃ (m : G.Choices) (K : ℕ), ∀ x k A, Build m x k A → K < k →
      ∀ v ∈ A, ∃ j < k, ∃ B, Build m x j B ∧ v ∈ span ℚ B := by
  obtain ⟨m,n,_,h⟩ := path_menus G.states G.cycles (D := jump R) (periodD_pos _) (waitN R)
  refine ⟨m,2^n,fun x k A ha hk v hv => ?_⟩
  obtain ⟨u,c,f,B,w,rfl,rfl,hB,hw,rfl,hstate,hs,he⟩ := ha.spine hv hk.le
  obtain ⟨i,j,hij,hj,hu,T,hT,z,hz,h⟩ := h u f (fun i hi => hstate i hi.le) he (by
    intro a b hab hb hu'
    have hl := (hs a b hab.le hb).2.path
    rw [← hu'] at hl
    exact hl)
  obtain ⟨hc1,hs1⟩ := hs 0 i (by omega) (by omega)
  have hc2 := (hs i j (by omega) hj).1
  obtain ⟨hc3,hs3⟩ := hs j n hj le_rfl
  obtain ⟨C,hC,hc⟩ := hs3.lift _ _ hB
  rw [← hu] at hC
  obtain ⟨D,hD,hd⟩ := hs1.lift _ _ (Build.jumpAt hT hC)
  exact ⟨_,by omega,D,hD,by rw [← h]; exact hd _ (useOn_span hz (hc w (subset_span hw)))⟩

theorem build_finite (m : G.Choices) (K : ℕ) :
    ∃ l : Finset (X × Set R), ∀ x A, (x,A) ∈ l ↔ ∃ j ≤ K, Build m x j A := by
  have h : ∃ l : Finset (X × Set R), ∀ x j A, j ≤ K → Build m x j A → (x,A) ∈ l := by
    induction K with
    | zero =>
      refine ⟨∅,fun x j A hj h => ?_⟩
      cases h <;> omega
    | succ K ih =>
      obtain ⟨l,hl⟩ := ih
      let s := G.seeds.toFinset.image fun p => (p.1,({p.2} : Set R))
      let b := G.rules.toFinset.biUnion fun p =>
        l.biUnion fun a => l.image fun c => (p.1,chain a.2 c.2)
      let t := l.biUnion fun p => (m p.1).items.image fun T => (p.1,useOn T p.2)
      refine ⟨s ∪ b ∪ t,fun x j A hj h => ?_⟩
      cases h with
      | seed hs => exact mem_union_left _ (mem_union_left _
          (mem_image_of_mem _ (List.mem_toFinset.mpr hs)))
      | node hr ha hc => exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨_,List.mem_toFinset.mpr hr,mem_biUnion.mpr
            ⟨_,hl _ _ _ (by omega) ha,mem_image_of_mem _ (hl _ _ _ (by omega) hc)⟩⟩))
      | jumpAt hr ha =>
        exact mem_union_right _
          (mem_biUnion.mpr ⟨_,hl _ _ _ (by omega) ha,mem_image_of_mem _ hr⟩)
  obtain ⟨l,hl⟩ := h
  refine ⟨l.filter (fun p => ∃ j ≤ K, Build m p.1 j p.2),fun x A => ?_⟩
  rw [mem_filter]
  exact and_iff_right_of_imp (by rintro ⟨j,hj,ha⟩; exact hl x j A hj ha)

theorem bounded (G : System X R) :
    ∃ (m : G.Choices) (K : ℕ), ∀ x v, G.Value x v →
      ∃ A, (∃ j ≤ K, Build m x j A) ∧ v ∈ span ℚ A := by
  obtain ⟨m,K,h⟩ := shorter G
  obtain ⟨l,hl⟩ := build_finite m K
  have he (k : ℕ) (x : X) (A : Set R) (ha : Build m x k A) :
      ∃ B, (x,B) ∈ l ∧ span ℚ A ≤ span ℚ B := by
    induction k using Nat.strong_induction_on generalizing A with
    | h k ih =>
      by_cases hk : k ≤ K
      · exact ⟨A,(hl _ _).mpr ⟨k,hk,ha⟩,le_rfl⟩
      let I := {p : X × Set R // p ∈ l ∧ p.1 = x}
      let _ : Fintype I := Fintype.ofFinset (l.filter fun p => p.1 = x) (fun _ => mem_filter)
      obtain ⟨i,hi⟩ := ha.good.1 I (fun i => span ℚ i.val.2) (by
        intro v hv
        obtain ⟨j,hj,B,hB,hv'⟩ := h x k A ha (by omega) v hv
        obtain ⟨C,hC,hBC⟩ := ih j hj B hB
        exact ⟨⟨(x,C),hC,rfl⟩,hBC hv'⟩)
      obtain ⟨⟨y,B⟩,hB,hy⟩ := i
      change y = x at hy
      exact ⟨B,hy ▸ hB,span_le.mpr hi⟩
  refine ⟨m,K,fun x v hv => ?_⟩
  obtain ⟨k,hk⟩ := hv.build m
  obtain ⟨B,hB,hv'⟩ := he k x {v} hk
  exact ⟨B,(hl x B).mp hB,hv' (subset_span rfl)⟩

end

end System

/-! Representing irreducible families by finite lists. -/

def rowSet {R : Type} (b : List R) := {x | x ∈ b}

def grid {R : Type} [Ring R] (a b : List R) := a.flatMap fun x => b.map fun y => x*y

def act {R : Type} [Ring R] (L U v : R) := L*v*U

def turn {R : Type} [Ring R] [Algebra ℚ R] (L U : R) : End ℚ R :=
  LinearMap.mulRight ℚ U * LinearMap.mulLeft ℚ L

def spin {R : Type} [Ring R] (D N : ℕ) (L U : R) (a : List R) :=
  (List.range (N+1)).flatMap fun i => a.map ((act L U)^[D*(N+i)])

section
variable {R : Type} [Ring R]

theorem grid_set (a b : List R) : rowSet (grid a b) = chain (rowSet a) (rowSet b) := by
  ext v
  simp [grid,rowSet,chain]

variable [Algebra ℚ R]

theorem act_set (L U : R) (a : List R) :
    rowSet (a.map (act L U)) = useOn {turn L U} (rowSet a) := by
  ext v
  simp [rowSet,useOn,comb,act,turn]

theorem use_assoc (A B : Set (End ℚ R)) (C : Set R) :
    useOn A (useOn B C) = useOn (chain A B) C := by
  ext v
  constructor
  · rintro ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
  rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
  exact ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩

def steps (D : ℕ) (T : End ℚ R) (N : ℕ) (i : ℕ) := (T^D)^(N+i)

theorem spin_set (L U : R) (a : List R) (D N : ℕ) :
    rowSet (spin D N L U a) =
    useOn (steps D (turn L U) N '' Set.Iio (N+1)) (rowSet a) := by
  ext v
  simp only [rowSet,Set.mem_ofPred_eq,spin,List.mem_flatMap,List.mem_range,List.mem_map]
  have h (n : ℕ) (w : R) : (act L U)^[n] w = (turn L U ^ n) w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ']; rfl
  constructor
  · rintro ⟨i,hi,w,hw,rfl⟩
    rw [h,pow_mul]
    exact ⟨_,⟨i,hi,rfl⟩,w,hw,rfl⟩
  rintro ⟨_,⟨i,hi,rfl⟩,w,hw,rfl⟩
  exact ⟨i,hi,w,hw,by rw [h,pow_mul]; rfl⟩

variable [FiniteDimensional ℚ R]

theorem spin_span (L U : R) (a : List R) :
    span ℚ (rowSet (spin (jump R) (waitN R) L U a)) =
    span ℚ (useOn (loopSet (jump R) (waitN R) (turn L U)) (rowSet a)) := by
  rw [spin_set]
  apply span_comb_eq LinearMap.id _ rfl
  let f := steps (jump R) (turn L U) (waitN R)
  have hf (n : ℕ) : f (n+1) = LinearMap.mulLeft ℚ ((turn L U)^(jump R)) (f n) := by
    unfold f steps
    rw [← Nat.add_assoc,pow_succ']
    rfl
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact head_bound _ hf i

end

/-! Enumerating deductions. A row stores a list of samples, an operator
stores two states and the two multipliers on a path. -/

abbrev Rows (X R : Type) := List (X × List R)
abbrev Ops (X R : Type) := List (X × X × R × R)
abbrev DataAt (X R : Type) := Rows X R × Ops X R

def fetch {X Y : Type} (b : List (X × Y)) (x : X) :=
  b.flatMap fun p => if p.1 = x then [p.2] else []

theorem fetch_iff {X Y : Type} (b : List (X × Y)) (x : X) (a : Y) :
    a ∈ fetch b x ↔ (x,a) ∈ b := by
  simp only [fetch,List.mem_flatMap]
  constructor
  · rintro ⟨⟨y,c⟩,hy,h⟩
    by_cases hxy : y = x
    · subst y
      simp only [↓reduceIte,List.mem_singleton] at h
      rwa [h]
    simp [hxy] at h
  intro h
  exact ⟨_,h,by simp⟩

namespace System

section
variable {X R : Type} [Ring R]

def need (G : System X R) (b : Rows X R) : Rows X R :=
  G.seeds.map (fun p => (p.1,[p.2])) ++
    G.rules.flatMap (fun p => (fetch b p.2.1).flatMap fun a =>
      (fetch b p.2.2).map fun c => (p.1,grid a c))

def addPaths (G : System X R) (d : DataAt X R) : Ops X R :=
  d.1.map (fun p => (p.1,p.1,1,1)) ++
    G.rules.flatMap (fun p =>
      ((fetch d.2 p.2.1).flatMap fun s => (fetch d.1 p.2.2).flatten.map
        (fun v => (p.1,s.1,s.2.1,s.2.2*v))) ++
      ((fetch d.2 p.2.2).flatMap fun s => (fetch d.1 p.2.1).flatten.map
        (fun v => (p.1,s.1,v*s.2.1,s.2.2))))

def addLoops (D N : ℕ) (d : DataAt X R) : Rows X R :=
  d.2.flatMap fun s => if s.1 = s.2.1 then
    (fetch d.1 s.1).flatMap fun a =>
      [(s.1,a.map (act s.2.2.1 s.2.2.2)),(s.1,spin D N s.2.2.1 s.2.2.2 a)]
    else []

variable {G : System X R} {x y : X} {a : List R} {L U : R} {d : DataAt X R} {b : Rows X R}

theorem need_iff : (x,a) ∈ G.need b ↔
    (∃ v, (x,v) ∈ G.seeds ∧ a = [v]) ∨
    ∃ y z, (x,y,z) ∈ G.rules ∧ ∃ t, (y,t) ∈ b ∧ ∃ u, (z,u) ∈ b ∧ a = grid t u := by
  simp only [need,List.mem_append,List.mem_map,List.mem_flatMap,fetch_iff,Prod.exists,
    Prod.mk.injEq]
  aesop

theorem paths_iff : (x,y,L,U) ∈ G.addPaths d ↔
    (∃ a, (x,a) ∈ d.1 ∧ y = x ∧ L = 1 ∧ U = 1) ∨
    ∃ j k, (x,j,k) ∈ G.rules ∧
    ((∃ V, (j,y,L,V) ∈ d.2 ∧ ∃ a, (k,a) ∈ d.1 ∧ ∃ v ∈ a, U = V*v) ∨
     (∃ V, (k,y,V,U) ∈ d.2 ∧ ∃ a, (j,a) ∈ d.1 ∧ ∃ v ∈ a, L = v*V)) := by
  simp only [addPaths,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_flatten,
    fetch_iff,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro (⟨x,a,ha,rfl,rfl,rfl,rfl⟩|⟨x,j,k,hjk,(⟨y,L,V,hp,v,⟨a,ha,hv⟩,rfl,rfl,rfl,rfl⟩|
      ⟨y,V,U,hp,v,⟨a,ha,hv⟩,rfl,rfl,rfl,rfl⟩)⟩)
    · exact .inl ⟨a,ha,rfl,rfl,rfl⟩
    · exact .inr ⟨_,_,hjk,.inl ⟨_,hp,_,ha,_,hv,rfl⟩⟩
    · exact .inr ⟨_,_,hjk,.inr ⟨_,hp,_,ha,_,hv,rfl⟩⟩
  rintro (⟨a,ha,rfl,rfl,rfl⟩|⟨j,k,hjk,(⟨V,hp,a,ha,v,hv,rfl⟩|⟨V,hp,a,ha,v,hv,rfl⟩)⟩)
  · exact .inl ⟨_,_,ha,rfl,rfl,rfl,rfl⟩
  · exact .inr ⟨_,_,_,hjk,.inl ⟨_,_,_,hp,_,⟨_,ha,hv⟩,rfl,rfl,rfl,rfl⟩⟩
  · exact .inr ⟨_,_,_,hjk,.inr ⟨_,_,_,hp,_,⟨_,ha,hv⟩,rfl,rfl,rfl,rfl⟩⟩

theorem loops_iff {D N : ℕ} : (x,a) ∈ addLoops D N d ↔
    ∃ L U, (x,x,L,U) ∈ d.2 ∧ ∃ t, (x,t) ∈ d.1 ∧
      (a = t.map (act L U) ∨ a = spin D N L U t) := by
  simp only [addLoops,List.mem_flatMap,Prod.exists]
  constructor
  · rintro ⟨j,k,L,U,hp,h⟩
    by_cases he : j = k
    · subst k
      simp only [↓reduceIte,List.mem_flatMap,fetch_iff,List.mem_cons,List.not_mem_nil,
        or_false,Prod.mk.injEq] at h
      obtain ⟨t,ht,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := h
      · exact ⟨L,U,hp,t,ht,.inl rfl⟩
      · exact ⟨L,U,hp,t,ht,.inr rfl⟩
    simp [he] at h
  rintro ⟨L,U,hp,t,ht,h⟩
  refine ⟨_,_,_,_,hp,?_⟩
  rw [if_pos rfl]
  exact List.mem_flatMap.mpr ⟨_,(fetch_iff _ _ _).mpr ht,by simpa⟩

variable [Algebra ℚ R] [FiniteDimensional ℚ R]

def grow (G : System X R) (d : DataAt X R) : DataAt X R :=
  (d.1 ++ G.need d.1 ++ addLoops (jump R) (waitN R) d, d.2 ++ G.addPaths d)

def run (G : System X R) (k : ℕ) := G.grow^[k] ([],[])

theorem run_next (G : System X R) (k : ℕ) : G.run (k+1) = G.grow (G.run k) :=
  Function.iterate_succ_apply' _ _ _

end
end System

namespace System

section
variable {X R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] {G : System X R}
  {x y z : X} {a b : List R} {T : Set (End ℚ R)} {k : ℕ}

def Good (G : System X R) (x : X) (a : List R) : Prop :=
  ∃ A, Whole A ∧ (∀ v ∈ A, G.Value x v) ∧ rowSet a ⊆ A ∧ span ℚ A = span ℚ (rowSet a)

omit [FiniteDimensional ℚ R] in
theorem Good.real (h : G.Good x a) {v : R} (hv : v ∈ a) : G.Value x v := by
  obtain ⟨_,_,ha,hs,_⟩ := h
  exact ha _ (hs hv)

omit [FiniteDimensional ℚ R] in
theorem Good.node (hr : (x,y,z) ∈ G.rules) (ha : G.Good y a) (hb : G.Good z b) :
    G.Good x (grid a b) := by
  obtain ⟨A,hA,va,sa,ea⟩ := ha
  obtain ⟨B,hB,vb,sb,eb⟩ := hb
  refine ⟨chain A B,Whole.combine (LinearMap.mul ℚ R) hA hB,?_,?_,?_⟩
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    exact .node hr (va _ hu) (vb _ hv)
  · rw [grid_set]
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact ⟨u,sa hu,v,sb hv,rfl⟩
  rw [grid_set]
  exact span_comb_eq (LinearMap.mul ℚ R) ea eb

theorem Good.loop (ha : G.Good x a) (ht : Pattern (G.cycles x) (jump R) (waitN R) T)
    (hs : rowSet b ⊆ useOn T (rowSet a))
    (he : span ℚ (rowSet b) = span ℚ (useOn T (rowSet a))) : G.Good x b := by
  obtain ⟨A,hA,va,sa,ea⟩ := ha
  obtain ⟨hw,hp⟩ := pat_good ht
  refine ⟨useOn T A,Whole.combine LinearMap.id hw hA,?_,?_,?_⟩
  · rintro _ ⟨s,h,v,hv,rfl⟩
    exact Link.apply (hp _ h) (va _ hv)
  · intro v hv
    obtain ⟨s,h,w,hw,rfl⟩ := hs hv
    exact ⟨s,h,w,sa hw,rfl⟩
  rw [he]
  exact span_comb_eq LinearMap.id rfl ea

omit [FiniteDimensional ℚ R] in
theorem need_good {b : Rows X R} (hb : ∀ x a, (x,a) ∈ b → G.Good x a)
    (h : (x,a) ∈ G.need b) : G.Good x a := by
  rcases need_iff.mp h with ⟨v,hv,rfl⟩|⟨y,z,hr,t,ht,u,hu,rfl⟩
  · have e : rowSet [v] = {v} := by ext; simp [rowSet]
    exact ⟨_,Whole.single v,by rintro _ rfl; exact .seed hv,e.le,congrArg _ e.symm⟩
  exact Good.node hr (hb _ _ ht) (hb _ _ hu)

theorem run_sound (G : System X R) (k : ℕ) :
    (∀ x a, (x,a) ∈ (G.run k).1 → G.Good x a) ∧
    (∀ x y L U, (x,y,L,U) ∈ (G.run k).2 → G.Link x y (turn L U)) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    obtain ⟨hr,hp⟩ := ih
    rw [run_next]
    simp only [grow,List.mem_append]
    constructor
    · intro x b h
      rcases h with (h|h)|h
      · exact hr _ _ h
      · exact need_good hr h
      obtain ⟨L,U,hop,a,ha,he⟩ := loops_iff.mp h
      have ht : turn L U ∈ G.cycles x := hp _ _ _ _ hop
      rcases he with rfl|rfl
      · exact (hr _ _ ha).loop (.single _ ht) (act_set _ _ _).le (congrArg _ (act_set _ _ _))
      refine (hr _ _ ha).loop (.loop _ ht) ?_ (spin_span _ _ _)
      rw [spin_set]
      rintro _ ⟨_,⟨i,_,rfl⟩,v,hv,rfl⟩
      exact ⟨_,⟨i,rfl⟩,v,hv,rfl⟩
    intro x y L U h
    rcases h with h|h
    · exact hp _ _ _ _ h
    rcases paths_iff.mp h with ⟨a,_,rfl,rfl,rfl⟩|⟨j,l,hjl,h'⟩
    · rw [show turn (1 : R) 1 = 1 by ext; simp [turn]]
      exact .refl _
    rcases h' with ⟨V,hv,a,ha,v,hw,rfl⟩|⟨V,hv,a,ha,v,hw,rfl⟩
    · have e : turn L (V*v) = LinearMap.mulRight ℚ v * turn L V := by
        ext; simp [turn,mul_assoc]
      rw [e]
      exact .trans (.left hjl ((hr _ _ ha).real hw)) (hp _ _ _ _ hv)
    have e : turn (v*V) U = LinearMap.mulLeft ℚ v * turn V U := by
      ext; simp [turn,mul_assoc]
    rw [e]
    exact .trans (.right hjl ((hr _ _ ha).real hw)) (hp _ _ _ _ hv)

end
end System

namespace System
open Filter

section
variable {X R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] {G : System X R}
  {x y z t : X} {a b : List R} {L U : R} {k : ℕ}

def Seen (G : System X R) (x : X) (a : List R) := ∀ᶠ k in atTop, (x,a) ∈ (G.run k).1
def Via (G : System X R) (x y : X) (L U : R) := ∀ᶠ k in atTop, (x,y,L,U) ∈ (G.run k).2

theorem seen_of_mem (h : (x,a) ∈ (G.run k).1) : G.Seen x a := by
  apply eventually_atTop.mpr
  refine ⟨k,fun l hl => ?_⟩
  induction l,hl using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    rw [run_next]
    exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem via_of_paths (h : (x,y,L,U) ∈ G.addPaths (G.run k)) : G.Via x y L U := by
  apply eventually_atTop.mpr
  refine ⟨k+1,fun l hl => ?_⟩
  induction l,hl using Nat.le_induction with
  | base => rw [run_next]; exact List.mem_append_right _ h
  | succ l _ ih => rw [run_next]; exact List.mem_append_left _ ih

theorem seen_of_need (h : (x,a) ∈ G.need (G.run k).1) : G.Seen x a := by
  apply seen_of_mem (k := k+1)
  rw [run_next]
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem Seen.node (hr : (x,y,z) ∈ G.rules) (hy : G.Seen y a) (hz : G.Seen z b) :
    G.Seen x (grid a b) := by
  obtain ⟨k,hk,hk'⟩ := (Eventually.and hy hz).exists
  exact seen_of_need (k := k) (need_iff.mpr (.inr ⟨_,_,hr,_,hk,_,hk',rfl⟩))

theorem Value.seen {v : R} (h : G.Value x v) : G.Seen x [v] := by
  induction h with
  | seed h => exact seen_of_need (k := 0) (need_iff.mpr (.inl ⟨_,h,rfl⟩))
  | node hr _ _ ih ih' => exact Seen.node hr ih ih'

theorem Seen.identity (h : G.Seen x a) : G.Via x x 1 1 := by
  obtain ⟨k,hk⟩ := Eventually.exists h
  exact via_of_paths (k := k) (paths_iff.mpr (.inl ⟨_,hk,rfl,rfl,rfl⟩))

theorem Seen.both (h : G.Seen x a) (hv : G.Via x x L U) :
    G.Seen x (a.map (act L U)) ∧ G.Seen x (spin (jump R) (waitN R) L U a) := by
  obtain ⟨k,hk,hk'⟩ := (Eventually.and h hv).exists
  have h' (b : List R) (hb : b = a.map (act L U) ∨ b = spin (jump R) (waitN R) L U a) :
      G.Seen x b := by
    apply seen_of_mem (k := k+1)
    rw [run_next]
    exact List.mem_append_right _ (loops_iff.mpr ⟨_,_,hk',_,hk,hb⟩)
  exact ⟨h' _ (.inl rfl),h' _ (.inr rfl)⟩

theorem Link.prepend {T : End ℚ R} (h : G.Link x y T) (hv : G.Via y t L U) :
    ∃ l u, G.Via x t l u ∧ turn l u = T * turn L U := by
  induction h generalizing L U with
  | refl => exact ⟨_,_,hv,(one_mul _).symm⟩
  | trans _ _ ih ih' =>
    obtain ⟨l,u,hv',he⟩ := ih' hv
    obtain ⟨l',u',hv'',he'⟩ := ih hv'
    exact ⟨_,_,hv'',by rw [he',he,mul_assoc]⟩
  | @left x y z b hr hb =>
    obtain ⟨k,hk,hk'⟩ := (Eventually.and hv hb.seen).exists
    refine ⟨L,U*b,via_of_paths (k := k) (paths_iff.mpr
      (.inr ⟨_,_,hr,.inl ⟨_,hk,_,hk',b,by simp,rfl⟩⟩)),?_⟩
    ext; simp [turn,mul_assoc]
  | @right x y z a hr ha =>
    obtain ⟨k,hk,hk'⟩ := (Eventually.and hv ha.seen).exists
    refine ⟨a*L,U,via_of_paths (k := k) (paths_iff.mpr
      (.inr ⟨_,_,hr,.inr ⟨_,hk,_,hk',a,by simp,rfl⟩⟩)),?_⟩
    ext; simp [turn,mul_assoc]

theorem Seen.cycle (h : G.Seen x a) {T : End ℚ R} (ht : T ∈ G.cycles x) :
    ∃ l u, G.Via x x l u ∧ turn l u = T := by
  obtain ⟨l,u,hv,he⟩ := Link.prepend ht h.identity
  rw [show turn (1 : R) 1 = 1 by ext; simp [turn],mul_one] at he
  exact ⟨_,_,hv,he⟩

end
end System

namespace System
open Filter

section
variable {X R : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] {G : System X R}
  {x : X} {A : Set R} {m : G.Choices} {k : ℕ}

def Recorded (G : System X R) (x : X) (A : Set R) :=
  ∃ a, G.Seen x a ∧ span ℚ A = span ℚ (rowSet a)

theorem Recorded.extend {T : Set (End ℚ R)}
    (h : Pattern (G.cycles x) (jump R) (waitN R) T) (ha : G.Recorded x A) :
    G.Recorded x (useOn T A) := by
  induction h generalizing A with
  | single s hs =>
    obtain ⟨a,ha,he⟩ := ha
    obtain ⟨L,U,hv,rfl⟩ := ha.cycle hs
    refine ⟨_,(ha.both hv).1,?_⟩
    rw [act_set]
    exact span_comb_eq LinearMap.id rfl he
  | loop s hs =>
    obtain ⟨a,ha,he⟩ := ha
    obtain ⟨L,U,hv,rfl⟩ := ha.cycle hs
    refine ⟨_,(ha.both hv).2,?_⟩
    rw [spin_span]
    exact span_comb_eq LinearMap.id rfl he
  | seq _ _ ih ih' =>
    rw [← use_assoc]
    exact ih (ih' ha)

theorem recorded (h : Build m x k A) : G.Recorded x A := by
  induction h with
  | @seed x v h =>
    exact ⟨_,(Value.seed h).seen,by rw [show rowSet [v] = {v} by ext; simp [rowSet]]⟩
  | node hr _ _ ih ih' =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ih'
    refine ⟨_,Seen.node hr ha hb,?_⟩
    rw [grid_set]
    exact span_comb_eq (LinearMap.mul ℚ R) ea eb
  | @jumpAt x _ _ _ ht _ ih => exact ih.extend ((m x).ok _ ht)

def Covered (G : System X R) (b : Rows X R) :=
  ∀ x v, G.Value x v → ∃ a, (x,a) ∈ b ∧ v ∈ span ℚ (rowSet a)

theorem covers (G : System X R) : ∃ k, G.Covered (G.run k).1 := by
  obtain ⟨m,K,h⟩ := bounded G
  obtain ⟨l,hl⟩ := build_finite m K
  have he : ∀ᶠ k in atTop, ∀ p ∈ l,
      ∃ a, (p.1,a) ∈ (G.run k).1 ∧ span ℚ p.2 = span ℚ (rowSet a) := by
    apply (eventually_all_finset l).mpr
    rintro ⟨x,A⟩ hp
    obtain ⟨j,_,hj⟩ := (hl _ _).mp hp
    obtain ⟨a,ha,he⟩ := recorded hj
    exact Eventually.mono ha (fun k hk => ⟨_,hk,he⟩)
  obtain ⟨k,hk⟩ := he.exists
  refine ⟨k,fun x v hv => ?_⟩
  obtain ⟨A,hA,hv'⟩ := h _ _ hv
  obtain ⟨a,ha,he⟩ := hk (x,A) ((hl _ _).mpr hA)
  exact ⟨a,ha,he ▸ hv'⟩

end
end System

section
variable {R : Type} [AddCommGroup R] [Module ℚ R]

def Inside (b : List (List R)) (v : R) := ∃ a ∈ b, v ∈ span ℚ (rowSet a)

theorem Whole.collapse {A : Set R} (ha : Whole A) (b : List (List R))
    (h : ∀ v ∈ A, Inside b v) : ∃ a ∈ b, span ℚ A ≤ span ℚ (rowSet a) := by
  obtain ⟨i,hi⟩ := ha (↥b.toFinset) (fun a => span ℚ (rowSet a.val)) (by
    intro v hv
    obtain ⟨a,ha,hv'⟩ := h v hv
    exact ⟨⟨a,List.mem_toFinset.mpr ha⟩,hv'⟩)
  exact ⟨_,List.mem_toFinset.mp i.property,span_le.mpr hi⟩
end

namespace System

section
variable {X R : Type} [Ring R] [Algebra ℚ R] {G : System X R} {b : Rows X R}

def Closed (G : System X R) (b : Rows X R) :=
  ∀ p ∈ G.need b, ∃ a ∈ fetch b p.1, span ℚ (rowSet p.2) ≤ span ℚ (rowSet a)

theorem Good.cover {x : X} {a : List R} (ha : G.Good x a) (l : List (List R))
    (h : ∀ v, G.Value x v → Inside l v) :
    ∃ t ∈ l, span ℚ (rowSet a) ≤ span ℚ (rowSet t) := by
  obtain ⟨A,hA,hv,_,he⟩ := ha
  rw [← he]
  exact hA.collapse l (fun v hv' => h v (hv _ hv'))

theorem closed_of_sound (hb : ∀ x a, (x,a) ∈ b → G.Good x a) (hc : G.Covered b) :
    G.Closed b := by
  rintro ⟨x,a⟩ ha
  apply (need_good hb ha).cover
  intro v hv
  obtain ⟨t,ht,hm⟩ := hc _ _ hv
  exact ⟨_,(fetch_iff _ _ _).mpr ht,hm⟩

theorem Closed.covers (h : G.Closed b) : G.Covered b := by
  intro x v hv
  induction hv with
  | @seed x v hv =>
    obtain ⟨t,ht,hs⟩ := h (x,[v]) (need_iff.mpr (.inl ⟨v,hv,rfl⟩))
    exact ⟨_,(fetch_iff _ _ _).mp ht,hs (subset_span (show v ∈ rowSet [v] by simp [rowSet]))⟩
  | @node x y z a c hr _ _ ih ih' =>
    obtain ⟨t,ht,ha⟩ := ih
    obtain ⟨u,hu,hc⟩ := ih'
    obtain ⟨w,hw,hs⟩ := h (x,grid t u) (need_iff.mpr (.inr ⟨_,_,hr,_,ht,_,hu,rfl⟩))
    refine ⟨_,(fetch_iff _ _ _).mp hw,hs ?_⟩
    change a*c ∈ span ℚ (rowSet (grid t u))
    rw [grid_set]
    exact mulSpan ha hc

def Exact (G : System X R) (x : X) (l : List (List R)) :=
  (∀ v, G.Value x v → Inside l v) ∧
  ∀ b, (∀ v, G.Value x v → Inside b v) → ∀ v, Inside l v → Inside b v

theorem exact_of_closed (hb : ∀ x a, (x,a) ∈ b → G.Good x a) (hc : G.Closed b) (x : X) :
    G.Exact x (fetch b x) := by
  constructor
  · intro v hv
    obtain ⟨t,ht,hm⟩ := hc.covers _ _ hv
    exact ⟨_,(fetch_iff _ _ _).mpr ht,hm⟩
  rintro l hl v ⟨a,ha,hv⟩
  obtain ⟨t,ht,hsub⟩ := (hb x a ((fetch_iff _ _ _).mp ha)).cover l hl
  exact ⟨_,ht,hsub hv⟩

end
end System

/-! Checking linear combinations by bounded search. -/

def pool (α : Type) [Primcodable α] (n : ℕ) : List α :=
  (List.range n).filterMap Encodable.decode

open Filter in
theorem pool_large {α : Type} [Primcodable α] (a : α) :
    ∀ᶠ n in atTop, a ∈ pool α n := by
  apply eventually_atTop.mpr
  refine ⟨Encodable.encode a+1,fun n hn => ?_⟩
  exact List.mem_filterMap.mpr ⟨_,List.mem_range.mpr hn,Encodable.encodek _⟩

section
variable {R : Type} [AddCommGroup R] [Module ℚ R]

def total (l : List (ℚ × R)) := (l.map fun t => t.1 • t.2).sum
def Traces (l : List (ℚ × R)) (a : List R) := ∀ p ∈ l, p.2 ∈ a

theorem total_in {l : List (ℚ × R)} {a : List R} (h : Traces l a) :
    total l ∈ span ℚ (rowSet a) := by
  induction l with
  | nil => exact zero_mem _
  | cons p l ih =>
    rw [total,List.map_cons,List.sum_cons]
    exact add_mem (smul_mem _ _ (subset_span (h p (by simp)))) (ih
      (fun q hq => h _ (List.mem_cons_of_mem _ hq)))

theorem total_exists {a : List R} {v : R} (h : v ∈ span ℚ (rowSet a)) :
    ∃ l, Traces l a ∧ total l = v := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    refine ⟨[(1,x)],?_,by simp [total]⟩
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact hx
  | zero => exact ⟨[],by simp [Traces],by simp [total]⟩
  | add x y _ _ ih ih' =>
    obtain ⟨l,h,rfl⟩ := ih
    obtain ⟨l',h',rfl⟩ := ih'
    refine ⟨l++l',?_,by simp [total]⟩
    intro p hp
    exact (List.mem_append.mp hp).elim (h p) (h' p)
  | smul c x hx ih =>
    obtain ⟨l,h,rfl⟩ := ih
    refine ⟨l.map fun p => (c*p.1,p.2),?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact h q hq
    clear h hx
    induction l with
    | nil => simp [total]
    | cons p l ih =>
      unfold total at *
      simp only [List.map_cons,List.sum_cons,mul_smul,smul_add,ih]

end

namespace System
open Filter

section
variable {X R : Type} [Ring R] [Algebra ℚ R] [Primcodable R] {G : System X R} {b : Rows X R}

def Check (G : System X R) (b : Rows X R) (n : ℕ) :=
  ∀ p ∈ G.need b, ∃ a ∈ fetch b p.1, ∀ v ∈ p.2,
    ∃ l ∈ pool (List (ℚ × R)) n, Traces l a ∧ total l = v

theorem Check.closed {n : ℕ} (h : G.Check b n) : G.Closed b := by
  intro p hp
  obtain ⟨a,ha,hv⟩ := h p hp
  refine ⟨a,ha,span_le.mpr fun v hr => ?_⟩
  obtain ⟨l,_,ht,rfl⟩ := hv v hr
  exact total_in ht

theorem Closed.check_later (h : G.Closed b) : ∀ᶠ n in atTop, G.Check b n := by
  unfold Check
  apply (eventually_all_finite (G.need b).finite_toSet).mpr
  intro p hp
  obtain ⟨a,ha,hspan⟩ := h p hp
  have he : ∀ᶠ n in atTop, ∀ v ∈ p.2,
      ∃ l ∈ pool (List (ℚ × R)) n, Traces l a ∧ total l = v := by
    apply (eventually_all_finite p.2.finite_toSet).mpr
    intro v hv
    obtain ⟨l,h1,h2⟩ := total_exists (hspan (subset_span hv))
    exact (pool_large l).mono (fun _ h' => ⟨_,h',h1,h2⟩)
  exact he.mono fun _ h' => ⟨_,ha,h'⟩

variable [FiniteDimensional ℚ R]

def Pass (G : System X R) (n : ℕ) :=
  G.Check (G.run n.unpair.1).1 n.unpair.2

theorem succeeds (G : System X R) : ∃ n, G.Pass n := by
  obtain ⟨k,hk⟩ := G.covers
  obtain ⟨n,hn⟩ := (closed_of_sound (run_sound G k).1 hk).check_later.exists
  exact ⟨Nat.pair k n,by simpa [Pass] using hn⟩

theorem Pass.exact {n : ℕ} (h : G.Pass n) (x : X) :
    G.Exact x (fetch (G.run n.unpair.1).1 x) := exact_of_closed
  (G.run_sound n.unpair.1).1 (Check.closed h) x

end
end System

/-! Effective arithmetic with the specified enumeration of the rationals.
The dense code is the rank of a sparse code among reduced fractions. -/

namespace RatCode

def sparse (q : ℚ) := Nat.pair (Equiv.intEquivNat q.num) q.den
def dense (q : ℚ) := @Encodable.encode ℚ (Primcodable.toEncodable (self := inferInstance)) q
def valid (n : ℕ) := n ∈ Set.range sparse
def count (n : ℕ) := #((range n).filter valid)

theorem dense_eq (q : ℚ) : dense q = count (sparse q) := by
  let _ : DecidablePred valid := Encodable.decidableRangeEncode ℚ
  change (List.range (sparse q)).countP (fun i => decide (valid i)) = _
  rw [List.countP_eq_length_filter]
  unfold count
  congr 2
  funext i
  congr

theorem p_dense : Primrec dense := Primrec.encode

theorem zig_abs (z : ℤ) : (Equiv.intEquivNat z + 1) / 2 = z.natAbs := by
  cases z with
  | ofNat n => change (2*n+1)/2 = n; omega
  | negSucc n => change (2*n+1+1)/2 = n+1; omega

theorem valid_iff (n : ℕ) : valid n ↔
    0 < n.unpair.2 ∧ ((n.unpair.1 + 1) / 2).Coprime n.unpair.2 := by
  constructor
  · rintro ⟨q,rfl⟩
    rw [sparse,Nat.unpair_pair]
    simpa [zig_abs] using And.intro q.den_pos q.reduced
  rintro ⟨hd,hc⟩
  let z := Equiv.intEquivNat.symm n.unpair.1
  have hz : Equiv.intEquivNat z = n.unpair.1 := Equiv.apply_symm_apply _ _
  rw [← hz,zig_abs] at hc
  refine ⟨⟨z,n.unpair.2,hd.ne',hc⟩,?_⟩
  change Nat.pair (Equiv.intEquivNat z) n.unpair.2 = n
  rw [hz,Nat.pair_unpair]

theorem p_valid : PrimrecPred valid := by
  let a := fun n : ℕ => (n.unpair.1 + 1) / 2
  let b := fun n : ℕ => n.unpair.2
  have ha : Primrec a := Primrec.nat_div.comp
    (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)) (.const 2)
  have hb : Primrec b := Primrec.snd.comp Primrec.unpair
  have h : PrimrecRel (fun i n => ¬(a n % i = 0 ∧ b n % i = 0) ∨ i = 1) := by
    exact (((Primrec.eq.comp (Primrec.nat_mod.comp (ha.comp .snd) .fst) (.const 0)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (hb.comp .snd) .fst) (.const 0))).not.or
      (Primrec.eq.comp .fst (.const 1)))
  apply ((Primrec.nat_lt.comp (.const 0) hb).and
    (h.forall_lt.comp (Primrec.succ.comp hb) Primrec.id)).of_eq
  intro n
  rw [valid_iff]
  apply and_congr_right
  intro hd
  change (∀ i < b n + 1, ¬(a n % i = 0 ∧ b n % i = 0) ∨ i = 1) ↔ (a n).Coprime (b n)
  simp only [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro ht
    exact (ht _ (Nat.lt_succ_of_le (Nat.gcd_le_right _ hd))).resolve_left
      (not_not.mpr ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩)
  intro hc i _
  exact or_iff_not_imp_left.mpr fun h => Nat.dvd_one.mp
    (hc.gcd_eq_one ▸ Nat.dvd_gcd (not_not.mp h).1 (not_not.mp h).2)

theorem p_count : Primrec count :=
  Primrec.list_length.comp ((Primrec.listFilter p_valid).comp Primrec.list_range)

theorem dense_le (q : ℚ) : dense q ≤ sparse q := by
  rw [dense_eq,count]
  exact (card_filter_le _ _).trans (card_range _).le

theorem sparse_le (q : ℚ) : sparse q ≤ Nat.pair (2*dense q) 1 := by
  by_contra! h
  have hlt : dense q + 1 ≤ count (sparse q) := by
    rw [← card_range (dense q+1)]
    apply Finset.card_le_card_of_injOn (fun i => Nat.pair (2*i) 1)
    · intro i hi
      have hle : i ≤ dense q := Nat.le_of_lt_succ (mem_range.mp hi)
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (lt_of_le_of_lt ?_ h),?_⟩
      · rcases hle.eq_or_lt with he|he
        · rw [he]
        exact (Nat.pair_lt_pair_left _ (by omega)).le
      · rw [valid_iff,Nat.unpair_pair]
        exact ⟨Nat.one_pos,Nat.coprime_one_right _⟩
    · intro i _ j _ he
      have hx := congrArg Nat.unpair he
      simp only [Nat.unpair_pair,Prod.mk.injEq] at hx
      omega
  rw [← dense_eq] at hlt
  omega

theorem p_sparse : Primrec sparse := by
  refine Primrec.of_graph ⟨_,Primrec₂.natPair.comp
    (Primrec.nat_mul.comp (.const 2) p_dense) (.const 1),sparse_le⟩ ?_
  have h : PrimrecRel fun q n => valid n ∧ dense q = count n :=
    (p_valid.comp .snd).and (Primrec.eq.comp (p_dense.comp .fst) (p_count.comp .snd))
  apply h.of_eq
  intro q n
  constructor
  · rintro ⟨⟨p,rfl⟩,he⟩
    rw [← dense_eq] at he
    have he' : q = p := @Encodable.encode_injective ℚ
      (Primcodable.toEncodable (self := inferInstance)) _ _ he
    rw [he']
  rintro rfl
  exact ⟨⟨q,rfl⟩,dense_eq q⟩

end RatCode

namespace RatCode
section
variable {α β : Type} [Primcodable α] [Primcodable β]
  {f g : α → ℤ}

def Z (f : α → ℤ) : Prop :=
  ∃ a b : α → ℕ, Primrec a ∧ Primrec b ∧ ∀ x, f x = (a x : ℤ) - b x

theorem Z.pair {a b : α → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Z fun x => (a x : ℤ) - b x := ⟨a,b,ha,hb,fun _ => rfl⟩

theorem Z.nat {a : α → ℕ} (ha : Primrec a) : Z fun x => (a x : ℤ) :=
  ⟨a,fun _ => 0,ha,.const 0,by simp⟩

theorem Z.comp (hf : Z f) {p : β → α} (hp : Primrec p) : Z fun x => f (p x) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  exact ⟨_,_,ha.comp hp,hb.comp hp,fun x => h (p x)⟩

theorem Z.add (hf : Z f) (hg : Z g) : Z fun x => f x + g x := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨_,_,Primrec.nat_add.comp ha hc,Primrec.nat_add.comp hb hd,?_⟩
  intro x
  simp only [h,k,Nat.cast_add]
  ring

theorem Z.mul (hf : Z f) (hg : Z g) : Z fun x => f x * g x := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨_,_,Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd),
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc),?_⟩
  intro x
  simp only [h,k,Nat.cast_add,Nat.cast_mul]
  ring

theorem Z.abs (hf : Z f) : Primrec fun x => (f x).natAbs := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  apply (Primrec.nat_add.comp (Primrec.nat_sub.comp ha hb)
    (Primrec.nat_sub.comp hb ha)).of_eq
  intro x
  have := h x
  omega

theorem Z.eq (hf : Z f) (hg : Z g) : PrimrecPred fun x => f x = g x := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  apply (Primrec.eq.comp (Primrec.nat_add.comp ha hd) (Primrec.nat_add.comp hb hc)).of_eq
  intro x
  have := h x
  have := k x
  omega

theorem p_num : Z Rat.num := by
  let s := fun q : ℚ => Equiv.intEquivNat q.num
  have hs : Primrec s := (Primrec.fst.comp (Primrec.unpair.comp p_sparse)).of_eq
    (fun q => by simp [sparse,s])
  have hu : Primrec (fun q => s q / 2) := Primrec.nat_div.comp hs (.const 2)
  have hv := Primrec.eq.comp (Primrec.nat_mod.comp hs (.const 2)) (.const 0)
  refine ⟨_,_,Primrec.ite hv hu (.const 0),Primrec.ite hv (.const 0) (Primrec.succ.comp hu),?_⟩
  intro q
  dsimp only [s]
  suffices ∀ z : ℤ, z =
      ((if Equiv.intEquivNat z % 2 = 0 then Equiv.intEquivNat z / 2 else 0 : ℕ) : ℤ) -
      ((if Equiv.intEquivNat z % 2 = 0 then 0 else (Equiv.intEquivNat z / 2).succ : ℕ) : ℤ) from
    this q.num
  intro z
  cases z with
  | ofNat n =>
    rw [show Equiv.intEquivNat (.ofNat n) = 2*n from rfl]
    rw [show Int.ofNat n = (n : ℤ) from rfl]
    split <;> omega
  | negSucc n =>
    rw [show Equiv.intEquivNat (.negSucc n) = 2*n+1 from rfl]
    split <;> omega

theorem p_den : Primrec Rat.den :=
  (Primrec.snd.comp (Primrec.unpair.comp p_sparse)).of_eq (fun q => by simp [sparse])

end
end RatCode

namespace RatCode

theorem dense_bound {q : ℚ} {n : ℤ} {d : ℕ} (hd : 0 < d)
    (he : q.num * d = n * q.den) : dense q ≤ Nat.pair (2*n.natAbs) d := by
  have h := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  have hden : q.den ≤ d := Nat.le_of_dvd hd
    (q.reduced.symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _))
  have hnum : q.num.natAbs ≤ n.natAbs := Nat.le_of_mul_le_mul_right
    (h.le.trans (Nat.mul_le_mul_left _ hden)) hd
  have hz := zig_abs q.num
  have h1 : Equiv.intEquivNat q.num ≤ 2*n.natAbs := by omega
  apply (dense_le q).trans
  unfold sparse
  apply le_trans (b := Nat.pair (2*n.natAbs) q.den)
  · rcases h1.eq_or_lt with he|he
    · rw [he]
    exact (Nat.pair_lt_pair_left _ he).le
  rcases hden.eq_or_lt with he|he
  · rw [he]
  exact (Nat.pair_lt_pair_right _ he).le

theorem den_test (q p : ℚ) {n : ℤ} {d : ℕ} (hd : 0 < d)
    (he : q.num * d = n * q.den) : p.num * d = n * p.den ↔ q = p := by
  have hd' : (d : ℤ) ≠ 0 := by omega
  have hp : (p.den : ℤ) ≠ 0 := by have := p.den_pos; omega
  have hq : (q.den : ℤ) ≠ 0 := by have := q.den_pos; omega
  have he' := (Rat.divInt_eq_divInt_iff hq hd').mpr he
  rw [Rat.num_divInt_den] at he'
  rw [← Rat.divInt_eq_divInt_iff hp hd',Rat.num_divInt_den,← he',eq_comm]

theorem p_rat {α : Type} [Primcodable α] {f : α → ℚ} {n : α → ℤ} {d : α → ℕ}
    (hn : Z n) (hd : Primrec d) (hp : ∀ x, 0 < d x)
    (he : ∀ x, (f x).num * d x = n x * (f x).den) : Primrec f := by
  apply Primrec.encode_iff.mp
  apply Primrec.of_graph
  · exact ⟨_,Primrec₂.natPair.comp (Primrec.nat_mul.comp (.const 2) hn.abs) hd,
      fun x => dense_bound (hp x) (he x)⟩
  let g := Denumerable.ofNat ℚ
  have hg : Primrec g := Primrec.ofNat _
  have h : PrimrecRel (fun x i => (g i).num * d x = n x * (g i).den) :=
    ((p_num.comp (hg.comp .snd)).mul (Z.nat (hd.comp .fst))).eq
      ((hn.comp .fst).mul (Z.nat (p_den.comp (hg.comp .snd))))
  apply h.of_eq
  intro x i
  rw [den_test (f x) _ (hp x) (he x)]
  constructor
  · rintro h
    rw [h]
    exact Denumerable.encode_ofNat _
  rintro rfl
  exact (Denumerable.ofNat_encode _).symm

theorem p_add : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  apply Primrec₂.mk
  apply p_rat (((p_num.comp .fst).mul (Z.nat (p_den.comp .snd))).add
    ((p_num.comp .snd).mul (Z.nat (p_den.comp .fst))))
    (Primrec.nat_mul.comp (p_den.comp .fst) (p_den.comp .snd))
    (fun p => Nat.mul_pos p.1.den_pos p.2.den_pos)
  intro p
  rw [Nat.cast_mul,← mul_assoc]
  exact Rat.add_num_den' _ _

theorem p_mul : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  apply Primrec₂.mk
  apply p_rat ((p_num.comp .fst).mul (p_num.comp .snd))
    (Primrec.nat_mul.comp (p_den.comp .fst) (p_den.comp .snd))
    (fun p => Nat.mul_pos p.1.den_pos p.2.den_pos)
  intro p
  rw [Nat.cast_mul,← mul_assoc]
  exact Rat.mul_num_den' _ _

end RatCode

/-! Primitive recursive operations used by the search. -/

structure Effective (R : Type) [Ring R] [Algebra ℚ R] [Primcodable R] : Prop where
  add : Primrec₂ ((· + ·) : R → R → R)
  mul : Primrec₂ ((· * ·) : R → R → R)
  smul : Primrec₂ ((· • ·) : ℚ → R → R)

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

local instance squareCode (n : ℕ) : Primcodable (Square n) :=
  Primcodable.ofEquiv (Fin n → Fin n → ℚ) Matrix.of.symm

section
variable {α σ : Type} [Primcodable α] [Primcodable σ] {n : ℕ}

theorem p_by_fin {f : α → Fin n → σ} (h : ∀ i, Primrec fun x => f x i) :
    Primrec f :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁.mpr h).swap)

theorem p_square {f : α → Square n} (h : ∀ i j, Primrec fun x => f x i j) : Primrec f := by
  apply (Primrec.of_equiv_iff Matrix.of.symm).mp
  exact p_by_fin (fun i => p_by_fin (h i))

theorem p_entry {f : α → Square n} (h : Primrec f) (i j : Fin n) :
    Primrec fun x => f x i j := by
  have h' := (Primrec.of_equiv_iff Matrix.of.symm).mpr h
  exact Primrec.fin_app.comp (Primrec.fin_app.comp h' (.const i)) (.const j)

theorem p_sum {ι : Type} (s : Finset ι) (f : α → ι → ℚ)
    (h : ∀ i, Primrec fun x => f x i) : Primrec fun x => ∑ i ∈ s, f x i := by
  induction s using Finset.induction_on with
  | empty => simp; exact .const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact RatCode.p_add.comp (h i) ih

theorem square_effective (n : ℕ) : Effective (Square n) := by
  constructor
  · apply Primrec₂.mk
    exact p_square fun i j => RatCode.p_add.comp (p_entry .fst i j) (p_entry .snd i j)
  · apply Primrec₂.mk
    apply p_square
    intro i j
    simp only [Matrix.mul_apply]
    apply p_sum
    exact fun k => RatCode.p_mul.comp (p_entry .fst i k) (p_entry .snd k j)
  · apply Primrec₂.mk
    exact p_square fun i j => RatCode.p_mul.comp .fst (p_entry .snd i j)

end

section
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem p_all {l : α → List β} {p : α → β → Prop}
    (hl : Primrec l) (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    PrimrecPred fun x => ∀ a ∈ l x, p x a :=
  (PrimrecRel.swap (r := p) hp).forall_mem_list.comp hl Primrec.id

theorem p_some {l : α → List β} {p : α → β → Prop}
    (hl : Primrec l) (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    PrimrecPred fun x => ∃ a ∈ l x, p x a :=
  (PrimrecRel.swap (r := p) hp).exists_mem_list.comp hl Primrec.id

theorem p_mem {l : α → List β} {a : α → β} (ha : Primrec a) (hl : Primrec l) :
    PrimrecPred fun x => a x ∈ l x := by
  have he : PrimrecPred fun x => ∃ b ∈ l x, b = a x :=
    p_some hl (Primrec.eq.comp .snd (ha.comp .fst))
  exact he.of_eq (by simp)

theorem p_map {l : α → List β} {g : α → β → γ}
    (hl : Primrec l) (hg : Primrec fun x : α × β => g x.1 x.2) :
    Primrec fun x => (l x).map (g x) := Primrec.list_map hl hg

theorem p_flat {l : α → List β} {g : α → β → List γ}
    (hl : Primrec l) (hg : Primrec fun x : α × β => g x.1 x.2) :
    Primrec fun x => (l x).flatMap (g x) := Primrec.list_flatMap hl hg

theorem p_fetch : Primrec₂ (@fetch α β) := by
  apply Primrec₂.mk
  unfold fetch
  apply p_flat .fst
  apply Primrec.ite
  · exact Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .fst)
  · exact Primrec.list_cons.comp (Primrec.snd.comp .snd) (.const [])
  · exact .const _

theorem p_pool : Primrec (pool α) :=
  Primrec.listFilterMap Primrec.list_range (Primrec.decode.comp Primrec.snd)

end

namespace Effective
open Primrec
section
variable {R : Type} [Ring R] [Algebra ℚ R] [Primcodable R] (h : Effective R)

include h in
theorem p_grid : Primrec₂ (@grid R _) := by
  apply Primrec₂.mk
  unfold grid
  apply p_flat .fst
  apply p_map (snd.comp fst)
  exact h.mul.comp (snd.comp fst) snd

include h in
theorem p_total : Primrec (@total R _ _) := by
  unfold total
  simp only [List.sum_eq_foldr]
  apply Primrec.list_foldr (h := fun _ p => p.1 + p.2) _ (.const 0)
  · exact h.add.comp (fst.comp snd) (snd.comp snd)
  apply p_map .id
  exact h.smul.comp (fst.comp snd) (snd.comp snd)

include h in
theorem p_spin {α : Type} [Primcodable α] {L U : α → R} {a : α → List R} (D N : ℕ)
    (hL : Primrec L) (hU : Primrec U) (ha : Primrec a) :
    Primrec fun x => spin D N (L x) (U x) (a x) := by
  unfold spin
  apply p_flat (.const _)
  apply p_map (ha.comp .fst)
  apply Primrec.nat_iterate
  · exact nat_mul.comp (.const D) (nat_add.comp (.const N) (snd.comp fst))
  · exact .snd
  apply Primrec₂.mk
  exact h.mul.comp (h.mul.comp (hL.comp (fst.comp (fst.comp fst))) snd)
    (hU.comp (fst.comp (fst.comp fst)))

end
end Effective

def sysEquiv (X R : Type) : System X R ≃ List (X × R) × List (X × X × X) :=
  ⟨fun G => (G.seeds,G.rules),fun d => ⟨d.1,d.2⟩,fun _ => rfl,fun _ => rfl⟩

local instance systemCode (X R : Type) [Primcodable X] [Primcodable R] :
    Primcodable (System X R) := Primcodable.ofEquiv _ (sysEquiv X R)

namespace Effective
open Primrec
section
variable {X R : Type} [Primcodable X] [Primcodable R]

theorem p_seeds : Primrec (@System.seeds X R) :=
  Primrec.fst.comp (Primrec.of_equiv (e := sysEquiv X R))

theorem p_rules : Primrec (@System.rules X R) :=
  Primrec.snd.comp (Primrec.of_equiv (e := sysEquiv X R))

variable [Ring R] [Algebra ℚ R] (h : Effective R)
include h

theorem p_need (X : Type) [Primcodable X] : Primrec₂ (@System.need X R _) := by
  apply Primrec₂.mk
  unfold System.need
  apply list_append.comp
  · apply p_map (p_seeds.comp Primrec.fst)
    exact (Primrec.fst.comp Primrec.snd).pair (list_cons.comp (Primrec.snd.comp Primrec.snd) (.const []))
  apply p_flat (p_rules.comp Primrec.fst)
  apply p_flat (p_fetch.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  apply p_map (p_fetch.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  exact (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair (h.p_grid.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem p_paths (X : Type) [Primcodable X] : Primrec₂ (@System.addPaths X R _) := by
  apply Primrec₂.mk
  unfold System.addPaths
  apply list_append.comp
  · apply p_map (Primrec.fst.comp Primrec.snd)
    exact (Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp Primrec.snd).pair (.const (1,1)))
  apply p_flat (p_rules.comp Primrec.fst)
  apply list_append.comp
  · apply p_flat (p_fetch.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    apply p_map (list_flatten.comp (p_fetch.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    exact (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
        (h.mul.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)))
  apply p_flat (p_fetch.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  apply p_map (list_flatten.comp (p_fetch.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  exact (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
    ((h.mul.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))

theorem p_loops (X : Type) [Primcodable X] (D N : ℕ) :
    Primrec (System.addLoops (X := X) (R := R) D N) := by
  unfold System.addLoops
  apply p_flat Primrec.snd
  apply Primrec.ite
  · exact Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  · apply p_flat (p_fetch.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    apply list_cons.comp
    · apply Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      apply p_map Primrec.snd
      exact h.mul.comp (h.mul.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))) Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
    apply list_cons.comp _ (.const [])
    exact (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (h.p_spin D N
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd)
  exact .const _

variable [FiniteDimensional ℚ R]

theorem p_grow (X : Type) [Primcodable X] : Primrec₂ (System.grow (X := X) (R := R)) := by
  apply Primrec₂.mk
  exact (list_append.comp (list_append.comp (Primrec.fst.comp Primrec.snd) ((h.p_need X).comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
    ((h.p_loops X _ _).comp Primrec.snd)).pair
      (list_append.comp (Primrec.snd.comp Primrec.snd) ((h.p_paths X).comp Primrec.fst Primrec.snd))

theorem p_run (X : Type) [Primcodable X] : Primrec₂ (System.run (X := X) (R := R)) := by
  apply Primrec₂.mk
  unfold System.run
  apply nat_iterate Primrec.snd (.const _)
  exact (h.p_grow X).comp (Primrec.fst.comp Primrec.fst) Primrec.snd

end
end Effective

namespace Effective
open Primrec

section
variable {X R : Type} [Primcodable X] [Primcodable R] [Ring R] [Algebra ℚ R]
  (h : Effective R)

include h in
theorem p_check {α : Type} [Primcodable α] {G : α → System X R} {b : α → Rows X R}
    {n : α → ℕ} (hg : Primrec G) (hb : Primrec b) (hn : Primrec n) :
    PrimrecPred fun x => (G x).Check (b x) (n x) := by
  unfold System.Check
  apply p_all ((h.p_need X).comp hg hb)
  apply p_some (p_fetch.comp (hb.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  apply p_all (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  apply p_some (p_pool.comp (hn.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  apply PrimrecPred.and
  · unfold Traces
    apply p_all Primrec.snd
    exact p_mem (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.eq.comp (h.p_total.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)

variable [FiniteDimensional ℚ R]

def attempt (x : X) (G : System X R) (n : ℕ) :=
  if G.Pass n then some (fetch (G.run n.unpair.1).1 x) else none

include h in
theorem p_attempt (x : X) : Primrec₂ (attempt (R := R) x) := by
  apply Primrec₂.mk
  unfold attempt
  have hr : Primrec (fun p : System X R × ℕ => (p.1.run p.2.unpair.1).1) :=
    Primrec.fst.comp ((h.p_run X).comp Primrec.fst (Primrec.fst.comp (unpair.comp Primrec.snd)))
  exact Primrec.ite (h.p_check Primrec.fst hr (Primrec.snd.comp (unpair.comp Primrec.snd)))
    (option_some.comp (p_fetch.comp hr (.const x))) (.const none)

include h in
theorem solve (x : X) : ∃ f : System X R → List (List R), Computable f ∧
    ∀ G : System X R, G.Exact x (f G) := by
  let search := fun G : System X R => Nat.rfindOpt (attempt x G)
  have hd (G : System X R) : (search G).Dom := by
    obtain ⟨n,hn⟩ := G.succeeds
    apply Nat.rfindOpt_dom.mpr
    exact ⟨n,_,by rw [attempt,if_pos hn]; exact rfl⟩
  refine ⟨fun G => (search G).get (hd G),
    (Partrec.rfindOpt (h.p_attempt x).to_comp).of_eq_tot (fun G => Part.get_mem (hd G)),?_⟩
  intro G
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (Part.get_mem (hd G))
  unfold attempt at hn
  split at hn
  · rename_i hp
    dsimp only
    rw [← Option.mem_some_iff.mp hn]
    exact System.Pass.exact hp x
  · contradiction

end
end Effective

/-! Passage from the given grammar to a finite binary system.
States are lists of symbols. Only finitely many of them occur in the system. -/

namespace Binary
open Relation

abbrev Word (t k : ℕ) := List (Symb t k)
abbrev Rule (t k : ℕ) := Word t k × Word t k × Word t k

variable {t k n : ℕ}

def cuts (w : Word t k) : List (Rule t k) :=
  List.recOn w [] fun a b r => (a::b,[a],b) :: r

def setup (G : Gram t k) (M : Fin k → Mat n) : System (Word t k) (Square n) where
  seeds := ([],1) :: List.ofFn fun a => ([Sum.inr a],Matrix.of (M a))
  rules := G.flatMap fun p => ([Sum.inl p.1],p.2,[]) :: cuts p.2

variable {G : Gram t k} {M : Fin k → Mat n}
  {u u' w w' : Word t k} {v : Square n}

theorem append_steps (hu : ReflTransGen (Step G) u u') (hw : ReflTransGen (Step G) w w') :
    ReflTransGen (Step G) (u++w) (u'++w') := by
  have hl : ReflTransGen (Step G) (u++w) (u'++w) := by
    refine ReflTransGen.lift (p := Step G) (fun s => s ++ w) ?_ _ _ hu
    rintro _ _ ⟨p,s,a,r,hr,rfl,rfl⟩
    exact ⟨p,s++w,a,r,hr,by simp,by simp⟩
  apply hl.trans
  refine ReflTransGen.lift (p := Step G) (fun s => u' ++ s) ?_ _ _ hw
  rintro _ _ ⟨p,s,a,r,hr,rfl,rfl⟩
  exact ⟨u'++p,s,a,r,hr,by simp,by simp⟩

theorem cut_eq {r : Word t k} (h : (w,u,u') ∈ cuts r) : w = u ++ u' := by
  induction r with
  | nil => cases h
  | cons a r ih =>
    change (w,u,u') ∈ (a::r,[a],r) :: cuts r at h
    rcases List.mem_cons.mp h with he|he
    · cases he; rfl
    exact ih he

theorem rule_step (h : (w,u,u') ∈ (setup G M).rules) :
    ReflTransGen (Step G) w (u++u') := by
  obtain ⟨⟨a,r⟩,hr,h'⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h' with he|he
  · cases he
    exact .single ⟨[],[],a,r,hr,rfl,rfl⟩
  rw [cut_eq he]

theorem value_derives (h : (setup G M).Value w v) :
    ∃ l : List (Fin k), ReflTransGen (Step G) w (l.map Sum.inr) ∧
      Matrix.of (prod M l) = v := by
  induction h with
  | seed h =>
    rcases List.mem_cons.mp h with he|he
    · cases he
      exact ⟨[],.refl,rfl⟩
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp he
    cases ha
    exact ⟨[a],.refl,by simp [prod]⟩
  | node h _ _ ih ih' =>
    obtain ⟨l,hl,rfl⟩ := ih
    obtain ⟨r,hr,rfl⟩ := ih'
    exact ⟨l++r,by rw [List.map_append]; exact (rule_step h).trans (append_steps hl hr),
      by simp [prod,List.prod_append]⟩

inductive Eval (G : Gram t k) (M : Fin k → Mat n) : Word t k → Square n → Prop
  | nil : Eval G M [] 1
  | cons {a : Symb t k} {r : Word t k} {b c : Square n} :
      (setup G M).Value [a] b → Eval G M r c → Eval G M (a::r) (b*c)

theorem eval_letters (G : Gram t k) (M : Fin k → Mat n) (l : List (Fin k)) :
    Eval G M (l.map Sum.inr) (Matrix.of (prod M l)) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (.seed (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨a,rfl⟩))) ih

theorem eval_split (hu : ∀ p ∈ cuts u, p ∈ (setup G M).rules)
    (h : Eval G M (u++w) v) :
    ∃ a b, (setup G M).Value u a ∧ Eval G M w b ∧ a*b = v := by
  induction u generalizing v with
  | nil => exact ⟨1,v,.seed (List.mem_cons_self),h,one_mul _⟩
  | cons s u ih =>
    change ∀ p ∈ (s::u,[s],u)::cuts u, p ∈ (setup G M).rules at hu
    cases h with
    | @cons _ _ a b ha hb =>
      obtain ⟨c,d,hc,hd,rfl⟩ := ih (fun p hp => hu p (List.mem_cons_of_mem _ hp)) hb
      exact ⟨_,_,.node (hu _ List.mem_cons_self) ha hc,hd,mul_assoc _ _ _⟩

theorem eval_step (h : Step G u u') (e : Eval G M u' v) : Eval G M u v := by
  obtain ⟨p,s,a,r,hr,rfl,rfl⟩ := h
  simp only [List.append_assoc] at e ⊢
  induction p generalizing v with
  | nil =>
    obtain ⟨b,c,hb,hc,rfl⟩ := eval_split (u := r) (w := s)
      (fun q hq => List.mem_flatMap.mpr ⟨_,hr,List.mem_cons_of_mem _ hq⟩) e
    have hh : (setup G M).Value [Sum.inl a] (b*1) :=
      .node (List.mem_flatMap.mpr ⟨_,hr,List.mem_cons_self⟩) hb (.seed List.mem_cons_self)
    rw [mul_one] at hh
    exact .cons hh hc
  | cons t p ih =>
    cases e with
    | cons ht hp => exact .cons ht (ih hp)

theorem derives_value {l : List (Fin k)} {a : Fin t}
    (h : ReflTransGen (Step G) [Sum.inl a] (l.map Sum.inr)) (M : Fin k → Mat n) :
    (setup G M).Value [Sum.inl a] (Matrix.of (prod M l)) := by
  have he : Eval G M [Sum.inl a] (Matrix.of (prod M l)) :=
    ReflTransGen.head_induction_on (motive := fun u _ => Eval G M u (Matrix.of (prod M l)))
      h (eval_letters _ _ _) (fun h _ ih => eval_step h ih)
  generalize Matrix.of (prod M l) = v at he ⊢
  cases he with
  | cons hv hn =>
    cases hn
    simpa using hv

end Binary

namespace Binary
open Primrec

variable {t k n : ℕ}

theorem p_cuts : Primrec (@cuts t k) := by
  unfold cuts
  apply Primrec.list_rec (h := fun _ p => (p.1::p.2.1,[p.1],p.2.1) :: p.2.2) .id (.const [])
  apply Primrec₂.mk
  exact list_cons.comp
    ((list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
      ((list_cons.comp (Primrec.fst.comp Primrec.snd) (.const [])).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

theorem p_setup : Primrec₂ (@setup t k n) := by
  apply Primrec₂.mk
  apply (Primrec.of_equiv_iff (sysEquiv _ _)).mp
  change Primrec (fun p : Gram t k × (Fin k → Mat n) =>
    ((setup p.1 p.2).seeds,(setup p.1 p.2).rules))
  unfold setup
  apply Primrec.pair
  · apply list_cons.comp (.const _)
    apply list_ofFn
    intro i
    exact (Primrec.const _).pair ((Primrec.of_equiv_symm (e := Matrix.of.symm)).comp
      (fin_app.comp Primrec.snd (.const i)))
  apply p_flat .fst
  apply list_cons.comp
  · exact (list_cons.comp (sumInl.comp (Primrec.fst.comp Primrec.snd)) (.const [])).pair
      ((Primrec.snd.comp Primrec.snd).pair (.const []))
  exact p_cuts.comp (Primrec.snd.comp Primrec.snd)

def writeRows (b : List (List (Square n))) :=
  b.map fun a => a.map Matrix.of.symm

def readRows (b : List (List (Mat n))) :=
  b.map fun a => a.map Matrix.of

theorem p_write : Primrec (@writeRows n) := by
  unfold writeRows
  apply p_map .id
  apply p_map .snd
  exact (Primrec.of_equiv (e := Matrix.of.symm)).comp Primrec.snd

theorem read_write (b : List (List (Square n))) : readRows (writeRows b) = b := by
  simp [readRows,writeRows,Function.comp_def]

theorem inside (b : List (List (Mat n))) (v : Mat n) :
    v ∈ unionOf b ↔ Inside (readRows b) (Matrix.of v) := by
  have he (a : List (Mat n)) : rowSet (a.map Matrix.of) =
      {w : Square n | ∃ z ∈ a, w = Matrix.of z} := by
    ext w
    simp [rowSet,eq_comm]
  simp only [unionOf,Set.mem_iUnion,Set.mem_ofPred_eq,Inside,readRows,List.mem_map]
  constructor
  · rintro ⟨a,ha,hv⟩
    exact ⟨_,⟨_,ha,rfl⟩,by rwa [he]⟩
  rintro ⟨_,⟨a,ha,rfl⟩,hv⟩
  exact ⟨a,ha,by rwa [he] at hv⟩

theorem answer (ht : 0 < t) (G : Gram t k) (M : Fin k → Mat n) (b : List (List (Square n)))
    (h : (setup G M).Exact [Sum.inl ⟨0,ht⟩] b) :
    IsSmallest (prod M '' language G ht) (writeRows b) := by
  constructor
  · rintro _ ⟨w,hw,rfl⟩
    rw [inside,read_write]
    exact h.1 _ (derives_value hw M)
  intro C hC v hv
  rw [inside,read_write] at hv
  rw [inside]
  apply h.2 _ _ _ hv
  intro y hy
  obtain ⟨w,hw,rfl⟩ := value_derives hy
  exact (inside _ _).mp (hC ⟨w,hw,rfl⟩)

theorem result (t k n : ℕ) (ht : 0 < t) :
    ∃ F : Gram t k × (Fin k → Mat n) → List (List (Mat n)), Computable F ∧
      ∀ (G : Gram t k) (M : Fin k → Mat n),
        IsSmallest (prod M '' language G ht) (F (G,M)) := by
  let x : Word t k := [Sum.inl ⟨0,ht⟩]
  obtain ⟨f,hf,he⟩ := (square_effective n).solve x
  exact ⟨_,p_write.to_comp.comp (hf.comp (Primrec₂.uncurry.mpr p_setup).to_comp),
    fun G M => answer ht G M _ (he _)⟩

end Binary

end
end Compression
end OMA.S_zariski_closure_context_free

theorem OMA.solution : type_of% @OMA.S_zariski_closure_context_free.main := by
  exact OMA.S_zariski_closure_context_free.Compression.Binary.result

