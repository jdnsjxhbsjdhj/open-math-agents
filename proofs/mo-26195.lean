import OMAStatements.S_mo_26195
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Generators for Hecke algebra quotients (MathOverflow 26195)

We prove that for all `k, r, n : ℕ` with `2 ≤ k` and `k + 2 ≤ r` and every primitive `r`-th root of
unity `q ∈ ℂ`, the kernel of Wenzl's `(k, r)`-quotient of the type-`A` Iwahori-Hecke algebra
`H_n(q)` is generated as a two-sided ideal by the idempotent projection `rowProjector q (r - k + 1)`
of the `1`-row Young diagram `(r - k + 1)` and the idempotent projection `colProjector q (k + 1)` of
the `1`-column Young diagram `(1^{k + 1})`.

## Proof outline
1. **Hecke calculus and Jones spanning**: We prove the Jones double-coset decomposition
   `H_{n + 1}(q) = ι(H_n(q)) + ι(H_n(q)) T_{n - 1} ι(H_n(q))`, braid-conjugation invariance of
   shifted parabolic subalgebras inside every two-sided ideal, and the eigenvalue equations for the
   `1`-row and `1`-column symmetrizers.
2. **Combinatorics of `(k, r)`-diagrams and paths**: We prove the corner-counting dichotomy
   (`|Rem μ| + 1 = |Add μ|` for interior `μ`, `|Rem μ| = |Add μ|` on the row or column wall),
   off-diagonal join admissibility, adjacent-swap connectedness of `KRTableau lam`, and the axial
   distance bounds at primitive `r`-th roots of unity.
3. **Wenzl representations and surjectivity**: We verify the Hecke relations for `wenzlGenOp`,
   compute the Jucys-Murphy spectrum `L_s e_t = q^{c_s(t)} e_t`, show joint residue tuples separate
   all pairs `(lam, t)`, deduce surjectivity of `krMap : H_n(q) →ₐ[ℂ] ∏_lam End_ℂ(KRModule lam)`,
   and prove `twoProjectorGenerators q k r n ⊆ krQuotientKernel q k r n`.
4. **Boundary common eigenvectors**: On the row wall (`μ_{k - 1} = 0`, `μ_0 = r - k`), the uniform
   sum over skew-row extensions of `τ_i = μ_{i + 1}` is a nonzero `[r - k]_q!`-eigenvector of the
   tail-shifted `rowSymSum q (r - k)`. On the column wall (`1 ≤ μ_{k - 1}`), the axial-inversion
   weighted sum over skew-column extensions of `σ_i = μ_i - 1` is a nonzero `[k]_{q⁻¹}!`-eigenvector
   of the tail-shifted `colAntisymSum q k`. Combined with the left coset factorizations of
   `rowSymSum q (r - k + 1)` and `colAntisymSum q (k + 1)`, both boundary cases express matrix units
   of `μ` inside the double-coset span of `T_{n - 1}` modulo the two-projector ideal.
5. **Inductive dimension count**: By induction on `n`, using restriction of matrix units from
   `H_{n - 2}(q)` to reduce `T_{n - 1}` double cosets, boundary eigenvector elimination, and an
   explicit injection from a spanning family of `H_{n + 1}(q) / I_{n + 1}` into
   `Σ lam ∈ Λ_{n + 1}^{(k, r)}, KRTableau lam × KRTableau lam`, we show the quotient map
   `H_n(q) / I_n →ₐ[ℂ] ∏_lam End_ℂ(KRModule lam)` is bijective for every `n : ℕ`.
-/

namespace MO26195Proof

open OMA.S_mo_26195

/-! ## Section 1: Hecke algebra calculus, Jones spanning, braid shifts, and `1`-row/`1`-col sums -/

lemma heckeGen_quad (q : ℂ) {n : ℕ} (i : Fin (n - 1)) :
    (heckeGen q i - algebraMap ℂ (HeckeAlgebra q n) q) * (heckeGen q i + 1) = 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (HeckeRel.quad (q := q) (n := n) i)
  simpa only [map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes, heckeGen] using h

lemma heckeGen_sq (q : ℂ) {n : ℕ} (i : Fin (n - 1)) :
    heckeGen q i * heckeGen q i = (q - 1) • heckeGen q i + algebraMap ℂ (HeckeAlgebra q n) q := by
  have h2 : heckeGen q i * heckeGen q i +
      (heckeGen q i - q • heckeGen q i - algebraMap ℂ (HeckeAlgebra q n) q) = 0 := by
    rw [Algebra.smul_def]
    calc heckeGen q i * heckeGen q i +
          (heckeGen q i - algebraMap ℂ _ q * heckeGen q i - algebraMap ℂ _ q)
        = heckeGen q i * heckeGen q i + heckeGen q i -
            (algebraMap ℂ _ q * heckeGen q i + algebraMap ℂ _ q) := by abel
      _ = 0 := by
        have h' := heckeGen_quad q i
        rw [sub_mul, mul_add, mul_add, mul_one, mul_one] at h'
        exact h'
  have hsub : (q - 1) • heckeGen q i = q • heckeGen q i - heckeGen q i := by
    rw [sub_eq_add_neg q 1, add_smul, neg_smul, one_smul, ← sub_eq_add_neg]
  rw [hsub]
  calc heckeGen q i * heckeGen q i
      = heckeGen q i * heckeGen q i +
          (heckeGen q i - q • heckeGen q i - algebraMap ℂ _ q) +
          ((q • heckeGen q i - heckeGen q i) + algebraMap ℂ _ q) := by abel
    _ = (q • heckeGen q i - heckeGen q i) + algebraMap ℂ _ q := by rw [h2, zero_add]

lemma heckeGen_braid (q : ℂ) {n : ℕ} {i j : Fin (n - 1)} (h : j.1 = i.1 + 1) :
    heckeGen q i * heckeGen q j * heckeGen q i =
      heckeGen q j * heckeGen q i * heckeGen q j := by
  have hr := RingQuot.mkAlgHom_rel ℂ (HeckeRel.braid (q := q) (n := n) i j h)
  simpa only [map_mul, heckeGen] using hr

lemma heckeGen_comm (q : ℂ) {n : ℕ} {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1) :
    heckeGen q i * heckeGen q j = heckeGen q j * heckeGen q i := by
  have hr := RingQuot.mkAlgHom_rel ℂ (HeckeRel.comm (q := q) (n := n) i j h)
  simpa only [map_mul, heckeGen] using hr

lemma heckeGen_comm_ne (q : ℂ) {n : ℕ} {i j : Fin (n - 1)}
    (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    heckeGen q i * heckeGen q j = heckeGen q j * heckeGen q i := by
  rcases h with h1 | h2
  · exact heckeGen_comm q h1
  · exact (heckeGen_comm q h2).symm

/-- Universal property of `HeckeAlgebra q n`. -/
noncomputable def heckeLift {q : ℂ} {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (f : Fin (n - 1) → A)
    (hquad : ∀ i : Fin (n - 1), (f i - algebraMap ℂ A q) * (f i + 1) = 0)
    (hbraid : ∀ i j : Fin (n - 1), j.1 = i.1 + 1 → f i * f j * f i = f j * f i * f j)
    (hcomm : ∀ i j : Fin (n - 1), i.1 + 2 ≤ j.1 → f i * f j = f j * f i) :
    HeckeAlgebra q n →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ f, by
      intro x y hxy
      induction hxy with
      | quad i =>
        simp only [map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes,
          FreeAlgebra.lift_ι_apply, hquad i]
      | braid i j hij =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, hbraid i j hij]
      | comm i j hij =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, hcomm i j hij]⟩

lemma heckeLift_gen {q : ℂ} {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (f : Fin (n - 1) → A) (hquad hbraid hcomm) (i : Fin (n - 1)) :
    heckeLift (q := q) f hquad hbraid hcomm (heckeGen q i) = f i := by
  simp [heckeLift, heckeGen]

/-- Induction principle on `HeckeAlgebra q n` as a `ℂ`-algebra generated by `heckeGen q i`. -/
lemma hecke_induction {q : ℂ} {n : ℕ} {P : HeckeAlgebra q n → Prop}
    (halg : ∀ c : ℂ, P (algebraMap ℂ (HeckeAlgebra q n) c))
    (hgen : ∀ i : Fin (n - 1), P (heckeGen q i))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y))
    (x : HeckeAlgebra q n) : P x := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (HeckeRel q n) x
  induction u using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact halg c
  | grade1 i => exact hgen i
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb

lemma hecke_algHom_ext {q : ℂ} {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {f g : HeckeAlgebra q n →ₐ[ℂ] A}
    (h : ∀ i : Fin (n - 1), f (heckeGen q i) = g (heckeGen q i)) : f = g := by
  apply AlgHom.ext; intro x
  exact hecke_induction (P := fun y => f y = g y)
    (fun c => by rw [AlgHom.commutes, AlgHom.commutes]) h
    (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun a b ha hb => by rw [map_mul, map_mul, ha, hb]) x

lemma heckeIncl_gen (q : ℂ) {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    heckeIncl q h (heckeGen q i) =
      heckeGen q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right h 1)⟩ := by
  simp [heckeIncl, heckeInclFree, heckeGen]

lemma heckeIncl_comp (q : ℂ) {l m n : ℕ} (h1 : l ≤ m) (h2 : m ≤ n) (x : HeckeAlgebra q l) :
    heckeIncl q h2 (heckeIncl q h1 x) = heckeIncl q (h1.trans h2) x :=
  DFunLike.congr_fun (hecke_algHom_ext
    (f := (heckeIncl q h2).comp (heckeIncl q h1))
    (g := heckeIncl q (h1.trans h2)) fun i => by simp [heckeIncl_gen]) x

lemma heckeIncl_comm_gen (q : ℂ) {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebra q m)
    (j : Fin (n - 1)) (hj : m ≤ j.1) :
    heckeIncl q h x * heckeGen q j = heckeGen q j * heckeIncl q h x := by
  exact hecke_induction
    (P := fun y => heckeIncl q h y * heckeGen q j = heckeGen q j * heckeIncl q h y)
    (fun c => by rw [AlgHom.commutes, Algebra.commutes])
    (fun i => by rw [heckeIncl_gen]; exact heckeGen_comm q (by dsimp; omega))
    (fun a b ha hb => by rw [map_add, add_mul, mul_add, ha, hb])
    (fun a b ha hb => by rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]) x

/-- Shifted parabolic inclusion `H_m(q) →ₐ[ℂ] H_n(q)` (`d + m ≤ n`) mapping `T_i ↦ T_{d + i}`. -/
noncomputable def heckeShift (q : ℂ) (d : ℕ) {m n : ℕ} (h : d + m ≤ n) :
    HeckeAlgebra q m →ₐ[ℂ] HeckeAlgebra q n :=
  heckeLift (fun i : Fin (m - 1) => heckeGen q ⟨d + i.1, by omega⟩)
    (fun i => heckeGen_quad q _)
    (fun i j hij => heckeGen_braid q (by dsimp; omega))
    (fun i j hij => heckeGen_comm q (by dsimp; omega))

lemma heckeShift_gen (q : ℂ) (d : ℕ) {m n : ℕ} (h : d + m ≤ n) (i : Fin (m - 1)) :
    heckeShift q d h (heckeGen q i) = heckeGen q ⟨d + i.1, by omega⟩ :=
  heckeLift_gen _ _ _ _ i

lemma heckeShift_zero (q : ℂ) {m n : ℕ} (h : 0 + m ≤ n) :
    heckeShift q 0 h = heckeIncl q (by omega) :=
  hecke_algHom_ext fun i => by simp [heckeShift_gen, heckeIncl_gen]

lemma heckeShift_comp_incl (q : ℂ) (d : ℕ) {l m n : ℕ} (h1 : l ≤ m) (h2 : d + m ≤ n)
    (x : HeckeAlgebra q l) :
    heckeShift q d h2 (heckeIncl q h1 x) = heckeShift q d (by omega) x :=
  DFunLike.congr_fun (hecke_algHom_ext
    (f := (heckeShift q d h2).comp (heckeIncl q h1))
    (g := heckeShift q d (by omega)) fun i => by simp [heckeShift_gen, heckeIncl_gen]) x

/-- Invertibility of every `heckeGen q i` when `q ≠ 0`, and braid-conjugation invariance of every
two-sided ideal under `heckeShift`. -/
noncomputable def heckeGenInv (q : ℂ) {n : ℕ} (i : Fin (n - 1)) : HeckeAlgebra q n :=
  q⁻¹ • (heckeGen q i - (q - 1) • (1 : HeckeAlgebra q n))

lemma heckeGen_mul_inv {q : ℂ} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    heckeGen q i * heckeGenInv q i = 1 := by
  simp only [heckeGenInv, mul_smul_comm, mul_sub, heckeGen_sq, mul_one,
    Algebra.algebraMap_eq_smul_one,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hq, one_smul]

lemma heckeGen_inv_mul {q : ℂ} (hq : q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    heckeGenInv q i * heckeGen q i = 1 := by
  simp only [heckeGenInv, smul_mul_assoc, sub_mul, heckeGen_sq, one_mul,
    Algebra.algebraMap_eq_smul_one, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hq, one_smul]

lemma ascGenProd_zero (q : ℂ) (n a : ℕ) : ascGenProd q n a 0 = 1 := rfl

lemma ascGenProd_succ (q : ℂ) {n a len : ℕ} (h : a + 1 < n) :
    ascGenProd q n a (len + 1) =
      heckeGen q ⟨a, Nat.lt_sub_of_add_lt h⟩ * ascGenProd q n (a + 1) len := by
  simp [ascGenProd, h]

lemma ascGenProd_snoc (q : ℂ) {n a len : ℕ} (h : a + len + 1 < n) :
    ascGenProd q n a (len + 1) =
      ascGenProd q n a len * heckeGen q ⟨a + len, by omega⟩ := by
  induction len generalizing a with
  | zero =>
    rw [ascGenProd_succ q (by omega), ascGenProd_zero, ascGenProd_zero, mul_one, one_mul]; rfl
  | succ l ih =>
    rw [ascGenProd_succ q (by omega), ih (a := a + 1) (by omega),
      ascGenProd_succ q (by omega), mul_assoc]
    have hidx : a + 1 + l = a + (l + 1) := by omega
    simp only [hidx]

lemma ascGenProd_isUnit {q : ℂ} (hq : q ≠ 0) (n a len : ℕ) :
    ∃ u : HeckeAlgebra q n, ascGenProd q n a len * u = 1 ∧ u * ascGenProd q n a len = 1 := by
  induction len generalizing a with
  | zero => exact ⟨1, by simp [ascGenProd]⟩
  | succ l ih =>
    unfold ascGenProd
    split_ifs with h
    · rcases ih (a + 1) with ⟨u, hu1, hu2⟩
      let g := heckeGen q ⟨a, Nat.lt_sub_of_add_lt h⟩
      let gi := heckeGenInv q ⟨a, Nat.lt_sub_of_add_lt h⟩
      refine ⟨u * gi, ?_, ?_⟩
      · calc (g * ascGenProd q n (a + 1) l) * (u * gi)
            = g * (ascGenProd q n (a + 1) l * u) * gi := by simp only [mul_assoc]
          _ = 1 := by rw [hu1, mul_one]; exact heckeGen_mul_inv hq _
      · calc (u * gi) * (g * ascGenProd q n (a + 1) l)
            = u * (gi * g) * ascGenProd q n (a + 1) l := by simp only [mul_assoc]
          _ = 1 := by rw [heckeGen_inv_mul hq, mul_one, hu2]
    · exact ⟨1, by simp⟩

lemma heckeGen_comm_ascGenProd_right (q : ℂ) {n i a len : ℕ}
    (hi : i + 1 < n) (hfar : i + 2 ≤ a) :
    heckeGen q ⟨i, by omega⟩ * ascGenProd q n a len =
      ascGenProd q n a len * heckeGen q ⟨i, by omega⟩ := by
  induction len generalizing a with
  | zero => simp [ascGenProd]
  | succ l ih =>
    unfold ascGenProd
    split_ifs with ha
    · rw [← mul_assoc, heckeGen_comm q (by dsimp; omega), mul_assoc, ih (by omega), mul_assoc]
    · simp

lemma heckeGen_comm_ascGenProd_left (q : ℂ) {n i a len : ℕ}
    (hi : i + 1 < n) (hfar : a + len + 1 ≤ i) :
    heckeGen q ⟨i, by omega⟩ * ascGenProd q n a len =
      ascGenProd q n a len * heckeGen q ⟨i, by omega⟩ := by
  induction len generalizing a with
  | zero => simp [ascGenProd]
  | succ l ih =>
    rw [ascGenProd_succ q (by omega), ← mul_assoc,
      (heckeGen_comm q (by dsimp; omega)).symm, mul_assoc, ih (by omega), mul_assoc]

/-- Key braid-shift identity: `(T_a T_{a+1} ⋯ T_{a+len-1}) * T_i = T_{i+1} * (T_a ⋯ T_{a+len-1})`
whenever `a ≤ i` and `i + 2 ≤ a + len` and `a + len < n`. -/
lemma ascGenProd_conj_gen (q : ℂ) {n a len i : ℕ}
    (hlen : a + len < n) (hai : a ≤ i) (hil : i + 2 ≤ a + len) :
    ascGenProd q n a len * heckeGen q ⟨i, by omega⟩ =
      heckeGen q ⟨i + 1, by omega⟩ * ascGenProd q n a len := by
  -- Split `ascGenProd q n a len = L * (T_i * T_{i+1}) * R`!
  have hsplit : ∀ (b m : ℕ), b + m < n →
      ∀ r ≤ m, ascGenProd q n b m = ascGenProd q n b r * ascGenProd q n (b + r) (m - r) := by
    intro b m hbm r hr
    induction r generalizing b m with
    | zero => simp [ascGenProd]
    | succ r ih =>
      rcases m with _ | m
      · omega
      rw [ascGenProd_succ q (by omega), ih (b + 1) m (by omega) (by omega),
        ascGenProd_succ q (by omega), mul_assoc]
      have hb : b + 1 + r = b + (r + 1) := by omega
      have hm : m - r = m + 1 - (r + 1) := by omega
      rw [hb, hm]
  have hs1 := hsplit a len hlen (i - a) (by omega)
  have he1 : a + (i - a) = i := by omega
  rw [he1] at hs1
  have hs2 := hsplit i (len - (i - a)) (by omega) 2 (by omega)
  have h2 : ascGenProd q n i 2 =
      heckeGen q ⟨i, by omega⟩ * heckeGen q ⟨i + 1, by omega⟩ := by
    rw [ascGenProd_succ q (by omega), ascGenProd_succ q (by omega), ascGenProd_zero, mul_one]
  rw [h2] at hs2
  set L := ascGenProd q n a (i - a)
  set R := ascGenProd q n (i + 2) (len - (i - a) - 2)
  have hi_lt : i < n - 1 := by omega
  have hi1_lt : i + 1 < n - 1 := by omega
  set ti := heckeGen q ⟨i, hi_lt⟩
  set ti1 := heckeGen q ⟨i + 1, hi1_lt⟩
  rw [hs1, hs2]
  have hcommR : R * ti = ti * R :=
    (heckeGen_comm_ascGenProd_right q (i := i) (a := i + 2) (len := len - (i - a) - 2)
      (by omega) (by omega)).symm
  have hcommL : ti1 * L = L * ti1 :=
    heckeGen_comm_ascGenProd_left q (i := i + 1) (a := a) (len := i - a)
      (by omega) (by omega)
  calc L * (ti * ti1 * R) * ti
      = L * ((ti * ti1) * (R * ti)) := by simp only [mul_assoc]
    _ = L * ((ti * ti1 * ti) * R) := by rw [hcommR]; simp only [mul_assoc]
    _ = L * ((ti1 * ti * ti1) * R) := by rw [heckeGen_braid q (by dsimp)]
    _ = (L * ti1) * (ti * ti1 * R) := by simp only [mul_assoc]
    _ = ti1 * (L * (ti * ti1 * R)) := by rw [← hcommL, mul_assoc]

lemma heckeShift_conj {q : ℂ} (hq : q ≠ 0) (d : ℕ) {m n : ℕ} (h : d + m ≤ n) :
    ∃ u v : HeckeAlgebra q n, u * v = 1 ∧ v * u = 1 ∧
      ∀ x : HeckeAlgebra q m, heckeShift q d h x = u * heckeIncl q (by omega) x * v := by
  induction d with
  | zero =>
    refine ⟨1, 1, mul_one 1, mul_one 1, fun x => ?_⟩
    rw [heckeShift_zero]; simp
  | succ d ih =>
    rcases ih (by omega) with ⟨u, v, huv, hvu, hconj⟩
    let c := ascGenProd q n 0 (n - 1)
    rcases ascGenProd_isUnit (q := q) hq n 0 (n - 1) with ⟨ci, hci1, hci2⟩
    refine ⟨c * u, v * ci, ?_, ?_, fun x => ?_⟩
    · calc (c * u) * (v * ci) = c * (u * v) * ci := by simp only [mul_assoc]
        _ = 1 := by rw [huv, mul_one, hci1]
    · calc (v * ci) * (c * u) = v * (ci * c) * u := by simp only [mul_assoc]
        _ = 1 := by rw [hci2, mul_one, hvu]
    · -- Define conjugation as an AlgHom and check on generators!
      let conjHom : HeckeAlgebra q m →ₐ[ℂ] HeckeAlgebra q n :=
        { toFun := fun y => (c * u) * heckeIncl q (by omega) y * (v * ci)
          map_one' := by
            simp only [map_one, mul_one]
            calc c * u * (v * ci) = c * (u * v) * ci := by simp only [mul_assoc]
              _ = 1 := by rw [huv, mul_one, hci1]
          map_mul' := fun a b => by
            simp only [map_mul]
            have hmid : (v * ci) * (c * u) = 1 := by
              calc (v * ci) * (c * u) = v * (ci * c) * u := by simp only [mul_assoc]
                _ = 1 := by rw [hci2, mul_one, hvu]
            have hmn : m ≤ n := by omega
            calc c * u * (heckeIncl q hmn a * heckeIncl q hmn b) * (v * ci)
                = c * u * heckeIncl q hmn a * 1 * (heckeIncl q hmn b * (v * ci)) := by
                  simp only [mul_one, mul_assoc]
              _ = (c * u * heckeIncl q hmn a * (v * ci)) *
                  (c * u * heckeIncl q hmn b * (v * ci)) := by
                  rw [← hmid]; simp only [mul_assoc]
          map_zero' := by simp
          map_add' := fun a b => by simp only [map_add, mul_add, add_mul]
          commutes' := fun z => by
            rw [AlgHom.commutes, ← Algebra.commutes z (c * u), mul_assoc]
            calc algebraMap ℂ _ z * ((c * u) * (v * ci))
                = algebraMap ℂ _ z * 1 := by
                  congr 1
                  calc (c * u) * (v * ci) = c * (u * v) * ci := by simp only [mul_assoc]
                    _ = 1 := by rw [huv, mul_one, hci1]
              _ = algebraMap ℂ _ z := mul_one _ }
      refine DFunLike.congr_fun
        (hecke_algHom_ext (f := heckeShift q (d + 1) h) (g := conjHom) fun i => ?_) x
      change heckeShift q (d + 1) h (heckeGen q i) =
        c * u * heckeIncl q _ (heckeGen q i) * (v * ci)
      have hstep : u * heckeIncl q (by omega) (heckeGen q i) * v =
          heckeGen q ⟨d + i.1, by omega⟩ := by
        rw [← hconj, heckeShift_gen]
      have hmid : c * u * heckeIncl q (by omega) (heckeGen q i) * (v * ci) =
          c * (u * heckeIncl q (by omega) (heckeGen q i) * v) * ci := by
        simp only [mul_assoc]
      rw [hmid, hstep, heckeShift_gen]
      have hc : c * heckeGen q ⟨d + i.1, by omega⟩ =
          heckeGen q ⟨d + i.1 + 1, by omega⟩ * c :=
        ascGenProd_conj_gen q (by omega) (Nat.zero_le _) (by omega)
      rw [hc, mul_assoc, hci1, mul_one]
      congr 1; ext; dsimp; omega

lemma heckeShift_mem_ideal {q : ℂ} (hq : q ≠ 0) {n : ℕ} (I : TwoSidedIdeal (HeckeAlgebra q n))
    (d : ℕ) {m : ℕ} (h : d + m ≤ n) {x : HeckeAlgebra q m}
    (hx : heckeIncl q (by omega) x ∈ I) :
    heckeShift q d h x ∈ I := by
  rcases heckeShift_conj hq d h with ⟨u, v, _, _, hconj⟩
  rw [hconj]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hx)

/-- Fundamental Jones double-coset spanning: for every `n ≥ 1`, every element of `H_{n+1}(q)` lies
in `ι(H_n(q)) + ∑ ι(H_n(q)) * T_{n-1} * ι(H_n(q))`. -/
noncomputable def JonesSpan (q : ℂ) (n : ℕ) : Submodule ℂ (HeckeAlgebra q (n + 1)) :=
  if hn : 1 ≤ n then
    LinearMap.range (heckeIncl q (Nat.le_succ n)).toLinearMap ⊔
      Submodule.span ℂ
        {z | ∃ a b : HeckeAlgebra q n,
          z = heckeIncl q (Nat.le_succ n) a *
            heckeGen q ⟨n - 1, by omega⟩ *
            heckeIncl q (Nat.le_succ n) b}
  else
    LinearMap.range (heckeIncl q (Nat.le_succ n)).toLinearMap

lemma jonesSpan_eq_top (q : ℂ) : ∀ n : ℕ, JonesSpan q n = ⊤
  | 0 => by
    rw [eq_top_iff]; intro x _
    simp only [JonesSpan, show ¬(1 ≤ 0) by omega, ↓reduceDIte]
    exact hecke_induction
      (P := fun y => y ∈ LinearMap.range (heckeIncl q (Nat.le_succ 0)).toLinearMap)
      (fun c => ⟨algebraMap ℂ _ c, AlgHom.commutes _ c⟩)
      (fun i => Fin.elim0 i)
      (fun _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun _ _ ha hb => by
        rcases ha with ⟨a, rfl⟩; rcases hb with ⟨b, rfl⟩
        exact ⟨a * b, map_mul (heckeIncl q (Nat.le_succ 0)) a b⟩) x
  | n + 1 => by
    have ih := jonesSpan_eq_top q n
    have h1 : 1 ≤ n + 1 := by omega
    let ι := heckeIncl q (Nat.le_succ (n + 1))
    let tn : HeckeAlgebra q (n + 2) := heckeGen q ⟨n, by omega⟩
    let S : Submodule ℂ (HeckeAlgebra q (n + 2)) :=
      LinearMap.range ι.toLinearMap ⊔
        Submodule.span ℂ {z | ∃ a b : HeckeAlgebra q (n + 1), z = ι a * tn * ι b}
    change JonesSpan q (n + 1) = ⊤
    have hJS : JonesSpan q (n + 1) = S := by simp [JonesSpan, h1, S, ι, tn]
    rw [hJS, eq_top_iff]
    have hmem_incl : ∀ a : HeckeAlgebra q (n + 1), ι a ∈ S := fun a =>
      Submodule.mem_sup_left ⟨a, rfl⟩
    have hmem_dbl : ∀ a b : HeckeAlgebra q (n + 1), ι a * tn * ι b ∈ S := fun a b =>
      Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, rfl⟩)
    -- Right-multiplication stability `z ∈ S → z * T_j ∈ S`:
    have hmul_gen : ∀ z ∈ S, ∀ j : Fin (n + 1), z * heckeGen q j ∈ S := by
      intro z hz j
      rcases Submodule.mem_sup.mp hz with ⟨w1, hw1, w2, hw2, rfl⟩
      rw [add_mul]; refine S.add_mem ?_ ?_
      · rcases hw1 with ⟨a, rfl⟩
        change ι a * heckeGen q j ∈ S
        by_cases hjn : j.1 < n
        · have hj : heckeGen q j = ι (heckeGen q ⟨j.1, by omega⟩) := by simp [ι, heckeIncl_gen]
          rw [hj, ← map_mul]; exact hmem_incl _
        · have hj : heckeGen q j = tn := by congr 1; ext; dsimp; omega
          rw [hj, ← mul_one (ι a * tn), ← map_one ι]; exact hmem_dbl a 1
      · refine Submodule.span_induction
          (p := fun w _ => w * heckeGen q j ∈ S) ?_ (by simp)
          (fun u v _ _ hu hv => by rw [add_mul]; exact S.add_mem hu hv)
          (fun c u _ hu => by rw [Algebra.smul_mul_assoc]; exact S.smul_mem c hu) hw2
        rintro _ ⟨a, b, rfl⟩
        by_cases hjn : j.1 < n
        · have hj : heckeGen q j = ι (heckeGen q ⟨j.1, by omega⟩) := by simp [ι, heckeIncl_gen]
          rw [hj, mul_assoc (ι a * tn), ← map_mul]; exact hmem_dbl a _
        · have hj : heckeGen q j = tn := by congr 1; ext; dsimp; omega
          rw [hj]
          -- Use `b ∈ JonesSpan q n = ⊤`!
          have hb : b ∈ JonesSpan q n := by rw [ih]; trivial
          have hstep : ∀ y ∈ JonesSpan q n, ι a * tn * ι y * tn ∈ S := by
            rcases n with _ | m
            · intro y hy
              simp only [JonesSpan, show ¬(1 ≤ 0) by omega, ↓reduceDIte] at hy
              rcases hy with ⟨y0, rfl⟩
              change ι a * tn * ι (heckeIncl q (Nat.le_succ 0) y0) * tn ∈ S
              have hcomm : ι (heckeIncl q (Nat.le_succ 0) y0) * tn =
                  tn * ι (heckeIncl q (Nat.le_succ 0) y0) := by
                rw [heckeIncl_comp]
                exact heckeIncl_comm_gen q _ y0 ⟨0, by omega⟩ (Nat.zero_le 0)
              have hassoc : ι a * tn * ι (heckeIncl q (Nat.le_succ 0) y0) * tn =
                  ι a * (tn * tn) * ι (heckeIncl q (Nat.le_succ 0) y0) := by
                rw [mul_assoc (ι a * tn), hcomm]; simp only [mul_assoc]
              rw [hassoc, heckeGen_sq q ⟨0, by omega⟩]
              simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
                Algebra.algebraMap_eq_smul_one, mul_one]
              refine S.add_mem (S.smul_mem (q - 1) (hmem_dbl a _))
                (S.smul_mem q ?_)
              rw [← map_mul]; exact hmem_incl _
            · intro y hy
              simp only [JonesSpan, show 1 ≤ m + 1 by omega, ↓reduceDIte] at hy
              let ι0 := heckeIncl q (Nat.le_succ (m + 1))
              rcases Submodule.mem_sup.mp hy with ⟨w1, hw1, w2, hw2, rfl⟩
              simp only [map_add, mul_add, add_mul]; refine S.add_mem ?_ ?_
              · rcases hw1 with ⟨y0, rfl⟩
                change ι a * tn * ι (ι0 y0) * tn ∈ S
                have hcomm : ι (ι0 y0) * tn = tn * ι (ι0 y0) := by
                  dsimp only [ι, ι0]; rw [heckeIncl_comp]
                  exact heckeIncl_comm_gen q _ y0 ⟨m + 1, by omega⟩ (by dsimp; omega)
                have hassoc : ι a * tn * ι (ι0 y0) * tn = ι a * (tn * tn) * ι (ι0 y0) := by
                  rw [mul_assoc (ι a * tn), hcomm]; simp only [mul_assoc]
                rw [hassoc, heckeGen_sq q ⟨m + 1, by omega⟩]
                simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
                  Algebra.algebraMap_eq_smul_one, mul_one]
                refine S.add_mem (S.smul_mem (q - 1) (hmem_dbl a _))
                  (S.smul_mem q ?_)
                rw [← map_mul]; exact hmem_incl _
              · refine Submodule.span_induction
                  (p := fun w _ => ι a * tn * ι w * tn ∈ S) ?_ (by simp)
                  (fun u v _ _ hu hv => by
                    simp only [map_add, mul_add, add_mul]; exact S.add_mem hu hv)
                  (fun c u _ hu => by
                    simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
                    exact S.smul_mem c hu) hw2
                rintro _ ⟨u, v, rfl⟩
                let tm : HeckeAlgebra q (m + 2) := heckeGen q ⟨m, by omega⟩
                have hcu : tn * ι (ι0 u) = ι (ι0 u) * tn := by
                  dsimp only [ι, ι0]; rw [heckeIncl_comp]
                  exact (heckeIncl_comm_gen q _ u ⟨m + 1, by omega⟩ (by dsimp; omega)).symm
                have hcv : ι (ι0 v) * tn = tn * ι (ι0 v) := by
                  dsimp only [ι, ι0]; rw [heckeIncl_comp]
                  exact heckeIncl_comm_gen q _ v ⟨m + 1, by omega⟩ (by dsimp; omega)
                have hbr : tn * ι tm * tn = ι tm * tn * ι tm := by
                  have htm : ι tm = heckeGen q ⟨m, by omega⟩ := by simp [ι, tm, heckeIncl_gen]
                  rw [htm]; exact (heckeGen_braid q (by dsimp)).symm
                have hcalc : ι a * tn * ι (ι0 u * tm * ι0 v) * tn =
                    ι (a * ι0 u * tm) * tn * ι (tm * ι0 v) :=
                  calc ι a * tn * ι (ι0 u * tm * ι0 v) * tn
                      = ι a * (tn * ι (ι0 u)) * ι tm * (ι (ι0 v) * tn) := by
                        simp only [map_mul, mul_assoc]
                    _ = ι a * ι (ι0 u) * (tn * ι tm * tn) * ι (ι0 v) := by
                        rw [hcu, hcv]; simp only [mul_assoc]
                    _ = ι (a * ι0 u * tm) * tn * ι (tm * ι0 v) := by
                        rw [hbr]; simp only [map_mul, mul_assoc]
                exact hcalc ▸ hmem_dbl _ _
          exact hstep b hb
    intro x _
    -- Induct on `x` using that `{y | ∀ z ∈ S, z * y ∈ S}` is a subalgebra containing generators!
    suffices hall : ∀ y : HeckeAlgebra q (n + 2), ∀ z ∈ S, z * y ∈ S by
      simpa only [one_mul] using hall x 1 (by rw [← map_one ι]; exact hmem_incl 1)
    intro y
    exact hecke_induction (P := fun w => ∀ z ∈ S, z * w ∈ S)
      (fun c z hz => by rw [← Algebra.commutes, ← Algebra.smul_def]; exact S.smul_mem c hz)
      (fun j z hz => hmul_gen z hz j)
      (fun u v hu hv z hz => by rw [mul_add]; exact S.add_mem (hu z hz) (hv z hz))
      (fun u v hu hv z hz => by rw [← mul_assoc]; exact hv _ (hu z hz)) y

/-- Eigenvalue equations `T_i * rowSymSum q m = q • rowSymSum q m` and
`T_i * colAntisymSum q m = -colAntisymSum q m` for all `i : Fin (m - 1)`. -/
lemma heckeGen_mul_ascGenProd_braid (q : ℂ) {n a len i : ℕ}
    (hlen : a + len < n) (hai : a + 1 ≤ i) (hil : i + 1 ≤ a + len) :
    heckeGen q ⟨i, by omega⟩ * ascGenProd q n a len =
      ascGenProd q n a len * heckeGen q ⟨i - 1, by omega⟩ := by
  have h := ascGenProd_conj_gen q hlen (i := i - 1) (by omega) (by omega)
  have hi1 : i - 1 + 1 = i := by omega
  simpa only [hi1] using h.symm

lemma heckeGen_mul_rowSymSum (q : ℂ) :
    ∀ (m : ℕ) (i : Fin (m - 1)),
      heckeGen q i * rowSymSum q m = q • rowSymSum q m
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | m + 2, i => by
    set S := heckeIncl q (Nat.le_succ (m + 1)) (rowSymSum q (m + 1))
    have ih : ∀ a : Fin m, heckeGen q ⟨a.1, by omega⟩ * S = q • S := fun a => by
      have ha : heckeGen q ⟨a.1, by omega⟩ =
          heckeIncl q (Nat.le_succ (m + 1)) (heckeGen q a) := by simp [heckeIncl_gen]
      rw [ha, ← map_mul, heckeGen_mul_rowSymSum q (m + 1) a, map_smul]
    let f : ℕ → HeckeAlgebra q (m + 2) := fun j => ascGenProd q (m + 2) (m + 1 - j) j * S
    change heckeGen q i * ((∑ j ∈ Finset.range (m + 2), ascGenProd q (m + 2) (m + 1 - j) j) * S) =
      q • ((∑ j ∈ Finset.range (m + 2), ascGenProd q (m + 2) (m + 1 - j) j) * S)
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    change ∑ j ∈ Finset.range (m + 2), heckeGen q i * f j = ∑ j ∈ Finset.range (m + 2), q • f j
    have hi_le : i.1 ≤ m := by omega
    let j0 : ℕ := m - i.1
    -- Split `range (m + 2)` into `{j < j0}`, `{j0, j0 + 1}`, and `{j > j0 + 1}`!
    have hlow : ∀ j < j0, heckeGen q i * f j = q • f j := fun j hj => by
      dsimp only [f]
      rw [← mul_assoc, heckeGen_comm_ascGenProd_right q (by omega) (by omega),
        mul_assoc, ih ⟨i.1, by omega⟩, mul_smul_comm]
    have hhigh : ∀ j, j0 + 1 < j → j < m + 2 → heckeGen q i * f j = q • f j :=
      fun j hj1 hj2 => by
        dsimp only [f]
        have hi_pos : 1 ≤ i.1 := by omega
        rw [← mul_assoc, heckeGen_mul_ascGenProd_braid q (by omega) (by omega) (by omega),
          mul_assoc, ih ⟨i.1 - 1, by omega⟩, mul_smul_comm]
    have hpair : heckeGen q i * f j0 + heckeGen q i * f (j0 + 1) =
        q • f j0 + q • f (j0 + 1) := by
      dsimp only [f]
      have ha1 : m + 1 - (j0 + 1) = i.1 := by omega
      have ha0 : m + 1 - j0 = i.1 + 1 := by omega
      have hsucc : ascGenProd q (m + 2) (m + 1 - (j0 + 1)) (j0 + 1) =
          heckeGen q i * ascGenProd q (m + 2) (m + 1 - j0) j0 := by
        rw [ha1, ha0, ascGenProd_succ q (by omega)]
      rw [hsucc, ← smul_add, ← mul_add, mul_assoc (heckeGen q i) _ S]
      set R := ascGenProd q (m + 2) (m + 1 - j0) j0 * S
      have h1 : (heckeGen q i * (1 + heckeGen q i)) = q • (1 + heckeGen q i) := by
        rw [mul_add, mul_one, heckeGen_sq, Algebra.algebraMap_eq_smul_one, smul_add,
          sub_eq_add_neg q 1, add_smul, neg_smul, one_smul]
        abel
      calc heckeGen q i * (R + heckeGen q i * R)
          = (heckeGen q i * (1 + heckeGen q i)) * R := by
            simp only [add_mul, mul_add, mul_one, mul_assoc]
        _ = q • (R + heckeGen q i * R) := by
            rw [h1, smul_mul_assoc, add_mul, one_mul]
    let Pset : Finset ℕ := {j0, j0 + 1}
    have hPsub : Pset ⊆ Finset.range (m + 2) := by
      intro j hj
      simp only [Pset, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]; omega
    have hne : j0 ≠ j0 + 1 := by omega
    rw [← Finset.sum_sdiff hPsub, ← Finset.sum_sdiff (s₁ := Pset) hPsub]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_sdiff, Finset.mem_range, Pset, Finset.mem_insert,
        Finset.mem_singleton] at hj
      by_cases hlt : j < j0
      · exact hlow j hlt
      · exact hhigh j (by omega) hj.1
    · simp only [Pset, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
        Finset.sum_singleton, hpair]

lemma heckeGen_mul_colAntisymSum {q : ℂ} (hq : q ≠ 0) :
    ∀ (m : ℕ) (i : Fin (m - 1)),
      heckeGen q i * colAntisymSum q m = -colAntisymSum q m
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | m + 2, i => by
    set A := heckeIncl q (Nat.le_succ (m + 1)) (colAntisymSum q (m + 1))
    have ih : ∀ a : Fin m, heckeGen q ⟨a.1, by omega⟩ * A = -A := fun a => by
      have ha : heckeGen q ⟨a.1, by omega⟩ =
          heckeIncl q (Nat.le_succ (m + 1)) (heckeGen q a) := by simp [heckeIncl_gen]
      rw [ha, ← map_mul, heckeGen_mul_colAntisymSum hq (m + 1) a, map_neg]
    let f : ℕ → HeckeAlgebra q (m + 2) :=
      fun j => ((-q)⁻¹ ^ j) • (ascGenProd q (m + 2) (m + 1 - j) j * A)
    change heckeGen q i *
        ((∑ j ∈ Finset.range (m + 2),
          ((-q)⁻¹ ^ j) • ascGenProd q (m + 2) (m + 1 - j) j) * A) =
      -((∑ j ∈ Finset.range (m + 2),
          ((-q)⁻¹ ^ j) • ascGenProd q (m + 2) (m + 1 - j) j) * A)
    simp only [Finset.sum_mul, smul_mul_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib]
    change ∑ j ∈ Finset.range (m + 2), heckeGen q i * f j = ∑ j ∈ Finset.range (m + 2), -f j
    let j0 : ℕ := m - i.1
    have hlow : ∀ j < j0, heckeGen q i * f j = -f j := fun j hj => by
      dsimp only [f]
      rw [Algebra.mul_smul_comm, ← mul_assoc,
        heckeGen_comm_ascGenProd_right q (by omega) (by omega),
        mul_assoc, ih ⟨i.1, by omega⟩, mul_neg (ascGenProd _ _ _ _) A, smul_neg]
    have hhigh : ∀ j, j0 + 1 < j → j < m + 2 → heckeGen q i * f j = -f j :=
      fun j hj1 hj2 => by
        dsimp only [f]
        rw [Algebra.mul_smul_comm, ← mul_assoc,
          heckeGen_mul_ascGenProd_braid q (by omega) (by omega) (by omega),
          mul_assoc, ih ⟨i.1 - 1, by omega⟩, mul_neg (ascGenProd _ _ _ _) A, smul_neg]
    have hpair : heckeGen q i * f j0 + heckeGen q i * f (j0 + 1) = -f j0 + -f (j0 + 1) := by
      dsimp only [f]
      have ha1 : m + 1 - (j0 + 1) = i.1 := by omega
      have ha0 : m + 1 - j0 = i.1 + 1 := by omega
      have hsucc : ascGenProd q (m + 2) (m + 1 - (j0 + 1)) (j0 + 1) =
          heckeGen q i * ascGenProd q (m + 2) (m + 1 - j0) j0 := by
        rw [ha1, ha0, ascGenProd_succ q (by omega)]
      rw [hsucc, pow_succ]
      set R := ascGenProd q (m + 2) (m + 1 - j0) j0 * A
      set c := (-q)⁻¹ ^ j0
      have h1 : heckeGen q i * (1 + (-q)⁻¹ • heckeGen q i) = -(1 + (-q)⁻¹ • heckeGen q i) := by
        rw [mul_add, mul_one, mul_smul_comm, heckeGen_sq, Algebra.algebraMap_eq_smul_one,
          smul_add, smul_smul, smul_smul]
        have hc1 : (-q)⁻¹ * (q - 1) = -1 - (-q)⁻¹ := by field_simp [neg_ne_zero.mpr hq]; ring
        have hc2 : (-q)⁻¹ * q = -1 := by field_simp [neg_ne_zero.mpr hq]
        rw [hc1, hc2, sub_smul, neg_one_smul, neg_one_smul, neg_add]
        abel
      have hlhs : heckeGen q i * c • R + heckeGen q i * (c * (-q)⁻¹) • (heckeGen q i * R) =
          c • ((heckeGen q i * (1 + (-q)⁻¹ • heckeGen q i)) * R) := by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, add_mul, mul_add,
          mul_one, mul_assoc, smul_add, smul_smul]
      have hrhs : -(c • R) + -((c * (-q)⁻¹) • (heckeGen q i * R)) =
          c • (-(1 + (-q)⁻¹ • heckeGen q i) * R) := by
        rw [neg_mul (1 + (-q)⁻¹ • heckeGen q i) R, smul_neg, add_mul, one_mul,
          Algebra.smul_mul_assoc, smul_add, smul_smul, neg_add]
      rw [mul_assoc (heckeGen q i) _ A]
      exact hlhs.trans ((congrArg (fun z => c • (z * R)) h1).trans hrhs.symm)
    let Pset : Finset ℕ := {j0, j0 + 1}
    have hPsub : Pset ⊆ Finset.range (m + 2) := by
      intro j hj
      simp only [Pset, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]; omega
    have hne : j0 ≠ j0 + 1 := by omega
    rw [← Finset.sum_sdiff hPsub, ← Finset.sum_sdiff (s₁ := Pset) hPsub]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_sdiff, Finset.mem_range, Pset, Finset.mem_insert,
        Finset.mem_singleton] at hj
      by_cases hlt : j < j0
      · exact hlow j hlt
      · exact hhigh j (by omega) hj.1
    · simp only [Pset, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
        Finset.sum_singleton, hpair]

/-- Action of `rowSymSum q m` (resp. `colAntisymSum q m`) on a common `q`-eigenvector (resp.
`(-1)`-eigenvector) gives multiplication by `qFactorial q m` (resp. `qFactorial q⁻¹ m`). -/
lemma ascGenProd_act_eig {q : ℂ} {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : HeckeAlgebra q m →ₐ[ℂ] Module.End ℂ V) {μ : ℂ} {w : V}
    (hw : ∀ i : Fin (m - 1), ρ (heckeGen q i) w = μ • w) :
    ∀ a len, a + len ≤ m - 1 → ρ (ascGenProd q m a len) w = (μ ^ len) • w
  | _, 0, _ => by simp [ascGenProd]
  | a, len + 1, h => by
    rw [ascGenProd_succ q (by omega), map_mul, Module.End.mul_apply,
      ascGenProd_act_eig ρ hw (a + 1) len (by omega), map_smul, hw, smul_smul, pow_succ]

lemma rowSymSum_act_eig {q : ℂ} :
    ∀ {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
      (ρ : HeckeAlgebra q m →ₐ[ℂ] Module.End ℂ V) {w : V},
      (∀ i : Fin (m - 1), ρ (heckeGen q i) w = q • w) →
      ρ (rowSymSum q m) w = qFactorial q m • w
  | 0, _, _, _, _, _, _ => by simp [rowSymSum, qFactorial]
  | m + 1, _, _, _, ρ, w, hw => by
    have ih := rowSymSum_act_eig (ρ.comp (heckeIncl q (Nat.le_succ m))) (w := w) fun i => by
      simp [heckeIncl_gen, hw]
    simp only [rowSymSum, map_mul, Module.End.mul_apply, AlgHom.comp_apply] at ih ⊢
    rw [ih, map_smul, map_sum, LinearMap.sum_apply]
    have hsum : ∑ j ∈ Finset.range (m + 1), ρ (ascGenProd q (m + 1) (m - j) j) w =
        qNumber q (m + 1) • w := by
      rw [qNumber, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact ascGenProd_act_eig ρ hw (m - j) j (by omega)
    rw [hsum, smul_smul]; congr 1
    unfold qFactorial; rw [Finset.prod_range_succ]

lemma colAntisymSum_act_eig {q : ℂ} (hq : q ≠ 0) :
    ∀ {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
      (ρ : HeckeAlgebra q m →ₐ[ℂ] Module.End ℂ V) {w : V},
      (∀ i : Fin (m - 1), ρ (heckeGen q i) w = -w) →
      ρ (colAntisymSum q m) w = qFactorial q⁻¹ m • w
  | 0, _, _, _, _, _, _ => by simp [colAntisymSum, qFactorial]
  | m + 1, _, _, _, ρ, w, hw => by
    have hw' : ∀ i : Fin m, ρ (heckeGen q i) w = (-1 : ℂ) • w := fun i => by simpa using hw i
    have ih := colAntisymSum_act_eig hq (ρ.comp (heckeIncl q (Nat.le_succ m))) (w := w) fun i => by
      simp [heckeIncl_gen, hw]
    simp only [colAntisymSum, map_mul, Module.End.mul_apply, AlgHom.comp_apply] at ih ⊢
    rw [ih, map_smul, map_sum, LinearMap.sum_apply]
    have hsum : ∑ j ∈ Finset.range (m + 1),
        (ρ (((-q)⁻¹ ^ j) • ascGenProd q (m + 1) (m - j) j)) w =
        qNumber q⁻¹ (m + 1) • w := by
      rw [qNumber, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [map_smul, LinearMap.smul_apply, ascGenProd_act_eig ρ hw' (m - j) j (by omega),
        smul_smul, ← mul_pow]
      have hmq : (-q)⁻¹ * (-1 : ℂ) = q⁻¹ := by field_simp [neg_ne_zero.mpr hq]
      rw [hmq]
    rw [hsum, smul_smul]; congr 1
    unfold qFactorial; rw [Finset.prod_range_succ]

/-- Nonvanishing of quantum numbers, quantum factorials, and root-of-unity differences. -/
lemma int_dvd_abs {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases abs_choice b with e | e <;> simp [e, h]

lemma primRoot_ne_zero {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) : q ≠ 0 :=
  hq.ne_zero (by omega)

lemma primRoot_zpow_ne_one {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) {d : ℤ}
    (hd : 1 ≤ |d| ∧ |d| < r) : q ^ d ≠ 1 := by
  intro h1
  have hdvd : (r : ℤ) ∣ d := hq.zpow_eq_one_iff_dvd d |>.mp h1
  have hle : (r : ℤ) ≤ |d| := Int.le_of_dvd (by omega) (int_dvd_abs hdvd)
  omega

lemma primRoot_zpow_eq_iff {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) (hq0 : q ≠ 0) (a b : ℤ) :
    q ^ a = q ^ b ↔ (r : ℤ) ∣ (a - b) := by
  rw [← hq.zpow_eq_one_iff_dvd, zpow_sub₀ hq0, div_eq_one_iff_eq (zpow_ne_zero b hq0)]

lemma qNumber_ne_zero {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) {m : ℕ}
    (hm1 : 1 ≤ m) (hmr : m < r) : qNumber q m ≠ 0 := by
  intro h0
  have hprod : (q - 1) * qNumber q m = q ^ m - 1 := by
    simpa [qNumber, mul_comm] using geom_sum_mul q m
  rw [h0, mul_zero] at hprod
  have hqm : q ^ m = 1 := sub_eq_zero.mp hprod.symm
  have hdvd : r ∣ m := hq.dvd_of_pow_eq_one m hqm
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

lemma qFactorial_ne_zero {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) {m : ℕ} (hmr : m < r) :
    qFactorial q m ≠ 0 := by
  rw [qFactorial, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  exact qNumber_ne_zero hq (by omega) (by omega)

lemma qFactorial_inv_ne_zero {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) {m : ℕ} (hmr : m < r) :
    qFactorial q⁻¹ m ≠ 0 :=
  qFactorial_ne_zero hq.inv hmr

lemma rowSymSum_eq_smul_projector {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) {m : ℕ}
    (hmr : m < r) : rowSymSum q m = qFactorial q m • rowProjector q m := by
  rw [rowProjector, smul_smul, mul_inv_cancel₀ (qFactorial_ne_zero hq hmr), one_smul]

lemma colAntisymSum_eq_smul_projector {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) {m : ℕ}
    (hmr : m < r) : colAntisymSum q m = qFactorial q⁻¹ m • colProjector q m := by
  rw [colProjector, smul_smul, mul_inv_cancel₀ (qFactorial_inv_ne_zero hq hmr), one_smul]

/-! ### Algebraic identities for `axialCoeff q d = (q - 1) / (1 - q^{-d})` -/

lemma one_sub_zpow_neg_ne_zero {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) {d : ℤ}
    (hd : 1 ≤ |d| ∧ |d| < r) : 1 - q ^ (-d) ≠ 0 := by
  intro h
  exact primRoot_zpow_ne_one hq (d := -d) (by simpa only [abs_neg] using hd)
    (sub_eq_zero.mp h).symm

lemma axialCoeff_one {q : ℂ} (hq : q ≠ 0) (hq1 : q ≠ 1) : axialCoeff q 1 = q := by
  unfold axialCoeff
  rw [zpow_neg_one]
  have h1 : 1 - q⁻¹ ≠ 0 := by
    intro h; apply hq1; have := (sub_eq_zero.mp h).symm; exact inv_eq_one.mp this
  field_simp [hq, h1]

lemma axialCoeff_neg_one {q : ℂ} (hq1 : q ≠ 1) : axialCoeff q (-1) = -1 := by
  unfold axialCoeff
  simp only [neg_neg, zpow_one]
  have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  field_simp [h1]; ring

lemma axialCoeff_r_sub_one {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) :
    axialCoeff q ((r : ℤ) - 1) = -1 := by
  have hq0 := primRoot_ne_zero hq hr
  have hpow : q ^ (-((r : ℤ) - 1)) = q := by
    have : -((r : ℤ) - 1) = 1 - (r : ℤ) := by ring
    rw [this, zpow_sub₀ hq0, zpow_one, zpow_natCast, hq.pow_eq_one, div_one]
  have hq1 : q ≠ 1 := hq.ne_one (by omega)
  unfold axialCoeff; rw [hpow]
  have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  field_simp [h1]; ring

lemma axialCoeff_neg_r_sub_one {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 2 ≤ r) :
    axialCoeff q (-((r : ℤ) - 1)) = q := by
  have hq0 := primRoot_ne_zero hq hr
  have hpow : q ^ (- -((r : ℤ) - 1)) = q⁻¹ := by
    rw [neg_neg, zpow_sub₀ hq0, zpow_natCast, hq.pow_eq_one, zpow_one, one_div]
  have hq1 : q ≠ 1 := hq.ne_one (by omega)
  have h1 : 1 - q⁻¹ ≠ 0 := fun h => hq1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  unfold axialCoeff; rw [hpow]; field_simp [hq0, h1]

lemma axialCoeff_add_neg {q : ℂ} (hq0 : q ≠ 0) {d : ℤ} (hd : q ^ d ≠ 1) :
    axialCoeff q d + axialCoeff q (-d) = q - 1 := by
  have hnd : q ^ (-d) ≠ 1 := by rw [zpow_neg, inv_ne_one]; exact hd
  have h1 : 1 - q ^ (-d) ≠ 0 := sub_ne_zero.mpr hnd.symm
  have h2 : 1 - q ^ d ≠ 0 := sub_ne_zero.mpr hd.symm
  unfold axialCoeff
  simp only [neg_neg, zpow_neg]
  field_simp [h1, h2, zpow_ne_zero d hq0]
  ring

lemma axialCoeff_off_prod {q : ℂ} (hq0 : q ≠ 0) {d : ℤ} (hd : q ^ d ≠ 1) :
    (1 + axialCoeff q d) * (1 + axialCoeff q (-d)) =
      q + axialCoeff q d * axialCoeff q (-d) := by
  have hs := axialCoeff_add_neg hq0 hd
  linear_combination hs

lemma one_add_axialCoeff_ne_zero {q : ℂ} {r : ℕ} (hq : IsPrimitiveRoot q r) (hr : 4 ≤ r)
    {d : ℤ} (hd1 : 2 ≤ |d|) (hd2 : |d| ≤ (r : ℤ) - 2) :
    1 + axialCoeff q d ≠ 0 := by
  have hq0 := primRoot_ne_zero hq (by omega)
  have h1 : 1 - q ^ (-d) ≠ 0 := one_sub_zpow_neg_ne_zero hq ⟨by omega, by omega⟩
  unfold axialCoeff
  rw [one_add_div h1, div_ne_zero_iff]
  refine ⟨?_, h1⟩
  have heq : 1 - q ^ (-d) + (q - 1) = q - q ^ (-d) := by ring
  rw [heq, sub_ne_zero]
  intro hc
  have h1' : q ^ 1 = q ^ (-d) := by simpa using hc
  have hdvd : (r : ℤ) ∣ (1 - (-d)) := (primRoot_zpow_eq_iff hq hq0 1 (-d)).mp h1'
  have hpos : 1 + d ≠ 0 := by
    rcases le_or_gt 0 d with h | h
    · rw [abs_of_nonneg h] at hd1; omega
    · rw [abs_of_neg h] at hd1; omega
  have habs : |1 + d| < (r : ℤ) := by
    rcases le_or_gt 0 d with h | h
    · rw [abs_of_nonneg h] at hd2; rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg h] at hd1 hd2; rw [abs_of_neg (by omega)]; omega
  have hle : (r : ℤ) ≤ |1 + d| :=
    Int.le_of_dvd (abs_pos.mpr hpos) (int_dvd_abs (by simpa [sub_neg_eq_add] using hdvd))
  omega

/-- Generic braid identity for `a_u = (q - 1) / (1 - u⁻¹)` with `u = q^x, v = q^y` (`uv = q^{x+y}`).
All 6 matrix-entry identities of the `S_3` Young seminormal braid relation follow from two simple
rational identities in `(q, u, v)`. -/
lemma axialCoeff_braid_gen {q : ℂ} (hq0 : q ≠ 0) {d1 d2 : ℤ}
    (h1 : q ^ d1 ≠ 1) (h2 : q ^ d2 ≠ 1) (h12 : q ^ (d1 + d2) ≠ 1) :
    let a1 := axialCoeff q d1
    let b1 := axialCoeff q (-d1)
    let a2 := axialCoeff q d2
    let b2 := axialCoeff q (-d2)
    let a3 := axialCoeff q (d1 + d2)
    (a1 * a2 * a1 + (1 + a1) * a3 * (1 + b1) =
      a2 * a1 * a2 + (1 + a2) * a3 * (1 + b2)) ∧
    (a1 * a2 + a3 * b1 = a2 * a3) := by
  dsimp only
  set u := q ^ d1
  set v := q ^ d2
  have hu0 : u ≠ 0 := zpow_ne_zero d1 hq0
  have hv0 : v ≠ 0 := zpow_ne_zero d2 hq0
  have hd1 : 1 - u⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => h1 (inv_eq_one.mp h.symm))
  have hd1' : 1 - u ≠ 0 := sub_ne_zero.mpr h1.symm
  have hd2 : 1 - v⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => h2 (inv_eq_one.mp h.symm))
  have hd2' : 1 - v ≠ 0 := sub_ne_zero.mpr h2.symm
  have huv : q ^ (d1 + d2) = u * v := zpow_add₀ hq0 d1 d2
  have hd3 : 1 - (u * v)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (fun h => h12 (huv.trans (inv_eq_one.mp h.symm)))
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hv1 : v - 1 ≠ 0 := sub_ne_zero.mpr h2
  have huv1 : u * v - 1 ≠ 0 := sub_ne_zero.mpr (fun h => h12 (huv.trans h))
  have eq_a1 : axialCoeff q d1 = u * (q - 1) / (u - 1) := by
    change (q - 1) / (1 - q ^ (-d1)) = _; rw [zpow_neg]
    change (q - 1) / (1 - u⁻¹) = _; field_simp [hu0, hd1, hu1]
  have eq_b1 : axialCoeff q (-d1) = -(q - 1) / (u - 1) := by
    change (q - 1) / (1 - q ^ (- -d1)) = _; rw [neg_neg]
    change (q - 1) / (1 - u) = _; field_simp [hd1', hu1]; ring
  have eq_a2 : axialCoeff q d2 = v * (q - 1) / (v - 1) := by
    change (q - 1) / (1 - q ^ (-d2)) = _; rw [zpow_neg]
    change (q - 1) / (1 - v⁻¹) = _; field_simp [hv0, hd2, hv1]
  have eq_b2 : axialCoeff q (-d2) = -(q - 1) / (v - 1) := by
    change (q - 1) / (1 - q ^ (- -d2)) = _; rw [neg_neg]
    change (q - 1) / (1 - v) = _; field_simp [hd2', hv1]; ring
  have eq_a3 : axialCoeff q (d1 + d2) = u * v * (q - 1) / (u * v - 1) := by
    change (q - 1) / (1 - q ^ (-(d1 + d2))) = _; rw [zpow_neg, huv]
    field_simp [hu0, hv0, hd3, huv1]
  rw [eq_a1, eq_b1, eq_a2, eq_b2, eq_a3]
  exact ⟨by field_simp [hu1, hv1, huv1]; ring, by field_simp [hu1, hv1, huv1]; ring⟩

/-! ## Section 2: Combinatorics of `(k, r)`-admissible Young diagrams and tableaux -/

def incShape {k : ℕ} (μ : Fin k → ℕ) (a : Fin k) : Fin k → ℕ :=
  fun i => μ i + if i = a then 1 else 0

def decShape {k : ℕ} (μ : Fin k → ℕ) (a : Fin k) : Fin k → ℕ :=
  fun i => μ i - if i = a then 1 else 0

lemma prefixShape_zero {k n : ℕ} (row : Fin n → Fin k) :
    prefixShape row 0 = fun _ => 0 := by
  funext i; simp [prefixShape]

lemma prefixShape_succ {k n : ℕ} (row : Fin n → Fin k) {m : ℕ} (hm : m < n) :
    prefixShape row (m + 1) = incShape (prefixShape row m) (row ⟨m, hm⟩) := by
  funext i
  simp only [prefixShape, incShape]
  let sm : Fin n := ⟨m, hm⟩
  by_cases hi : i = row sm
  · have hset : (Finset.univ.filter fun s : Fin n => s.1 < m + 1 ∧ row s = i) =
        insert sm (Finset.univ.filter fun s : Fin n => s.1 < m ∧ row s = i) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hs, hr⟩
        by_cases hsm : s.1 = m
        · exact Or.inl (Fin.ext hsm)
        · exact Or.inr ⟨by omega, hr⟩
      · rintro (rfl | ⟨hs, hr⟩)
        · exact ⟨Nat.lt_succ_self m, hi.symm⟩
        · exact ⟨by omega, hr⟩
    have hnot : sm ∉ Finset.univ.filter (fun s : Fin n => s.1 < m ∧ row s = i) := by
      simp [sm]
    rw [hset, Finset.card_insert_of_notMem hnot, if_pos hi, add_comm]
  · have hset : (Finset.univ.filter fun s : Fin n => s.1 < m + 1 ∧ row s = i) =
        (Finset.univ.filter fun s : Fin n => s.1 < m ∧ row s = i) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hs, hr⟩ => ⟨?_, hr⟩, fun ⟨hs, hr⟩ => ⟨by omega, hr⟩⟩
      by_contra hge
      have hsm : s = sm := Fin.ext (by dsimp [sm]; omega)
      exact hi (hr.symm.trans (congrArg row hsm))
    rw [hset, if_neg hi, add_zero]

lemma sum_prefixShape {k n : ℕ} (row : Fin n → Fin k) {m : ℕ} (hm : m ≤ n) :
    ∑ i : Fin k, prefixShape row m i = m := by
  induction m with
  | zero => simp [prefixShape_zero]
  | succ m ih =>
    rw [prefixShape_succ row (by omega)]
    simp only [incShape, Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

lemma isKRAdmissibleShape_iff {k r : ℕ} (hk : 1 ≤ k) (μ : Fin k → ℕ) :
    IsKRAdmissibleShape k r μ ↔
      Antitone μ ∧ μ ⟨0, hk⟩ - μ ⟨k - 1, by omega⟩ ≤ r - k := by
  refine ⟨fun ⟨ha, hb⟩ => ⟨ha, hb _ _⟩, fun ⟨ha, hb⟩ => ⟨ha, fun i j => ?_⟩⟩
  have h1 : μ i ≤ μ ⟨0, hk⟩ := ha (Fin.le_def.mpr (Nat.zero_le _))
  have h2 : μ ⟨k - 1, by omega⟩ ≤ μ j := ha (Fin.le_def.mpr (by dsimp; omega))
  omega

lemma prefixShape_swapEntry_ne {k n : ℕ} (row : Fin n → Fin k) (i : Fin (n - 1))
    {m : ℕ} (hm : m ≠ i.1 + 1) :
    prefixShape (swapEntry row i) m = prefixShape row m := by
  funext a
  simp only [prefixShape, swapEntry, Function.comp_apply]
  let σ := Equiv.swap
    (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : Fin n)
    ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
  have hσ_lt : ∀ s : Fin n, s.1 < m → (σ s).1 < m := by
    intro s hs
    by_cases h0 : s = ⟨i.1, by omega⟩
    · rw [h0] at hs ⊢; simp only [σ, Equiv.swap_apply_left]; dsimp at hs ⊢; omega
    · by_cases h1 : s = ⟨i.1 + 1, by omega⟩
      · rw [h1] at hs ⊢; simp only [σ, Equiv.swap_apply_right]; dsimp at hs ⊢; omega
      · dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hs
  refine Finset.card_bij (fun s _ => σ s)
    (fun s hs => by
      have hm1 := (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_lt s hm1.1, hm1.2⟩)
    (fun _ _ _ _ h => σ.injective h)
    (fun s hs => ⟨σ s, by
      have hm1 := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_lt s hm1.1, ?_⟩
      change row (σ (σ s)) = a
      rw [Equiv.swap_apply_self]; exact hm1.2,
      Equiv.swap_apply_self _ _ s⟩)

lemma isKRTableau_swapEntry_iff {k r n : ℕ} {lam : KRDiagram k r n}
    (t : KRTableau lam) (i : Fin (n - 1)) :
    IsKRTableau lam (swapEntry t.1 i) ↔
      IsKRAdmissibleShape k r
        (incShape (prefixShape t.1 i.1) (t.1 ⟨i.1 + 1, by omega⟩)) := by
  have hmid : prefixShape (swapEntry t.1 i) (i.1 + 1) =
      incShape (prefixShape t.1 i.1) (t.1 ⟨i.1 + 1, by omega⟩) := by
    rw [prefixShape_succ _ (by omega), prefixShape_swapEntry_ne _ _ (by omega)]
    simp [swapEntry]
  refine ⟨fun h => hmid ▸ h.1 (i.1 + 1) (by omega), fun h => ⟨fun m hm => ?_, ?_⟩⟩
  · by_cases hmi : m = i.1 + 1
    · rw [hmi, hmid]; exact h
    · rw [prefixShape_swapEntry_ne _ _ hmi]; exact t.2.1 m hm
  · rw [prefixShape_swapEntry_ne _ _ (by omega)]; exact t.2.2

/-- Exact axial-distance and swap-admissibility properties for adjacent entries in `KRTableau`. -/
lemma axialDist_properties {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    {lam : KRDiagram k r n} (t : KRTableau lam) (i : Fin (n - 1)) :
    let s0 : Fin n := ⟨i.1, by omega⟩
    let s1 : Fin n := ⟨i.1 + 1, by omega⟩
    let d : ℤ := boxContent t.1 s1 - boxContent t.1 s0
    (1 ≤ |d| ∧ |d| ≤ (r : ℤ) - 1) ∧
    (t.1 s0 = t.1 s1 → d = 1) ∧
    (t.1 s0 ≠ t.1 s1 →
      (IsKRTableau lam (swapEntry t.1 i) ↔ (2 ≤ |d| ∧ |d| ≤ (r : ℤ) - 2))) ∧
    (t.1 s0 ≠ t.1 s1 → ¬IsKRTableau lam (swapEntry t.1 i) →
      d = -1 ∨ d = (r : ℤ) - 1) := by
  intro s0 s1 d
  set μ := prefixShape t.1 i.1
  have hμ := t.2.1 i.1 (by omega)
  have hμ1 := t.2.1 (i.1 + 1) (by omega)
  have hμ2 := t.2.1 (i.1 + 2) (by omega)
  rw [prefixShape_succ t.1 (by omega)] at hμ1
  rw [prefixShape_succ t.1 (by omega), prefixShape_succ t.1 (by omega)] at hμ2
  set a0 := t.1 s0
  set a1 := t.1 s1
  by_cases heq : a0 = a1
  · have hd1 : d = 1 := by
      simp only [d, boxContent, s1, s0, prefixShape_succ t.1 (show i.1 < n by omega), incShape]
      change ((μ a1 + if a1 = a0 then 1 else 0 : ℕ) : ℤ) - a1.1 - ((μ a0 : ℤ) - a0.1) = 1
      rw [heq, if_pos rfl]; push_cast; ring
    refine ⟨by rw [hd1]; norm_num; omega, fun _ => hd1, fun h => absurd heq h,
      fun h => absurd heq h⟩
  · have hd_eq : d = ((μ a1 : ℤ) - a1.1) - ((μ a0 : ℤ) - a0.1) := by
      simp only [d, boxContent, s1, s0, prefixShape_succ t.1 (show i.1 < n by omega), incShape]
      change ((μ a1 + if a1 = a0 then 1 else 0 : ℕ) : ℤ) - a1.1 - ((μ a0 : ℤ) - a0.1) = _
      rw [if_neg (Ne.symm heq), add_zero]
    have hdiff : μ a0 - μ a1 ≤ r - k ∧ μ a1 - μ a0 ≤ r - k := ⟨hμ.2 a0 a1, hμ.2 a1 a0⟩
    have hbounds : 1 ≤ |d| ∧ |d| ≤ (r : ℤ) - 1 := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hle : μ a1 ≤ μ a0 := hμ.1 hlt.le
        have hlt' : a0.1 < a1.1 := hlt
        have hd_neg : d < 0 := by rw [hd_eq]; omega
        rw [abs_of_neg hd_neg]; rw [hd_eq]; omega
      · have hle : μ a0 ≤ μ a1 := hμ.1 hgt.le
        have hgt' : a1.1 < a0.1 := hgt
        have hd_pos : 0 < d := by rw [hd_eq]; omega
        rw [abs_of_pos hd_pos]; rw [hd_eq]; omega
    -- Check `d ≠ 1` and `d ≠ -(r - 1)` from `hμ1`!
    have ha0k : a0.1 < k := a0.2
    have ha1k : a1.1 < k := a1.2
    have hd_ne_one : d ≠ 1 := by
      intro h1; rw [hd_eq] at h1
      have hgt : a1.1 < a0.1 := by
        by_contra hle
        have hlt : a0.1 < a1.1 := lt_of_le_of_ne (Nat.le_of_not_lt hle) (Fin.val_ne_of_ne heq)
        have : μ a1 ≤ μ a0 := hμ.1 (Fin.le_def.mpr hlt.le); omega
      have hle : μ a0 ≤ μ a1 := hμ.1 (Fin.le_def.mpr hgt.le)
      have hanti : incShape μ a0 a0 ≤ incShape μ a0 a1 := hμ1.1 (Fin.le_def.mpr hgt.le)
      simp only [incShape, ↓reduceIte, if_neg (Ne.symm heq)] at hanti
      omega
    have hd_ne_neg_rm1 : d ≠ -((r : ℤ) - 1) := by
      intro hm1; rw [hd_eq] at hm1
      have hlt : a0.1 < a1.1 := by
        by_contra hle
        have hgt : a1.1 < a0.1 :=
          lt_of_le_of_ne (Nat.le_of_not_lt hle) (Fin.val_ne_of_ne heq).symm
        have : μ a0 ≤ μ a1 := hμ.1 (Fin.le_def.mpr hgt.le); omega
      have hle : μ a1 ≤ μ a0 := hμ.1 (Fin.le_def.mpr hlt.le)
      have hw : incShape μ a0 a0 - incShape μ a0 a1 ≤ r - k := hμ1.2 a0 a1
      simp only [incShape, ↓reduceIte, if_neg (Ne.symm heq)] at hw
      omega
    -- Check `IsKRTableau lam (swapEntry t.1 i) ↔ d ≠ -1 ∧ d ≠ r - 1`!
    have hsw_iff : IsKRTableau lam (swapEntry t.1 i) ↔ (d ≠ -1 ∧ d ≠ (r : ℤ) - 1) := by
      rw [isKRTableau_swapEntry_iff]
      constructor
      · rintro ⟨hanti, hw⟩
        refine ⟨fun hm1 => ?_, fun hrm1 => ?_⟩
        · rw [hd_eq] at hm1
          have hlt : a0.1 < a1.1 := by
            by_contra hle
            have hgt : a1.1 < a0.1 :=
              lt_of_le_of_ne (Nat.le_of_not_lt hle) (Fin.val_ne_of_ne heq).symm
            have : μ a0 ≤ μ a1 := hμ.1 (Fin.le_def.mpr hgt.le); omega
          have hle : μ a1 ≤ μ a0 := hμ.1 (Fin.le_def.mpr hlt.le)
          have hbad : incShape μ a1 a1 ≤ incShape μ a1 a0 := hanti (Fin.le_def.mpr hlt.le)
          simp only [incShape, ↓reduceIte, if_neg heq] at hbad
          omega
        · rw [hd_eq] at hrm1
          have hgt : a1.1 < a0.1 := by
            by_contra hle
            have hlt : a0.1 < a1.1 :=
              lt_of_le_of_ne (Nat.le_of_not_lt hle) (Fin.val_ne_of_ne heq)
            have : μ a1 ≤ μ a0 := hμ.1 (Fin.le_def.mpr hlt.le); omega
          have hle : μ a0 ≤ μ a1 := hμ.1 (Fin.le_def.mpr hgt.le)
          have hbad : incShape μ a1 a1 - incShape μ a1 a0 ≤ r - k := hw a1 a0
          simp only [incShape, ↓reduceIte, if_neg heq] at hbad
          omega
      · rintro ⟨hne1, hner⟩
        rw [hd_eq] at hne1 hner
        refine (isKRAdmissibleShape_iff (by omega) _).mpr ⟨fun x y hxy => ?_, ?_⟩
        · simp only [incShape]
          by_cases hy : y = a1
          · rw [hy, if_pos rfl]
            by_cases hx : x = a1
            · rw [hx, if_pos rfl]
            · rw [if_neg hx]
              have hlt : x.1 < a1.1 := lt_of_le_of_ne (by rwa [← hy]) (fun hv => hx (Fin.ext hv))
              by_cases hxa : x = a0
              · have hlta : a0.1 < a1.1 := hxa ▸ hlt
                rw [hxa]
                have hle : μ a1 ≤ μ a0 := hμ.1 (Fin.le_def.mpr hlta.le)
                have hstrict : a0.1 + 1 < a1.1 ∨ μ a1 < μ a0 := by omega
                rcases hstrict with hgap | hmu
                · let mid : Fin k := ⟨a0.1 + 1, by omega⟩
                  have hma0 : mid ≠ a0 := fun hc => by
                    have := congrArg Fin.val hc; dsimp [mid] at this; omega
                  have hma1 : mid ≠ a1 := fun hc => by
                    have := congrArg Fin.val hc; dsimp [mid] at this; omega
                  have hm2 : incShape (incShape μ a0) a1 a1 ≤ incShape (incShape μ a0) a1 mid :=
                    hμ2.1 (Fin.le_def.mpr (by dsimp [mid]; omega))
                  change (μ a1 + if a1 = a0 then 1 else 0) + (if a1 = a1 then 1 else 0) ≤
                    (μ mid + if mid = a0 then 1 else 0) + (if mid = a1 then 1 else 0) at hm2
                  rw [if_neg (Ne.symm heq), if_pos rfl, if_neg hma0, if_neg hma1] at hm2
                  have hxm : μ mid ≤ μ a0 := hμ.1 (Fin.le_def.mpr (by dsimp [mid]; omega))
                  change μ a1 + 1 ≤ μ a0; omega
                · change μ a1 + 1 ≤ μ a0; omega
              · have h2 : incShape (incShape μ a0) a1 a1 ≤ incShape (incShape μ a0) a1 x :=
                  hμ2.1 (Fin.le_def.mpr hlt.le)
                change (μ a1 + if a1 = a0 then 1 else 0) + (if a1 = a1 then 1 else 0) ≤
                  (μ x + if x = a0 then 1 else 0) + (if x = a1 then 1 else 0) at h2
                rw [if_neg (Ne.symm heq), if_pos rfl, if_neg hxa, if_neg hx] at h2
                omega
          · have hle : μ y ≤ μ x := hμ.1 hxy
            change (μ y + if y = a1 then 1 else 0) ≤ (μ x + if x = a1 then 1 else 0)
            rw [if_neg hy]; split_ifs <;> omega
        · let f0 : Fin k := ⟨0, by omega⟩
          let fk : Fin k := ⟨k - 1, by omega⟩
          change incShape μ a1 f0 - incShape μ a1 fk ≤ r - k
          simp only [incShape]
          by_cases h0 : f0 = a1
          · have hfk_ne : fk ≠ a1 := fun h => by
              have := congrArg Fin.val (h0.trans h.symm); dsimp [f0, fk] at this; omega
            rw [if_pos h0, if_neg hfk_ne, h0]
            by_cases hfk0 : fk = a0
            · rw [hfk0]
              have hw0 : μ a1 - μ a0 ≤ r - k := hμ.2 a1 a0
              have ha1v : a1.1 = 0 := by rw [← h0]
              have ha0v : a0.1 = k - 1 := by rw [← hfk0]
              have hle : μ a0 ≤ μ a1 := hμ.1 (Fin.le_def.mpr (by omega))
              omega
            · have hw2 : incShape (incShape μ a0) a1 a1 - incShape (incShape μ a0) a1 fk ≤ r - k :=
                hμ2.2 a1 fk
              simp only [incShape, ↓reduceIte, if_neg (Ne.symm heq), if_neg hfk_ne,
                if_neg hfk0] at hw2
              omega
          · rw [if_neg h0]
            have hw0 : μ f0 - μ fk ≤ r - k := hμ.2 f0 fk
            split_ifs <;> omega
    refine ⟨hbounds, fun h => absurd h heq, fun _ => ?_, fun _ hnot => ?_⟩
    · rw [hsw_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt 0 d with hp | hn
        · rw [abs_of_nonneg hp] at hbounds ⊢; omega
        · rw [abs_of_neg hn] at hbounds ⊢; omega
      · rintro ⟨h1, h2⟩
        refine ⟨fun hc => by rw [hc] at h1; norm_num at h1,
          fun hc => by rw [hc] at h2; rw [abs_of_nonneg (by omega)] at h2; omega⟩
    · rw [hsw_iff] at hnot; tauto

lemma swapEntry_contents {k n : ℕ} (row : Fin n → Fin k) (i : Fin (n - 1))
    (hne : row ⟨i.1, by omega⟩ ≠ row ⟨i.1 + 1, by omega⟩) :
    boxContent (swapEntry row i) ⟨i.1, by omega⟩ = boxContent row ⟨i.1 + 1, by omega⟩ ∧
    boxContent (swapEntry row i) ⟨i.1 + 1, by omega⟩ = boxContent row ⟨i.1, by omega⟩ := by
  have hp0 : prefixShape (swapEntry row i) i.1 = prefixShape row i.1 :=
    prefixShape_swapEntry_ne row i (by omega)
  have hs0 : swapEntry row i ⟨i.1, by omega⟩ = row ⟨i.1 + 1, by omega⟩ := by simp [swapEntry]
  have hs1 : swapEntry row i ⟨i.1 + 1, by omega⟩ = row ⟨i.1, by omega⟩ := by simp [swapEntry]
  constructor
  · simp only [boxContent, hp0, hs0, prefixShape_succ row (show i.1 < n by omega),
      incShape, if_neg hne.symm, add_zero]
  · simp only [boxContent, prefixShape_succ (swapEntry row i) (show i.1 < n by omega),
      hp0, hs0, hs1, incShape, if_neg hne, add_zero]

lemma swapEntry_self {k n : ℕ} (row : Fin n → Fin k) (i : Fin (n - 1)) :
    swapEntry (swapEntry row i) i = row := by
  funext s; simp [swapEntry]

lemma swapEntry_apply_left {k n : ℕ} (row : Fin n → Fin k) (i : Fin (n - 1)) :
    swapEntry row i ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ =
      row ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
  simp [swapEntry]

lemma swapEntry_apply_right {k n : ℕ} (row : Fin n → Fin k) (i : Fin (n - 1)) :
    swapEntry row i ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ =
      row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ := by
  simp [swapEntry]

lemma swapEntry_apply_of_ne {k n : ℕ} (row : Fin n → Fin k) (i : Fin (n - 1))
    (s : Fin n) (h1 : s.1 ≠ i.1) (h2 : s.1 ≠ i.1 + 1) :
    swapEntry row i s = row s := by
  dsimp [swapEntry]
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
    (fun h => h2 (congrArg Fin.val h))]

lemma swapEntry_eq_self_iff {k n : ℕ} (row : Fin n → Fin k) (i : Fin (n - 1)) :
    swapEntry row i = row ↔ row ⟨i.1, by omega⟩ = row ⟨i.1 + 1, by omega⟩ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrFun h ⟨i.1, by omega⟩; simpa [swapEntry] using this.symm
  · funext s
    simp only [swapEntry, Function.comp_apply]
    by_cases h0 : s = ⟨i.1, by omega⟩
    · subst h0; simp [h]
    · by_cases h1 : s = ⟨i.1 + 1, by omega⟩
      · subst h1; simp [h]
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

/-! ### Truncation, extension, nonemptiness, connectedness, and corner counting -/

def isKRRem {k r : ℕ} (μ : Fin k → ℕ) (a : Fin k) : Prop :=
  1 ≤ μ a ∧ IsKRAdmissibleShape k r (decShape μ a)

def isKRAdd {k r : ℕ} (μ : Fin k → ℕ) (a : Fin k) : Prop :=
  IsKRAdmissibleShape k r (incShape μ a)

lemma incShape_decShape {k : ℕ} {μ : Fin k → ℕ} {a : Fin k} (h : 1 ≤ μ a) :
    incShape (decShape μ a) a = μ := by
  funext i; simp only [incShape, decShape]; split_ifs with hi
  · subst hi; omega
  · omega

lemma decShape_incShape {k : ℕ} (μ : Fin k → ℕ) (a : Fin k) :
    decShape (incShape μ a) a = μ := by
  funext i; simp only [incShape, decShape]; split_ifs <;> omega

lemma exists_krRem {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (lam : KRDiagram k r (n + 1)) : ∃ a : Fin k, isKRRem (k := k) (r := r) lam.1 a := by
  let f0 : Fin k := ⟨0, by omega⟩
  let fk : Fin k := ⟨k - 1, by omega⟩
  have hanti := lam.2.1.1
  have hw : lam.1 f0 - lam.1 fk ≤ r - k := lam.2.1.2 f0 fk
  by_cases hconst : lam.1 f0 = lam.1 fk
  · -- All rows equal and positive; remove from last row `fk`!
    have hall : ∀ i : Fin k, lam.1 i = lam.1 fk := fun i =>
      le_antisymm ((hanti (Fin.le_def.mpr (Nat.zero_le _))).trans hconst.le)
        (hanti (Fin.le_def.mpr (by dsimp [fk]; omega)))
    have hpos : 1 ≤ lam.1 fk := by
      by_contra h0
      have hsum := lam.2.2
      have : ∀ i : Fin k, lam.1 i = 0 := fun i => by rw [hall i]; omega
      simp [this] at hsum
    refine ⟨fk, hpos, (isKRAdmissibleShape_iff (by omega) _).mpr ⟨fun x y hxy => ?_, ?_⟩⟩
    · simp only [decShape, hall x, hall y]
      by_cases hy : y = fk <;> by_cases hx : x = fk
      · simp [hy, hx]
      · simp only [hy, hx, ↓reduceIte]; omega
      · exfalso; apply hy; apply Fin.ext
        have hle : x.1 ≤ y.1 := hxy
        have hxv : x.1 = k - 1 := congrArg Fin.val hx
        have hyk : y.1 < k := y.2
        dsimp [fk]; omega
      · simp [hy, hx]
    · have h0ne : f0 ≠ fk := fun h => by have := congrArg Fin.val h; dsimp [f0, fk] at this; omega
      have h1 : decShape lam.1 fk f0 = lam.1 fk := by
        change lam.1 f0 - (if f0 = fk then 1 else 0) = lam.1 fk
        rw [if_neg h0ne, hall f0, Nat.sub_zero]
      have h2 : decShape lam.1 fk fk = lam.1 fk - 1 := by
        change lam.1 fk - (if fk = fk then 1 else 0) = lam.1 fk - 1; rw [if_pos rfl]
      have hw0 : decShape lam.1 fk f0 - decShape lam.1 fk fk ≤ r - k := by rw [h1, h2]; omega
      exact hw0
  · -- Pick the largest `i` with `lam.1 i > lam.1 fk`!
    have hgt0 : lam.1 fk < lam.1 f0 := lt_of_le_of_ne (hanti (Fin.le_def.mpr (Nat.zero_le _)))
      (Ne.symm hconst)
    let S : Finset (Fin k) := Finset.univ.filter fun i => lam.1 fk < lam.1 i
    have hSne : S.Nonempty := ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt0⟩⟩
    let a : Fin k := S.max' hSne
    have ha_gt : lam.1 fk < lam.1 a := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have ha_ne_fk : a ≠ fk := fun h => by rw [h] at ha_gt; omega
    have ha_max : ∀ j : Fin k, a < j → lam.1 j = lam.1 fk := fun j haj => by
      have hle : lam.1 fk ≤ lam.1 j := hanti (Fin.le_def.mpr (by dsimp [fk]; omega))
      by_contra hne
      have hjS : j ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle (Ne.symm hne)⟩
      exact absurd (Finset.le_max' S j hjS) (not_le.mpr haj)
    refine ⟨a, by omega, (isKRAdmissibleShape_iff (by omega) _).mpr ⟨fun x y hxy => ?_, ?_⟩⟩
    · simp only [decShape]
      by_cases hx : x = a
      · rw [hx]
        by_cases hy : y = a
        · rw [hy]
        · have hlt : a < y := lt_of_le_of_ne (hx ▸ hxy) (Ne.symm hy)
          rw [if_pos rfl, if_neg hy, ha_max y hlt]; omega
      · have hle : lam.1 y ≤ lam.1 x := hanti hxy; split_ifs <;> omega
    · change decShape lam.1 a f0 - decShape lam.1 a fk ≤ r - k
      have hw0 : lam.1 f0 - lam.1 fk ≤ r - k := lam.2.1.2 f0 fk
      simp only [decShape, if_neg ha_ne_fk.symm]; split_ifs <;> omega

def remDiagram {k r n : ℕ} (lam : KRDiagram k r (n + 1)) {a : Fin k}
    (ha : isKRRem (k := k) (r := r) lam.1 a) : KRDiagram k r n :=
  ⟨decShape lam.1 a, ha.2, by
    have hsum := lam.2.2
    have h1 := ha.1
    have : ∑ i : Fin k, lam.1 i = (∑ i : Fin k, decShape lam.1 a i) + 1 := by
      conv_lhs => rw [← incShape_decShape h1]
      simp [incShape, Finset.sum_add_distrib]
    omega⟩

def snocTableau {k r n : ℕ} {lam : KRDiagram k r (n + 1)} {a : Fin k}
    {ha : isKRRem (k := k) (r := r) lam.1 a} (u : KRTableau (remDiagram lam ha)) :
    KRTableau lam :=
  ⟨Fin.snoc u.1 a, by
    have hpref : ∀ m ≤ n, prefixShape (Fin.snoc u.1 a) m = prefixShape u.1 m := by
      intro m hm; funext i
      simp only [prefixShape]
      refine Finset.card_bij (fun s hs => ⟨s.1, by
          have := (Finset.mem_filter.mp hs).2.1; omega⟩)
        (fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          refine ⟨hs.1, ?_⟩
          have hlt : s.1 < n := by omega
          have hsn : s = (⟨s.1, hlt⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hsn, Fin.snoc_castSucc] at hs; exact hs.2)
        (fun s1 _ s2 _ h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        (fun s hs => ⟨s.castSucc, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
            Fin.snoc_castSucc] at hs ⊢
          exact hs, Fin.ext rfl⟩)
    have hlast : prefixShape (Fin.snoc u.1 a) (n + 1) = lam.1 := by
      rw [prefixShape_succ _ (Nat.lt_succ_self n), hpref n le_rfl, u.2.2]
      have : (Fin.snoc u.1 a : Fin (n + 1) → Fin k) ⟨n, Nat.lt_succ_self n⟩ = a :=
        Fin.snoc_last (α := fun _ : Fin (n + 1) => Fin k) a u.1
      rw [this]; exact incShape_decShape ha.1
    refine ⟨fun m hm => ?_, hlast⟩
    by_cases hmn : m ≤ n
    · rw [hpref m hmn]; exact u.2.1 m hmn
    · have : m = n + 1 := by omega
      rw [this, hlast]; exact lam.2.1⟩

lemma initTableauRem {k r n : ℕ} {lam : KRDiagram k r (n + 1)} (t : KRTableau lam) :
    isKRRem (k := k) (r := r) lam.1 (t.1 (Fin.last n)) := by
  have hlast := t.2.2
  rw [prefixShape_succ t.1 (Nat.lt_succ_self n)] at hlast
  have hdec : decShape lam.1 (t.1 (Fin.last n)) = prefixShape t.1 n := by
    rw [← hlast]; exact decShape_incShape _ _
  refine ⟨?_, ?_⟩
  · have h1 := congrFun hlast (t.1 (Fin.last n))
    change prefixShape t.1 n (t.1 (Fin.last n)) +
      (if t.1 (Fin.last n) = t.1 (Fin.last n) then 1 else 0) = lam.1 (t.1 (Fin.last n)) at h1
    rw [if_pos rfl] at h1; omega
  · rw [hdec]; exact t.2.1 n (Nat.le_succ n)

def initTableau {k r n : ℕ} {lam : KRDiagram k r (n + 1)} (t : KRTableau lam) :
    KRTableau (remDiagram lam (initTableauRem t)) :=
  ⟨Fin.init t.1, by
    have hpref : ∀ m ≤ n, prefixShape (Fin.init t.1) m = prefixShape t.1 m := by
      intro m hm; funext i
      simp only [prefixShape]
      refine Finset.card_bij (fun s _ => s.castSucc)
        (fun s hs => by
          have hm1 := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1.1, hm1.2⟩)
        (fun _ _ _ _ h => Fin.castSucc_injective n h)
        (fun s hs => by
          have hm1 := (Finset.mem_filter.mp hs).2
          have hlt : s.1 < n := by omega
          exact ⟨⟨s.1, hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1.1, hm1.2⟩, Fin.ext rfl⟩)
    refine ⟨fun m hm => by rw [hpref m hm]; exact t.2.1 m (by omega), ?_⟩
    rw [hpref n le_rfl]
    change prefixShape t.1 n = decShape lam.1 (t.1 (Fin.last n))
    have hlast := t.2.2
    rw [prefixShape_succ t.1 (Nat.lt_succ_self n)] at hlast
    rw [← hlast]; exact (decShape_incShape _ _).symm⟩

lemma snocTableau_initTableau {k r n : ℕ} {lam : KRDiagram k r (n + 1)} (t : KRTableau lam) :
    snocTableau (initTableau t) = t := by
  apply Subtype.ext; exact Fin.snoc_init_self t.1

lemma krTableau_nonempty {k r : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r) :
    ∀ {n : ℕ} (lam : KRDiagram k r n), Nonempty (KRTableau lam)
  | 0, lam =>
    ⟨⟨Fin.elim0, by
      have h0 : lam.1 = fun _ => 0 := by
        funext i
        have := Finset.sum_eq_zero_iff.mp lam.2.2 i (Finset.mem_univ i)
        exact this
      refine ⟨fun m hm => ?_, by rw [prefixShape_zero, h0]⟩
      have : m = 0 := by omega
      subst this; rw [prefixShape_zero, ← h0]; exact lam.2.1⟩⟩
  | n + 1, lam => by
    obtain ⟨a, ha⟩ := exists_krRem hk hr lam
    obtain ⟨u⟩ := krTableau_nonempty hk hr (remDiagram lam ha)
    exact ⟨snocTableau u⟩

/-- Transitive closure of admissible adjacent swaps on `KRTableau lam` is universal. -/
inductive SwapConn {k r n : ℕ} {lam : KRDiagram k r n} :
    KRTableau lam → KRTableau lam → Prop
  | refl (t : KRTableau lam) : SwapConn t t
  | step {t u v : KRTableau lam} (i : Fin (n - 1)) (hu : u.1 = swapEntry t.1 i)
      (hne : t.1 ≠ u.1) (hrest : SwapConn u v) : SwapConn t v

lemma SwapConn.trans {k r n : ℕ} {lam : KRDiagram k r n} {a b c : KRTableau lam}
    (h1 : SwapConn a b) (h2 : SwapConn b c) : SwapConn a c := by
  induction h1 with
  | refl => exact h2
  | step i hu hne _ ih => exact SwapConn.step i hu hne (ih h2)

lemma SwapConn.symm {k r n : ℕ} {lam : KRDiagram k r n} {a b : KRTableau lam}
    (h : SwapConn a b) : SwapConn b a := by
  induction h with
  | refl t => exact SwapConn.refl t
  | @step t u _ i hu hne _ ih =>
    have hback : t.1 = swapEntry u.1 i := by rw [hu, swapEntry_self]
    exact ih.trans (SwapConn.step i hback hne.symm (SwapConn.refl _))

lemma SwapConn.snoc {k r n : ℕ} {lam : KRDiagram k r (n + 1)} {a : Fin k}
    {ha : isKRRem (k := k) (r := r) lam.1 a}
    {u v : KRTableau (remDiagram lam ha)} (h : SwapConn u v) :
    SwapConn (snocTableau (ha := ha) u) (snocTableau (ha := ha) v) := by
  induction h with
  | refl _ => exact SwapConn.refl _
  | @step t w _ i hw hne _ ih =>
    let i' : Fin (n + 1 - 1) := ⟨i.1, by omega⟩
    have hsw : (snocTableau (ha := ha) w).1 = swapEntry (snocTableau (ha := ha) t).1 i' := by
      funext s
      simp only [snocTableau, swapEntry, Function.comp_apply, hw]
      refine Fin.lastCases ?_ (fun j => ?_) s
      · have h0 : Fin.last n ≠ ⟨i'.1, by omega⟩ := fun hc => by
          have := congrArg Fin.val hc; simp [i'] at this; omega
        have h1 : Fin.last n ≠ ⟨i'.1 + 1, by omega⟩ := fun hc => by
          have := congrArg Fin.val hc; simp [i'] at this; omega
        rw [Fin.snoc_last, Equiv.swap_apply_of_ne_of_ne h0 h1, Fin.snoc_last]
      · have hi_lt : i.1 < n - 1 := i.2
        have hi'_val : i'.1 = i.1 := rfl
        have hi1_lt : i'.1 + 1 < n + 1 := by omega
        have hi0_lt : i'.1 < n + 1 := by omega
        have hgoal : swapEntry t.1 i j = swapEntry (Fin.snoc t.1 a) i' j.castSucc := by
          by_cases hj0 : j.1 = i.1
          · have hji : j = ⟨i.1, by omega⟩ := Fin.ext hj0
            have e1 : swapEntry t.1 i j = t.1 ⟨i.1 + 1, by omega⟩ :=
              (congrArg (swapEntry t.1 i) hji).trans (swapEntry_apply_left t.1 i)
            have hji' : j.castSucc = ⟨i'.1, Nat.lt_of_lt_of_le i'.2 (Nat.sub_le _ 1)⟩ :=
              Fin.ext hj0
            have e2 : swapEntry (Fin.snoc t.1 a) i' j.castSucc =
                Fin.snoc (α := fun _ : Fin (n + 1) => Fin k) t.1 a
                  ⟨i'.1 + 1, Nat.add_lt_of_lt_sub i'.2⟩ := by
              unfold swapEntry; dsimp only [Function.comp_apply]
              rw [hji', Equiv.swap_apply_left]
            have e3 : Fin.snoc (α := fun _ : Fin (n + 1) => Fin k) t.1 a
                  ⟨i'.1 + 1, Nat.add_lt_of_lt_sub i'.2⟩ =
                t.1 ⟨i.1 + 1, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => Fin k) a t.1 ⟨i.1 + 1, by omega⟩
            rw [e1, e2, e3]
          · by_cases hj1 : j.1 = i.1 + 1
            · have hji : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hj1
              have e1 : swapEntry t.1 i j = t.1 ⟨i.1, by omega⟩ :=
                (congrArg (swapEntry t.1 i) hji).trans (swapEntry_apply_right t.1 i)
              have hji' : j.castSucc = ⟨i'.1 + 1, Nat.add_lt_of_lt_sub i'.2⟩ := Fin.ext hj1
              have e2 : swapEntry (Fin.snoc t.1 a) i' j.castSucc =
                  Fin.snoc (α := fun _ : Fin (n + 1) => Fin k) t.1 a
                    ⟨i'.1, Nat.lt_of_lt_of_le i'.2 (Nat.sub_le _ 1)⟩ := by
                unfold swapEntry; dsimp only [Function.comp_apply]
                rw [hji', Equiv.swap_apply_right]
              have e3 : Fin.snoc (α := fun _ : Fin (n + 1) => Fin k) t.1 a
                    ⟨i'.1, Nat.lt_of_lt_of_le i'.2 (Nat.sub_le _ 1)⟩ =
                  t.1 ⟨i.1, by omega⟩ :=
                Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => Fin k) a t.1 ⟨i.1, by omega⟩
              rw [e1, e2, e3]
            · have hj0' : j.castSucc.1 ≠ i'.1 := hj0
              have hj1' : j.castSucc.1 ≠ i'.1 + 1 := hj1
              rw [swapEntry_apply_of_ne _ i j hj0 hj1,
                swapEntry_apply_of_ne _ i' j.castSucc hj0' hj1', Fin.snoc_castSucc]
        exact (Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => Fin k)
          a (swapEntry t.1 i) j).trans hgoal
    have hne' : (snocTableau (ha := ha) t).1 ≠ (snocTableau (ha := ha) w).1 := fun hc =>
      hne (funext fun j => by
        have := congrFun hc j.castSucc; simpa [snocTableau] using this)
    exact SwapConn.step i' hsw hne' ih

lemma swapConn_all {k r : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r) :
    ∀ {n : ℕ} {lam : KRDiagram k r n} (s t : KRTableau lam), SwapConn s t
  | 0, _, s, t => by
    have : s = t := Subtype.ext (funext fun x => Fin.elim0 x)
    rw [this]; exact SwapConn.refl t
  | 1, lam, s, t => by
    have : s = t := by
      apply Subtype.ext; funext j
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      by_contra hne
      have hs := congrFun s.2.2 (s.1 0)
      have ht := congrFun t.2.2 (s.1 0)
      rw [prefixShape_succ s.1 (by omega), prefixShape_zero] at hs
      rw [prefixShape_succ t.1 (by omega), prefixShape_zero] at ht
      change 0 + (if s.1 0 = s.1 0 then 1 else 0) = lam.1 (s.1 0) at hs
      change 0 + (if s.1 0 = t.1 0 then 1 else 0) = lam.1 (s.1 0) at ht
      rw [if_pos rfl] at hs; rw [if_neg hne] at ht; omega
    rw [this]; exact SwapConn.refl t
  | n + 2, lam, s, t => by
    set a := s.1 (Fin.last (n + 1))
    set b := t.1 (Fin.last (n + 1))
    have ha : isKRRem (k := k) (r := r) lam.1 a := initTableauRem s
    have hb : isKRRem (k := k) (r := r) lam.1 b := initTableauRem t
    by_cases hab : a = b
    · have ht' : isKRRem (k := k) (r := r) lam.1 a := hab ▸ hb
      let us : KRTableau (remDiagram lam ha) := initTableau s
      let ut : KRTableau (remDiagram lam ha) := ⟨(initTableau t).1, by
        have h1 := (initTableau t).2
        refine ⟨h1.1, h1.2.trans ?_⟩
        change decShape lam.1 b = decShape lam.1 a; rw [hab]⟩
      have hst := SwapConn.snoc (ha := ha) (swapConn_all hk hr us ut)
      have hss : snocTableau (ha := ha) us = s := snocTableau_initTableau s
      have htt : snocTableau (ha := ha) ut = t := by
        apply Subtype.ext; dsimp [snocTableau, ut, initTableau]
        rw [hab]; exact Fin.snoc_init_self t.1
      rw [hss, htt] at hst; exact hst
    · -- Remove both `a` and `b`!
      have hba : isKRRem (k := k) (r := r) (decShape lam.1 a) b := by
        refine ⟨by simp [decShape, Ne.symm hab, hb.1],
          (isKRAdmissibleShape_iff (by omega) _).mpr ⟨fun x y hxy => ?_, ?_⟩⟩
        · simp only [decShape]
          have h1 := ha.2.1 hxy
          have h2 := hb.2.1 hxy
          simp only [decShape] at h1 h2
          split_ifs at h1 h2 ⊢ <;> omega
        · let f0 : Fin k := ⟨0, by omega⟩
          let fk : Fin k := ⟨k - 1, by omega⟩
          have h1 := ha.2.2 f0 fk
          have h2 := hb.2.2 f0 fk
          have h0 := lam.2.1.2 f0 fk
          simp only [decShape] at h1 h2 ⊢
          have h0k : f0 ≠ fk := fun hc => by
            have := congrArg Fin.val hc; dsimp [f0, fk] at this; omega
          change (lam.1 f0 - if f0 = a then 1 else 0) - (if f0 = b then 1 else 0) -
            ((lam.1 fk - if fk = a then 1 else 0) - if fk = b then 1 else 0) ≤ r - k
          by_cases hfk_a : fk = a
          · have hfk_b : fk ≠ b := fun hc => hab (hfk_a.symm.trans hc)
            rw [if_pos hfk_a] at h1 ⊢; rw [if_neg hfk_b]
            split_ifs at h1 ⊢ <;> omega
          · rw [if_neg hfk_a]
            by_cases hfk_b : fk = b
            · rw [if_pos hfk_b] at h2 ⊢
              split_ifs at h2 ⊢ <;> omega
            · rw [if_neg hfk_b]
              split_ifs <;> omega
      have hab' : isKRRem (k := k) (r := r) (decShape lam.1 b) a := by
        have hcomm : decShape (decShape lam.1 b) a = decShape (decShape lam.1 a) b := by
          funext i; simp only [decShape]; split_ifs <;> omega
        exact ⟨by simp [decShape, hab, ha.1], hcomm ▸ hba.2⟩
      obtain ⟨u⟩ := krTableau_nonempty hk hr (remDiagram (remDiagram lam ha) hba)
      let u' : KRTableau (remDiagram (remDiagram lam hb) hab') := ⟨u.1, ⟨u.2.1, u.2.2.trans (by
        funext i; simp only [remDiagram, decShape]; split_ifs <;> omega)⟩⟩
      let s' : KRTableau lam := snocTableau (ha := ha) (snocTableau (ha := hba) u)
      let t' : KRTableau lam := snocTableau (ha := hb) (snocTableau (ha := hab') u')
      have hs1 : SwapConn s s' := by
        have := SwapConn.snoc (ha := ha)
          (swapConn_all hk hr (initTableau s) (snocTableau (ha := hba) u))
        rwa [snocTableau_initTableau] at this
      have ht1 : SwapConn t' t := by
        have := SwapConn.snoc (ha := hb)
          (swapConn_all hk hr (snocTableau (ha := hab') u') (initTableau t))
        rwa [snocTableau_initTableau] at this
      have hmid : SwapConn s' t' := by
        let idx : Fin (n + 2 - 1) := ⟨n, by omega⟩
        refine SwapConn.step idx ?_ ?_ (SwapConn.refl t')
        · funext j
          simp only [s', t', snocTableau, swapEntry, Function.comp_apply, u']
          by_cases hj1 : j.1 = n + 1
          · have hj : j = Fin.last (n + 1) := Fin.ext hj1
            rw [hj, Fin.snoc_last]
            have hsw : Equiv.swap (⟨idx.1, by omega⟩ : Fin (n + 2)) ⟨idx.1 + 1, by omega⟩
                (Fin.last (n + 1)) = (Fin.last n).castSucc := Equiv.swap_apply_right _ _
            rw [hsw, Fin.snoc_castSucc, Fin.snoc_last]
          · by_cases hj0 : j.1 = n
            · have hj : j = (Fin.last n).castSucc := Fin.ext hj0
              rw [hj, Fin.snoc_castSucc, Fin.snoc_last]
              have hsw : Equiv.swap (⟨idx.1, by omega⟩ : Fin (n + 2)) ⟨idx.1 + 1, by omega⟩
                  (Fin.last n).castSucc = Fin.last (n + 1) := Equiv.swap_apply_left _ _
              rw [hsw, Fin.snoc_last]
            · have hlt : j.1 < n := by omega
              have hsw : Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) ⟨n + 1, by omega⟩ j = j :=
                Equiv.swap_apply_of_ne_of_ne (fun hc => hj0 (congrArg Fin.val hc))
                  (fun hc => hj1 (congrArg Fin.val hc))
              have hj : j = ((⟨j.1, hlt⟩ : Fin n).castSucc).castSucc := Fin.ext rfl
              rw [hsw, hj, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.snoc_castSucc]
        · intro hc
          have := congrFun hc (Fin.last (n + 1))
          simp only [s', t', snocTableau, Fin.snoc_last] at this
          exact hab this
      exact hs1.trans (hmid.trans ht1)

/-- Corner-counting lemma comparing `|Rem^{(k, r)}(μ)|` and `|Add^{(k, r)}(μ)|`. -/
lemma krCorner_count {k r : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r) {μ : Fin k → ℕ}
    (hμ : IsKRAdmissibleShape k r μ) :
    letI : DecidablePred (isKRRem (k := k) (r := r) μ) := Classical.decPred _
    letI : DecidablePred (isKRAdd (k := k) (r := r) μ) := Classical.decPred _
    let remSet := (Finset.univ : Finset (Fin k)).filter (isKRRem (k := k) (r := r) μ)
    let addSet := (Finset.univ : Finset (Fin k)).filter (isKRAdd (k := k) (r := r) μ)
    let f0 : Fin k := ⟨0, by omega⟩
    let fk : Fin k := ⟨k - 1, by omega⟩
    (μ fk = 0 ∧ μ f0 - μ fk < r - k → remSet.card + 1 = addSet.card) ∧
    (1 ≤ μ fk ∨ μ f0 - μ fk = r - k → remSet.card = addSet.card) := by
  classical
  intro remSet addSet f0 fk
  -- Strict drop set `drops = {j : Fin (k - 1) | μ j.succ < μ j.castSucc}`:
  let drops : Finset (Fin (k - 1)) :=
    Finset.univ.filter fun j : Fin (k - 1) => μ ⟨j.1 + 1, by omega⟩ < μ ⟨j.1, by omega⟩
  have hanti := hμ.1
  have hw0 : μ f0 - μ fk ≤ r - k := hμ.2 f0 fk
  have h0k : f0 ≠ fk := fun hc => by have := congrArg Fin.val hc; dsimp [f0, fk] at this; omega
  -- Exact characterization of `isKRAdd μ a`:
  have hadd_iff : ∀ a : Fin k, isKRAdd (k := k) (r := r) μ a ↔
      (if h : a.1 = 0 then μ f0 - μ fk < r - k
       else μ a < μ ⟨a.1 - 1, by omega⟩) := fun a => by
    unfold isKRAdd
    rw [isKRAdmissibleShape_iff (by omega)]
    by_cases ha0 : a.1 = 0
    · have ha : a = f0 := Fin.ext ha0
      rw [ha]; rw [dif_pos (rfl : f0.1 = 0)]
      refine ⟨fun ⟨_, hw⟩ => ?_, fun hlt => ⟨fun x y hxy => ?_, ?_⟩⟩
      · have h1 : incShape μ f0 f0 = μ f0 + 1 := by simp [incShape]
        have h2 : incShape μ f0 fk = μ fk := by simp [incShape, h0k.symm]
        change incShape μ f0 f0 - incShape μ f0 fk ≤ r - k at hw; omega
      · simp only [incShape]; have := hanti hxy
        by_cases hy : y = f0
        · have hx : x = f0 := Fin.ext (by
            have hle : x.1 ≤ y.1 := hxy; rw [hy] at hle; change x.1 = 0; omega)
          simp [hx, hy]
        · split_ifs <;> omega
      · have e1 : incShape μ f0 f0 = μ f0 + 1 := by simp [incShape]
        have e2 : incShape μ f0 fk = μ fk := by simp [incShape, h0k.symm]
        show incShape μ f0 f0 - incShape μ f0 fk ≤ r - k; rw [e1, e2]; omega
    · simp only [ha0, ↓reduceDIte]
      have haf0 : f0 ≠ a := fun hc => ha0 (congrArg Fin.val hc.symm)
      refine ⟨fun ⟨ha, _⟩ => ?_, fun hlt => ⟨fun x y hxy => ?_, ?_⟩⟩
      · have := ha (show (⟨a.1 - 1, by omega⟩ : Fin k) ≤ a from Fin.le_def.mpr (by dsimp; omega))
        have hne : (⟨a.1 - 1, by omega⟩ : Fin k) ≠ a := fun hc => by
          have := congrArg Fin.val hc; dsimp at this; omega
        change μ a + (if a = a then 1 else 0) ≤
          μ ⟨a.1 - 1, by omega⟩ + (if (⟨a.1 - 1, by omega⟩ : Fin k) = a then 1 else 0) at this
        rw [if_pos rfl, if_neg hne] at this; omega
      · simp only [incShape]
        by_cases hy : y = a
        · rw [hy, if_pos rfl]
          by_cases hx : x = a
          · rw [hx, if_pos rfl]
          · rw [if_neg hx]
            have hxp : x ≤ ⟨a.1 - 1, by omega⟩ := Fin.le_def.mpr (by
              have : x.1 < a.1 := lt_of_le_of_ne (hy ▸ hxy) (Fin.val_ne_of_ne hx); dsimp; omega)
            have := hanti hxp; omega
        · have := hanti hxy; split_ifs <;> omega
      · change incShape μ a f0 - incShape μ a fk ≤ r - k
        simp only [incShape, if_neg haf0]; split_ifs <;> omega
  -- Exact characterization of `isKRRem μ a`:
  have hrem_iff : ∀ a : Fin k, isKRRem (k := k) (r := r) μ a ↔
      (if h : a.1 + 1 < k then μ ⟨a.1 + 1, h⟩ < μ a
       else 1 ≤ μ fk ∧ μ f0 - μ fk < r - k) := fun a => by
    unfold isKRRem
    rw [isKRAdmissibleShape_iff (by omega)]
    by_cases hak : a.1 + 1 < k
    · simp only [hak, ↓reduceDIte]
      have hafk : fk ≠ a := fun hc => by have := congrArg Fin.val hc; dsimp [fk] at this; omega
      refine ⟨fun ⟨_, ha, _⟩ => ?_, fun hlt => ⟨by omega, fun x y hxy => ?_, ?_⟩⟩
      · have := ha (show a ≤ ⟨a.1 + 1, hak⟩ from Fin.le_def.mpr (by dsimp; omega))
        have hne : (⟨a.1 + 1, hak⟩ : Fin k) ≠ a := fun hc => by
          have := congrArg Fin.val hc; dsimp at this; omega
        change μ ⟨a.1 + 1, hak⟩ - (if (⟨a.1 + 1, hak⟩ : Fin k) = a then 1 else 0) ≤
          μ a - (if a = a then 1 else 0) at this
        rw [if_pos rfl, if_neg hne] at this; omega
      · simp only [decShape]
        by_cases hx : x = a
        · rw [hx, if_pos rfl]
          by_cases hy : y = a
          · rw [hy, if_pos rfl]
          · rw [if_neg hy]
            have hys : (⟨a.1 + 1, hak⟩ : Fin k) ≤ y := Fin.le_def.mpr (by
              have : a.1 < y.1 := lt_of_le_of_ne (hx ▸ hxy) (Fin.val_ne_of_ne (Ne.symm hy))
              dsimp; omega)
            have := hanti hys; omega
        · have := hanti hxy; split_ifs <;> omega
      · change decShape μ a f0 - decShape μ a fk ≤ r - k
        simp only [decShape, if_neg hafk]; split_ifs <;> omega
    · have ha : a = fk := Fin.ext (by dsimp [fk]; omega)
      rw [ha]; simp only [show ¬(fk.1 + 1 < k) by dsimp [fk]; omega, ↓reduceDIte]
      refine ⟨fun ⟨hp, _, hw⟩ => ⟨hp, ?_⟩, fun ⟨hp, hlt⟩ => ⟨hp, fun x y hxy => ?_, ?_⟩⟩
      · change decShape μ fk f0 - decShape μ fk fk ≤ r - k at hw
        simp only [decShape, if_neg h0k, ↓reduceIte] at hw; omega
      · simp only [decShape]; have := hanti hxy
        by_cases hx : x = fk
        · have hy : y = fk := Fin.ext (by
            have hle : x.1 ≤ y.1 := hxy; rw [hx] at hle; dsimp [fk] at hle ⊢; omega)
          simp [hx, hy]
        · split_ifs <;> omega
      · change decShape μ fk f0 - decShape μ fk fk ≤ r - k
        simp only [decShape, if_neg h0k, ↓reduceIte]; omega
  -- Count `addSet.erase f0 = drops.card` and `remSet.erase fk = drops.card`:
  have hadd_erase : (addSet.erase f0).card = drops.card :=
    Finset.card_bij (fun a ha => ⟨a.1 - 1, by
        have hne : a ≠ f0 := (Finset.mem_erase.mp ha).1
        have : a.1 ≠ 0 := fun hc => hne (Fin.ext hc); omega⟩)
      (fun a ha => by
        rcases Finset.mem_erase.mp ha with ⟨hne, hmem⟩
        have ha0 : a.1 ≠ 0 := fun hc => hne (Fin.ext hc)
        have hm := (hadd_iff a).mp (Finset.mem_filter.mp hmem).2
        simp only [ha0, ↓reduceDIte] at hm
        simp only [drops, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨a.1 - 1 + 1, by omega⟩ : Fin k) = a := Fin.ext (by dsimp; omega)
        rwa [this])
      (fun a1 ha1 a2 ha2 h => by
        have h1 : a1.1 ≠ 0 := fun hc => (Finset.mem_erase.mp ha1).1 (Fin.ext hc)
        have h2 : a2.1 ≠ 0 := fun hc => (Finset.mem_erase.mp ha2).1 (Fin.ext hc)
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun j hj => ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun hc => by have := congrArg Fin.val hc; dsimp [f0] at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hadd_iff ⟨j.1 + 1, by omega⟩).mpr (by
              simp only [Nat.add_one_ne_zero, ↓reduceDIte]
              exact (Finset.mem_filter.mp hj).2)⟩⟩,
        Fin.ext (by dsimp)⟩)
  have hrem_erase : (remSet.erase fk).card = drops.card :=
    Finset.card_bij (fun a ha => ⟨a.1, by
        have hne : a ≠ fk := (Finset.mem_erase.mp ha).1
        have : a.1 ≠ k - 1 := fun hc => hne (Fin.ext hc); omega⟩)
      (fun a ha => by
        rcases Finset.mem_erase.mp ha with ⟨hne, hmem⟩
        have hak : a.1 + 1 < k := by
          have : a.1 ≠ k - 1 := fun hc => hne (Fin.ext hc); omega
        have hm := (hrem_iff a).mp (Finset.mem_filter.mp hmem).2
        simp only [hak, ↓reduceDIte] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      (fun a1 _ a2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun j hj => ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun hc => by have := congrArg Fin.val hc; dsimp [fk] at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hrem_iff ⟨j.1, by omega⟩).mpr (by
              have hlt : j.1 + 1 < k := by omega
              simp only [hlt, ↓reduceDIte]
              exact (Finset.mem_filter.mp hj).2)⟩⟩,
        Fin.ext rfl⟩)
  have hadd_card : addSet.card = drops.card + if μ f0 - μ fk < r - k then 1 else 0 := by
    by_cases hlt : μ f0 - μ fk < r - k
    · have hmem : f0 ∈ addSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hadd_iff f0).mpr (by simp [f0, hlt])⟩
      rw [if_pos hlt, ← hadd_erase, Finset.card_erase_add_one hmem]
    · have hnot : f0 ∉ addSet := fun hm =>
        hlt (by have := (hadd_iff f0).mp (Finset.mem_filter.mp hm).2; simpa [f0] using this)
      rw [if_neg hlt, add_zero, ← hadd_erase, Finset.erase_eq_of_notMem hnot]
  have hrem_card : remSet.card =
      drops.card + if 1 ≤ μ fk ∧ μ f0 - μ fk < r - k then 1 else 0 := by
    by_cases hc : 1 ≤ μ fk ∧ μ f0 - μ fk < r - k
    · have hfk_not : ¬(fk.1 + 1 < k) := by dsimp [fk]; omega
      have hmem : fk ∈ remSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hrem_iff fk).mpr (by rw [dif_neg hfk_not]; exact hc)⟩
      rw [if_pos hc, ← hrem_erase, Finset.card_erase_add_one hmem]
    · have hfk_not : ¬(fk.1 + 1 < k) := by dsimp [fk]; omega
      have hnot : fk ∉ remSet := fun hm => hc (by
        have h1 := (hrem_iff fk).mp (Finset.mem_filter.mp hm).2
        rwa [dif_neg hfk_not] at h1)
      rw [if_neg hc, add_zero, ← hrem_erase, Finset.erase_eq_of_notMem hnot]
  rw [hadd_card, hrem_card]
  constructor
  · rintro ⟨h1, h2⟩
    have hnc : ¬(1 ≤ μ fk ∧ μ f0 - μ fk < r - k) := by omega
    rw [if_pos h2, if_neg hnc]
  · intro hor
    rcases hor with h1 | h2
    · by_cases hlt : μ f0 - μ fk < r - k
      · rw [if_pos hlt, if_pos ⟨h1, hlt⟩]
      · rw [if_neg hlt, if_neg (fun hc => hlt hc.2)]
    · have hlt : ¬(μ f0 - μ fk < r - k) := by omega
      rw [if_neg hlt, if_neg (fun hc => hlt hc.2)]

/-- Off-diagonal join lemma: if `μ ≠ μ'` in `Λ_n^{(k, r)}` share a predecessor `ν = decShape μ a =
decShape μ' b`, then `(a, b)` is unique and `incShape μ b = incShape μ' a ∈ Λ_{n+1}^{(k, r)}`. -/
lemma krJoin_admissible {k r : ℕ} (hk : 2 ≤ k) {μ μ' : Fin k → ℕ}
    (hμ : IsKRAdmissibleShape k r μ) (hμ' : IsKRAdmissibleShape k r μ')
    {a b : Fin k} (hab : a ≠ b) (h1a : 1 ≤ μ a) (h1b : 1 ≤ μ' b)
    (hdec : decShape μ a = decShape μ' b) :
    incShape μ b = incShape μ' a ∧ IsKRAdmissibleShape k r (incShape μ b) := by
  have heq : incShape μ b = incShape μ' a := by
    funext i
    have hi := congrFun hdec i
    simp only [incShape, decShape] at hi ⊢
    by_cases hia : i = a <;> by_cases hib : i = b
    · exact absurd (hia.symm.trans hib) hab
    · rw [if_neg hib, if_pos hia]; rw [if_pos hia, if_neg hib] at hi; subst i; omega
    · rw [if_pos hib, if_neg hia]; rw [if_neg hia, if_pos hib] at hi; subst i; omega
    · rw [if_neg hib, if_neg hia]; rw [if_neg hia, if_neg hib] at hi; omega
  refine ⟨heq, (isKRAdmissibleShape_iff (by omega) _).mpr ⟨fun x y hxy => ?_, ?_⟩⟩
  · by_cases hyb : y = b
    · rw [heq]; simp only [incShape]
      by_cases hya : y = a
      · exact absurd (hya.symm.trans hyb) hab
      · have hle : μ' y ≤ μ' x := hμ'.1 hxy; rw [if_neg hya]; split_ifs <;> omega
    · change (μ y + if y = b then 1 else 0) ≤ (μ x + if x = b then 1 else 0)
      rw [if_neg hyb]; have hle : μ y ≤ μ x := hμ.1 hxy
      split_ifs <;> linarith
  · let f0 : Fin k := ⟨0, by omega⟩
    let fk : Fin k := ⟨k - 1, by omega⟩
    change incShape μ b f0 - incShape μ b fk ≤ r - k
    by_cases h0b : f0 = b
    · rw [heq]; dsimp only [incShape]
      rw [if_neg (show f0 ≠ a from fun hc => hab (hc.symm.trans h0b))]
      have := hμ'.2 f0 fk; split_ifs <;> omega
    · dsimp only [incShape]; rw [if_neg h0b]; have := hμ.2 f0 fk; split_ifs <;> omega

/-! ## Section 3: Wenzl's `(k, r)`-representations, Jucys-Murphy spectrum, and surjectivity -/

noncomputable def tBasis {k r n : ℕ} {lam : KRDiagram k r n} (t : KRTableau lam) :
    KRModule lam :=
  letI : DecidableEq (KRTableau lam) := Classical.decEq _
  Pi.single t 1

lemma tBasis_apply {k r n : ℕ} {lam : KRDiagram k r n} [DecidableEq (KRTableau lam)]
    (t u : KRTableau lam) : tBasis t u = if u = t then (1 : ℂ) else 0 := by
  by_cases h : u = t
  · subst u
    rw [if_pos rfl]
    exact @Pi.single_eq_same (KRTableau lam) (fun _ => ℂ) _ (Classical.decEq _) t 1
  · rw [if_neg h]
    exact @Pi.single_eq_of_ne (KRTableau lam) (fun _ => ℂ) _ (Classical.decEq _) t u h 1

lemma wenzlGenOp_tBasis (q : ℂ) {k r n : ℕ} {lam : KRDiagram k r n}
    (i : Fin (n - 1)) (t : KRTableau lam) :
    wenzlGenOp q lam i (tBasis t) = wenzlBasisAction q lam i t := by
  classical
  funext u
  change ∑ s : KRTableau lam,
    (Pi.single (M := fun _ : KRTableau lam => ℂ) t 1 s) * wenzlBasisAction q lam i s u = _
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst; rw [Pi.single_eq_of_ne hst, zero_mul]
  · intro h; exact absurd (Finset.mem_univ t) h

lemma krModule_end_ext {k r n : ℕ} {lam : KRDiagram k r n}
    {F G : Module.End ℂ (KRModule lam)}
    (h : ∀ t : KRTableau lam, F (tBasis t) = G (tBasis t)) : F = G := by
  classical
  apply LinearMap.ext; intro v
  have hv : v = ∑ t : KRTableau lam, v t • tBasis t := by
    funext u; simp [tBasis, Pi.single_apply]
  rw [hv, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul, map_smul, h t]

lemma wenzlGenOp_cases {q : ℂ} {r k n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) {lam : KRDiagram k r n}
    (i : Fin (n - 1)) (t : KRTableau lam) :
    let d : ℤ := boxContent t.1 ⟨i.1 + 1, by omega⟩ - boxContent t.1 ⟨i.1, by omega⟩
    (t.1 ⟨i.1, by omega⟩ = t.1 ⟨i.1 + 1, by omega⟩ →
      wenzlGenOp q lam i (tBasis t) = q • tBasis t) ∧
    (t.1 ⟨i.1, by omega⟩ ≠ t.1 ⟨i.1 + 1, by omega⟩ →
      (∀ u : KRTableau lam, u.1 = swapEntry t.1 i →
        wenzlGenOp q lam i (tBasis t) =
          axialCoeff q d • tBasis t + (1 + axialCoeff q d) • tBasis u) ∧
      (¬IsKRTableau lam (swapEntry t.1 i) →
        wenzlGenOp q lam i (tBasis t) = -tBasis t)) := by
  classical
  intro d
  have hprops := axialDist_properties hk hr t i
  have hq0 := primRoot_ne_zero hq (by omega)
  have hq1 : q ≠ 1 := hq.ne_one (by omega)
  refine ⟨fun heq => ?_, fun hne => ⟨fun u hu => ?_, fun hnot => ?_⟩⟩
  · rw [wenzlGenOp_tBasis]
    have hsw : swapEntry t.1 i = t.1 := (swapEntry_eq_self_iff t.1 i).mpr heq
    have hd1 : d = 1 := hprops.2.1 heq
    have ha : axialCoeff q d = q := by rw [hd1]; exact axialCoeff_one hq0 hq1
    funext v
    change (if v = t then axialCoeff q d else 0) +
      (if v.1 = swapEntry t.1 i ∧ swapEntry t.1 i ≠ t.1 then 1 + axialCoeff q d else 0) =
      q * (Pi.single (M := fun _ : KRTableau lam => ℂ) t 1 v)
    simp [hsw, ha, Pi.single_apply]
  · rw [wenzlGenOp_tBasis]
    have hsw_ne : swapEntry t.1 i ≠ t.1 := fun hc => hne ((swapEntry_eq_self_iff t.1 i).mp hc)
    funext v
    change (if v = t then axialCoeff q d else 0) +
      (if v.1 = swapEntry t.1 i ∧ swapEntry t.1 i ≠ t.1 then 1 + axialCoeff q d else 0) =
      axialCoeff q d * Pi.single (M := fun _ : KRTableau lam => ℂ) t 1 v +
        (1 + axialCoeff q d) * Pi.single (M := fun _ : KRTableau lam => ℂ) u 1 v
    have hvu : (v.1 = swapEntry t.1 i) ↔ v = u :=
      ⟨fun h => Subtype.ext (h.trans hu.symm), fun h => h ▸ hu⟩
    simp [hsw_ne, hvu, Pi.single_apply]
  · rw [wenzlGenOp_tBasis]
    have ha : axialCoeff q d = -1 := by
      rcases hprops.2.2.2 hne hnot with hm1 | hrm1
      · dsimp only [d]; rw [hm1]; exact axialCoeff_neg_one hq1
      · dsimp only [d]; rw [hrm1]; exact axialCoeff_r_sub_one hq (by omega)
    funext v
    have hno : ¬(v.1 = swapEntry t.1 i ∧ swapEntry t.1 i ≠ t.1) := fun hc => hnot (hc.1 ▸ v.2)
    simp only [wenzlBasisAction, tBasis, Pi.neg_apply, Pi.single_apply]
    rw [if_neg hno, add_zero, ha]
    by_cases hv : v = t <;> simp [hv]

lemma wenzlGenOp_quad {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (lam : KRDiagram k r n) (i : Fin (n - 1)) :
    (wenzlGenOp q lam i - algebraMap ℂ (Module.End ℂ (KRModule lam)) q) *
      (wenzlGenOp q lam i + 1) = 0 := by
  apply krModule_end_ext; intro t
  have hsq : wenzlGenOp q lam i (wenzlGenOp q lam i (tBasis t)) =
      (q - 1) • wenzlGenOp q lam i (tBasis t) + q • tBasis t := by
    have hc := wenzlGenOp_cases hk hr hq i t
    by_cases heq : t.1 ⟨i.1, by omega⟩ = t.1 ⟨i.1 + 1, by omega⟩
    · rw [hc.1 heq, map_smul, hc.1 heq, smul_smul, smul_smul, ← add_smul]; congr 1; ring
    · by_cases hsw : IsKRTableau lam (swapEntry t.1 i)
      · let u : KRTableau lam := ⟨swapEntry t.1 i, hsw⟩
        have htu := (hc.2 heq).1 u rfl
        have hne_u : u.1 ⟨i.1, by omega⟩ ≠ u.1 ⟨i.1 + 1, by omega⟩ := by
          intro hc; apply heq
          exact (swapEntry_apply_right t.1 i).symm.trans
            (hc.symm.trans (swapEntry_apply_left t.1 i))
        have hut := ((wenzlGenOp_cases hk hr hq i u).2 hne_u).1 t (swapEntry_self t.1 i).symm
        have hsc := swapEntry_contents t.1 i heq
        set d := boxContent t.1 ⟨i.1 + 1, by omega⟩ - boxContent t.1 ⟨i.1, by omega⟩
        have hdu : boxContent u.1 ⟨i.1 + 1, by omega⟩ - boxContent u.1 ⟨i.1, by omega⟩ = -d := by
          dsimp [u, d]; rw [hsc.1, hsc.2]; ring
        rw [hdu] at hut
        have hprops := (axialDist_properties hk hr t i).1
        have hqd : q ^ d ≠ 1 :=
          primRoot_zpow_ne_one hq ⟨hprops.1, lt_of_le_of_lt hprops.2 (by omega)⟩
        have hq0 := primRoot_ne_zero hq (by omega)
        have hsum := axialCoeff_add_neg hq0 hqd
        have hprod := axialCoeff_off_prod hq0 hqd
        rw [htu, map_add, map_smul, map_smul, htu, hut]
        simp only [smul_add, smul_smul]
        have c1 : axialCoeff q d * axialCoeff q d +
            (1 + axialCoeff q d) * (1 + axialCoeff q (-d)) =
            (q - 1) * axialCoeff q d + q := by
          linear_combination hprod + axialCoeff q d * hsum
        have c2 : axialCoeff q d * (1 + axialCoeff q d) +
            (1 + axialCoeff q d) * axialCoeff q (-d) =
            (q - 1) * (1 + axialCoeff q d) := by
          linear_combination (1 + axialCoeff q d) * hsum
        ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination c1 * tBasis t v + c2 * tBasis u v
      · have htn : wenzlGenOp q lam i (tBasis t) = -tBasis t := (hc.2 heq).2 hsw
        rw [htn, map_neg, htn, neg_neg]
        ext v; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  have hL : ((wenzlGenOp q lam i - algebraMap ℂ _ q) * (wenzlGenOp q lam i + 1)) (tBasis t) =
      wenzlGenOp q lam i (wenzlGenOp q lam i (tBasis t)) + wenzlGenOp q lam i (tBasis t) -
        q • wenzlGenOp q lam i (tBasis t) - q • tBasis t := by
    ext v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.one_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      map_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hL, hsq]
  ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, LinearMap.zero_apply,
    Pi.zero_apply, smul_eq_mul]; ring

lemma wenzlGenOp_comm {q : ℂ} {k r n : ℕ} (lam : KRDiagram k r n)
    {i j : Fin (n - 1)} (hij : i.1 + 2 ≤ j.1) :
    wenzlGenOp q lam i * wenzlGenOp q lam j = wenzlGenOp q lam j * wenzlGenOp q lam i := by
  classical
  apply krModule_end_ext; intro t
  have hbc_i : ∀ (row : Fin n → Fin k),
      boxContent (swapEntry row j) ⟨i.1, by omega⟩ = boxContent row ⟨i.1, by omega⟩ ∧
      boxContent (swapEntry row j) ⟨i.1 + 1, by omega⟩ = boxContent row ⟨i.1 + 1, by omega⟩ := by
    intro row
    have h0 : swapEntry row j ⟨i.1, by omega⟩ = row ⟨i.1, by omega⟩ := by
      simp only [swapEntry, Function.comp_apply]
      exact congrArg row (Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    have h1 : swapEntry row j ⟨i.1 + 1, by omega⟩ = row ⟨i.1 + 1, by omega⟩ := by
      simp only [swapEntry, Function.comp_apply]
      exact congrArg row (Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    have hj0 : i.1 ≠ j.1 + 1 := by omega
    have hj1 : i.1 + 1 ≠ j.1 + 1 := by omega
    exact ⟨by simp only [boxContent, prefixShape_swapEntry_ne row j hj0, h0],
      by simp only [boxContent, prefixShape_swapEntry_ne row j hj1, h1]⟩
  have hbc_j : ∀ (row : Fin n → Fin k),
      boxContent (swapEntry row i) ⟨j.1, by omega⟩ = boxContent row ⟨j.1, by omega⟩ ∧
      boxContent (swapEntry row i) ⟨j.1 + 1, by omega⟩ = boxContent row ⟨j.1 + 1, by omega⟩ := by
    intro row
    have h0 : swapEntry row i ⟨j.1, by omega⟩ = row ⟨j.1, by omega⟩ := by
      simp only [swapEntry, Function.comp_apply]
      exact congrArg row (Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    have h1 : swapEntry row i ⟨j.1 + 1, by omega⟩ = row ⟨j.1 + 1, by omega⟩ := by
      simp only [swapEntry, Function.comp_apply]
      exact congrArg row (Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
    have hi0 : j.1 ≠ i.1 + 1 := by omega
    have hi1 : j.1 + 1 ≠ i.1 + 1 := by omega
    exact ⟨by simp only [boxContent, prefixShape_swapEntry_ne row i hi0, h0],
      by simp only [boxContent, prefixShape_swapEntry_ne row i hi1, h1]⟩
  have hsw_comm : swapEntry (swapEntry t.1 i) j = swapEntry (swapEntry t.1 j) i := by
    funext s
    by_cases h1 : s.1 = i.1
    · have hs : s = ⟨i.1, by omega⟩ := Fin.ext h1
      rw [swapEntry_apply_of_ne _ j s (by omega) (by omega), hs, swapEntry_apply_left,
        swapEntry_apply_left, swapEntry_apply_of_ne _ j _ (by dsimp; omega) (by dsimp; omega)]
    · by_cases h2 : s.1 = i.1 + 1
      · have hs : s = ⟨i.1 + 1, by omega⟩ := Fin.ext h2
        rw [swapEntry_apply_of_ne _ j s (by omega) (by omega), hs, swapEntry_apply_right,
          swapEntry_apply_right, swapEntry_apply_of_ne _ j _ (by dsimp; omega) (by dsimp; omega)]
      · by_cases h3 : s.1 = j.1
        · have hs : s = ⟨j.1, by omega⟩ := Fin.ext h3
          rw [hs, swapEntry_apply_left,
            swapEntry_apply_of_ne _ i _ (by dsimp; omega) (by dsimp; omega),
            swapEntry_apply_of_ne _ i _ (by dsimp; omega) (by dsimp; omega), swapEntry_apply_left]
        · by_cases h4 : s.1 = j.1 + 1
          · have hs : s = ⟨j.1 + 1, by omega⟩ := Fin.ext h4
            rw [hs, swapEntry_apply_right,
              swapEntry_apply_of_ne _ i _ (by dsimp; omega) (by dsimp; omega),
              swapEntry_apply_of_ne _ i _ (by dsimp; omega) (by dsimp; omega),
              swapEntry_apply_right]
          · rw [swapEntry_apply_of_ne _ j s h3 h4, swapEntry_apply_of_ne _ i s h1 h2,
              swapEntry_apply_of_ne _ i s h1 h2, swapEntry_apply_of_ne _ j s h3 h4]
  have hiff_ij : ∀ hi : IsKRTableau lam (swapEntry t.1 i),
      IsKRTableau lam (swapEntry (swapEntry t.1 i) j) ↔
        IsKRTableau lam (swapEntry t.1 j) := fun hi => by
    have h1 := isKRTableau_swapEntry_iff (⟨swapEntry t.1 i, hi⟩ : KRTableau lam) j
    have h2 := isKRTableau_swapEntry_iff t j
    have h3 : incShape (prefixShape (swapEntry t.1 i) j.1)
        (swapEntry t.1 i ⟨j.1 + 1, by omega⟩) =
        incShape (prefixShape t.1 j.1) (t.1 ⟨j.1 + 1, by omega⟩) := by
      rw [prefixShape_swapEntry_ne t.1 i (by omega),
        swapEntry_apply_of_ne t.1 i ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact h1.trans ((iff_of_eq (congrArg (IsKRAdmissibleShape k r) h3)).trans h2.symm)
  have hiff_ji : ∀ hj : IsKRTableau lam (swapEntry t.1 j),
      IsKRTableau lam (swapEntry (swapEntry t.1 j) i) ↔
        IsKRTableau lam (swapEntry t.1 i) := fun hj => by
    have h1 := isKRTableau_swapEntry_iff (⟨swapEntry t.1 j, hj⟩ : KRTableau lam) i
    have h2 := isKRTableau_swapEntry_iff t i
    have h3 : incShape (prefixShape (swapEntry t.1 j) i.1)
        (swapEntry t.1 j ⟨i.1 + 1, by omega⟩) =
        incShape (prefixShape t.1 i.1) (t.1 ⟨i.1 + 1, by omega⟩) := by
      rw [prefixShape_swapEntry_ne t.1 j (by omega),
        swapEntry_apply_of_ne t.1 j ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact h1.trans ((iff_of_eq (congrArg (IsKRAdmissibleShape k r) h3)).trans h2.symm)
  have hne_ij : swapEntry (swapEntry t.1 i) j ≠ swapEntry t.1 i ↔ swapEntry t.1 j ≠ t.1 := by
    simp only [ne_eq, swapEntry_eq_self_iff]
    rw [swapEntry_apply_of_ne t.1 i ⟨j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      swapEntry_apply_of_ne t.1 i ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  have hne_ji : swapEntry (swapEntry t.1 j) i ≠ swapEntry t.1 j ↔ swapEntry t.1 i ≠ t.1 := by
    simp only [ne_eq, swapEntry_eq_self_iff]
    rw [swapEntry_apply_of_ne t.1 j ⟨i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      swapEntry_apply_of_ne t.1 j ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  let ai : ℂ := axialCoeff q (boxContent t.1 ⟨i.1 + 1, by omega⟩ - boxContent t.1 ⟨i.1, by omega⟩)
  let aj : ℂ := axialCoeff q (boxContent t.1 ⟨j.1 + 1, by omega⟩ - boxContent t.1 ⟨j.1, by omega⟩)
  have hstep : ∀ (a : Fin (n - 1)) (ca : ℂ),
      ca = axialCoeff q (boxContent t.1 ⟨a.1 + 1, by omega⟩ - boxContent t.1 ⟨a.1, by omega⟩) →
      wenzlGenOp q lam a (tBasis t) =
        ca • tBasis t +
          (if h : IsKRTableau lam (swapEntry t.1 a) ∧ swapEntry t.1 a ≠ t.1 then
            (1 + ca) • tBasis ⟨swapEntry t.1 a, h.1⟩
           else 0) := by
    intro a ca hca
    rw [wenzlGenOp_tBasis]; funext v
    change (if v = t then _ else 0) +
      (if v.1 = swapEntry t.1 a ∧ swapEntry t.1 a ≠ t.1 then 1 + _ else 0) = _
    rw [← hca]
    by_cases h3 : IsKRTableau lam (swapEntry t.1 a) ∧ swapEntry t.1 a ≠ t.1
    · rw [dif_pos h3]
      have hiff : (v.1 = swapEntry t.1 a ∧ swapEntry t.1 a ≠ t.1) ↔
          v = ⟨swapEntry t.1 a, h3.1⟩ :=
        ⟨fun hh => Subtype.ext hh.1, fun hh => ⟨congrArg Subtype.val hh, h3.2⟩⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hiff]
      rw [tBasis_apply t v, tBasis_apply (⟨swapEntry t.1 a, h3.1⟩ : KRTableau lam) v]
      by_cases hvt : v = t <;> by_cases hvs : v = (⟨swapEntry t.1 a, h3.1⟩ : KRTableau lam)
      · exact absurd (congrArg Subtype.val (hvs.symm.trans hvt)) h3.2
      · simp only [if_pos hvt, if_neg hvs]; ring
      · simp only [if_neg hvt, if_pos hvs]; ring
      · simp only [if_neg hvt, if_neg hvs]; ring
    · rw [dif_neg h3]
      have h2 : ¬(v.1 = swapEntry t.1 a ∧ swapEntry t.1 a ≠ t.1) :=
        fun hh => h3 ⟨hh.1 ▸ v.2, hh.2⟩
      simp only [h2, ↓reduceIte, add_zero, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
        smul_eq_mul, tBasis, Pi.single_apply]
      split_ifs <;> ring
  have hprod : ∀ (a b : Fin (n - 1)) (ca cb : ℂ),
      ca = axialCoeff q (boxContent t.1 ⟨a.1 + 1, by omega⟩ - boxContent t.1 ⟨a.1, by omega⟩) →
      cb = axialCoeff q (boxContent t.1 ⟨b.1 + 1, by omega⟩ - boxContent t.1 ⟨b.1, by omega⟩) →
      boxContent (swapEntry t.1 a) ⟨b.1 + 1, by omega⟩ -
        boxContent (swapEntry t.1 a) ⟨b.1, by omega⟩ =
        boxContent t.1 ⟨b.1 + 1, by omega⟩ - boxContent t.1 ⟨b.1, by omega⟩ →
      (swapEntry (swapEntry t.1 a) b ≠ swapEntry t.1 a ↔ swapEntry t.1 b ≠ t.1) →
      (∀ ha : IsKRTableau lam (swapEntry t.1 a),
        IsKRTableau lam (swapEntry (swapEntry t.1 a) b) ↔ IsKRTableau lam (swapEntry t.1 b)) →
      ∀ v : KRTableau lam,
        wenzlGenOp q lam b (wenzlGenOp q lam a (tBasis t)) v =
          (if v = t then ca * cb else 0) +
          (if v.1 = swapEntry t.1 a ∧ swapEntry t.1 a ≠ t.1 then (1 + ca) * cb else 0) +
          (if v.1 = swapEntry t.1 b ∧ swapEntry t.1 b ≠ t.1 then ca * (1 + cb) else 0) +
          (if IsKRTableau lam (swapEntry t.1 a) ∧ IsKRTableau lam (swapEntry t.1 b) ∧
              v.1 = swapEntry (swapEntry t.1 a) b ∧
              swapEntry t.1 a ≠ t.1 ∧ swapEntry t.1 b ≠ t.1 then
            (1 + ca) * (1 + cb) else 0) := by
    intro a b ca cb hca hcb hbc hne' hadm v
    rw [hstep a ca hca, map_add, map_smul, wenzlGenOp_tBasis]
    by_cases h : IsKRTableau lam (swapEntry t.1 a) ∧ swapEntry t.1 a ≠ t.1
    · rw [dif_pos h, map_smul, wenzlGenOp_tBasis (q := q) (lam := lam) b ⟨swapEntry t.1 a, h.1⟩]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wenzlBasisAction]
      rw [hbc, ← hcb]
      have hne_eq : (v.1 = swapEntry (swapEntry t.1 a) b ∧
          swapEntry (swapEntry t.1 a) b ≠ swapEntry t.1 a) ↔
          (IsKRTableau lam (swapEntry t.1 a) ∧ IsKRTableau lam (swapEntry t.1 b) ∧
            v.1 = swapEntry (swapEntry t.1 a) b ∧
            swapEntry t.1 a ≠ t.1 ∧ swapEntry t.1 b ≠ t.1) := by
        refine ⟨fun ⟨hv, hn⟩ => ⟨h.1, (hadm h.1).mp (hv ▸ v.2), hv, h.2, hne'.mp hn⟩,
          fun ⟨_, _, hv, _, hn⟩ => ⟨hv, hne'.mpr hn⟩⟩
      have hva : (v = ⟨swapEntry t.1 a, h.1⟩) ↔
          (v.1 = swapEntry t.1 a ∧ swapEntry t.1 a ≠ t.1) :=
        ⟨fun hv => ⟨congrArg Subtype.val hv, h.2⟩, fun ⟨hv, _⟩ => Subtype.ext hv⟩
      simp only [hne_eq, hva]
      split_ifs <;> ring
    · rw [dif_neg h, map_zero, add_zero]
      simp only [Pi.smul_apply, smul_eq_mul, wenzlBasisAction]
      rw [← hcb]
      have hno1 : ¬(v.1 = swapEntry t.1 a ∧ swapEntry t.1 a ≠ t.1) :=
        fun hh => h ⟨hh.1 ▸ v.2, hh.2⟩
      have hno2 : ¬(IsKRTableau lam (swapEntry t.1 a) ∧ IsKRTableau lam (swapEntry t.1 b) ∧
          v.1 = swapEntry (swapEntry t.1 a) b ∧
          swapEntry t.1 a ≠ t.1 ∧ swapEntry t.1 b ≠ t.1) :=
        fun hh => h ⟨hh.1, hh.2.2.2.1⟩
      rw [if_neg hno1, if_neg hno2]
      split_ifs <;> ring
  funext v
  simp only [Module.End.mul_apply]
  rw [hprod j i aj ai rfl rfl (by rw [(hbc_i t.1).1, (hbc_i t.1).2]) hne_ji hiff_ji v,
    hprod i j ai aj rfl rfl (by rw [(hbc_j t.1).1, (hbc_j t.1).2]) hne_ij hiff_ij v, hsw_comm]
  have hiff4 :
      (IsKRTableau lam (swapEntry t.1 j) ∧ IsKRTableau lam (swapEntry t.1 i) ∧
        v.1 = swapEntry (swapEntry t.1 j) i ∧ swapEntry t.1 j ≠ t.1 ∧ swapEntry t.1 i ≠ t.1) ↔
      (IsKRTableau lam (swapEntry t.1 i) ∧ IsKRTableau lam (swapEntry t.1 j) ∧
        v.1 = swapEntry (swapEntry t.1 j) i ∧ swapEntry t.1 i ≠ t.1 ∧ swapEntry t.1 j ≠ t.1) := by
    tauto
  have h4eq :
      (if IsKRTableau lam (swapEntry t.1 j) ∧ IsKRTableau lam (swapEntry t.1 i) ∧
          v.1 = swapEntry (swapEntry t.1 j) i ∧ swapEntry t.1 j ≠ t.1 ∧ swapEntry t.1 i ≠ t.1 then
        (1 + aj) * (1 + ai) else 0) =
      (if IsKRTableau lam (swapEntry t.1 i) ∧ IsKRTableau lam (swapEntry t.1 j) ∧
          v.1 = swapEntry (swapEntry t.1 j) i ∧ swapEntry t.1 i ≠ t.1 ∧ swapEntry t.1 j ≠ t.1 then
        (1 + ai) * (1 + aj) else 0) := by
    by_cases h4 : IsKRTableau lam (swapEntry t.1 j) ∧ IsKRTableau lam (swapEntry t.1 i) ∧
        v.1 = swapEntry (swapEntry t.1 j) i ∧ swapEntry t.1 j ≠ t.1 ∧ swapEntry t.1 i ≠ t.1
    · rw [if_pos h4, if_pos (hiff4.mp h4)]; ring
    · rw [if_neg h4, if_neg (fun hc => h4 (hiff4.mpr hc))]
  rw [h4eq]; ring

lemma wenzlGenOp_braid_distinct {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (lam : KRDiagram k r n)
    {i j : Fin (n - 1)} (hij : j.1 = i.1 + 1) (t : KRTableau lam)
    (hdist : t.1 ⟨i.1, by omega⟩ ≠ t.1 ⟨i.1 + 1, by omega⟩ ∧
      t.1 ⟨i.1 + 1, by omega⟩ ≠ t.1 ⟨i.1 + 2, by omega⟩ ∧
      t.1 ⟨i.1, by omega⟩ ≠ t.1 ⟨i.1 + 2, by omega⟩) :
    (wenzlGenOp q lam i * wenzlGenOp q lam j * wenzlGenOp q lam i) (tBasis t) =
      (wenzlGenOp q lam j * wenzlGenOp q lam i * wenzlGenOp q lam j) (tBasis t) := by
  classical
  have hq0 := primRoot_ne_zero hq (by omega)
  have hq1 : q ≠ 1 := hq.ne_one (by omega)
  -- Local 6-dim S_3 model: for any `c : Fin 3 → ℤ` with `q^(c a - c b) ≠ 1` for `a ≠ b`:
  have s3_braid : ∀ (c : Fin 3 → ℤ),
      (∀ a b : Fin 3, a ≠ b → q ^ (c b - c a) ≠ 1) →
      let M : Fin 2 → (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ) := fun s =>
        { toFun := fun f π =>
            let τ := Equiv.swap s.castSucc s.succ
            let d1 := c (π s.succ) - c (π s.castSucc)
            let d2 := c (π s.castSucc) - c (π s.succ)
            axialCoeff q d1 * f π + (1 + axialCoeff q d2) * f (π * τ)
          map_add' := fun f g => by ext π; dsimp; ring
          map_smul' := fun z f => by ext π; dsimp; ring }
      ∀ f : Equiv.Perm (Fin 3) → ℂ,
        M 0 (M 1 (M 0 f)) = M 1 (M 0 (M 1 f)) := by
    intro c hc M f
    have hbasis : ∀ π : Equiv.Perm (Fin 3),
        M 0 (M 1 (M 0 (Pi.single π 1))) = M 1 (M 0 (M 1 (Pi.single π 1))) := by
      intro π
      set d1 := c (π 1) - c (π 0)
      set d2 := c (π 2) - c (π 1)
      have hd12 : c (π 2) - c (π 0) = d1 + d2 := by dsimp [d1, d2]; ring
      have h1 : q ^ d1 ≠ 1 := hc _ _ (fun h => (by omega : (0 : Fin 3) ≠ 1) (π.injective h))
      have h2 : q ^ d2 ≠ 1 := hc _ _ (fun h => (by omega : (1 : Fin 3) ≠ 2) (π.injective h))
      have h3 : q ^ (d1 + d2) ≠ 1 := by
        rw [← hd12]; exact hc _ _ (fun h => (by omega : (0 : Fin 3) ≠ 2) (π.injective h))
      have hbg := axialCoeff_braid_gen hq0 h1 h2 h3
      have hbg' := axialCoeff_braid_gen hq0 h2 h1 (by rwa [add_comm])
      let s0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let s1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hMapp : ∀ (s : Fin 2) (σ : Equiv.Perm (Fin 3)),
          M s (Pi.single σ 1) =
            axialCoeff q (c (σ s.succ) - c (σ s.castSucc)) • Pi.single σ 1 +
              (1 + axialCoeff q (c (σ s.succ) - c (σ s.castSucc))) •
                Pi.single (σ * Equiv.swap s.castSucc s.succ) 1 := by
        intro s σ; ext ρ
        simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        have hiff : ρ * Equiv.swap s.castSucc s.succ = σ ↔
            ρ = σ * Equiv.swap s.castSucc s.succ :=
          ⟨fun h => by rw [← h, mul_assoc, Equiv.swap_mul_self, mul_one],
            fun h => by rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]⟩
        by_cases hρ : ρ = σ
        · rw [hρ]
          have hne : σ ≠ σ * Equiv.swap s.castSucc s.succ := fun h => by
            have h1 : (1 : Equiv.Perm (Fin 3)) = Equiv.swap s.castSucc s.succ :=
              mul_left_cancel (a := σ) (by simpa using h)
            have hc := Equiv.congr_fun h1 s.castSucc
            fin_cases s <;> simp at hc
          have hne' : σ * Equiv.swap s.castSucc s.succ ≠ σ := hne.symm
          simp [hne, hne']
        · by_cases hρ2 : ρ = σ * Equiv.swap s.castSucc s.succ
          · rw [hρ2]; simp [hρ2 ▸ hρ]
          · have hne' : ρ * Equiv.swap s.castSucc s.succ ≠ σ := fun h => hρ2 (hiff.mp h)
            simp [hρ, hρ2, hne']
      -- Evaluate both triple products on the six right-coset elements.
      simp only [hMapp, map_add, map_smul, smul_add, smul_smul, mul_assoc]
      have hs00 : s0 * s0 = 1 := Equiv.swap_mul_self 0 1
      have hs11 : s1 * s1 = 1 := Equiv.swap_mul_self 1 2
      have hcox : s1 * (s0 * s1) = s0 * (s1 * s0) := by
        ext a; fin_cases a <;> rfl
      have hsw0 : Equiv.swap (0 : Fin 2).castSucc (0 : Fin 2).succ = s0 := rfl
      have hsw1 : Equiv.swap (1 : Fin 2).castSucc (1 : Fin 2).succ = s1 := rfl
      rw [hsw0, hsw1]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
        show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
        show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
        hs00, hs11, mul_one, hcox, Equiv.Perm.coe_mul, Function.comp_apply]
      have s0_0 : s0 0 = 1 := rfl; have s0_1 : s0 1 = 0 := rfl; have s0_2 : s0 2 = 2 := rfl
      have s1_0 : s1 0 = 0 := rfl; have s1_1 : s1 1 = 2 := rfl; have s1_2 : s1 2 = 1 := rfl
      simp only [s0_0, s0_1, s0_2, s1_0, s1_1, s1_2]
      have cd1 : c (π 1) - c (π 0) = d1 := rfl
      have cd1' : c (π 0) - c (π 1) = -d1 := by dsimp [d1]; ring
      have cd2 : c (π 2) - c (π 1) = d2 := rfl
      have cd2' : c (π 1) - c (π 2) = -d2 := by dsimp [d2]; ring
      have cd3 : c (π 2) - c (π 0) = d1 + d2 := hd12
      have cd3' : c (π 0) - c (π 2) = -(d1 + d2) := by rw [← hd12]; ring
      have cd3c : d2 + d1 = d1 + d2 := add_comm d2 d1
      rw [cd1, cd1', cd2, cd2', cd3]; try rw [cd3']
      -- Match coefficients of all 6 elements `π, π*s0, π*s1, π*(s0*s1), π*(s1*s0), π*(s0*(s1*s0))`!
      rw [cd3c] at hbg'
      ext ρ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      set p_id := (Pi.single (M := fun _ => ℂ) π 1 : Equiv.Perm (Fin 3) → ℂ) ρ
      set p_0 := (Pi.single (M := fun _ => ℂ) (π * s0) 1 : Equiv.Perm (Fin 3) → ℂ) ρ
      set p_1 := (Pi.single (M := fun _ => ℂ) (π * s1) 1 : Equiv.Perm (Fin 3) → ℂ) ρ
      set p_01 := (Pi.single (M := fun _ => ℂ) (π * (s0 * s1)) 1 : Equiv.Perm (Fin 3) → ℂ) ρ
      set p_10 := (Pi.single (M := fun _ => ℂ) (π * (s1 * s0)) 1 : Equiv.Perm (Fin 3) → ℂ) ρ
      set p_010 := (Pi.single (M := fun _ => ℂ) (π * (s0 * (s1 * s0))) 1 : Equiv.Perm (Fin 3) → ℂ) ρ
      linear_combination
        hbg.1 * p_id + (1 + axialCoeff q d1) * hbg.2 * p_0 -
        (1 + axialCoeff q d2) * hbg'.2 * p_1
    have hf : f = ∑ π : Equiv.Perm (Fin 3), f π • Pi.single π 1 := by
      ext ρ; simp [Pi.single_apply]
    rw [hf]; simp only [map_sum, map_smul, hbasis]
  let p0 : Fin n := ⟨i.1, by omega⟩
  let p1 : Fin n := ⟨i.1 + 1, by omega⟩
  let p2 : Fin n := ⟨i.1 + 2, by omega⟩
  let μ := prefixShape t.1 i.1
  let r0 := t.1 p0; let r1 := t.1 p1; let r2 := t.1 p2
  by_cases htrivial : False
  · exact False.elim htrivial
  · by_cases htrivial2 : True
    · -- Case 2: all three rows pairwise distinct -> intertwine with `s3_braid`!
      let rfn : Fin 3 → Fin k := ![r0, r1, r2]
      let c : Fin 3 → ℤ := fun a => (μ (rfn a) : ℤ) - (rfn a).1
      have hc : ∀ a b : Fin 3, a ≠ b → q ^ (c b - c a) ≠ 1 := by
        intro a b hab
        have hrne : rfn a ≠ rfn b := by
          fin_cases a <;> fin_cases b <;> simp [rfn] at hab ⊢ <;>
            first | exact hdist.1 | exact hdist.1.symm | exact hdist.2.1 |
                    exact hdist.2.1.symm | exact hdist.2.2 | exact hdist.2.2.symm
        have hμ := t.2.1 i.1 (by omega)
        have h1 := hμ.2 (rfn a) (rfn b); have h2 := hμ.2 (rfn b) (rfn a)
        apply primRoot_zpow_ne_one hq
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · have hle : μ (rfn b) ≤ μ (rfn a) := hμ.1 hlt.le
          have hlt' : (rfn a).1 < (rfn b).1 := hlt
          have hak : (rfn a).1 < k := (rfn a).2; have hbk : (rfn b).1 < k := (rfn b).2
          have h1' : μ (rfn a) - μ (rfn b) ≤ r - k := h1
          have hcb : c b - c a = (μ (rfn b) : ℤ) - (rfn b).1 - ((μ (rfn a) : ℤ) - (rfn a).1) := rfl
          rw [hcb, abs_of_neg (by omega)]; omega
        · have hle : μ (rfn a) ≤ μ (rfn b) := hμ.1 hgt.le
          have h2' : μ (rfn b) - μ (rfn a) ≤ r - k := h2
          have hgt' : (rfn b).1 < (rfn a).1 := hgt
          have hak : (rfn a).1 < k := (rfn a).2; have hbk : (rfn b).1 < k := (rfn b).2
          have hcb : c b - c a = (μ (rfn b) : ℤ) - (rfn b).1 - ((μ (rfn a) : ℤ) - (rfn a).1) := rfl
          rw [hcb, abs_of_pos (by omega)]; omega
      let rowOf : Equiv.Perm (Fin 3) → (Fin n → Fin k) := fun π s =>
        if s.1 = i.1 then rfn (π 0)
        else if s.1 = i.1 + 1 then rfn (π 1)
        else if s.1 = i.1 + 2 then rfn (π 2)
        else t.1 s
      have hrfn_inj : Function.Injective rfn := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hdist.1
        · exact absurd hab hdist.2.2
        · exact absurd hab.symm hdist.1
        · rfl
        · exact absurd hab hdist.2.1
        · exact absurd hab.symm hdist.2.2
        · exact absurd hab.symm hdist.2.1
        · rfl
      have hrow_inj : Function.Injective rowOf := by
        intro π1 π2 h
        have e0 : rfn (π1 0) = rfn (π2 0) := by
          simpa only [rowOf, p0, ↓reduceIte] using congrFun h p0
        have e1 : rfn (π1 1) = rfn (π2 1) := by
          simpa only [rowOf, p1, show i.1 + 1 ≠ i.1 by omega, ↓reduceIte] using congrFun h p1
        have e2 : rfn (π1 2) = rfn (π2 2) := by
          simpa only [rowOf, p2, show i.1 + 2 ≠ i.1 by omega,
            show i.1 + 2 ≠ i.1 + 1 by omega, ↓reduceIte] using congrFun h p2
        apply Equiv.ext; intro x
        match x with
        | ⟨0, _⟩ => exact hrfn_inj e0
        | ⟨1, _⟩ => exact hrfn_inj e1
        | ⟨2, _⟩ => exact hrfn_inj e2
        | ⟨a + 3, ha⟩ => omega
      let emb : (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] KRModule lam :=
        { toFun := fun f u => ∑ π : Equiv.Perm (Fin 3), if u.1 = rowOf π then f π else 0
          map_add' := fun f g => by
            ext u; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun π _ => by split_ifs <;> ring
          map_smul' := fun z f => by
            ext u; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun π _ => by split_ifs <;> ring }
      let M : Fin 2 → (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ) := fun s =>
        { toFun := fun f π =>
            let τ := Equiv.swap s.castSucc s.succ
            axialCoeff q (c (π s.succ) - c (π s.castSucc)) * f π +
              (1 + axialCoeff q (c (π s.castSucc) - c (π s.succ))) * f (π * τ)
          map_add' := fun f g => by ext π; dsimp; ring
          map_smul' := fun z f => by ext π; dsimp; ring }
      -- Intertwining on `{f | ∀ π, ¬IsKRTableau lam (rowOf π) → f π = 0}`.
      let Adm : (Equiv.Perm (Fin 3) → ℂ) → Prop :=
        fun f => ∀ π, ¬IsKRTableau lam (rowOf π) → f π = 0
      have hrow_pref : ∀ π, prefixShape (rowOf π) i.1 = μ := by
        intro π; funext a; simp only [prefixShape, μ]
        refine Finset.card_bij (fun s _ => s) (fun s hs => ?_) (fun _ _ _ _ h => h)
          (fun s hs => ⟨s, ?_, rfl⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          refine ⟨hs.1, ?_⟩
          simp only [rowOf, show s.1 ≠ i.1 by omega, show s.1 ≠ i.1 + 1 by omega,
            show s.1 ≠ i.1 + 2 by omega, ↓reduceIte] at hs; exact hs.2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          refine ⟨hs.1, ?_⟩
          simp only [rowOf, show s.1 ≠ i.1 by omega, show s.1 ≠ i.1 + 1 by omega,
            show s.1 ≠ i.1 + 2 by omega, ↓reduceIte]; exact hs.2
      have hrow_bc : ∀ π (s : Fin 2),
          let idx : Fin (n - 1) := if s = 0 then i else j
          boxContent (rowOf π) ⟨idx.1 + 1, by omega⟩ -
            boxContent (rowOf π) ⟨idx.1, by omega⟩ =
            c (π s.succ) - c (π s.castSucc) := by
        intro π s idx
        have hrfn_ne : ∀ a b : Fin 3, a ≠ b → rfn (π a) ≠ rfn (π b) :=
          fun a b hab h => hab (π.injective (hrfn_inj h))
        fin_cases s
        · have hidx : idx = i := rfl
          simp only [hidx, boxContent, prefixShape_succ (rowOf π) (show i.1 < n by omega),
            hrow_pref π, incShape]
          have h0 : rowOf π ⟨i.1, by omega⟩ = rfn (π 0) := by simp [rowOf]
          have h1 : rowOf π ⟨i.1 + 1, by omega⟩ = rfn (π 1) := by
            dsimp [rowOf]; rw [if_neg (by omega), if_pos rfl]
          rw [h0, h1, if_neg (hrfn_ne 1 0 (by omega))]; dsimp [c]
        · have hidx : idx = j := rfl
          simp only [hidx, boxContent]
          have hj1 : j.1 = i.1 + 1 := hij
          have hp1 : prefixShape (rowOf π) j.1 = incShape μ (rfn (π 0)) := by
            rw [hj1, prefixShape_succ (rowOf π) (by omega), hrow_pref π]
            congr 1; simp [rowOf]
          have hp2 : prefixShape (rowOf π) (j.1 + 1) =
              incShape (incShape μ (rfn (π 0))) (rfn (π 1)) := by
            rw [prefixShape_succ (rowOf π) (by omega), hp1]
            congr 1; simp [rowOf, hj1]
          have h1 : rowOf π ⟨j.1, by omega⟩ = rfn (π 1) := by
            simp [rowOf, hj1]
          have h2 : rowOf π ⟨j.1 + 1, by omega⟩ = rfn (π 2) := by
            dsimp [rowOf]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [hp1, hp2, h1, h2]
          simp only [incShape, if_neg (hrfn_ne 1 0 (by omega)), if_neg (hrfn_ne 2 0 (by omega)),
            if_neg (hrfn_ne 2 1 (by omega)), add_zero]
          rfl
      have hrow_sw : ∀ π (s : Fin 2),
          swapEntry (rowOf π) (if s = 0 then i else j) =
            rowOf (π * Equiv.swap s.castSucc s.succ) := by
        intro π s; funext x
        fin_cases s
        · change swapEntry (rowOf π) i x = rowOf (π * Equiv.swap 0 1) x
          by_cases h0 : x.1 = i.1
          · rw [show x = ⟨i.1, by omega⟩ from Fin.ext h0, swapEntry_apply_left]
            dsimp [rowOf]; rw [if_neg (by omega), if_pos rfl, if_pos rfl]; rfl
          · by_cases h1 : x.1 = i.1 + 1
            · rw [show x = ⟨i.1 + 1, by omega⟩ from Fin.ext h1, swapEntry_apply_right]
              dsimp [rowOf]; rw [if_pos rfl, if_neg (by omega), if_pos rfl]; rfl
            · rw [swapEntry_apply_of_ne _ i x h0 h1]
              dsimp [rowOf]; rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
              split_ifs <;> rfl
        · change swapEntry (rowOf π) j x = rowOf (π * Equiv.swap 1 2) x
          by_cases h1 : x.1 = i.1 + 1
          · rw [show x = ⟨j.1, by omega⟩ from Fin.ext (h1.trans hij.symm), swapEntry_apply_left]
            dsimp [rowOf]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
              if_neg (by omega), if_pos hij]; rfl
          · by_cases h2 : x.1 = i.1 + 2
            · rw [show x = ⟨j.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
                swapEntry_apply_right]
              dsimp [rowOf]
              rw [if_neg (by omega), if_pos hij, if_neg (by omega), if_neg (by omega),
                if_pos (by omega)]; rfl
            · rw [swapEntry_apply_of_ne _ j x (by omega) (by omega)]
              dsimp [rowOf]; rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
              split_ifs <;> rfl
      have hinter : ∀ (s : Fin 2) (f : Equiv.Perm (Fin 3) → ℂ), Adm f →
          Adm (M s f) ∧
            wenzlGenOp q lam (if s = 0 then i else j) (emb f) = emb (M s f) := by
        intro s f hf
        let idx : Fin (n - 1) := if s = 0 then i else j
        let τ := Equiv.swap s.castSucc s.succ
        have hadm : Adm (M s f) := by
          intro π hnot
          dsimp only [M, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hf π hnot, mul_zero, zero_add]
          by_cases hτ : IsKRTableau lam (rowOf (π * τ))
          · let u : KRTableau lam := ⟨rowOf (π * τ), hτ⟩
            have hsw : swapEntry u.1 idx = rowOf π := by
              dsimp [u, idx]; rw [hrow_sw, mul_assoc, Equiv.swap_mul_self, mul_one]
            have hne_u : u.1 ⟨idx.1, by omega⟩ ≠ u.1 ⟨idx.1 + 1, by omega⟩ := fun heq => by
              have := (swapEntry_eq_self_iff u.1 idx).mpr heq
              rw [hsw] at this; exact hnot (this ▸ hτ)
            have hdu := (axialDist_properties hk hr u idx).2.2.2 hne_u (hsw ▸ hnot)
            have hbc : boxContent u.1 ⟨idx.1 + 1, by omega⟩ -
                boxContent u.1 ⟨idx.1, by omega⟩ = c (π s.castSucc) - c (π s.succ) := by
              dsimp [u, idx]; rw [hrow_bc]; simp [τ]
            rw [hbc] at hdu
            have ha1 : axialCoeff q (c (π s.castSucc) - c (π s.succ)) = -1 := by
              rcases hdu with h1 | h2
              · rw [h1]; exact axialCoeff_neg_one hq1
              · rw [h2]; exact axialCoeff_r_sub_one hq (by omega)
            rw [ha1]; ring
          · rw [hf (π * τ) hτ, mul_zero]
        refine ⟨hadm, ?_⟩
        have hemb : emb f = ∑ π : Equiv.Perm (Fin 3),
            if h : IsKRTableau lam (rowOf π) then f π • tBasis ⟨rowOf π, h⟩ else 0 := by
          ext u
          simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
          refine Finset.sum_congr rfl fun π _ => ?_
          by_cases h : IsKRTableau lam (rowOf π)
          · rw [dif_pos h, Pi.smul_apply, smul_eq_mul,
              tBasis_apply (⟨rowOf π, h⟩ : KRTableau lam) u]
            by_cases hu : u.1 = rowOf π
            · have hu' : u = (⟨rowOf π, h⟩ : KRTableau lam) := Subtype.ext hu
              rw [if_pos hu, if_pos hu', mul_one]
            · have hu' : u ≠ (⟨rowOf π, h⟩ : KRTableau lam) :=
                fun hc => hu (congrArg Subtype.val hc)
              rw [if_neg hu, if_neg hu', mul_zero]
          · simp only [h, ↓reduceDIte, Pi.zero_apply]; split_ifs with hu
            · exact absurd (hu ▸ u.2) h
            · rfl
        rw [hemb, map_sum]
        have hterm : ∀ π : Equiv.Perm (Fin 3),
            wenzlGenOp q lam idx
              (if h : IsKRTableau lam (rowOf π) then f π • tBasis ⟨rowOf π, h⟩ else 0) =
            if h : IsKRTableau lam (rowOf π) then
              (f π * axialCoeff q (c (π s.succ) - c (π s.castSucc))) • tBasis ⟨rowOf π, h⟩ +
              if h2 : IsKRTableau lam (rowOf (π * τ)) then
                (f π * (1 + axialCoeff q (c (π s.succ) - c (π s.castSucc)))) •
                  tBasis ⟨rowOf (π * τ), h2⟩
              else 0
            else 0 := by
          intro π
          split_ifs with h h2
          · rw [map_smul]
            have hsw : swapEntry (rowOf π) idx = rowOf (π * τ) := hrow_sw π s
            have hne : rowOf π ⟨idx.1, by omega⟩ ≠ rowOf π ⟨idx.1 + 1, by omega⟩ := fun hc => by
              have := hrow_inj ((hsw.symm.trans ((swapEntry_eq_self_iff _ idx).mpr hc)))
              have h1 : τ = 1 := mul_left_cancel (a := π) (by simpa using this.symm)
              have := Equiv.congr_fun h1 s.castSucc; fin_cases s <;> simp [τ] at this
            rw [((wenzlGenOp_cases hk hr hq idx ⟨rowOf π, h⟩).2 hne).1
              ⟨rowOf (π * τ), h2⟩ hsw.symm, hrow_bc π s, smul_add, smul_smul, smul_smul]
          · rw [map_smul]
            have hsw : swapEntry (rowOf π) idx = rowOf (π * τ) := hrow_sw π s
            have hne : rowOf π ⟨idx.1, by omega⟩ ≠ rowOf π ⟨idx.1 + 1, by omega⟩ := fun hc =>
              h2 (hsw ▸ ((swapEntry_eq_self_iff _ idx).mpr hc).symm ▸ h)
            have hnot2 : ¬IsKRTableau lam (swapEntry (rowOf π) idx) := hsw ▸ h2
            rw [((wenzlGenOp_cases hk hr hq idx ⟨rowOf π, h⟩).2 hne).2 hnot2]
            have hdu := (axialDist_properties hk hr ⟨rowOf π, h⟩ idx).2.2.2 hne hnot2
            rw [hrow_bc π s] at hdu
            have ha1 : axialCoeff q (c (π s.succ) - c (π s.castSucc)) = -1 := by
              rcases hdu with e | e
              · rw [e]; exact axialCoeff_neg_one hq1
              · rw [e]; exact axialCoeff_r_sub_one hq (by omega)
            rw [ha1]; simp [smul_neg]
          · exact map_zero _
        rw [Finset.sum_congr rfl fun π _ => hterm π]
        ext u
        have hterm_apply : ∀ σ : Equiv.Perm (Fin 3),
            ((if h : IsKRTableau lam (rowOf σ) then
              (f σ * axialCoeff q (c (σ s.succ) - c (σ s.castSucc))) • tBasis ⟨rowOf σ, h⟩ +
              (if h2 : IsKRTableau lam (rowOf (σ * τ)) then
                (f σ * (1 + axialCoeff q (c (σ s.succ) - c (σ s.castSucc)))) •
                  tBasis ⟨rowOf (σ * τ), h2⟩
              else 0)
            else 0) : KRModule lam) u =
            (if IsKRTableau lam (rowOf σ) then
              (f σ * axialCoeff q (c (σ s.succ) - c (σ s.castSucc))) *
                  (if u.1 = rowOf σ then (1 : ℂ) else 0) +
                (if IsKRTableau lam (rowOf (σ * τ)) then
                  (f σ * (1 + axialCoeff q (c (σ s.succ) - c (σ s.castSucc)))) *
                    (if u.1 = rowOf (σ * τ) then (1 : ℂ) else 0)
                else 0)
            else 0) := by
          intro σ
          have htb : ∀ (ρ : Equiv.Perm (Fin 3)) (hρ : IsKRTableau lam (rowOf ρ)),
              tBasis (⟨rowOf ρ, hρ⟩ : KRTableau lam) u =
                if u.1 = rowOf ρ then (1 : ℂ) else 0 := fun ρ hρ => by
            rw [tBasis_apply (⟨rowOf ρ, hρ⟩ : KRTableau lam) u]
            by_cases hu : u.1 = rowOf ρ
            · have hu' : u = (⟨rowOf ρ, hρ⟩ : KRTableau lam) := Subtype.ext hu
              rw [if_pos hu, if_pos hu']
            · have hu' : u ≠ (⟨rowOf ρ, hρ⟩ : KRTableau lam) :=
                fun hc => hu (congrArg Subtype.val hc)
              rw [if_neg hu, if_neg hu']
          by_cases h : IsKRTableau lam (rowOf σ)
          · rw [dif_pos h, if_pos h]
            by_cases h2 : IsKRTableau lam (rowOf (σ * τ))
            · rw [dif_pos h2, if_pos h2]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, htb]
            · rw [dif_neg h2, if_neg h2, add_zero, add_zero]
              simp only [Pi.smul_apply, smul_eq_mul, htb]
          · rw [dif_neg h, if_neg h]; rfl
        rw [Finset.sum_apply, Finset.sum_congr rfl fun σ _ => hterm_apply σ]
        dsimp only [emb, M, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hex : ∃ π, u.1 = rowOf π
        · rcases hex with ⟨π, hπ⟩
          have hu_adm : IsKRTableau lam (rowOf π) := hπ ▸ u.2
          have hrhs : (∑ σ : Equiv.Perm (Fin 3),
              if u.1 = rowOf σ then
                axialCoeff q (c (σ s.succ) - c (σ s.castSucc)) * f σ +
                  (1 + axialCoeff q (c (σ s.castSucc) - c (σ s.succ))) * f (σ * τ)
              else 0) =
              axialCoeff q (c (π s.succ) - c (π s.castSucc)) * f π +
                (1 + axialCoeff q (c (π s.castSucc) - c (π s.succ))) * f (π * τ) := by
            rw [Finset.sum_eq_single π]
            · simp [hπ]
            · intro σ _ hσ; rw [if_neg (fun h => hσ (hrow_inj (h.symm.trans hπ)))]
            · intro h; exact absurd (Finset.mem_univ π) h
          rw [hrhs]
          have hsplit : ∀ σ : Equiv.Perm (Fin 3),
              (if IsKRTableau lam (rowOf σ) then
                (f σ * axialCoeff q (c (σ s.succ) - c (σ s.castSucc))) *
                    (if u.1 = rowOf σ then (1 : ℂ) else 0) +
                  (if IsKRTableau lam (rowOf (σ * τ)) then
                    (f σ * (1 + axialCoeff q (c (σ s.succ) - c (σ s.castSucc)))) *
                      (if u.1 = rowOf (σ * τ) then (1 : ℂ) else 0)
                  else 0)
              else 0) =
              (if σ = π then f π * axialCoeff q (c (π s.succ) - c (π s.castSucc)) else 0) +
              (if σ = π * τ then
                f (π * τ) * (1 + axialCoeff q (c (π s.castSucc) - c (π s.succ))) else 0) := by
            intro σ
            by_cases h1 : σ = π
            · subst h1
              have hne : σ ≠ σ * τ := fun h => by
                have ht1 : (1 : Equiv.Perm (Fin 3)) = τ :=
                  mul_left_cancel (a := σ) (by rw [mul_one]; exact h)
                have := Equiv.congr_fun ht1 s.castSucc; fin_cases s <;> simp [τ] at this
              have hne2 : u.1 ≠ rowOf (σ * τ) := fun h => hne (hrow_inj (hπ.symm.trans h))
              rw [if_pos hu_adm, if_pos hπ, if_pos rfl, if_neg hne, mul_one, add_zero]
              by_cases h2 : IsKRTableau lam (rowOf (σ * τ))
              · rw [if_pos h2, if_neg hne2, mul_zero, add_zero]
              · rw [if_neg h2, add_zero]
            · by_cases h2 : σ = π * τ
              · subst h2
                have hστ : π * τ * τ = π := by rw [mul_assoc, Equiv.swap_mul_self, mul_one]
                have hne1 : u.1 ≠ rowOf (π * τ) := fun h => h1 (hrow_inj (h.symm.trans hπ))
                rw [if_neg h1, if_pos rfl, zero_add]
                by_cases hadm2 : IsKRTableau lam (rowOf (π * τ))
                · rw [if_pos hadm2, if_neg hne1, mul_zero, zero_add, hστ, if_pos hu_adm,
                    if_pos hπ, mul_one]
                  have hcs1 : (π * τ) s.succ = π s.castSucc := by
                    simp [τ, Equiv.swap_apply_right]
                  have hcs2 : (π * τ) s.castSucc = π s.succ := by
                    simp [τ, Equiv.swap_apply_left]
                  rw [hcs1, hcs2]
                · rw [if_neg hadm2, hf (π * τ) hadm2, zero_mul]
              · have hne1 : u.1 ≠ rowOf σ := fun h => h1 (hrow_inj (h.symm.trans hπ))
                have hne2 : u.1 ≠ rowOf (σ * τ) := fun h => h2 (by
                  have := hrow_inj (h.symm.trans hπ)
                  rw [← this, mul_assoc, Equiv.swap_mul_self, mul_one])
                rw [if_neg h1, if_neg h2, add_zero]
                by_cases hs1 : IsKRTableau lam (rowOf σ)
                · rw [if_pos hs1, if_neg hne1, mul_zero, zero_add]
                  by_cases hs2 : IsKRTableau lam (rowOf (σ * τ))
                  · rw [if_pos hs2, if_neg hne2, mul_zero]
                  · rw [if_neg hs2]
                · rw [if_neg hs1]
          rw [Finset.sum_congr rfl fun σ _ => hsplit σ,
            Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]; ring
        · push Not at hex
          rw [Finset.sum_eq_zero fun σ _ => if_neg (hex σ)]
          refine Finset.sum_eq_zero fun σ _ => ?_
          by_cases hs1 : IsKRTableau lam (rowOf σ)
          · rw [if_pos hs1, if_neg (hex σ), mul_zero, zero_add]
            by_cases hs2 : IsKRTableau lam (rowOf (σ * τ))
            · rw [if_pos hs2, if_neg (hex (σ * τ)), mul_zero]
            · rw [if_neg hs2]
          · rw [if_neg hs1]
      let f0 : Equiv.Perm (Fin 3) → ℂ := Pi.single 1 1
      have hrow1 : rowOf 1 = t.1 := by
        funext s; simp only [rowOf, Equiv.Perm.coe_one, id_eq, rfn]
        split_ifs with h0 h1 h2
        · have : s = p0 := Fin.ext h0; subst this; rfl
        · have : s = p1 := Fin.ext h1; subst this; rfl
        · have : s = p2 := Fin.ext h2; subst this; rfl
        · rfl
      have hf0_adm : Adm f0 := by
        intro π hnot; simp only [f0, Pi.single_apply]; split_ifs with h
        · subst h; exact absurd (hrow1.symm ▸ t.2) hnot
        · rfl
      have hemb0 : emb f0 = tBasis t := by
        ext u; simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, f0, Pi.single_apply, tBasis]
        rw [Finset.sum_eq_single 1]
        · rw [if_pos rfl, hrow1]; by_cases hu : u = t
          · rw [if_pos (congrArg Subtype.val hu), if_pos hu]
          · rw [if_neg (fun hc => hu (Subtype.ext hc)), if_neg hu]
        · intro π _ hπ; simp [hπ]
        · intro h; exact absurd (Finset.mem_univ _) h
      rcases hinter 0 f0 hf0_adm with ⟨ha1, he1⟩
      rcases hinter 1 (M 0 f0) ha1 with ⟨ha2, he2⟩
      rcases hinter 0 (M 1 (M 0 f0)) ha2 with ⟨_, he3⟩
      rcases hinter 1 f0 hf0_adm with ⟨hb1, hf1⟩
      rcases hinter 0 (M 1 f0) hb1 with ⟨hb2, hf2⟩
      rcases hinter 1 (M 0 (M 1 f0)) hb2 with ⟨_, hf3⟩
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by omega] at he1 he2 he3 hf1 hf2 hf3
      simp only [Module.End.mul_apply, ← hemb0, he1, he2, he3, hf1, hf2, hf3]
      rw [s3_braid c hc f0]
    · exact absurd trivial htrivial2

lemma pair_matrix_braid {q : ℂ} (hq0 : q ≠ 0) (δ : ℤ)
    (hδ : q ^ δ ≠ 1) (hδ1 : q ^ (δ - 1) ≠ 1) :
    let a0 := axialCoeff q (δ - 1)
    let b0 := axialCoeff q (-(δ - 1))
    let a1 := axialCoeff q δ
    let b1 := axialCoeff q (-δ)
    let N0 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun f x => match x with
          | 0 => q * f 0
          | 1 => a1 * f 1 + (1 + b1) * f 2
          | 2 => (1 + a1) * f 1 + b1 * f 2
        map_add' := fun f g => by ext x; fin_cases x <;> dsimp <;> ring
        map_smul' := fun z f => by ext x; fin_cases x <;> dsimp <;> ring }
    let N1 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun f x => match x with
          | 0 => a0 * f 0 + (1 + b0) * f 1
          | 1 => (1 + a0) * f 0 + b0 * f 1
          | 2 => q * f 2
        map_add' := fun f g => by ext x; fin_cases x <;> dsimp <;> ring
        map_smul' := fun z f => by ext x; fin_cases x <;> dsimp <;> ring }
    ∀ f : Fin 3 → ℂ, N0 (N1 (N0 f)) = N1 (N0 (N1 f)) := by
  intro a0 b0 a1 b1 N0 N1 f
  set u := q ^ δ with hu_def
  have hu0 : u ≠ 0 := zpow_ne_zero δ hq0
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hδ
  have hu1' : 1 - u ≠ 0 := sub_ne_zero.mpr hδ.symm
  have huq : q ^ (δ - 1) = u * q⁻¹ := by rw [zpow_sub₀ hq0, zpow_one, div_eq_mul_inv]
  have huq1 : u - q ≠ 0 := fun h => hδ1 (by rw [huq, sub_eq_zero.mp h, mul_inv_cancel₀ hq0])
  have hqu1 : q - u ≠ 0 := fun h => huq1 (by linear_combination -h)
  have ea1 : a1 = u * (q - 1) / (u - 1) := by
    change (q - 1) / (1 - q ^ (-δ)) = u * (q - 1) / (u - 1)
    rw [zpow_neg, ← hu_def]
    have : 1 - u⁻¹ ≠ 0 := fun h => hδ (inv_eq_one.mp (sub_eq_zero.mp h).symm)
    field_simp [hu0, hu1, this]
  have eb1 : b1 = (q - 1) / (1 - u) := by
    change (q - 1) / (1 - q ^ (- -δ)) = (q - 1) / (1 - u); rw [neg_neg]
  have ea0 : a0 = u * (q - 1) / (u - q) := by
    change (q - 1) / (1 - q ^ (-(δ - 1))) = u * (q - 1) / (u - q)
    rw [zpow_neg, huq]
    have : 1 - (u * q⁻¹)⁻¹ ≠ 0 :=
      fun h => hδ1 (huq.trans (inv_eq_one.mp (sub_eq_zero.mp h).symm))
    field_simp [hu0, hq0, huq1, this]
  have eb0 : b0 = q * (q - 1) / (q - u) := by
    change (q - 1) / (1 - q ^ (- -(δ - 1))) = q * (q - 1) / (q - u)
    rw [neg_neg, huq]
    have : 1 - u * q⁻¹ ≠ 0 := fun h => hδ1 (huq.trans (sub_eq_zero.mp h).symm)
    field_simp [hq0, hqu1, this]
  ext x; fin_cases x <;>
    (dsimp only [N0, N1, LinearMap.coe_mk, AddHom.coe_mk]
     rw [ea0, eb0, ea1, eb1]
     field_simp [hu1, hu1', huq1, hqu1]
     ring)

lemma wenzlGenOp_braid_pair {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (lam : KRDiagram k r n)
    {i j : Fin (n - 1)} (hij : j.1 = i.1 + 1) (t : KRTableau lam)
    (hall : ¬(t.1 ⟨i.1, by omega⟩ = t.1 ⟨i.1 + 1, by omega⟩ ∧
      t.1 ⟨i.1 + 1, by omega⟩ = t.1 ⟨i.1 + 2, by omega⟩))
    (hdist : ¬(t.1 ⟨i.1, by omega⟩ ≠ t.1 ⟨i.1 + 1, by omega⟩ ∧
      t.1 ⟨i.1 + 1, by omega⟩ ≠ t.1 ⟨i.1 + 2, by omega⟩ ∧
      t.1 ⟨i.1, by omega⟩ ≠ t.1 ⟨i.1 + 2, by omega⟩)) :
    (wenzlGenOp q lam i * wenzlGenOp q lam j * wenzlGenOp q lam i) (tBasis t) =
      (wenzlGenOp q lam j * wenzlGenOp q lam i * wenzlGenOp q lam j) (tBasis t) := by
  classical
  have hq0 := primRoot_ne_zero hq (by omega)
  have hq1 : q ≠ 1 := hq.ne_one (by omega)
  let p0 : Fin n := ⟨i.1, by omega⟩
  let p1 : Fin n := ⟨i.1 + 1, by omega⟩
  let p2 : Fin n := ⟨i.1 + 2, by omega⟩
  let μ := prefixShape t.1 i.1
  let r0 := t.1 p0; let r1 := t.1 p1; let r2 := t.1 p2
  by_cases htrivial : False
  · exact False.elim htrivial
  · by_cases htrivial2 : False
    · exact False.elim htrivial2
    · -- Case 3: exactly two of `(r0, r1, r2)` equal! Say `α` appears twice and `β ≠ α` once!
      obtain ⟨α, β, hαβ, hmem⟩ : ∃ α β : Fin k, α ≠ β ∧
          ((r0, r1, r2) = (α, α, β) ∨ (r0, r1, r2) = (α, β, α) ∨ (r0, r1, r2) = (β, α, α)) := by
        by_cases h01 : r0 = r1
        · exact ⟨r0, r2, fun h => hall ⟨h01, h01.symm.trans h⟩, Or.inl (by rw [h01])⟩
        · by_cases h12 : r1 = r2
          · exact ⟨r1, r0, Ne.symm h01, Or.inr (Or.inr (by rw [h12]))⟩
          · by_cases h02 : r0 = r2
            · exact ⟨r0, r1, h01, Or.inr (Or.inl (by rw [h02]))⟩
            · exact absurd ⟨h01, h12, h02⟩ hdist
      let δ : ℤ := ((μ β : ℤ) - β.1) - ((μ α : ℤ) - α.1)
      have hμ := t.2.1 i.1 (by omega)
      have hδ_bds : (1 ≤ |δ| ∧ |δ| ≤ (r : ℤ) - 1) ∧ (1 ≤ |δ - 1| ∧ |δ - 1| ≤ (r : ℤ) - 1) := by
        have hw1 := hμ.2 α β; have hw2 := hμ.2 β α
        -- Note `δ ≠ 1` and `δ ≠ -(r - 1)` because `α` is added twice and `β` once.
        have hαk : α.1 < k := α.2; have hβk : β.1 < k := β.2
        have hδ_def : δ = ((μ β : ℤ) - β.1) - ((μ α : ℤ) - α.1) := rfl
        have hw1' : μ α - μ β ≤ r - k := hw1
        have hw2' : μ β - μ α ≤ r - k := hw2
        have hpref3 : prefixShape t.1 (i.1 + 3) α = μ α + 2 ∧
            prefixShape t.1 (i.1 + 3) β = μ β + 1 := by
          have hs3 : prefixShape t.1 (i.1 + 3) = incShape (incShape (incShape μ r0) r1) r2 := by
            have s1 : prefixShape t.1 (i.1 + 1) = incShape μ r0 :=
              prefixShape_succ t.1 (show i.1 < n by omega)
            have s2 : prefixShape t.1 (i.1 + 2) = incShape (incShape μ r0) r1 :=
              (prefixShape_succ t.1 (show i.1 + 1 < n by omega)).trans (by rw [s1])
            exact (prefixShape_succ t.1 (show i.1 + 2 < n by omega)).trans (by rw [s2])
          rw [hs3]
          rcases hmem with h | h | h
          · rcases Prod.mk.inj h with ⟨e0, h'⟩; rcases Prod.mk.inj h' with ⟨e1, e2⟩
            rw [e0, e1, e2]; exact ⟨by simp [incShape, hαβ], by simp [incShape, hαβ.symm]⟩
          · rcases Prod.mk.inj h with ⟨e0, h'⟩; rcases Prod.mk.inj h' with ⟨e1, e2⟩
            rw [e0, e1, e2]; exact ⟨by simp [incShape, hαβ], by simp [incShape, hαβ.symm]⟩
          · rcases Prod.mk.inj h with ⟨e0, h'⟩; rcases Prod.mk.inj h' with ⟨e1, e2⟩
            rw [e0, e1, e2]; exact ⟨by simp [incShape, hαβ], by simp [incShape, hαβ.symm]⟩
        have hδ_ne1 : δ ≠ 1 := by
          intro h1
          have hlt : β.1 < α.1 := by
            by_contra hle
            have hgt : α.1 < β.1 := lt_of_le_of_ne (Nat.le_of_not_lt hle) (Fin.val_ne_of_ne hαβ)
            have : μ β ≤ μ α := hμ.1 (Fin.le_def.mpr hgt.le); omega
          have : μ α ≤ μ β := hμ.1 (Fin.le_def.mpr hlt.le)
          have hba : prefixShape t.1 (i.1 + 3) α ≤ prefixShape t.1 (i.1 + 3) β :=
            (t.2.1 (i.1 + 3) (by omega)).1 (Fin.le_def.mpr hlt.le)
          omega
        have hδ_ner : δ ≠ -((r : ℤ) - 1) := by
          intro h1
          have hlt : α.1 < β.1 := by
            by_contra hle
            have hgt : β.1 < α.1 :=
              lt_of_le_of_ne (Nat.le_of_not_lt hle) (Fin.val_ne_of_ne hαβ).symm
            have : μ α ≤ μ β := hμ.1 (Fin.le_def.mpr hgt.le); omega
          have : μ β ≤ μ α := hμ.1 (Fin.le_def.mpr hlt.le)
          have hμ3 : prefixShape t.1 (i.1 + 3) α - prefixShape t.1 (i.1 + 3) β ≤ r - k :=
            (t.2.1 (i.1 + 3) (by omega)).2 α β
          omega
        rcases lt_or_gt_of_ne hαβ with hlt | hgt
        · have : μ β ≤ μ α := hμ.1 hlt.le; have hlt' : α.1 < β.1 := hlt
          have hn1 : δ < 0 := by omega
          have hn2 : δ - 1 < 0 := by omega
          exact ⟨⟨by rw [abs_of_neg hn1]; omega, by rw [abs_of_neg hn1]; omega⟩,
            ⟨by rw [abs_of_neg hn2]; omega, by rw [abs_of_neg hn2]; omega⟩⟩
        · have : μ α ≤ μ β := hμ.1 hgt.le; have hgt' : β.1 < α.1 := hgt
          have hp1 : 2 ≤ δ := by omega
          exact ⟨⟨by rw [abs_of_pos (by omega)]; omega, by rw [abs_of_pos (by omega)]; omega⟩,
            ⟨by rw [abs_of_pos (by omega)]; omega, by rw [abs_of_pos (by omega)]; omega⟩⟩
      have hδq : q ^ δ ≠ 1 :=
        primRoot_zpow_ne_one hq ⟨hδ_bds.1.1, lt_of_le_of_lt hδ_bds.1.2 (by omega)⟩
      have hδ1q : q ^ (δ - 1) ≠ 1 :=
        primRoot_zpow_ne_one hq ⟨hδ_bds.2.1, lt_of_le_of_lt hδ_bds.2.2 (by omega)⟩
      let triple : Fin 3 → Fin 3 → Fin k
        | 0 => ![α, α, β]
        | 1 => ![α, β, α]
        | 2 => ![β, α, α]
      let rowP : Fin 3 → (Fin n → Fin k) := fun x s =>
        if s.1 = i.1 then triple x 0
        else if s.1 = i.1 + 1 then triple x 1
        else if s.1 = i.1 + 2 then triple x 2
        else t.1 s
      have hrowP_inj : Function.Injective rowP := by
        intro x y h
        have e0 := congrFun h p0; have e2 := congrFun h p2
        simp only [rowP, p0, p2, ↓reduceIte, show i.1 + 2 ≠ i.1 by omega,
          show i.1 + 2 ≠ i.1 + 1 by omega] at e0 e2
        fin_cases x <;> fin_cases y <;> simp [triple, hαβ, hαβ.symm] at e0 e2 ⊢
      have hrowP_pref : ∀ x, prefixShape (rowP x) i.1 = μ := by
        intro x; funext a; simp only [prefixShape, μ]
        refine Finset.card_bij (fun s _ => s)
          (fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            simp only [rowP, show s.1 ≠ i.1 by omega, show s.1 ≠ i.1 + 1 by omega,
              show s.1 ≠ i.1 + 2 by omega, ↓reduceIte] at hs; exact hs)
          (fun _ _ _ _ h => h)
          (fun s hs => ⟨s, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            simp only [rowP, show s.1 ≠ i.1 by omega, show s.1 ≠ i.1 + 1 by omega,
              show s.1 ≠ i.1 + 2 by omega, ↓reduceIte]; exact hs, rfl⟩)
      let a0 := axialCoeff q (δ - 1); let b0 := axialCoeff q (-(δ - 1))
      let a1 := axialCoeff q δ; let b1 := axialCoeff q (-δ)
      let N0 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
        { toFun := fun f x => match x with
            | 0 => q * f 0
            | 1 => a1 * f 1 + (1 + b1) * f 2
            | 2 => (1 + a1) * f 1 + b1 * f 2
          map_add' := fun f g => by ext x; fin_cases x <;> dsimp <;> ring
          map_smul' := fun z f => by ext x; fin_cases x <;> dsimp <;> ring }
      let N1 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
        { toFun := fun f x => match x with
            | 0 => a0 * f 0 + (1 + b0) * f 1
            | 1 => (1 + a0) * f 0 + b0 * f 1
            | 2 => q * f 2
          map_add' := fun f g => by ext x; fin_cases x <;> dsimp <;> ring
          map_smul' := fun z f => by ext x; fin_cases x <;> dsimp <;> ring }
      let embP : (Fin 3 → ℂ) →ₗ[ℂ] KRModule lam :=
        { toFun := fun f u =>
            (if u.1 = rowP 0 then f 0 else 0) +
            (if u.1 = rowP 1 then f 1 else 0) +
            (if u.1 = rowP 2 then f 2 else 0)
          map_add' := fun f g => by ext u; dsimp; split_ifs <;> ring
          map_smul' := fun z f => by ext u; dsimp; split_ifs <;> ring }
      let AdmP : (Fin 3 → ℂ) → Prop := fun f => ∀ x, ¬IsKRTableau lam (rowP x) → f x = 0
      -- Contents and swaps on `rowP 0, rowP 1, rowP 2`:
      have hne10 : i.1 + 1 ≠ i.1 := by omega
      have hne20 : i.1 + 2 ≠ i.1 := by omega
      have hne21 : i.1 + 2 ≠ i.1 + 1 := by omega
      have hrowP_at : ∀ x : Fin 3,
          rowP x ⟨i.1, by omega⟩ = triple x 0 ∧
          rowP x ⟨i.1 + 1, by omega⟩ = triple x 1 ∧
          rowP x ⟨j.1, by omega⟩ = triple x 1 ∧
          rowP x ⟨j.1 + 1, by omega⟩ = triple x 2 := fun x =>
        ⟨by dsimp [rowP]; rw [if_pos rfl],
         by dsimp [rowP]; rw [if_neg hne10, if_pos rfl],
         by dsimp [rowP]; rw [if_neg (by omega), if_pos hij],
         by dsimp [rowP]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]⟩
      have hsw01 : swapEntry (rowP 1) i = rowP 2 := by
        funext s
        by_cases h0 : s.1 = i.1
        · rw [show s = ⟨i.1, by omega⟩ from Fin.ext h0, swapEntry_apply_left,
            (hrowP_at 1).2.1, (hrowP_at 2).1]; rfl
        · by_cases h1 : s.1 = i.1 + 1
          · rw [show s = ⟨i.1 + 1, by omega⟩ from Fin.ext h1, swapEntry_apply_right,
              (hrowP_at 1).1, (hrowP_at 2).2.1]; rfl
          · rw [swapEntry_apply_of_ne _ i s h0 h1]
            dsimp [rowP]; rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]
            split_ifs <;> rfl
      have hsw10 : swapEntry (rowP 2) i = rowP 1 := by rw [← hsw01, swapEntry_self]
      have hsw12 : swapEntry (rowP 0) j = rowP 1 := by
        funext s
        by_cases h1 : s.1 = i.1 + 1
        · rw [show s = ⟨j.1, by omega⟩ from Fin.ext (h1.trans hij.symm), swapEntry_apply_left,
            (hrowP_at 0).2.2.2, (hrowP_at 1).2.2.1]; rfl
        · by_cases h2 : s.1 = i.1 + 2
          · rw [show s = ⟨j.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
              swapEntry_apply_right, (hrowP_at 0).2.2.1, (hrowP_at 1).2.2.2]; rfl
          · rw [swapEntry_apply_of_ne _ j s (by omega) (by omega)]
            dsimp [rowP]; rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
            split_ifs <;> rfl
      have hsw21 : swapEntry (rowP 1) j = rowP 0 := by rw [← hsw12, swapEntry_self]
      have hbc1i : boxContent (rowP 1) ⟨i.1 + 1, by omega⟩ -
          boxContent (rowP 1) ⟨i.1, by omega⟩ = δ := by
        simp only [boxContent, prefixShape_succ (rowP 1) (show i.1 < n by omega),
          hrowP_pref 1, incShape]
        rw [(hrowP_at 1).1, (hrowP_at 1).2.1]
        change ((μ β : ℤ) + ↑(if β = α then (1 : ℕ) else 0) - β.1) - ((μ α : ℤ) - α.1) = δ
        rw [if_neg hαβ.symm, Nat.cast_zero, add_zero]
      have hbc2i : boxContent (rowP 2) ⟨i.1 + 1, by omega⟩ -
          boxContent (rowP 2) ⟨i.1, by omega⟩ = -δ := by
        rw [← hsw01]
        have hsc := swapEntry_contents (rowP 1) i (by
          rw [(hrowP_at 1).1, (hrowP_at 1).2.1]; exact hαβ)
        rw [hsc.1, hsc.2, ← hbc1i]; ring
      have hbc0j : boxContent (rowP 0) ⟨j.1 + 1, by omega⟩ -
          boxContent (rowP 0) ⟨j.1, by omega⟩ = δ - 1 := by
        simp only [boxContent]
        have hp1 : prefixShape (rowP 0) j.1 = incShape μ α := by
          rw [hij, prefixShape_succ (rowP 0) (by omega), hrowP_pref 0, (hrowP_at 0).1]; rfl
        have hp2 : prefixShape (rowP 0) (j.1 + 1) = incShape (incShape μ α) α := by
          rw [prefixShape_succ (rowP 0) (by omega), hp1, (hrowP_at 0).2.2.1]; rfl
        rw [hp1, hp2, (hrowP_at 0).2.2.1, (hrowP_at 0).2.2.2]; dsimp [triple]
        simp only [incShape, ↓reduceIte, if_neg hαβ.symm, add_zero]
        dsimp [δ]; ring
      have hbc1j : boxContent (rowP 1) ⟨j.1 + 1, by omega⟩ -
          boxContent (rowP 1) ⟨j.1, by omega⟩ = -(δ - 1) := by
        rw [← hsw12]
        have hsc := swapEntry_contents (rowP 0) j (by
          rw [(hrowP_at 0).2.2.1, (hrowP_at 0).2.2.2]; exact hαβ)
        rw [hsc.1, hsc.2, ← hbc0j]; ring
      -- Helper for a 1-fixed + 2-swapped operator:
      have step2 : ∀ (idx : Fin (n - 1)) (x0 x1 x2 : Fin 3) (ca cb : ℂ)
          (N : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)),
          (∀ x : Fin 3, x = x0 ∨ x = x1 ∨ x = x2) →
          (∀ (g : Fin 3 → ℂ) (u : KRTableau lam), embP g u =
            (if u.1 = rowP x0 then g x0 else 0) +
            (if u.1 = rowP x1 then g x1 else 0) +
            (if u.1 = rowP x2 then g x2 else 0)) →
          x1 ≠ x2 →
          rowP x0 ⟨idx.1, by omega⟩ = rowP x0 ⟨idx.1 + 1, by omega⟩ →
          rowP x1 ⟨idx.1, by omega⟩ ≠ rowP x1 ⟨idx.1 + 1, by omega⟩ →
          swapEntry (rowP x1) idx = rowP x2 →
          ca = axialCoeff q (boxContent (rowP x1) ⟨idx.1 + 1, by omega⟩ -
            boxContent (rowP x1) ⟨idx.1, by omega⟩) →
          cb = axialCoeff q (boxContent (rowP x2) ⟨idx.1 + 1, by omega⟩ -
            boxContent (rowP x2) ⟨idx.1, by omega⟩) →
          (∀ f : Fin 3 → ℂ, N f x0 = q * f x0 ∧
            N f x1 = ca * f x1 + (1 + cb) * f x2 ∧
            N f x2 = (1 + ca) * f x1 + cb * f x2) →
          ∀ f, AdmP f → AdmP (N f) ∧ wenzlGenOp q lam idx (embP f) = embP (N f) := by
        intro idx x0 x1 x2 ca cb N hmem3 hsum h12 heq0 hne1 hsw12' hca hcb hN f hf
        have hsw21' : swapEntry (rowP x2) idx = rowP x1 := by rw [← hsw12', swapEntry_self]
        have hne2 : rowP x2 ⟨idx.1, by omega⟩ ≠ rowP x2 ⟨idx.1 + 1, by omega⟩ := fun hc =>
          h12 (hrowP_inj (hsw21'.symm.trans ((swapEntry_eq_self_iff _ idx).mpr hc)))
        have hvan12 : IsKRTableau lam (rowP x1) → ¬IsKRTableau lam (rowP x2) → ca = -1 := by
          intro h1 h2
          rcases (axialDist_properties hk hr ⟨rowP x1, h1⟩ idx).2.2.2 hne1 (hsw12' ▸ h2) with e | e
          · rw [hca, e]; exact axialCoeff_neg_one hq1
          · rw [hca, e]; exact axialCoeff_r_sub_one hq (by omega)
        have hvan21 : IsKRTableau lam (rowP x2) → ¬IsKRTableau lam (rowP x1) → cb = -1 := by
          intro h2 h1
          rcases (axialDist_properties hk hr ⟨rowP x2, h2⟩ idx).2.2.2 hne2 (hsw21' ▸ h1) with e | e
          · rw [hcb, e]; exact axialCoeff_neg_one hq1
          · rw [hcb, e]; exact axialCoeff_r_sub_one hq (by omega)
        have hadm : AdmP (N f) := by
          intro x hnot
          rcases hmem3 x with hx | hx | hx <;> subst x
          · rw [(hN f).1, hf x0 hnot, mul_zero]
          · rw [(hN f).2.1, hf x1 hnot, mul_zero, zero_add]
            by_cases h2 : IsKRTableau lam (rowP x2)
            · rw [hvan21 h2 hnot]; ring
            · rw [hf x2 h2, mul_zero]
          · rw [(hN f).2.2, hf x2 hnot, mul_zero, add_zero]
            by_cases h1 : IsKRTableau lam (rowP x1)
            · rw [hvan12 h1 hnot]; ring
            · rw [hf x1 h1, mul_zero]
        refine ⟨hadm, ?_⟩
        have hemb_eq : ∀ g : Fin 3 → ℂ, embP g =
            (if h : IsKRTableau lam (rowP x0) then g x0 • tBasis ⟨rowP x0, h⟩ else 0) +
            (if h : IsKRTableau lam (rowP x1) then g x1 • tBasis ⟨rowP x1, h⟩ else 0) +
            (if h : IsKRTableau lam (rowP x2) then g x2 • tBasis ⟨rowP x2, h⟩ else 0) := by
          intro g; ext u
          have h1 : ∀ y : Fin 3,
              (if h : IsKRTableau lam (rowP y) then g y • tBasis ⟨rowP y, h⟩
               else (0 : KRModule lam)) u =
              if u.1 = rowP y then g y else 0 := fun y => by
            by_cases hy : IsKRTableau lam (rowP y)
            · rw [dif_pos hy, Pi.smul_apply, smul_eq_mul,
                tBasis_apply (⟨rowP y, hy⟩ : KRTableau lam) u]
              by_cases hu : u.1 = rowP y
              · have hu' : u = (⟨rowP y, hy⟩ : KRTableau lam) := Subtype.ext hu
                rw [if_pos hu, if_pos hu', mul_one]
              · have hu' : u ≠ (⟨rowP y, hy⟩ : KRTableau lam) :=
                  fun hc => hu (congrArg Subtype.val hc)
                rw [if_neg hu, if_neg hu', mul_zero]
            · rw [dif_neg hy, Pi.zero_apply,
                if_neg (fun hc : u.1 = rowP y => hy (hc ▸ u.2))]
          rw [hsum g u, Pi.add_apply, Pi.add_apply, h1, h1, h1]
        rw [hemb_eq f, hemb_eq (N f), map_add, map_add, (hN f).1, (hN f).2.1, (hN f).2.2]
        have hp0 : wenzlGenOp q lam idx
            (if h : IsKRTableau lam (rowP x0) then f x0 • tBasis ⟨rowP x0, h⟩ else 0) =
            if h : IsKRTableau lam (rowP x0) then (q * f x0) • tBasis ⟨rowP x0, h⟩ else 0 := by
          split_ifs with h
          · rw [map_smul, (wenzlGenOp_cases hk hr hq idx ⟨rowP x0, h⟩).1 heq0, smul_smul, mul_comm]
          · exact map_zero _
        rw [hp0, add_assoc, add_assoc]; congr 1
        by_cases h1 : IsKRTableau lam (rowP x1) <;> by_cases h2 : IsKRTableau lam (rowP x2)
        · simp only [h1, h2, ↓reduceDIte, map_smul,
            ((wenzlGenOp_cases hk hr hq idx ⟨rowP x1, h1⟩).2 hne1).1 ⟨rowP x2, h2⟩ hsw12'.symm,
            ((wenzlGenOp_cases hk hr hq idx ⟨rowP x2, h2⟩).2 hne2).1 ⟨rowP x1, h1⟩ hsw21'.symm,
            ← hca, ← hcb, smul_add, smul_smul, add_smul]
          ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [h1, h2, ↓reduceDIte, map_smul, map_zero,
            ((wenzlGenOp_cases hk hr hq idx ⟨rowP x1, h1⟩).2 hne1).2 (hsw12' ▸ h2),
            hvan12 h1 h2, hf x2 h2, mul_zero, add_zero, neg_one_mul, smul_neg, neg_smul]
        · simp only [h1, h2, ↓reduceDIte, map_smul, map_zero,
            ((wenzlGenOp_cases hk hr hq idx ⟨rowP x2, h2⟩).2 hne2).2 (hsw21' ▸ h1),
            hvan21 h2 h1, hf x1 h1, mul_zero, zero_add, neg_one_mul, smul_neg, neg_smul]
        · simp [h1, h2]
      have hinter0 : ∀ f, AdmP f → AdmP (N0 f) ∧ wenzlGenOp q lam i (embP f) = embP (N0 f) :=
        step2 i 0 1 2 a1 b1 N0
          (fun x => by fin_cases x <;> simp)
          (fun _ _ => rfl)
          (by omega)
          (by rw [(hrowP_at 0).1, (hrowP_at 0).2.1]; rfl)
          (by rw [(hrowP_at 1).1, (hrowP_at 1).2.1]; exact hαβ)
          hsw01 (by rw [hbc1i]) (by rw [hbc2i]) (fun _ => ⟨rfl, rfl, rfl⟩)
      have hinter1 : ∀ f, AdmP f → AdmP (N1 f) ∧ wenzlGenOp q lam j (embP f) = embP (N1 f) :=
        step2 j 2 0 1 a0 b0 N1
          (fun x => by fin_cases x <;> simp)
          (fun g u => by dsimp only [embP, LinearMap.coe_mk, AddHom.coe_mk]; ring)
          (by omega)
          (by rw [(hrowP_at 2).2.2.1, (hrowP_at 2).2.2.2]; rfl)
          (by rw [(hrowP_at 0).2.2.1, (hrowP_at 0).2.2.2]; exact hαβ)
          hsw12 (by rw [hbc0j]) (by rw [hbc1j]) (fun _ => ⟨rfl, rfl, rfl⟩)
      obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, rowP x0 = t.1 := by
        rcases hmem with h | h | h
        · rcases Prod.mk.inj h with ⟨e0, h'⟩; rcases Prod.mk.inj h' with ⟨e1, e2⟩
          refine ⟨0, funext fun s => ?_⟩
          simp only [rowP, triple]; split_ifs with a b c
          · rw [show s = p0 from Fin.ext a]; exact e0.symm
          · rw [show s = p1 from Fin.ext b]; exact e1.symm
          · rw [show s = p2 from Fin.ext c]; exact e2.symm
          · rfl
        · rcases Prod.mk.inj h with ⟨e0, h'⟩; rcases Prod.mk.inj h' with ⟨e1, e2⟩
          refine ⟨1, funext fun s => ?_⟩
          simp only [rowP, triple]; split_ifs with a b c
          · rw [show s = p0 from Fin.ext a]; exact e0.symm
          · rw [show s = p1 from Fin.ext b]; exact e1.symm
          · rw [show s = p2 from Fin.ext c]; exact e2.symm
          · rfl
        · rcases Prod.mk.inj h with ⟨e0, h'⟩; rcases Prod.mk.inj h' with ⟨e1, e2⟩
          refine ⟨2, funext fun s => ?_⟩
          simp only [rowP, triple]; split_ifs with a b c
          · rw [show s = p0 from Fin.ext a]; exact e0.symm
          · rw [show s = p1 from Fin.ext b]; exact e1.symm
          · rw [show s = p2 from Fin.ext c]; exact e2.symm
          · rfl
      let f0 : Fin 3 → ℂ := Pi.single x0 1
      have hf0_adm : AdmP f0 := fun x hnot => by
        simp only [f0, Pi.single_apply]; split_ifs with hx
        · subst hx; exact absurd (hx0.symm ▸ t.2) hnot
        · rfl
      have hemb0 : embP f0 = tBasis t := by
        ext u
        have hsum : embP f0 u = ∑ x : Fin 3, if u.1 = rowP x then f0 x else 0 := by
          rw [Fin.sum_univ_three]; rfl
        rw [hsum, Finset.sum_eq_single x0]
        · rw [tBasis_apply t u]
          have hfx0 : f0 x0 = 1 := Pi.single_eq_same x0 1
          rw [hfx0, hx0]
          by_cases hu : u = t
          · rw [if_pos (congrArg Subtype.val hu), if_pos hu]
          · rw [if_neg (fun hc => hu (Subtype.ext hc)), if_neg hu]
        · intro x _ hx; simp [f0, hx]
        · intro h; exact absurd (Finset.mem_univ x0) h
      rcases hinter0 f0 hf0_adm with ⟨ha1, he1⟩
      rcases hinter1 (N0 f0) ha1 with ⟨ha2, he2⟩
      rcases hinter0 (N1 (N0 f0)) ha2 with ⟨_, he3⟩
      rcases hinter1 f0 hf0_adm with ⟨hb1, hf1⟩
      rcases hinter0 (N1 f0) hb1 with ⟨hb2, hf2⟩
      rcases hinter1 (N0 (N1 f0)) hb2 with ⟨_, hf3⟩
      simp only [Module.End.mul_apply, ← hemb0, he1, he2, he3, hf1, hf2, hf3]
      exact congrArg embP (pair_matrix_braid hq0 δ hδq hδ1q f0)

lemma wenzlGenOp_braid {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (lam : KRDiagram k r n)
    {i j : Fin (n - 1)} (hij : j.1 = i.1 + 1) :
    wenzlGenOp q lam i * wenzlGenOp q lam j * wenzlGenOp q lam i =
      wenzlGenOp q lam j * wenzlGenOp q lam i * wenzlGenOp q lam j := by
  apply krModule_end_ext; intro t
  let p0 : Fin n := ⟨i.1, by omega⟩
  let p1 : Fin n := ⟨i.1 + 1, by omega⟩
  let p2 : Fin n := ⟨i.1 + 2, by omega⟩
  by_cases hall : t.1 p0 = t.1 p1 ∧ t.1 p1 = t.1 p2
  · have hi : wenzlGenOp q lam i (tBasis t) = q • tBasis t :=
      (wenzlGenOp_cases hk hr hq i t).1 hall.1
    have hj : wenzlGenOp q lam j (tBasis t) = q • tBasis t :=
      (wenzlGenOp_cases hk hr hq j t).1 (by
        have h0 : (⟨j.1, by omega⟩ : Fin n) = p1 := Fin.ext hij
        have h1 : (⟨j.1 + 1, by omega⟩ : Fin n) = p2 := Fin.ext (by dsimp [p2]; omega)
        rw [h0, h1]; exact hall.2)
    simp only [Module.End.mul_apply, hi, hj, map_smul]
  · by_cases hdist : t.1 p0 ≠ t.1 p1 ∧ t.1 p1 ≠ t.1 p2 ∧ t.1 p0 ≠ t.1 p2
    · exact wenzlGenOp_braid_distinct hk hr hq lam hij t hdist
    · exact wenzlGenOp_braid_pair hk hr hq lam hij t hall hdist

/-- Wenzl's irreducible `(k, r)`-representation `H_n(q) →ₐ[ℂ] End_ℂ(KRModule lam)`. -/
noncomputable def wenzlRep {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (lam : KRDiagram k r n) :
    HeckeAlgebra q n →ₐ[ℂ] Module.End ℂ (KRModule lam) :=
  heckeLift (fun i => wenzlGenOp q lam i)
    (fun i => wenzlGenOp_quad hk hr hq lam i)
    (fun _ _ hij => wenzlGenOp_braid hk hr hq lam hij)
    (fun _ _ hij => wenzlGenOp_comm lam hij)

lemma wenzlRep_gen {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (lam : KRDiagram k r n) (i : Fin (n - 1)) :
    wenzlRep hk hr hq lam (heckeGen q i) = wenzlGenOp q lam i :=
  heckeLift_gen _ _ _ _ i

/-- Fintype instance on `KRDiagram k r n` (each row length is bounded by `n`). -/
private noncomputable instance instFintypeKRDiagram (k r n : ℕ) : Fintype (KRDiagram k r n) := by
  classical
  refine Fintype.ofInjective
    (fun (lam : KRDiagram k r n) (i : Fin k) =>
      (⟨lam.1 i, Nat.lt_succ_of_le (by
        have hle := Finset.single_le_sum (f := lam.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [lam.2.2] at hle; exact hle)⟩ : Fin (n + 1)))
    fun l1 l2 h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

/-- The full `(k, r)`-quotient target algebra `∏_{lam ∈ Λ_n^{(k, r)}} End_ℂ(V_lam^{(k, r)})`. -/
abbrev KREndProd (k r n : ℕ) : Type :=
  ∀ lam : KRDiagram k r n, Module.End ℂ (KRModule lam)

noncomputable def krMap {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) : HeckeAlgebra q n →ₐ[ℂ] KREndProd k r n :=
  AlgHom.pi (wenzlRep hk hr hq)

lemma mem_krQuotientKernel_iff {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (x : HeckeAlgebra q n) :
    x ∈ krQuotientKernel q k r n ↔ krMap hk hr hq x = 0 := by
  unfold krQuotientKernel
  rw [TwoSidedIdeal.mem_mk']
  constructor
  · intro hx; funext lam
    exact hx lam (wenzlRep hk hr hq lam) (wenzlRep_gen hk hr hq lam)
  · intro hx lam ρ hρ
    have heq : ρ = wenzlRep hk hr hq lam :=
      hecke_algHom_ext fun i => (hρ i).trans (wenzlRep_gen hk hr hq lam i).symm
    rw [heq]; exact congrFun (a := lam) hx

/-! ### Jucys-Murphy spectrum, residue separation, surjectivity, and generator vanishing -/

noncomputable def jucysMurphy (q : ℂ) (n : ℕ) : ℕ → HeckeAlgebra q n
  | 0 => 1
  | s + 1 =>
      if h : s + 1 < n then
        q⁻¹ • (heckeGen q ⟨s, by omega⟩ * jucysMurphy q n s * heckeGen q ⟨s, by omega⟩)
      else 1

lemma wenzlRep_jucysMurphy {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (lam : KRDiagram k r n) :
    ∀ (s : ℕ) (hs : s < n) (t : KRTableau lam),
      wenzlRep hk hr hq lam (jucysMurphy q n s) (tBasis t) =
        (q ^ boxContent t.1 ⟨s, hs⟩) • tBasis t
  | 0, hs, t => by
    have hc0 : boxContent t.1 ⟨0, hs⟩ = 0 := by
      have h0 : t.1 ⟨0, hs⟩ = ⟨0, by omega⟩ := by
        by_contra hne
        have hpos : 0 < (t.1 ⟨0, hs⟩).1 := by
          have : t.1 ⟨0, hs⟩ ≠ ⟨0, by omega⟩ := hne
          exact Nat.pos_of_ne_zero fun hc => this (Fin.ext hc)
        have h1 := (t.2.1 1 (by omega)).1
          (show (⟨0, by omega⟩ : Fin k) ≤ t.1 ⟨0, hs⟩ from Fin.le_def.mpr (Nat.zero_le _))
        rw [prefixShape_succ t.1 hs, prefixShape_zero] at h1
        change 0 + (if t.1 ⟨0, hs⟩ = t.1 ⟨0, hs⟩ then 1 else 0) ≤
          0 + (if (⟨0, by omega⟩ : Fin k) = t.1 ⟨0, hs⟩ then 1 else 0) at h1
        rw [if_pos rfl, if_neg (Ne.symm hne)] at h1; omega
      simp [boxContent, prefixShape_zero, h0]
    simp [jucysMurphy, hc0]
  | s + 1, hs, t => by
    have hq0 := primRoot_ne_zero hq (by omega)
    have ih := wenzlRep_jucysMurphy hk hr hq lam s (by omega)
    let idx : Fin (n - 1) := ⟨s, by omega⟩
    simp only [jucysMurphy, hs, ↓reduceDIte, map_smul, map_mul, LinearMap.smul_apply,
      Module.End.mul_apply, wenzlRep_gen]
    have hc := wenzlGenOp_cases hk hr hq idx t
    set c0 := boxContent t.1 ⟨s, by omega⟩
    set c1 := boxContent t.1 ⟨s + 1, hs⟩
    set d := c1 - c0
    have hprops := axialDist_properties hk hr t idx
    by_cases heq : t.1 ⟨s, by omega⟩ = t.1 ⟨s + 1, hs⟩
    · have hd1 : c1 = c0 + 1 := by
        have h1 : c1 - c0 = 1 := hprops.2.1 heq; omega
      have hts : wenzlGenOp q lam idx (tBasis t) = q • tBasis t := hc.1 heq
      rw [hts, map_smul, ih t, map_smul, map_smul, hts, smul_smul, smul_smul, smul_smul, hd1,
        zpow_add₀ hq0, zpow_one]
      congr 1; field_simp [hq0]; ring
    · by_cases hsw : IsKRTableau lam (swapEntry t.1 idx)
      · let u : KRTableau lam := ⟨swapEntry t.1 idx, hsw⟩
        have htu := (hc.2 heq).1 u rfl
        have hne_u : u.1 ⟨s, by omega⟩ ≠ u.1 ⟨s + 1, hs⟩ := by
          intro hc; apply heq
          exact (swapEntry_apply_right t.1 idx).symm.trans
            (hc.symm.trans (swapEntry_apply_left t.1 idx))
        have hut := ((wenzlGenOp_cases hk hr hq idx u).2 hne_u).1 t (swapEntry_self t.1 idx).symm
        have hsc := swapEntry_contents t.1 idx heq
        have hcu : boxContent u.1 ⟨s, by omega⟩ = c1 := hsc.1
        have hdu : boxContent u.1 ⟨s + 1, hs⟩ - boxContent u.1 ⟨s, by omega⟩ = -d := by
          dsimp [u, d, c0, c1]; rw [hsc.1, hsc.2]; ring
        rw [hdu] at hut
        rw [htu, map_add, map_smul, map_smul, ih t, ih u, hcu,
          map_add, map_smul, map_smul, map_smul, map_smul, htu, hut]
        simp only [smul_add, smul_smul]
        have hqd : q ^ d ≠ 1 :=
          primRoot_zpow_ne_one hq ⟨hprops.1.1, lt_of_le_of_lt hprops.1.2 (by omega)⟩
        have hc1_pow : q ^ c1 = q ^ c0 * q ^ d := by
          rw [← zpow_add₀ hq0]; congr 1; dsimp [d]; omega
        -- Off-diagonal cancellation `a_d + q^d * a_{-d} = 0`!
        have hoff : axialCoeff q d + q ^ d * axialCoeff q (-d) = 0 := by
          unfold axialCoeff; simp only [neg_neg, zpow_neg]
          have h1 : 1 - (q ^ d)⁻¹ ≠ 0 := fun h => hqd (inv_eq_one.mp (sub_eq_zero.mp h).symm)
          have h2 : 1 - q ^ d ≠ 0 := sub_ne_zero.mpr hqd.symm
          field_simp [h1, h2, zpow_ne_zero d hq0]; ring
        have hprod := axialCoeff_off_prod hq0 hqd
        have hdiag : q⁻¹ * (axialCoeff q d * (q ^ c0 * axialCoeff q d) +
            (1 + axialCoeff q d) * (q ^ c1 * (1 + axialCoeff q (-d)))) = q ^ c1 := by
          rw [hc1_pow]
          have hstep : axialCoeff q d * (q ^ c0 * axialCoeff q d) +
              (1 + axialCoeff q d) * (q ^ c0 * q ^ d * (1 + axialCoeff q (-d))) =
              q * (q ^ c0 * q ^ d) := by
            linear_combination q ^ c0 * q ^ d * hprod + q ^ c0 * axialCoeff q d * hoff
          rw [hstep, inv_mul_cancel_left₀ hq0]
        have hoff2 : q⁻¹ * (axialCoeff q d * (q ^ c0 * (1 + axialCoeff q d)) +
            (1 + axialCoeff q d) * (q ^ c1 * axialCoeff q (-d))) = 0 := by
          rw [hc1_pow]
          linear_combination q⁻¹ * q ^ c0 * (1 + axialCoeff q d) * hoff
        ext v; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination hdiag * tBasis t v + hoff2 * tBasis u v
      · have htn : wenzlGenOp q lam idx (tBasis t) = -tBasis t := (hc.2 heq).2 hsw
        rw [htn, map_neg, ih t, map_neg, map_smul, htn]
        simp only [smul_neg, neg_neg, smul_smul]
        congr 1
        have hqd : q ^ d = q⁻¹ := by
          rcases hprops.2.2.2 heq hsw with hm1 | hrm1
          · dsimp only [d]; rw [hm1, zpow_neg_one]
          · dsimp only [d]; rw [hrm1, zpow_sub₀ hq0, zpow_natCast, hq.pow_eq_one, zpow_one, one_div]
        have hc1_eq : c1 = c0 + d := by dsimp [d]; ring
        rw [hc1_eq, zpow_add₀ hq0, hqd, mul_comm]

/-- Joint Jucys-Murphy eigenvalue tuples separate all pairs `(lam, t)`! -/
lemma krTableau_eq_of_residues {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r)
    {lam1 lam2 : KRDiagram k r n} (t1 : KRTableau lam1) (t2 : KRTableau lam2)
    (hres : ∀ s : Fin n, q ^ boxContent t1.1 s = q ^ boxContent t2.1 s) :
    t1.1 = t2.1 ∧ lam1 = lam2 := by
  have hrow : ∀ m ≤ n, ∀ s : Fin n, s.1 < m → t1.1 s = t2.1 s := by
    intro m hm
    induction m with
    | zero => intro s hs; omega
    | succ m ih =>
      intro s hs
      by_cases hlt : s.1 < m
      · exact ih (by omega) s hlt
      · have hsm : s.1 = m := by omega
        have hpref : prefixShape t1.1 m = prefixShape t2.1 m := by
          funext a; simp only [prefixShape]
          refine Finset.card_bij (fun x _ => x)
            (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact ⟨hx.1, (ih (by omega) x hx.1).symm.trans hx.2⟩)
            (fun _ _ _ _ h => h)
            (fun x hx => ⟨x, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact ⟨hx.1, (ih (by omega) x hx.1).trans hx.2⟩, rfl⟩)
        have hqeq := hres s
        simp only [boxContent, hsm, hpref] at hqeq
        set μ := prefixShape t2.1 m
        have hμ := t2.2.1 m (by omega)
        by_contra hne
        have hq0 := primRoot_ne_zero hq (by omega)
        have hdvd := (primRoot_zpow_eq_iff hq hq0 _ _).mp hqeq
        set a1 := t1.1 s; set a2 := t2.1 s
        set diff : ℤ := ((μ a1 : ℤ) - a1.1) - ((μ a2 : ℤ) - a2.1)
        have hbds : 1 ≤ |diff| ∧ |diff| ≤ (r : ℤ) - 1 := by
          have hw1 : μ a1 - μ a2 ≤ r - k := hμ.2 a1 a2
          have hw2 : μ a2 - μ a1 ≤ r - k := hμ.2 a2 a1
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have : μ a2 ≤ μ a1 := hμ.1 h1.le
            have h1' : a1.1 < a2.1 := h1; have : a1.1 < k := a1.2; have : a2.1 < k := a2.2
            have hd : diff = (μ a1 : ℤ) - a1.1 - ((μ a2 : ℤ) - a2.1) := rfl
            rw [hd, abs_of_pos (by omega)]; omega
          · have : μ a1 ≤ μ a2 := hμ.1 h2.le
            have h2' : a2.1 < a1.1 := h2; have : a1.1 < k := a1.2; have : a2.1 < k := a2.2
            have hd : diff = (μ a1 : ℤ) - a1.1 - ((μ a2 : ℤ) - a2.1) := rfl
            rw [hd, abs_of_neg (by omega)]; omega
        have := Int.le_of_dvd (by omega) (int_dvd_abs hdvd)
        omega
  have heq : t1.1 = t2.1 := funext fun s => hrow n le_rfl s s.2
  exact ⟨heq, Subtype.ext (t1.2.2.symm.trans ((congrArg (prefixShape · n) heq).trans t2.2.2))⟩

/-- Matrix unit `E_{s, t}^lam` inside `KREndProd k r n`. -/
noncomputable def krMatUnit {k r n : ℕ} (lam : KRDiagram k r n)
    (s t : KRTableau lam) : KREndProd k r n :=
  letI : DecidableEq (KRDiagram k r n) := Classical.decEq _
  Pi.single lam
    { toFun := fun v => v t • tBasis s
      map_add' := fun v w => by simp [add_smul]
      map_smul' := fun c v => by simp [smul_smul] }

lemma krMap_surjective {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) : Function.Surjective (krMap hk hr hq (n := n)) := by
  classical
  -- Step 1: every diagonal idempotent `krMatUnit lam t t` lies in the range of `krMap`!
  let Idx : Type := Σ lam : KRDiagram k r n, KRTableau lam
  have hdiag : ∀ (lam : KRDiagram k r n) (t : KRTableau lam),
      ∃ p : HeckeAlgebra q n, krMap hk hr hq p = krMatUnit lam t t := by
    intro lam t
    -- For each `(lam', t') ≠ (lam, t)`, pick `s` with `q^{c_s(t)} ≠ q^{c_s(t')}` and multiply!
    let factor : Idx → HeckeAlgebra q n := fun p =>
      if h : p = ⟨lam, t⟩ then 1
      else
        have hex : ∃ s : Fin n, q ^ boxContent t.1 s ≠ q ^ boxContent p.2.1 s := by
          by_contra hall; push Not at hall
          rcases krTableau_eq_of_residues hk hr hq t p.2 hall with ⟨ht, hlam⟩
          subst hlam; exact h (Sigma.ext rfl (heq_of_eq (Subtype.ext ht.symm)))
        let s := Classical.choose hex
        let c1 := q ^ boxContent t.1 s
        let c2 := q ^ boxContent p.2.1 s
        ((c1 - c2)⁻¹) • (jucysMurphy q n s.1 - algebraMap ℂ (HeckeAlgebra q n) c2)
    have hfac_self : ∀ p : Idx,
        wenzlRep hk hr hq lam (factor p) (tBasis t) = tBasis t := fun p => by
      dsimp only [factor]
      by_cases hp : p = ⟨lam, t⟩
      · simp [hp]
      · simp only [hp, ↓reduceDIte]
        have hex : ∃ s : Fin n, q ^ boxContent t.1 s ≠ q ^ boxContent p.2.1 s := by
          by_contra hall; push Not at hall
          rcases krTableau_eq_of_residues hk hr hq t p.2 hall with ⟨ht, hlam⟩
          subst hlam; exact hp (Sigma.ext rfl (heq_of_eq (Subtype.ext ht.symm)))
        set s := Classical.choose hex
        have hs : q ^ boxContent t.1 s ≠ q ^ boxContent p.2.1 s := Classical.choose_spec hex
        change wenzlRep hk hr hq lam
          ((q ^ boxContent t.1 s - q ^ boxContent p.2.1 s)⁻¹ •
            (jucysMurphy q n s.1 - algebraMap ℂ _ (q ^ boxContent p.2.1 s))) (tBasis t) = tBasis t
        rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
          wenzlRep_jucysMurphy hk hr hq lam s.1 s.2 t, AlgHom.commutes,
          Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
          ← _root_.sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hs), one_smul]
    have hfac_eig : ∀ (p q' : Idx),
        ∃ z : ℂ, wenzlRep hk hr hq q'.1 (factor p) (tBasis q'.2) = z • tBasis q'.2 ∧
          (p ≠ ⟨lam, t⟩ → q' = p → z = 0) := fun p q' => by
      dsimp only [factor]
      by_cases hp : p = ⟨lam, t⟩
      · exact ⟨1, by simp [hp], fun h => absurd hp h⟩
      · simp only [hp, ↓reduceDIte]
        have hex : ∃ s : Fin n, q ^ boxContent t.1 s ≠ q ^ boxContent p.2.1 s := by
          by_contra hall; push Not at hall
          rcases krTableau_eq_of_residues hk hr hq t p.2 hall with ⟨ht, hlam⟩
          subst hlam; exact hp (Sigma.ext rfl (heq_of_eq (Subtype.ext ht.symm)))
        set s := Classical.choose hex
        refine ⟨(q ^ boxContent t.1 s - q ^ boxContent p.2.1 s)⁻¹ *
            (q ^ boxContent q'.2.1 s - q ^ boxContent p.2.1 s), ?_, fun _ hqp => ?_⟩
        · rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
            wenzlRep_jucysMurphy hk hr hq q'.1 s.1 s.2 q'.2, AlgHom.commutes,
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
            ← _root_.sub_smul, smul_smul]
        · subst hqp; simp
    let prodList : List Idx → HeckeAlgebra q n := fun L => (L.map factor).prod
    have hlist_self : ∀ L : List Idx,
        wenzlRep hk hr hq lam (prodList L) (tBasis t) = tBasis t := fun L => by
      induction L with
      | nil => simp [prodList]
      | cons p L ih =>
        simp only [prodList, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
        rw [ih, hfac_self p]
    have hlist_other : ∀ (q' : Idx) (L : List Idx), q' ≠ ⟨lam, t⟩ → q' ∈ L →
        wenzlRep hk hr hq q'.1 (prodList L) (tBasis q'.2) = 0 := by
      intro q' L hne hmem
      induction L with
      | nil => cases hmem
      | cons p L ih =>
        simp only [prodList, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
        rcases List.mem_cons.mp hmem with rfl | hL
        · have htail : ∀ M : List Idx,
              ∃ z : ℂ, wenzlRep hk hr hq q'.1 (prodList M) (tBasis q'.2) = z • tBasis q'.2 := by
            intro M; induction M with
            | nil => exact ⟨1, by simp [prodList]⟩
            | cons a M ihM =>
              rcases ihM with ⟨z1, hz1⟩
              rcases hfac_eig a q' with ⟨z2, hz2, _⟩
              exact ⟨z1 * z2, by
                simp only [prodList, List.map_cons, List.prod_cons, map_mul,
                  Module.End.mul_apply, hz1, map_smul, hz2, smul_smul]⟩
          rcases htail L with ⟨z1, hz1⟩
          rcases hfac_eig q' q' with ⟨z2, hz2, hz0⟩
          rw [hz1, map_smul, hz2, hz0 hne rfl, zero_smul, smul_zero]
        · rw [ih hL, map_zero]
    let allL : List Idx := (Finset.univ : Finset Idx).toList
    refine ⟨prodList allL, funext fun lam' => krModule_end_ext fun t' => ?_⟩
    change wenzlRep hk hr hq lam' (prodList allL) (tBasis t') =
      krMatUnit lam t t lam' (tBasis t')
    by_cases heq : (⟨lam', t'⟩ : Idx) = ⟨lam, t⟩
    · rcases Sigma.mk.inj heq with ⟨rfl, ht'⟩
      rcases eq_of_heq ht' with rfl
      rw [hlist_self allL]
      simp [krMatUnit, tBasis]
    · rw [hlist_other ⟨lam', t'⟩ allL heq (Finset.mem_toList.mpr (Finset.mem_univ _))]
      by_cases hl : lam' = lam
      · subst hl
        have hne_t : t' ≠ t := fun hc => heq (by rw [hc])
        have h0 : tBasis t' t = 0 := by simp [tBasis, hne_t]
        simp [krMatUnit, h0]
      · simp [krMatUnit, Pi.single_eq_of_ne hl]
  -- Step 2: every off-diagonal `krMatUnit lam s t` lies in `range (krMap)` by `swapConn_all`!
  have hunit : ∀ (lam : KRDiagram k r n) (s t : KRTableau lam),
      ∃ x : HeckeAlgebra q n, krMap hk hr hq x = krMatUnit lam s t := by
    intro lam s t
    have hconn := swapConn_all hk hr t s
    induction hconn with
    | refl u => exact hdiag lam u
    | @step u w v i hw hne _ ih =>
      rcases ih with ⟨xw, hxw⟩
      rcases hdiag lam u with ⟨pu, hpu⟩
      rcases hdiag lam w with ⟨pw, hpw⟩
      have hne_i : u.1 ⟨i.1, by omega⟩ ≠ u.1 ⟨i.1 + 1, by omega⟩ := fun hc =>
        hne ((swapEntry_eq_self_iff u.1 i).mpr hc ▸ hw.symm)
      have hsw_adm : IsKRTableau lam (swapEntry u.1 i) := hw ▸ w.2
      set d := boxContent u.1 ⟨i.1 + 1, by omega⟩ - boxContent u.1 ⟨i.1, by omega⟩
      have hd2 := ((axialDist_properties hk hr u i).2.2.1 hne_i).mp hsw_adm
      have h1a : 1 + axialCoeff q d ≠ 0 :=
        one_add_axialCoeff_ne_zero hq (by omega) hd2.1 hd2.2
      let step_wu : HeckeAlgebra q n := (1 + axialCoeff q d)⁻¹ • (pw * heckeGen q i * pu)
      have hstep : krMap hk hr hq step_wu = krMatUnit lam w u := by
        simp only [step_wu, map_smul, map_mul, hpw, hpu]
        funext lam'; apply krModule_end_ext; intro z
        simp only [Pi.smul_apply, Pi.mul_apply, LinearMap.smul_apply, Module.End.mul_apply]
        by_cases hl : lam' = lam
        · subst hl
          simp only [krMatUnit, Pi.single_eq_same, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hzu : z = u
          · subst hzu
            have hzz : tBasis z z = 1 := by simp [tBasis]
            rw [hzz, one_smul]
            have hact : wenzlGenOp q lam' i (tBasis z) =
                axialCoeff q d • tBasis z + (1 + axialCoeff q d) • tBasis w :=
              ((wenzlGenOp_cases hk hr hq i z).2 hne_i).1 w hw
            have hrep : (krMap hk hr hq (heckeGen q i) lam') (tBasis z) =
                wenzlGenOp q lam' i (tBasis z) := by simp [krMap, wenzlRep_gen]
            rw [hrep, hact]
            have hzw : w ≠ z := fun hc => hne (congrArg Subtype.val hc.symm)
            simp [tBasis, hzw, smul_smul, inv_mul_cancel₀ h1a]
          · have h0 : tBasis z u = 0 := by simp [tBasis, hzu]
            simp [h0]
        · simp [krMatUnit, Pi.single_eq_of_ne hl]
      refine ⟨xw * step_wu, ?_⟩
      rw [map_mul, hxw, hstep]
      funext lam'; apply krModule_end_ext; intro z
      simp only [Pi.mul_apply, Module.End.mul_apply]
      by_cases hl : lam' = lam
      · subst hl; simp [krMatUnit, tBasis]
      · simp [krMatUnit, Pi.single_eq_of_ne hl]
  -- Step 3: span all of `KREndProd k r n` by linear combinations of `krMatUnit lam s t`!
  intro F
  let x : HeckeAlgebra q n :=
    ∑ lam : KRDiagram k r n, ∑ s : KRTableau lam, ∑ t : KRTableau lam,
      (F lam (tBasis t) s) • Classical.choose (hunit lam s t)
  refine ⟨x, ?_⟩
  simp only [x, map_sum, map_smul]
  have hspec : ∀ lam s t, krMap hk hr hq (Classical.choose (hunit lam s t)) = krMatUnit lam s t :=
    fun lam s t => Classical.choose_spec (hunit lam s t)
  simp_rw [hspec]
  funext lam; apply krModule_end_ext; intro z
  simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single lam]
  · ext u
    simp only [krMatUnit, Pi.single_eq_same, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, tBasis, Pi.single_apply]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single z]
      · simp
      · intro t _ htz; rw [if_neg htz, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ z) h
    · intro s _ hsu; exact Finset.sum_eq_zero fun t _ => by simp [hsu.symm]
    · intro h; exact absurd (Finset.mem_univ u) h
  · intro lam' _ hne; simp [krMatUnit, Pi.single_eq_of_ne hne.symm]
  · intro h; exact absurd (Finset.mem_univ lam) h

/-- Both generators `rowProjector q (r - k + 1)` and `colProjector q (k + 1)` lie in
`krQuotientKernel q k r n`. -/
lemma twoProjectorGenerators_subset_kernel {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) :
    twoProjectorGenerators q k r n ⊆ (krQuotientKernel q k r n : Set (HeckeAlgebra q n)) := by
  have hq0 := primRoot_ne_zero hq (by omega)
  rintro x (⟨hm, rfl⟩ | ⟨hm, rfl⟩)
  · -- `1`-row projector of length `m = r - k + 1`:
    rw [SetLike.mem_coe, mem_krQuotientKernel_iff hk hr hq]
    funext lam; apply krModule_end_ext; intro t0
    change wenzlRep hk hr hq lam (heckeIncl q hm (rowProjector q (r - k + 1))) (tBasis t0) = 0
    set m := r - k + 1
    set v := wenzlRep hk hr hq lam (heckeIncl q hm (rowSymSum q m)) (tBasis t0)
    suffices hv0 : v = 0 by
      rw [rowProjector, map_smul, map_smul, LinearMap.smul_apply]; exact smul_eq_zero_of_right _ hv0
    have heig : ∀ i : Fin (m - 1),
        wenzlRep hk hr hq lam (heckeGen q ⟨i.1, by omega⟩) v = q • v := fun i => by
      dsimp only [v]
      have hgi : heckeGen q (⟨i.1, by omega⟩ : Fin (n - 1)) = heckeIncl q hm (heckeGen q i) := by
        simp [heckeIncl_gen]
      rw [hgi, ← Module.End.mul_apply, ← map_mul, ← map_mul, heckeGen_mul_rowSymSum,
        map_smul, map_smul, LinearMap.smul_apply]
    have hjm : ∀ (s : ℕ) (hs : s < m),
        wenzlRep hk hr hq lam (jucysMurphy q n s) v = (q ^ (s : ℤ)) • v := by
      intro s hs; induction s with
      | zero => simp [jucysMurphy]
      | succ s ih =>
        have hlt : s + 1 < n := by omega
        simp only [jucysMurphy, hlt, ↓reduceDIte, map_smul, map_mul, LinearMap.smul_apply,
          Module.End.mul_apply]
        rw [heig ⟨s, by omega⟩, map_smul, ih (by omega), map_smul, map_smul,
          heig ⟨s, by omega⟩, smul_smul, smul_smul, smul_smul]
        congr 1
        push_cast; rw [zpow_add₀ hq0, zpow_one]; field_simp [hq0]
    by_contra hne
    obtain ⟨t, ht⟩ : ∃ t : KRTableau lam, v t ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    -- Compare coordinate `t` of `wenzlRep (jucysMurphy s) v` to deduce `q^{c_s(t)} = q^s`!
    have hjm_coord : ∀ (s : ℕ) (hs : s < m), q ^ boxContent t.1 ⟨s, by omega⟩ = q ^ (s : ℤ) := by
      classical
      intro s hs
      have hv_exp : v = ∑ u : KRTableau lam, v u • tBasis u := by
        ext w; simp [tBasis, Pi.single_apply]
      have h1 := congrFun (hjm s hs) t
      have hL : (wenzlRep hk hr hq lam (jucysMurphy q n s) v) t =
          v t * q ^ boxContent t.1 ⟨s, by omega⟩ := by
        conv_lhs => rw [hv_exp, map_sum]
        rw [Finset.sum_apply, Finset.sum_eq_single t
          (fun u _ hut => by
            rw [map_smul, wenzlRep_jucysMurphy hk hr hq lam s (by omega) u]
            simp [tBasis, hut.symm])
          (fun h => absurd (Finset.mem_univ t) h)]
        rw [map_smul, wenzlRep_jucysMurphy hk hr hq lam s (by omega) t]
        simp [tBasis]
      have hR : ((q ^ (s : ℤ)) • v) t = q ^ (s : ℤ) * v t := rfl
      rw [hL, hR] at h1
      exact mul_left_cancel₀ ht (by linear_combination h1)
    let f0 : Fin k := ⟨0, by omega⟩
    let fk : Fin k := ⟨k - 1, by omega⟩
    have hall0 : ∀ (s : ℕ) (hs : s < m), t.1 ⟨s, lt_of_lt_of_le hs hm⟩ = f0 := by
      intro s hs
      induction s using Nat.strong_induction_on with
      | h s ih =>
        have hpref : prefixShape t.1 s = fun a => if a = f0 then s else 0 := by
          funext a; simp only [prefixShape]
          by_cases ha : a = f0
          · subst ha; simp only [↓reduceIte]
            have hset : (Finset.univ.filter fun x : Fin n => x.1 < s ∧ t.1 x = f0) =
                Finset.univ.filter fun x : Fin n => x.1 < s := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.1, fun h => ⟨h, ih x.1 h (by omega)⟩⟩
            rw [hset]
            refine (Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin s))
              (fun _ _ => Finset.mem_univ _)
              (fun a1 _ a2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
              (fun y _ => ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩,
                Fin.ext rfl⟩)).trans (Fintype.card_fin s)
          · simp only [ha, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ ⟨hx, htx⟩; exact ha (htx.symm.trans (ih x.1 hx (by omega)))
        by_contra hne0
        have hqeq := hjm_coord s hs
        have hbc0 : boxContent t.1 ⟨s, lt_of_lt_of_le hs hm⟩ =
            -((t.1 ⟨s, lt_of_lt_of_le hs hm⟩).1 : ℤ) := by
          simp [boxContent, hpref, hne0]
        rw [hbc0] at hqeq
        have hdvd := (primRoot_zpow_eq_iff hq hq0 _ _).mp hqeq.symm
        have hpos : 1 ≤ (t.1 ⟨s, lt_of_lt_of_le hs hm⟩).1 :=
          Nat.pos_of_ne_zero fun hc => hne0 (Fin.ext hc)
        have hval : (s : ℤ) - -((t.1 ⟨s, lt_of_lt_of_le hs hm⟩).1 : ℤ) =
            ((s + (t.1 ⟨s, lt_of_lt_of_le hs hm⟩).1 : ℕ) : ℤ) := by push_cast; ring
        rw [hval] at hdvd
        have hdvdN : r ∣ s + (t.1 ⟨s, by omega⟩).1 := Int.natCast_dvd_natCast.mp hdvd
        -- Note `1 ≤ s + a.1`; and from Antitone at step `s + 1`, `a.1 = 1` (since row 1 has 0)!
        have ha1 : (t.1 ⟨s, by omega⟩).1 = 1 := by
          by_contra hgt
          let f1 : Fin k := ⟨1, by omega⟩
          have hanti := (t.2.1 (s + 1) (by omega)).1
            (show f1 ≤ t.1 ⟨s, by omega⟩ from Fin.le_def.mpr (by dsimp [f1]; omega))
          rw [prefixShape_succ t.1 (by omega), hpref] at hanti
          have hf1ne : f1 ≠ t.1 ⟨s, by omega⟩ := fun hc =>
            hgt (congrArg Fin.val hc.symm)
          have hf10 : f1 ≠ f0 := fun hc => by
            have := congrArg Fin.val hc; dsimp [f1, f0] at this; omega
          dsimp only [incShape] at hanti
          rw [if_pos rfl, if_neg hne0, if_neg hf1ne, if_neg hf10] at hanti
          omega
        rw [ha1] at hdvdN
        have := Nat.le_of_dvd (by omega) hdvdN
        omega
    -- Now `prefixShape t.1 m f0 = m = r - k + 1` and `prefixShape t.1 m fk = 0`: contradiction!
    have hpm0 : prefixShape t.1 m f0 = m := by
      simp only [prefixShape]
      have hset : (Finset.univ.filter fun x : Fin n => x.1 < m ∧ t.1 x = f0) =
          Finset.univ.filter fun x : Fin n => x.1 < m := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, hall0 x.1 h⟩⟩
      rw [hset]
      exact (Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun a1 _ a2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun y _ => ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩,
          Fin.ext rfl⟩)).trans (Fintype.card_fin m)
    have hpmk : prefixShape t.1 m fk = 0 := by
      simp only [prefixShape, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ ⟨hx, htx⟩
      have := (hall0 x.1 hx).symm.trans htx
      have hv := congrArg Fin.val this; dsimp [f0, fk] at hv; omega
    have hw := (t.2.1 m hm).2 f0 fk
    rw [hpm0, hpmk] at hw; omega
  · -- `1`-column projector of length `m = k + 1`:
    rw [SetLike.mem_coe, mem_krQuotientKernel_iff hk hr hq]
    funext lam; apply krModule_end_ext; intro t0
    change wenzlRep hk hr hq lam (heckeIncl q hm (colProjector q (k + 1))) (tBasis t0) = 0
    set m := k + 1
    set v := wenzlRep hk hr hq lam (heckeIncl q hm (colAntisymSum q m)) (tBasis t0)
    suffices hv0 : v = 0 by
      rw [colProjector, map_smul, map_smul, LinearMap.smul_apply]; exact smul_eq_zero_of_right _ hv0
    have heig : ∀ i : Fin (m - 1),
        wenzlRep hk hr hq lam (heckeGen q ⟨i.1, by omega⟩) v = -v := fun i => by
      dsimp only [v]
      have hgi : heckeGen q (⟨i.1, by omega⟩ : Fin (n - 1)) = heckeIncl q hm (heckeGen q i) := by
        simp [heckeIncl_gen]
      rw [hgi, ← Module.End.mul_apply, ← map_mul, ← map_mul, heckeGen_mul_colAntisymSum hq0,
        map_neg, map_neg, LinearMap.neg_apply]
    have hjm : ∀ (s : ℕ) (hs : s < m),
        wenzlRep hk hr hq lam (jucysMurphy q n s) v = (q ^ (-(s : ℤ))) • v := by
      intro s hs; induction s with
      | zero => simp [jucysMurphy]
      | succ s ih =>
        have hlt : s + 1 < n := by omega
        simp only [jucysMurphy, hlt, ↓reduceDIte, map_smul, map_mul, LinearMap.smul_apply,
          Module.End.mul_apply]
        rw [heig ⟨s, by omega⟩, map_neg, ih (by omega), map_neg, map_smul, heig ⟨s, by omega⟩]
        simp only [smul_neg, neg_neg, smul_smul]
        congr 1
        have : -(((s + 1 : ℕ) : ℤ)) = -(s : ℤ) + (-1) := by push_cast; ring
        rw [this, zpow_add₀ hq0, zpow_neg_one, mul_comm]
    by_contra hne
    obtain ⟨t, ht⟩ : ∃ t : KRTableau lam, v t ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hjm_coord : ∀ (s : ℕ) (hs : s < m),
        q ^ boxContent t.1 ⟨s, by omega⟩ = q ^ (-(s : ℤ)) := by
      classical
      intro s hs
      have hv_exp : v = ∑ u : KRTableau lam, v u • tBasis u := by
        ext w; simp [tBasis, Pi.single_apply]
      have h1 := congrFun (hjm s hs) t
      have hL : (wenzlRep hk hr hq lam (jucysMurphy q n s) v) t =
          v t * q ^ boxContent t.1 ⟨s, by omega⟩ := by
        conv_lhs => rw [hv_exp, map_sum]
        rw [Finset.sum_apply, Finset.sum_eq_single t
          (fun u _ hut => by
            rw [map_smul, wenzlRep_jucysMurphy hk hr hq lam s (by omega) u]
            simp [tBasis, hut.symm])
          (fun h => absurd (Finset.mem_univ t) h)]
        rw [map_smul, wenzlRep_jucysMurphy hk hr hq lam s (by omega) t]
        simp [tBasis]
      have hR : ((q ^ (-(s : ℤ))) • v) t = q ^ (-(s : ℤ)) * v t := rfl
      rw [hL, hR] at h1
      exact mul_left_cancel₀ ht (by linear_combination h1)
    have hall_col : ∀ (s : ℕ) (hs : s < k), t.1 ⟨s, lt_of_lt_of_le hs (by omega)⟩ = ⟨s, hs⟩ := by
      intro s hs
      induction s using Nat.strong_induction_on with
      | h s ih =>
        have hpref : prefixShape t.1 s = fun a : Fin k => if a.1 < s then 1 else 0 := by
          funext a; simp only [prefixShape]
          by_cases ha : a.1 < s
          · rw [if_pos ha]
            have hset : (Finset.univ.filter fun x : Fin n => x.1 < s ∧ t.1 x = a) =
                {⟨a.1, by omega⟩} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              refine ⟨fun ⟨hx, htx⟩ => ?_, fun hx => by
                subst hx; exact ⟨ha, ih a.1 ha (by omega)⟩⟩
              have hv := congrArg Fin.val ((ih x.1 hx (by omega)).symm.trans htx)
              exact Fin.ext (by dsimp at hv ⊢; exact hv)
            rw [hset, Finset.card_singleton]
          · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ ⟨hx, htx⟩
            have := congrArg Fin.val ((ih x.1 hx (by omega)).symm.trans htx)
            dsimp at this; omega
        set a := t.1 ⟨s, by omega⟩
        by_cases hlt : a.1 < s
        · have hqeq := hjm_coord s (by omega)
          have hbc1 : boxContent t.1 ⟨s, lt_of_lt_of_le hs (by omega)⟩ = 1 - (a.1 : ℤ) := by
            simp [boxContent, hpref, a, hlt]
          rw [hbc1] at hqeq
          have hdvd := (primRoot_zpow_eq_iff hq hq0 _ _).mp hqeq
          have habs : 1 ≤ |(1 - (a.1 : ℤ)) - -(s : ℤ)| ∧
              |(1 - (a.1 : ℤ)) - -(s : ℤ)| < (r : ℤ) := by
            rw [abs_of_pos (by omega)]; omega
          have hle := Int.le_of_dvd (by omega) (int_dvd_abs hdvd); omega
        · by_cases hgt : s < a.1
          · have hanti := (t.2.1 (s + 1) (by omega)).1
              (show (⟨s, hs⟩ : Fin k) ≤ a from Fin.le_def.mpr hgt.le)
            rw [prefixShape_succ t.1 (by omega), hpref] at hanti
            have hne_sa : (⟨s, hs⟩ : Fin k) ≠ a := fun hc => by
              have := congrArg Fin.val hc; dsimp at this; omega
            dsimp only [incShape] at hanti
            rw [if_pos rfl, if_neg hne_sa, if_neg hlt, if_neg (Nat.lt_irrefl s)] at hanti
            omega
          · exact Fin.ext (by dsimp; omega)
    -- At `s = k`, `prefixShape t.1 k = fun _ => 1`, so `c_k(t) = 1 - a.1 ∈ [-(k-1), 1]`,
    -- impossible since `q^{1 - a.1} = q^{-k}` gives `r ∣ (k + 1 - a.1)` with `2 ≤ k + 1 - a.1 < r`.
    have hpk : prefixShape t.1 k = fun _ => 1 := by
      funext a; simp only [prefixShape]
      have hset : (Finset.univ.filter fun x : Fin n => x.1 < k ∧ t.1 x = a) =
          {⟨a.1, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hx, htx⟩ => Fin.ext (by
            have hv := congrArg Fin.val ((hall_col x.1 hx).symm.trans htx)
            dsimp at hv ⊢; exact hv),
          fun hx => by subst hx; exact ⟨a.2, hall_col a.1 a.2⟩⟩
      rw [hset, Finset.card_singleton]
    have hqk := hjm_coord k (by omega)
    simp only [boxContent, hpk, Nat.cast_one] at hqk
    have hdvd := (primRoot_zpow_eq_iff hq hq0 _ _).mp hqk
    set a := t.1 ⟨k, by omega⟩
    have ha_lt : a.1 < k := a.2
    have habs : 1 ≤ |(1 - (a.1 : ℤ)) - -(k : ℤ)| ∧
        |(1 - (a.1 : ℤ)) - -(k : ℤ)| < (r : ℤ) := by
      rw [abs_of_pos (by omega)]; omega
    have := Int.le_of_dvd (by omega) (int_dvd_abs hdvd); omega

lemma twoProjectorSpan_le_kernel {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) :
    TwoSidedIdeal.span (twoProjectorGenerators q k r n) ≤ krQuotientKernel q k r n :=
  TwoSidedIdeal.span_le.mpr (twoProjectorGenerators_subset_kernel hk hr hq)
/-! ## Section 4: Boundary common eigenvectors and shifted projector factorizations -/

lemma heckeIncl_ascGenProd (q : ℂ) {m n : ℕ} (h : m ≤ n) :
    ∀ (a len : ℕ), a + len < m →
      heckeIncl q h (ascGenProd q m a len) = ascGenProd q n a len
  | _, 0, _ => by simp [ascGenProd]
  | a, len + 1, hal => by
    have hm : a + 1 < m := by omega
    have hn : a + 1 < n := by omega
    rw [ascGenProd_succ q hm, ascGenProd_succ q hn, map_mul, heckeIncl_gen,
      heckeIncl_ascGenProd q h (a + 1) len (by omega)]

lemma heckeIncl_comp_heckeShift (q : ℂ) (d : ℕ) {m N n : ℕ}
    (h1 : d + m ≤ N) (h2 : N ≤ n) (x : HeckeAlgebra q m) :
    heckeIncl q h2 (heckeShift q d h1 x) = heckeShift q d (by omega) x :=
  DFunLike.congr_fun (hecke_algHom_ext
    (f := (heckeIncl q h2).comp (heckeShift q d h1))
    (g := heckeShift q d (by omega)) fun i => by simp [heckeShift_gen, heckeIncl_gen]) x

lemma rowSymSum_left_factor (q : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ y : HeckeAlgebra q m,
      rowSymSum q (m + 1) =
        (1 + heckeIncl q (Nat.le_succ m) y * heckeGen q ⟨m - 1, by omega⟩) *
          heckeIncl q (Nat.le_succ m) (rowSymSum q m) := by
  refine ⟨∑ l ∈ Finset.range m, ascGenProd q m (m - (l + 1)) l, ?_⟩
  simp only [rowSymSum]
  congr 1
  rw [Finset.sum_range_succ', ascGenProd_zero, add_comm _ (1 : HeckeAlgebra q (m + 1)),
    map_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  calc ascGenProd q (m + 1) (m - (l + 1)) (l + 1)
      = ascGenProd q (m + 1) (m - (l + 1)) l * heckeGen q ⟨m - (l + 1) + l, by omega⟩ :=
        ascGenProd_snoc q (by omega)
    _ = heckeIncl q (Nat.le_succ m) (ascGenProd q m (m - (l + 1)) l) *
          heckeGen q ⟨m - 1, by omega⟩ := by
        rw [heckeIncl_ascGenProd q (Nat.le_succ m) (m - (l + 1)) l (by omega)]
        congr 2; ext; dsimp; omega

lemma colAntisymSum_left_factor (q : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ y : HeckeAlgebra q m,
      colAntisymSum q (m + 1) =
        (1 + heckeIncl q (Nat.le_succ m) y * heckeGen q ⟨m - 1, by omega⟩) *
          heckeIncl q (Nat.le_succ m) (colAntisymSum q m) := by
  refine ⟨∑ l ∈ Finset.range m, ((-q)⁻¹ ^ (l + 1)) • ascGenProd q m (m - (l + 1)) l, ?_⟩
  simp only [colAntisymSum]
  congr 1
  rw [Finset.sum_range_succ', pow_zero, one_smul, ascGenProd_zero,
    add_comm _ (1 : HeckeAlgebra q (m + 1)), map_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [map_smul, Algebra.smul_mul_assoc]
  congr 1
  calc ascGenProd q (m + 1) (m - (l + 1)) (l + 1)
      = ascGenProd q (m + 1) (m - (l + 1)) l * heckeGen q ⟨m - (l + 1) + l, by omega⟩ :=
        ascGenProd_snoc q (by omega)
    _ = heckeIncl q (Nat.le_succ m) (ascGenProd q m (m - (l + 1)) l) *
          heckeGen q ⟨m - 1, by omega⟩ := by
        rw [heckeIncl_ascGenProd q (Nat.le_succ m) (m - (l + 1)) l (by omega)]
        congr 2; ext; dsimp; omega

lemma shift_rowSymSum_mem_span {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (d : ℕ) (hd : d + (r - k + 1) ≤ n) :
    heckeShift q d hd (rowSymSum q (r - k + 1)) ∈
      TwoSidedIdeal.span (twoProjectorGenerators q k r n) := by
  set I := TwoSidedIdeal.span (twoProjectorGenerators q k r n)
  have hq0 := primRoot_ne_zero hq (by omega)
  have hfac : qFactorial q (r - k + 1) ≠ 0 := qFactorial_ne_zero hq (by omega)
  have hle : r - k + 1 ≤ n := by omega
  have hgen : heckeIncl q hle (rowProjector q (r - k + 1)) ∈ I :=
    TwoSidedIdeal.subset_span (Or.inl ⟨hle, rfl⟩)
  have hsym : rowSymSum q (r - k + 1) =
      qFactorial q (r - k + 1) • rowProjector q (r - k + 1) := by
    rw [rowProjector, smul_smul, mul_inv_cancel₀ hfac, one_smul]
  have hincl : heckeIncl q hle (rowSymSum q (r - k + 1)) ∈ I := by
    rw [hsym, map_smul, Algebra.smul_def]
    exact I.mul_mem_left _ _ hgen
  exact heckeShift_mem_ideal hq0 I d hd hincl

lemma shift_colAntisymSum_mem_span {q : ℂ} {k r n : ℕ} (_hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (d : ℕ) (hd : d + (k + 1) ≤ n) :
    heckeShift q d hd (colAntisymSum q (k + 1)) ∈
      TwoSidedIdeal.span (twoProjectorGenerators q k r n) := by
  set I := TwoSidedIdeal.span (twoProjectorGenerators q k r n)
  have hq0 := primRoot_ne_zero hq (by omega)
  have hfac : qFactorial q⁻¹ (k + 1) ≠ 0 := qFactorial_inv_ne_zero hq (by omega)
  have hle : k + 1 ≤ n := by omega
  have hgen : heckeIncl q hle (colProjector q (k + 1)) ∈ I :=
    TwoSidedIdeal.subset_span (Or.inr ⟨hle, rfl⟩)
  have hsym : colAntisymSum q (k + 1) =
      qFactorial q⁻¹ (k + 1) • colProjector q (k + 1) := by
    rw [colProjector, smul_smul, mul_inv_cancel₀ hfac, one_smul]
  have hincl : heckeIncl q hle (colAntisymSum q (k + 1)) ∈ I := by
    rw [hsym, map_smul, Algebra.smul_def]
    exact I.mul_mem_left _ _ hgen
  exact heckeShift_mem_ideal hq0 I d hd hincl

lemma shift_rowSymSum_factor {q : ℂ} {k r N : ℕ} (hr : k + 2 ≤ r) (hN : r - k ≤ N) :
    ∃ y : HeckeAlgebra q N,
      heckeShift q (N - (r - k)) (by omega) (rowSymSum q (r - k + 1)) =
        (1 + heckeIncl q (Nat.le_succ N) y * heckeGen q ⟨N - 1, by omega⟩) *
          heckeIncl q (Nat.le_succ N)
            (heckeShift q (N - (r - k)) (by omega) (rowSymSum q (r - k))) := by
  rcases rowSymSum_left_factor q (m := r - k) (by omega) with ⟨y0, hy0⟩
  refine ⟨heckeShift q (N - (r - k)) (by omega) y0, ?_⟩
  rw [hy0, map_mul, map_add, map_one, map_mul, heckeShift_comp_incl, heckeShift_comp_incl,
    heckeIncl_comp_heckeShift, heckeIncl_comp_heckeShift, heckeShift_gen]
  congr 2; congr 1; congr 1; ext; dsimp; omega

lemma shift_colAntisymSum_factor {q : ℂ} {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) :
    ∃ y : HeckeAlgebra q N,
      heckeShift q (N - k) (by omega) (colAntisymSum q (k + 1)) =
        (1 + heckeIncl q (Nat.le_succ N) y * heckeGen q ⟨N - 1, by omega⟩) *
          heckeIncl q (Nat.le_succ N)
            (heckeShift q (N - k) (by omega) (colAntisymSum q k)) := by
  rcases colAntisymSum_left_factor q (m := k) (by omega) with ⟨y0, hy0⟩
  refine ⟨heckeShift q (N - k) (by omega) y0, ?_⟩
  rw [hy0, map_mul, map_add, map_one, map_mul, heckeShift_comp_incl, heckeShift_comp_incl,
    heckeIncl_comp_heckeShift, heckeIncl_comp_heckeShift, heckeShift_gen]
  congr 2; congr 1; congr 1; ext; dsimp; omega

lemma prefixShape_mono {k n : ℕ} (row : Fin n → Fin k) {m1 m2 : ℕ}
    (h : m1 ≤ m2) (i : Fin k) : prefixShape row m1 i ≤ prefixShape row m2 i := by
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨by omega, hs.2⟩

/-- Row-wall common `q`-eigenvector on `KRModule μ` when `μ_{k-1} = 0` and `μ_0 = r - k`. -/
lemma rowWall_common_eig {q : ℂ} {k r N : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (μ : KRDiagram k r N)
    (hlast : μ.1 ⟨k - 1, by omega⟩ = 0) (hfirst : μ.1 ⟨0, by omega⟩ = r - k) :
    ∃ (hN : r - k ≤ N) (S : Finset (KRTableau μ)) (t0 : KRTableau μ),
      t0 ∈ S ∧
      wenzlRep hk hr hq μ
          (heckeShift q (N - (r - k)) (by omega) (rowSymSum q (r - k)))
          (∑ t ∈ S, tBasis t) =
        qFactorial q (r - k) • (∑ t ∈ S, tBasis t) := by
  classical
  set ℓ : ℕ := r - k
  have hℓ2 : 2 ≤ ℓ := by omega
  let f0 : Fin k := ⟨0, by omega⟩
  let fk : Fin k := ⟨k - 1, by omega⟩
  have hN : ℓ ≤ N := by
    have hle : μ.1 f0 ≤ ∑ i : Fin k, μ.1 i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ f0)
    rw [μ.2.2] at hle; exact hfirst ▸ hle
  have hμ_le_ℓ : ∀ i : Fin k, μ.1 i ≤ ℓ := fun i =>
    hfirst ▸ μ.2.1.1 (show f0 ≤ i from Nat.zero_le i.1)
  let τ : Fin k → ℕ := fun i => if h : i.1 + 1 < k then μ.1 ⟨i.1 + 1, h⟩ else 0
  have hτ_le : ∀ i : Fin k, τ i ≤ μ.1 i := fun i => by
    dsimp [τ]; split_ifs with h
    · exact μ.2.1.1 (show i ≤ ⟨i.1 + 1, h⟩ by change i.1 ≤ i.1 + 1; omega)
    · exact Nat.zero_le _
  have hτ_anti : Antitone τ := fun i j hij => by
    change i.1 ≤ j.1 at hij
    dsimp [τ]
    by_cases hj : j.1 + 1 < k
    · have hi : i.1 + 1 < k := by omega
      rw [dif_pos hj, dif_pos hi]
      exact μ.2.1.1 (show (⟨i.1 + 1, hi⟩ : Fin k) ≤ ⟨j.1 + 1, hj⟩ by
        change i.1 + 1 ≤ j.1 + 1; omega)
    · rw [dif_neg hj]; exact Nat.zero_le _
  have hτ_adm : IsKRAdmissibleShape k r τ :=
    ⟨hτ_anti, fun i j => by have := hτ_le i; have := hμ_le_ℓ i; omega⟩
  have hτ_sum : ∑ i : Fin k, τ i = N - ℓ := by
    have htel : (∑ i : Fin k, τ i) + μ.1 f0 = (∑ i : Fin k, μ.1 i) + μ.1 fk := by
      let g : ℕ → ℕ := fun j => if h : j < k then μ.1 ⟨j, h⟩ else 0
      have hs1 : ∑ i : Fin k, τ i = ∑ j ∈ Finset.range k, g (j + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => g (j + 1)) k]
      have hs2 : ∑ i : Fin k, μ.1 i = ∑ j ∈ Finset.range k, g j := by
        rw [← Fin.sum_univ_eq_sum_range g]
        exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
      have hr1 : ∑ j ∈ Finset.range k, g (j + 1) =
          (∑ j ∈ Finset.range (k - 1), g (j + 1)) + g ((k - 1) + 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact Finset.sum_range_succ (fun j => g (j + 1)) (k - 1)
      have hr2 : ∑ j ∈ Finset.range k, g j =
          (∑ j ∈ Finset.range (k - 1), g (j + 1)) + g 0 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact Finset.sum_range_succ' g (k - 1)
      rw [hs1, hs2, hr1, hr2]
      have hg0 : g 0 = μ.1 f0 := by simp [g, f0, show 0 < k by omega]
      have hgk : g ((k - 1) + 1) = 0 := dif_neg (by omega)
      rw [hg0, hgk, hlast]; omega
    rw [μ.2.2, hfirst, hlast] at htel; omega
  let τD : KRDiagram k r (N - ℓ) := ⟨τ, hτ_adm, hτ_sum⟩
  let u0 : KRTableau τD := Classical.choice (krTableau_nonempty hk hr τD)
  let S : Finset (KRTableau μ) :=
    Finset.univ.filter fun t => ∀ s : Fin (N - ℓ), t.1 ⟨s.1, by omega⟩ = u0.1 s
  have hpref_base : ∀ r0 : Fin N → Fin k,
      (∀ s : Fin (N - ℓ), r0 ⟨s.1, by omega⟩ = u0.1 s) →
      ∀ m ≤ N - ℓ, prefixShape r0 m = prefixShape u0.1 m := by
    intro r0 hr0 m hm; funext i
    simp only [prefixShape]
    refine Finset.card_bij (fun s hs => ⟨s.1, by
        have := (Finset.mem_filter.mp hs).2.1; omega⟩)
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.1, by rw [← hr0 ⟨s.1, by omega⟩]; exact hs.2⟩)
      (fun a1 _ a2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun s hs => ⟨⟨s.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.1, by rw [hr0 s]; exact hs.2⟩, Fin.ext rfl⟩)
  have hrow_ex : ∀ c < ℓ, ∃ a : Fin k, τ a ≤ c ∧ c < μ.1 a := by
    intro c hc
    let above : Finset (Fin k) := Finset.univ.filter fun j : Fin k => c < μ.1 j
    have hne : above.Nonempty :=
      ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hfirst]⟩⟩
    let a : Fin k := above.max' hne
    have ha : c < μ.1 a := (Finset.mem_filter.mp (Finset.max'_mem above hne)).2
    have hlt : a.1 + 1 < k := by
      by_contra hge
      have hfk : a = fk := Fin.ext (by dsimp [fk]; omega)
      rw [hfk, hlast] at ha; omega
    have hτa : τ a ≤ c := by
      dsimp [τ]; rw [dif_pos hlt]
      by_contra hgt; push Not at hgt
      have hle : (⟨a.1 + 1, hlt⟩ : Fin k) ≤ a :=
        Finset.le_max' above _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      change a.1 + 1 ≤ a.1 at hle; omega
    exact ⟨a, hτa, ha⟩
  let rowOf : (c : ℕ) → c < ℓ → Fin k := fun c hc => Classical.choose (hrow_ex c hc)
  have hrowOf : ∀ (c : ℕ) (hc : c < ℓ), τ (rowOf c hc) ≤ c ∧ c < μ.1 (rowOf c hc) :=
    fun c hc => Classical.choose_spec (hrow_ex c hc)
  have hrowOf_ne : ∀ (c : ℕ) (hc : c < ℓ) (a : Fin k),
      a ≠ rowOf c hc → c < τ a ∨ μ.1 a ≤ c := by
    intro c hc a hne
    rcases hrowOf c hc with ⟨h1, h2⟩
    by_contra hboth; push Not at hboth
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · have hlt' : a.1 + 1 < k := by omega
      have hτa : τ a = μ.1 ⟨a.1 + 1, hlt'⟩ := by dsimp [τ]; rw [dif_pos hlt']
      have hmono : μ.1 (rowOf c hc) ≤ μ.1 ⟨a.1 + 1, hlt'⟩ :=
        μ.2.1.1 (show (⟨a.1 + 1, hlt'⟩ : Fin k) ≤ rowOf c hc by change a.1 + 1 ≤ _; omega)
      omega
    · have hlt' : (rowOf c hc).1 + 1 < k := by omega
      have hτr : τ (rowOf c hc) = μ.1 ⟨(rowOf c hc).1 + 1, hlt'⟩ := by
        dsimp [τ]; rw [dif_pos hlt']
      have hmono : μ.1 a ≤ μ.1 ⟨(rowOf c hc).1 + 1, hlt'⟩ :=
        μ.2.1.1 (show (⟨(rowOf c hc).1 + 1, hlt'⟩ : Fin k) ≤ a by change _ + 1 ≤ a.1; omega)
      omega
  let r0 : Fin N → Fin k := fun s =>
    if h : s.1 < N - ℓ then u0.1 ⟨s.1, h⟩ else rowOf (s.1 - (N - ℓ)) (by omega)
  have hr0_base : ∀ s : Fin (N - ℓ), r0 ⟨s.1, by omega⟩ = u0.1 s := fun s => by simp [r0, s.2]
  have hr0_tail : ∀ d ≤ ℓ, ∀ a : Fin k,
      prefixShape r0 (N - ℓ + d) a = min (μ.1 a) (max (τ a) d) := by
    intro d hd
    induction d with
    | zero =>
      intro a
      rw [Nat.add_zero, hpref_base r0 hr0_base (N - ℓ) le_rfl]
      have hu : prefixShape u0.1 (N - ℓ) a = τ a := congrFun u0.2.2 a
      rw [hu]; have := hτ_le a; omega
    | succ d ih =>
      intro a
      have hltN : N - ℓ + d < N := by omega
      rw [show N - ℓ + (d + 1) = (N - ℓ + d) + 1 by omega, prefixShape_succ r0 hltN]
      dsimp only [incShape]; rw [ih (by omega)]
      have hval : r0 ⟨N - ℓ + d, hltN⟩ = rowOf d (by omega) := by
        dsimp [r0]; rw [dif_neg (by omega)]
        have hsub : N - ℓ + d - (N - ℓ) = d := by omega
        exact (by generalize_proofs h1 h2; revert h1; rw [hsub]; intro; rfl)
      rw [hval]
      by_cases ha : a = rowOf d (by omega)
      · rw [if_pos ha]; subst ha
        rcases hrowOf d (by omega) with ⟨h1, h2⟩; omega
      · rw [if_neg ha]
        rcases hrowOf_ne d (by omega) a ha with h1 | h2 <;> omega
  have ht0_adm : IsKRTableau μ r0 := by
    refine ⟨fun m hm => ?_, ?_⟩
    · by_cases hmb : m ≤ N - ℓ
      · rw [hpref_base r0 hr0_base m hmb]; exact u0.2.1 m hmb
      · have hmd : m = N - ℓ + (m - (N - ℓ)) := by omega
        have hdle : m - (N - ℓ) ≤ ℓ := by omega
        rw [hmd]
        refine ⟨fun i j hij => ?_, fun i j => ?_⟩
        · rw [hr0_tail _ hdle i, hr0_tail _ hdle j]
          have := μ.2.1.1 hij; have := hτ_anti hij; omega
        · rw [hr0_tail _ hdle i, hr0_tail _ hdle j]
          have := hμ_le_ℓ i; omega
    · funext a
      have hNeq : N = N - ℓ + ℓ := by omega
      have hpa : prefixShape r0 N a = prefixShape r0 (N - ℓ + ℓ) a :=
        congrArg (prefixShape r0 · a) hNeq
      rw [hpa, hr0_tail ℓ le_rfl a]
      have := hμ_le_ℓ a; have := hτ_le a; omega
  let t0 : KRTableau μ := ⟨r0, ht0_adm⟩
  have ht0_mem : t0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_base⟩
  have heig_gen : ∀ i : Fin (ℓ - 1),
      wenzlGenOp q μ ⟨N - ℓ + i.1, by omega⟩ (∑ t ∈ S, tBasis t) =
        q • (∑ t ∈ S, tBasis t) := by
    intro i
    let idx : Fin (N - 1) := ⟨N - ℓ + i.1, by omega⟩
    let s1 : Fin N := ⟨idx.1, by omega⟩
    let s2 : Fin N := ⟨idx.1 + 1, by omega⟩
    have hadm_swap : ∀ t ∈ S, t.1 s1 ≠ t.1 s2 →
        let d : ℤ := boxContent t.1 s2 - boxContent t.1 s1
        (2 ≤ |d| ∧ |d| ≤ (r : ℤ) - 2) ∧ IsKRTableau μ (swapEntry t.1 idx) := by
      intro t ht hne
      have ht_base := (Finset.mem_filter.mp ht).2
      have hpt : prefixShape t.1 (N - ℓ) = τ := by
        rw [hpref_base t.1 ht_base (N - ℓ) le_rfl, u0.2.2]
      have hbox_bnd : ∀ (s : Fin N), N - ℓ ≤ s.1 →
          τ (t.1 s) ≤ prefixShape t.1 s.1 (t.1 s) ∧
          prefixShape t.1 s.1 (t.1 s) + 1 ≤ μ.1 (t.1 s) ∧
          (t.1 s).1 ≤ k - 2 := by
        intro s hs
        have h1 : τ (t.1 s) ≤ prefixShape t.1 s.1 (t.1 s) := by
          rw [← hpt]; exact prefixShape_mono t.1 hs (t.1 s)
        have h2 : prefixShape t.1 s.1 (t.1 s) + 1 ≤ μ.1 (t.1 s) := by
          have hsc : prefixShape t.1 (s.1 + 1) (t.1 s) = prefixShape t.1 s.1 (t.1 s) + 1 := by
            rw [prefixShape_succ t.1 s.2]; simp [incShape]
          have hle : prefixShape t.1 (s.1 + 1) (t.1 s) ≤ prefixShape t.1 N (t.1 s) :=
            prefixShape_mono t.1 (by omega) (t.1 s)
          rw [t.2.2, hsc] at hle; exact hle
        have h3 : (t.1 s).1 ≤ k - 2 := by
          by_contra hgt
          have heq : t.1 s = fk := Fin.ext (by dsimp [fk]; omega)
          rw [heq, hlast] at h2; omega
        exact ⟨h1, h2, h3⟩
      rcases hbox_bnd s1 (by dsimp [s1, idx]; omega) with ⟨h1lo, h1hi, h1k⟩
      rcases hbox_bnd s2 (by dsimp [s2, idx]; omega) with ⟨h2lo, h2hi, h2k⟩
      have h1ℓ := hμ_le_ℓ (t.1 s1)
      have h2ℓ := hμ_le_ℓ (t.1 s2)
      intro d
      have hd_eq : d = ((prefixShape t.1 s2.1 (t.1 s2) : ℤ) - ((t.1 s2).1 : ℤ)) -
          ((prefixShape t.1 s1.1 (t.1 s1) : ℤ) - ((t.1 s1).1 : ℤ)) := rfl
      have hupper : |d| ≤ (r : ℤ) - 2 := by rw [abs_le, hd_eq]; omega
      have hlower : 2 ≤ |d| := by
        rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
        · have hlt' : (t.1 s1).1 + 1 < k := by omega
          have hτ1 : μ.1 (t.1 s2) ≤ τ (t.1 s1) := by
            dsimp [τ]; rw [dif_pos hlt']
            exact μ.2.1.1 (show (⟨(t.1 s1).1 + 1, hlt'⟩ : Fin k) ≤ t.1 s2 by
              change _ + 1 ≤ _; omega)
          have hdn : d ≤ -2 := by rw [hd_eq]; omega
          rw [abs_of_nonpos (by omega)]; omega
        · have hlt' : (t.1 s2).1 + 1 < k := by omega
          have hτ2 : μ.1 (t.1 s1) ≤ τ (t.1 s2) := by
            dsimp [τ]; rw [dif_pos hlt']
            exact μ.2.1.1 (show (⟨(t.1 s2).1 + 1, hlt'⟩ : Fin k) ≤ t.1 s1 by
              change _ + 1 ≤ _; omega)
          have hdp : 2 ≤ d := by rw [hd_eq]; omega
          rw [abs_of_nonneg (by omega)]; omega
      exact ⟨⟨hlower, hupper⟩,
        ((axialDist_properties hk hr t idx).2.2.1 hne).mpr ⟨hlower, hupper⟩⟩
    let Seq : Finset (KRTableau μ) := S.filter fun t => t.1 s1 = t.1 s2
    let Sne : Finset (KRTableau μ) := S.filter fun t => t.1 s1 ≠ t.1 s2
    have hsplit : ∑ t ∈ S, tBasis t = (∑ t ∈ Seq, tBasis t) + (∑ t ∈ Sne, tBasis t) :=
      (Finset.sum_filter_add_sum_filter_not S (fun t : KRTableau μ => t.1 s1 = t.1 s2) _).symm
    rw [hsplit, map_add, smul_add]
    congr 1
    · rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t ht =>
        (wenzlGenOp_cases hk hr hq idx t).1 (Finset.mem_filter.mp ht).2
    · let dOf : KRTableau μ → ℤ := fun t => boxContent t.1 s2 - boxContent t.1 s1
      let sw : (t : KRTableau μ) → t ∈ Sne → KRTableau μ := fun t ht =>
        ⟨swapEntry t.1 idx,
          (hadm_swap t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2).2⟩
      have hsw_mem : ∀ (t : KRTableau μ) (ht : t ∈ Sne), sw t ht ∈ Sne := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htS, hne⟩
        have ht_base := (Finset.mem_filter.mp htS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩, ?_⟩
        · change swapEntry t.1 idx ⟨s.1, by omega⟩ = u0.1 s
          have h1 : s.1 ≠ idx.1 := by dsimp [idx]; omega
          have h2 : s.1 ≠ idx.1 + 1 := by dsimp [idx]; omega
          rw [swapEntry_apply_of_ne _ _ _ h1 h2, ht_base s]
        · change swapEntry t.1 idx s1 ≠ swapEntry t.1 idx s2
          have h1 : swapEntry t.1 idx s1 = t.1 s2 := swapEntry_apply_left t.1 idx
          have h2 : swapEntry t.1 idx s2 = t.1 s1 := swapEntry_apply_right t.1 idx
          rw [h1, h2]; exact hne.symm
      have hsw_inv : ∀ (t : KRTableau μ) (ht : t ∈ Sne), sw (sw t ht) (hsw_mem t ht) = t :=
        fun t _ => Subtype.ext (swapEntry_self t.1 idx)
      have hsw_d : ∀ (t : KRTableau μ) (ht : t ∈ Sne), dOf (sw t ht) = -dOf t := by
        intro t ht
        rcases swapEntry_contents t.1 idx (Finset.mem_filter.mp ht).2 with ⟨hc1, hc2⟩
        dsimp [dOf, sw, s1, s2]; rw [hc1, hc2]; ring
      rw [map_sum]
      have hexp : ∑ t ∈ Sne, wenzlGenOp q μ idx (tBasis t) =
          ∑ t ∈ Sne.attach,
            (axialCoeff q (dOf t.1) • tBasis t.1 +
              (1 + axialCoeff q (dOf t.1)) • tBasis (sw t.1 t.2)) := by
        rw [← Finset.sum_attach Sne]
        exact Finset.sum_congr rfl fun t _ =>
          ((wenzlGenOp_cases hk hr hq idx t.1).2 (Finset.mem_filter.mp t.2).2).1
            (sw t.1 t.2) rfl
      rw [hexp, Finset.sum_add_distrib]
      have hreidx : ∑ t ∈ Sne.attach, (1 + axialCoeff q (dOf t.1)) • tBasis (sw t.1 t.2) =
          ∑ t ∈ Sne.attach, (1 + axialCoeff q (-dOf t.1)) • tBasis t.1 := by
        refine Finset.sum_bij (fun t _ => ⟨sw t.1 t.2, hsw_mem t.1 t.2⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun a _ b _ h => Subtype.ext (by
            have hv : sw a.1 a.2 = sw b.1 b.2 := congrArg Subtype.val h
            have := congrArg (fun x => swapEntry x.1 idx) hv
            simp only [sw, swapEntry_self] at this
            exact Subtype.ext this))
          (fun b _ => ⟨⟨sw b.1 b.2, hsw_mem b.1 b.2⟩, Finset.mem_attach _ _,
            Subtype.ext (hsw_inv b.1 b.2)⟩)
          (fun a _ => by rw [hsw_d a.1 a.2, neg_neg])
      rw [hreidx, ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_attach Sne]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← add_smul]
      congr 1
      have hq0 := primRoot_ne_zero hq (by omega)
      have hdb := (hadm_swap t.1 (Finset.mem_filter.mp t.2).1 (Finset.mem_filter.mp t.2).2).1
      have hqd : q ^ dOf t.1 ≠ 1 := by
        dsimp only [dOf]
        exact primRoot_zpow_ne_one hq ⟨by omega, lt_of_le_of_lt hdb.2 (by omega)⟩
      have hsum := axialCoeff_add_neg hq0 hqd
      linear_combination hsum
  refine ⟨hN, S, t0, ht0_mem, ?_⟩
  let ρ' : HeckeAlgebra q ℓ →ₐ[ℂ] Module.End ℂ (KRModule μ) :=
    (wenzlRep hk hr hq μ).comp (heckeShift q (N - ℓ) (by omega))
  exact rowSymSum_act_eig ρ' fun i => by
    simp only [ρ', AlgHom.comp_apply, heckeShift_gen, wenzlRep_gen]
    exact heig_gen i

/-- Column-wall common `(-1)`-eigenvector on `KRModule μ` when `1 ≤ μ_{k-1}`. -/
lemma colWall_common_eig {q : ℂ} {k r N : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (μ : KRDiagram k r N)
    (hlast : 1 ≤ μ.1 ⟨k - 1, by omega⟩) :
    ∃ (hN : k ≤ N) (S : Finset (KRTableau μ)) (t0 : KRTableau μ) (c : KRTableau μ → ℂ),
      t0 ∈ S ∧ c t0 ≠ 0 ∧
      wenzlRep hk hr hq μ
          (heckeShift q (N - k) (by omega) (colAntisymSum q k))
          (∑ t ∈ S, c t • tBasis t) =
        qFactorial q⁻¹ k • (∑ t ∈ S, c t • tBasis t) := by
  classical
  let f0 : Fin k := ⟨0, by omega⟩
  let fk : Fin k := ⟨k - 1, by omega⟩
  have hq0 := primRoot_ne_zero hq (by omega)
  have h1all : ∀ i : Fin k, 1 ≤ μ.1 i := fun i =>
    le_trans hlast (μ.2.1.1 (show i ≤ fk by change i.1 ≤ k - 1; omega))
  have hN : k ≤ N := by
    have hle : ∑ _i : Fin k, (1 : ℕ) ≤ ∑ i : Fin k, μ.1 i :=
      Finset.sum_le_sum fun i _ => h1all i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      μ.2.2] at hle
    exact hle
  let σ : Fin k → ℕ := fun i => μ.1 i - 1
  have hσ_add : ∀ i : Fin k, σ i + 1 = μ.1 i := fun i => by have := h1all i; dsimp [σ]; omega
  have hσ_anti : Antitone σ := fun i j hij => by have := μ.2.1.1 hij; dsimp [σ]; omega
  have hσ_adm : IsKRAdmissibleShape k r σ :=
    ⟨hσ_anti, fun i j => by
      have h1 := h1all i; have h2 := h1all j; have hwd := μ.2.1.2 i j
      dsimp [σ]; omega⟩
  have hσ_sum : ∑ i : Fin k, σ i = N - k := by
    have hs : (∑ i : Fin k, σ i) + k = ∑ i : Fin k, μ.1 i := by
      have hk1 : k = ∑ _i : Fin k, (1 : ℕ) := by simp
      calc (∑ i : Fin k, σ i) + k
          = (∑ i : Fin k, σ i) + ∑ _i : Fin k, (1 : ℕ) := congrArg _ hk1
        _ = ∑ i : Fin k, (σ i + 1) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin k, μ.1 i := Finset.sum_congr rfl fun i _ => hσ_add i
    rw [μ.2.2] at hs; omega
  let σD : KRDiagram k r (N - k) := ⟨σ, hσ_adm, hσ_sum⟩
  let u0 : KRTableau σD := Classical.choice (krTableau_nonempty hk hr σD)
  let S : Finset (KRTableau μ) :=
    Finset.univ.filter fun t => ∀ s : Fin (N - k), t.1 ⟨s.1, by omega⟩ = u0.1 s
  have hpref_base : ∀ r0 : Fin N → Fin k,
      (∀ s : Fin (N - k), r0 ⟨s.1, by omega⟩ = u0.1 s) →
      ∀ m ≤ N - k, prefixShape r0 m = prefixShape u0.1 m := by
    intro r0 hr0 m hm; funext i
    simp only [prefixShape]
    refine Finset.card_bij (fun s hs => ⟨s.1, by
        have := (Finset.mem_filter.mp hs).2.1; omega⟩)
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.1, by rw [← hr0 ⟨s.1, by omega⟩]; exact hs.2⟩)
      (fun a1 _ a2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun s hs => ⟨⟨s.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.1, by rw [hr0 s]; exact hs.2⟩, Fin.ext rfl⟩)
  let botRows : Finset (Fin k) := Finset.univ.filter fun j : Fin k => σ j = σ fk
  have hbot_ne : botRows.Nonempty :=
    ⟨fk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let m0 : Fin k := botRows.min' hbot_ne
  have hm0_eq : σ m0 = σ fk := (Finset.mem_filter.mp (Finset.min'_mem botRows hbot_ne)).2
  have hm0_gt : ∀ j : Fin k, j.1 < m0.1 → σ fk + 1 ≤ σ j := by
    intro j hj
    have hge : σ fk ≤ σ j := hσ_anti (show j ≤ fk by change j.1 ≤ k - 1; omega)
    have hne : σ j ≠ σ fk := fun heq => by
      have hle : m0 ≤ j :=
        Finset.min'_le botRows j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      change m0.1 ≤ j.1 at hle; omega
    omega
  have hm0_bot : ∀ j : Fin k, m0.1 ≤ j.1 → σ j = σ fk := by
    intro j hj
    have h1 : σ j ≤ σ m0 := hσ_anti (show m0 ≤ j from hj)
    have h2 : σ fk ≤ σ j := hσ_anti (show j ≤ fk by change j.1 ≤ k - 1; omega)
    omega
  let colOrd : Fin k → Fin k := fun p =>
    if h : p.1 < k - m0.1 then ⟨m0.1 + p.1, by omega⟩ else ⟨p.1 - (k - m0.1), by omega⟩
  let r0 : Fin N → Fin k := fun s =>
    if h : s.1 < N - k then u0.1 ⟨s.1, h⟩ else colOrd ⟨s.1 - (N - k), by omega⟩
  have hr0_base : ∀ s : Fin (N - k), r0 ⟨s.1, by omega⟩ = u0.1 s := fun s => by simp [r0, s.2]
  have hr0_tail : ∀ d ≤ k, ∀ a : Fin k,
      prefixShape r0 (N - k + d) a =
        σ a + (if (m0.1 ≤ a.1 ∧ a.1 < m0.1 + d) ∨ a.1 + (k - m0.1) < d then 1 else 0) := by
    intro d hd
    induction d with
    | zero =>
      intro a
      rw [Nat.add_zero, hpref_base r0 hr0_base (N - k) le_rfl, u0.2.2]
      have : ¬((m0.1 ≤ a.1 ∧ a.1 < m0.1 + 0) ∨ a.1 + (k - m0.1) < 0) := by omega
      rw [if_neg this, Nat.add_zero]
    | succ d ih =>
      intro a
      have hltN : N - k + d < N := by omega
      rw [show N - k + (d + 1) = (N - k + d) + 1 by omega, prefixShape_succ r0 hltN]
      dsimp only [incShape]; rw [ih (by omega)]
      have hval : r0 ⟨N - k + d, hltN⟩ = colOrd ⟨d, by omega⟩ := by
        dsimp [r0]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
      rw [hval]; dsimp only [colOrd]
      have hm0k : m0.1 < k := m0.2
      have hak : a.1 < k := a.2
      by_cases hdm : d < k - m0.1
      · simp only [dif_pos hdm]
        by_cases ha : a = ⟨m0.1 + d, by omega⟩
        · rw [if_pos ha]; have : a.1 = m0.1 + d := congrArg Fin.val ha
          split_ifs <;> omega
        · rw [if_neg ha]; have : a.1 ≠ m0.1 + d := fun hv => ha (Fin.ext hv)
          split_ifs <;> omega
      · simp only [dif_neg hdm]
        by_cases ha : a = ⟨d - (k - m0.1), by omega⟩
        · rw [if_pos ha]; have : a.1 = d - (k - m0.1) := congrArg Fin.val ha
          split_ifs <;> omega
        · rw [if_neg ha]; have : a.1 ≠ d - (k - m0.1) := fun hv => ha (Fin.ext hv)
          split_ifs <;> omega
  have ht0_adm : IsKRTableau μ r0 := by
    have hm0k : m0.1 < k := m0.2
    refine ⟨fun m hm => ?_, ?_⟩
    · by_cases hmb : m ≤ N - k
      · rw [hpref_base r0 hr0_base m hmb]; exact u0.2.1 m hmb
      · set d := m - (N - k)
        have hmd : m = N - k + d := by omega
        have hdle : d ≤ k := by omega
        rw [hmd]
        refine (isKRAdmissibleShape_iff (by omega) _).mpr ⟨fun i j hij => ?_, ?_⟩
        · change i.1 ≤ j.1 at hij
          rw [hr0_tail d hdle i, hr0_tail d hdle j]
          have hanti_ij := hσ_anti hij
          by_cases him : i.1 < m0.1
          · have hgi := hm0_gt i him
            by_cases hjm : m0.1 ≤ j.1
            · have hbj := hm0_bot j hjm; split_ifs <;> omega
            · split_ifs <;> omega
          · split_ifs <;> omega
        · rw [hr0_tail d hdle f0, hr0_tail d hdle fk]
          have hw0 : σ f0 - σ fk ≤ r - k := hσ_adm.2 f0 fk
          have hf0v : f0.1 = 0 := rfl
          have hfkv : fk.1 = k - 1 := rfl
          by_cases hm00 : m0.1 = 0
          · have hfeq : σ f0 = σ fk := by
              have : f0 = m0 := Fin.ext (by omega)
              rw [this, hm0_eq]
            split_ifs <;> omega
          · split_ifs <;> omega
    · funext a
      have hpa : prefixShape r0 N a = prefixShape r0 (N - k + k) a :=
        congrArg (prefixShape r0 · a) (by omega)
      rw [hpa, hr0_tail k le_rfl a]
      have hcond : (m0.1 ≤ a.1 ∧ a.1 < m0.1 + k) ∨ a.1 + (k - m0.1) < k := by
        have := a.2; have := m0.2; omega
      rw [if_pos hcond, hσ_add a]
  let t0 : KRTableau μ := ⟨r0, ht0_adm⟩
  have ht0_mem : t0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_base⟩
  let rc : Fin k → ℤ := fun a => (σ a : ℤ) - (a.1 : ℤ)
  let tailOf : KRTableau μ → Fin k → Fin k := fun t p => t.1 ⟨N - k + p.1, by omega⟩
  have htail_props : ∀ t ∈ S,
      Function.Injective (tailOf t) ∧
      ∀ p : Fin k, boxContent t.1 ⟨N - k + p.1, by omega⟩ = rc (tailOf t p) := by
    intro t ht
    have ht_base := (Finset.mem_filter.mp ht).2
    have hpt : prefixShape t.1 (N - k) = σ := by
      rw [hpref_base t.1 ht_base (N - k) le_rfl, u0.2.2]
    have hpref_eq : ∀ p : Fin k,
        prefixShape t.1 (N - k + p.1) (tailOf t p) = σ (tailOf t p) := by
      intro p
      set a := tailOf t p
      have hlo : σ a ≤ prefixShape t.1 (N - k + p.1) a := by
        rw [← hpt]; exact prefixShape_mono t.1 (by omega) a
      have hhi : prefixShape t.1 (N - k + p.1) a + 1 ≤ σ a + 1 := by
        have hsc : prefixShape t.1 (N - k + p.1 + 1) a =
            prefixShape t.1 (N - k + p.1) a + 1 := by
          rw [prefixShape_succ t.1 (by omega)]; simp [incShape, a, tailOf]
        have hle := prefixShape_mono t.1 (m1 := N - k + p.1 + 1) (m2 := N) (by omega) a
        rw [t.2.2, ← hσ_add a, hsc] at hle; exact hle
      omega
    refine ⟨fun p1 p2 heq => ?_, fun p => ?_⟩
    · by_contra hne
      have hord : ∀ q1 q2 : Fin k, q1.1 < q2.1 → tailOf t q1 ≠ tailOf t q2 := by
        intro q1 q2 hlt hqeq
        set a := tailOf t q1
        have hp1 := hpref_eq q1
        have hp2 := hpref_eq q2
        rw [← hqeq] at hp2
        have hsc : prefixShape t.1 (N - k + q1.1 + 1) a =
            prefixShape t.1 (N - k + q1.1) a + 1 := by
          rw [prefixShape_succ t.1 (by omega)]; simp [incShape, a, tailOf]
        have hle :=
          prefixShape_mono t.1 (m1 := N - k + q1.1 + 1) (m2 := N - k + q2.1) (by omega) a
        dsimp only [a] at hp1 hp2 hsc hle; omega
      rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
      · exact hord p1 p2 hlt heq
      · exact hord p2 p1 hgt heq.symm
    · dsimp [boxContent, rc, tailOf]; rw [hpref_eq p]
  let invW : Fin k → Fin k → ℂ := fun x y =>
    let δ : ℤ := rc y - rc x
    if 2 ≤ δ ∧ δ ≤ (r : ℤ) - 2 then
      -(1 + axialCoeff q (-δ)) / (1 + axialCoeff q δ)
    else 1
  have hinvW_ne : ∀ x y : Fin k, invW x y ≠ 0 := by
    intro x y; dsimp [invW]
    split_ifs with h
    · refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
      · exact one_add_axialCoeff_ne_zero hq (by omega)
          (by rw [abs_neg, abs_of_pos (by omega)]; exact h.1)
          (by rw [abs_neg, abs_of_pos (by omega)]; exact h.2)
      · exact one_add_axialCoeff_ne_zero hq (by omega)
          (by rw [abs_of_pos (by omega)]; exact h.1)
          (by rw [abs_of_pos (by omega)]; exact h.2)
    · exact one_ne_zero
  let c : KRTableau μ → ℂ := fun t =>
    ∏ p : Fin k, ∏ p' : Fin k,
      if p < p' ∧ tailOf t p' < tailOf t p then invW (tailOf t p) (tailOf t p') else 1
  have hc_ne : ∀ t : KRTableau μ, c t ≠ 0 := fun t => by
    refine Finset.prod_ne_zero_iff.mpr fun p _ => Finset.prod_ne_zero_iff.mpr fun p' _ => ?_
    split_ifs
    · exact hinvW_ne _ _
    · exact one_ne_zero
  have hc_swap_rel : ∀ (i : Fin (k - 1)) (t u : KRTableau μ),
      t ∈ S → u ∈ S → u.1 = swapEntry t.1 ⟨N - k + i.1, by omega⟩ →
      let idx : Fin (N - 1) := ⟨N - k + i.1, by omega⟩
      let dt : ℤ := boxContent t.1 ⟨idx.1 + 1, by omega⟩ - boxContent t.1 ⟨idx.1, by omega⟩
      let du : ℤ := boxContent u.1 ⟨idx.1 + 1, by omega⟩ - boxContent u.1 ⟨idx.1, by omega⟩
      c t * (1 + axialCoeff q dt) + c u * (1 + axialCoeff q du) = 0 := by
    intro i t u ht hu hsw
    have hc_step : ∀ (t1 u1 : KRTableau μ),
        t1 ∈ S → u1 ∈ S → u1.1 = swapEntry t1.1 ⟨N - k + i.1, by omega⟩ →
        tailOf t1 ⟨i.1, by omega⟩ < tailOf t1 ⟨i.1 + 1, by omega⟩ →
        let idx : Fin (N - 1) := ⟨N - k + i.1, by omega⟩
        let d1 : ℤ := boxContent t1.1 ⟨idx.1 + 1, by omega⟩ - boxContent t1.1 ⟨idx.1, by omega⟩
        let d2 : ℤ := boxContent u1.1 ⟨idx.1 + 1, by omega⟩ - boxContent u1.1 ⟨idx.1, by omega⟩
        c t1 * (1 + axialCoeff q d1) + c u1 * (1 + axialCoeff q d2) = 0 := by
      intro t1 u1 ht1 hu1 hsw1 hord idx d1 d2
      let p0 : Fin k := ⟨i.1, by omega⟩
      let p1 : Fin k := ⟨i.1 + 1, by omega⟩
      let σp : Equiv.Perm (Fin k) := Equiv.swap p0 p1
      have htail_u : ∀ p : Fin k, tailOf u1 p = tailOf t1 (σp p) := by
        intro p
        dsimp [tailOf, σp, p0, p1]
        rw [hsw1]
        by_cases hp0 : p = ⟨i.1, by omega⟩
        · subst hp0; rw [Equiv.swap_apply_left]; exact swapEntry_apply_left t1.1 idx
        · have hv0 : p.1 ≠ i.1 := fun hv => hp0 (Fin.ext hv)
          by_cases hp1 : p = ⟨i.1 + 1, by omega⟩
          · subst hp1; rw [Equiv.swap_apply_right]
            have : (⟨N - k + (i.1 + 1), by omega⟩ : Fin N) = ⟨idx.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp [idx]; omega)
            rw [this]; exact swapEntry_apply_right t1.1 idx
          · have hv1 : p.1 ≠ i.1 + 1 := fun hv => hp1 (Fin.ext hv)
            rw [Equiv.swap_apply_of_ne_of_ne hp0 hp1]
            exact swapEntry_apply_of_ne t1.1 idx _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)
      let fT : Fin k × Fin k → ℂ := fun x =>
        if x.1 < x.2 ∧ tailOf t1 x.2 < tailOf t1 x.1 then
          invW (tailOf t1 x.1) (tailOf t1 x.2) else 1
      let fU : Fin k × Fin k → ℂ := fun x =>
        if x.1 < x.2 ∧ tailOf t1 (σp x.2) < tailOf t1 (σp x.1) then
          invW (tailOf t1 (σp x.1)) (tailOf t1 (σp x.2)) else 1
      have hcT : c t1 = ∏ x : Fin k × Fin k, fT x := (Fintype.prod_prod_type fT).symm
      have hcU : c u1 = ∏ x : Fin k × Fin k, fU (σp x.1, σp x.2) := by
        have h1 : c u1 = ∏ x : Fin k × Fin k, fU x := by
          rw [Fintype.prod_prod_type fU]
          exact Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun p' _ => by
            simp only [fU, htail_u]
        rw [h1]
        exact (Equiv.prod_comp (Equiv.prodCongr σp σp) fU).symm
      have hfactor : c u1 = invW (tailOf t1 p1) (tailOf t1 p0) * c t1 := by
        have hfT0 : fT (p0, p1) = 1 := by
          dsimp [fT]; rw [if_neg]; intro h; exact not_lt_of_gt hord h.2
        have hfU0 : fU (σp p0, σp p1) = 1 := by
          dsimp [fU, σp]
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
          rw [if_neg]; intro h
          have : p1.1 < p0.1 := h.1; dsimp [p0, p1] at this; omega
        have hfT1 : fT (p1, p0) = 1 := by
          dsimp [fT]; rw [if_neg]; intro h
          have : p1.1 < p0.1 := h.1; dsimp [p0, p1] at this; omega
        have hfU1 : fU (σp p1, σp p0) = invW (tailOf t1 p1) (tailOf t1 p0) := by
          dsimp [fU, σp]
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
          rw [if_pos ⟨show p0 < p1 by change i.1 < i.1 + 1; omega, hord⟩]
        have hrest : ∀ x : Fin k × Fin k, x ≠ (p0, p1) → x ≠ (p1, p0) →
            fU (σp x.1, σp x.2) = fT x := by
          intro x hx0 hx1
          have hlt_iff : σp x.1 < σp x.2 ↔ x.1 < x.2 := by
            dsimp [σp]
            by_cases h10 : x.1 = p0
            · rw [h10, Equiv.swap_apply_left]
              have h21 : x.2 ≠ p1 := fun h => hx0 (Prod.ext h10 h)
              by_cases h20 : x.2 = p0
              · rw [h20, Equiv.swap_apply_left]; simp
              · rw [Equiv.swap_apply_of_ne_of_ne h20 h21]
                have : x.2.1 ≠ i.1 := fun hv => h20 (Fin.ext hv)
                have : x.2.1 ≠ i.1 + 1 := fun hv => h21 (Fin.ext hv)
                change i.1 + 1 < x.2.1 ↔ i.1 < x.2.1; omega
            · by_cases h11 : x.1 = p1
              · rw [h11, Equiv.swap_apply_right]
                have h20 : x.2 ≠ p0 := fun h => hx1 (Prod.ext h11 h)
                by_cases h21 : x.2 = p1
                · rw [h21, Equiv.swap_apply_right]; simp
                · rw [Equiv.swap_apply_of_ne_of_ne h20 h21]
                  have : x.2.1 ≠ i.1 := fun hv => h20 (Fin.ext hv)
                  have : x.2.1 ≠ i.1 + 1 := fun hv => h21 (Fin.ext hv)
                  change i.1 < x.2.1 ↔ i.1 + 1 < x.2.1; omega
              · rw [Equiv.swap_apply_of_ne_of_ne h10 h11]
                have : x.1.1 ≠ i.1 := fun hv => h10 (Fin.ext hv)
                have : x.1.1 ≠ i.1 + 1 := fun hv => h11 (Fin.ext hv)
                by_cases h20 : x.2 = p0
                · rw [h20, Equiv.swap_apply_left]
                  change x.1.1 < i.1 + 1 ↔ x.1.1 < i.1; omega
                · by_cases h21 : x.2 = p1
                  · rw [h21, Equiv.swap_apply_right]
                    change x.1.1 < i.1 ↔ x.1.1 < i.1 + 1; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne h20 h21]
          change (if σp x.1 < σp x.2 ∧ tailOf t1 (σp (σp x.2)) < tailOf t1 (σp (σp x.1)) then
            invW (tailOf t1 (σp (σp x.1))) (tailOf t1 (σp (σp x.2))) else 1) = _
          have hss : ∀ y, σp (σp y) = y := Equiv.swap_apply_self p0 p1
          simp only [hss, hlt_iff]; rfl
        rw [hcU, hcT,
          ← Finset.mul_prod_erase Finset.univ (fun x : Fin k × Fin k => fU (σp x.1, σp x.2))
              (Finset.mem_univ (p1, p0)),
          ← Finset.mul_prod_erase Finset.univ fT (Finset.mem_univ (p1, p0)),
          hfU1, hfT1, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne1 : x ≠ (p1, p0) := (Finset.mem_erase.mp hx).1
        by_cases hne0 : x = (p0, p1)
        · rw [hne0, hfU0, hfT0]
        · exact hrest x hne0 hne1
      have hrc1 := (htail_props t1 ht1).2 p0
      have hrc2 := (htail_props t1 ht1).2 p1
      have hfin_eq : (⟨idx.1 + 1, by omega⟩ : Fin N) = ⟨N - k + p1.1, by omega⟩ :=
        Fin.ext (by dsimp [idx, p1]; omega)
      have hd1_eq : d1 = rc (tailOf t1 p1) - rc (tailOf t1 p0) := by
        change boxContent t1.1 ⟨idx.1 + 1, by omega⟩ - boxContent t1.1 ⟨N - k + p0.1, by omega⟩ = _
        rw [hfin_eq, hrc1, hrc2]
      have hne_row : t1.1 ⟨idx.1, by omega⟩ ≠ t1.1 ⟨idx.1 + 1, by omega⟩ := fun heq =>
        ne_of_lt hord (by
          change t1.1 ⟨N - k + p0.1, by omega⟩ = t1.1 ⟨N - k + p1.1, by omega⟩
          rw [← hfin_eq]; exact heq)
      have hd2_eq : d2 = -d1 := by
        rcases swapEntry_contents t1.1 idx hne_row with ⟨hc1, hc2⟩
        dsimp [d1, d2]; rw [hsw1, hc1, hc2]; ring
      have hdb : 2 ≤ |d1| ∧ |d1| ≤ (r : ℤ) - 2 :=
        ((axialDist_properties hk hr t1 idx).2.2.1 hne_row).mp (hsw1 ▸ u1.2)
      have hd1_neg : d1 < 0 := by
        rw [hd1_eq]; dsimp [rc]
        have hmono : σ (tailOf t1 p1) ≤ σ (tailOf t1 p0) := hσ_anti (le_of_lt hord)
        have hltv : (tailOf t1 p0).1 < (tailOf t1 p1).1 := hord
        omega
      set δ : ℤ := rc (tailOf t1 p0) - rc (tailOf t1 p1)
      have hδ_eq : δ = -d1 := by dsimp [δ]; rw [hd1_eq]; ring
      have hδ_bnd : 2 ≤ δ ∧ δ ≤ (r : ℤ) - 2 := by rw [abs_of_neg hd1_neg] at hdb; omega
      have hinv_eq : invW (tailOf t1 p1) (tailOf t1 p0) =
          -(1 + axialCoeff q (-δ)) / (1 + axialCoeff q δ) := by
        dsimp [invW]; rw [if_pos hδ_bnd]
      have hden : 1 + axialCoeff q δ ≠ 0 :=
        one_add_axialCoeff_ne_zero hq (by omega)
          (by rw [abs_of_pos (by omega)]; exact hδ_bnd.1)
          (by rw [abs_of_pos (by omega)]; exact hδ_bnd.2)
      rw [hfactor, hinv_eq, hd2_eq, ← hδ_eq,
        show axialCoeff q (-δ) = axialCoeff q d1 by congr 1; omega]
      field_simp [hden]; ring
    have hinj := (htail_props t ht).1
    have hne : tailOf t ⟨i.1, by omega⟩ ≠ tailOf t ⟨i.1 + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hinj h); dsimp at this; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hc_step t u ht hu hsw hlt
    · have hsw' : t.1 = swapEntry u.1 ⟨N - k + i.1, by omega⟩ := by
        rw [hsw, swapEntry_self]
      have hlt' : tailOf u ⟨i.1, by omega⟩ < tailOf u ⟨i.1 + 1, by omega⟩ := by
        let idx0 : Fin (N - 1) := ⟨N - k + i.1, by omega⟩
        have h1 : tailOf u ⟨i.1, by omega⟩ = tailOf t ⟨i.1 + 1, by omega⟩ := by
          dsimp [tailOf]; rw [hsw]
          exact (swapEntry_apply_left t.1 idx0).trans
            (congrArg t.1 (Fin.ext (by dsimp [idx0]; omega)))
        have h2 : tailOf u ⟨i.1 + 1, by omega⟩ = tailOf t ⟨i.1, by omega⟩ := by
          dsimp [tailOf]; rw [hsw]
          have he : (⟨N - k + (i.1 + 1), by omega⟩ : Fin N) = ⟨idx0.1 + 1, by omega⟩ :=
            Fin.ext (by dsimp [idx0]; omega)
          rw [he]; exact swapEntry_apply_right t.1 idx0
        rw [h1, h2]; exact hgt
      have := hc_step u t hu ht hsw' hlt'
      dsimp at this ⊢; linear_combination this
  have heig_gen : ∀ i : Fin (k - 1),
      wenzlGenOp q μ ⟨N - k + i.1, by omega⟩ (∑ t ∈ S, c t • tBasis t) =
        -(∑ t ∈ S, c t • tBasis t) := by
    intro i
    let idx : Fin (N - 1) := ⟨N - k + i.1, by omega⟩
    have hne_all : ∀ t ∈ S, t.1 ⟨idx.1, by omega⟩ ≠ t.1 ⟨idx.1 + 1, by omega⟩ := by
      intro t ht heq
      have hinj := (htail_props t ht).1
      have : tailOf t ⟨i.1, by omega⟩ = tailOf t ⟨i.1 + 1, by omega⟩ :=
        heq.trans (congrArg t.1 (Fin.ext (by dsimp [idx]; omega)))
      have := congrArg Fin.val (hinj this); dsimp at this; omega
    let Sadm : Finset (KRTableau μ) := S.filter fun t => IsKRTableau μ (swapEntry t.1 idx)
    let Sbad : Finset (KRTableau μ) := S.filter fun t => ¬IsKRTableau μ (swapEntry t.1 idx)
    have hsplit : ∑ t ∈ S, c t • tBasis t =
        (∑ t ∈ Sadm, c t • tBasis t) + (∑ t ∈ Sbad, c t • tBasis t) :=
      (Finset.sum_filter_add_sum_filter_not S
        (fun t : KRTableau μ => IsKRTableau μ (swapEntry t.1 idx)) _).symm
    rw [hsplit, map_add, neg_add]
    congr 1
    · let dOf : KRTableau μ → ℤ := fun t =>
        boxContent t.1 ⟨idx.1 + 1, by omega⟩ - boxContent t.1 ⟨idx.1, by omega⟩
      let sw : (t : KRTableau μ) → t ∈ Sadm → KRTableau μ := fun t ht =>
        ⟨swapEntry t.1 idx, (Finset.mem_filter.mp ht).2⟩
      have hsw_S : ∀ (t : KRTableau μ) (ht : t ∈ Sadm), sw t ht ∈ S := by
        intro t ht
        have ht_base := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
        change swapEntry t.1 idx ⟨s.1, by omega⟩ = u0.1 s
        have h1 : s.1 ≠ idx.1 := by dsimp [idx]; omega
        have h2 : s.1 ≠ idx.1 + 1 := by dsimp [idx]; omega
        rw [swapEntry_apply_of_ne _ _ _ h1 h2, ht_base s]
      have hsw_mem : ∀ (t : KRTableau μ) (ht : t ∈ Sadm), sw t ht ∈ Sadm := fun t ht =>
        Finset.mem_filter.mpr ⟨hsw_S t ht, by
          change IsKRTableau μ (swapEntry (swapEntry t.1 idx) idx)
          rw [swapEntry_self]; exact t.2⟩
      have hsw_inv : ∀ (t : KRTableau μ) (ht : t ∈ Sadm),
          sw (sw t ht) (hsw_mem t ht) = t := fun t _ => Subtype.ext (swapEntry_self t.1 idx)
      rw [map_sum]
      have hexp : ∑ t ∈ Sadm, wenzlGenOp q μ idx (c t • tBasis t) =
          ∑ t ∈ Sadm.attach,
            ((c t.1 * axialCoeff q (dOf t.1)) • tBasis t.1 +
              (c t.1 * (1 + axialCoeff q (dOf t.1))) • tBasis (sw t.1 t.2)) := by
        rw [← Finset.sum_attach Sadm]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hne := hne_all t.1 (Finset.mem_filter.mp t.2).1
        rw [map_smul, ((wenzlGenOp_cases hk hr hq idx t.1).2 hne).1 (sw t.1 t.2) rfl,
          smul_add, smul_smul, smul_smul]
      rw [hexp, Finset.sum_add_distrib]
      have hreidx :
          ∑ t ∈ Sadm.attach,
            (c t.1 * (1 + axialCoeff q (dOf t.1))) • tBasis (sw t.1 t.2) =
          ∑ t ∈ Sadm.attach,
            (c (sw t.1 t.2) * (1 + axialCoeff q (dOf (sw t.1 t.2)))) • tBasis t.1 := by
        refine Finset.sum_bij (fun t _ => ⟨sw t.1 t.2, hsw_mem t.1 t.2⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun a _ b _ h => Subtype.ext (by
            have hv : sw a.1 a.2 = sw b.1 b.2 := congrArg Subtype.val h
            have := congrArg (fun x => swapEntry x.1 idx) hv
            simp only [sw, swapEntry_self] at this
            exact Subtype.ext this))
          (fun b _ => ⟨⟨sw b.1 b.2, hsw_mem b.1 b.2⟩, Finset.mem_attach _ _,
            Subtype.ext (hsw_inv b.1 b.2)⟩)
          (fun a _ => by
            have hinv : sw (sw a.1 a.2) (hsw_mem a.1 a.2) = a.1 := hsw_inv a.1 a.2
            rw [hinv])
      rw [hreidx, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_attach Sadm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← add_smul, ← neg_smul]
      congr 1
      have hrel := hc_swap_rel i t.1 (sw t.1 t.2)
        (Finset.mem_filter.mp t.2).1 (hsw_S t.1 t.2) rfl
      dsimp [dOf, idx] at hrel ⊢
      linear_combination hrel
    · rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases Finset.mem_filter.mp ht with ⟨htS, hnot⟩
      rw [map_smul, ((wenzlGenOp_cases hk hr hq idx t).2 (hne_all t htS)).2 hnot, smul_neg]
  refine ⟨hN, S, t0, c, ht0_mem, hc_ne t0, ?_⟩
  let ρ' : HeckeAlgebra q k →ₐ[ℂ] Module.End ℂ (KRModule μ) :=
    (wenzlRep hk hr hq μ).comp (heckeShift q (N - k) (by omega))
  exact colAntisymSum_act_eig hq0 ρ' fun i => by
    simp only [ρ', AlgHom.comp_apply, heckeShift_gen, wenzlRep_gen]
    exact heig_gen i

/-! ## Section 5: The two-projector quotient algebra and inductive isomorphism theorem -/

def QuotRel (q : ℂ) (k r n : ℕ) (x y : HeckeAlgebra q n) : Prop :=
  x - y ∈ TwoSidedIdeal.span (twoProjectorGenerators q k r n)

abbrev QuotAlg (q : ℂ) (k r n : ℕ) : Type :=
  RingQuot (QuotRel q k r n)

noncomputable def quotMk (q : ℂ) (k r n : ℕ) :
    HeckeAlgebra q n →ₐ[ℂ] QuotAlg q k r n :=
  RingQuot.mkAlgHom ℂ (QuotRel q k r n)

lemma quotMk_surjective (q : ℂ) (k r n : ℕ) :
    Function.Surjective (quotMk q k r n) :=
  RingQuot.mkAlgHom_surjective ℂ (QuotRel q k r n)

lemma quotMk_eq_zero_iff (q : ℂ) (k r n : ℕ) (x : HeckeAlgebra q n) :
    quotMk q k r n x = 0 ↔
      x ∈ TwoSidedIdeal.span (twoProjectorGenerators q k r n) := by
  set I := TwoSidedIdeal.span (twoProjectorGenerators q k r n)
  constructor
  · intro hx
    let J : Submodule ℂ (HeckeAlgebra q n) :=
      { carrier := (I : Set (HeckeAlgebra q n))
        zero_mem' := I.zero_mem
        add_mem' := fun ha hb => I.add_mem ha hb
        smul_mem' := fun c a ha => by
          rw [Algebra.smul_def]; exact I.mul_mem_left _ _ ha }
    let lmulFun : HeckeAlgebra q n → Module.End ℂ (HeckeAlgebra q n ⧸ J) := fun a =>
      Submodule.mapQ J J (LinearMap.mulLeft ℂ a) (fun _ hz => I.mul_mem_left a _ hz)
    have hlmul_add : ∀ a b : HeckeAlgebra q n, lmulFun (a + b) = lmulFun a + lmulFun b :=
      fun a b => LinearMap.ext fun qz =>
        Submodule.Quotient.induction_on J qz fun z => by
          rw [LinearMap.add_apply]
          change J.mkQ ((a + b) * z) = J.mkQ (a * z) + J.mkQ (b * z)
          rw [add_mul, map_add]
    let lmul : HeckeAlgebra q n →ₐ[ℂ] Module.End ℂ (HeckeAlgebra q n ⧸ J) :=
      { toFun := lmulFun
        map_one' := LinearMap.ext fun qz => Submodule.Quotient.induction_on J qz fun z => by
          change Submodule.Quotient.mk (1 * z) = Submodule.Quotient.mk z; rw [one_mul]
        map_mul' := fun a b => LinearMap.ext fun qz =>
          Submodule.Quotient.induction_on J qz fun z => by
            change Submodule.Quotient.mk ((a * b) * z) =
              Submodule.Quotient.mk (a * (b * z)); rw [mul_assoc]
        map_zero' := by
          have h00 := hlmul_add 0 0
          rw [zero_add] at h00
          exact add_left_cancel (h00.symm.trans (add_zero (lmulFun 0)).symm)
        map_add' := hlmul_add
        commutes' := fun c => LinearMap.ext fun qz =>
          Submodule.Quotient.induction_on J qz fun z => by
            conv_rhs => rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
              Module.End.one_apply]
            change Submodule.Quotient.mk (p := J) (algebraMap ℂ (HeckeAlgebra q n) c * z) =
              c • Submodule.Quotient.mk (p := J) z
            rw [← Algebra.smul_def, Submodule.Quotient.mk_smul] }
    have hrel : ∀ ⦃a b : HeckeAlgebra q n⦄, QuotRel q k r n a b → lmul a = lmul b :=
      fun {a b} hab => LinearMap.ext fun qz =>
        Submodule.Quotient.induction_on J qz fun z => by
          change Submodule.Quotient.mk (a * z) = Submodule.Quotient.mk (b * z)
          rw [Submodule.Quotient.eq]
          have hmz : (a - b) * z ∈ J := I.mul_mem_right _ z hab
          rwa [sub_mul] at hmz
    have hgx : RingQuot.liftAlgHom ℂ ⟨lmul, hrel⟩ (quotMk q k r n x) = lmul x :=
      RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ x
    rw [hx, map_zero] at hgx
    have h0 : lmul x (Submodule.Quotient.mk 1) = 0 := by rw [← hgx]; rfl
    have hmem : x * 1 ∈ J := (Submodule.Quotient.mk_eq_zero J).mp h0
    rwa [mul_one] at hmem
  · intro hx
    have hrel : QuotRel q k r n x 0 := by change x - 0 ∈ I; simpa using hx
    simpa [quotMk] using RingQuot.mkAlgHom_rel ℂ hrel

lemma heckeIncl_span_le (q : ℂ) (k r : ℕ) {m n : ℕ} (h : m ≤ n)
    {x : HeckeAlgebra q m}
    (hx : x ∈ TwoSidedIdeal.span (twoProjectorGenerators q k r m)) :
    heckeIncl q h x ∈ TwoSidedIdeal.span (twoProjectorGenerators q k r n) := by
  set In := TwoSidedIdeal.span (twoProjectorGenerators q k r n)
  let J : TwoSidedIdeal (HeckeAlgebra q m) :=
    TwoSidedIdeal.mk'
      {z : HeckeAlgebra q m | heckeIncl q h z ∈ In}
      (by change heckeIncl q h 0 ∈ In; rw [map_zero]; exact In.zero_mem)
      (fun ha hb => by change heckeIncl q h (_ + _) ∈ In; rw [map_add]; exact In.add_mem ha hb)
      (fun ha => by change heckeIncl q h (-_) ∈ In; rw [map_neg]; exact In.neg_mem ha)
      (fun ha => by change heckeIncl q h (_ * _) ∈ In; rw [map_mul]; exact In.mul_mem_left _ _ ha)
      (fun ha => by change heckeIncl q h (_ * _) ∈ In; rw [map_mul]; exact In.mul_mem_right _ _ ha)
  have hle : TwoSidedIdeal.span (twoProjectorGenerators q k r m) ≤ J := by
    refine TwoSidedIdeal.span_le.mpr fun z hz => ?_
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    change heckeIncl q h z ∈ In
    rcases hz with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rw [heckeIncl_comp]
      exact TwoSidedIdeal.subset_span (Or.inl ⟨le_trans h1 h, rfl⟩)
    · rw [heckeIncl_comp]
      exact TwoSidedIdeal.subset_span (Or.inr ⟨le_trans h1 h, rfl⟩)
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp (hle hx)

noncomputable def quotIncl (q : ℂ) (k r : ℕ) {m n : ℕ} (h : m ≤ n) :
    QuotAlg q k r m →ₐ[ℂ] QuotAlg q k r n :=
  RingQuot.liftAlgHom ℂ
    ⟨(quotMk q k r n).comp (heckeIncl q h), fun a b hab => by
      have hmem := heckeIncl_span_le q k r h hab
      have h0 : quotMk q k r n (heckeIncl q h a - heckeIncl q h b) = 0 := by
        rw [← map_sub]; exact (quotMk_eq_zero_iff q k r n _).mpr hmem
      simpa [map_sub, sub_eq_zero] using h0⟩

lemma quotIncl_mk (q : ℂ) (k r : ℕ) {m n : ℕ} (h : m ≤ n)
    (x : HeckeAlgebra q m) :
    quotIncl q k r h (quotMk q k r m x) = quotMk q k r n (heckeIncl q h x) :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ x

noncomputable def krQuotMap {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) : QuotAlg q k r n →ₐ[ℂ] KREndProd k r n :=
  RingQuot.liftAlgHom ℂ
    ⟨krMap hk hr hq, fun a b hab => by
      have hker := twoProjectorSpan_le_kernel hk hr hq hab
      have h0 : krMap hk hr hq (a - b) = 0 := (mem_krQuotientKernel_iff hk hr hq _).mp hker
      rwa [map_sub, sub_eq_zero] at h0⟩

lemma krQuotMap_mk {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (x : HeckeAlgebra q n) :
    krQuotMap hk hr hq (quotMk q k r n x) = krMap hk hr hq x :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ x

lemma krQuotMap_surjective {q : ℂ} {k r n : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) : Function.Surjective (krQuotMap hk hr hq (n := n)) := by
  intro f
  rcases krMap_surjective hk hr hq f with ⟨x, rfl⟩
  exact ⟨quotMk q k r n x, krQuotMap_mk hk hr hq x⟩

lemma krMatUnit_apply_same {k r n : ℕ} (lam : KRDiagram k r n)
    (s t : KRTableau lam) (v : KRModule lam) :
    krMatUnit lam s t lam v = v t • tBasis s := by
  let dec : DecidableEq (KRDiagram k r n) := Classical.decEq _
  have h : krMatUnit lam s t lam =
      ({ toFun := fun w => w t • tBasis s
         map_add' := fun w1 w2 => by simp [add_smul]
         map_smul' := fun c w => by simp [smul_smul] } : Module.End ℂ (KRModule lam)) :=
    @Pi.single_eq_same (KRDiagram k r n) (fun l => Module.End ℂ (KRModule l)) _ dec lam _
  exact congrFun (congrArg DFunLike.coe h) v

lemma krMatUnit_apply_ne {k r n : ℕ} {lam lam' : KRDiagram k r n} (hne : lam' ≠ lam)
    (s t : KRTableau lam) :
    krMatUnit lam s t lam' = 0 := by
  classical
  unfold krMatUnit
  exact Pi.single_eq_of_ne (M := fun l => Module.End ℂ (KRModule l)) hne _

lemma krMatUnit_mul_same {k r n : ℕ} (lam : KRDiagram k r n)
    (s t s' t' : KRTableau lam) :
    letI : DecidableEq (KRTableau lam) := Classical.decEq _
    krMatUnit lam s t * krMatUnit lam s' t' =
      if s' = t then krMatUnit lam s t' else 0 := by
  classical
  funext lam1
  by_cases h : lam1 = lam
  · subst h
    apply krModule_end_ext; intro v
    simp only [Pi.mul_apply, Module.End.mul_apply, krMatUnit_apply_same, map_smul, tBasis]
    by_cases h1 : s' = t
    · subst h1; simp [krMatUnit_apply_same, tBasis]
    · simp [h1]
  · simp only [Pi.mul_apply, krMatUnit_apply_ne h, mul_zero]
    split_ifs <;> simp [krMatUnit_apply_ne h]

lemma krMatUnit_decomp {k r n : ℕ} (f : KREndProd k r n) :
    f = ∑ lam : KRDiagram k r n, ∑ s : KRTableau lam, ∑ t : KRTableau lam,
      (f lam (tBasis t) s) • krMatUnit lam s t := by
  classical
  funext lam0
  apply krModule_end_ext; intro v
  simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single lam0
    (fun lam _ hne => by simp [krMatUnit_apply_ne (Ne.symm hne)])
    (fun h => absurd (Finset.mem_univ lam0) h)]
  funext s0
  simp only [Finset.sum_apply, Pi.smul_apply, krMatUnit_apply_same, smul_eq_mul, tBasis]
  rw [Finset.sum_eq_single s0
    (fun s _ hne => Finset.sum_eq_zero fun t _ => by simp [Ne.symm hne])
    (fun h => absurd (Finset.mem_univ s0) h)]
  rw [Finset.sum_eq_single v
    (fun t _ hne => by simp [hne])
    (fun h => absurd (Finset.mem_univ v) h)]
  simp

lemma finrank_krEndProd (k r n : ℕ) :
    Module.finrank ℂ (KREndProd k r n) =
      ∑ lam : KRDiagram k r n, Fintype.card (KRTableau lam) ^ 2 := by
  unfold KREndProd; rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun lam _ => ?_
  unfold Module.End KRModule
  rw [Module.finrank_linearMap, Module.finrank_fintype_fun_eq_card, sq]

lemma wenzlRep_incl_snoc {q : ℂ} {k r m : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (μ : KRDiagram k r (m + 1))
    {a : Fin k} (ha : isKRRem (k := k) (r := r) μ.1 a)
    (x : HeckeAlgebra q m) :
    let emb : KRModule (remDiagram μ ha) →ₗ[ℂ] KRModule μ :=
      { toFun := fun v => ∑ u : KRTableau (remDiagram μ ha),
          v u • tBasis (snocTableau (ha := ha) u)
        map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by simp [smul_smul, Finset.smul_sum] }
    ∀ v : KRModule (remDiagram μ ha),
      wenzlRep hk hr hq μ (heckeIncl q (Nat.le_succ m) x) (emb v) =
        emb (wenzlRep hk hr hq (remDiagram μ ha) x v) := by
  classical
  intro emb
  have hemb_basis : ∀ u : KRTableau (remDiagram μ ha),
      emb (tBasis u) = tBasis (snocTableau (ha := ha) u) := by
    intro u; dsimp [emb]
    rw [Finset.sum_eq_single u (fun u' _ hne => by simp [tBasis, hne])
      (fun h => absurd (Finset.mem_univ u) h)]
    simp [tBasis]
  have hpref_snoc : ∀ (row : Fin m → Fin k) (l : ℕ), l ≤ m →
      prefixShape (Fin.snoc row a) l = prefixShape row l := by
    intro row l hl; funext j
    simp only [prefixShape]
    refine Finset.card_bij (fun s hs => ⟨s.1, by
        have := (Finset.mem_filter.mp hs).2.1; omega⟩)
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hlt : s.1 < m := by omega
        have hsn : s = (⟨s.1, hlt⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hsn, Fin.snoc_castSucc] at hs
        exact ⟨hs.1, hs.2⟩)
      (fun a1 _ a2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun s hs => ⟨s.castSucc, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
          Fin.snoc_castSucc] at hs ⊢
        exact hs, Fin.ext rfl⟩)
  have hgen : ∀ (i : Fin (m - 1)) (v : KRModule (remDiagram μ ha)),
      wenzlGenOp q μ ⟨i.1, by omega⟩ (emb v) =
        emb (wenzlGenOp q (remDiagram μ ha) i v) := by
    intro i v
    have hbasis : ∀ u : KRTableau (remDiagram μ ha),
        wenzlGenOp q μ ⟨i.1, by omega⟩ (emb (tBasis u)) =
          emb (wenzlGenOp q (remDiagram μ ha) i (tBasis u)) := by
      intro u
      have hi_bound : i.1 < m - 1 := i.2
      have hi1_lt : i.1 + 1 < m := by omega
      have hi0_lt : i.1 < m := by omega
      let idx : Fin (m + 1 - 1) := ⟨i.1, hi0_lt⟩
      have hsw_snoc : swapEntry (Fin.snoc u.1 a) idx = Fin.snoc (swapEntry u.1 i) a := by
        funext s
        refine Fin.lastCases ?_ (fun s0 => ?_) s
        · have h1 : (Fin.last m).1 ≠ idx.1 := by simp [idx]; omega
          have h2 : (Fin.last m).1 ≠ idx.1 + 1 := by simp [idx]; omega
          rw [swapEntry_apply_of_ne _ idx (Fin.last m) h1 h2, Fin.snoc_last, Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
          by_cases h1 : s0.1 = i.1
          · have hs1 : s0.castSucc = ⟨idx.1, by omega⟩ := Fin.ext h1
            have hs1' : s0 = ⟨i.1, hi0_lt⟩ := Fin.ext h1
            rw [hs1, hs1', swapEntry_apply_left, swapEntry_apply_left]
            exact Fin.snoc_castSucc (α := fun _ : Fin (m + 1) => Fin k) a u.1 ⟨i.1 + 1, hi1_lt⟩
          · by_cases h2 : s0.1 = i.1 + 1
            · have hs2 : s0.castSucc = ⟨idx.1 + 1, by omega⟩ := Fin.ext h2
              have hs2' : s0 = ⟨i.1 + 1, hi1_lt⟩ := Fin.ext h2
              rw [hs2, hs2', swapEntry_apply_right, swapEntry_apply_right]
              exact Fin.snoc_castSucc (α := fun _ : Fin (m + 1) => Fin k) a u.1 ⟨i.1, hi0_lt⟩
            · have h1' : s0.castSucc.1 ≠ idx.1 := h1
              have h2' : s0.castSucc.1 ≠ idx.1 + 1 := h2
              rw [swapEntry_apply_of_ne _ idx s0.castSucc h1' h2',
                swapEntry_apply_of_ne _ i s0 h1 h2, Fin.snoc_castSucc]
      have hcont : ∀ s : Fin m,
          boxContent (Fin.snoc u.1 a) s.castSucc = boxContent u.1 s := fun s => by
        dsimp [boxContent]; rw [Fin.snoc_castSucc, hpref_snoc u.1 s.1 (by omega)]
      have hd_eq :
          boxContent (snocTableau (ha := ha) u).1 ⟨idx.1 + 1, by omega⟩ -
            boxContent (snocTableau (ha := ha) u).1 ⟨idx.1, by omega⟩ =
          boxContent u.1 ⟨i.1 + 1, hi1_lt⟩ - boxContent u.1 ⟨i.1, hi0_lt⟩ :=
        congrArg₂ Sub.sub (hcont ⟨i.1 + 1, hi1_lt⟩) (hcont ⟨i.1, hi0_lt⟩)
      have hadm_iff :
          IsKRTableau μ (swapEntry (snocTableau (ha := ha) u).1 idx) ↔
            IsKRTableau (remDiagram μ ha) (swapEntry u.1 i) := by
        rw [isKRTableau_swapEntry_iff, isKRTableau_swapEntry_iff]
        have hp : prefixShape (snocTableau (ha := ha) u).1 idx.1 = prefixShape u.1 i.1 :=
          hpref_snoc u.1 i.1 (by omega)
        have he : (snocTableau (ha := ha) u).1 ⟨idx.1 + 1, by omega⟩ = u.1 ⟨i.1 + 1, hi1_lt⟩ :=
          Fin.snoc_castSucc (α := fun _ : Fin (m + 1) => Fin k) a u.1 ⟨i.1 + 1, hi1_lt⟩
        rw [hp, he]
      have h1eq : (snocTableau (ha := ha) u).1 ⟨idx.1, by omega⟩ = u.1 ⟨i.1, hi0_lt⟩ :=
        Fin.snoc_castSucc (α := fun _ : Fin (m + 1) => Fin k) a u.1 ⟨i.1, hi0_lt⟩
      have h2eq : (snocTableau (ha := ha) u).1 ⟨idx.1 + 1, by omega⟩ =
          u.1 ⟨i.1 + 1, hi1_lt⟩ :=
        Fin.snoc_castSucc (α := fun _ : Fin (m + 1) => Fin k) a u.1 ⟨i.1 + 1, hi1_lt⟩
      rw [hemb_basis]
      by_cases heq : u.1 ⟨i.1, by omega⟩ = u.1 ⟨i.1 + 1, by omega⟩
      · have heq' : (snocTableau (ha := ha) u).1 ⟨idx.1, by omega⟩ =
            (snocTableau (ha := ha) u).1 ⟨idx.1 + 1, by omega⟩ := by rw [h1eq, h2eq, heq]
        rw [(wenzlGenOp_cases hk hr hq idx _).1 heq',
          (wenzlGenOp_cases hk hr hq i u).1 heq, map_smul, hemb_basis]
      · have heq' : (snocTableau (ha := ha) u).1 ⟨idx.1, by omega⟩ ≠
            (snocTableau (ha := ha) u).1 ⟨idx.1 + 1, by omega⟩ := by rwa [h1eq, h2eq]
        by_cases hadm : IsKRTableau (remDiagram μ ha) (swapEntry u.1 i)
        · let u' : KRTableau (remDiagram μ ha) := ⟨swapEntry u.1 i, hadm⟩
          have hu' : (snocTableau (ha := ha) u').1 =
              swapEntry (snocTableau (ha := ha) u).1 idx := hsw_snoc.symm
          rw [((wenzlGenOp_cases hk hr hq idx _).2 heq').1 (snocTableau (ha := ha) u') hu',
            ((wenzlGenOp_cases hk hr hq i u).2 heq).1 u' rfl,
            map_add, map_smul, map_smul, hemb_basis, hemb_basis, hd_eq]
        · have hadm' : ¬IsKRTableau μ (swapEntry (snocTableau (ha := ha) u).1 idx) :=
            fun h => hadm (hadm_iff.mp h)
          rw [((wenzlGenOp_cases hk hr hq idx _).2 heq').2 hadm',
            ((wenzlGenOp_cases hk hr hq i u).2 heq).2 hadm, map_neg, hemb_basis]
    have hv : v = ∑ u : KRTableau (remDiagram μ ha), v u • tBasis u := by
      funext u0; simp [tBasis, Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, hbasis]
  exact hecke_induction
    (P := fun y => ∀ v, wenzlRep hk hr hq μ (heckeIncl q (Nat.le_succ m) y) (emb v) =
      emb (wenzlRep hk hr hq (remDiagram μ ha) y v))
    (fun c v => by simp [Algebra.algebraMap_eq_smul_one])
    (fun i v => by simp [heckeIncl_gen, wenzlRep_gen, hgen i v])
    (fun _ _ ha' hb' v => by simp [ha', hb'])
    (fun _ _ ha' hb' v => by simp [Module.End.mul_apply, ha', hb']) x

lemma krMatUnit_mul_incl_matUnit {q : ℂ} {k r m : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (μ : KRDiagram k r (m + 1)) (s t : KRTableau μ)
    (u0 : KRTableau (remDiagram μ (initTableauRem t)))
    {p : HeckeAlgebra q m}
    (hp : krMap hk hr hq p =
      krMatUnit (remDiagram μ (initTableauRem t)) (initTableau t) u0) :
    krMatUnit μ s t * krMap hk hr hq (heckeIncl q (Nat.le_succ m) p) =
      krMatUnit μ s (snocTableau (ha := initTableauRem t) u0) := by
  classical
  funext μ1
  by_cases hμ : μ1 = μ
  · subst μ1
    apply krModule_end_ext; intro v
    simp only [Pi.mul_apply, Module.End.mul_apply, krMatUnit_apply_same]
    congr 1
    let av := v.1 (Fin.last m)
    let hav := initTableauRem v
    let uv := initTableau v
    have hv_eq : tBasis v = tBasis (snocTableau (ha := hav) uv) := by
      rw [snocTableau_initTableau]
    have hinter := wenzlRep_incl_snoc hk hr hq μ hav p (tBasis uv)
    dsimp at hinter
    have hemb_uv : (∑ u : KRTableau (remDiagram μ hav),
        tBasis uv u • tBasis (snocTableau (ha := hav) u)) =
        tBasis (snocTableau (ha := hav) uv) := by
      rw [Finset.sum_eq_single uv (fun u _ hne => by simp [tBasis, hne])
        (fun h => absurd (Finset.mem_univ uv) h)]
      simp [tBasis]
    rw [hemb_uv] at hinter
    change wenzlRep hk hr hq μ (heckeIncl q (Nat.le_succ m) p) (tBasis v) t = _
    rw [hv_eq, hinter]
    have hrep : wenzlRep hk hr hq (remDiagram μ hav) p =
        krMap hk hr hq p (remDiagram μ hav) := rfl
    rw [hrep, hp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hν : remDiagram μ hav = remDiagram μ (initTableauRem t)
    · have ha_eq : v.1 (Fin.last m) = t.1 (Fin.last m) := by
        by_contra hne
        have := congrFun (congrArg Subtype.val hν) (v.1 (Fin.last m))
        simp only [remDiagram, decShape, ↓reduceIte, if_neg hne] at this
        have h1 : 1 ≤ μ.1 (v.1 (Fin.last m)) := hav.1; omega
      have hcast_gen : ∀ {c1 c2 : Fin k} (hc : c1 = c2)
          (h1 : isKRRem (k := k) (r := r) μ.1 c1) (h2 : isKRRem (k := k) (r := r) μ.1 c2)
          (h : remDiagram μ h1 = remDiagram μ h2) (u : KRTableau (remDiagram μ h1)),
          snocTableau (ha := h1) u = snocTableau (ha := h2) (h ▸ u) := by
        intro c1 c2 hc h1 h2 h u; subst hc; rfl
      have hcast : ∀ (u : KRTableau (remDiagram μ hav)),
          snocTableau (ha := hav) u =
            snocTableau (ha := initTableauRem t) (hν ▸ u) :=
        hcast_gen ha_eq hav (initTableauRem t) hν
      have hval_gen : ∀ {ν1 ν2 : KRDiagram k r m} (h : ν1 = ν2)
          (x y : KRTableau ν2) (w : KRTableau ν1),
          krMatUnit ν2 x y ν1 (tBasis w) =
            (if h ▸ w = y then (1 : ℂ) else 0) • tBasis (h.symm ▸ x) := by
        intro ν1 ν2 h x y w; subst h
        rw [krMatUnit_apply_same, tBasis_apply]
        by_cases hyw : y = w
        · subst y; rw [if_pos rfl]
        · rw [if_neg hyw, if_neg (Ne.symm hyw)]
      rw [hval_gen hν (initTableau t) u0 uv]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (hν.symm ▸ initTableau t)
        (fun u _ hne => by rw [tBasis_apply _ u, if_neg hne, mul_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [tBasis_apply, if_pos rfl, mul_one]
      have hsymm_cancel : ∀ {ν1 ν2 : KRDiagram k r m} (h : ν1 = ν2) (x : KRTableau ν2),
          h ▸ (h.symm ▸ x) = x := by intro _ _ h _; subst h; rfl
      have htsn : snocTableau (ha := hav) (hν.symm ▸ initTableau t) = t := by
        rw [hcast, hsymm_cancel hν, snocTableau_initTableau]
      rw [tBasis_apply _ t, if_pos htsn.symm, mul_one]
      have hiff : (hν ▸ uv = u0) ↔ v = snocTableau (ha := initTableauRem t) u0 := by
        constructor
        · intro he; rw [← snocTableau_initTableau v, hcast, he]
        · intro he
          have hsn : snocTableau (ha := initTableauRem t) (hν ▸ uv) =
              snocTableau (ha := initTableauRem t) u0 := by
            rw [← hcast, snocTableau_initTableau, he]
          apply Subtype.ext; funext i0
          have hi := congrFun (congrArg Subtype.val hsn) i0.castSucc
          simpa [snocTableau] using hi
      rw [← hv_eq, tBasis_apply v _]
      by_cases hc : hν ▸ uv = u0
      · rw [if_pos hc, if_pos (hiff.mp hc).symm]
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h.symm))]
    · rw [krMatUnit_apply_ne hν, LinearMap.zero_apply]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      have hne_v : snocTableau (ha := initTableauRem t) u0 ≠ v := by
        intro he; apply hν
        have ha_eq : v.1 (Fin.last m) = t.1 (Fin.last m) := by
          rw [← he]; simp [snocTableau]
        apply Subtype.ext; dsimp only [remDiagram]; rw [ha_eq]
      rw [← hv_eq, tBasis_apply v _, if_neg hne_v]
  · simp [krMatUnit_apply_ne hμ]

lemma incl_matUnit_mul_krMatUnit {q : ℂ} {k r m : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) (ν : KRDiagram k r m) (u1 u2 : KRTableau ν)
    {p : HeckeAlgebra q m} (hp : krMap hk hr hq p = krMatUnit ν u1 u2)
    (μ' : KRDiagram k r (m + 1)) (s' t' : KRTableau μ') :
    letI := Classical.decEq (KRDiagram k r m)
    letI := Classical.decEq (KRTableau ν)
    krMap hk hr hq (heckeIncl q (Nat.le_succ m) p) * krMatUnit μ' s' t' =
      if h : remDiagram μ' (initTableauRem s') = ν then
        if h ▸ initTableau s' = u2 then
          krMatUnit μ' (snocTableau (ha := initTableauRem s') (h.symm ▸ u1)) t'
        else 0
      else 0 := by
  classical
  funext μ1
  by_cases hμ : μ1 = μ'
  · subst μ1
    apply krModule_end_ext; intro v
    simp only [Pi.mul_apply, Module.End.mul_apply, krMatUnit_apply_same, map_smul]
    let has := initTableauRem s'
    let us := initTableau s'
    have hs_eq : tBasis s' = tBasis (snocTableau (ha := has) us) := by
      rw [snocTableau_initTableau]
    have hinter := wenzlRep_incl_snoc hk hr hq μ' has p (tBasis us)
    dsimp at hinter
    have hemb_us : (∑ u : KRTableau (remDiagram μ' has),
        tBasis us u • tBasis (snocTableau (ha := has) u)) =
        tBasis (snocTableau (ha := has) us) := by
      rw [Finset.sum_eq_single us (fun u _ hne => by simp [tBasis, hne])
        (fun h => absurd (Finset.mem_univ us) h)]
      simp [tBasis]
    rw [hemb_us] at hinter
    change tBasis v t' • wenzlRep hk hr hq μ' (heckeIncl q (Nat.le_succ m) p) (tBasis s') = _
    rw [hs_eq, hinter]
    have hrep : wenzlRep hk hr hq (remDiagram μ' has) p =
        krMap hk hr hq p (remDiagram μ' has) := rfl
    rw [hrep, hp]
    by_cases h : remDiagram μ' has = ν
    · rw [dif_pos h]
      have hval : krMatUnit ν u1 u2 (remDiagram μ' has) (tBasis us) =
          (if h ▸ us = u2 then (1 : ℂ) else 0) • tBasis (h.symm ▸ u1) := by
        cases h
        rw [krMatUnit_apply_same, tBasis_apply]
        by_cases h2 : u2 = us
        · subst u2; rw [if_pos rfl]
        · rw [if_neg h2, if_neg (Ne.symm h2)]
      rw [hval]
      by_cases hu : h ▸ us = u2
      · rw [if_pos hu, if_pos hu, one_smul,
          Finset.sum_eq_single (h.symm ▸ u1) (fun u _ hne => by simp [tBasis, hne])
            (fun hc => absurd (Finset.mem_univ _) hc)]
        simp [krMatUnit_apply_same, tBasis]
      · rw [if_neg hu, if_neg hu]; simp
    · rw [dif_neg h, krMatUnit_apply_ne h, LinearMap.zero_apply]; simp
  · simp only [Pi.mul_apply, krMatUnit_apply_ne hμ, mul_zero]
    split_ifs <;> simp [krMatUnit_apply_ne hμ]

/-- Dimension-comparison criterion: a surjective `ℂ`-linear map `L : U →ₗ[ℂ] V` onto a
finite-dimensional space `V` is bijective whenever `U` is spanned by a finite family indexed by `ι`
with `card ι ≤ finrank ℂ V`. -/
lemma bijective_of_surjective_of_span_le_card {U V ι : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [Fintype ι]
    (L : U →ₗ[ℂ] V) (hsurj : Function.Surjective L)
    (fam : ι → U) (hspan : (⊤ : Submodule ℂ U) ≤ Submodule.span ℂ (Set.range fam))
    (hcard : Fintype.card ι ≤ Module.finrank ℂ V) :
    Function.Bijective L := by
  classical
  refine ⟨?_, hsurj⟩
  let S : Finset U := Finset.univ.image fam
  have hS_set : (S : Set U) = Set.range fam := by simp [S]
  have hS_top : Submodule.span ℂ (S : Set U) = ⊤ := top_unique (hS_set ▸ hspan)
  have hfin : Module.Finite ℂ U := ⟨⟨S, hS_top⟩⟩
  have htop_eq : Module.finrank ℂ (⊤ : Submodule ℂ U) = Module.finrank ℂ U :=
    (Submodule.topEquiv (R := ℂ) (M := U)).finrank_eq
  have hfinU : Module.finrank ℂ U ≤ Fintype.card ι := by
    calc Module.finrank ℂ U
        = Module.finrank ℂ (⊤ : Submodule ℂ U) := htop_eq.symm
      _ = Module.finrank ℂ (Submodule.span ℂ (S : Set U)) := by rw [hS_top]
      _ ≤ S.card := finrank_span_le_card (S : Set U) |> le_trans <| by simp
      _ ≤ Fintype.card ι := Finset.card_image_le
  have hrr := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj,
    (Submodule.topEquiv (R := ℂ) (M := V)).finrank_eq] at hrr
  have hker0 : Module.finrank ℂ (LinearMap.ker L) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

lemma quotAlg_span_one {q : ℂ} {k r n : ℕ} (hn : n ≤ 1) :
    (⊤ : Submodule ℂ (QuotAlg q k r n)) ≤
      Submodule.span ℂ (Set.range fun _ : Unit => (1 : QuotAlg q k r n)) := by
  intro z _
  rcases quotMk_surjective q k r n z with ⟨x, rfl⟩
  have hscalar : ∃ c : ℂ, x = algebraMap ℂ (HeckeAlgebra q n) c :=
    hecke_induction (P := fun y => ∃ c : ℂ, y = algebraMap ℂ (HeckeAlgebra q n) c)
      (fun c => ⟨c, rfl⟩)
      (fun i => absurd i.2 (by omega))
      (fun _ _ ⟨c1, hc1⟩ ⟨c2, hc2⟩ => ⟨c1 + c2, by rw [hc1, hc2, map_add]⟩)
      (fun _ _ ⟨c1, hc1⟩ ⟨c2, hc2⟩ => ⟨c1 * c2, by rw [hc1, hc2, map_mul]⟩) x
  rcases hscalar with ⟨c, rfl⟩
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(), rfl⟩)

/-- Inductive step `N → N + 1` (`N = m + 1 ≥ 1`): if `krQuotMap` is bijective at `N`, then
`krQuotMap` is bijective at `N + 1`. -/
lemma krQuotMap_bijective_step {q : ℂ} {k r m : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r)
    (ih : Function.Bijective (krQuotMap hk hr hq (n := m + 1))) :
    Function.Bijective (krQuotMap hk hr hq (n := m + 2)) := by
  classical
  let N : ℕ := m + 1
  let f0 : Fin k := ⟨0, by omega⟩
  let fk : Fin k := ⟨k - 1, by omega⟩
  let φ : QuotAlg q k r N ≃ₐ[ℂ] KREndProd k r N :=
    AlgEquiv.ofBijective (krQuotMap hk hr hq (n := N)) ih
  have hφ_symm_mk : ∀ x : HeckeAlgebra q N,
      φ.symm (krMap hk hr hq x) = quotMk q k r N x := fun x =>
    φ.injective (by simp [φ, krQuotMap_mk])
  let ι : QuotAlg q k r N →ₐ[ℂ] QuotAlg q k r (N + 1) :=
    quotIncl q k r (Nat.le_succ N)
  let E : (μ : KRDiagram k r N) → KRTableau μ → KRTableau μ → QuotAlg q k r (N + 1) :=
    fun μ s t => ι (φ.symm (krMatUnit μ s t))
  let gn : QuotAlg q k r (N + 1) := quotMk q k r (N + 1) (heckeGen q ⟨m, by omega⟩)
  let canonTab : ∀ {l : ℕ} (ν : KRDiagram k r l), KRTableau ν :=
    fun ν => Classical.choice (krTableau_nonempty hk hr ν)
  -- Whether `μ` is an interior `(k, r)`-diagram (not touching column wall or row wall).
  let isInterior : KRDiagram k r N → Prop := fun μ =>
    μ.1 fk = 0 ∧ μ.1 f0 - μ.1 fk < r - k
  -- Finite index type for our spanning generators of `QuotAlg q k r (N + 1)`:
  --   * `inl ⟨μ, inl ha, s, t⟩`: diagonal `gn`-generator at removable corner `a`
  --   * `inl ⟨μ, inr hint, s, t⟩`: `E μ s t` for interior `μ`
  --   * `inr ⟨μ, μ', a, b, hcond, s, t'⟩`: off-diagonal `gn`-generator when `dec μ a = dec μ' b`.
  let DiagTag (μ : KRDiagram k r N) : Type :=
    {a : Fin k // isKRRem (k := k) (r := r) μ.1 a} ⊕ PLift (isInterior μ)
  let DiagIdx : Type :=
    Σ μ : KRDiagram k r N, DiagTag μ × KRTableau μ × KRTableau μ
  let OffCond (μ μ' : KRDiagram k r N) (a b : Fin k) : Prop :=
    ∃ (ha : isKRRem (k := k) (r := r) μ.1 a) (hb : isKRRem (k := k) (r := r) μ'.1 b),
      μ ≠ μ' ∧ remDiagram μ ha = remDiagram μ' hb
  let OffIdx : Type :=
    Σ (μ : KRDiagram k r N) (μ' : KRDiagram k r N) (a : Fin k) (b : Fin k)
      (_ : PLift (OffCond μ μ' a b)),
      KRTableau μ × KRTableau μ'
  let GenIdx : Type := DiagIdx ⊕ OffIdx
  let genFam : GenIdx → QuotAlg q k r (N + 1)
    | Sum.inl ⟨μ, Sum.inl ⟨a, ha⟩, s, t⟩ =>
        let u0 := canonTab (remDiagram μ ha)
        E μ s (snocTableau (ha := ha) u0) * gn * E μ (snocTableau (ha := ha) u0) t
    | Sum.inl ⟨μ, Sum.inr _, s, t⟩ =>
        E μ s t
    | Sum.inr ⟨μ, μ', _, _, ⟨hcond⟩, s, t'⟩ =>
        let ha := hcond.choose
        let hb := hcond.choose_spec.choose
        let hν := hcond.choose_spec.choose_spec.2
        let u0 := canonTab (remDiagram μ ha)
        E μ s (snocTableau (ha := ha) u0) * gn *
          E μ' (snocTableau (ha := hb) (hν ▸ u0)) t'
  -- Step 1: Cardinality bound `card GenIdx ≤ finrank ℂ (KREndProd k r (N + 1))` by injection!
  have hcard : Fintype.card GenIdx ≤ Module.finrank ℂ (KREndProd k r (N + 1)) := by
    let AddTag (μ : KRDiagram k r N) : Type :=
      {c : Fin k // isKRAdd (k := k) (r := r) μ.1 c}
    have htag_eq : ∀ μ : KRDiagram k r N,
        Fintype.card (DiagTag μ) = Fintype.card (AddTag μ) := by
      intro μ
      have hcc := krCorner_count hk hr μ.2.1
      dsimp at hcc
      have hrem_c : Fintype.card {a : Fin k // isKRRem (k := k) (r := r) μ.1 a} =
          (Finset.univ.filter (isKRRem (k := k) (r := r) μ.1)).card :=
        Fintype.card_subtype _
      have hadd_c : Fintype.card (AddTag μ) =
          (Finset.univ.filter (isKRAdd (k := k) (r := r) μ.1)).card :=
        Fintype.card_subtype _
      rw [Fintype.card_sum, hrem_c, hadd_c]
      by_cases hint : isInterior μ
      · have hu : Unique (PLift (isInterior μ)) := ⟨⟨⟨hint⟩⟩, fun ⟨_⟩ => rfl⟩
        have hpl : Fintype.card (PLift (isInterior μ)) = 1 :=
          @Fintype.card_unique (PLift (isInterior μ)) hu _
        rw [hpl]; exact hcc.1 hint
      · have hpl : Fintype.card (PLift (isInterior μ)) = 0 :=
          @Fintype.card_eq_zero _ _ ⟨fun ⟨h⟩ => hint h⟩
        rw [hpl, Nat.add_zero]
        have hwall : 1 ≤ μ.1 fk ∨ μ.1 f0 - μ.1 fk = r - k := by
          have hw := μ.2.1.2 f0 fk
          dsimp [isInterior] at hint; omega
        exact hcc.2 hwall
    let tagEquiv : ∀ μ : KRDiagram k r N, DiagTag μ ≃ AddTag μ :=
      fun μ => Fintype.equivOfCardEq (htag_eq μ)
    let addDiag : ∀ (μ : KRDiagram k r N) (c : Fin k),
        isKRAdd (k := k) (r := r) μ.1 c → KRDiagram k r (N + 1) :=
      fun μ c hc => ⟨incShape μ.1 c, hc, by
        have := μ.2.2; simp [incShape, Finset.sum_add_distrib, this]⟩
    have hadd_rem : ∀ (μ : KRDiagram k r N) (c : Fin k)
        (hc : isKRAdd (k := k) (r := r) μ.1 c),
        isKRRem (k := k) (r := r) (addDiag μ c hc).1 c := fun μ c _ =>
      ⟨by simp [addDiag, incShape], by
        change IsKRAdmissibleShape k r (decShape (incShape μ.1 c) c)
        rw [decShape_incShape]; exact μ.2.1⟩
    have hadd_remEq : ∀ (μ : KRDiagram k r N) (c : Fin k)
        (hc : isKRAdd (k := k) (r := r) μ.1 c),
        remDiagram (addDiag μ c hc) (hadd_rem μ c hc) = μ := fun μ c _ =>
      Subtype.ext (decShape_incShape μ.1 c)
    let Target : Type := Σ lam : KRDiagram k r (N + 1), KRTableau lam × KRTableau lam
    have hjoin : ∀ {μ μ' : KRDiagram k r N} {a b : Fin k},
        OffCond μ μ' a b →
        a ≠ b ∧ incShape μ.1 b = incShape μ'.1 a ∧
          isKRAdd (k := k) (r := r) μ.1 b ∧ isKRAdd (k := k) (r := r) μ'.1 a := by
      intro μ μ' a b ⟨ha, hb, hne, hν⟩
      have hdec : decShape μ.1 a = decShape μ'.1 b := congrArg Subtype.val hν
      have hab : a ≠ b := by
        intro heq; subst heq; apply hne; apply Subtype.ext
        rw [← incShape_decShape ha.1, hdec, incShape_decShape hb.1]
      rcases krJoin_admissible hk μ.2.1 μ'.2.1 hab ha.1 hb.1 hdec with ⟨hinc, hadm⟩
      exact ⟨hab, hinc, hadm, by
        change IsKRAdmissibleShape k r (incShape μ'.1 a); rwa [← hinc]⟩
    let toTarget : GenIdx → Target
      | Sum.inl ⟨μ, tag, s, t⟩ =>
          let c := tagEquiv μ tag
          let lam := addDiag μ c.1 c.2
          let hrem := hadd_rem μ c.1 c.2
          let heq := (hadd_remEq μ c.1 c.2).symm
          ⟨lam, snocTableau (ha := hrem) (heq ▸ s), snocTableau (ha := hrem) (heq ▸ t)⟩
      | Sum.inr ⟨μ, μ', a, b, ⟨hcond⟩, s, t'⟩ =>
          let hj := hjoin hcond
          let lam := addDiag μ b hj.2.2.1
          let hrem1 := hadd_rem μ b hj.2.2.1
          let heq1 := (hadd_remEq μ b hj.2.2.1).symm
          let hlam_eq : lam = addDiag μ' a hj.2.2.2 := Subtype.ext hj.2.1
          let hrem2 : isKRRem (k := k) (r := r) lam.1 a := by
            refine ⟨?_, ?_⟩
            · change 1 ≤ incShape μ.1 b a; rw [hj.2.1]; simp [incShape]
            · change IsKRAdmissibleShape k r (decShape (incShape μ.1 b) a)
              rw [hj.2.1, decShape_incShape]; exact μ'.2.1
          let heq2 : μ' = remDiagram lam hrem2 :=
            Subtype.ext (by
              change μ'.1 = decShape (incShape μ.1 b) a
              rw [hj.2.1, decShape_incShape])
          ⟨lam, snocTableau (ha := hrem1) (heq1 ▸ s), snocTableau (ha := hrem2) (heq2 ▸ t')⟩
    have hsnoc_recover : ∀ {lam1 lam2 : KRDiagram k r (N + 1)}
        {c1 c2 : Fin k} {hr1 : isKRRem (k := k) (r := r) lam1.1 c1}
        {hr2 : isKRRem (k := k) (r := r) lam2.1 c2}
        {μ1 μ2 : KRDiagram k r N}
        {he1 : μ1 = remDiagram lam1 hr1} {he2 : μ2 = remDiagram lam2 hr2}
        {s1 : KRTableau μ1} {s2 : KRTableau μ2}
        (hlam : lam1 = lam2)
        (hT : (hlam ▸ snocTableau (ha := hr1) (he1 ▸ s1) : KRTableau lam2) =
          snocTableau (ha := hr2) (he2 ▸ s2)),
        ∃ (hc : c1 = c2) (hμ : μ1 = μ2), hμ ▸ s1 = s2 := by
      intro lam1 lam2 c1 c2 hr1 hr2 μ1 μ2 he1 he2 s1 s2 hlam hT
      subst hlam
      dsimp at hT
      have hc : c1 = c2 := by
        have := congrFun (congrArg Subtype.val hT) (Fin.last N)
        simpa [snocTableau] using this
      subst hc
      have hμ : μ1 = μ2 := he1.trans he2.symm
      subst hμ
      refine ⟨rfl, rfl, Subtype.ext (funext fun i0 => ?_)⟩
      have hi := congrFun (congrArg Subtype.val hT) i0.castSucc
      simp only [snocTableau, Fin.snoc_castSucc] at hi
      have hv1 : (he1 ▸ s1 : KRTableau (remDiagram lam1 hr1)).1 = s1.1 := by cases he1; rfl
      have hv2 : (he2 ▸ s2 : KRTableau (remDiagram lam1 hr2)).1 = s2.1 := by cases he2; rfl
      rwa [hv1, hv2] at hi
    have htarget_eq : ∀ {l1 l2 : KRDiagram k r (N + 1)}
        {x1 y1 : KRTableau l1} {x2 y2 : KRTableau l2}
        (h : (⟨l1, (x1, y1)⟩ : Target) = ⟨l2, (x2, y2)⟩),
        ∃ hl : l1 = l2,
          (hl ▸ x1 : KRTableau l2) = x2 ∧ (hl ▸ y1 : KRTableau l2) = y2 := by
      intro _ _ _ _ _ _ h; cases h; exact ⟨rfl, rfl, rfl⟩
    have hinj : Function.Injective toTarget := by
      intro g1 g2 heq
      rcases g1 with ⟨μ1, tag1, s1, t1⟩ | ⟨μ1, μ1', a1, b1, ⟨hc1⟩, s1, t1'⟩ <;>
        rcases g2 with ⟨μ2, tag2, s2, t2⟩ | ⟨μ2, μ2', a2, b2, ⟨hc2⟩, s2, t2'⟩
      · -- Diagonal vs Diagonal:
        rcases htarget_eq heq with ⟨hlam, hT1, hT2⟩
        rcases hsnoc_recover hlam hT1 with ⟨hc, hμ, hs⟩
        rcases hsnoc_recover hlam hT2 with ⟨_, _, ht⟩
        subst hμ
        have htag : tag1 = tag2 := (tagEquiv μ1).injective (Subtype.ext hc)
        subst htag; dsimp at hs ht; subst hs; subst ht; rfl
      · -- Diagonal vs Off-diagonal (impossible: last entries equal vs distinct):
        exfalso
        rcases htarget_eq heq with ⟨hlam, hT1, hT2⟩
        have h1 : (tagEquiv μ1 tag1).1 = b2 := (hsnoc_recover hlam hT1).choose
        have h2 : (tagEquiv μ1 tag1).1 = a2 := (hsnoc_recover hlam hT2).choose
        exact (hjoin hc2).1 (h2.symm.trans h1)
      · -- Off-diagonal vs Diagonal (impossible):
        exfalso
        rcases htarget_eq heq with ⟨hlam, hT1, hT2⟩
        have h1 : b1 = (tagEquiv μ2 tag2).1 := (hsnoc_recover hlam hT1).choose
        have h2 : a1 = (tagEquiv μ2 tag2).1 := (hsnoc_recover hlam hT2).choose
        exact (hjoin hc1).1 (h2.trans h1.symm)
      · -- Off-diagonal vs Off-diagonal:
        rcases htarget_eq heq with ⟨hlam, hT1, hT2⟩
        rcases hsnoc_recover hlam hT1 with ⟨hb, hμ, hs⟩
        rcases hsnoc_recover hlam hT2 with ⟨ha, hμ', ht'⟩
        subst hμ; subst hμ'; subst ha; subst hb
        dsimp at hs ht'; subst hs; subst ht'; rfl
    calc Fintype.card GenIdx
        ≤ Fintype.card Target := Fintype.card_le_of_injective toTarget hinj
      _ = ∑ lam : KRDiagram k r (N + 1), Fintype.card (KRTableau lam) ^ 2 := by
          simp [Target, Fintype.card_sigma, Fintype.card_prod, sq]
      _ = Module.finrank ℂ (KREndProd k r (N + 1)) := (finrank_krEndProd k r (N + 1)).symm
  -- Step 2: Spanning `⊤ ≤ Submodule.span ℂ (Set.range genFam)`!
  set W : Submodule ℂ (QuotAlg q k r (N + 1)) := Submodule.span ℂ (Set.range genFam)
  have hmem_gen : ∀ g : GenIdx, genFam g ∈ W := fun g => Submodule.subset_span ⟨g, rfl⟩
  -- Helper: embedding `H_m(q)` into `QuotAlg q k r (N + 1)` commutes with `gn` and intertwines `E`.
  let qm : HeckeAlgebra q m → QuotAlg q k r (N + 1) :=
    fun p => ι (quotMk q k r N (heckeIncl q (Nat.le_succ m) p))
  have hqm_comm : ∀ p : HeckeAlgebra q m, qm p * gn = gn * qm p := by
    intro p
    simp only [qm, ι, gn, quotIncl_mk, ← map_mul, heckeIncl_comp]
    congr 1
    exact heckeIncl_comm_gen q (by omega) p ⟨m, by omega⟩ (by dsimp; omega)
  have hE_mul_qm : ∀ (μ : KRDiagram k r N) (s t : KRTableau μ)
      (u0 : KRTableau (remDiagram μ (initTableauRem t))) (p : HeckeAlgebra q m),
      krMap hk hr hq p =
        krMatUnit (remDiagram μ (initTableauRem t)) (initTableau t) u0 →
      E μ s t * qm p = E μ s (snocTableau (ha := initTableauRem t) u0) := by
    intro μ s t u0 p hp
    dsimp [E, qm]
    rw [← hφ_symm_mk (heckeIncl q (Nat.le_succ m) p), ← map_mul, ← map_mul,
      krMatUnit_mul_incl_matUnit hk hr hq μ s t u0 hp]
  have hqm_mul_E : ∀ (ν : KRDiagram k r m) (u1 u2 : KRTableau ν) (p : HeckeAlgebra q m),
      krMap hk hr hq p = krMatUnit ν u1 u2 →
      ∀ (μ' : KRDiagram k r N) (s' t' : KRTableau μ'),
        qm p * E μ' s' t' =
          if h : remDiagram μ' (initTableauRem s') = ν then
            if h ▸ initTableau s' = u2 then
              E μ' (snocTableau (ha := initTableauRem s') (h.symm ▸ u1)) t'
            else 0
          else 0 := by
    intro ν u1 u2 p hp μ' s' t'
    dsimp [E, qm]
    rw [← hφ_symm_mk (heckeIncl q (Nat.le_succ m) p), ← map_mul, ← map_mul,
      incl_matUnit_mul_krMatUnit hk hr hq ν u1 u2 hp μ' s' t']
    split_ifs <;> simp
  -- Step 2a: every `E μ s t * gn * E μ' s' t'` lies in `W`!
  have hEgnE_mem : ∀ (μ : KRDiagram k r N) (s t : KRTableau μ)
      (μ' : KRDiagram k r N) (s' t' : KRTableau μ'),
      E μ s t * gn * E μ' s' t' ∈ W := by
    intro μ s t μ' s' t'
    let a := t.1 (Fin.last m)
    let ha : isKRRem (k := k) (r := r) μ.1 a := initTableauRem t
    let ν := remDiagram μ ha
    let u := initTableau t
    let u0 := canonTab ν
    let b := s'.1 (Fin.last m)
    let hb : isKRRem (k := k) (r := r) μ'.1 b := initTableauRem s'
    let ν' := remDiagram μ' hb
    let u' := initTableau s'
    rcases krMap_surjective hk hr hq (krMatUnit ν u u0) with ⟨pL, hpL⟩
    rcases krMap_surjective hk hr hq (krMatUnit ν u0 u) with ⟨pR, hpR⟩
    have hpD : krMap hk hr hq (pL * pR) = krMatUnit ν u u := by
      rw [map_mul, hpL, hpR, krMatUnit_mul_same, if_pos rfl]
    have hrewrite : E μ s t * gn * E μ' s' t' =
        E μ s t * gn * (qm (pL * pR) * E μ' s' t') := by
      have h1 : E μ s (snocTableau (ha := ha) u) = E μ s t := by
        rw [snocTableau_initTableau]
      conv_lhs => rw [← h1, ← hE_mul_qm μ s t u (pL * pR) hpD]
      rw [mul_assoc (E μ s t) (qm (pL * pR)) gn, hqm_comm, ← mul_assoc, mul_assoc]
    rw [hrewrite, hqm_mul_E ν u u (pL * pR) hpD μ' s' t']
    have hsymm_tab : ∀ {d1 d2 : KRDiagram k r m} (e : d1 = d2) (w : KRTableau d1),
        e.symm ▸ (e ▸ w) = w := by intro _ _ e _; subst e; rfl
    by_cases hν : remDiagram μ' hb = remDiagram μ ha
    · rw [dif_pos hν]
      by_cases hu : hν ▸ u' = u
      · rw [if_pos hu]
        have hsn' : snocTableau (ha := hb) (hν.symm ▸ u) = s' := by
          have : hν.symm ▸ u = u' := by rw [← hu]; exact hsymm_tab hν u'
          rw [this, snocTableau_initTableau]
        rw [hsn']
        -- Replace `(u, u')` by `(u0, hν.symm ▸ u0)`:
        have hcanon : E μ s t * gn * E μ' s' t' =
            E μ s (snocTableau (ha := ha) u0) * gn *
              E μ' (snocTableau (ha := hb) (hν.symm ▸ u0)) t' := by
          have hR := hqm_mul_E ν u0 u pR hpR μ' s' t'
          rw [dif_pos hν, if_pos hu] at hR
          have hqm_mul : qm pL * qm pR = qm (pL * pR) := by simp [qm, ← map_mul]
          have hassoc : E μ s t * qm pL * gn * (qm pR * E μ' s' t') =
              E μ s t * gn * (qm (pL * pR) * E μ' s' t') := by
            rw [mul_assoc (E μ s t) (qm pL) gn, hqm_comm pL, ← hqm_mul]
            simp only [mul_assoc]
          rw [← hE_mul_qm μ s t u0 pL hpL, ← hR, hassoc,
            hqm_mul_E ν u u (pL * pR) hpD μ' s' t', dif_pos hν, if_pos hu, hsn']
        rw [hcanon]
        by_cases hμμ : μ = μ'
        · subst μ'
          have hab : a = b := by
            by_contra hne
            have := congrFun (congrArg Subtype.val hν) b
            simp only [remDiagram, decShape, ↓reduceIte, if_neg (Ne.symm hne)] at this
            have h1b : 1 ≤ μ.1 b := hb.1; omega
          have hcast_sn : ∀ {c1 c2 : Fin k} (hc : c1 = c2)
              (h1 : isKRRem (k := k) (r := r) μ.1 c1) (h2 : isKRRem (k := k) (r := r) μ.1 c2)
              (e : remDiagram μ h1 = remDiagram μ h2) (w : KRTableau (remDiagram μ h2)),
              snocTableau (ha := h1) (e.symm ▸ w) = snocTableau (ha := h2) w := by
            intro c1 c2 hc _ _ _ _; subst hc; rfl
          rw [hcast_sn hab.symm hb ha hν u0]
          exact hmem_gen (Sum.inl ⟨μ, Sum.inl ⟨a, ha⟩, s, t'⟩)
        · exact hmem_gen (Sum.inr ⟨μ, μ', a, b, ⟨⟨ha, hb, hμμ, hν.symm⟩⟩, s, t'⟩)
      · rw [if_neg hu, mul_zero]; exact W.zero_mem
    · rw [dif_neg hν, mul_zero]; exact W.zero_mem
  -- Step 2b: every `ι x * gn * ι y` lies in `W`!
  have hιgnι_mem : ∀ x y : QuotAlg q k r N, ι x * gn * ι y ∈ W := by
    intro x y
    have hx : x = ∑ μ : KRDiagram k r N, ∑ s : KRTableau μ, ∑ t : KRTableau μ,
        (φ x μ (tBasis t) s) • φ.symm (krMatUnit μ s t) := by
      conv_lhs => rw [← φ.symm_apply_apply x, krMatUnit_decomp (φ x)]
      simp only [map_sum, map_smul]
    have hy : y = ∑ μ' : KRDiagram k r N, ∑ s' : KRTableau μ', ∑ t' : KRTableau μ',
        (φ y μ' (tBasis t') s') • φ.symm (krMatUnit μ' s' t') := by
      conv_lhs => rw [← φ.symm_apply_apply y, krMatUnit_decomp (φ y)]
      simp only [map_sum, map_smul]
    rw [hx, hy]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    exact W.sum_mem fun μ' _ => W.sum_mem fun s' _ => W.sum_mem fun t' _ =>
      W.smul_mem _ <| W.sum_mem fun μ _ => W.sum_mem fun s _ => W.sum_mem fun t _ =>
        W.smul_mem _ (hEgnE_mem μ s t μ' s' t')
  -- Helper for boundary elimination: if `G ∈ H_N(q)` acts with nonzero eigenvalue `κ` on a nonzero
  -- vector `∑ t' ∈ S, c t' • tBasis t'` (`t0 ∈ S`, `c t0 ≠ 0`) and `(1 + ι_N Y * T_m) * ι_N G`
  -- lies in the two-projector ideal of `H_{N+1}(q)`, then every `E μ s t ∈ W`!
  have hwall_elim : ∀ (μ : KRDiagram k r N) (S : Finset (KRTableau μ))
      (t0 : KRTableau μ) (c : KRTableau μ → ℂ) (G Y : HeckeAlgebra q N) (κ : ℂ),
      t0 ∈ S → c t0 ≠ 0 → κ ≠ 0 →
      wenzlRep hk hr hq μ G (∑ t' ∈ S, c t' • tBasis t') =
        κ • (∑ t' ∈ S, c t' • tBasis t') →
      (1 + heckeIncl q (Nat.le_succ N) Y * heckeGen q ⟨m, by omega⟩) *
          heckeIncl q (Nat.le_succ N) G ∈
        TwoSidedIdeal.span (twoProjectorGenerators q k r (N + 1)) →
      ∀ s t : KRTableau μ, E μ s t ∈ W := by
    intro μ S t0 c G Y κ ht0 hc0 hκ heig hrel s t
    let A : KREndProd k r N := ∑ t' ∈ S, c t' • krMatUnit μ t' t0
    have hGA : krMap hk hr hq G * A = κ • A := by
      funext μ1
      by_cases hμ : μ1 = μ
      · subst μ1
        apply krModule_end_ext; intro v
        simp only [A, Pi.mul_apply, Pi.smul_apply, Finset.sum_apply, Module.End.mul_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, krMatUnit_apply_same, map_sum, map_smul]
        by_cases hv : v = t0
        · subst hv
          have hvv : tBasis v v = 1 := by simp [tBasis]
          simp only [hvv, one_smul]
          have : (∑ x ∈ S, c x • (krMap hk hr hq G μ) (tBasis x)) =
              wenzlRep hk hr hq μ G (∑ x ∈ S, c x • tBasis x) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun x _ => (map_smul _ _ _).symm
          rw [this, heig]
        · simp [tBasis, hv]
      · simp [A, Pi.mul_apply, Pi.smul_apply, Finset.sum_apply, krMatUnit_apply_ne hμ]
    let aQ : QuotAlg q k r N := φ.symm A
    have hGaQ : quotMk q k r N G * aQ = κ • aQ := by
      rw [← hφ_symm_mk G, ← map_mul, hGA, map_smul]
    have hkill : (1 + ι (quotMk q k r N Y) * gn) * ι (quotMk q k r N G) = 0 := by
      have h0 : quotMk q k r (N + 1)
          ((1 + heckeIncl q (Nat.le_succ N) Y * heckeGen q ⟨m, by omega⟩) *
            heckeIncl q (Nat.le_succ N) G) = 0 :=
        (quotMk_eq_zero_iff q k r (N + 1) _).mpr hrel
      simpa [ι, gn, quotIncl_mk, map_mul, map_add, map_one] using h0
    have hkill_a : ι aQ + ι (quotMk q k r N Y) * gn * ι aQ = 0 := by
      have h1 : ((1 + ι (quotMk q k r N Y) * gn) * ι (quotMk q k r N G)) * ι aQ = 0 := by
        rw [hkill, zero_mul]
      rw [mul_assoc, ← map_mul, hGaQ, map_smul, Algebra.mul_smul_comm, add_mul, one_mul] at h1
      exact (smul_eq_zero.mp h1).resolve_left hκ
    have hprod : krMatUnit μ s t0 * A * krMatUnit μ t0 t = c t0 • krMatUnit μ s t := by
      have hL : krMatUnit μ s t0 * A = c t0 • krMatUnit μ s t0 := by
        simp only [A, Finset.mul_sum, Algebra.mul_smul_comm, krMatUnit_mul_same]
        rw [Finset.sum_eq_single t0
          (fun t' _ hne => by rw [if_neg hne, smul_zero])
          (fun h => absurd ht0 h)]
        rw [if_pos rfl]
      rw [hL, Algebra.smul_mul_assoc, krMatUnit_mul_same, if_pos rfl]
    have hEprod : c t0 • E μ s t +
        ι (φ.symm (krMatUnit μ s t0) * quotMk q k r N Y) * gn *
          ι (aQ * φ.symm (krMatUnit μ t0 t)) = 0 := by
      have h2 : c t0 • E μ s t = E μ s t0 * ι aQ * E μ t0 t := by
        dsimp [E, aQ]
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hprod, map_smul, map_smul]
      rw [h2]
      calc E μ s t0 * ι aQ * E μ t0 t +
            ι (φ.symm (krMatUnit μ s t0) * quotMk q k r N Y) * gn *
              ι (aQ * φ.symm (krMatUnit μ t0 t))
          = E μ s t0 * (ι aQ + ι (quotMk q k r N Y) * gn * ι aQ) * E μ t0 t := by
            simp only [E, map_mul, mul_add, add_mul, mul_assoc]
        _ = 0 := by rw [hkill_a, mul_zero, zero_mul]
    have hsm_mem : c t0 • E μ s t ∈ W := by
      let term := ι (φ.symm (krMatUnit μ s t0) * quotMk q k r N Y) * gn *
        ι (aQ * φ.symm (krMatUnit μ t0 t))
      have hterm : (-1 : ℂ) • term ∈ W := W.smul_mem (-1 : ℂ) (hιgnι_mem _ _)
      have heq_sm : (-1 : ℂ) • term = c t0 • E μ s t := by
        have hzero : (1 : ℂ) • term + (-1 : ℂ) • term = 0 := by
          rw [← add_smul, add_neg_cancel, zero_smul]
        rw [one_smul] at hzero
        calc (-1 : ℂ) • term
            = (c t0 • E μ s t + term) + (-1 : ℂ) • term := by rw [hEprod, zero_add]
          _ = c t0 • E μ s t + (term + (-1 : ℂ) • term) := add_assoc _ _ _
          _ = c t0 • E μ s t := by rw [hzero, add_zero]
      rwa [heq_sm] at hterm
    have : E μ s t = (c t0)⁻¹ • (c t0 • E μ s t) := by
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this]; exact W.smul_mem _ hsm_mem
  -- Step 2c: every `E μ s t` lies in `W` (interior directly; row/column wall by `hwall_elim`)!
  have hE_mem : ∀ (μ : KRDiagram k r N) (s t : KRTableau μ), E μ s t ∈ W := by
    intro μ s t
    by_cases hcol : 1 ≤ μ.1 fk
    · rcases colWall_common_eig hk hr hq μ hcol with ⟨hN, S, t0, c, ht0, hc0, heig⟩
      rcases shift_colAntisymSum_factor (q := q) hk hN with ⟨Y, hY⟩
      have hmem :=
        shift_colAntisymSum_mem_span (q := q) (n := N + 1) hk hr hq (N - k) (by omega)
      rw [hY] at hmem
      have hfac : qFactorial q⁻¹ k ≠ 0 := qFactorial_inv_ne_zero hq (by omega)
      exact hwall_elim μ S t0 c _ Y (qFactorial q⁻¹ k) ht0 hc0 hfac heig hmem s t
    · have hlast0 : μ.1 fk = 0 := by omega
      by_cases hrow : μ.1 f0 - μ.1 fk < r - k
      · exact hmem_gen (Sum.inl ⟨μ, Sum.inr ⟨⟨hlast0, hrow⟩⟩, s, t⟩)
      · have hfirst : μ.1 f0 = r - k := by
          have hw := μ.2.1.2 f0 fk; omega
        rcases rowWall_common_eig hk hr hq μ hlast0 hfirst with ⟨hN, S, t0, ht0, heig⟩
        rcases shift_rowSymSum_factor (q := q) hr hN with ⟨Y, hY⟩
        have hmem :=
          shift_rowSymSum_mem_span (q := q) (n := N + 1) hk hr hq (N - (r - k)) (by omega)
        rw [hY] at hmem
        have hfac : qFactorial q (r - k) ≠ 0 := qFactorial_ne_zero hq (by omega)
        have heig1 : wenzlRep hk hr hq μ
            (heckeShift q (N - (r - k)) (by omega) (rowSymSum q (r - k)))
            (∑ t' ∈ S, (1 : ℂ) • tBasis t') =
            qFactorial q (r - k) • (∑ t' ∈ S, (1 : ℂ) • tBasis t') := by
          simpa using heig
        exact hwall_elim μ S t0 (fun _ => 1) _ Y (qFactorial q (r - k))
          ht0 one_ne_zero hfac heig1 hmem s t
  -- Step 2d: every `ι x ∈ W`, hence by `jonesSpan_eq_top q N` every `z : QuotAlg q k r (N + 1)`!
  have hι_mem : ∀ x : QuotAlg q k r N, ι x ∈ W := by
    intro x
    have hx : x = ∑ μ : KRDiagram k r N, ∑ s : KRTableau μ, ∑ t : KRTableau μ,
        (φ x μ (tBasis t) s) • φ.symm (krMatUnit μ s t) := by
      conv_lhs => rw [← φ.symm_apply_apply x, krMatUnit_decomp (φ x)]
      simp only [map_sum, map_smul]
    rw [hx]; simp only [map_sum, map_smul]
    exact W.sum_mem fun μ _ => W.sum_mem fun s _ => W.sum_mem fun t _ =>
      W.smul_mem _ (hE_mem μ s t)
  have hspan : (⊤ : Submodule ℂ (QuotAlg q k r (N + 1))) ≤ W := by
    intro z _
    rcases quotMk_surjective q k r (N + 1) z with ⟨x, rfl⟩
    have hJ : x ∈ JonesSpan q N := by rw [jonesSpan_eq_top q N]; trivial
    have h1N : 1 ≤ N := by dsimp [N]; omega
    simp only [JonesSpan, dif_pos h1N] at hJ
    let Wpre : Submodule ℂ (HeckeAlgebra q (N + 1)) :=
      W.comap (quotMk q k r (N + 1)).toLinearMap
    have hle : LinearMap.range (heckeIncl q (Nat.le_succ N)).toLinearMap ⊔
        Submodule.span ℂ
          {w | ∃ a b : HeckeAlgebra q N,
            w = heckeIncl q (Nat.le_succ N) a *
              heckeGen q ⟨N - 1, by omega⟩ *
              heckeIncl q (Nat.le_succ N) b} ≤ Wpre := by
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨a, rfl⟩
        change quotMk q k r (N + 1) (heckeIncl q (Nat.le_succ N) a) ∈ W
        rw [← quotIncl_mk]; exact hι_mem (quotMk q k r N a)
      · rintro _ ⟨a, b, rfl⟩
        change quotMk q k r (N + 1)
          (heckeIncl q (Nat.le_succ N) a * heckeGen q ⟨m, by omega⟩ *
            heckeIncl q (Nat.le_succ N) b) ∈ W
        simp only [map_mul, ← quotIncl_mk]
        exact hιgnι_mem (quotMk q k r N a) (quotMk q k r N b)
    exact hle hJ
  exact bijective_of_surjective_of_span_le_card
    (krQuotMap hk hr hq (n := N + 1)).toLinearMap
    (krQuotMap_surjective hk hr hq (n := N + 1))
    genFam hspan hcard

/-- Full inductive isomorphism theorem: `krQuotMap` is bijective for every `n : ℕ`. -/
theorem krQuotMap_bijective {q : ℂ} {k r : ℕ} (hk : 2 ≤ k) (hr : k + 2 ≤ r)
    (hq : IsPrimitiveRoot q r) :
    ∀ n : ℕ, Function.Bijective (krQuotMap hk hr hq (n := n))
  | 0 => by
    let d0 : KRDiagram k r 0 :=
      ⟨fun _ => 0, ⟨fun _ _ _ => le_rfl, fun _ _ => Nat.zero_le _⟩, by simp⟩
    have hd0 : 1 ≤ Fintype.card (KRTableau d0) ^ 2 := by
      have hpos : 0 < Fintype.card (KRTableau d0) :=
        @Fintype.card_pos _ _ (krTableau_nonempty hk hr d0)
      nlinarith
    have hcard : Fintype.card Unit ≤ Module.finrank ℂ (KREndProd k r 0) := by
      rw [Fintype.card_unit, finrank_krEndProd]
      exact le_trans hd0 (Finset.single_le_sum
        (f := fun lam : KRDiagram k r 0 => Fintype.card (KRTableau lam) ^ 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d0))
    exact bijective_of_surjective_of_span_le_card
      (krQuotMap hk hr hq (n := 0)).toLinearMap
      (krQuotMap_surjective hk hr hq (n := 0))
      (fun _ : Unit => (1 : QuotAlg q k r 0))
      (quotAlg_span_one (Nat.zero_le 1)) hcard
  | 1 => by
    let f0 : Fin k := ⟨0, by omega⟩
    let d1 : KRDiagram k r 1 :=
      ⟨fun i => if i = f0 then 1 else 0,
        ⟨fun i j hij => by
          change i.1 ≤ j.1 at hij
          by_cases hj : j = f0
          · have hi : i = f0 := Fin.ext (by have := congrArg Fin.val hj; dsimp [f0] at this; omega)
            simp [hi, hj]
          · simp [hj],
          fun i j => by dsimp only; split_ifs <;> omega⟩,
        by simp⟩
    have hd1 : 1 ≤ Fintype.card (KRTableau d1) ^ 2 := by
      have hpos : 0 < Fintype.card (KRTableau d1) :=
        @Fintype.card_pos _ _ (krTableau_nonempty hk hr d1)
      nlinarith
    have hcard : Fintype.card Unit ≤ Module.finrank ℂ (KREndProd k r 1) := by
      rw [Fintype.card_unit, finrank_krEndProd]
      exact le_trans hd1 (Finset.single_le_sum
        (f := fun lam : KRDiagram k r 1 => Fintype.card (KRTableau lam) ^ 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d1))
    exact bijective_of_surjective_of_span_le_card
      (krQuotMap hk hr hq (n := 1)).toLinearMap
      (krQuotMap_surjective hk hr hq (n := 1))
      (fun _ : Unit => (1 : QuotAlg q k r 1))
      (quotAlg_span_one le_rfl) hcard
  | m + 2 =>
    krQuotMap_bijective_step hk hr hq (krQuotMap_bijective hk hr hq (m + 1))

/-- Main theorem resolving MathOverflow 26195 in the affirmative for all `(k, r, n)` with
`2 ≤ k` and `k + 2 ≤ r` and every primitive `r`-th root of unity `q ∈ ℂ`. -/
theorem main_proof :
    ∀ (k r n : ℕ), 2 ≤ k → k + 2 ≤ r →
      ∀ (q : ℂ), IsPrimitiveRoot q r →
        krQuotientKernel q k r n =
          TwoSidedIdeal.span (twoProjectorGenerators q k r n) := by
  intro k r n hk hr q hq
  apply SetLike.ext
  intro x
  refine ⟨fun hx => ?_, fun hx => twoProjectorSpan_le_kernel hk hr hq hx⟩
  have hbij := krQuotMap_bijective hk hr hq n
  have hmap : krQuotMap hk hr hq (quotMk q k r n x) = 0 := by
    rw [krQuotMap_mk]
    exact (mem_krQuotientKernel_iff hk hr hq x).mp hx
  have hzero : quotMk q k r n x = 0 :=
    hbij.1 (by rwa [map_zero])
  exact (quotMk_eq_zero_iff q k r n x).mp hzero

end MO26195Proof

theorem OMA.solution : type_of% @OMA.S_mo_26195.main :=
  MO26195Proof.main_proof
