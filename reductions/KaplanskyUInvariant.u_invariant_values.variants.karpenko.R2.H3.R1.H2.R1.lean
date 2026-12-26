import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-Reduction R1 of `KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H3.R1.H2`

We decompose the Vishik-Izhboldin finite quadric-tower anisotropy step `H2` of
`KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H3.R1` (`m + 2 = 2 ^ r + 1`,
`3 ≤ r`) into three standalone mathematical components:

1. `H1` (Merkurjev 1991 single-step index reduction for `AlmostEssential`, all `d ≥ 4`):
   having no three nonzero pairwise orthogonal idempotents in `CliffordAlgebra.even` is preserved
   over the explicit affine quadric function field `Q` of any anisotropic `(2 * d + 2)`-form `b`.
2. `H2` (Izhboldin 2001 single-step preservation, `r = 3`, `CharZero F`):
   over the explicit affine quadric function field `Q` of an anisotropic 10-form `b`, an
   anisotropic, almost-essential, non-4-fold-Pfister-neighbor 9-form remains anisotropic and not
   a 4-fold Pfister neighbor.
3. `H3` (Vishik 2009 polynomial obstruction at the first failure step, `r ≥ 4`):
   along any strict finite tower of affine quadric function fields of anisotropic `(2 ^ r + 2)`-forms
   starting from `K₀ = FractionRing (MvPolynomial (Fin (2 ^ r + 1)) ℚ)` where every stage is
   anisotropic and almost-essential, the Cassels-Pfister polynomial system over
   `MvPolynomial (Fin (2 ^ r)) (K (Fin.last t))` for the next anisotropic `(2 ^ r + 2)`-form `b`
   has only the zero solution.

In `main`, we propagate `CharZero` and `AlmostEssential` along the entire tower (handling both
bijective steps and quadric steps), close the `r = 3` case by direct induction using `H1` and
`H2`, and for `r ≥ 4` collapse all bijective steps into a strict quadric tower and apply strong
induction with `H3` and the Cassels-Pfister denominator-clearing reduction.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1_H2_R1

open scoped BigOperators
open MvPolynomial
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1

/-- Single-step Merkurjev index reduction: having no three nonzero pairwise orthogonal
idempotents in the even Clifford algebra is preserved over the explicit affine quadric function
field of any anisotropic `(2 * d + 2)`-form for every `d ≥ 4`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 4 ≤ d →
    ∀ (F : Type) [Field F] [NeZero (2 : F)] (a : Fin (2 * d + 1) → F),
      (∀ j, a j ≠ 0) →
      (∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a),
        (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) →
      ∀ (b : Fin (2 * d + 2) → F),
        (∀ y : Fin (2 * d + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
        let R := MvPolynomial (Fin (2 * d)) F
        let L := FractionRing R
        let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (2 * d)))))⁻¹ *
          (algebraMap F L (b (Fin.last (2 * d + 1))) +
            ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2)
        let Q := QuadraticAlgebra L δ 0
        ∀ e : Fin 3 →
            CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q (fun j => algebraMap F Q (a j))),
          (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0

/-- Single-step Izhboldin preservation for `r = 3` (`dim 9` vs `dim 10`, characteristic zero):
over the explicit affine quadric function field of an anisotropic 10-form, an anisotropic,
almost-essential, non-4-fold-Pfister-neighbor 9-form remains anisotropic and not a 4-fold
Pfister neighbor. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (a : Fin 9 → F),
    (∀ x : Fin 9 → F, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    (∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) →
    (∀ (c : F), c ≠ 0 → ∀ (u : Fin 4 → F), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F)),
        ¬ ∀ x : Fin 9 → F,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    ∀ (b : Fin 10 → F),
      (∀ y : Fin 10 → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) F
      let L := FractionRing R
      let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last 8))))⁻¹ *
        (algebraMap F L (b (Fin.last 9)) +
          ∑ k : Fin 8, algebraMap F L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      (∀ x : Fin 9 → Q, (∑ j, algebraMap F Q (a j) * x j ^ 2) = 0 → x = 0) ∧
      (∀ (c : Q), c ≠ 0 → ∀ (u : Fin 4 → Q), (∀ j : Fin 4, u j ≠ 0) →
        ∀ (T : (Fin 9 → Q) →ₗ[Q] ((Fin 4 → Bool) → Q)),
          ¬ ∀ x : Fin 9 → Q,
            (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i : Fin 9, algebraMap F Q (a i) * x i ^ 2)

/-- Vishik polynomial obstruction at the first failure step along a strict finite quadric tower
for `r ≥ 4` (`dim = 2 ^ r + 1` vs `dim = 2 ^ r + 2`), starting from the generic diagonal form
over `ℚ(X_0, ..., X_{2 ^ r})`. -/
def H3 : Prop :=
  ∀ r, 4 ≤ r →
    let R₀ := MvPolynomial (Fin (2 ^ r + 1)) ℚ
    let K₀ := FractionRing R₀
    ∀ (t : ℕ) (K : Fin (t + 1) → Type) [∀ i, Field (K i)]
      (e₀ : K₀ ≃+* K 0) (f : ∀ u : Fin t, K u.castSucc →+* K u.succ)
      (a : ∀ i, Fin (2 ^ r + 1) → K i),
      (∀ j, a 0 j = e₀ (algebraMap R₀ K₀ (X j))) →
      (∀ (u : Fin t) j, a u.succ j = f u (a u.castSucc j)) →
      (∀ i, ∀ x : Fin (2 ^ r + 1) → K i, (∑ j, a i j * x j ^ 2) = 0 → x = 0) →
      (∀ i, ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K i) (a i)),
        (∀ k, e k * e k = e k) → (∀ k l, k ≠ l → e k * e l = 0) → ∃ k, e k = 0) →
      (∀ u : Fin t,
        let F := K u.castSucc
        ∃ b : Fin (2 ^ r + 2) → F,
          (∀ y : Fin (2 ^ r + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin (2 ^ r)) F
          let L := FractionRing R
          let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (2 ^ r)))))⁻¹ *
            (algebraMap F L (b (Fin.last (2 ^ r + 1))) +
              ∑ k : Fin (2 ^ r), algebraMap F L (b k.castSucc.castSucc) *
                (algebraMap R L (X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∃ e : K u.succ ≃+* Q, ∀ x : F, e (f u x) = algebraMap F Q x) →
      let F := K (Fin.last t)
      ∀ b : Fin (2 ^ r + 2) → F,
        (∀ y : Fin (2 ^ r + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
        let R := MvPolynomial (Fin (2 ^ r)) F
        let p : R := (C (b (Fin.last (2 ^ r + 1))) : R) +
          ∑ k : Fin (2 ^ r), (C (b k.castSucc.castSucc) : R) * (X k : R) ^ 2
        ∀ U V : Fin (2 ^ r + 1) → R,
          (C (b (Fin.castSucc (Fin.last (2 ^ r)))) : R) *
            (∑ j, (C (a (Fin.last t) j) : R) * U j ^ 2) =
            p * (∑ j, (C (a (Fin.last t) j) : R) * V j ^ 2) →
          (∑ j, (C (a (Fin.last t) j) : R) * U j * V j) = 0 →
          U = 0 ∧ V = 0

lemma charZero_of_ringHom {A B : Type*} [Field A] [CharZero A] [Field B]
    (f : A →+* B) : CharZero B := by
  refine ⟨fun m n h => ?_⟩
  apply Nat.cast_injective (R := A)
  apply f.injective
  simpa using h

lemma charZero_of_tower {s : ℕ} (K : Fin (s + 1) → Type) [∀ i, Field (K i)] [CharZero (K 0)]
    (f : ∀ t : Fin s, K t.castSucc →+* K t.succ) :
    ∀ i : Fin (s + 1), CharZero (K i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact inferInstance
  | succ t ih =>
    letI : CharZero (K t.castSucc) := ih
    exact charZero_of_ringHom (f t)

lemma nonzero_of_tower {s n : ℕ} (K : Fin (s + 1) → Type) [∀ i, Field (K i)]
    (f : ∀ t : Fin s, K t.castSucc →+* K t.succ)
    (a : ∀ i, Fin n → K i)
    (ha0 : ∀ j, a 0 j ≠ 0)
    (hstep : ∀ (t : Fin s) j, a t.succ j = f t (a t.castSucc j)) :
    ∀ (i : Fin (s + 1)) j, a i j ≠ 0 := by
  intro i
  induction i using Fin.induction with
  | zero => exact ha0
  | succ t ih =>
    intro j hj
    rw [hstep t j] at hj
    exact ih j ((f t).injective (by simpa using hj))

lemma almostEssential_of_noZeroDivisors {n : ℕ} (R : Type) [CommRing R] (a : Fin n → R)
    (h : NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares R a))) :
    ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares R a),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
  intro e _ horth
  have h01 : (e 0 : CliffordAlgebra (QuadraticMap.weightedSumSquares R a)) * (e 1 : _) = 0 := by
    have := congrArg Subtype.val (horth 0 1 (by decide))
    simpa using this
  rcases h.eq_zero_or_eq_zero_of_mul_eq_zero h01 with h0 | h1
  · exact ⟨0, Subtype.ext h0⟩
  · exact ⟨1, Subtype.ext h1⟩

lemma exists_cliffordRingEquivOfRingEquiv {n : ℕ} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (a₁ : Fin n → R₁) (a₂ : Fin n → R₂) (ha : ∀ j, a₂ j = φ (a₁ j)) :
    Nonempty (CliffordAlgebra (QuadraticMap.weightedSumSquares R₁ a₁) ≃+*
      CliffordAlgebra (QuadraticMap.weightedSumSquares R₂ a₂)) := by
  let mkHom : ∀ {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂] (ψ : S₁ ≃+* S₂)
      (c₁ : Fin n → S₁) (c₂ : Fin n → S₂), (∀ j, c₂ j = ψ (c₁ j)) →
      { F : CliffordAlgebra (QuadraticMap.weightedSumSquares S₁ c₁) →+*
          CliffordAlgebra (QuadraticMap.weightedSumSquares S₂ c₂) //
        (∀ r : S₁, F (algebraMap S₁ _ r) = algebraMap S₂ _ (ψ r)) ∧
        (∀ x : Fin n → S₁,
          F (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares S₁ c₁) x) =
            CliffordAlgebra.ι (QuadraticMap.weightedSumSquares S₂ c₂) (fun j => ψ (x j))) } := by
    intro S₁ S₂ _ _ ψ c₁ c₂ hc
    let Q₁ := QuadraticMap.weightedSumSquares S₁ c₁
    let Q₂ := QuadraticMap.weightedSumSquares S₂ c₂
    letI : Algebra S₁ (CliffordAlgebra Q₂) :=
      ((algebraMap S₂ (CliffordAlgebra Q₂)).comp ψ.toRingHom).toAlgebra'
        (fun r x => Algebra.commutes (ψ r) x)
    let f : (Fin n → S₁) →ₗ[S₁] CliffordAlgebra Q₂ :=
      { toFun := fun x => CliffordAlgebra.ι Q₂ (fun j => ψ (x j))
        map_add' := fun x y => by
          have hadd : (fun j => ψ ((x + y) j)) = (fun j => ψ (x j)) + (fun j => ψ (y j)) := by
            ext j; exact map_add ψ (x j) (y j)
          rw [hadd, map_add]
        map_smul' := fun r x => by
          have hsm : (fun j => ψ ((r • x) j)) = ψ r • (fun j => ψ (x j)) := by
            ext j; exact map_mul ψ r (x j)
          rw [hsm, map_smul, Algebra.smul_def]
          rfl }
    have hcond : ∀ x : Fin n → S₁, f x * f x = algebraMap S₁ (CliffordAlgebra Q₂) (Q₁ x) := by
      intro x
      change CliffordAlgebra.ι Q₂ (fun j => ψ (x j)) * CliffordAlgebra.ι Q₂ (fun j => ψ (x j)) =
        algebraMap S₂ (CliffordAlgebra Q₂) (ψ (Q₁ x))
      rw [CliffordAlgebra.ι_sq_scalar]
      congr 1
      simp only [Q₁, Q₂, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, map_sum, map_mul, hc]
    let F : CliffordAlgebra Q₁ →ₐ[S₁] CliffordAlgebra Q₂ := CliffordAlgebra.lift Q₁ ⟨f, hcond⟩
    refine ⟨F.toRingHom, ?_, ?_⟩
    · intro r; exact F.commutes r
    · intro x
      change F (CliffordAlgebra.ι Q₁ x) = _
      rw [CliffordAlgebra.lift_ι_apply]
      rfl
  have ha' : ∀ j, a₁ j = φ.symm (a₂ j) := fun j => by rw [ha j, φ.symm_apply_apply]
  obtain ⟨f, hf_alg, hf_ι⟩ := mkHom φ a₁ a₂ ha
  obtain ⟨g, hg_alg, hg_ι⟩ := mkHom φ.symm a₂ a₁ ha'
  have hfg : ∀ z, g (f z) = z := by
    let Q₁ := QuadraticMap.weightedSumSquares R₁ a₁
    let hcomp : CliffordAlgebra Q₁ →ₐ[R₁] CliffordAlgebra Q₁ :=
      { toRingHom := g.comp f
        commutes' := fun r => by
          change g (f (algebraMap R₁ _ r)) = algebraMap R₁ _ r
          rw [hf_alg r, hg_alg (φ r), φ.symm_apply_apply] }
    have heq : hcomp = AlgHom.id R₁ (CliffordAlgebra Q₁) := by
      apply CliffordAlgebra.hom_ext
      apply LinearMap.ext; intro x
      change g (f (CliffordAlgebra.ι Q₁ x)) = CliffordAlgebra.ι Q₁ x
      rw [hf_ι, hg_ι]
      simp [φ.symm_apply_apply]
      rfl
    intro z
    exact AlgHom.congr_fun heq z
  have hgf : ∀ z, f (g z) = z := by
    let Q₂ := QuadraticMap.weightedSumSquares R₂ a₂
    let hcomp : CliffordAlgebra Q₂ →ₐ[R₂] CliffordAlgebra Q₂ :=
      { toRingHom := f.comp g
        commutes' := fun r => by
          change f (g (algebraMap R₂ _ r)) = algebraMap R₂ _ r
          rw [hg_alg r, hf_alg (φ.symm r), φ.apply_symm_apply] }
    have heq : hcomp = AlgHom.id R₂ (CliffordAlgebra Q₂) := by
      apply CliffordAlgebra.hom_ext
      apply LinearMap.ext; intro x
      change f (g (CliffordAlgebra.ι Q₂ x)) = CliffordAlgebra.ι Q₂ x
      rw [hg_ι, hf_ι]
      simp [φ.apply_symm_apply]
      rfl
    intro z
    exact AlgHom.congr_fun heq z
  exact ⟨RingEquiv.mk ⟨f, g, hfg, hgf⟩ (map_mul f) (map_add f)⟩

lemma noZeroDivisors_clifford_of_ringEquiv {n : ℕ} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (a₁ : Fin n → R₁) (a₂ : Fin n → R₂) (ha : ∀ j, a₂ j = φ (a₁ j))
    (h : NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares R₁ a₁))) :
    NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares R₂ a₂)) := by
  obtain ⟨ψ⟩ := exists_cliffordRingEquivOfRingEquiv φ a₁ a₂ ha
  refine ⟨fun {x y} hxy => ?_⟩
  have h0 : ψ.symm x * ψ.symm y = 0 := by
    rw [← map_mul, hxy, map_zero]
  rcases h.eq_zero_or_eq_zero_of_mul_eq_zero h0 with hx | hy
  · left; exact ψ.symm.injective (by simpa using hx)
  · right; exact ψ.symm.injective (by simpa using hy)

lemma exists_evenCliffordRingEquivOfRingEquiv {n : ℕ} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (a₁ : Fin n → R₁) (a₂ : Fin n → R₂) (ha : ∀ j, a₂ j = φ (a₁ j)) :
    Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares R₁ a₁) ≃+*
      CliffordAlgebra.even (QuadraticMap.weightedSumSquares R₂ a₂)) := by
  let mkHom : ∀ {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂] (ψ : S₁ ≃+* S₂)
      (c₁ : Fin n → S₁) (c₂ : Fin n → S₂), (∀ j, c₂ j = ψ (c₁ j)) →
      { F : CliffordAlgebra.even (QuadraticMap.weightedSumSquares S₁ c₁) →+*
          CliffordAlgebra.even (QuadraticMap.weightedSumSquares S₂ c₂) //
        (∀ r : S₁, F (algebraMap S₁ _ r) = algebraMap S₂ _ (ψ r)) ∧
        (∀ x y : Fin n → S₁,
          F ((CliffordAlgebra.even.ι (QuadraticMap.weightedSumSquares S₁ c₁)).bilin x y) =
            (CliffordAlgebra.even.ι (QuadraticMap.weightedSumSquares S₂ c₂)).bilin
              (fun j => ψ (x j)) (fun j => ψ (y j))) } := by
    intro S₁ S₂ _ _ ψ c₁ c₂ hc
    letI : Algebra S₁ S₂ := ψ.toRingHom.toAlgebra
    let Q₁ := QuadraticMap.weightedSumSquares S₁ c₁
    let Q₂ := QuadraticMap.weightedSumSquares S₂ c₂
    letI : Algebra S₁ (CliffordAlgebra.even Q₂) :=
      ((algebraMap S₂ (CliffordAlgebra.even Q₂)).comp ψ.toRingHom).toAlgebra'
        (fun r x => Algebra.commutes (ψ r) x)
    let emb : (Fin n → S₁) →ₗ[S₁] (Fin n → S₂) :=
      { toFun := fun x j => ψ (x j)
        map_add' := fun x y => by ext j; exact map_add ψ (x j) (y j)
        map_smul' := fun r x => by
          ext j; change ψ (r * x j) = ψ r * ψ (x j); exact map_mul ψ r (x j) }
    have hQ : ∀ x : Fin n → S₁, Q₂ (emb x) = ψ (Q₁ x) := by
      intro x
      simp only [Q₁, Q₂, emb, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, hc]
    let bilin : (Fin n → S₁) →ₗ[S₁] (Fin n → S₁) →ₗ[S₁] CliffordAlgebra.even Q₂ :=
      { toFun := fun x =>
          { toFun := fun y => (CliffordAlgebra.even.ι Q₂).bilin (emb x) (emb y)
            map_add' := fun y₁ y₂ => by rw [map_add, map_add]
            map_smul' := fun r y => by
              change (CliffordAlgebra.even.ι Q₂).bilin (emb x) (emb (r • y)) =
                algebraMap S₂ (CliffordAlgebra.even Q₂) (ψ r) *
                  (CliffordAlgebra.even.ι Q₂).bilin (emb x) (emb y)
              have hsm : emb (r • y) = (ψ r) • emb y := by
                ext j; change ψ (r * y j) = ψ r * ψ (y j); exact map_mul ψ r (y j)
              rw [hsm, map_smul, Algebra.smul_def] }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro y
          change (CliffordAlgebra.even.ι Q₂).bilin (emb (x₁ + x₂)) (emb y) =
            (CliffordAlgebra.even.ι Q₂).bilin (emb x₁) (emb y) +
              (CliffordAlgebra.even.ι Q₂).bilin (emb x₂) (emb y)
          rw [map_add, map_add, LinearMap.add_apply]
        map_smul' := fun r x => by
          apply LinearMap.ext; intro y
          change (CliffordAlgebra.even.ι Q₂).bilin (emb (r • x)) (emb y) =
            algebraMap S₂ (CliffordAlgebra.even Q₂) (ψ r) *
              (CliffordAlgebra.even.ι Q₂).bilin (emb x) (emb y)
          have hsm : emb (r • x) = (ψ r) • emb x := by
            ext j; change ψ (r * x j) = ψ r * ψ (x j); exact map_mul ψ r (x j)
          rw [hsm, map_smul, LinearMap.smul_apply, Algebra.smul_def] }
    let F : CliffordAlgebra.even Q₁ →ₐ[S₁] CliffordAlgebra.even Q₂ :=
      CliffordAlgebra.even.lift Q₁
        { bilin := bilin
          contract := fun x => by
            change (CliffordAlgebra.even.ι Q₂).bilin (emb x) (emb x) =
              algebraMap S₂ (CliffordAlgebra.even Q₂) (ψ (Q₁ x))
            rw [← hQ x]
            exact (CliffordAlgebra.even.ι Q₂).contract (emb x)
          contract_mid := fun x y z => by
            change (CliffordAlgebra.even.ι Q₂).bilin (emb x) (emb y) *
                (CliffordAlgebra.even.ι Q₂).bilin (emb y) (emb z) =
              algebraMap S₂ (CliffordAlgebra.even Q₂) (ψ (Q₁ y)) *
                (CliffordAlgebra.even.ι Q₂).bilin (emb x) (emb z)
            rw [← hQ y, ← Algebra.smul_def]
            exact (CliffordAlgebra.even.ι Q₂).contract_mid (emb x) (emb y) (emb z) }
    refine ⟨F.toRingHom, ?_, ?_⟩
    · intro r; exact F.commutes r
    · intro x y
      change F ((CliffordAlgebra.even.ι Q₁).bilin x y) = _
      rw [CliffordAlgebra.even.lift_ι]
      rfl
  have ha' : ∀ j, a₁ j = φ.symm (a₂ j) := fun j => by rw [ha j, φ.symm_apply_apply]
  obtain ⟨f, hf_alg, hf_bilin⟩ := mkHom φ a₁ a₂ ha
  obtain ⟨g, hg_alg, hg_bilin⟩ := mkHom φ.symm a₂ a₁ ha'
  have hfg : ∀ z, g (f z) = z := by
    let Q₁ := QuadraticMap.weightedSumSquares R₁ a₁
    let hcomp : CliffordAlgebra.even Q₁ →ₐ[R₁] CliffordAlgebra.even Q₁ :=
      { toRingHom := g.comp f
        commutes' := fun r => by
          change g (f (algebraMap R₁ _ r)) = algebraMap R₁ _ r
          rw [hf_alg r, hg_alg (φ r), φ.symm_apply_apply] }
    have heq : hcomp = AlgHom.id R₁ (CliffordAlgebra.even Q₁) := by
      apply CliffordAlgebra.even.algHom_ext
      apply CliffordAlgebra.EvenHom.ext
      apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      change g (f ((CliffordAlgebra.even.ι Q₁).bilin x y)) = (CliffordAlgebra.even.ι Q₁).bilin x y
      rw [hf_bilin, hg_bilin]
      simp [φ.symm_apply_apply]
      rfl
    intro z
    exact AlgHom.congr_fun heq z
  have hgf : ∀ z, f (g z) = z := by
    let Q₂ := QuadraticMap.weightedSumSquares R₂ a₂
    let hcomp : CliffordAlgebra.even Q₂ →ₐ[R₂] CliffordAlgebra.even Q₂ :=
      { toRingHom := f.comp g
        commutes' := fun r => by
          change f (g (algebraMap R₂ _ r)) = algebraMap R₂ _ r
          rw [hg_alg r, hf_alg (φ.symm r), φ.apply_symm_apply] }
    have heq : hcomp = AlgHom.id R₂ (CliffordAlgebra.even Q₂) := by
      apply CliffordAlgebra.even.algHom_ext
      apply CliffordAlgebra.EvenHom.ext
      apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      change f (g ((CliffordAlgebra.even.ι Q₂).bilin x y)) = (CliffordAlgebra.even.ι Q₂).bilin x y
      rw [hg_bilin, hf_bilin]
      simp [φ.apply_symm_apply]
      rfl
    intro z
    exact AlgHom.congr_fun heq z
  exact ⟨RingEquiv.mk ⟨f, g, hfg, hgf⟩ (map_mul f) (map_add f)⟩

lemma almostEssential_of_ringEquiv {n : ℕ} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (a₁ : Fin n → R₁) (a₂ : Fin n → R₂)
    (ha : ∀ j, a₂ j = φ (a₁ j))
    (h : ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares R₂ a₂),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) :
    ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares R₁ a₁),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
  obtain ⟨ψ⟩ := exists_evenCliffordRingEquivOfRingEquiv φ a₁ a₂ ha
  intro e hidem horth
  obtain ⟨i, hi⟩ := h (fun k => ψ (e k))
    (fun k => by rw [← map_mul, hidem k])
    (fun i j hij => by rw [← map_mul, horth i j hij, map_zero])
  exact ⟨i, ψ.injective (by simpa using hi)⟩

lemma anisotropic_of_ringEquiv {n : ℕ} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (a₁ : Fin n → R₁) (a₂ : Fin n → R₂)
    (ha : ∀ j, a₂ j = φ (a₁ j))
    (h : ∀ x : Fin n → R₂, (∑ j, a₂ j * x j ^ 2) = 0 → x = 0) :
    ∀ x : Fin n → R₁, (∑ j, a₁ j * x j ^ 2) = 0 → x = 0 := by
  intro x hx
  have hx' : (∑ j, a₂ j * (φ (x j)) ^ 2) = 0 := by
    have hmap := congrArg φ hx
    rw [map_sum, map_zero] at hmap
    simpa only [map_mul, map_pow, ha] using hmap
  have h0 := h (fun j => φ (x j)) hx'
  funext j
  exact φ.injective (by simpa using congrFun h0 j)

lemma notPfisterNeighbor_of_ringEquiv {n k : ℕ} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (a₁ : Fin n → R₁) (a₂ : Fin n → R₂)
    (ha : ∀ j, a₂ j = φ (a₁ j))
    (h : ∀ (c : R₂), c ≠ 0 → ∀ (u : Fin k → R₂), (∀ j : Fin k, u j ≠ 0) →
      ∀ (T : (Fin n → R₂) →ₗ[R₂] ((Fin k → Bool) → R₂)),
        ¬ ∀ x : Fin n → R₂,
          (∑ s : Fin k → Bool, (∏ j : Fin k, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin n, a₂ i * x i ^ 2) :
    ∀ (c : R₁), c ≠ 0 → ∀ (u : Fin k → R₁), (∀ j : Fin k, u j ≠ 0) →
      ∀ (T : (Fin n → R₁) →ₗ[R₁] ((Fin k → Bool) → R₁)),
        ¬ ∀ x : Fin n → R₁,
          (∑ s : Fin k → Bool, (∏ j : Fin k, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin n, a₁ i * x i ^ 2 := by
  intro c hc u hu T hT
  let T' : (Fin n → R₂) →ₗ[R₂] ((Fin k → Bool) → R₂) :=
    { toFun := fun y s => φ (T (fun i => φ.symm (y i)) s)
      map_add' := fun y₁ y₂ => by
        ext s
        have hadd : (fun i => φ.symm ((y₁ + y₂) i)) =
            (fun i => φ.symm (y₁ i)) + (fun i => φ.symm (y₂ i)) := by
          ext i; exact map_add φ.symm (y₁ i) (y₂ i)
        rw [hadd, map_add, Pi.add_apply, map_add]
        rfl
      map_smul' := fun r y => by
        ext s
        have hsm : (fun i => φ.symm ((r • y) i)) =
            φ.symm r • (fun i => φ.symm (y i)) := by
          ext i; exact map_mul φ.symm r (y i)
        rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, φ.apply_symm_apply]
        rfl }
  apply h (φ c) (fun hc0 => hc (φ.injective (by simpa using hc0)))
    (fun j => φ (u j)) (fun j hj0 => hu j (φ.injective (by simpa using hj0))) T'
  intro y
  have hy := congrArg φ (hT (fun i => φ.symm (y i)))
  rw [map_sum, map_mul, map_sum] at hy
  have hlhs : (∑ s : Fin k → Bool,
      (∏ j : Fin k, if s j then φ (u j) else (1 : R₂)) * (T' y s) ^ 2) =
      ∑ s : Fin k → Bool,
        φ ((∏ j : Fin k, if s j then u j else (1 : R₁)) * (T (fun i => φ.symm (y i)) s) ^ 2) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases s j <;> simp
  have hrhs : φ c * ∑ i : Fin n, a₂ i * y i ^ 2 =
      φ c * ∑ i : Fin n, φ (a₁ i * (φ.symm (y i)) ^ 2) := by
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ha i, φ.apply_symm_apply]
  rw [hlhs, hrhs]
  exact hy

lemma quadricAlgebra_ringEquiv_of_ringEquiv {n : ℕ} {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (φ : F₁ ≃+* F₂) (b₁ : Fin (n + 2) → F₁) (b₂ : Fin (n + 2) → F₂)
    (hb : ∀ j, b₂ j = φ (b₁ j)) :
    let R₁ := MvPolynomial (Fin n) F₁
    let L₁ := FractionRing R₁
    let δ₁ : L₁ := -(algebraMap F₁ L₁ (b₁ (Fin.castSucc (Fin.last n))))⁻¹ *
      (algebraMap F₁ L₁ (b₁ (Fin.last (n + 1))) +
        ∑ k : Fin n, algebraMap F₁ L₁ (b₁ k.castSucc.castSucc) *
          (algebraMap R₁ L₁ (MvPolynomial.X k)) ^ 2)
    let Q₁ := QuadraticAlgebra L₁ δ₁ 0
    let R₂ := MvPolynomial (Fin n) F₂
    let L₂ := FractionRing R₂
    let δ₂ : L₂ := -(algebraMap F₂ L₂ (b₂ (Fin.castSucc (Fin.last n))))⁻¹ *
      (algebraMap F₂ L₂ (b₂ (Fin.last (n + 1))) +
        ∑ k : Fin n, algebraMap F₂ L₂ (b₂ k.castSucc.castSucc) *
          (algebraMap R₂ L₂ (MvPolynomial.X k)) ^ 2)
    let Q₂ := QuadraticAlgebra L₂ δ₂ 0
    ∃ e : Q₁ ≃+* Q₂, ∀ x : F₁, e (algebraMap F₁ Q₁ x) = algebraMap F₂ Q₂ (φ x) := by
  dsimp only
  set R₁ := MvPolynomial (Fin n) F₁
  set L₁ := FractionRing R₁
  set R₂ := MvPolynomial (Fin n) F₂
  set L₂ := FractionRing R₂
  set δ₁ : L₁ := -(algebraMap F₁ L₁ (b₁ (Fin.castSucc (Fin.last n))))⁻¹ *
    (algebraMap F₁ L₁ (b₁ (Fin.last (n + 1))) +
      ∑ k : Fin n, algebraMap F₁ L₁ (b₁ k.castSucc.castSucc) *
        (algebraMap R₁ L₁ (MvPolynomial.X k)) ^ 2)
  set δ₂ : L₂ := -(algebraMap F₂ L₂ (b₂ (Fin.castSucc (Fin.last n))))⁻¹ *
    (algebraMap F₂ L₂ (b₂ (Fin.last (n + 1))) +
      ∑ k : Fin n, algebraMap F₂ L₂ (b₂ k.castSucc.castSucc) *
        (algebraMap R₂ L₂ (MvPolynomial.X k)) ^ 2)
  let eR : R₁ ≃+* R₂ := MvPolynomial.mapEquiv (Fin n) φ
  have hM : Submonoid.map eR.toMonoidHom (nonZeroDivisors R₁) = nonZeroDivisors R₂ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hx
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      exact hx' (eR.injective (by simpa using h0))
    · intro hy
      refine ⟨eR.symm y, ?_, eR.apply_symm_apply y⟩
      have hy' : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
      change eR.symm y ∈ nonZeroDivisors R₁
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      exact hy' (eR.symm.injective (by simpa using h0))
  let eL : L₁ ≃+* L₂ := IsLocalization.ringEquivOfRingEquiv L₁ L₂ eR hM
  have heL_R : ∀ r : R₁, eL (algebraMap R₁ L₁ r) = algebraMap R₂ L₂ (eR r) := fun r =>
    IsLocalization.ringEquivOfRingEquiv_eq hM r
  have heL_F : ∀ x : F₁, eL (algebraMap F₁ L₁ x) = algebraMap F₂ L₂ (φ x) := fun x => by
    change eL (algebraMap R₁ L₁ (MvPolynomial.C x)) = algebraMap R₂ L₂ (MvPolynomial.C (φ x))
    rw [heL_R]
    exact congrArg (algebraMap R₂ L₂) (MvPolynomial.map_C φ.toRingHom x)
  have heL_X : ∀ k : Fin n, eL (algebraMap R₁ L₁ (MvPolynomial.X k)) =
      algebraMap R₂ L₂ (MvPolynomial.X k) := fun k => by
    rw [heL_R]
    exact congrArg (algebraMap R₂ L₂) (MvPolynomial.map_X φ.toRingHom k)
  have hδ : eL δ₁ = δ₂ := by
    dsimp only [δ₁, δ₂]
    rw [map_mul, map_neg, map_inv₀, map_add, map_sum, heL_F, heL_F, hb, hb]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, heL_F, heL_X, hb]
  let eQ : QuadraticAlgebra L₁ δ₁ 0 ≃+* QuadraticAlgebra L₂ δ₂ 0 :=
    { toFun := fun z => ⟨eL z.re, eL z.im⟩
      invFun := fun z => ⟨eL.symm z.re, eL.symm z.im⟩
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp
      map_add' := fun z w => by ext <;> simp
      map_mul' := fun z w => by
        ext
        · simp [QuadraticAlgebra.re_mul, map_add, map_mul, hδ]
        · simp [QuadraticAlgebra.im_mul, map_add, map_mul] }
  refine ⟨eQ, fun x => ?_⟩
  ext
  · change eL (algebraMap F₁ L₁ x) = algebraMap F₂ L₂ (φ x)
    exact heL_F x
  · change eL 0 = 0
    exact map_zero eL

lemma clear_denominators_fin {n : ℕ} {R L : Type*} [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (x y : Fin n → L) :
    ∃ (D : nonZeroDivisors R) (U V : Fin n → R),
      (∀ j, x j = IsLocalization.mk' L (U j) D) ∧
      (∀ j, y j = IsLocalization.mk' L (V j) D) := by
  classical
  have hx : ∀ j : Fin n, ∃ p : R × nonZeroDivisors R, x j = IsLocalization.mk' L p.1 p.2 :=
    fun j => by
      obtain ⟨p, hp⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (x j)
      exact ⟨p, hp.symm⟩
  have hy : ∀ j : Fin n, ∃ p : R × nonZeroDivisors R, y j = IsLocalization.mk' L p.1 p.2 :=
    fun j => by
      obtain ⟨p, hp⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (y j)
      exact ⟨p, hp.symm⟩
  choose px hpx using hx
  choose py hpy using hy
  let D : nonZeroDivisors R := (∏ j : Fin n, (px j).2) * (∏ j : Fin n, (py j).2)
  let Ux : Fin n → R := fun j =>
    (px j).1 * ((∏ k ∈ Finset.univ.erase j, ((px k).2 : R)) * (∏ k : Fin n, ((py k).2 : R)))
  let Vy : Fin n → R := fun j =>
    (py j).1 * ((∏ k : Fin n, ((px k).2 : R)) * (∏ k ∈ Finset.univ.erase j, ((py k).2 : R)))
  refine ⟨D, Ux, Vy, ?_, ?_⟩
  · intro j
    rw [hpx j, IsLocalization.mk'_eq_iff_eq]
    have hD : (D : R) = ((px j).2 : R) *
        ((∏ k ∈ Finset.univ.erase j, ((px k).2 : R)) * (∏ k : Fin n, ((py k).2 : R))) := by
      simp only [D, Submonoid.coe_mul, Submonoid.coe_finsetProd]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ((px k).2 : R)) (Finset.mem_univ j),
        mul_assoc]
    congr 1
    rw [hD]
    dsimp only [Ux]
    ring
  · intro j
    rw [hpy j, IsLocalization.mk'_eq_iff_eq]
    have hD : (D : R) = ((py j).2 : R) *
        ((∏ k : Fin n, ((px k).2 : R)) * (∏ k ∈ Finset.univ.erase j, ((py k).2 : R))) := by
      simp only [D, Submonoid.coe_mul, Submonoid.coe_finsetProd]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ((py k).2 : R)) (Finset.mem_univ j)]
      ring
    congr 1
    rw [hD]
    dsimp only [Vy]
    ring

lemma quadric_anisotropic_of_poly_obstruction {n : ℕ} {F : Type} [Field F] [NeZero (2 : F)]
    (a : Fin (n + 1) → F)
    (b : Fin (n + 2) → F)
    (hb : ∀ y : Fin (n + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0)
    (hpoly :
      let R := MvPolynomial (Fin n) F
      let p : R := MvPolynomial.C (b (Fin.last (n + 1))) +
        ∑ k : Fin n, MvPolynomial.C (b k.castSucc.castSucc) * (MvPolynomial.X k : R) ^ 2
      ∀ U V : Fin (n + 1) → R,
        MvPolynomial.C (b (Fin.castSucc (Fin.last n))) *
          (∑ j, MvPolynomial.C (a j) * U j ^ 2) =
          p * (∑ j, MvPolynomial.C (a j) * V j ^ 2) →
        (∑ j, MvPolynomial.C (a j) * U j * V j) = 0 →
        U = 0 ∧ V = 0) :
    let R := MvPolynomial (Fin n) F
    let L := FractionRing R
    let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last n))))⁻¹ *
      (algebraMap F L (b (Fin.last (n + 1))) +
        ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∀ z : Fin (n + 1) → Q, (∑ j, algebraMap F Q (a j) * z j ^ 2) = 0 → z = 0 := by
  dsimp only
  set R := MvPolynomial (Fin n) F
  set L := FractionRing R
  set idx1 : Fin (n + 2) := Fin.castSucc (Fin.last n)
  set idx2 : Fin (n + 2) := Fin.last (n + 1)
  set p : R := MvPolynomial.C (b idx2) +
    ∑ k : Fin n, MvPolynomial.C (b k.castSucc.castSucc) * (MvPolynomial.X k : R) ^ 2
  set δ : L := -(algebraMap F L (b idx1))⁻¹ *
    (algebraMap F L (b idx2) +
      ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  have hb_nz : ∀ j, b j ≠ 0 := anisotropic_coeff_ne_zero b hb
  have hC_map : ∀ c : F, algebraMap R L (MvPolynomial.C c) = algebraMap F L c := fun _ => rfl
  have hp_map : algebraMap R L p =
      algebraMap F L (b idx2) +
        ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2 := by
    simp only [p, map_add, map_sum, map_mul, map_pow, hC_map]
  intro z hz
  have hre : (∑ j, algebraMap F L (a j) * (z j).re ^ 2) +
      δ * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) = 0 := by
    have h1 := congrArg (QuadraticAlgebra.reₗ δ 0) hz
    rw [map_sum, map_zero] at h1
    have hterm : ∀ j : Fin (n + 1),
        QuadraticAlgebra.reₗ δ 0 (algebraMap F Q (a j) * z j ^ 2) =
          algebraMap F L (a j) * (z j).re ^ 2 +
            δ * (algebraMap F L (a j) * (z j).im ^ 2) := by
      intro j
      have hmap : algebraMap F Q (a j) = algebraMap L Q (algebraMap F L (a j)) := rfl
      rw [hmap]
      change (algebraMap L (QuadraticAlgebra L δ 0) (algebraMap F L (a j)) * z j ^ 2).re = _
      simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
        add_zero]
      ring
    have hsum : (∑ j : Fin (n + 1), QuadraticAlgebra.reₗ δ 0 (algebraMap F Q (a j) * z j ^ 2)) =
        (∑ j, algebraMap F L (a j) * (z j).re ^ 2) +
          δ * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hsum]
    exact h1
  have him : (∑ j, algebraMap F L (a j) * (z j).re * (z j).im) = 0 := by
    have h1 := congrArg (QuadraticAlgebra.imₗ δ 0) hz
    rw [map_sum, map_zero] at h1
    have hterm : ∀ j : Fin (n + 1),
        QuadraticAlgebra.imₗ δ 0 (algebraMap F Q (a j) * z j ^ 2) =
          2 * (algebraMap F L (a j) * (z j).re * (z j).im) := by
      intro j
      have hmap : algebraMap F Q (a j) = algebraMap L Q (algebraMap F L (a j)) := rfl
      rw [hmap]
      change (algebraMap L (QuadraticAlgebra L δ 0) (algebraMap F L (a j)) * z j ^ 2).im = _
      simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
        add_zero]
      ring
    have hsum : (∑ j : Fin (n + 1), QuadraticAlgebra.imₗ δ 0 (algebraMap F Q (a j) * z j ^ 2)) =
        2 * (∑ j, algebraMap F L (a j) * (z j).re * (z j).im) := by
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
    rw [hsum] at h1
    have h2L : (2 : L) ≠ 0 := by
      have _ : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) (algebraMap F L).injective
      exact NeZero.ne (2 : L)
    exact (mul_eq_zero.mp h1).resolve_left h2L
  obtain ⟨D, U, V, hU, hV⟩ := clear_denominators_fin (R := R) (L := L)
    (fun j => (z j).re) (fun j => (z j).im)
  have hD_ne : algebraMap R L (D : R) ≠ 0 := by
    intro h0
    have hD0 : (D : R) = 0 := IsFractionRing.injective R L (by simp [h0])
    exact nonZeroDivisors.ne_zero D.2 hD0
  have hU_mul : ∀ j, algebraMap R L (D : R) * (z j).re = algebraMap R L (U j) := by
    intro j
    rw [hU j, IsLocalization.mk'_spec' L (U j) D]
  have hV_mul : ∀ j, algebraMap R L (D : R) * (z j).im = algebraMap R L (V j) := by
    intro j
    rw [hV j, IsLocalization.mk'_spec' L (V j) D]
  have hrel1_L : algebraMap R L (MvPolynomial.C (b idx1) *
        (∑ j, MvPolynomial.C (a j) * U j ^ 2)) =
      algebraMap R L (p * (∑ j, MvPolynomial.C (a j) * V j ^ 2)) := by
    rw [map_mul, map_mul, map_sum, map_sum, hC_map, hp_map]
    have hsumU : (∑ j : Fin (n + 1), algebraMap R L (MvPolynomial.C (a j) * U j ^ 2)) =
        (algebraMap R L (D : R)) ^ 2 * (∑ j, algebraMap F L (a j) * (z j).re ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hC_map, ← hU_mul j]
      ring
    have hsumV : (∑ j : Fin (n + 1), algebraMap R L (MvPolynomial.C (a j) * V j ^ 2)) =
        (algebraMap R L (D : R)) ^ 2 * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hC_map, ← hV_mul j]
      ring
    rw [hsumU, hsumV]
    have hre' : (∑ j, algebraMap F L (a j) * (z j).re ^ 2) =
        -δ * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by
      linear_combination hre
    have hb1_L : algebraMap F L (b idx1) ≠ 0 := by
      intro h0
      exact hb_nz idx1 ((algebraMap F L).injective (by simpa using h0))
    have hδb : algebraMap F L (b idx1) * (-δ) =
        algebraMap F L (b idx2) +
          ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2 := by
      have hneg : -δ = (algebraMap F L (b idx1))⁻¹ *
          (algebraMap F L (b idx2) +
            ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
        dsimp only [δ]
        ring
      rw [hneg, ← mul_assoc, mul_inv_cancel₀ hb1_L, one_mul]
    rw [hre']
    calc
      algebraMap F L (b idx1) *
          ((algebraMap R L (D : R)) ^ 2 * (-δ * ∑ j, algebraMap F L (a j) * (z j).im ^ 2))
        = (algebraMap F L (b idx1) * (-δ)) *
            ((algebraMap R L (D : R)) ^ 2 * ∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by ring
      _ = _ := by rw [hδb]
  have hrel2_L : algebraMap R L (∑ j, MvPolynomial.C (a j) * U j * V j) = 0 := by
    rw [map_sum]
    have hsumUV : (∑ j : Fin (n + 1), algebraMap R L (MvPolynomial.C (a j) * U j * V j)) =
        (algebraMap R L (D : R)) ^ 2 * (∑ j, algebraMap F L (a j) * (z j).re * (z j).im) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, hC_map, ← hU_mul j, ← hV_mul j]
      ring
    rw [hsumUV, him, mul_zero]
  have hrel1 : MvPolynomial.C (b idx1) * (∑ j, MvPolynomial.C (a j) * U j ^ 2) =
      p * (∑ j, MvPolynomial.C (a j) * V j ^ 2) :=
    IsFractionRing.injective R L hrel1_L
  have hrel2 : (∑ j, MvPolynomial.C (a j) * U j * V j) = 0 :=
    IsFractionRing.injective R L (by simpa using hrel2_L)
  obtain ⟨hU0, hV0⟩ := hpoly U V hrel1 hrel2
  funext j
  have hre0 : (z j).re = 0 := by
    have := hU_mul j
    rw [hU0, Pi.zero_apply, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  have him0 : (z j).im = 0 := by
    have := hV_mul j
    rw [hV0, Pi.zero_apply, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  exact QuadraticAlgebra.ext hre0 him0

lemma exists_fin_trans_maps {s : ℕ} (K : Fin (s + 2) → Type) [∀ i, Field (K i)]
    (f : ∀ t : Fin (s + 1), K t.castSucc →+* K t.succ) :
    ∃ trans : ∀ (i j : Fin (s + 2)), i ≤ j → K i →+* K j,
      (∀ i x, trans i i le_rfl x = x) ∧
      (∀ (i : Fin (s + 2)) (t : Fin (s + 1)) (h : i ≤ t.castSucc) (x : K i),
        trans i t.succ (le_trans h (Fin.castSucc_le_succ t)) x = f t (trans i t.castSucc h x)) := by
  have hrec : ∀ (m : ℕ) (hm : m < s + 2),
      ∃ tr : ∀ (i j : Fin (s + 2)), j.val ≤ m → i ≤ j → K i →+* K j,
        (∀ i (hi : i.val ≤ m) x, tr i i hi le_rfl x = x) ∧
        (∀ i (t : Fin (s + 1)) (ht : t.succ.val ≤ m) (h : i ≤ t.castSucc) x,
          tr i t.succ ht (le_trans h (Fin.castSucc_le_succ t)) x =
            f t (tr i t.castSucc (Nat.le_of_succ_le ht) h x)) := by
    intro m
    induction m with
    | zero =>
      intro _
      let eqHom : ∀ {a b : Fin (s + 2)}, a = b → K a →+* K b := fun {a b} h => by
        subst h; exact RingHom.id (K a)
      refine ⟨fun i j hj hij => eqHom (Fin.ext (by
          have h1 : i.val ≤ j.val := hij; omega)), ?_, ?_⟩
      · intro i _ x
        rfl
      · intro i t ht _ _
        have : t.val + 1 ≤ 0 := ht
        omega
    | succ m ih =>
      intro hm
      obtain ⟨tr, htr_self, htr_succ⟩ := ih (Nat.lt_of_succ_lt hm)
      let tm : Fin (s + 1) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      let eqHom : ∀ {a b : Fin (s + 2)}, a = b → K a →+* K b := fun {a b} h => by
        subst h; exact RingHom.id (K a)
      let tr' : ∀ (i j : Fin (s + 2)), j.val ≤ m + 1 → i ≤ j → K i →+* K j :=
        fun i j hj hij =>
          if hjm : j.val ≤ m then tr i j hjm hij
          else if him : i.val ≤ m then
            have hjeq : tm.succ = j := Fin.ext (by
              change m + 1 = j.val; omega)
            (eqHom hjeq).comp ((f tm).comp (tr i tm.castSucc le_rfl him))
          else
            eqHom (Fin.ext (by have h1 : i.val ≤ j.val := hij; omega))
      refine ⟨tr', ?_, ?_⟩
      · intro i hi x
        dsimp only [tr']
        by_cases him : i.val ≤ m
        · rw [dif_pos him]; exact htr_self i him x
        · rw [dif_neg him, dif_neg him]; rfl
      · intro i t ht h x
        dsimp only [tr']
        by_cases htm : t.succ.val ≤ m
        · have htm' : t.castSucc.val ≤ m := Nat.le_of_succ_le htm
          rw [dif_pos htm, dif_pos htm']
          exact htr_succ i t htm h x
        · have hteq : t = tm := Fin.ext (by
            have h1 : t.val + 1 ≤ m + 1 := ht
            have h2 : ¬ (t.val + 1 ≤ m) := htm
            change t.val = m; omega)
          subst hteq
          have him : i.val ≤ m := h
          have hcast : tm.castSucc.val ≤ m := le_rfl
          rw [dif_neg htm, dif_pos him, dif_pos hcast]
          rfl
  obtain ⟨tr, htr_self, htr_succ⟩ := hrec (s + 1) (Nat.lt_succ_self _)
  exact ⟨fun i j hij => tr i j (Nat.le_of_lt_succ j.isLt) hij,
    fun i x => htr_self i (Nat.le_of_lt_succ i.isLt) x,
    fun i t h x => htr_succ i t (Nat.le_of_lt_succ t.succ.isLt) h x⟩

lemma collapse_bijective_steps {n s : ℕ}
    (K : Fin (s + 2) → Type) [∀ i, Field (K i)]
    (f : ∀ t : Fin (s + 1), K t.castSucc →+* K t.succ)
    (a : ∀ i, Fin (n + 1) → K i)
    (ha_step : ∀ (t : Fin (s + 1)) j, a t.succ j = f t (a t.castSucc j))
    (hstep : ∀ t : Fin (s + 1), Function.Bijective (f t) ∨
      ∃ b : Fin (n + 2) → K t.castSucc,
        (∀ y : Fin (n + 2) → K t.castSucc, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
        let R := MvPolynomial (Fin n) (K t.castSucc)
        let L := FractionRing R
        let δ : L := -(algebraMap (K t.castSucc) L (b (Fin.castSucc (Fin.last n))))⁻¹ *
          (algebraMap (K t.castSucc) L (b (Fin.last (n + 1))) +
            ∑ k : Fin n, algebraMap (K t.castSucc) L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2)
        let Q := QuadraticAlgebra L δ 0
        ∃ e : K t.succ ≃+* Q, ∀ x, e (f t x) = algebraMap (K t.castSucc) Q x) :
    ∃ (t : ℕ) (idx : Fin (t + 1) → Fin (s + 2))
      (f' : ∀ u : Fin t, K (idx u.castSucc) →+* K (idx u.succ))
      (ψ : K (idx (Fin.last t)) ≃+* K (Fin.last (s + 1))),
      idx 0 = 0 ∧
      (∀ (u : Fin t) j, a (idx u.succ) j = f' u (a (idx u.castSucc) j)) ∧
      (∀ j, ψ (a (idx (Fin.last t)) j) = a (Fin.last (s + 1)) j) ∧
      (∀ u : Fin t,
        let F := K (idx u.castSucc)
        ∃ b : Fin (n + 2) → F,
          (∀ y : Fin (n + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin n) F
          let L := FractionRing R
          let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last n))))⁻¹ *
            (algebraMap F L (b (Fin.last (n + 1))) +
              ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
                (algebraMap R L (MvPolynomial.X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∃ e : K (idx u.succ) ≃+* Q, ∀ x : F, e (f' u x) = algebraMap F Q x) := by
  obtain ⟨trans, htrans_self, htrans_succ⟩ := exists_fin_trans_maps K f
  have htrans_a : ∀ (i j : Fin (s + 2)) (hij : i ≤ j) (c : Fin (n + 1)),
      a j c = trans i j hij (a i c) := by
    intro i j hij c
    induction j using Fin.induction with
    | zero =>
      have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hij)
      subst hi0
      exact (htrans_self 0 (a 0 c)).symm
    | succ t ih =>
      by_cases hle : i ≤ t.castSucc
      · rw [ha_step t c, htrans_succ i t hle, ih hle]
      · have heq : i = t.succ := Fin.ext (by
          have h1 : i.val ≤ t.val + 1 := by simpa [Fin.le_def] using hij
          have h2 : ¬ (i.val ≤ t.val) := by simpa [Fin.le_def] using hle
          change i.val = t.val + 1
          omega)
        subst heq
        exact (htrans_self t.succ (a t.succ c)).symm
  let QuadStep : ∀ (i j : Fin (s + 2)), i ≤ j → Prop := fun i j hij =>
    let F := K i
    ∃ b : Fin (n + 2) → F,
      (∀ y : Fin (n + 2) → F, (∑ c, b c * y c ^ 2) = 0 → y = 0) ∧
      let R := MvPolynomial (Fin n) F
      let L := FractionRing R
      let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last n))))⁻¹ *
        (algebraMap F L (b (Fin.last (n + 1))) +
          ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∃ e : K j ≃+* Q, ∀ x : F, e (trans i j hij x) = algebraMap F Q x
  have hrec : ∀ k : ℕ, (hk : k ≤ s + 1) →
      ∃ (t : ℕ) (idx : Fin (t + 1) → Fin (s + 2))
        (hmono : ∀ u : Fin t, idx u.castSucc ≤ idx u.succ)
        (hle_last : idx (Fin.last t) ≤ ⟨k, Nat.lt_succ_of_le hk⟩)
        (ψ : K (idx (Fin.last t)) ≃+* K ⟨k, Nat.lt_succ_of_le hk⟩),
        idx 0 = 0 ∧
        (∀ x, ψ x = trans (idx (Fin.last t)) ⟨k, Nat.lt_succ_of_le hk⟩ hle_last x) ∧
        (∀ u : Fin t, QuadStep (idx u.castSucc) (idx u.succ) (hmono u)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨0, fun _ => 0, fun u => Fin.elim0 u, le_rfl, RingEquiv.refl (K 0), rfl, ?_,
        fun u => Fin.elim0 u⟩
      intro x
      exact (htrans_self 0 x).symm
    | succ k ih =>
      intro hk
      obtain ⟨t, idx, hmono, hle_last, ψ, hidx0, hψ, hquad⟩ := ih (Nat.le_of_succ_le hk)
      let tk : Fin (s + 1) := ⟨k, Nat.lt_of_succ_le hk⟩
      have htk_cast : tk.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      have htk_succ : tk.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rcases hstep tk with hbij | ⟨b, hb_an, e, he⟩
      · let φ : K tk.castSucc ≃+* K tk.succ := RingEquiv.ofBijective (f tk) hbij
        refine ⟨t, idx, hmono, le_trans hle_last (Fin.castSucc_le_succ tk), ψ.trans φ,
          hidx0, ?_, hquad⟩
        intro x
        change f tk (ψ x) = trans (idx (Fin.last t)) tk.succ _ x
        rw [hψ x, htrans_succ (idx (Fin.last t)) tk hle_last x]
        rfl
      · let idx' : Fin (t + 2) → Fin (s + 2) := fun i =>
          if h : i.val < t + 1 then idx ⟨i.val, h⟩ else tk.succ
        have hidx'_cast : ∀ i : Fin (t + 1), idx' i.castSucc = idx i := fun i => by
          simp only [idx', Fin.val_castSucc, i.isLt, dite_true]
        have hidx'_last : idx' (Fin.last (t + 1)) = tk.succ := by
          simp [idx']
        have hmono' : ∀ u : Fin (t + 1), idx' u.castSucc ≤ idx' u.succ := by
          intro u
          by_cases hu : u.val < t
          · have h1 : idx' u.castSucc = idx (Fin.castSucc ⟨u.val, hu⟩) := by
              have hlt : u.val < t + 1 := Nat.lt_succ_of_lt hu
              simp only [idx', Fin.val_castSucc, hlt, dite_true]
              rfl
            have h2 : idx' u.succ = idx (Fin.succ ⟨u.val, hu⟩) := by
              have hlt : u.val + 1 < t + 1 := Nat.succ_lt_succ hu
              simp only [idx', Fin.val_succ, hlt, dite_true]
              rfl
            rw [h1, h2]
            exact hmono ⟨u.val, hu⟩
          · have hut : u.val = t := by omega
            have h1 : idx' u.castSucc = idx (Fin.last t) := by
              have hlt : u.val < t + 1 := by omega
              simp only [idx', Fin.val_castSucc, hlt, dite_true]
              congr 1
              exact Fin.ext hut
            have h2 : idx' u.succ = tk.succ := by
              have hnot : ¬ (u.val + 1 < t + 1) := by omega
              simp only [idx', Fin.val_succ, hnot, dite_false]
            rw [h1, h2]
            exact le_trans hle_last (Fin.castSucc_le_succ tk)
        have hquad_last : QuadStep (idx (Fin.last t)) tk.succ
            (le_trans hle_last (Fin.castSucc_le_succ tk)) := by
          let b' : Fin (n + 2) → K (idx (Fin.last t)) := fun j => ψ.symm (b j)
          have hb'_an : ∀ y : Fin (n + 2) → K (idx (Fin.last t)),
              (∑ j, b' j * y j ^ 2) = 0 → y = 0 :=
            anisotropic_of_ringEquiv ψ b' b (fun j => by simp [b']) hb_an
          obtain ⟨eQ, heQ⟩ := quadricAlgebra_ringEquiv_of_ringEquiv ψ.symm b b' (fun j => rfl)
          refine ⟨b', hb'_an, e.trans eQ, fun x => ?_⟩
          rw [htrans_succ (idx (Fin.last t)) tk hle_last x]
          have hψx : trans (idx (Fin.last t)) tk.castSucc hle_last x = ψ x := (hψ x).symm
          rw [hψx]
          change eQ (e (f tk (ψ x))) = _
          rw [he (ψ x)]
          exact (heQ (ψ x)).trans (congrArg _ (ψ.symm_apply_apply x))
        have hquad' : ∀ u : Fin (t + 1), QuadStep (idx' u.castSucc) (idx' u.succ) (hmono' u) := by
          intro u
          by_cases hu : u.val < t
          · have h1 : idx' u.castSucc = idx (Fin.castSucc ⟨u.val, hu⟩) := by
              have hlt : u.val < t + 1 := Nat.lt_succ_of_lt hu
              simp only [idx', Fin.val_castSucc, hlt, dite_true]
              rfl
            have h2 : idx' u.succ = idx (Fin.succ ⟨u.val, hu⟩) := by
              have hlt : u.val + 1 < t + 1 := Nat.succ_lt_succ hu
              simp only [idx', Fin.val_succ, hlt, dite_true]
              rfl
            have hq := hquad ⟨u.val, hu⟩
            generalize_proofs hpf
            revert hpf
            rw [h1, h2]
            intro _
            exact hq
          · have hut : u.val = t := by omega
            have h1 : idx' u.castSucc = idx (Fin.last t) := by
              have hlt : u.val < t + 1 := by omega
              simp only [idx', Fin.val_castSucc, hlt, dite_true]
              congr 1
              exact Fin.ext hut
            have h2 : idx' u.succ = tk.succ := by
              have hnot : ¬ (u.val + 1 < t + 1) := by omega
              simp only [idx', Fin.val_succ, hnot, dite_false]
            generalize_proofs hpf
            revert hpf
            rw [h1, h2]
            intro _
            exact hquad_last
        have hle_new : idx' (Fin.last (t + 1)) ≤ ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
          rw [hidx'_last]; exact le_rfl
        let eqEquiv : ∀ {i j : Fin (s + 2)}, i = j → K i ≃+* K j := fun {i j} h => by
          subst h; exact RingEquiv.refl (K i)
        have hψ_new : ∀ x : K (idx' (Fin.last (t + 1))),
            eqEquiv hidx'_last x =
              trans (idx' (Fin.last (t + 1))) ⟨k + 1, Nat.lt_succ_of_le hk⟩ hle_new x := by
          have haux : ∀ (j : Fin (s + 2)) (hj : j = tk.succ) (hle : j ≤ tk.succ) (x : K j),
              eqEquiv hj x = trans j tk.succ hle x := by
            rintro j rfl hle x
            exact (htrans_self tk.succ x).symm
          exact haux _ hidx'_last hle_new
        refine ⟨t + 1, idx', hmono', hle_new, eqEquiv hidx'_last,
          (hidx'_cast 0).trans hidx0, hψ_new, hquad'⟩
  obtain ⟨t, idx, hmono, hle_last, ψ, hidx0, hψ, hquad⟩ := hrec (s + 1) le_rfl
  refine ⟨t, idx, fun u => trans (idx u.castSucc) (idx u.succ) (hmono u), ψ, hidx0,
    fun u j => htrans_a (idx u.castSucc) (idx u.succ) (hmono u) j, ?_, hquad⟩
  intro j
  exact (hψ _).trans (htrans_a (idx (Fin.last t)) (Fin.last (s + 1)) hle_last j).symm

theorem main : H1 → H2 → H3 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1.H2 := by
  intro h1 h2 h3 r m hr3 hm_eq R₀ K₀ a₀ ha0_an ha0_cl ha0_npf s K hFK e₀ f a ha0 ha_step hstep
  let _ : ∀ i, Field (K i) := hFK
  have hczK₀ : CharZero K₀ := by
    refine ⟨fun x y hxy => ?_⟩
    have h1 : algebraMap R₀ K₀ (MvPolynomial.C (x : ℚ)) =
        algebraMap R₀ K₀ (MvPolynomial.C (y : ℚ)) := by
      simpa only [map_natCast] using hxy
    exact Nat.cast_injective (R := ℚ)
      (MvPolynomial.C_injective (Fin (m + 2)) ℚ (IsFractionRing.injective R₀ K₀ h1))
  have hczK0 : CharZero (K 0) := charZero_of_ringHom e₀.toRingHom
  have hczKi : ∀ i : Fin (s + 2), CharZero (K i) := charZero_of_tower K f
  have h2Ki : ∀ i : Fin (s + 2), NeZero (2 : K i) := fun i =>
    letI : CharZero (K i) := hczKi i
    inferInstance
  have ha0_an_K0 : ∀ x : Fin (m + 2) → K 0, (∑ j, a 0 j * x j ^ 2) = 0 → x = 0 :=
    anisotropic_of_ringEquiv e₀.symm (a 0) a₀ (fun j => by rw [ha0 j, e₀.symm_apply_apply]) ha0_an
  have ha0_nz_K0 : ∀ j : Fin (m + 2), a 0 j ≠ 0 := anisotropic_coeff_ne_zero (a 0) ha0_an_K0
  have ha_nz : ∀ (i : Fin (s + 2)) j, a i j ≠ 0 := nonzero_of_tower K f a ha0_nz_K0 ha_step
  have ha0_cl_K0 : NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares (K 0) (a 0))) :=
    noZeroDivisors_clifford_of_ringEquiv e₀ a₀ (a 0) ha0 ha0_cl
  have ha0_npf_K0 : ∀ (c : K 0), c ≠ 0 → ∀ (u : Fin (r + 1) → K 0), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin (m + 2) → K 0) →ₗ[K 0] ((Fin (r + 1) → Bool) → K 0)),
        ¬ ∀ x, (∑ s, (∏ j, if s j then u j else 1) * (T x s) ^ 2) = c * ∑ i, a 0 i * x i ^ 2 :=
    notPfisterNeighbor_of_ringEquiv e₀.symm (a 0) a₀
      (fun j => by rw [ha0 j, e₀.symm_apply_apply]) ha0_npf
  let d : ℕ := 2 ^ (r - 1)
  have hd4 : 4 ≤ d := by
    have hpow : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    simpa [d] using hpow
  have h2d : 2 * d = m + 1 := by
    have hpow : 2 * 2 ^ (r - 1) = 2 ^ r := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  have h1_aux : ∀ (n : ℕ), n = 2 * d →
      ∀ (F : Type) [Field F] [NeZero (2 : F)] (a : Fin (n + 1) → F),
        (∀ j, a j ≠ 0) →
        (∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a),
          (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) →
        ∀ (b : Fin (n + 2) → F),
          (∀ y : Fin (n + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
          let R := MvPolynomial (Fin n) F
          let L := FractionRing R
          let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last n))))⁻¹ *
            (algebraMap F L (b (Fin.last (n + 1))) +
              ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
                (algebraMap R L (X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∀ e : Fin 3 →
              CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q (fun j => algebraMap F Q (a j))),
            (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
    rintro _ rfl
    exact h1 d hd4
  have h1_m := h1_aux (m + 1) h2d.symm
  have hae : ∀ i : Fin (s + 2),
      ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K i) (a i)),
        (∀ k, e k * e k = e k) → (∀ k l, k ≠ l → e k * e l = 0) → ∃ k, e k = 0 := by
    intro i
    induction i using Fin.induction with
    | zero => exact almostEssential_of_noZeroDivisors (K 0) (a 0) ha0_cl_K0
    | succ t ih =>
      have _ : NeZero (2 : K t.castSucc) := h2Ki t.castSucc
      rcases hstep t with hbij | ⟨b, hb_an, e, he⟩
      · let φ : K t.castSucc ≃+* K t.succ := RingEquiv.ofBijective (f t) hbij
        exact almostEssential_of_ringEquiv φ.symm (a t.succ) (a t.castSucc)
          (fun j => by rw [ha_step t j]; exact (φ.symm_apply_apply (a t.castSucc j)).symm) ih
      · have haeQ := h1_m (K t.castSucc) (a t.castSucc) (ha_nz t.castSucc) ih b hb_an
        refine almostEssential_of_ringEquiv e (a t.succ)
          (fun j => algebraMap (K t.castSucc) _ (a t.castSucc j)) ?_ haeQ
        intro j
        rw [ha_step t j, he]
  by_cases hr_eq : r = 3
  · subst hr_eq
    have hm7 : m = 7 := by omega
    subst hm7
    have hinv : ∀ i : Fin (s + 2),
        (∀ x : Fin 9 → K i, (∑ j, a i j * x j ^ 2) = 0 → x = 0) ∧
        (∀ (c : K i), c ≠ 0 → ∀ (u : Fin 4 → K i), (∀ j : Fin 4, u j ≠ 0) →
          ∀ (T : (Fin 9 → K i) →ₗ[K i] ((Fin 4 → Bool) → K i)),
            ¬ ∀ x : Fin 9 → K i,
              (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
                c * ∑ j : Fin 9, a i j * x j ^ 2) := by
      intro i
      induction i using Fin.induction with
      | zero => exact ⟨ha0_an_K0, ha0_npf_K0⟩
      | succ t ih =>
        let _ : CharZero (K t.castSucc) := hczKi t.castSucc
        rcases hstep t with hbij | ⟨b, hb_an, e, he⟩
        · let φ : K t.castSucc ≃+* K t.succ := RingEquiv.ofBijective (f t) hbij
          have hφ_a : ∀ j, a t.castSucc j = φ.symm (a t.succ j) := fun j => by
            rw [ha_step t j]; exact (φ.symm_apply_apply (a t.castSucc j)).symm
          exact ⟨anisotropic_of_ringEquiv φ.symm (a t.succ) (a t.castSucc) hφ_a ih.1,
            notPfisterNeighbor_of_ringEquiv φ.symm (a t.succ) (a t.castSucc) hφ_a ih.2⟩
        · obtain ⟨hanQ, hnpQ⟩ := h2 (K t.castSucc) (a t.castSucc) ih.1 (hae t.castSucc) ih.2 b hb_an
          have he_a : ∀ j, algebraMap (K t.castSucc) _ (a t.castSucc j) = e (a t.succ j) := by
            intro j
            rw [ha_step t j, he]
          exact ⟨anisotropic_of_ringEquiv e (a t.succ) _ he_a hanQ,
            notPfisterNeighbor_of_ringEquiv e (a t.succ) _ he_a hnpQ⟩
    exact (hinv (Fin.last (s + 1))).1
  · have hr4 : 4 ≤ r := by omega
    have hm1 : 2 ^ r = m + 1 := by omega
    have h3_aux : ∀ (n : ℕ), n = 2 ^ r →
        let R₀' := MvPolynomial (Fin (n + 1)) ℚ
        let K₀' := FractionRing R₀'
        ∀ (t : ℕ) (K' : Fin (t + 1) → Type) [∀ i, Field (K' i)]
          (e₀' : K₀' ≃+* K' 0) (f' : ∀ u : Fin t, K' u.castSucc →+* K' u.succ)
          (a' : ∀ i, Fin (n + 1) → K' i),
          (∀ j, a' 0 j = e₀' (algebraMap R₀' K₀' (X j))) →
          (∀ (u : Fin t) j, a' u.succ j = f' u (a' u.castSucc j)) →
          (∀ i, ∀ x : Fin (n + 1) → K' i, (∑ j, a' i j * x j ^ 2) = 0 → x = 0) →
          (∀ i, ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K' i) (a' i)),
            (∀ k, e k * e k = e k) → (∀ k l, k ≠ l → e k * e l = 0) → ∃ k, e k = 0) →
          (∀ u : Fin t,
            let F := K' u.castSucc
            ∃ b : Fin (n + 2) → F,
              (∀ y : Fin (n + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
              let R := MvPolynomial (Fin n) F
              let L := FractionRing R
              let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last n))))⁻¹ *
                (algebraMap F L (b (Fin.last (n + 1))) +
                  ∑ k : Fin n, algebraMap F L (b k.castSucc.castSucc) *
                    (algebraMap R L (X k)) ^ 2)
              let Q := QuadraticAlgebra L δ 0
              ∃ e : K' u.succ ≃+* Q, ∀ x : F, e (f' u x) = algebraMap F Q x) →
          let F := K' (Fin.last t)
          ∀ b : Fin (n + 2) → F,
            (∀ y : Fin (n + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
            let R := MvPolynomial (Fin n) F
            let p : R := (C (b (Fin.last (n + 1))) : R) +
              ∑ k : Fin n, (C (b k.castSucc.castSucc) : R) * (X k : R) ^ 2
            ∀ U V : Fin (n + 1) → R,
              (C (b (Fin.castSucc (Fin.last n))) : R) * (∑ j, (C (a' (Fin.last t) j) : R) * U j ^ 2) =
                p * (∑ j, (C (a' (Fin.last t) j) : R) * V j ^ 2) →
              (∑ j, (C (a' (Fin.last t) j) : R) * U j * V j) = 0 →
              U = 0 ∧ V = 0 := by
      rintro _ rfl
      exact h3 r hr4
    have h3_m := h3_aux (m + 1) hm1.symm
    obtain ⟨t, idx, f', ψ, hidx0, hf'_a, hψ_a, hquad'⟩ :=
      collapse_bijective_steps K f a ha_step hstep
    let K' : Fin (t + 1) → Type := fun i => K (idx i)
    let _ : ∀ i, Field (K' i) := fun i => hFK (idx i)
    let _ : ∀ i, CharZero (K' i) := fun i => hczKi (idx i)
    let a' : ∀ i : Fin (t + 1), Fin (m + 2) → K' i := fun i => a (idx i)
    have hae' : ∀ i : Fin (t + 1),
        ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K' i) (a' i)),
          (∀ k, e k * e k = e k) → (∀ k l, k ≠ l → e k * e l = 0) → ∃ k, e k = 0 :=
      fun i => hae (idx i)
    let eqEquiv0 : ∀ {i j : Fin (s + 2)}, i = j → K i ≃+* K j := fun {i j} h => by
      subst h; exact RingEquiv.refl (K i)
    let he₀' : K₀ ≃+* K' 0 := e₀.trans (eqEquiv0 hidx0.symm)
    have ha'0 : ∀ j, a' 0 j = he₀' (a₀ j) := by
      intro j
      have haux : ∀ (i : Fin (s + 2)) (hi : i = 0), a i j = eqEquiv0 hi.symm (a 0 j) := by
        rintro i rfl; rfl
      change a (idx 0) j = eqEquiv0 hidx0.symm (e₀ (a₀ j))
      rw [← ha0 j]
      exact haux (idx 0) hidx0
    have ha'0_an : ∀ x : Fin (m + 2) → K' 0, (∑ j, a' 0 j * x j ^ 2) = 0 → x = 0 :=
      anisotropic_of_ringEquiv he₀'.symm (a' 0) a₀
        (fun j => by rw [ha'0 j, he₀'.symm_apply_apply]) ha0_an
    have hall_an : ∀ k : ℕ, (hk : k ≤ t) →
        ∀ x : Fin (m + 2) → K' ⟨k, Nat.lt_succ_of_le hk⟩,
          (∑ j, a' ⟨k, Nat.lt_succ_of_le hk⟩ j * x j ^ 2) = 0 → x = 0 := by
      intro k
      refine Nat.strongRecOn (motive := fun k => (hk : k ≤ t) →
        ∀ x : Fin (m + 2) → K' ⟨k, Nat.lt_succ_of_le hk⟩,
          (∑ j, a' ⟨k, Nat.lt_succ_of_le hk⟩ j * x j ^ 2) = 0 → x = 0) k ?_
      intro k ih hk
      cases k with
      | zero => exact ha'0_an
      | succ p =>
        let emb : Fin (p + 1) → Fin (t + 1) := fun j => ⟨j.val, by omega⟩
        let emb_step : Fin p → Fin t := fun u => ⟨u.val, by omega⟩
        let Kp : Fin (p + 1) → Type := fun j => K' (emb j)
        let _ : ∀ j, Field (Kp j) := fun j => hFK (idx (emb j))
        let _ : ∀ j, CharZero (Kp j) := fun j => hczKi (idx (emb j))
        let fp : ∀ u : Fin p, Kp u.castSucc →+* Kp u.succ := fun u => f' (emb_step u)
        let ap : ∀ j : Fin (p + 1), Fin (m + 2) → Kp j := fun j => a' (emb j)
        have hstep_p : ∀ (u : Fin p) j, ap u.succ j = fp u (ap u.castSucc j) :=
          fun u j => hf'_a (emb_step u) j
        have hquad_p : ∀ u : Fin p,
            let F := Kp u.castSucc
            ∃ b : Fin (m + 3) → F,
              (∀ y : Fin (m + 3) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
              let R := MvPolynomial (Fin (m + 1)) F
              let L := FractionRing R
              let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
                (algebraMap F L (b (Fin.last (m + 2))) +
                  ∑ k : Fin (m + 1), algebraMap F L (b k.castSucc.castSucc) *
                    (algebraMap R L (MvPolynomial.X k)) ^ 2)
              let Q := QuadraticAlgebra L δ 0
              ∃ e : Kp u.succ ≃+* Q, ∀ x : F, e (fp u x) = algebraMap F Q x :=
          fun u => hquad' (emb_step u)
        have han_p : ∀ j : Fin (p + 1),
            ∀ x : Fin (m + 2) → Kp j, (∑ c, ap j c * x c ^ 2) = 0 → x = 0 :=
          fun j => ih j.val (by omega) (by omega)
        have hae_p : ∀ j : Fin (p + 1),
            ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares (Kp j) (ap j)),
              (∀ c, e c * e c = e c) → (∀ c l, c ≠ l → e c * e l = 0) → ∃ c, e c = 0 :=
          fun j => hae' (emb j)
        let pFin : Fin t := ⟨p, by omega⟩
        have _ : NeZero (2 : K' pFin.castSucc) := h2Ki (idx pFin.castSucc)
        obtain ⟨b, hb_an, e, he⟩ := hquad' pFin
        have hpoly := h3_m p Kp he₀' fp ap ha'0 hstep_p han_p hae_p hquad_p b hb_an
        have hanQ := quadric_anisotropic_of_poly_obstruction (ap (Fin.last p)) b hb_an hpoly
        have he_a : ∀ j, algebraMap (K' pFin.castSucc) _ (a' pFin.castSucc j) = e (a' pFin.succ j) := by
          intro j
          dsimp only [a']
          rw [hf'_a pFin j, he]
        exact anisotropic_of_ringEquiv e (a' pFin.succ) _ he_a hanQ
    have hlast_an := hall_an t le_rfl
    exact anisotropic_of_ringEquiv ψ.symm (a (Fin.last (s + 1))) (a' (Fin.last t))
      (fun j => by rw [← hψ_a j, ψ.symm_apply_apply]) hlast_an

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1_H2_R1
