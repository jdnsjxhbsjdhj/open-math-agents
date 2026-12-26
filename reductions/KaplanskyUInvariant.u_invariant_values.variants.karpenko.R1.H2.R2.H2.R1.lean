import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction R1 of Karpenko odd-dimension quadric-tower anisotropy (`R1.H2.R2.H2`)

We decompose the finite quadric-tower anisotropy step `H2` of `R1.H2.R2` into four self-contained
mathematical components:

1. `H1` (Merkurjev 1991 index reduction, single step, all `d >= 4`):
   The almost-essential property (no triple of nonzero pairwise orthogonal idempotents in
   `CliffordAlgebra.even`, equivalent to Schur index at least `2 ^ (d - 1)`) is preserved over
   the explicit affine quadric function field `Q` of any anisotropic `(2 * d + 2)`-form `b`.
2. `H2` (Essential 9-form is not a 4-fold Pfister neighbor, `d = 4`):
   Any nondegenerate diagonal 9-form whose even Clifford algebra has no zero divisors is not a
   4-fold Pfister neighbor.
3. `H3` (Izhboldin 2001 single-step preservation, `d = 4`, no tower):
   For an anisotropic, almost-essential, non-4-fold-Pfister-neighbor 9-form `a` and any
   anisotropic 10-form `b`, both anisotropy and non-Pfister-neighbor status are preserved over
   the explicit affine quadric function field `Q` of `b`.
4. `H4` (Karpenko 2026 polynomial obstruction at first failure, `d >= 5`):
   Along any finite quadric tower where every stage is anisotropic and almost essential and the
   initial form is essential, the Cassels-Pfister polynomial system over
   `MvPolynomial (Fin (2 * d)) (K (Fin.last t))` for the next anisotropic `(2 * d + 2)`-form `b`
   has only the zero solution.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1

open scoped BigOperators
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2

/-- Single-step Merkurjev index reduction: having no three nonzero pairwise orthogonal
idempotents in the even Clifford algebra is preserved over the explicit affine quadric function
field of any anisotropic `(2 * d + 2)`-form for every `d >= 4`. -/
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

/-- Base case for `d = 4`: any nondegenerate diagonal 9-form whose even Clifford algebra has no
zero divisors is not a 4-fold Pfister neighbor. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NeZero (2 : F)] (a : Fin 9 → F),
    (∀ j, a j ≠ 0) →
    NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a)) →
    ∀ (c : F), c ≠ 0 → ∀ (u : Fin 4 → F), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F)),
        ¬ ∀ x : Fin 9 → F,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2

/-- Single-step Izhboldin preservation for `d = 4`: over the explicit affine quadric function
field of an anisotropic 10-form, an anisotropic almost-essential non-4-fold-Pfister-neighbor
9-form remains anisotropic and not a 4-fold Pfister neighbor. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [NeZero (2 : F)] (a : Fin 9 → F),
    (∀ j, a j ≠ 0) →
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

/-- Karpenko polynomial obstruction at the first failure step for `d >= 5` with `2 * d + 2` and
`2 * d + 4` not powers of `2`. -/
def H4 : Prop :=
  ∀ d, 5 ≤ d → (∀ r, 2 ^ r ≠ 2 * d + 2) → (∀ r, 2 ^ r ≠ 2 * d + 4) →
    ∀ (t : ℕ) (K : Fin (t + 1) → Type) [∀ i, Field (K i)] [NeZero (2 : K 0)]
      (f : ∀ u : Fin t, K u.castSucc →+* K u.succ) (a : ∀ i, Fin (2 * d + 1) → K i),
      (∀ j, a 0 j ≠ 0) →
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K 0) (a 0))) →
      (∀ i, ∀ x : Fin (2 * d + 1) → K i, (∑ j, a i j * x j ^ 2) = 0 → x = 0) →
      (∀ i, ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K i) (a i)),
        (∀ k, e k * e k = e k) → (∀ k l, k ≠ l → e k * e l = 0) → ∃ k, e k = 0) →
      (∀ (u : Fin t) j, a u.succ j = f u (a u.castSucc j)) →
      (∀ u : Fin t,
        let F := K u.castSucc
        ∃ b : Fin (2 * d + 2) → F,
          (∀ y : Fin (2 * d + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin (2 * d)) F
          let L := FractionRing R
          let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (2 * d)))))⁻¹ *
            (algebraMap F L (b (Fin.last (2 * d + 1))) +
              ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
                (algebraMap R L (MvPolynomial.X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∃ e : K u.succ ≃+* Q, ∀ x : F, e (f u x) = algebraMap F Q x) →
      let F := K (Fin.last t)
      ∀ b : Fin (2 * d + 2) → F,
        (∀ y : Fin (2 * d + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
        let R := MvPolynomial (Fin (2 * d)) F
        let p : R := (MvPolynomial.C (b (Fin.last (2 * d + 1))) : R) +
          ∑ k : Fin (2 * d), (MvPolynomial.C (b k.castSucc.castSucc) : R) * (MvPolynomial.X k : R) ^ 2
        ∀ U V : Fin (2 * d + 1) → R,
          (MvPolynomial.C (b (Fin.castSucc (Fin.last (2 * d)))) : R) *
            (∑ j, (MvPolynomial.C (a (Fin.last t) j) : R) * U j ^ 2) =
            p * (∑ j, (MvPolynomial.C (a (Fin.last t) j) : R) * V j ^ 2) →
          (∑ j, (MvPolynomial.C (a (Fin.last t) j) : R) * U j * V j) = 0 →
          U = 0 ∧ V = 0

lemma almostEssential_of_noZeroDivisors {d : ℕ} (R : Type) [CommRing R] (a : Fin (2 * d + 1) → R)
    (h : NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares R a))) :
    ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares R a),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0 := by
  intro e _ horth
  have h01 : e 0 * e 1 = 0 := horth 0 1 (by decide)
  rcases h.eq_zero_or_eq_zero_of_mul_eq_zero h01 with h0 | h1
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩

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

lemma almostEssential_of_ringEquiv {d : ℕ} {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (a₁ : Fin (2 * d + 1) → R₁) (a₂ : Fin (2 * d + 1) → R₂)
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

lemma notPfisterNeighbor4_of_ringEquiv {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (a₁ : Fin 9 → R₁) (a₂ : Fin 9 → R₂)
    (ha : ∀ j, a₂ j = φ (a₁ j))
    (h : ∀ (c : R₂), c ≠ 0 → ∀ (u : Fin 4 → R₂), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → R₂) →ₗ[R₂] ((Fin 4 → Bool) → R₂)),
        ¬ ∀ x : Fin 9 → R₂,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a₂ i * x i ^ 2) :
    ∀ (c : R₁), c ≠ 0 → ∀ (u : Fin 4 → R₁), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → R₁) →ₗ[R₁] ((Fin 4 → Bool) → R₁)),
        ¬ ∀ x : Fin 9 → R₁,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a₁ i * x i ^ 2 := by
  intro c hc u hu T hT
  let T' : (Fin 9 → R₂) →ₗ[R₂] ((Fin 4 → Bool) → R₂) :=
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
  have hlhs : (∑ s : Fin 4 → Bool,
      (∏ j : Fin 4, if s j then φ (u j) else (1 : R₂)) * (T' y s) ^ 2) =
      ∑ s : Fin 4 → Bool,
        φ ((∏ j : Fin 4, if s j then u j else (1 : R₁)) * (T (fun i => φ.symm (y i)) s) ^ 2) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases s j <;> simp
  have hrhs : φ c * ∑ i : Fin 9, a₂ i * y i ^ 2 =
      φ c * ∑ i : Fin 9, φ (a₁ i * (φ.symm (y i)) ^ 2) := by
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ha i, φ.apply_symm_apply]
  rw [hlhs, hrhs]
  exact hy

lemma neZero_two_of_tower {s : ℕ} (K : Fin (s + 1) → Type) [∀ i, Field (K i)] [NeZero (2 : K 0)]
    (f : ∀ t : Fin s, K t.castSucc →+* K t.succ) :
    ∀ i : Fin (s + 1), NeZero (2 : K i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact inferInstance
  | succ t ih =>
    have _ : NeZero (2 : K t.castSucc) := ih
    exact NeZero.nat_of_injective (n := 2) (f t).injective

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

lemma quadric_anisotropic_of_poly_obstruction {d : ℕ} {F : Type} [Field F] [NeZero (2 : F)]
    (a : Fin (2 * d + 1) → F)
    (b : Fin (2 * d + 2) → F)
    (hb : ∀ y : Fin (2 * d + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0)
    (hpoly :
      let R := MvPolynomial (Fin (2 * d)) F
      let p : R := MvPolynomial.C (b (Fin.last (2 * d + 1))) +
        ∑ k : Fin (2 * d), MvPolynomial.C (b k.castSucc.castSucc) * (MvPolynomial.X k : R) ^ 2
      ∀ U V : Fin (2 * d + 1) → R,
        MvPolynomial.C (b (Fin.castSucc (Fin.last (2 * d)))) *
          (∑ j, MvPolynomial.C (a j) * U j ^ 2) =
          p * (∑ j, MvPolynomial.C (a j) * V j ^ 2) →
        (∑ j, MvPolynomial.C (a j) * U j * V j) = 0 →
        U = 0 ∧ V = 0) :
    let R := MvPolynomial (Fin (2 * d)) F
    let L := FractionRing R
    let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (2 * d)))))⁻¹ *
      (algebraMap F L (b (Fin.last (2 * d + 1))) +
        ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∀ z : Fin (2 * d + 1) → Q, (∑ j, algebraMap F Q (a j) * z j ^ 2) = 0 → z = 0 := by
  dsimp only
  set R := MvPolynomial (Fin (2 * d)) F
  set L := FractionRing R
  set idx1 : Fin (2 * d + 2) := Fin.castSucc (Fin.last (2 * d))
  set idx2 : Fin (2 * d + 2) := Fin.last (2 * d + 1)
  set p : R := MvPolynomial.C (b idx2) +
    ∑ k : Fin (2 * d), MvPolynomial.C (b k.castSucc.castSucc) * (MvPolynomial.X k : R) ^ 2
  set δ : L := -(algebraMap F L (b idx1))⁻¹ *
    (algebraMap F L (b idx2) +
      ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  have hb_nz : ∀ j, b j ≠ 0 := anisotropic_coeff_ne_zero b hb
  have hC_map : ∀ c : F, algebraMap R L (MvPolynomial.C c) = algebraMap F L c := fun _ => rfl
  have hp_map : algebraMap R L p =
      algebraMap F L (b idx2) +
        ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2 := by
    simp only [p, map_add, map_sum, map_mul, map_pow, hC_map]
  intro z hz
  have hre : (∑ j, algebraMap F L (a j) * (z j).re ^ 2) +
      δ * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) = 0 := by
    have h1 := congrArg (QuadraticAlgebra.reₗ δ 0) hz
    rw [map_sum, map_zero] at h1
    have hterm : ∀ j : Fin (2 * d + 1),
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
    have hsum : (∑ j : Fin (2 * d + 1), QuadraticAlgebra.reₗ δ 0 (algebraMap F Q (a j) * z j ^ 2)) =
        (∑ j, algebraMap F L (a j) * (z j).re ^ 2) +
          δ * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hsum]
    exact h1
  have him : (∑ j, algebraMap F L (a j) * (z j).re * (z j).im) = 0 := by
    have h1 := congrArg (QuadraticAlgebra.imₗ δ 0) hz
    rw [map_sum, map_zero] at h1
    have hterm : ∀ j : Fin (2 * d + 1),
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
    have hsum : (∑ j : Fin (2 * d + 1), QuadraticAlgebra.imₗ δ 0 (algebraMap F Q (a j) * z j ^ 2)) =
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
    have hsumU : (∑ j : Fin (2 * d + 1), algebraMap R L (MvPolynomial.C (a j) * U j ^ 2)) =
        (algebraMap R L (D : R)) ^ 2 * (∑ j, algebraMap F L (a j) * (z j).re ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hC_map, ← hU_mul j]
      ring
    have hsumV : (∑ j : Fin (2 * d + 1), algebraMap R L (MvPolynomial.C (a j) * V j ^ 2)) =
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
          ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2 := by
      have hneg : -δ = (algebraMap F L (b idx1))⁻¹ *
          (algebraMap F L (b idx2) +
            ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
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
    have hsumUV : (∑ j : Fin (2 * d + 1), algebraMap R L (MvPolynomial.C (a j) * U j * V j)) =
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

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 d hd4 hpow2 hpow4 s K hFK h2K0 f a ha0_nz ha0_an ha0_cl ha_step hquad
  let _ : ∀ i, Field (K i) := hFK
  have h2Ki : ∀ i : Fin (s + 1), NeZero (2 : K i) := neZero_two_of_tower K f
  have ha_nz : ∀ (i : Fin (s + 1)) j, a i j ≠ 0 := nonzero_of_tower K f a ha0_nz ha_step
  have hae : ∀ i : Fin (s + 1),
      ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K i) (a i)),
        (∀ k, e k * e k = e k) → (∀ k l, k ≠ l → e k * e l = 0) → ∃ k, e k = 0 := by
    intro i
    induction i using Fin.induction with
    | zero => exact almostEssential_of_noZeroDivisors (K 0) (a 0) ha0_cl
    | succ t ih =>
      have _ : NeZero (2 : K t.castSucc) := h2Ki t.castSucc
      obtain ⟨b, hb_an, e, he⟩ := hquad t
      have haeQ := h1 d hd4 (K t.castSucc) (a t.castSucc) (ha_nz t.castSucc) ih b hb_an
      refine almostEssential_of_ringEquiv e (a t.succ)
        (fun j => algebraMap (K t.castSucc) _ (a t.castSucc j)) ?_ haeQ
      intro j
      rw [ha_step t j, he]
  by_cases hd_eq : d = 4
  · subst hd_eq
    have hinv : ∀ i : Fin (s + 1),
        (∀ x : Fin 9 → K i, (∑ j, a i j * x j ^ 2) = 0 → x = 0) ∧
        (∀ (c : K i), c ≠ 0 → ∀ (u : Fin 4 → K i), (∀ j : Fin 4, u j ≠ 0) →
          ∀ (T : (Fin 9 → K i) →ₗ[K i] ((Fin 4 → Bool) → K i)),
            ¬ ∀ x : Fin 9 → K i,
              (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
                c * ∑ j : Fin 9, a i j * x j ^ 2) := by
      intro i
      induction i using Fin.induction with
      | zero => exact ⟨ha0_an, h2 (K 0) (a 0) ha0_nz ha0_cl⟩
      | succ t ih =>
        have _ : NeZero (2 : K t.castSucc) := h2Ki t.castSucc
        obtain ⟨b, hb_an, e, he⟩ := hquad t
        obtain ⟨hanQ, hnpQ⟩ := h3 (K t.castSucc) (a t.castSucc) (ha_nz t.castSucc)
          ih.1 (hae t.castSucc) ih.2 b hb_an
        have he_a : ∀ j, algebraMap (K t.castSucc) _ (a t.castSucc j) = e (a t.succ j) := by
          intro j
          rw [ha_step t j, he]
        exact ⟨anisotropic_of_ringEquiv e (a t.succ) _ he_a hanQ,
          notPfisterNeighbor4_of_ringEquiv e (a t.succ) _ he_a hnpQ⟩
    exact (hinv (Fin.last s)).1
  · have hd5 : 5 ≤ d := by omega
    have hall_an : ∀ m : ℕ, (hm : m ≤ s) →
        ∀ x : Fin (2 * d + 1) → K ⟨m, Nat.lt_succ_of_le hm⟩,
          (∑ j, a ⟨m, Nat.lt_succ_of_le hm⟩ j * x j ^ 2) = 0 → x = 0 := by
      intro m
      refine Nat.strongRecOn (motive := fun m => (hm : m ≤ s) →
        ∀ x : Fin (2 * d + 1) → K ⟨m, Nat.lt_succ_of_le hm⟩,
          (∑ j, a ⟨m, Nat.lt_succ_of_le hm⟩ j * x j ^ 2) = 0 → x = 0)
        m ?_
      intro m ih hm
      cases m with
      | zero => exact ha0_an
      | succ t =>
        let emb : Fin (t + 1) → Fin (s + 1) := fun j => ⟨j.val, by omega⟩
        let emb_step : Fin t → Fin s := fun u => ⟨u.val, by omega⟩
        let Kp : Fin (t + 1) → Type := fun j => K (emb j)
        let _ : ∀ j, Field (Kp j) := fun j => hFK (emb j)
        have _ : NeZero (2 : Kp 0) := h2K0
        let fp : ∀ u : Fin t, Kp u.castSucc →+* Kp u.succ := fun u => f (emb_step u)
        let ap : ∀ j : Fin (t + 1), Fin (2 * d + 1) → Kp j := fun j => a (emb j)
        have hstep_p : ∀ (u : Fin t) j, ap u.succ j = fp u (ap u.castSucc j) :=
          fun u j => ha_step (emb_step u) j
        have hquad_p : ∀ u : Fin t,
            let F := Kp u.castSucc
            ∃ b : Fin (2 * d + 2) → F,
              (∀ y : Fin (2 * d + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
              let R := MvPolynomial (Fin (2 * d)) F
              let L := FractionRing R
              let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (2 * d)))))⁻¹ *
                (algebraMap F L (b (Fin.last (2 * d + 1))) +
                  ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
                    (algebraMap R L (MvPolynomial.X k)) ^ 2)
              let Q := QuadraticAlgebra L δ 0
              ∃ e : Kp u.succ ≃+* Q, ∀ x : F, e (fp u x) = algebraMap F Q x :=
          fun u => hquad (emb_step u)
        have han_p : ∀ j : Fin (t + 1),
            ∀ x : Fin (2 * d + 1) → Kp j, (∑ k, ap j k * x k ^ 2) = 0 → x = 0 :=
          fun j => ih j.val (by omega) (by omega)
        have hae_p : ∀ j : Fin (t + 1),
            ∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares (Kp j) (ap j)),
              (∀ k, e k * e k = e k) → (∀ k l, k ≠ l → e k * e l = 0) → ∃ k, e k = 0 :=
          fun j => hae (emb j)
        let tFin : Fin s := ⟨t, by omega⟩
        have _ : NeZero (2 : K tFin.castSucc) := h2Ki tFin.castSucc
        obtain ⟨b, hb_an, e, he⟩ := hquad tFin
        have hpoly := h4 d hd5 hpow2 hpow4 t Kp fp ap ha0_nz ha0_cl han_p hae_p hstep_p hquad_p
          b hb_an
        have hanQ := quadric_anisotropic_of_poly_obstruction (ap (Fin.last t)) b hb_an hpoly
        have he_a : ∀ j, algebraMap (K tFin.castSucc) _ (a tFin.castSucc j) = e (a tFin.succ j) := by
          intro j
          rw [ha_step tFin j, he]
        exact anisotropic_of_ringEquiv e (a tFin.succ) _ he_a hanQ
    exact hall_an s le_rfl

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1
