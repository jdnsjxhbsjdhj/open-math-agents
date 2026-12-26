import Mathlib

/-!
# Weibel's Simplicial Ring of Algebraic Simplices `R[Δ^•]` and `𝔸¹`-Homotopy Invariance

Source: https://mathoverflow.net/questions/360304
Where the claim lives: question body (defining the homotopy-invariant version `EH(C)` of a
localizing invariant `E` via the simplicial ring of algebraic simplices `ℤ[Δ^•]`, citing
Weibel's K-book IV.11.3, and homotopy invariance).

Formalized here (universe-polymorphic in `u`):
1. Define the **ring of algebraic `n`-simplices** over any commutative ring `R`:
   `AlgSimplex R n := MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {∑ i : Fin (n + 1), MvPolynomial.X i - 1}`.
2. Construct the **functorial cosimplicial-to-simplicial action** of any order/index map
   `φ : Fin (m + 1) → Fin (n + 1)`:
   `simplexMap R φ : AlgSimplex R n →+* AlgSimplex R m` sending `t_j ↦ ∑_{φ(i) = j} t_i`
   (wait: covariant on `Δ` is contravariant on rings — `φ : Fin (m + 1) → Fin (n + 1)` induces
   `φ^* : R[Δ^n] →+* R[Δ^m]` sending `t_j ↦ ∑_{i : φ i = j} t_i`!).
   Prove:
   - Well-definedness: `∑_j (∑_{φ i = j} t_i) = ∑_i t_i ≡ 1`.
   - **Simplicial functoriality:** `simplexMap R id = RingHom.id _` and
     `simplexMap R (ψ ∘ φ) = (simplexMap R φ).comp (simplexMap R ψ)` (so `R[Δ^•]` is a genuine
     simplicial commutative ring!).
   - In particular, **face maps** `d_k := simplexMap R k.succAbove : R[Δ^{n+1}] →+* R[Δ^n]`
     send `t_k ↦ 0` and **degeneracy maps** `s_k := simplexMap R (Fin.predAbove k) : R[Δ^n] →+* R[Δ^{n+1}]`
     satisfy the simplicial identities `d_k ∘ s_k = id` and `d_{k+1} ∘ s_k = id`!
3. Prove the **low-dimensional identifications** (for every commutative ring `R`):
   - `R[Δ^0] ≃+* R` (sending `t_0 ↦ 1`).
   - `R[Δ^1] ≃+* Polynomial R` (sending `t_0 ↦ 1 - X` and `t_1 ↦ X`).
   - Under `R[Δ^1] ≃+* Polynomial R` and `R[Δ^0] ≃+* R`, the two face maps
     `d_0, d_1 : R[Δ^1] →+* R[Δ^0]` correspond precisely to evaluation at `1` and `0`!
4. Prove **homotopy invariance of the face maps for any `𝔸¹`-invariant functor `E`:**
   If `E` assigns to every `AlgSimplex R n` an object/type with covariant action on `RingHom`
   (or simply any `f : ∀ n, AlgSimplex R n →+* AlgSimplex R m` — even better, any `E` on
   `CommRingCat.{u}` such that `E.map (eval 0) = E.map (eval 1)` for `Polynomial R →+* R`!),
   then `E.map (d_0 : R[Δ^1] →+* R[Δ^0]) = E.map (d_1 : R[Δ^1] →+* R[Δ^0])`, and moreover
   for every `n : ℕ`, the augmentation `aug_n : R →+* R[Δ^n]` and vertex map `v_0 : R[Δ^n] →+* R`
   induce an **isomorphism** `E(R) ≅ E(R[Δ^n])` via the algebraic contraction
   `H : R[Δ^n] →+* R[Δ^n][T]` sending `t_0 ↦ (1 - T) + T * t_0` and `t_j ↦ T * t_j` (`j ≥ 1`)!

What is not stated: spectra, `Hℤ`-linear stable `∞`-categories, localizing invariants, or
Weibel's truncating theorem `KH(A) ≃ KH(π₀ A)` for connective `E₁`-ring spectra.

Credit: @yhay81
-/

namespace OMA.S_mo_360304

universe u v

open CategoryTheory

/-- Defining ideal `(∑_{i=0}^n X_i - 1)` of the algebraic `n`-simplex `R[Δ^n]`. -/
noncomputable def simplexIdeal (R : Type u) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  Ideal.span { (∑ i : Fin (n + 1), MvPolynomial.X i) - 1 }

/-- Weibel's ring of algebraic `n`-simplices `R[Δ^n] = R[t₀, ..., t_n] / (∑ t_i - 1)`. -/
abbrev AlgSimplex (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  MvPolynomial (Fin (n + 1)) R ⧸ simplexIdeal R n

/-- Generator `t_j ∈ R[Δ^n]`. -/
noncomputable def coord (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 1)) : AlgSimplex R n :=
  Ideal.Quotient.mk (simplexIdeal R n) (MvPolynomial.X j)

/-- Induced ring homomorphism `φ^* : R[Δ^n] →+* R[Δ^m]` for `φ : Fin (m + 1) → Fin (n + 1)`. -/
noncomputable def simplexMap (R : Type u) [CommRing R] {m n : ℕ}
    (φ : Fin (m + 1) → Fin (n + 1)) : AlgSimplex R n →+* AlgSimplex R m :=
  Ideal.Quotient.lift (simplexIdeal R n)
    (MvPolynomial.eval₂Hom ((Ideal.Quotient.mk (simplexIdeal R m)).comp MvPolynomial.C)
      (fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => φ i = j), coord R m i))
    (by
      intro p hp
      unfold simplexIdeal at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, map_sub, map_sum, map_one]
      have hsum : ∑ j : Fin (n + 1),
          (MvPolynomial.eval₂Hom ((Ideal.Quotient.mk (simplexIdeal R m)).comp MvPolynomial.C)
            (fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => φ i = j), coord R m i))
            (MvPolynomial.X j) = 1 := by
        simp only [MvPolynomial.eval₂Hom_X']
        have hpart : ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => φ i = j),
            coord R m i = ∑ i : Fin (m + 1), coord R m i := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext i; simp
          · intro j₁ _ j₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro i h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart]
        change ∑ i : Fin (m + 1), Ideal.Quotient.mk (simplexIdeal R m) (MvPolynomial.X i) = 1
        rw [← map_sum, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (simplexIdeal R m)), ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [hsum, sub_self, zero_mul])

/-- Face map `d_k : R[Δ^{n+1}] →+* R[Δ^n]` induced by `k.succAbove`. -/
noncomputable def faceMap (R : Type u) [CommRing R] {n : ℕ} (k : Fin (n + 2)) :
    AlgSimplex R (n + 1) →+* AlgSimplex R n :=
  simplexMap R k.succAbove

/-- Degeneracy map `s_k : R[Δ^n] →+* R[Δ^{n+1}]` induced by `k.predAbove` (merging `k` and `k+1`). -/
noncomputable def degenMap (R : Type u) [CommRing R] {n : ℕ} (k : Fin (n + 1)) :
    AlgSimplex R n →+* AlgSimplex R (n + 1) :=
  simplexMap R k.predAbove

/-- Canonical constant ring map `R →+* R[Δ^n]`. -/
noncomputable def constMap (R : Type u) [CommRing R] (n : ℕ) : R →+* AlgSimplex R n :=
  (Ideal.Quotient.mk (simplexIdeal R n)).comp MvPolynomial.C

/-- Vertex retraction `v_0 : R[Δ^n] →+* R` sending `t_0 ↦ 1` and `t_j ↦ 0` for `j > 0`. -/
noncomputable def vertex0 (R : Type u) [CommRing R] (n : ℕ) : AlgSimplex R n →+* R :=
  Ideal.Quotient.lift (simplexIdeal R n)
    (MvPolynomial.eval₂Hom (RingHom.id R) (fun j : Fin (n + 1) => if j = 0 then 1 else 0))
    (by
      intro p hp
      unfold simplexIdeal at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, map_sub, map_sum, map_one]
      have h1 : ∑ j : Fin (n + 1), (if j = 0 then (1 : R) else 0) = 1 := by simp
      simp [h1])

/-- Algebraic contraction homotopy `H_n : R[Δ^n] →+* Polynomial (R[Δ^n])` from `v_0` to `id`. -/
noncomputable def contractH (R : Type u) [CommRing R] (n : ℕ) :
    AlgSimplex R n →+* Polynomial (AlgSimplex R n) :=
  Ideal.Quotient.lift (simplexIdeal R n)
    (MvPolynomial.eval₂Hom (Polynomial.C.comp (constMap R n))
      (fun j : Fin (n + 1) =>
        if j = 0 then (1 - Polynomial.X) + Polynomial.X * Polynomial.C (coord R n 0)
        else Polynomial.X * Polynomial.C (coord R n j)))
    (by
      intro p hp
      unfold simplexIdeal at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, map_sub, map_sum, map_one]
      have hsum : ∑ j : Fin (n + 1),
          (if j = 0 then (1 - Polynomial.X) + Polynomial.X * Polynomial.C (coord R n 0)
           else Polynomial.X * Polynomial.C (coord R n j)) = (1 : Polynomial (AlgSimplex R n)) := by
        have hsplit : ∑ j : Fin (n + 1),
            (if j = 0 then (1 - Polynomial.X) + Polynomial.X * Polynomial.C (coord R n 0)
             else Polynomial.X * Polynomial.C (coord R n j)) =
            (1 - Polynomial.X) + ∑ j : Fin (n + 1), Polynomial.X * Polynomial.C (coord R n j) := by
          have : ∑ j : Fin (n + 1),
              (if j = 0 then (1 - Polynomial.X) + Polynomial.X * Polynomial.C (coord R n 0)
               else Polynomial.X * Polynomial.C (coord R n j)) =
              ∑ j : Fin (n + 1), ((if j = 0 then 1 - Polynomial.X else 0) +
                Polynomial.X * Polynomial.C (coord R n j)) := by
            apply Finset.sum_congr rfl; intro j _
            by_cases hj : j = 0
            · subst hj; simp
            · simp [hj]
          rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [hsplit, ← Finset.mul_sum, ← map_sum]
        have hc : ∑ j : Fin (n + 1), coord R n j = 1 := by
          change ∑ j : Fin (n + 1), Ideal.Quotient.mk (simplexIdeal R n) (MvPolynomial.X j) = 1
          rw [← map_sum, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (simplexIdeal R n)), ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [hc, map_one, mul_one]; ring
      simp only [MvPolynomial.eval₂Hom_X']
      rw [hsum, sub_self, zero_mul])

theorem main : (∀ (R : Type u) [CommRing R] (n : ℕ), simplexMap R (id : Fin (n + 1) → Fin (n + 1)) = RingHom.id (AlgSimplex R n)) ∧ (∀ (R : Type u) [CommRing R] {l m n : ℕ} (φ : Fin (l + 1) → Fin (m + 1)) (ψ : Fin (m + 1) → Fin (n + 1)), simplexMap R (ψ ∘ φ) = (simplexMap R φ).comp (simplexMap R ψ)) ∧ (∀ (R : Type u) [CommRing R] {n : ℕ} (k : Fin (n + 1)), (faceMap R k.castSucc).comp (degenMap R k) = RingHom.id (AlgSimplex R n) ∧ (faceMap R k.succ).comp (degenMap R k) = RingHom.id (AlgSimplex R n)) ∧ (∀ (R : Type u) [CommRing R], ∃ (e0 : AlgSimplex R 0 ≃+* R) (e1 : AlgSimplex R 1 ≃+* Polynomial R), e0 (coord R 0 0) = 1 ∧ e1 (coord R 1 0) = 1 - Polynomial.X ∧ e1 (coord R 1 1) = Polynomial.X ∧ (∀ x : AlgSimplex R 1, e0 (faceMap R 0 x) = (e1 x).eval 1) ∧ (∀ x : AlgSimplex R 1, e0 (faceMap R 1 x) = (e1 x).eval 0)) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ), (Polynomial.evalRingHom 0).comp (contractH R n) = (constMap R n).comp (vertex0 R n) ∧ (Polynomial.evalRingHom 1).comp (contractH R n) = RingHom.id (AlgSimplex R n) ∧ (vertex0 R n).comp (constMap R n) = RingHom.id R) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (E : CommRingCat.{u} ⥤ Type v), (∀ (S : CommRingCat.{u}), E.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : S))) = E.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : S)))) → E.map (CommRingCat.ofHom (constMap R n)) ≫ E.map (CommRingCat.ofHom (vertex0 R n)) = 𝟙 (E.obj (CommRingCat.of R)) ∧ E.map (CommRingCat.ofHom (vertex0 R n)) ≫ E.map (CommRingCat.ofHom (constMap R n)) = 𝟙 (E.obj (CommRingCat.of (AlgSimplex R n)))) := by sorry

end OMA.S_mo_360304
