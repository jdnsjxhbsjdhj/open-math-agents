import OMAStatements.S_mo_254248
open AlgebraicGeometry CategoryTheory Opposite LaurentPolynomial OMA.S_mo_254248

namespace OMA_H
variable {R : Type} [CommRing R]

lemma monomial [IsDomain R] (x : R[T;T⁻¹]) (hx : IsUnit x) :
    ∃ (r : Rˣ) (n : ℤ), x = C (r : R) * T n := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨a,p,hp⟩ := exists_T_pow x
  obtain ⟨b,q,hq⟩ := exists_T_pow y
  have he : p * q = Polynomial.X ^ (a+b) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,hp,hq,Polynomial.toLaurent_X_pow,Nat.cast_add,T_add,
      mul_mul_mul_comm, hy, one_mul]
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow (Polynomial.prime_X (R := R)) (a+b)).mp
    (show p ∣ _ from ⟨q, he.symm⟩)
  obtain ⟨u,hu⟩ := hi.symm
  obtain ⟨r,hr0,hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨hr0.unit, (i : ℤ) - a, ?_⟩
  rw [← hu, ← hr, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow] at hp
  rw [IsUnit.unit_spec, T_sub, ← mul_assoc, mul_comm (C r), hp, mul_assoc, ← T_add,
    add_neg_cancel, T_zero, mul_one]

lemma uniq [Nontrivial R] {a b : R} (ha : IsUnit a) {m n : ℤ}
    (h : C a * T m = C b * T n) : a = b ∧ m = n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T] at h
  rcases AddMonoidAlgebra.single_inj.mp h with ⟨h1,h2⟩ | ⟨h1,_⟩
  · exact ⟨h2, h1⟩
  · exact absurd h1 ha.ne_zero

lemma algC (φ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]) (a : R) : φ (C a) = C a := by
  rw [C_eq_algebraMap, φ.commutes]

lemma powForm (φ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]) (u : Rˣ) (e : ℤ)
    (h1 : φ (T 1) = C (u : R) * T e) :
    ∀ n : ℤ, φ (T n) = C ((u ^ n : Rˣ) : R) * T (e * n) := by
  have hn : φ (T (-1)) = C ((u⁻¹ : Rˣ) : R) * T (-e) := by
    have a1 : φ (T (-1)) * φ (T 1) = 1 := by
      rw [← map_mul, ← T_add]; norm_num [T_zero]
    have a2 : (C ((u⁻¹ : Rˣ) : R) * T (-e)) * φ (T 1) = 1 := by
      rw [h1, mul_mul_mul_comm, ← map_mul, ← T_add, Units.inv_mul, map_one, neg_add_cancel,
        T_zero, mul_one]
    have a3 : φ (T 1) * φ (T (-1)) = 1 := by rw [mul_comm, a1]
    calc φ (T (-1)) = (C ((u⁻¹ : Rˣ) : R) * T (-e)) * (φ (T 1) * φ (T (-1))) := by
          rw [← mul_assoc, a2, one_mul]
      _ = _ := by rw [a3, mul_one]
  intro n
  induction n using Int.induction_on with
  | zero => simp [T_zero]
  | succ n ih =>
    rw [T_add, map_mul, ih, h1, zpow_add_one, Units.val_mul, map_mul, mul_add, mul_one, T_add]
    ring
  | pred n ih =>
    rw [sub_eq_add_neg, T_add, map_mul, ih, hn, zpow_add, zpow_neg_one, Units.val_mul, map_mul,
      mul_add, mul_neg_one, T_add]
    ring

lemma form [IsDomain R] (φ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]) :
    ∃ (u : Rˣ) (e : ℤ), (e = 1 ∨ e = -1) ∧
      ∀ n : ℤ, φ (T n) = C ((u ^ n : Rˣ) : R) * T (e * n) := by
  have hT : IsUnit (T 1 : R[T;T⁻¹]) :=
    isUnit_iff_exists_inv.mpr ⟨T (-1), by rw [← T_add]; norm_num [T_zero]⟩
  obtain ⟨u, e, he⟩ := monomial _ (hT.map φ)
  obtain ⟨v, f, hf⟩ := monomial _ (hT.map φ.symm)
  have hφ := powForm φ u e he
  have h := φ.apply_symm_apply (T 1)
  rw [hf, map_mul, algC, hφ, ← mul_assoc, ← map_mul] at h
  have := (uniq (by simp) (h.trans (by rw [map_one, one_mul]))).2
  exact ⟨u, e, Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨f, this⟩), hφ⟩

lemma restrictCT {Y : Scheme.{0}} {V W : Y.Opens} (h : V ≤ W) (a : sections W) (n : ℤ) :
    restrictLaurent h (C a * T n) = C (restrict h a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

lemma restrictT {Y : Scheme.{0}} {V W : Y.Opens} (h : V ≤ W) (n : ℤ) :
    restrictLaurent h (T n : LaurentPolynomial (sections W)) = T n := by
  simpa using restrictCT h 1 n

end OMA_H

open OMA_H in
theorem OMA.solution : type_of% @OMA.S_mo_254248.main := by
  intro Y _ _ _ y _ I A X
  have dom : ∀ W : Y.Opens, Nonempty W → IsDomain (sections W) := fun W hW => by
    haveI := hW; exact inferInstance
  have ne2 : ∀ W V : Y.Opens, Nonempty W → Nonempty V → Nonempty (W ⊓ V : Y.Opens) := by
    intro W V ⟨w⟩ ⟨v⟩
    obtain ⟨x, hx⟩ := nonempty_preirreducible_inter W.isOpen V.isOpen ⟨w.1, w.2⟩ ⟨v.1, v.2⟩
    exact ⟨⟨x, hx⟩⟩
  have ne : ∀ i j, Nonempty (A.U i ⊓ A.U j : Y.Opens) := fun i j =>
    ne2 _ _ (A.nonempty i) (A.nonempty j)
  have ne3 : ∀ i j k, Nonempty (A.U i ⊓ A.U j ⊓ A.U k : Y.Opens) := fun i j k =>
    ne2 _ _ (ne i j) (A.nonempty k)
  have key : ∀ i j (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j) (hW : Nonempty W),
      ∃ (u : (sections W)ˣ) (e : ℤ),
      (e = 1 ∨ e = -1) ∧ ∀ n : ℤ, X.transition i j W hi hj (T n) =
        C ((u ^ n : (sections W)ˣ) : sections W) * T (e * n) := by
    intro i j W hi hj hW
    haveI := dom W hW
    exact form _
  choose U E hE hUE using key
  let e : I → I → ℤ := fun i j => E i j _ inf_le_left inf_le_right (ne i j)
  have hEe : ∀ i j (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j) (hW : Nonempty W),
      E i j W hi hj hW = e i j := by
    intro i j W hi hj hW
    haveI := dom W hW
    have hle : W ≤ A.U i ⊓ A.U j := le_inf hi hj
    have h1 := X.natural i j hle inf_le_left inf_le_right (T 1)
    rw [restrictT, hUE i j W _ _ hW 1, hUE i j _ _ _ (ne i j) 1, restrictCT] at h1
    have := (uniq ((Units.isUnit _).map (restrict hle)) h1).2
    simpa [e] using this.symm
  have he : ∀ i j, e i j = 1 ∨ e i j = -1 := fun i j => hE _ _ _ _ _ _
  have hc : ∀ i j k, e i j * e j k = e i k := by
    intro i j k
    have hW := ne3 i j k
    haveI := dom _ hW
    have hi : A.U i ⊓ A.U j ⊓ A.U k ≤ A.U i := inf_le_left.trans inf_le_left
    have hj : A.U i ⊓ A.U j ⊓ A.U k ≤ A.U j := inf_le_left.trans inf_le_right
    have hk : A.U i ⊓ A.U j ⊓ A.U k ≤ A.U k := inf_le_right
    have h := X.cocycle i j k _ hi hj hk (T 1)
    rw [hUE j k _ hj hk hW 1, map_mul, algC, hUE i j _ hi hj hW, hUE i k _ hi hk hW 1,
      ← mul_assoc, ← map_mul] at h
    have := (uniq ((Units.isUnit _).mul (Units.isUnit _)) h).2
    rw [hEe, hEe, hEe] at this
    linarith
  by_cases hI : Nonempty I
  swap
  · exact ⟨⟨fun i => (hI ⟨i⟩).elim, fun i => (hI ⟨i⟩).elim, fun i => (hI ⟨i⟩).elim⟩,
      fun _ => 1, fun _ => Or.inl rfl, fun i => (hI ⟨i⟩).elim⟩
  obtain ⟨i0⟩ := hI
  have hs : ∀ i j, e i j = e i0 i * e i0 j := by
    intro i j
    have := hc i0 i j
    rcases he i0 i with h | h <;> rw [h] at this ⊢ <;> linarith
  have K : ∀ i j (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j) (hW : Nonempty W),
      X.transition i j W hi hj (T (e i0 j)) =
      C ((U i j W hi hj hW ^ e i0 j : (sections W)ˣ) : sections W) * T (e i0 i) := by
    intro i j W hi hj hW
    have h2 : E i j W hi hj hW * e i0 j = e i0 i := by
      rw [hEe, hs i j]
      rcases he i0 j with h | h <;> rw [h] <;> ring
    rw [hUE i j W hi hj hW, h2]
  refine ⟨⟨fun i j W hi hj hW => U i j W hi hj hW ^ e i0 j, ?_, ?_⟩,
    fun i => e i0 i, fun i => he i0 i, fun i j W hi hj hW => K i j W hi hj hW⟩
  · intro i j k W hi hj hk hW
    haveI := dom W hW
    have h := X.cocycle i j k W hi hj hk (T (e i0 k))
    rw [K j k W hj hk hW, map_mul, algC, K i j W hi hj hW,
      K i k W hi hk hW, ← mul_assoc, ← map_mul] at h
    apply Units.ext
    have := (uniq ((Units.isUnit _).mul (Units.isUnit _)) h).1
    rw [Units.val_mul, mul_comm]
    exact this
  · intro i j V W h hi hj hV hW
    haveI := dom V hV
    have h1 := X.natural i j h hi hj (T (e i0 j))
    rw [restrictT, K i j W hi hj hW, K i j V _ _ hV, restrictCT] at h1
    apply Units.ext
    exact (uniq ((Units.isUnit _).map (restrict h)) h1).1
