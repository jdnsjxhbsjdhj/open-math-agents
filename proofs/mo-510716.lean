import OMAStatements.S_mo_510716
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_510716 TensorProduct Finset
open scoped ContDiff

lemma parity_ι {n : ℕ} (u : Fin n → ℝ) :
    parity n (ExteriorAlgebra.ι ℝ u) = - ExteriorAlgebra.ι ℝ u := by
  simp [parity]

lemma parity_parity {n : ℕ} (a : Grassmann n) : parity n (parity n a) = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp [parity_ι]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

lemma mul_ι {n : ℕ} (u : Fin n → ℝ) (x : Grassmann n) :
    x * ExteriorAlgebra.ι ℝ u = ExteriorAlgebra.ι ℝ u * parity n x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι x =>
    rw [parity_ι, mul_neg]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x u)
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, map_mul, mul_assoc]
  | add a b ha hb => rw [add_mul, ha, hb, map_add, mul_add]

lemma comm_aux {n : ℕ} (a : Grassmann n) : ∀ x : Grassmann n,
    x * (a + parity n a) = (a + parity n a) * x ∧
    x * (a - parity n a) = (a - parity n a) * parity n x := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    intro x
    simp only [AlgHom.commutes, sub_self, mul_zero, zero_mul, and_true, ← map_add]
    exact (Algebra.commutes _ _).symm
  | ι u =>
    intro x
    simp only [parity_ι, add_neg_cancel, mul_zero, zero_mul, true_and, sub_neg_eq_add, mul_add,
      add_mul, mul_ι]
  | add a b ha hb =>
    intro x
    have h1 : a + b + parity n (a + b) = (a + parity n a) + (b + parity n b) := by
      rw [map_add]; abel
    have h2 : a + b - parity n (a + b) = (a - parity n a) + (b - parity n b) := by
      rw [map_add]; abel
    rw [h1, h2]
    constructor
    · rw [mul_add x (a + parity n a) (b + parity n b), (ha x).1, (hb x).1, ← add_mul]
    · rw [mul_add x (a - parity n a) (b - parity n b), (ha x).2, (hb x).2, ← add_mul]
  | mul a b ha hb =>
    intro x
    have h1 : a * b + parity n (a * b) = (2:ℝ)⁻¹ • ((a + parity n a) * (b + parity n b)
        + (a - parity n a) * (b - parity n b)) := by
      rw [eq_inv_smul_iff₀ two_ne_zero, two_smul, map_mul]; noncomm_ring
    have h2 : a * b - parity n (a * b) = (2:ℝ)⁻¹ • ((a + parity n a) * (b - parity n b)
        + (a - parity n a) * (b + parity n b)) := by
      rw [eq_inv_smul_iff₀ two_ne_zero, two_smul, map_mul]; noncomm_ring
    rw [h1, h2]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add x, add_mul _ _ x, add_mul _ _ (parity n x)]
    constructor
    · congr 2
      · rw [← mul_assoc, (ha x).1, mul_assoc, (hb x).1, mul_assoc]
      · rw [← mul_assoc, (ha x).2, mul_assoc, (hb _).2, parity_parity, mul_assoc]
    · congr 2
      · rw [← mul_assoc, (ha x).1, mul_assoc, (hb x).2, mul_assoc]
      · rw [← mul_assoc, (ha x).2, mul_assoc, (hb _).1, mul_assoc]

lemma odd_sq {n : ℕ} (a : Grassmann n) (ha : IsOdd a) : a * a = 0 := by
  have h := (comm_aux a a).2
  unfold IsOdd at ha
  rw [ha] at h
  have h2 : (4:ℝ) • (a * a) = 0 := by
    have : (4:ℝ) • (a * a) = a * (a - -a) - (a - -a) * -a := by
      have : (4:ℝ) = 1 + 1 + 1 + 1 := by norm_num
      rw [this]; simp only [add_smul, one_smul]; noncomm_ring
    rw [this, h, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

/-- top coefficient -/
noncomputable def top (k : ℕ) : Grassmann k →ₗ[ℝ] ℝ :=
  ExteriorAlgebra.liftAlternating
    (Pi.single (M := fun j => (Fin k → ℝ) [⋀^Fin j]→ₗ[ℝ] ℝ) k Matrix.detRowAlternating)

lemma top_same (k : ℕ) (u : Fin k → Fin k → ℝ) :
    top k (ExteriorAlgebra.ιMulti ℝ k u) = Matrix.det (Matrix.of u) := by
  rw [top, ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_same]; rfl

lemma top_ne (k m : ℕ) (h : m ≠ k) (u : Fin m → Fin k → ℝ) :
    top k (ExteriorAlgebra.ιMulti ℝ m u) = 0 := by
  rw [top, ExteriorAlgebra.liftAlternating_apply_ιMulti, Pi.single_eq_of_ne h]; rfl

noncomputable def mapg {k N : ℕ} (g : Fin k → Fin N → ℝ) : Grassmann N →ₐ[ℝ] Grassmann k :=
  ExteriorAlgebra.map (Matrix.mulVecLin (Matrix.of g))

lemma mapg_ιMulti {k N m : ℕ} (g : Fin k → Fin N → ℝ) (u : Fin m → Fin N → ℝ) :
    mapg g (ExteriorAlgebra.ιMulti ℝ m u) =
      ExteriorAlgebra.ιMulti ℝ m (fun a b => g b ⬝ᵥ u a) := by
  rw [mapg, ExteriorAlgebra.map_apply_ιMulti]; rfl

lemma dp {m N k : ℕ} (u : Fin m → Fin N → ℝ) (g : Fin k → Fin N → ℝ) (a : Fin m) (b : Fin k) :
    (Matrix.of u).mulVec (g b) a = g b ⬝ᵥ u a := dotProduct_comm _ _

lemma exists_alt (k N : ℕ) (z : Grassmann N) :
    ∃ A : (Fin N → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ, ∀ g, A g = top k (mapg g z) := by
  have hz : z ∈ Submodule.span ℝ
      (Set.range fun x : Σ n, (Fin n → (Fin N → ℝ)) => ExteriorAlgebra.ιMulti ℝ x.1 x.2) := by
    rw [ExteriorAlgebra.ιMulti_span]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, u⟩, rfl⟩ := hx
    dsimp only
    by_cases h : m = k
    · subst h
      refine ⟨Matrix.detRowAlternating.compLinearMap (Matrix.mulVecLin (Matrix.of u)), fun g => ?_⟩
      rw [mapg_ιMulti, top_same, ← Matrix.det_transpose]
      change Matrix.det _ = _
      congr 1
      ext a b
      exact dp u g b a
    · exact ⟨0, fun g => by rw [mapg_ιMulti, top_ne _ _ h]; rfl⟩
  | zero => exact ⟨0, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hy
    exact ⟨A + B, fun g => by simp [hA, hB]⟩
  | smul c x _ hx =>
    obtain ⟨A, hA⟩ := hx
    exact ⟨c • A, fun g => by simp [hA]⟩

lemma multi_expand {ι W V : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W] [AddCommGroup V]
    [Module ℝ V] {k : ℕ} (f : MultilinearMap ℝ (fun _ : Fin k => V) W) (c : Fin k → ι → ℝ)
    (v : ι → V) :
    f (fun b => ∑ j, c b j • v j) = ∑ i : Fin k → ι, (∏ b, c b (i b)) • f (v ∘ i) := by
  classical
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun i _ => f.map_smul_univ (fun b => c b (i b)) (fun b => v (i b))

noncomputable def gen (n : ℕ) (i : Fin n) : Grassmann n := ExteriorAlgebra.ι ℝ (Pi.single i 1)

lemma prod_gen {k N : ℕ} (i : Fin k → Fin N) : (List.ofFn (gen N ∘ i)).prod =
    ExteriorAlgebra.ιMulti ℝ k ((fun j => (Pi.single j 1 : Fin N → ℝ)) ∘ i) := by
  rw [ExteriorAlgebra.ιMulti_apply]; rfl

lemma expand_alt {W : Type*} [AddCommGroup W] [Module ℝ W] {m N : ℕ}
    (f : (Fin N → ℝ) [⋀^Fin m]→ₗ[ℝ] W) (u : Fin m → Fin N → ℝ) :
    ((m.factorial : ℝ)⁻¹) • ∑ i : Fin m → Fin N,
      Matrix.det (Matrix.of fun a b => u a (i b)) •
        f ((fun j => (Pi.single j 1 : Fin N → ℝ)) ∘ i) = f u := by
  rw [inv_smul_eq_iff₀ (by positivity)]
  simp only [Matrix.det_apply', Finset.sum_smul]
  rw [Finset.sum_comm]
  have h : ∀ σ : Equiv.Perm (Fin m), ∑ i : Fin m → Fin N,
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ b, Matrix.of (fun a b => u a (i b)) (σ b) b) •
        f ((fun j => (Pi.single j 1 : Fin N → ℝ)) ∘ i) = f u := by
    intro σ
    simp only [mul_smul, ← Finset.smul_sum, Matrix.of_apply]
    have h1 := multi_expand f.toMultilinearMap
      (fun b => u (σ b)) (fun j => (Pi.single j 1 : Fin N → ℝ))
    have h2 : (fun b => ∑ j, u (σ b) j • (Pi.single j 1 : Fin N → ℝ)) = u ∘ σ := by
      ext b j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h2] at h1
    have h3 := f.map_perm u σ
    rw [show (∑ i : Fin m → Fin N, (∏ b, u (σ b) (i b)) •
        f ((fun j => (Pi.single j 1 : Fin N → ℝ)) ∘ i)) =
        Equiv.Perm.sign σ • f u from h1.symm.trans h3]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun σ _ => h σ]
  simp [Fintype.card_perm, Nat.cast_smul_eq_nsmul]

lemma expand_ιMulti {m N : ℕ} (u : Fin m → Fin N → ℝ) :
    ((m.factorial : ℝ)⁻¹) • ∑ i : Fin m → Fin N,
      Matrix.det (Matrix.of fun a b => u a (i b)) • (List.ofFn (gen N ∘ i)).prod =
    ExteriorAlgebra.ιMulti ℝ m u := by
  simp only [prod_gen]
  exact expand_alt _ u

lemma alt_zero {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {k N : ℕ} (w : V [⋀^Fin k]→ₗ[ℝ] W)
    (h : N < k) (v : Fin N → V) (i : Fin k → Fin N) : w (v ∘ i) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, i a = i b ∧ a ≠ b := by
    by_contra hc
    push Not at hc
    have := Fintype.card_le_of_injective i (fun a b hab => hc a b hab)
    simp at this; omega
  exact AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hab]) hne

lemma prod_gen_zero {k N : ℕ} (h : N < k) (i : Fin k → Fin N) :
    (List.ofFn (gen N ∘ i)).prod = 0 := by
  rw [prod_gen]
  exact alt_zero _ h _ i

lemma expansion {N : ℕ} (z : Grassmann N) :
    z = ∑ k ∈ range (N + 1), ((k.factorial : ℝ)⁻¹) • ∑ i : Fin k → Fin N,
      top k (mapg (fun b => Pi.single (i b) 1) z) • (List.ofFn (gen N ∘ i)).prod := by
  have H : (LinearMap.id : Grassmann N →ₗ[ℝ] Grassmann N) =
      ∑ k ∈ range (N + 1), ((k.factorial : ℝ)⁻¹) • ∑ i : Fin k → Fin N,
      ((top k).comp (mapg (fun b => Pi.single (i b) 1)).toLinearMap).smulRight
        (List.ofFn (gen N ∘ i)).prod := by
    apply ExteriorAlgebra.lhom_ext
    intro m
    ext u
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, mapg_ιMulti]
    by_cases hm : m ∈ range (N + 1)
    · rw [Finset.sum_eq_single_of_mem m hm]
      · rw [← expand_ιMulti u]
        simp only [top_same, single_dotProduct, one_mul]
      · intro k _ hk
        simp only [top_ne _ _ hk.symm, zero_smul, Finset.sum_const_zero, smul_zero]
    · rw [Finset.sum_eq_zero]
      · rw [← expand_ιMulti u]
        simp only [prod_gen_zero (show N < m by simp at hm; omega), smul_zero,
          Finset.sum_const_zero]
      · intro k hk
        simp only [top_ne _ _ (show m ≠ k by rintro rfl; exact hm hk), zero_smul,
          Finset.sum_const_zero, smul_zero]
  have := LinearMap.congr_fun H z
  simpa using this

lemma fin_grass (n : ℕ) : Module.Finite ℝ (Grassmann n) := by
  let f : (Σ k : Fin (n + 1), (Fin k → Fin n)) → Grassmann n :=
    fun p => (List.ofFn (gen n ∘ p.2)).prod
  refine ⟨Submodule.fg_def.2 ⟨Set.range f, Set.finite_range f, ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  rw [expansion z]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨k, by simpa using hk⟩, i⟩, rfl⟩))

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]

lemma exists_T {A : Type} [Ring A] [Algebra ℝ A] [Module.Finite ℝ A]
    (k : ℕ) (w : V [⋀^Fin k]→ₗ[ℝ] ℝ) :
    ∃ T : V ⊗[ℝ] A → A, ∀ (N : ℕ) (v : Fin N → V) (a : Fin N → A),
      T (∑ i, v i ⊗ₜ[ℝ] a i) = ∑ i : Fin k → Fin N, w (v ∘ i) • (List.ofFn (a ∘ i)).prod := by
  let b := Module.finBasis ℝ A
  let c := fun j => (TensorProduct.rid ℝ V).toLinearMap ∘ₗ (b.coord j).lTensor V
  refine ⟨fun x => ∑ I : Fin k → Fin (Module.finrank ℝ A),
    w (fun l => c (I l) x) • (List.ofFn (b ∘ I)).prod, fun N v a => ?_⟩
  have hc : ∀ j, c j (∑ i, v i ⊗ₜ[ℝ] a i) = ∑ i, b.coord j (a i) • v i := by
    intro j; simp [c]
  have h1 : ∀ I : Fin k → Fin (Module.finrank ℝ A),
      w (fun l => c (I l) (∑ i, v i ⊗ₜ[ℝ] a i)) =
      ∑ i : Fin k → Fin N, (∏ l, b.coord (I l) (a (i l))) • w (v ∘ i) := by
    intro I
    simp only [hc]
    exact multi_expand w.toMultilinearMap (fun l i => b.coord (I l) (a i)) v
  simp only [h1, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := multi_expand (MultilinearMap.mkPiAlgebraFin ℝ k A)
    (fun l j => b.coord j (a (i l))) b
  have h3 : (fun l => ∑ j, b.coord j (a (i l)) • b j) = a ∘ i := by
    funext l; exact b.sum_repr _
  rw [h3] at h2
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h2
  rw [h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, smul_eq_mul, mul_comm]

lemma taylor_congr (w : Forms V) {n N N' : ℕ}
    (v : Fin N → V) (a : Fin N → Grassmann n) (v' : Fin N' → V) (a' : Fin N' → Grassmann n)
    (h : ∑ i, v i ⊗ₜ[ℝ] a i = ∑ i, v' i ⊗ₜ[ℝ] a' i) : taylor w v a = taylor w v' a' := by
  have := fin_grass n
  choose T hT using fun k => exists_T (A := Grassmann n) k (w k)
  have key : ∀ (M N : ℕ) (_ : N ≤ M) (v : Fin N → V) (a : Fin N → Grassmann n),
      taylor w v a = ∑ k ∈ range (M + 1), ((k.factorial : ℝ)⁻¹) • T k (∑ i, v i ⊗ₜ[ℝ] a i) := by
    intro M N hNM v a
    simp only [hT]
    rw [taylor]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [alt_zero _ (by simp at hk; omega), zero_smul]
  rw [key (max N N') N (le_max_left _ _), key (max N N') N' (le_max_right _ _), h]

lemma map_taylor (w : Forms V) {n m N : ℕ}
    (φ : Grassmann n →ₐ[ℝ] Grassmann m) (v : Fin N → V) (a : Fin N → Grassmann n) :
    φ (taylor w v a) = taylor w v (φ ∘ a) := by
  simp only [taylor, map_sum, map_smul, map_list_prod, List.map_ofFn]
  rfl

lemma exists_rep {n : ℕ} (x : OddPoint V n) :
    ∃ (N : ℕ) (v : Fin N → V) (a : Fin N → Grassmann n), (∀ i, IsOdd (a i)) ∧
      x.1 = ∑ i, v i ⊗ₜ[ℝ] a i := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset x.1
  let e := S.equivFin
  have hS' : x.1 = ∑ i, (e.symm i).1.1 ⊗ₜ[ℝ] (e.symm i).1.2 := by
    rw [hS, Equiv.sum_comp e.symm (fun p : S => p.1.1 ⊗ₜ[ℝ] p.1.2)]
    exact (Finset.sum_coe_sort S (fun p => p.1 ⊗ₜ[ℝ] p.2)).symm
  refine ⟨S.card, fun i => (e.symm i).1.1,
    fun i => (2:ℝ)⁻¹ • ((e.symm i).1.2 - parity n (e.symm i).1.2), fun i => ?_, ?_⟩
  · unfold IsOdd
    rw [map_smul, map_sub, parity_parity, ← smul_neg, neg_sub]
  · have h2 : x.1 = (2:ℝ)⁻¹ • (x.1 - (parity n).toLinearMap.lTensor V x.1) := by
      rw [x.2, eq_inv_smul_iff₀ two_ne_zero, two_smul, sub_neg_eq_add]
    rw [h2]
    conv_lhs => rw [hS']
    simp only [map_sum, LinearMap.lTensor_tmul, ← Finset.sum_sub_distrib, Finset.smul_sum,
      TensorProduct.tmul_smul, TensorProduct.tmul_sub, AlgHom.toLinearMap_apply]

lemma gen_odd (n : ℕ) (i : Fin n) : IsOdd (gen n i) := parity_ι _

noncomputable def genpt {N : ℕ} (v : Fin N → V) : OddPoint V N :=
  ⟨∑ i, v i ⊗ₜ[ℝ] gen N i, by
    simp [gen, parity_ι, TensorProduct.tmul_neg]⟩

lemma mapg_parity {k N : ℕ} (g : Fin k → Fin N → ℝ) (a : Grassmann N) :
    mapg g (parity N a) = parity k (mapg g a) := by
  have : (mapg g).comp (parity N) = (parity k).comp (mapg g) := by
    apply ExteriorAlgebra.hom_ext
    ext u
    simp [mapg, parity_ι]
  exact DFunLike.congr_fun this a

lemma genpt_map {k N : ℕ} (v : Fin N → V) (g : Fin k → Fin N → ℝ) :
    (genpt fun b => ∑ j, g b j • v j).1 = (mapg g).toLinearMap.lTensor V (genpt v).1 := by
  have h : ∀ j, mapg g (gen N j) = ∑ b, g b j • gen k b := by
    intro j
    rw [mapg, gen, ExteriorAlgebra.map_apply_ι]
    simp only [gen, ← map_smul, ← map_sum]
    congr 1
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [genpt, map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, h,
    TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
  exact Finset.sum_comm

lemma natural_gen (F : Superfunction V) {k N : ℕ} (v : Fin N → V) (g : Fin k → Fin N → ℝ) :
    F.toFun k (genpt fun b => ∑ j, g b j • v j) = mapg g (F.toFun N (genpt v)) :=
  F.natural (mapg g) (mapg_parity g) _ _ (genpt_map v g)

lemma lift_exists {n N : ℕ} (a : Fin N → Grassmann n) (ha : ∀ i, IsOdd (a i)) :
    ∃ φ : Grassmann N →ₐ[ℝ] Grassmann n, (∀ b, φ (parity N b) = parity n (φ b)) ∧
      ∀ i, φ (gen N i) = a i := by
  have hodd : ∀ u, IsOdd (Fintype.linearCombination ℝ a u) := by
    intro u
    unfold IsOdd at *
    simp [Fintype.linearCombination_apply, ha]
  let φ := ExteriorAlgebra.lift ℝ ⟨Fintype.linearCombination ℝ a, fun u => odd_sq _ (hodd u)⟩
  have hφ : ∀ u, φ (ExteriorAlgebra.ι ℝ u) = Fintype.linearCombination ℝ a u :=
    fun u => ExteriorAlgebra.lift_ι_apply _ _ _ _
  refine ⟨φ, fun b => ?_, fun i => ?_⟩
  · have : φ.comp (parity N) = (parity n).comp φ := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro u
      have := hodd u
      unfold IsOdd at this
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, parity_ι,
        map_neg, hφ, this]
    exact DFunLike.congr_fun this b
  · rw [gen, hφ, Fintype.linearCombination_apply_single, one_smul]

lemma update_aux {N k : ℕ} [DecidableEq (Fin k)]
    (v : Fin N → V) (g : Fin k → Fin N → ℝ) (m : Fin k → V)
    (hg : ∀ b, ∑ j, g b j • v j = m b) (i : Fin k) (c : Fin N → ℝ) :
    (fun b => ∑ j, Function.update g i c b j • v j) = Function.update m i (∑ j, c j • v j) := by
  funext b
  by_cases h : b = i
  · subst h; simp
  · simp [h, hg]

/-- the alternating form -/
noncomputable def wform (k : ℕ) (W : (Fin k → V) → ℝ)
    (H : ∀ (N : ℕ) (v : Fin N → V), ∃ A : (Fin N → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ,
      ∀ g : Fin k → Fin N → ℝ, W (fun b => ∑ j, g b j • v j) = A g) : V [⋀^Fin k]→ₗ[ℝ] ℝ where
  toFun := W
  map_update_add' {inst} m i x y := by
    obtain ⟨A, hA⟩ := H (k + 2) (Fin.cons x (Fin.cons y m))
    let g : Fin k → Fin (k + 2) → ℝ := fun b => Pi.single b.succ.succ 1
    have hg : ∀ b, ∑ j, g b j • (Fin.cons x (Fin.cons y m) : Fin (k + 2) → V) j = m b := by
      intro b; simp [g, Pi.single_apply, ite_smul]
    have h1 := update_aux _ g m hg i (Pi.single 0 1)
    have h2 := update_aux _ g m hg i (Pi.single 1 1)
    have h3 := update_aux _ g m hg i (Pi.single 0 1 + Pi.single 1 1)
    have e0 : ∑ j, (Pi.single 0 1 : Fin (k + 2) → ℝ) j •
        (Fin.cons x (Fin.cons y m) : Fin (k + 2) → V) j = x := by
      simp [Pi.single_apply, ite_smul]
    have e1 : ∑ j, (Pi.single 1 1 : Fin (k + 2) → ℝ) j •
        (Fin.cons x (Fin.cons y m) : Fin (k + 2) → V) j = y := by
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rfl
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, e0, e1] at h1 h2 h3
    rw [← h1, ← h2, ← h3, hA, hA, hA, A.map_update_add]
  map_update_smul' {inst} m i c x := by
    obtain ⟨A, hA⟩ := H (k + 1) (Fin.cons x m)
    let g : Fin k → Fin (k + 1) → ℝ := fun b => Pi.single b.succ 1
    have hg : ∀ b, ∑ j, g b j • (Fin.cons x m : Fin (k + 1) → V) j = m b := by
      intro b; simp [g, Pi.single_apply, ite_smul]
    have h1 := update_aux _ g m hg i (Pi.single 0 1)
    have h3 := update_aux _ g m hg i (c • Pi.single 0 1)
    have e0 : ∑ j, (Pi.single 0 1 : Fin (k + 1) → ℝ) j •
        (Fin.cons x m : Fin (k + 1) → V) j = x := by
      simp [Pi.single_apply, ite_smul]
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, e0] at h1 h3
    rw [← h1, ← h3, hA, hA, A.map_update_smul]
  map_eq_zero_of_eq' m i j h hij := by
    obtain ⟨A, hA⟩ := H k m
    have h1 := update_aux m (fun b => Pi.single b 1) m
      (by intro b; simp [Pi.single_apply, ite_smul]) j (Pi.single i 1)
    have h2 : Function.update m j (∑ l, (Pi.single i 1 : Fin k → ℝ) l • m l) = m := by
      simp [Pi.single_apply, ite_smul, h]
    rw [h2] at h1
    rw [← h1, hA]
    exact A.map_eq_zero_of_eq _ (by simp [hij]) hij

lemma exists_coeff (F : Superfunction V) : ∃ w : Forms V, HasCoefficients F w := by
  have H : ∀ k (N : ℕ) (v : Fin N → V), ∃ A : (Fin N → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ,
      ∀ g : Fin k → Fin N → ℝ,
        top k (F.toFun k (genpt (fun b => ∑ j, g b j • v j))) = A g := by
    intro k N v
    obtain ⟨A, hA⟩ := exists_alt k N (F.toFun N (genpt v))
    exact ⟨A, fun g => by rw [natural_gen, hA]⟩
  refine ⟨fun k => wform k (fun v => top k (F.toFun k (genpt v))) (H k), ?_⟩
  intro n N v a ha x hx
  obtain ⟨φ, hφ, hφg⟩ := lift_exists a ha
  have h1 : F.toFun n x = φ (F.toFun N (genpt v)) := by
    apply F.natural φ hφ
    rw [hx]
    simp [genpt, hφg]
  have h2 : F.toFun N (genpt v) =
      taylor (fun k => wform k (fun v => top k (F.toFun k (genpt v))) (H k)) v (gen N) := by
    conv_lhs => rw [expansion (F.toFun N (genpt v))]
    rw [taylor]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← natural_gen]
    change _ = top k (F.toFun k (genpt (v ∘ i)))
    congr 3
    funext b
    simp [Pi.single_apply, ite_smul]
  rw [h1, h2, map_taylor]
  congr 1
  funext i
  exact hφg i

lemma top_taylor (w : Forms V) (k : ℕ) (v : Fin k → V) : top k (taylor w v (gen k)) = w k v := by
  rw [taylor, map_sum, Finset.sum_eq_single_of_mem k (by simp)]
  · have h := expand_alt ((w k).compLinearMap (Fintype.linearCombination ℝ v))
      (fun a => (Pi.single a 1 : Fin k → ℝ))
    have h4 : ∀ i : Fin k → Fin k, (w k).compLinearMap (Fintype.linearCombination ℝ v)
        ((fun j => (Pi.single j 1 : Fin k → ℝ)) ∘ i) = w k (v ∘ i) := by
      intro i
      rw [AlternatingMap.compLinearMap_apply]
      congr 1
      funext b
      simp [Fintype.linearCombination_apply_single]
    have h5 := h4 id
    simp only [Function.comp_id] at h5
    rw [h5] at h
    rw [← h, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h4, map_smul, prod_gen, top_same, smul_eq_mul, smul_eq_mul, mul_comm,
      ← Matrix.det_transpose]
    congr 2
    ext a b
    simp [Pi.single_apply, eq_comm]
  · intro j _ hj
    simp only [map_smul, map_sum, prod_gen, top_ne _ _ hj, smul_zero, Finset.sum_const_zero]

lemma coeff_eq (F : Superfunction V) (w : Forms V) (h : HasCoefficients F w) (k : ℕ)
    (v : Fin k → V) : w k v = top k (F.toFun k (genpt v)) := by
  rw [h k k v (gen k) (gen_odd k) (genpt v) rfl, top_taylor]

lemma exists_fun (w : Forms V) : ∃ F : Superfunction V, HasCoefficients F w := by
  choose N v a ha hx using fun (n : ℕ) (x : OddPoint V n) => exists_rep x
  refine ⟨⟨fun n x => taylor w (v n x) (a n x), ?_⟩, ?_⟩
  · intro n m φ _ x y hy
    rw [map_taylor]
    apply taylor_congr
    rw [← hx m y, hy]
    conv_lhs => rw [hx n x]
    simp
  · intro n M v' a' _ x hx'
    apply taylor_congr
    rw [← hx n x, hx']

lemma fun_unique (w : Forms V) (F G : Superfunction V) (hF : HasCoefficients F w)
    (hG : HasCoefficients G w) : F = G := by
  have : F.toFun = G.toFun := by
    funext n x
    obtain ⟨N, v, a, ha, hx⟩ := exists_rep x
    rw [hF n N v a ha x hx, hG n N v a ha x hx]
  cases F; cases G; cases this; rfl

lemma part2 [TopologicalSpace V] (F : Superfunction V) (w : Forms V) (h : HasCoefficients F w) :
    ContinuousInVectors F ↔ ∀ k, Continuous (w k) := by
  constructor
  · intro hc k
    have := hc k k (gen k) (gen_odd k) (top k) (fun v => genpt v) (fun v => rfl)
    simp only [← coeff_eq F w h] at this
    exact this
  · intro hw n N a ha l x hx
    have e : ∀ v, l (F.toFun n (x v)) = ∑ k ∈ range (N + 1), ((k.factorial : ℝ)⁻¹) •
        ∑ i : Fin k → Fin N, w k (v ∘ i) • l (List.ofFn (a ∘ i)).prod := by
      intro v
      rw [h n N v a ha (x v) (hx v), taylor]
      simp only [map_sum, map_smul]
    simp only [e, smul_eq_mul]
    refine continuous_finsetSum _ fun k _ => continuous_const.mul
      (continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const)
    exact (hw k).comp (continuous_pi fun b => continuous_apply (i b))

end

lemma loop_deriv (f : Loops) : (deriv f.1) ∈ Loops := by
  obtain ⟨f, hf, hp⟩ := f
  refine ⟨(contDiff_infty_iff_deriv.1 hf).2, fun t => ?_⟩
  have : (fun s => f (s + 1)) = f := funext hp
  change deriv f (t + 1) = deriv f t
  rw [← deriv_comp_add_const, this]

lemma loop_cont (f : Loops) : Continuous f.1 := f.2.1.continuous

lemma loop_diff (f : Loops) : Differentiable ℝ f.1 := f.2.1.differentiable (by simp)

noncomputable def B (f g : Loops) : ℝ := ∫ t in (0 : ℝ)..1, f.1 t * deriv g.1 t

lemma B_int (f g : Loops) : IntervalIntegrable (fun t => f.1 t * deriv g.1 t)
    MeasureTheory.volume 0 1 :=
  ((loop_cont f).mul (loop_cont ⟨_, loop_deriv g⟩)).intervalIntegrable _ _

lemma B_add_left (f f' g : Loops) : B (f + f') g = B f g + B f' g := by
  rw [B, B, B, ← intervalIntegral.integral_add (B_int f g) (B_int f' g)]
  congr 1; ext t
  change (f.1 t + f'.1 t) * _ = _
  ring

lemma B_smul_left (c : ℝ) (f g : Loops) : B (c • f) g = c * B f g := by
  rw [B, B, ← intervalIntegral.integral_const_mul]
  congr 1; ext t
  change (c * f.1 t) * _ = _
  ring

lemma B_add_right (f g g' : Loops) : B f (g + g') = B f g + B f g' := by
  rw [B, B, B, ← intervalIntegral.integral_add (B_int f g) (B_int f g')]
  congr 1; ext t
  have : deriv (g + g').1 t = deriv g.1 t + deriv g'.1 t :=
    deriv_add (loop_diff g t) (loop_diff g' t)
  rw [this]; ring

lemma B_smul_right (c : ℝ) (f g : Loops) : B f (c • g) = c * B f g := by
  rw [B, B, ← intervalIntegral.integral_const_mul]
  congr 1; ext t
  have : deriv (c • g).1 t = c * deriv g.1 t := deriv_const_mul c (loop_diff g t)
  rw [this]; ring

lemma B_self (f : Loops) : B f f = 0 := by
  have h : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun s => f.1 s * f.1 s / 2)
      (f.1 t * deriv f.1 t) t := by
    intro t _
    have := (loop_diff f t).hasDerivAt
    exact ((this.mul this).div_const 2).congr_deriv (by ring)
  rw [B, intervalIntegral.integral_eq_sub_of_hasDerivAt h (B_int f f)]
  have : f.1 1 = f.1 0 := by simpa using f.2.2 0
  rw [this, sub_self]

noncomputable def Bform : Loops [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun m := B (m 0) (m 1)
  map_update_add' m i x y := by
    fin_cases i
    · simpa [Function.update] using B_add_left x y (m 1)
    · simpa [Function.update] using B_add_right (m 0) x y
  map_update_smul' m i c x := by
    fin_cases i
    · simpa [Function.update] using B_smul_left c x (m 1)
    · simpa [Function.update] using B_smul_right c (m 0) x
  map_eq_zero_of_eq' m i j h hij := by
    have : m 0 = m 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [this]; exact B_self _

def loopPoly (s : Loops) (p : Polynomial ℝ) : Loops :=
  ⟨fun t => p.eval (s.1 t), by
    have h : ContDiff ℝ ∞ (fun x : ℝ => p.eval x) := by
      simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) p ∞
    refine ⟨h.comp s.2.1, fun t => ?_⟩
    change p.eval (s.1 (t + 1)) = p.eval (s.1 t)
    rw [s.2.2 t]⟩

noncomputable def loopPolyL (s : Loops) : Polynomial ℝ →ₗ[ℝ] Loops where
  toFun := loopPoly s
  map_add' p q := by apply Subtype.ext; funext t; exact Polynomial.eval_add
  map_smul' c p := by apply Subtype.ext; funext t; exact Polynomial.eval_smul ..

noncomputable def sinLoop : Loops :=
  ⟨fun t => Real.sin (2 * Real.pi * t), by
    refine ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), fun t => ?_⟩
    change Real.sin (2 * Real.pi * (t + 1)) = _
    rw [mul_add, mul_one, Real.sin_add_two_pi]⟩

lemma not_finite_rank (m : ℕ) (α β : Fin m → Loops →ₗ[ℝ] ℝ)
    (h : ∀ f g : Loops, B f g = ∑ i, (α i f * β i g - α i g * β i f)) : False := by
  let Φ : Polynomial ℝ →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) × ℝ :=
    ((LinearMap.pi α).comp (loopPolyL sinLoop)).prod
      (((LinearMap.pi β).comp (loopPolyL sinLoop)).prod (Polynomial.leval 0))
  have hni : ¬ Function.Injective Φ := fun hi =>
    Polynomial.not_finite (R := ℝ) (Module.Finite.of_injective Φ hi)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hni
  push Not at hni
  obtain ⟨p, hp, hp0⟩ := hni
  rw [LinearMap.mem_ker] at hp
  have ha : ∀ i, α i (loopPolyL sinLoop p) = 0 := fun i => congrFun (congrArg Prod.fst hp) i
  have hb : ∀ i, β i (loopPolyL sinLoop p) = 0 :=
    fun i => congrFun (congrArg (fun z => z.2.1) hp) i
  have hc : p.eval 0 = 0 := congrArg (fun z => z.2.2) hp
  set g := loopPolyL sinLoop p with hg
  have h0 := h ⟨_, loop_deriv g⟩ g
  simp only [ha, hb, mul_zero, zero_mul, sub_self, Finset.sum_const_zero] at h0
  have hdc : Continuous (deriv g.1) := loop_cont ⟨_, loop_deriv g⟩
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 1, deriv g.1 t = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht, hne⟩ := hcon
    have : 0 < ∫ t in (0 : ℝ)..1, deriv g.1 t * deriv g.1 t :=
      intervalIntegral.integral_pos one_pos (hdc.mul hdc).continuousOn
        (fun x _ => mul_self_nonneg _) ⟨t, ht, mul_self_pos.2 hne⟩
    exact this.ne' h0
  have hconst : ∀ t ∈ Set.Icc (0:ℝ) 1, g.1 t = g.1 0 := by
    apply constant_of_derivWithin_zero (loop_diff g).differentiableOn
    intro t ht
    rw [(loop_diff g t).derivWithin (uniqueDiffOn_Icc one_pos t ⟨ht.1, ht.2.le⟩)]
    exact hd t ⟨ht.1, ht.2.le⟩
  have hg0 : g.1 0 = 0 := by
    change p.eval (Real.sin (2 * Real.pi * 0)) = 0
    simpa using hc
  apply hp0
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).mono
  intro y hy
  have hpi := Real.pi_pos
  have h1 := Real.arcsin_nonneg.2 hy.1
  have h2 := Real.arcsin_le_pi_div_two y
  have := hconst (Real.arcsin y / (2 * Real.pi))
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  rw [hg0] at this
  change p.eval (Real.sin (2 * Real.pi * (Real.arcsin y / (2 * Real.pi)))) = 0 at this
  rw [mul_div_cancel₀ _ (by positivity), Real.sin_arcsin (by linarith [hy.1]) hy.2] at this
  exact this

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_510716.main := by
  refine ⟨fun V _ _ => ⟨fun F => ?_, fun w => ?_⟩, fun V _ _ _ F w h => part2 F w h,
    Bform, fun _ _ => rfl, fun ⟨m, α, β, h⟩ => not_finite_rank m α β h⟩
  · obtain ⟨w, hw⟩ := exists_coeff F
    refine ⟨w, hw, fun w' hw' => ?_⟩
    funext k
    ext v
    rw [coeff_eq F w hw, coeff_eq F w' hw']
  · obtain ⟨F, hF⟩ := exists_fun w
    exact ⟨F, hF, fun G hG => fun_unique w G F hG hF⟩
