import OMAStatements.S_mo_85774
import Mathlib

open TensorProduct Module OMA.S_mo_85774

namespace OMA_Helpers

section one
variable {K : Type} [Field K]

theorem D_ne {q : K} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hq i).symm

theorem part1 {q : K} (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (f : PowerSeries K) :
    (PowerSeries.constantCoeff f = 1 ∧
      (1 - PowerSeries.X) * f = PowerSeries.rescale q f) ↔ f = dilog q := by
  have key : ∀ f : PowerSeries K, (1 - PowerSeries.X) * f = PowerSeries.rescale q f ↔
      ∀ n, PowerSeries.coeff (n+1) f * (1 - q ^ (n+1)) = PowerSeries.coeff n f := by
    intro f
    rw [PowerSeries.ext_iff]
    constructor
    · intro h n
      have := h (n+1)
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale] at this
      linear_combination this
    · intro h n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_rescale]
      cases n with
      | zero => simp
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul]
        linear_combination h n
  rw [key]
  constructor
  · rintro ⟨h0, h⟩
    ext n
    induction n with
    | zero => simpa [dilog] using h0
    | succ n ih =>
      have h1 : (1 - q ^ (n+1)) ≠ 0 := sub_ne_zero.mpr (hq n).symm
      apply mul_right_cancel₀ h1
      rw [h n, ih]
      simp only [dilog, PowerSeries.coeff_mk, Finset.prod_range_succ, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
  · rintro rfl
    refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [dilog], fun n => ?_⟩
    have h1 : (1 - q ^ (n+1)) ≠ 0 := sub_ne_zero.mpr (hq n).symm
    simp only [dilog, PowerSeries.coeff_mk, Finset.prod_range_succ, mul_inv]
    rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
end one

section two
variable (K : Type) [Field K] (H : Type) [Ring H] [Bialgebra K H]

theorem fusion_tmul (a b : H) :
    fusion K H (a ⊗ₜ b) = Coalgebra.comul (R := K) a * ((1 : H) ⊗ₜ[K] b) := by
  simp [fusion]

theorem L1 (u : H ⊗[K] H) (b c : H) :
    V₂₃ K H (TensorProduct.assoc K H H H ((u * ((1 : H) ⊗ₜ[K] b)) ⊗ₜ c)) =
      (Coalgebra.comul (R := K) (A := H)).lTensor H u * ((1 : H) ⊗ₜ[K] fusion K H (b ⊗ₜ c)) := by
  induction u with
  | zero => simp
  | add u v hu hv => simp only [add_mul, add_tmul, map_add, hu, hv]
  | tmul a d =>
    simp [V₂₃, fusion_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

theorem L2a (v : H ⊗[K] H) (b c d : H) :
    TensorProduct.assoc K H H H ((v * ((1 : H) ⊗ₜ[K] b)) ⊗ₜ (d * c)) =
      TensorProduct.assoc K H H H (v ⊗ₜ d) * ((1 : H) ⊗ₜ[K] (b ⊗ₜ[K] c)) := by
  induction v with
  | zero => simp
  | add u v hu hv => simp only [add_mul, add_tmul, map_add, hu, hv]
  | tmul a e => simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem L2 (u : H ⊗[K] H) (b c : H) :
    V₁₂ K H (swap₂₃ K H (TensorProduct.assoc K H H H ((u * ((1 : H) ⊗ₜ[K] c)) ⊗ₜ b))) =
      TensorProduct.assoc K H H H ((Coalgebra.comul (R := K) (A := H)).rTensor H u) *
        ((1 : H) ⊗ₜ[K] (b ⊗ₜ[K] c)) := by
  induction u with
  | zero => simp
  | add u v hu hv => simp only [add_mul, add_tmul, map_add, hu, hv]
  | tmul a d =>
    simp [V₁₂, swap₂₃, fusion_tmul, Algebra.TensorProduct.tmul_mul_tmul, L2a]

theorem L3 (a : H) (w : H ⊗[K] H) :
    V₁₂ K H (V₁₃ K H (a ⊗ₜ w)) =
      TensorProduct.assoc K H H H ((Coalgebra.comul (R := K) (A := H)).rTensor H
        (Coalgebra.comul (R := K) a)) * ((1 : H) ⊗ₜ[K] w) := by
  induction w with
  | zero => simp
  | add u v hu hv => simp only [tmul_add, mul_add, map_add, hu, hv]
  | tmul b c =>
    rw [← L2]
    simp [V₁₃, V₁₂, swap₂₃, fusion_tmul]

theorem part2 : V₂₃ K H ∘ₗ V₁₂ K H = V₁₂ K H ∘ₗ V₁₃ K H ∘ₗ V₂₃ K H := by
  apply TensorProduct.ext'
  intro a w
  induction w with
  | zero => simp
  | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
  | tmul b c =>
    have h1 : V₁₂ K H (a ⊗ₜ (b ⊗ₜ c)) = TensorProduct.assoc K H H H
        ((Coalgebra.comul (R := K) a * ((1 : H) ⊗ₜ[K] b)) ⊗ₜ c) := by
      simp [V₁₂, fusion_tmul]
    have h2 : V₂₃ K H (a ⊗ₜ (b ⊗ₜ c)) = a ⊗ₜ fusion K H (b ⊗ₜ c) := by simp [V₂₃]
    simp only [LinearMap.comp_apply]
    rw [h1, h2, L1, L3, Coalgebra.coassoc_apply]
end two

section four
variable {K : Type} [Field K] {q : K} {H : Type} [Ring H] [Bialgebra K H] (B : QuantumBorel q H)

theorem comul_zpow (j : ℤ) : Coalgebra.comul (R := K) ((B.g ^ j : Hˣ) : H) =
    ((B.g ^ j : Hˣ) : H) ⊗ₜ[K] ((B.g ^ j : Hˣ) : H) := by
  let f2 : Hˣ →* (H ⊗[K] H)ˣ :=
    { toFun := fun u => ⟨(u : H) ⊗ₜ (u : H), ((u⁻¹ : Hˣ) : H) ⊗ₜ ((u⁻¹ : Hˣ) : H),
        by simp [Algebra.TensorProduct.one_def], by simp [Algebra.TensorProduct.one_def]⟩
      map_one' := by ext; simp [Algebra.TensorProduct.one_def]
      map_mul' := fun u v => by ext; simp }
  have h : Units.map (Bialgebra.comulAlgHom K H : H →* H ⊗[K] H) B.g = f2 B.g := by
    ext; exact B.comul_g
  have h2 : Units.map (Bialgebra.comulAlgHom K H : H →* H ⊗[K] H) (B.g ^ j) = f2 (B.g ^ j) := by
    rw [map_zpow, map_zpow, h]
  exact congrArg Units.val h2

/-- coefficient -/
noncomputable def c (q : K) (m n : ℕ) : K :=
  (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))⁻¹ * ∏ i ∈ Finset.range n, (1 - q ^ (m - i))

theorem P_zero {m n : ℕ} (h : m < n) : ∏ i ∈ Finset.range n, (1 - q ^ (m - i)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

theorem c_zero {m n : ℕ} (h : m < n) : c q m n = 0 := by
  rw [c, P_zero h, mul_zero]

theorem pascal (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (m n : ℕ) (h : n ≤ m) :
    c q (m+1) (n+1) = c q m (n+1) + q ^ (m - n) * c q m n := by
  have h1 : (1 - q ^ (n+1)) ≠ 0 := sub_ne_zero.mpr (hq n).symm
  have h2 := D_ne hq n
  have h3 : ∏ i ∈ Finset.range (n+1), (1 - q ^ (m + 1 - i)) =
      (∏ i ∈ Finset.range n, (1 - q ^ (m - i))) * (1 - q ^ (m+1)) := by
    rw [Finset.prod_range_succ']; simp
  have h4 : q ^ (m+1) = q ^ (m-n) * q ^ (n+1) := by rw [← pow_add]; congr 1; omega
  unfold c
  rw [h3, Finset.prod_range_succ, Finset.prod_range_succ, h4]
  field_simp
  ring

theorem g_mul_pow (k : ℕ) : (B.g : H) * B.x ^ k = q ^ k • (B.x ^ k * B.g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, B.rel, mul_smul_comm, smul_smul,
      mul_assoc, pow_succ]

theorem comul_pow (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (m : ℕ) :
    Coalgebra.comul (R := K) (B.x ^ m) = ∑ n ∈ Finset.range (m+1),
      c q m n • ((B.x ^ (m - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n)) := by
  induction m with
  | zero => simp [c, Algebra.TensorProduct.one_def]
  | succ m ih =>
    rw [pow_succ', Bialgebra.comul_mul, ih, B.comul_x, add_mul, Finset.sum_range_succ' _ (m+1),
      Finset.mul_sum, Finset.mul_sum]
    have e1 : ∑ n ∈ Finset.range (m+1), (B.x ⊗ₜ[K] (1:H)) *
        c q m n • ((B.x ^ (m - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n)) =
        ∑ n ∈ Finset.range (m+1+1),
          c q m n • ((B.x ^ (m + 1 - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n)) := by
      rw [Finset.sum_range_succ _ (m+1), c_zero (Nat.lt_succ_self m), zero_smul, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have : m + 1 - n = (m - n) + 1 := by have := Finset.mem_range.mp hn; omega
      rw [this, pow_succ', mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc]
    have e2 : ∀ n, ((B.g : H) ⊗ₜ[K] B.x) *
        c q m n • ((B.x ^ (m - n) * (B.g : H) ^ n) ⊗ₜ[K] (B.x ^ n)) =
        (q ^ (m-n) * c q m n) • ((B.x ^ (m - n) * (B.g : H) ^ (n+1)) ⊗ₜ[K] (B.x ^ (n+1))) := by
      intro n
      rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, g_mul_pow,
        smul_mul_assoc, mul_assoc, ← pow_succ', ← pow_succ', ← smul_tmul', smul_smul, mul_comm]
    rw [e1, Finset.sum_range_succ' _ (m+1), add_right_comm, Finset.sum_congr rfl fun n _ => e2 n,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [pascal hq m n (by have := Finset.mem_range.mp hn; omega), add_smul,
      Nat.add_sub_add_right]

theorem arg_pow (m n : ℕ) (j : ℤ) (b : H) :
    (B.arg ^ n) (B.gauss (B.basis (m, j) ⊗ₜ b)) =
      (∏ i ∈ Finset.range n, (1 - q ^ (m - i))) •
        (B.basis (m - n, j + n) ⊗ₜ[K] (B.x ^ n * (((B.g ^ j : Hˣ) : H) * b))) := by
  induction n with
  | zero => simp [QuantumBorel.gauss]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, QuantumBorel.arg, map_tmul,
      QuantumBorel.der, Basis.constr_basis, ← smul_tmul', smul_smul, Finset.prod_range_succ,
      LinearMap.mulLeft_apply, ← mul_assoc, ← pow_succ']
    simp [Nat.sub_sub, add_assoc]

theorem part4 (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (t : H ⊗[K] H) :
      ∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H t =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss t) := by
  have hadd : ∀ s t : H ⊗[K] H, (∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H s =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss s)) →
      (∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H t =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss t)) →
      (∃ N₀ : ℕ, ∀ N ≥ N₀, fusion K H (s + t) =
        ∑ n ∈ Finset.range N, PowerSeries.coeff n (dilog q) • (B.arg ^ n) (B.gauss (s + t))) := by
    rintro s t ⟨N1, h1⟩ ⟨N2, h2⟩
    refine ⟨max N1 N2, fun N hN => ?_⟩
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    rw [h1 N (le_trans (le_max_left _ _) hN), h2 N (le_trans (le_max_right _ _) hN)]
  induction t with
  | zero => exact ⟨0, fun N _ => by simp⟩
  | add s t hs ht => exact hadd s t hs ht
  | tmul a b =>
    have ha := B.basis.mem_span a
    induction ha using Submodule.span_induction with
    | zero => exact ⟨0, fun N _ => by simp⟩
    | add s t _ _ hs ht => rw [add_tmul]; exact hadd _ _ hs ht
    | smul r a _ h =>
      obtain ⟨N0, h⟩ := h
      refine ⟨N0, fun N hN => ?_⟩
      simp only [← smul_tmul', map_smul]
      rw [h N hN, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _
    | mem y hy =>
      obtain ⟨⟨m, j⟩, rfl⟩ := hy
      refine ⟨m+1, fun N hN => ?_⟩
      rw [← Finset.sum_subset (Finset.range_mono hN)]
      · rw [fusion_tmul, B.basis_eq, Bialgebra.comul_mul, comul_pow B hq, comul_zpow,
          Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← B.basis_eq, arg_pow, smul_smul, B.basis_eq, smul_mul_assoc, smul_mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mul_assoc, mul_assoc, add_comm j, zpow_add, zpow_natCast, Units.val_mul,
          Units.val_pow_eq_pow_val]
        simp [c, dilog]
      · intro n _ hn
        rw [arg_pow, P_zero (by simpa using hn), zero_smul, smul_zero]
end four

section three
variable {K : Type} [Field K] (q : K)

/-- relations -/
inductive Rel : FreeAlgebra K (Fin 3) → FreeAlgebra K (Fin 3) → Prop
  | a : Rel (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 2) 1
  | b : Rel (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 1) 1
  | c : Rel (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) (q • (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1))

/-- the algebra -/
abbrev QB : Type := RingQuot (Rel q)

/-- generators -/
noncomputable def gen (i : Fin 3) : QB q := RingQuot.mkAlgHom K (Rel q) (FreeAlgebra.ι K i)

theorem r1 : gen q 1 * gen q 2 = 1 := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.a (q := q))
theorem r2 : gen q 2 * gen q 1 = 1 := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.b (q := q))
theorem r3 : gen q 1 * gen q 0 = q • (gen q 0 * gen q 1) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.c (q := q))

/-- universal property -/
noncomputable def lft {A : Type} [Ring A] [Algebra K A] (x g g' : A) (h1 : g * g' = 1)
    (h2 : g' * g = 1) (h3 : g * x = q • (x * g)) : QB q →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K ![x, g, g'], by
    intro a b h
    cases h <;> simp [h1, h2, h3]⟩

theorem lft_gen {A : Type} [Ring A] [Algebra K A] (x g g' : A) (h1 : g * g' = 1)
    (h2 : g' * g = 1) (h3 : g * x = q • (x * g)) (i : Fin 3) :
    lft q x g g' h1 h2 h3 (gen q i) = ![x, g, g'] i := by
  simp [lft, gen]

theorem hext {A : Type} [Semiring A] [Algebra K A] {f f' : QB q →ₐ[K] A}
    (h0 : f (gen q 0) = f' (gen q 0)) (h1 : f (gen q 1) = f' (gen q 1))
    (h2 : f (gen q 2) = f' (gen q 2)) : f = f' := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- comultiplication -/
noncomputable def cm : QB q →ₐ[K] QB q ⊗[K] QB q :=
  lft q (gen q 0 ⊗ₜ[K] 1 + gen q 1 ⊗ₜ[K] gen q 0) (gen q 1 ⊗ₜ[K] gen q 1)
    (gen q 2 ⊗ₜ[K] gen q 2)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, r1, Algebra.TensorProduct.one_def])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, r2, Algebra.TensorProduct.one_def])
    (by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, r3, one_mul, mul_one,
        smul_add, tmul_smul, smul_tmul'])

/-- counit -/
noncomputable def cu : QB q →ₐ[K] K :=
  lft q 0 1 1 (by simp) (by simp) (by simp)

theorem cm0 : cm q (gen q 0) = gen q 0 ⊗ₜ 1 + gen q 1 ⊗ₜ gen q 0 := by simp [cm, lft_gen]
theorem cm1 : cm q (gen q 1) = gen q 1 ⊗ₜ gen q 1 := by simp [cm, lft_gen]
theorem cm2 : cm q (gen q 2) = gen q 2 ⊗ₜ gen q 2 := by simp [cm, lft_gen]
theorem cu0 : cu q (gen q 0) = 0 := by simp [cu, lft_gen]
theorem cu1 : cu q (gen q 1) = 1 := by simp [cu, lft_gen]
theorem cu2 : cu q (gen q 2) = 1 := by simp [cu, lft_gen]

/-- bialgebra -/
noncomputable def bi : Bialgebra K (QB q) :=
  Bialgebra.ofAlgHom (cm q) (cu q)
    (by apply hext <;> simp [cm0, cm1, cm2, tmul_add, add_tmul, Algebra.TensorProduct.one_def, add_assoc])
    (by apply hext <;> simp [cm0, cm1, cm2, cu0, cu1, cu2])
    (by apply hext <;> simp [cm0, cm1, cm2, cu0, cu1, cu2])

/-- unit g -/
noncomputable def gu : (QB q)ˣ := ⟨gen q 1, gen q 2, r1 q, r2 q⟩

/-- action -/
noncomputable def act (f : ℕ → K) (s : ℕ) (d : ℤ) : Module.End K (ℕ × ℤ →₀ K) :=
  Finsupp.lift _ K _ fun i => Finsupp.single (i.1 + s, i.2 + d) (f i.1)

theorem act_single (f : ℕ → K) (s : ℕ) (d : ℤ) (m : ℕ) (j : ℤ) (r : K) :
    act f s d (Finsupp.single (m, j) r) = Finsupp.single (m + s, j + d) (r * f m) := by
  simp [act]

/-- representation -/
noncomputable def rho (h0 : q ≠ 0) : QB q →ₐ[K] Module.End K (ℕ × ℤ →₀ K) :=
  lft q (act (fun _ => 1) 1 0) (act (fun m => q ^ m) 0 1) (act (fun m => (q ^ m)⁻¹) 0 (-1))
    (by
      apply Finsupp.lhom_ext; rintro ⟨m, j⟩ r
      simp [act_single, h0, -Finsupp.single_mul])
    (by
      apply Finsupp.lhom_ext; rintro ⟨m, j⟩ r
      simp [act_single, h0, -Finsupp.single_mul])
    (by
      apply Finsupp.lhom_ext; rintro ⟨m, j⟩ r
      simp [act_single, pow_succ, mul_assoc, mul_comm, mul_left_comm, -Finsupp.single_mul])

/-- the monomial map -/
noncomputable def phi : (ℕ × ℤ →₀ K) →ₗ[K] QB q :=
  Finsupp.lift _ K _ fun i => gen q 0 ^ i.1 * ((gu q ^ i.2 : (QB q)ˣ) : QB q)

theorem phi_single (m : ℕ) (j : ℤ) (r : K) :
    phi q (Finsupp.single (m, j) r) = r • (gen q 0 ^ m * ((gu q ^ j : (QB q)ˣ) : QB q)) := by
  simp [phi]

theorem g_pow (k : ℕ) : gen q 1 * gen q 0 ^ k = q ^ k • (gen q 0 ^ k * gen q 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, r3, mul_smul_comm, smul_smul,
      mul_assoc, pow_succ]

theorem g'_pow (h0 : q ≠ 0) (k : ℕ) :
    gen q 2 * gen q 0 ^ k = (q ^ k)⁻¹ • (gen q 0 ^ k * gen q 2) := by
  have h : gen q 2 * (gen q 1 * gen q 0 ^ k) * gen q 2 = gen q 0 ^ k * gen q 2 := by
    rw [← mul_assoc, r2, one_mul]
  rw [g_pow, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, r1, mul_one] at h
  rw [← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h0), one_smul]

theorem inter (h0 : q ≠ 0) (h : QB q) : ∀ v, phi q (rho q h0 h v) = h * phi q v := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel q) h
  induction a using FreeAlgebra.induction with
  | grade0 r => intro v; simp [Algebra.smul_def]
  | mul a b ha hb => intro v; simp only [map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  | add a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]
  | grade1 i =>
    intro v
    change phi q (rho q h0 (gen q i) v) = gen q i * phi q v
    have : phi q ∘ₗ rho q h0 (gen q i) = LinearMap.mulLeft K (gen q i) ∘ₗ phi q := by
      apply Finsupp.lhom_ext; rintro ⟨m, j⟩ r
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, rho, lft_gen]
      have e1 : gen q 1 = (gu q : QB q) := rfl
      have e2 : gen q 2 = ((gu q ^ (-1 : ℤ) : (QB q)ˣ) : QB q) := by rw [zpow_neg_one]; rfl
      fin_cases i
      · simp [act_single, phi_single, pow_succ', mul_assoc]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, act_single, phi_single,
          mul_smul_comm]
        rw [← mul_assoc, g_pow, smul_mul_assoc, smul_smul, mul_assoc, add_comm j, zpow_add,
          zpow_one, Units.val_mul, ← e1, add_zero]
      · change phi q (act (fun m => (q ^ m)⁻¹) 0 (-1) _) = gen q 2 * _
        simp only [act_single, phi_single, mul_smul_comm]
        rw [← mul_assoc, g'_pow q h0, smul_mul_assoc, smul_smul, mul_assoc, add_comm j, zpow_add,
          Units.val_mul, ← e2, add_zero]
    exact LinearMap.congr_fun this v

theorem phi_one : phi q (Finsupp.single (0, 0) 1) = 1 := by simp [phi_single]

theorem rho_g (h0 : q ≠ 0) (j : ℤ) : rho q h0 ((gu q ^ j : (QB q)ˣ) : QB q)
    (Finsupp.single (0, 0) 1) = Finsupp.single (0, j) 1 := by
  have e1 : ∀ j : ℤ, rho q h0 (gen q 1) (Finsupp.single (0, j) 1) = Finsupp.single (0, j+1) 1 := by
    intro j; simp [rho, lft_gen, act_single]
  have e2 : ∀ j : ℤ, rho q h0 (gen q 2) (Finsupp.single (0, j) 1) = Finsupp.single (0, j-1) 1 := by
    intro j; simp [rho, lft_gen, act_single, sub_eq_add_neg]
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Units.val_mul, map_mul, Module.End.mul_apply, ih, add_comm]
    exact e1 _
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Units.val_mul, map_mul, Module.End.mul_apply, ih,
      ← sub_eq_neg_add]
    exact e2 _

theorem rho_mon (h0 : q ≠ 0) (m : ℕ) (j : ℤ) :
    rho q h0 (gen q 0 ^ m * ((gu q ^ j : (QB q)ˣ) : QB q))
    (Finsupp.single (0, 0) 1) = Finsupp.single (m, j) 1 := by
  induction m with
  | zero => rw [pow_zero, one_mul, rho_g]
  | succ m ih =>
    rw [pow_succ', mul_assoc, map_mul, Module.End.mul_apply, ih]
    simp [rho, lft_gen, act_single]

/-- equivalence -/
noncomputable def eqv (h0 : q ≠ 0) : QB q ≃ₗ[K] (ℕ × ℤ →₀ K) :=
  LinearEquiv.ofLinear ((LinearMap.applyₗ (Finsupp.single (0, 0) 1)) ∘ₗ (rho q h0).toLinearMap)
    (phi q)
    (by
      apply Finsupp.lhom_ext; rintro ⟨m, j⟩ r
      simp only [LinearMap.comp_apply, phi_single, map_smul, LinearMap.applyₗ_apply_apply,
        AlgHom.toLinearMap_apply, rho_mon]
      simp)
    (by
      apply LinearMap.ext; intro h
      simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
        inter, phi_one, mul_one]
      rfl)

theorem part3 (h0 : q ≠ 0) :
    ∃ (H : Type) (_ : Ring H) (_ : Bialgebra K H), Nonempty (QuantumBorel q H) := by
  refine ⟨QB q, inferInstance, bi q, ⟨?_⟩⟩
  letI := bi q
  exact
    { g := gu q
      x := gen q 0
      rel := r3 q
      comul_g := cm1 q
      comul_x := cm0 q
      basis := Basis.ofRepr (eqv q h0)
      basis_eq := fun m j => by
        change phi q (Finsupp.single (m, j) 1) = _
        rw [phi_single, one_smul] }
end three

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_85774.main := by
  intro K _ q h0 hq
  exact ⟨OMA_Helpers.part1 hq, fun H _ _ => OMA_Helpers.part2 K H, OMA_Helpers.part3 q h0,
    fun H _ _ B t => OMA_Helpers.part4 B hq t⟩
