import OMAStatements.S_mo_498817
-- Earlier partial proof by: claude-opus-5-6, gemini-4-neon-xhigh
open OMA.S_mo_498817

namespace OMA.S_mo_498817.Counterexample

open CategoryTheory AlgebraicGeometry Opposite Limits Matrix
open scoped TensorProduct

universe u

noncomputable section

abbrev Q := ULift.{u} ℚ

abbrev RU : Type u := MvPolynomial (Fin 2) Q

def X0 : RU.{u} := MvPolynomial.X 0
def X1 : RU.{u} := MvPolynomial.X 1

abbrev RUObj : CommRingCat.{u} := CommRingCat.of RU.{u}
abbrev U : Scheme.{u} := Spec RUObj.{u}

-- Nilpotent matrix N_x for x = (x0, x1) over any commutative ring A
def Nmat {A : Type*} [CommRing A] (x0 x1 : A) : Matrix (Fin 2) (Fin 2) A :=
  !![-x0 * x1, x0 * x0; -(x1 * x1), x0 * x1]

lemma Nmat_mul_self {A : Type*} [CommRing A] (x0 x1 : A) :
    Nmat x0 x1 * Nmat x0 x1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Nmat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Nmat_mulVec {A : Type*} [CommRing A] (x0 x1 : A) :
    Nmat x0 x1 *ᵥ ![x0, x1] = 0 := by
  ext i
  fin_cases i <;> simp [Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma mul_Nmat_eq {A : Type*} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) (hg : g.det = 1)
    (x0 x1 : A) :
    let y := g *ᵥ ![x0, x1]
    g * Nmat x0 x1 = Nmat (y 0) (y 1) * g := by
  intro y
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y, Nmat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ((g 0 0 * x0 + g 0 1 * x1) * x1) * hdet
  · linear_combination -((g 0 0 * x0 + g 0 1 * x1) * x0) * hdet
  · linear_combination ((g 1 0 * x0 + g 1 1 * x1) * x1) * hdet
  · linear_combination -((g 1 0 * x0 + g 1 1 * x1) * x0) * hdet

lemma det_one_add_smul_Nmat {A : Type*} [CommRing A] (c x0 x1 : A) :
    (1 + c • Nmat x0 x1).det = 1 := by
  simp [Matrix.det_fin_two, Nmat]
  ring

lemma one_add_smul_Nmat_mul {A : Type*} [CommRing A] (c d x0 x1 : A) :
    (1 + c • Nmat x0 x1) * (1 + d • Nmat x0 x1) = 1 + (c + d) • Nmat x0 x1 := by
  simp [mul_add, add_mul, Nmat_mul_self, add_assoc, add_smul]

lemma one_add_smul_Nmat_mulVec {A : Type*} [CommRing A] (c x0 x1 : A) :
    (1 + c • Nmat x0 x1) *ᵥ ![x0, x1] = ![x0, x1] := by
  ext i
  fin_cases i <;> simp [Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

-- The G_a / Z triviality lemma in characteristic 0:
-- If W is a Q-vector space and D : W -> W is locally nilpotent with
-- sum_{k} (1/k!) D^k(w) = w for all w, then D = 0.
lemma locally_nilpotent_exp_eq_id_implies_zero {W : Type u} [AddCommGroup W] [Module Q.{u} W]
    (D : W →ₗ[Q.{u}] W)
    (hnil : ∀ w : W, ∃ d : ℕ, (D ^ (d + 1)) w = 0)
    (hexp : ∀ w : W, ∀ d : ℕ, (D ^ (d + 1)) w = 0 →
      ∑ k ∈ Finset.range (d + 1), (ULift.up ((k.factorial : ℚ)⁻¹) : Q.{u}) • (D ^ k) w = w) :
    D = 0 := by
  classical
  ext w
  simp only [LinearMap.zero_apply]
  obtain ⟨d, hd⟩ := hnil w
  by_contra hDw
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (D ^ m) w ≠ 0 ∧ ∀ k : ℕ, m < k → (D ^ k) w = 0 := by
    let S := (Finset.range (d + 1)).filter (fun k => (D ^ k) w ≠ 0)
    have h1mem : 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, by simpa [pow_one] using hDw⟩
      by_contra hle
      have hd0 : d = 0 := by omega
      subst hd0
      exact hDw (by simpa using hd)
    let m := S.max' ⟨1, h1mem⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨1, h1mem⟩
    have hm1 : 1 ≤ m := Finset.le_max' S 1 h1mem
    refine ⟨m, hm1, (Finset.mem_filter.mp hm_mem).2, fun k hk => ?_⟩
    by_cases hkd : k < d + 1
    · by_contra hne
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkd, hne⟩
      have hkm : k ≤ m := Finset.le_max' S k hk_mem
      omega
    · have hle : d + 1 ≤ k := by omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [add_comm, pow_add, Module.End.mul_apply, hd, map_zero]
  obtain ⟨m, hm1, hDm_ne, hgt⟩ := hex
  have hsum : ∑ k ∈ Finset.range (m + 1),
      (ULift.up ((k.factorial : ℚ)⁻¹) : Q.{u}) • (D ^ k) w = w :=
    hexp w m (hgt (m + 1) (Nat.lt_succ_self m))
  have hsum' : ∑ k ∈ Finset.range m,
      (ULift.up (((k + 1).factorial : ℚ)⁻¹) : Q.{u}) • (D ^ (k + 1)) w = 0 := by
    rw [Finset.sum_range_succ'] at hsum
    simp only [pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, inv_one] at hsum
    have h1 : (ULift.up (1 : ℚ) : Q.{u}) • w = w := one_smul Q.{u} w
    rw [h1] at hsum
    have hsub := congrArg (fun x => x - w) hsum
    simpa using hsub
  have happly := congrArg (D ^ (m - 1)) hsum'
  rw [map_zero, map_sum] at happly
  have hterm : ∀ k ∈ Finset.range m,
      (D ^ (m - 1)) ((ULift.up (((k + 1).factorial : ℚ)⁻¹) : Q.{u}) • (D ^ (k + 1)) w) =
      if k = 0 then (D ^ m) w else 0 := by
    intro k hk
    rw [map_smul, ← Module.End.mul_apply, ← pow_add]
    split_ifs with hk0
    · subst hk0
      have h1 : m - 1 + (0 + 1) = m := by omega
      rw [h1]
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one]
      exact one_smul Q.{u} _
    · have hlt : m < m - 1 + (k + 1) := by omega
      rw [hgt _ hlt, smul_zero]
  rw [Finset.sum_congr rfl hterm] at happly
  have h0mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq' _ _ (fun _ => (D ^ m) w), if_pos h0mem] at happly
  exact hDm_ne happly

-- Local cohomology module M0 = H^2_{(X0, X1)}(RU) realized as (N x N) ->_0 Q.
abbrev M0 : Type u := (ℕ × ℕ) →₀ Q.{u}

def shift0 : Module.End Q.{u} M0.{u} :=
  Finsupp.lsum Q.{u} fun p =>
    if p.1 = 0 then 0 else Finsupp.lsingle (p.1 - 1, p.2)

def shift1 : Module.End Q.{u} M0.{u} :=
  Finsupp.lsum Q.{u} fun p =>
    if p.2 = 0 then 0 else Finsupp.lsingle (p.1, p.2 - 1)

lemma shift0_single (i j : ℕ) (c : Q.{u}) :
    shift0 (Finsupp.single (i, j) c) =
      if i = 0 then 0 else Finsupp.single (i - 1, j) c := by
  simp only [shift0, Finsupp.lsum_single]
  split_ifs <;> simp

lemma shift1_single (i j : ℕ) (c : Q.{u}) :
    shift1 (Finsupp.single (i, j) c) =
      if j = 0 then 0 else Finsupp.single (i, j - 1) c := by
  simp only [shift1, Finsupp.lsum_single]
  split_ifs <;> simp

lemma shift0_comm_shift1 : Commute shift0.{u} shift1.{u} := by
  change shift0.comp shift1 = shift1.comp shift0
  ext ⟨i, j⟩
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, shift0_single, shift1_single]
  split_ifs <;> simp [shift0_single, shift1_single, *]

lemma shift0_pow_single (a i j : ℕ) (c : Q.{u}) :
    (shift0 ^ a) (Finsupp.single (i, j) c) =
      if a ≤ i then Finsupp.single (i - a, j) c else 0 := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Module.End.mul_apply, shift0_single]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp only [hi0, ↓reduceIte, ih]
      split_ifs with h1 h2 h3
      · congr 1; ext <;> [omega; rfl]
      · omega
      · omega
      · rfl

lemma shift1_pow_single (b i j : ℕ) (c : Q.{u}) :
    (shift1 ^ b) (Finsupp.single (i, j) c) =
      if b ≤ j then Finsupp.single (i, j - b) c else 0 := by
  induction b generalizing j with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Module.End.mul_apply, shift1_single]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, ↓reduceIte, ih]
      split_ifs with h1 h2 h3
      · congr 1; ext <;> [rfl; omega]
      · omega
      · omega
      · rfl

-- Build RU ->_Q End_Q(M0) via Finset.sum over f.support
def ruActionFun (f : RU.{u}) : Module.End Q.{u} M0.{u} :=
  ∑ d ∈ f.support, f.coeff d • (shift0 ^ d 0 * shift1 ^ d 1)

lemma ruActionFun_monomial (d : Fin 2 →₀ ℕ) (c : Q.{u}) :
    ruActionFun (MvPolynomial.monomial d c) = c • (shift0 ^ d 0 * shift1 ^ d 1) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [ruActionFun]
  · simp [ruActionFun, MvPolynomial.support_monomial, hc]

lemma ruActionFun_add (f g : RU.{u}) :
    ruActionFun (f + g) = ruActionFun f + ruActionFun g := by
  classical
  simp only [ruActionFun]
  have hf : ∑ d ∈ f.support, f.coeff d • (shift0.{u} ^ d 0 * shift1.{u} ^ d 1) =
      ∑ d ∈ f.support ∪ g.support, f.coeff d • (shift0.{u} ^ d 0 * shift1.{u} ^ d 1) := by
    refine Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
  have hg : ∑ d ∈ g.support, g.coeff d • (shift0.{u} ^ d 0 * shift1.{u} ^ d 1) =
      ∑ d ∈ f.support ∪ g.support, g.coeff d • (shift0.{u} ^ d 0 * shift1.{u} ^ d 1) := by
    refine Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
  have hfg : ∑ d ∈ (f + g).support, (f + g).coeff d • (shift0.{u} ^ d 0 * shift1.{u} ^ d 1) =
      ∑ d ∈ f.support ∪ g.support, (f + g).coeff d • (shift0.{u} ^ d 0 * shift1.{u} ^ d 1) := by
    refine Finset.sum_subset MvPolynomial.support_add fun d _ hd => ?_
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul]
  rw [hf, hg, hfg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add, add_smul]

def ruActionHom : RU.{u} →ₐ[Q.{u}] Module.End Q.{u} M0.{u} where
  toFun := ruActionFun
  map_one' := by
    rw [← MvPolynomial.C_1, MvPolynomial.C_apply, ruActionFun_monomial]
    simp
  map_mul' f g := by
    induction f using MvPolynomial.induction_on' with
    | monomial d1 c1 =>
      induction g using MvPolynomial.induction_on' with
      | monomial d2 c2 =>
        rw [MvPolynomial.monomial_mul, ruActionFun_monomial, ruActionFun_monomial,
          ruActionFun_monomial]
        simp only [Finsupp.coe_add, Pi.add_apply, smul_mul_smul_comm]
        congr 1
        have hcomm : shift1.{u} ^ d1 1 * shift0.{u} ^ d2 0 = shift0.{u} ^ d2 0 * shift1.{u} ^ d1 1 :=
          ((shift0_comm_shift1.pow_left (d2 0)).pow_right (d1 1)).symm.eq
        calc
          shift0.{u} ^ (d1 0 + d2 0) * shift1.{u} ^ (d1 1 + d2 1)
              = (shift0.{u} ^ d1 0 * shift0.{u} ^ d2 0) * (shift1.{u} ^ d1 1 * shift1.{u} ^ d2 1) := by
                rw [pow_add, pow_add]
          _ = shift0.{u} ^ d1 0 * ((shift0.{u} ^ d2 0 * shift1.{u} ^ d1 1) * shift1.{u} ^ d2 1) := by
                simp only [mul_assoc]
          _ = shift0.{u} ^ d1 0 * ((shift1.{u} ^ d1 1 * shift0.{u} ^ d2 0) * shift1.{u} ^ d2 1) := by
                rw [hcomm]
          _ = shift0.{u} ^ d1 0 * shift1.{u} ^ d1 1 * (shift0.{u} ^ d2 0 * shift1.{u} ^ d2 1) := by
                simp only [mul_assoc]
      | add g1 g2 ih1 ih2 =>
        rw [mul_add, ruActionFun_add, ruActionFun_add, ih1, ih2, mul_add]
    | add f1 f2 ih1 ih2 =>
      rw [add_mul, ruActionFun_add, ruActionFun_add, ih1, ih2, add_mul]
  map_zero' := by simp [ruActionFun]
  map_add' := ruActionFun_add
  commutes' c := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_apply, ruActionFun_monomial]
    simp [Algebra.algebraMap_eq_smul_one]

instance : Module RU.{u} M0.{u} :=
  Module.compHom M0.{u} ruActionHom.toRingHom

instance : IsScalarTower Q.{u} RU.{u} M0.{u} :=
  IsScalarTower.of_algebraMap_smul fun c m => by
    change (ruActionHom (algebraMap Q.{u} RU.{u} c)) m = c • m
    rw [AlgHom.commutes]
    simp [Module.algebraMap_end_apply]

lemma X0_smul_M0 (m : M0.{u}) : X0 • m = shift0 m := by
  change (ruActionHom (MvPolynomial.X 0)) m = shift0 m
  simp [ruActionHom, MvPolynomial.X, ruActionFun_monomial]

lemma X1_smul_M0 (m : M0.{u}) : X1 • m = shift1 m := by
  change (ruActionHom (MvPolynomial.X 1)) m = shift1 m
  simp [ruActionHom, MvPolynomial.X, ruActionFun_monomial]

lemma X0_pow_smul_M0 (a : ℕ) (m : M0.{u}) : (X0 ^ a) • m = (shift0 ^ a) m := by
  change (ruActionHom (X0 ^ a)) m = (shift0 ^ a) m
  rw [map_pow]
  have h0 : ruActionHom X0 = shift0 := LinearMap.ext fun m => X0_smul_M0 m
  rw [h0]

lemma X1_pow_smul_M0 (b : ℕ) (m : M0.{u}) : (X1 ^ b) • m = (shift1 ^ b) m := by
  change (ruActionHom (X1 ^ b)) m = (shift1 ^ b) m
  rw [map_pow]
  have h1 : ruActionHom X1 = shift1 := LinearMap.ext fun m => X1_smul_M0 m
  rw [h1]

lemma not_flat_M0 : ¬ Module.Flat RU.{u} M0.{u} := by
  intro hflat
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap
    (R := RU.{u}) (M := M0.{u}) (LinearMap.mulLeft RU.{u} X0)
    (fun a b hab => by
      have hne : (X0 : RU.{u}) ≠ 0 := MvPolynomial.X_ne_zero 0
      exact mul_left_cancel₀ hne hab)
  let m0 : M0.{u} := Finsupp.single (0, 0) 1
  have hm0 : m0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : M0.{u} => f (0, 0)) h
    simp [m0] at h0
  have heq : (LinearMap.mulLeft RU.{u} X0).rTensor M0.{u} ((1 : RU.{u}) ⊗ₜ[RU.{u}] m0) =
      (LinearMap.mulLeft RU.{u} X0).rTensor M0.{u} (0 : RU.{u} ⊗[RU.{u}] M0.{u}) := by
    simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one, map_zero]
    have h1 : (X0 : RU.{u}) ⊗ₜ[RU.{u}] m0 = (X0 • (1 : RU.{u})) ⊗ₜ[RU.{u}] m0 := by
      rw [smul_eq_mul, mul_one]
    rw [h1, TensorProduct.smul_tmul, X0_smul_M0]
    simp [m0, shift0_single]
  have h10 : ((1 : RU.{u}) ⊗ₜ[RU.{u}] m0 : RU.{u} ⊗[RU.{u}] M0.{u}) = 0 := hinj heq
  have h10' := congrArg (TensorProduct.lid RU.{u} M0.{u}) h10
  simp only [TensorProduct.lid_tmul, one_smul, map_zero] at h10'
  exact hm0 h10'

-- Every element of M0 is killed by (X0, X1)^N for some N.
lemma exists_pow_kill_M0 (m : M0.{u}) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a + b → (X0 ^ a * X1 ^ b) • m = 0 := by
  classical
  refine ⟨m.support.sup (fun p => p.1 + p.2) + 1, fun a b hab => ?_⟩
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mul_smul, X0_pow_smul_M0, X1_pow_smul_M0, shift1_pow_single]
  have hle : p.1 + p.2 ≤ m.support.sup (fun q => q.1 + q.2) :=
    Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp
  split_ifs with hb
  · rw [shift0_pow_single]
    split_ifs with ha
    · omega
    · rfl
  · simp

-- Base change of M0 to any RU-algebra A where (X0, X1) = (1) is zero.
lemma tensor_M0_eq_zero_of_isUnit_span {A : Type u} [CommRing A] [Algebra RU.{u} A]
    (r s : A) (hrs : r * algebraMap RU.{u} A X0 + s * algebraMap RU.{u} A X1 = 1) :
    Subsingleton (A ⊗[RU.{u}] M0.{u}) := by
  refine ⟨fun u v => ?_⟩
  have hzero : ∀ t : A ⊗[RU.{u}] M0.{u}, t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m =>
      obtain ⟨N, hN⟩ := exists_pow_kill_M0 m
      have h1 : (1 : A) = (r * algebraMap RU.{u} A X0 + s * algebraMap RU.{u} A X1) ^ N := by
        rw [hrs, one_pow]
      rw [add_pow] at h1
      calc
        a ⊗ₜ[RU.{u}] m = (a * 1) ⊗ₜ[RU.{u}] m := by rw [mul_one]
        _ = (a * ∑ k ∈ Finset.range (N + 1),
              (r * algebraMap RU.{u} A X0) ^ k *
              (s * algebraMap RU.{u} A X1) ^ (N - k) * ↑(N.choose k)) ⊗ₜ[RU.{u}] m := by
          rw [← h1]
        _ = ∑ k ∈ Finset.range (N + 1),
              (a * ((r * algebraMap RU.{u} A X0) ^ k *
              (s * algebraMap RU.{u} A X1) ^ (N - k) * ↑(N.choose k))) ⊗ₜ[RU.{u}] m := by
          rw [Finset.mul_sum, TensorProduct.sum_tmul]
        _ = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hfac : a * ((r * algebraMap RU.{u} A X0) ^ k *
              (s * algebraMap RU.{u} A X1) ^ (N - k) * ↑(N.choose k)) =
              (X0 ^ k * X1 ^ (N - k)) • (a * r ^ k * s ^ (N - k) * ↑(N.choose k)) := by
            rw [Algebra.smul_def, map_mul, map_pow, map_pow]
            ring
          rw [hfac, TensorProduct.smul_tmul, hN k (N - k) (by omega), TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hzero u, hzero v]

-- Cech presentation of M0 as cokernel of RX0 x RX1 -> RX01
abbrev RX0 : Type u := Localization.Away (X0 : RU.{u})
abbrev RX1 : Type u := Localization.Away (X1 : RU.{u})
abbrev RX01 : Type u := Localization.Away (X0 * X1 : RU.{u})

def cechToM0Fun (f : RU.{u}) (k : ℕ) : M0.{u} :=
  if k = 0 then 0 else f • Finsupp.single (k - 1, k - 1) 1

lemma cechToM0Fun_succ (f : RU.{u}) (k : ℕ) :
    cechToM0Fun (f * (X0 * X1)) (k + 1) = cechToM0Fun f k := by
  simp only [cechToM0Fun, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [mul_smul, mul_smul, X0_smul_M0, X1_smul_M0, shift1_single]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, shift0_single]

lemma cechToM0Fun_add_pow (f : RU.{u}) (k r : ℕ) :
    cechToM0Fun (f * (X0 * X1) ^ r) (k + r) = cechToM0Fun f k := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, cechToM0Fun_succ, ih]

def powMem {R : Type*} [CommMonoid R] (x : R) (k : ℕ) : Submonoid.powers x :=
  ⟨x ^ k, ⟨k, rfl⟩⟩

lemma cechToM0Fun_eq_of_eq (f g : RU.{u}) (k l : ℕ)
    (h : Localization.mk f (powMem (X0 * X1) k) =
      (Localization.mk g (powMem (X0 * X1) l) : RX01.{u})) :
    cechToM0Fun f k = cechToM0Fun g l := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  obtain ⟨⟨c, m, rfl⟩, hc⟩ := h
  have hnz : (X0 * X1 : RU.{u}) ^ m ≠ 0 := by
    refine pow_ne_zero m (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
  have hfg : (X0 * X1) ^ l * f = (X0 * X1) ^ k * g := mul_left_cancel₀ hnz hc
  calc
    cechToM0Fun f k = cechToM0Fun (f * (X0 * X1) ^ l) (k + l) := (cechToM0Fun_add_pow f k l).symm
    _ = cechToM0Fun (g * (X0 * X1) ^ k) (l + k) := by
      rw [mul_comm f, hfg, mul_comm g, Nat.add_comm k l]
    _ = cechToM0Fun g l := cechToM0Fun_add_pow g l k

lemma ru_smul_single_diag (f : RU.{u}) (n : ℕ) :
    f • Finsupp.single (n, n) (1 : Q.{u}) =
      ∑ d ∈ f.support,
        if d 0 ≤ n ∧ d 1 ≤ n then
          Finsupp.single (n - d 0, n - d 1) (f.coeff d)
        else 0 := by
  change (ruActionHom f) (Finsupp.single (n, n) 1) = _
  simp only [ruActionHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    ruActionFun, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    shift1_pow_single]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h1 h2 h3
  · rw [shift0_pow_single, if_pos h2.1, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [shift0_pow_single, if_neg (fun h0 => h2 ⟨h0, h1⟩), smul_zero]
  · omega
  · simp

lemma exists_localization_mk {R : Type*} [CommRing R] (x : R) (z : Localization.Away x) :
    ∃ (f : R) (k : ℕ), z = Localization.mk f (powMem x k) := by
  obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, h⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) z
  refine ⟨f, k, ?_⟩
  rw [← h, Localization.mk_eq_mk']
  rfl

def cechToM0 : RX01.{u} →ₗ[RU.{u}] M0.{u} where
  toFun z :=
    let p := Classical.choose (exists_localization_mk (X0 * X1 : RU.{u}) z)
    let k := Classical.choose (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u}) z))
    cechToM0Fun p k
  map_add' z1 z2 := by
    have eval_mk : ∀ (f : RU.{u}) (k : ℕ),
        (let p := Classical.choose (exists_localization_mk (X0 * X1 : RU.{u})
          (Localization.mk f (powMem (X0 * X1) k)))
        let l := Classical.choose (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u})
          (Localization.mk f (powMem (X0 * X1) k))))
        cechToM0Fun p l) = cechToM0Fun f k := by
      intro f k
      dsimp only
      set p := Classical.choose (exists_localization_mk (X0 * X1 : RU.{u})
        (Localization.mk f (powMem (X0 * X1) k)))
      set l := Classical.choose (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u})
        (Localization.mk f (powMem (X0 * X1) k))))
      have hpl : Localization.mk f (powMem (X0 * X1) k) =
          (Localization.mk p (powMem (X0 * X1) l) : RX01.{u}) :=
        Classical.choose_spec (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u})
          (Localization.mk f (powMem (X0 * X1) k))))
      exact cechToM0Fun_eq_of_eq p f l k hpl.symm
    obtain ⟨f1, k1, rfl⟩ := exists_localization_mk (X0 * X1 : RU.{u}) z1
    obtain ⟨f2, k2, rfl⟩ := exists_localization_mk (X0 * X1 : RU.{u}) z2
    have hadd : (Localization.mk f1 (powMem (X0 * X1) k1) : RX01.{u}) +
        Localization.mk f2 (powMem (X0 * X1) k2) =
        Localization.mk (f1 * (X0 * X1) ^ k2 + f2 * (X0 * X1) ^ k1)
          (powMem (X0 * X1) (k1 + k2)) := by
      rw [Localization.add_mk]
      congr 1
      · simp [powMem]; ring
      · exact Subtype.ext (by simp [powMem, pow_add])
    rw [hadd, eval_mk, eval_mk, eval_mk]
    calc
      cechToM0Fun (f1 * (X0 * X1) ^ k2 + f2 * (X0 * X1) ^ k1) (k1 + k2)
          = cechToM0Fun (f1 * (X0 * X1) ^ k2) (k1 + k2) +
            cechToM0Fun (f2 * (X0 * X1) ^ k1) (k1 + k2) := by
          unfold cechToM0Fun
          split_ifs
          · simp
          · rw [add_smul]
      _ = cechToM0Fun f1 k1 + cechToM0Fun f2 k2 := by
          rw [cechToM0Fun_add_pow f1 k1 k2, Nat.add_comm k1 k2, cechToM0Fun_add_pow f2 k2 k1]
  map_smul' r z := by
    have eval_mk : ∀ (f : RU.{u}) (k : ℕ),
        (let p := Classical.choose (exists_localization_mk (X0 * X1 : RU.{u})
          (Localization.mk f (powMem (X0 * X1) k)))
        let l := Classical.choose (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u})
          (Localization.mk f (powMem (X0 * X1) k))))
        cechToM0Fun p l) = cechToM0Fun f k := by
      intro f k
      dsimp only
      set p := Classical.choose (exists_localization_mk (X0 * X1 : RU.{u})
        (Localization.mk f (powMem (X0 * X1) k)))
      set l := Classical.choose (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u})
        (Localization.mk f (powMem (X0 * X1) k))))
      have hpl : Localization.mk f (powMem (X0 * X1) k) =
          (Localization.mk p (powMem (X0 * X1) l) : RX01.{u}) :=
        Classical.choose_spec (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u})
          (Localization.mk f (powMem (X0 * X1) k))))
      exact cechToM0Fun_eq_of_eq p f l k hpl.symm
    obtain ⟨f, k, rfl⟩ := exists_localization_mk (X0 * X1 : RU.{u}) z
    have hsmul : r • (Localization.mk f (powMem (X0 * X1) k) : RX01.{u}) =
        Localization.mk (r * f) (powMem (X0 * X1) k) := by
      rw [Algebra.smul_def, Localization.mk_eq_mk',
        ← IsLocalization.mk'_one (M := Submonoid.powers (X0 * X1 : RU.{u})) RX01.{u} r,
        ← IsLocalization.mk'_mul, one_mul]
    rw [hsmul, eval_mk, eval_mk]
    dsimp only [RingHom.id_apply, cechToM0Fun]
    split_ifs
    · simp
    · rw [mul_smul]

lemma cechToM0_mk (f : RU.{u}) (k : ℕ) :
    cechToM0 (Localization.mk f (powMem (X0 * X1) k)) = cechToM0Fun f k := by
  dsimp only [cechToM0, LinearMap.coe_mk, AddHom.coe_mk]
  set p := Classical.choose (exists_localization_mk (X0 * X1 : RU.{u})
    (Localization.mk f (powMem (X0 * X1) k)))
  set l := Classical.choose (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u})
    (Localization.mk f (powMem (X0 * X1) k))))
  have hpl : Localization.mk f (powMem (X0 * X1) k) =
      (Localization.mk p (powMem (X0 * X1) l) : RX01.{u}) :=
    Classical.choose_spec (Classical.choose_spec (exists_localization_mk (X0 * X1 : RU.{u})
      (Localization.mk f (powMem (X0 * X1) k))))
  exact cechToM0Fun_eq_of_eq p f l k hpl.symm

lemma cechToM0_surjective : Function.Surjective cechToM0.{u} := by
  intro m
  rw [← Finsupp.sum_single m, Finsupp.sum]
  refine Finset.induction_on m.support ⟨0, map_zero _⟩ ?_
  rintro ⟨i, j⟩ S _ ⟨z, hz⟩
  rw [Finset.sum_insert ‹_›]
  let n := max i j
  let w : RX01.{u} := Localization.mk
    (MvPolynomial.C (m (i, j)) * X0 ^ (n - i) * X1 ^ (n - j))
    (powMem (X0 * X1) (n + 1))
  refine ⟨w + z, ?_⟩
  rw [map_add, hz, cechToM0_mk]
  congr 1
  simp only [cechToM0Fun, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [mul_smul, mul_smul, X0_pow_smul_M0, X1_pow_smul_M0, shift1_pow_single,
    if_pos (Nat.sub_le n j), shift0_pow_single, if_pos (Nat.sub_le n i)]
  have hi : n - (n - i) = i := Nat.sub_sub_self (le_max_left i j)
  have hj : n - (n - j) = j := Nat.sub_sub_self (le_max_right i j)
  rw [hi, hj, ← MvPolynomial.algebraMap_eq, algebraMap_smul, Finsupp.smul_single, smul_eq_mul,
    mul_one]

def rx0To01 : RX0.{u} →ₐ[RU.{u}] RX01.{u} :=
  AlgHom.mk' (IsLocalization.Away.lift (x := X0) (S := RX0.{u}) (g := algebraMap RU.{u} RX01.{u}) (by
    have hu : IsUnit (algebraMap RU.{u} RX01.{u} (X0 * X1)) :=
      IsLocalization.Away.algebraMap_isUnit (X0 * X1)
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu)) fun c => by
    simp [Algebra.smul_def]

def rx1To01 : RX1.{u} →ₐ[RU.{u}] RX01.{u} :=
  AlgHom.mk' (IsLocalization.Away.lift (x := X1) (S := RX1.{u}) (g := algebraMap RU.{u} RX01.{u}) (by
    have hu : IsUnit (algebraMap RU.{u} RX01.{u} (X0 * X1)) :=
      IsLocalization.Away.algebraMap_isUnit (X0 * X1)
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu)) fun c => by
    simp [Algebra.smul_def]

def cechInc : (RX0.{u} × RX1.{u}) →ₗ[RU.{u}] RX01.{u} :=
  rx0To01.toLinearMap.coprod rx1To01.toLinearMap

lemma rx0To01_mk (f : RU.{u}) (k : ℕ) :
    rx0To01 (Localization.mk f (powMem X0 k)) =
      Localization.mk (f * X1 ^ k) (powMem (X0 * X1) k) := by
  have hmul : (algebraMap RU.{u} RX01.{u} (X0 ^ k)) *
      rx0To01 (Localization.mk f (powMem X0 k)) = algebraMap RU.{u} RX01.{u} f := by
    rw [← AlgHom.commutes rx0To01, ← map_mul]
    have h1 : algebraMap RU.{u} RX0.{u} (X0 ^ k) * Localization.mk f (powMem X0 k) =
        algebraMap RU.{u} RX0.{u} f := by
      rw [mul_comm, Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec RX0.{u} f (powMem X0 k)
    rw [h1, AlgHom.commutes]
  have hmul2 : (algebraMap RU.{u} RX01.{u} (X0 ^ k)) *
      Localization.mk (f * X1 ^ k) (powMem (X0 * X1) k) = algebraMap RU.{u} RX01.{u} f := by
    have h2 : algebraMap RU.{u} RX01.{u} ((X0 * X1) ^ k) *
        Localization.mk (f * X1 ^ k) (powMem (X0 * X1) k) =
        algebraMap RU.{u} RX01.{u} (f * X1 ^ k) := by
      rw [mul_comm, Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec RX01.{u} (f * X1 ^ k) (powMem (X0 * X1) k)
    have hu1 : IsUnit (algebraMap RU.{u} RX01.{u} (X1 ^ k)) := by
      have hu : IsUnit (algebraMap RU.{u} RX01.{u} (X0 * X1)) :=
        IsLocalization.Away.algebraMap_isUnit (X0 * X1)
      rw [map_mul] at hu
      rw [map_pow]
      exact (isUnit_of_mul_isUnit_right hu).pow k
    apply hu1.mul_right_cancel
    calc
      algebraMap RU.{u} RX01.{u} (X0 ^ k) *
          Localization.mk (f * X1 ^ k) (powMem (X0 * X1) k) *
          algebraMap RU.{u} RX01.{u} (X1 ^ k)
          = (algebraMap RU.{u} RX01.{u} (X0 ^ k) * algebraMap RU.{u} RX01.{u} (X1 ^ k)) *
            Localization.mk (f * X1 ^ k) (powMem (X0 * X1) k) := by ring
      _ = algebraMap RU.{u} RX01.{u} ((X0 * X1) ^ k) *
            Localization.mk (f * X1 ^ k) (powMem (X0 * X1) k) := by
          rw [mul_pow, map_mul]
      _ = algebraMap RU.{u} RX01.{u} (f * X1 ^ k) := h2
      _ = algebraMap RU.{u} RX01.{u} f * algebraMap RU.{u} RX01.{u} (X1 ^ k) := map_mul _ _ _
  have hu0 : IsUnit (algebraMap RU.{u} RX01.{u} (X0 ^ k)) := by
    have hu : IsUnit (algebraMap RU.{u} RX01.{u} (X0 * X1)) :=
      IsLocalization.Away.algebraMap_isUnit (X0 * X1)
    rw [map_mul] at hu
    rw [map_pow]
    exact (isUnit_of_mul_isUnit_left hu).pow k
  exact hu0.mul_left_cancel (hmul.trans hmul2.symm)

lemma rx1To01_mk (f : RU.{u}) (k : ℕ) :
    rx1To01 (Localization.mk f (powMem X1 k)) =
      Localization.mk (f * X0 ^ k) (powMem (X0 * X1) k) := by
  have hmul : (algebraMap RU.{u} RX01.{u} (X1 ^ k)) *
      rx1To01 (Localization.mk f (powMem X1 k)) = algebraMap RU.{u} RX01.{u} f := by
    rw [← AlgHom.commutes rx1To01, ← map_mul]
    have h1 : algebraMap RU.{u} RX1.{u} (X1 ^ k) * Localization.mk f (powMem X1 k) =
        algebraMap RU.{u} RX1.{u} f := by
      rw [mul_comm, Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec RX1.{u} f (powMem X1 k)
    rw [h1, AlgHom.commutes]
  have hmul2 : (algebraMap RU.{u} RX01.{u} (X1 ^ k)) *
      Localization.mk (f * X0 ^ k) (powMem (X0 * X1) k) = algebraMap RU.{u} RX01.{u} f := by
    have h2 : algebraMap RU.{u} RX01.{u} ((X0 * X1) ^ k) *
        Localization.mk (f * X0 ^ k) (powMem (X0 * X1) k) =
        algebraMap RU.{u} RX01.{u} (f * X0 ^ k) := by
      rw [mul_comm, Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec RX01.{u} (f * X0 ^ k) (powMem (X0 * X1) k)
    have hu0 : IsUnit (algebraMap RU.{u} RX01.{u} (X0 ^ k)) := by
      have hu : IsUnit (algebraMap RU.{u} RX01.{u} (X0 * X1)) :=
        IsLocalization.Away.algebraMap_isUnit (X0 * X1)
      rw [map_mul] at hu
      rw [map_pow]
      exact (isUnit_of_mul_isUnit_left hu).pow k
    apply hu0.mul_right_cancel
    calc
      algebraMap RU.{u} RX01.{u} (X1 ^ k) *
          Localization.mk (f * X0 ^ k) (powMem (X0 * X1) k) *
          algebraMap RU.{u} RX01.{u} (X0 ^ k)
          = (algebraMap RU.{u} RX01.{u} (X0 ^ k) * algebraMap RU.{u} RX01.{u} (X1 ^ k)) *
            Localization.mk (f * X0 ^ k) (powMem (X0 * X1) k) := by ring
      _ = algebraMap RU.{u} RX01.{u} ((X0 * X1) ^ k) *
            Localization.mk (f * X0 ^ k) (powMem (X0 * X1) k) := by
          rw [mul_pow, map_mul]
      _ = algebraMap RU.{u} RX01.{u} (f * X0 ^ k) := h2
      _ = algebraMap RU.{u} RX01.{u} f * algebraMap RU.{u} RX01.{u} (X0 ^ k) := map_mul _ _ _
  have hu1 : IsUnit (algebraMap RU.{u} RX01.{u} (X1 ^ k)) := by
    have hu : IsUnit (algebraMap RU.{u} RX01.{u} (X0 * X1)) :=
      IsLocalization.Away.algebraMap_isUnit (X0 * X1)
    rw [map_mul] at hu
    rw [map_pow]
    exact (isUnit_of_mul_isUnit_right hu).pow k
  exact hu1.mul_left_cancel (hmul.trans hmul2.symm)

lemma cech_exact : Function.Exact cechInc.{u} cechToM0.{u} := by
  classical
  intro z
  constructor
  · intro hz
    obtain ⟨f, k, rfl⟩ := exists_localization_mk (X0 * X1 : RU.{u}) z
    rw [cechToM0_mk] at hz
    by_cases hk : k = 0
    · subst hk
      refine ⟨(algebraMap RU.{u} RX0.{u} f, 0), ?_⟩
      simp only [cechInc, LinearMap.coprod_apply, AlgHom.toLinearMap_apply, map_zero, add_zero,
        AlgHom.commutes]
      have hp0 : powMem (X0 * X1 : RU.{u}) 0 = 1 := Subtype.ext (pow_zero _)
      rw [hp0, Localization.mk_one_eq_algebraMap]
    · simp only [cechToM0Fun, hk, ↓reduceIte, ru_smul_single_diag] at hz
      have hsupp : ∀ d ∈ f.support, k ≤ d 0 ∨ k ≤ d 1 := by
        intro d hd
        by_contra hlt
        push Not at hlt
        have h0 : d 0 ≤ k - 1 := by omega
        have h1 : d 1 ≤ k - 1 := by omega
        have heval := congrArg (fun m : M0.{u} => m (k - 1 - d 0, k - 1 - d 1)) hz
        simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at heval
        have hterm : ∀ e ∈ f.support,
            (if e 0 ≤ k - 1 ∧ e 1 ≤ k - 1 then
              Finsupp.single (k - 1 - e 0, k - 1 - e 1) (f.coeff e)
            else 0) (k - 1 - d 0, k - 1 - d 1) =
            if e = d then f.coeff d else 0 := by
          intro e _
          by_cases he1 : e 0 ≤ k - 1 ∧ e 1 ≤ k - 1
          · rw [if_pos he1]
            by_cases he2 : e = d
            · subst he2; simp
            · rw [if_neg he2, Finsupp.single_apply, if_neg]
              intro hp
              apply he2
              ext i
              fin_cases i
              · change e 0 = d 0
                have hp0 := congrArg Prod.fst hp
                dsimp at hp0
                omega
              · change e 1 = d 1
                have hp1 := congrArg Prod.snd hp
                dsimp at hp1
                omega
          · rw [if_neg he1]
            by_cases he2 : e = d
            · subst he2; exact absurd ⟨h0, h1⟩ he1
            · simp [he2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun _ => f.coeff d),
          if_pos hd] at heval
        exact (MvPolynomial.mem_support_iff.mp hd) heval
      let f0 : RU.{u} := ∑ d ∈ f.support.filter (fun d => k ≤ d 1),
        MvPolynomial.C (f.coeff d) * X0 ^ d 0 * X1 ^ (d 1 - k)
      let f1 : RU.{u} := ∑ d ∈ f.support.filter (fun d => ¬ k ≤ d 1),
        MvPolynomial.C (f.coeff d) * X0 ^ (d 0 - k) * X1 ^ d 1
      refine ⟨(Localization.mk f0 (powMem X0 k), Localization.mk f1 (powMem X1 k)), ?_⟩
      simp only [cechInc, LinearMap.coprod_apply, AlgHom.toLinearMap_apply, rx0To01_mk, rx1To01_mk]
      rw [Localization.add_mk_self]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      have hf_eq : f = ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) * X0 ^ d 0 * X1 ^ d 1 := by
        conv_lhs => rw [f.as_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        simp [X0, X1, mul_assoc]
      conv_rhs => rw [hf_eq]
      rw [← Finset.sum_filter_add_sum_filter_not f.support (fun d => k ≤ d 1)]
      congr 1
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : k ≤ d 1 := (Finset.mem_filter.mp hd).2
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd1]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hd' := Finset.mem_filter.mp hd
        have hd0 : k ≤ d 0 := (hsupp d hd'.1).resolve_right hd'.2
        calc
          MvPolynomial.C (f.coeff d) * X0 ^ (d 0 - k) * X1 ^ d 1 * X0 ^ k
              = MvPolynomial.C (f.coeff d) * (X0 ^ (d 0 - k) * X0 ^ k) * X1 ^ d 1 := by ring
          _ = MvPolynomial.C (f.coeff d) * X0 ^ d 0 * X1 ^ d 1 := by
              rw [← pow_add, Nat.sub_add_cancel hd0]
  · rintro ⟨⟨a, b⟩, rfl⟩
    obtain ⟨fa, ka, rfl⟩ := exists_localization_mk (X0 : RU.{u}) a
    obtain ⟨fb, kb, rfl⟩ := exists_localization_mk (X1 : RU.{u}) b
    simp only [cechInc, LinearMap.coprod_apply, AlgHom.toLinearMap_apply, rx0To01_mk, rx1To01_mk,
      map_add, cechToM0_mk]
    have ha0 : cechToM0Fun (fa * X1 ^ ka) ka = 0 := by
      unfold cechToM0Fun
      split_ifs with hk
      · rfl
      · rw [mul_smul, X1_pow_smul_M0, shift1_pow_single, if_neg (by omega), smul_zero]
    have hb0 : cechToM0Fun (fb * X0 ^ kb) kb = 0 := by
      unfold cechToM0Fun
      split_ifs with hk
      · rfl
      · rw [mul_smul, X0_pow_smul_M0, shift0_pow_single, if_neg (by omega), smul_zero]
    rw [ha0, hb0, add_zero]

-- SL_2(A)-action on D_A = (N x N) ->_0 A (the continuous dual of A[X0, X1]).
abbrev DualPoly (A : Type u) [CommRing A] : Type u := (ℕ × ℕ) →₀ A

def polyPair {A : Type u} [CommRing A] (f : MvPolynomial (Fin 2) A) (μ : DualPoly A) : A :=
  ∑ p ∈ μ.support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * μ p

def linChange {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) :
    MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A :=
  MvPolynomial.aeval ![g 0 0 • MvPolynomial.X 0 + g 0 1 • MvPolynomial.X 1,
                       g 1 0 • MvPolynomial.X 0 + g 1 1 • MvPolynomial.X 1]

lemma linChange_X0 {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) :
    linChange g (MvPolynomial.X 0) =
      MvPolynomial.C (g 0 0) * MvPolynomial.X 0 + MvPolynomial.C (g 0 1) * MvPolynomial.X 1 := by
  simp [linChange, Algebra.smul_def]

lemma linChange_X1 {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) :
    linChange g (MvPolynomial.X 1) =
      MvPolynomial.C (g 1 0) * MvPolynomial.X 0 + MvPolynomial.C (g 1 1) * MvPolynomial.X 1 := by
  simp [linChange, Algebra.smul_def]

lemma linChange_one {A : Type u} [CommRing A] :
    linChange (1 : Matrix (Fin 2) (Fin 2) A) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [linChange, Algebra.smul_def]

lemma linChange_mul {A : Type u} [CommRing A] (h g : Matrix (Fin 2) (Fin 2) A) :
    linChange (h * g) = (linChange g).comp (linChange h) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [linChange, Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def] <;> ring

lemma linChange_isHomogeneous_monomial {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A)
    (i j : ℕ) :
    (linChange g (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)).IsHomogeneous (i + j) := by
  rw [map_mul, map_pow, map_pow, linChange_X0, linChange_X1]
  have hX0 : (MvPolynomial.C (g 0 0) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (g 0 1) * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_C (Fin 2) (g 0 0)).mul (MvPolynomial.isHomogeneous_X A (0 : Fin 2))).add
      ((MvPolynomial.isHomogeneous_C (Fin 2) (g 0 1)).mul (MvPolynomial.isHomogeneous_X A (1 : Fin 2)))
  have hX1 : (MvPolynomial.C (g 1 0) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (g 1 1) * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_C (Fin 2) (g 1 0)).mul (MvPolynomial.isHomogeneous_X A (0 : Fin 2))).add
      ((MvPolynomial.isHomogeneous_C (Fin 2) (g 1 1)).mul (MvPolynomial.isHomogeneous_X A (1 : Fin 2)))
  simpa using (hX0.pow i).mul (hX1.pow j)

def sl2DualFun {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) (μ : DualPoly A) :
    DualPoly A :=
  Finsupp.ofSupportFinite
    (fun p : ℕ × ℕ => polyPair (linChange g (MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2)) μ)
    (by
      classical
      let N := μ.support.sup (fun q => q.1 + q.2)
      refine Set.Finite.subset (Set.finite_Iic (N, N)) ?_
      intro p hp
      simp only [Function.mem_support] at hp
      by_contra hnot
      apply hp
      have hgt : N < p.1 ∨ N < p.2 := by
        simp only [Set.mem_Iic, Prod.le_def, not_and_or, not_le] at hnot
        exact hnot
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqle : q.1 + q.2 ≤ N := Finset.le_sup (f := fun r : ℕ × ℕ => r.1 + r.2) hq
      have hdeg : (Finsupp.weight (1 : Fin 2 → ℕ)) (Finsupp.equivFunOnFinite.symm ![q.1, q.2]) ≠
          p.1 + p.2 := by
        have hsum : (Finsupp.weight (1 : Fin 2 → ℕ)) (Finsupp.equivFunOnFinite.symm ![q.1, q.2]) =
            q.1 + q.2 := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
          simp
        rw [hsum]
        omega
      have hzero : ((linChange g) (MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2)).coeff
          (Finsupp.equivFunOnFinite.symm ![q.1, q.2]) = 0 := by
        by_contra hne
        exact hdeg ((linChange_isHomogeneous_monomial g p.1 p.2) hne)
      rw [hzero, zero_mul])

lemma sl2DualFun_apply {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A)
    (μ : DualPoly A) (i j : ℕ) :
    sl2DualFun g μ (i, j) =
      polyPair (linChange g (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) μ := rfl

lemma polyPair_add_left {A : Type u} [CommRing A] (f1 f2 : MvPolynomial (Fin 2) A)
    (μ : DualPoly A) :
    polyPair (f1 + f2) μ = polyPair f1 μ + polyPair f2 μ := by
  simp only [polyPair, MvPolynomial.coeff_add, add_mul, Finset.sum_add_distrib]

lemma polyPair_smul_left {A : Type u} [CommRing A] (c : A) (f : MvPolynomial (Fin 2) A)
    (μ : DualPoly A) :
    polyPair (MvPolynomial.C c * f) μ = c * polyPair f μ := by
  simp only [polyPair, MvPolynomial.coeff_C_mul, mul_assoc, Finset.mul_sum]

lemma polyPair_monomial {A : Type u} [CommRing A] (i j : ℕ) (μ : DualPoly A) :
    polyPair (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) μ = μ (i, j) := by
  classical
  simp only [polyPair]
  have hterm : ∀ p ∈ μ.support,
      (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j : MvPolynomial (Fin 2) A).coeff
        (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * μ p =
      if p = (i, j) then μ (i, j) else 0 := by
    intro p _
    have hmon : (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j : MvPolynomial (Fin 2) A) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![i, j]) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases h2 : p = (i, j)
    · subst h2; simp
    · rw [if_neg h2, if_neg]
      · simp
      · intro h1
        apply h2
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
        simp at h0 h1'
        exact Prod.ext h0.symm h1'.symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

lemma polyPair_sl2DualFun {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A)
    (f : MvPolynomial (Fin 2) A) (μ : DualPoly A) :
    polyPair f (sl2DualFun g μ) = polyPair (linChange g f) μ := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon : MvPolynomial.monomial d c =
        MvPolynomial.C c * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
    rw [hmon, polyPair_smul_left, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, polyPair_smul_left, polyPair_monomial, sl2DualFun_apply]
  | add f1 f2 ih1 ih2 =>
    rw [polyPair_add_left, map_add, polyPair_add_left, ih1, ih2]

lemma sl2DualFun_one {A : Type u} [CommRing A] (μ : DualPoly A) :
    sl2DualFun (1 : Matrix (Fin 2) (Fin 2) A) μ = μ := by
  ext ⟨i, j⟩
  rw [sl2DualFun_apply, linChange_one, AlgHom.id_apply, polyPair_monomial]

lemma sl2DualFun_mul {A : Type u} [CommRing A] (h g : Matrix (Fin 2) (Fin 2) A)
    (μ : DualPoly A) :
    sl2DualFun h (sl2DualFun g μ) = sl2DualFun (h * g) μ := by
  ext ⟨i, j⟩
  rw [sl2DualFun_apply, polyPair_sl2DualFun, ← AlgHom.comp_apply, ← linChange_mul,
    sl2DualFun_apply]

lemma polyPair_zero_right {A : Type u} [CommRing A] (f : MvPolynomial (Fin 2) A) :
    polyPair f (0 : DualPoly A) = 0 := by
  simp [polyPair]

lemma polyPair_add_right {A : Type u} [CommRing A] (f : MvPolynomial (Fin 2) A)
    (μ ν : DualPoly A) :
    polyPair f (μ + ν) = polyPair f μ + polyPair f ν := by
  classical
  simp only [polyPair]
  have h1 : ∑ p ∈ μ.support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * μ p =
      ∑ p ∈ μ.support ∪ ν.support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * μ p := by
    refine Finset.sum_subset Finset.subset_union_left fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp hp, mul_zero]
  have h2 : ∑ p ∈ ν.support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * ν p =
      ∑ p ∈ μ.support ∪ ν.support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * ν p := by
    refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp hp, mul_zero]
  have h3 : ∑ p ∈ (μ + ν).support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * (μ + ν) p =
      ∑ p ∈ μ.support ∪ ν.support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * (μ + ν) p := by
    refine Finset.sum_subset Finsupp.support_add fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp hp, mul_zero]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [mul_add]

lemma polyPair_smul_right {A : Type u} [CommRing A] (c : A) (f : MvPolynomial (Fin 2) A)
    (μ : DualPoly A) :
    polyPair f (c • μ) = c * polyPair f μ := by
  classical
  simp only [polyPair, Finset.mul_sum]
  have h1 : ∑ p ∈ (c • μ).support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * (c • μ) p =
      ∑ p ∈ μ.support, f.coeff (Finsupp.equivFunOnFinite.symm ![p.1, p.2]) * (c • μ) p := by
    refine Finset.sum_subset Finsupp.support_smul fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp hp, mul_zero]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma polyPair_single_right {A : Type u} [CommRing A] (f : MvPolynomial (Fin 2) A)
    (i j : ℕ) (c : A) :
    polyPair f (Finsupp.single (i, j) c) =
      f.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) * c := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [polyPair]
  · simp [polyPair, Finsupp.support_single, hc]

def sl2Dual {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) :
    DualPoly A →ₗ[A] DualPoly A where
  toFun := sl2DualFun g
  map_add' μ ν := by
    ext ⟨i, j⟩
    simp only [Finsupp.coe_add, Pi.add_apply, sl2DualFun_apply, polyPair_add_right]
  map_smul' c μ := by
    ext ⟨i, j⟩
    simp only [RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      sl2DualFun_apply, polyPair_smul_right]

def dualShift0 (A : Type u) [CommRing A] : DualPoly A →ₗ[A] DualPoly A :=
  Finsupp.lsum A fun p =>
    if p.1 = 0 then 0 else Finsupp.lsingle (p.1 - 1, p.2)

def dualShift1 (A : Type u) [CommRing A] : DualPoly A →ₗ[A] DualPoly A :=
  Finsupp.lsum A fun p =>
    if p.2 = 0 then 0 else Finsupp.lsingle (p.1, p.2 - 1)

lemma dualShift0_single {A : Type u} [CommRing A] (i j : ℕ) (c : A) :
    dualShift0 A (Finsupp.single (i, j) c) =
      if i = 0 then 0 else Finsupp.single (i - 1, j) c := by
  simp only [dualShift0, Finsupp.lsum_single]
  split_ifs <;> simp

lemma dualShift1_single {A : Type u} [CommRing A] (i j : ℕ) (c : A) :
    dualShift1 A (Finsupp.single (i, j) c) =
      if j = 0 then 0 else Finsupp.single (i, j - 1) c := by
  simp only [dualShift1, Finsupp.lsum_single]
  split_ifs <;> simp

lemma polyPair_mul_X0 {A : Type u} [CommRing A] (f : MvPolynomial (Fin 2) A) (μ : DualPoly A) :
    polyPair (f * MvPolynomial.X 0) μ = polyPair f (dualShift0 A μ) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp [polyPair_zero_right]
  | add μ1 μ2 ih1 ih2 => rw [polyPair_add_right, map_add, polyPair_add_right, ih1, ih2]
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [polyPair_single_right, dualShift0_single]
    have hcoeff : (f * MvPolynomial.X (0 : Fin 2)).coeff (Finsupp.equivFunOnFinite.symm ![i, j]) =
        if i = 0 then 0 else f.coeff (Finsupp.equivFunOnFinite.symm ![i - 1, j]) := by
      rw [MvPolynomial.coeff_mul_X']
      by_cases hi : i = 0
      · subst hi
        rw [if_pos rfl, if_neg]
        simp
      · rw [if_neg hi, if_pos]
        · congr 1
          ext k
          fin_cases k <;> simp
        · simp [hi]
    rw [hcoeff]
    by_cases hi : i = 0
    · simp [hi, polyPair_zero_right]
    · simp [hi, polyPair_single_right]

lemma polyPair_mul_X1 {A : Type u} [CommRing A] (f : MvPolynomial (Fin 2) A) (μ : DualPoly A) :
    polyPair (f * MvPolynomial.X 1) μ = polyPair f (dualShift1 A μ) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp [polyPair_zero_right]
  | add μ1 μ2 ih1 ih2 => rw [polyPair_add_right, map_add, polyPair_add_right, ih1, ih2]
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [polyPair_single_right, dualShift1_single]
    have hcoeff : (f * MvPolynomial.X (1 : Fin 2)).coeff (Finsupp.equivFunOnFinite.symm ![i, j]) =
        if j = 0 then 0 else f.coeff (Finsupp.equivFunOnFinite.symm ![i, j - 1]) := by
      rw [MvPolynomial.coeff_mul_X']
      by_cases hj : j = 0
      · subst hj
        rw [if_pos rfl, if_neg]
        simp
      · rw [if_neg hj, if_pos]
        · congr 1
          ext k
          fin_cases k <;> simp
        · simp [hj]
    rw [hcoeff]
    by_cases hj : j = 0
    · simp [hj, polyPair_zero_right]
    · simp [hj, polyPair_single_right]

abbrev sl2Inv {A : Type*} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) A :=
  !![g 1 1, -g 0 1; -g 1 0, g 0 0]

lemma sl2Inv_mul {A : Type*} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) (hg : g.det = 1) :
    sl2Inv g * g = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hdet
  · ring
  · ring
  · linear_combination hdet

lemma mul_sl2Inv {A : Type*} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A) (hg : g.det = 1) :
    g * sl2Inv g = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by simpa [Matrix.det_fin_two] using hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hdet
  · ring
  · ring
  · linear_combination hdet

lemma sl2Dual_dualShift0 {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A)
    (hg : g.det = 1) (μ : DualPoly A) :
    sl2Dual g (dualShift0 A μ) =
      sl2Inv g 0 0 • dualShift0 A (sl2Dual g μ) + sl2Inv g 0 1 • dualShift1 A (sl2Dual g μ) := by
  let s00 : A := sl2Inv g 0 0
  let s01 : A := sl2Inv g 0 1
  have hX0 : linChange g (MvPolynomial.C s00 * MvPolynomial.X 0 +
      MvPolynomial.C s01 * MvPolynomial.X 1) = MvPolynomial.X 0 := by
    have hcomp := congrArg (fun φ => φ (MvPolynomial.X 0)) (linChange_mul (sl2Inv g) g)
    rw [sl2Inv_mul g hg, linChange_one, AlgHom.id_apply, AlgHom.comp_apply, linChange_X0] at hcomp
    exact hcomp.symm
  ext ⟨i, j⟩
  change sl2DualFun g (dualShift0 A μ) (i, j) =
    s00 * (dualShift0 A (sl2Dual g μ)) (i, j) + s01 * (dualShift1 A (sl2Dual g μ)) (i, j)
  rw [sl2DualFun_apply, ← polyPair_mul_X0]
  have hprod : linChange g (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) * MvPolynomial.X 0 =
      linChange g (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j *
        (MvPolynomial.C s00 * MvPolynomial.X 0 + MvPolynomial.C s01 * MvPolynomial.X 1)) := by
    symm
    rw [map_mul, hX0]
  rw [hprod, ← polyPair_sl2DualFun, mul_add, polyPair_add_left]
  have h1 : (MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X 1 ^ j) * (MvPolynomial.C s00 * MvPolynomial.X 0) =
      MvPolynomial.C s00 * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 0) := by ring
  have h2 : (MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X 1 ^ j) * (MvPolynomial.C s01 * MvPolynomial.X 1) =
      MvPolynomial.C s01 * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 1) := by ring
  rw [show polyPair (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * (MvPolynomial.C s00 * MvPolynomial.X 0))
        (sl2DualFun g μ) =
      polyPair (MvPolynomial.C s00 * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 0))
        (sl2DualFun g μ) from congrArg (fun p => polyPair p (sl2DualFun g μ)) h1,
    show polyPair (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * (MvPolynomial.C s01 * MvPolynomial.X 1))
        (sl2DualFun g μ) =
      polyPair (MvPolynomial.C s01 * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 1))
        (sl2DualFun g μ) from congrArg (fun p => polyPair p (sl2DualFun g μ)) h2,
    polyPair_smul_left, polyPair_smul_left, polyPair_mul_X0, polyPair_mul_X1,
    polyPair_monomial, polyPair_monomial]
  rfl

lemma sl2Dual_dualShift1 {A : Type u} [CommRing A] (g : Matrix (Fin 2) (Fin 2) A)
    (hg : g.det = 1) (μ : DualPoly A) :
    sl2Dual g (dualShift1 A μ) =
      sl2Inv g 1 0 • dualShift0 A (sl2Dual g μ) + sl2Inv g 1 1 • dualShift1 A (sl2Dual g μ) := by
  let s10 : A := sl2Inv g 1 0
  let s11 : A := sl2Inv g 1 1
  have hX1 : linChange g (MvPolynomial.C s10 * MvPolynomial.X 0 +
      MvPolynomial.C s11 * MvPolynomial.X 1) = MvPolynomial.X 1 := by
    have hcomp := congrArg (fun φ => φ (MvPolynomial.X 1)) (linChange_mul (sl2Inv g) g)
    rw [sl2Inv_mul g hg, linChange_one, AlgHom.id_apply, AlgHom.comp_apply, linChange_X1] at hcomp
    exact hcomp.symm
  ext ⟨i, j⟩
  change sl2DualFun g (dualShift1 A μ) (i, j) =
    s10 * (dualShift0 A (sl2Dual g μ)) (i, j) + s11 * (dualShift1 A (sl2Dual g μ)) (i, j)
  rw [sl2DualFun_apply, ← polyPair_mul_X1]
  have hprod : linChange g (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) * MvPolynomial.X 1 =
      linChange g (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j *
        (MvPolynomial.C s10 * MvPolynomial.X 0 + MvPolynomial.C s11 * MvPolynomial.X 1)) := by
    symm
    rw [map_mul, hX1]
  rw [hprod, ← polyPair_sl2DualFun, mul_add, polyPair_add_left]
  have h1 : (MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X 1 ^ j) * (MvPolynomial.C s10 * MvPolynomial.X 0) =
      MvPolynomial.C s10 * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 0) := by ring
  have h2 : (MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X 1 ^ j) * (MvPolynomial.C s11 * MvPolynomial.X 1) =
      MvPolynomial.C s11 * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 1) := by ring
  rw [show polyPair (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * (MvPolynomial.C s10 * MvPolynomial.X 0))
        (sl2DualFun g μ) =
      polyPair (MvPolynomial.C s10 * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 0))
        (sl2DualFun g μ) from congrArg (fun p => polyPair p (sl2DualFun g μ)) h1,
    show polyPair (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * (MvPolynomial.C s11 * MvPolynomial.X 1))
        (sl2DualFun g μ) =
      polyPair (MvPolynomial.C s11 * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j * MvPolynomial.X 1))
        (sl2DualFun g μ) from congrArg (fun p => polyPair p (sl2DualFun g μ)) h2,
    polyPair_smul_left, polyPair_smul_left, polyPair_mul_X0, polyPair_mul_X1,
    polyPair_monomial, polyPair_monomial]
  rfl

-- Base change of M0 along any ring hom φ : RU ->+* A, as a ModuleCat A object.
def FiberM0 {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) : ModuleCat.{u} A :=
  letI : Algebra RU.{u} A := φ.hom.toAlgebra
  ModuleCat.of A (A ⊗[RU.{u}] M0.{u})

def fiberTmul {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (a : A) (m : M0.{u}) : FiberM0 φ :=
  letI : Algebra RU.{u} A := φ.hom.toAlgebra
  (a ⊗ₜ[RU.{u}] m : A ⊗[RU.{u}] M0.{u})

lemma fiberTmul_smul_left {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (a b : A) (m : M0.{u}) :
    a • fiberTmul φ b m = fiberTmul φ (a * b) m := by
  let : Algebra RU.{u} A := φ.hom.toAlgebra
  exact TensorProduct.smul_tmul' a b m

lemma fiberTmul_smul_RU {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (a : A) (r : RU.{u}) (m : M0.{u}) :
    fiberTmul φ (a * φ.hom r) m = fiberTmul φ a (r • m) := by
  let : Algebra RU.{u} A := φ.hom.toAlgebra
  have h1 : (a * φ.hom r : A) = r • a := by
    change a * φ.hom r = φ.hom r * a
    exact mul_comm _ _
  change (a * φ.hom r) ⊗ₜ[RU.{u}] m = a ⊗ₜ[RU.{u}] (r • m)
  rw [h1]
  exact TensorProduct.smul_tmul r a m

lemma fiberTmul_add_right {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (a : A) (m1 m2 : M0.{u}) :
    fiberTmul φ a (m1 + m2) = fiberTmul φ a m1 + fiberTmul φ a m2 := by
  let : Algebra RU.{u} A := φ.hom.toAlgebra
  exact TensorProduct.tmul_add a m1 m2

lemma fiberTmul_zero_right {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (a : A) :
    fiberTmul φ a 0 = 0 := by
  let : Algebra RU.{u} A := φ.hom.toAlgebra
  exact TensorProduct.tmul_zero M0.{u} a

lemma fiber_induction {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) {P : FiberM0 φ → Prop}
    (h0 : P 0) (htmul : ∀ a m, P (fiberTmul φ a m)) (hadd : ∀ x y, P x → P y → P (x + y))
    (x : FiberM0 φ) : P x := by
  let : Algebra RU.{u} A := φ.hom.toAlgebra
  exact TensorProduct.induction_on x h0 htmul hadd

def fiberLift {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (N : ModuleCat.{u} A)
    (f : M0.{u} → N) (hadd : ∀ m1 m2, f (m1 + m2) = f m1 + f m2)
    (hsmul : ∀ (r : RU.{u}) (m : M0.{u}), f (r • m) = φ.hom r • f m) :
    FiberM0 φ ⟶ N := by
  letI : Algebra RU.{u} A := φ.hom.toAlgebra
  letI : Module RU.{u} N := Module.compHom N φ.hom
  let fRU : M0.{u} →ₗ[RU.{u}] N :=
    { toFun := f
      map_add' := hadd
      map_smul' := fun r m => hsmul r m }
  let bilin : A →ₗ[RU.{u}] M0.{u} →ₗ[RU.{u}] N :=
    { toFun := fun a =>
        { toFun := fun m => a • f m
          map_add' := fun m1 m2 => by rw [hadd, smul_add]
          map_smul' := fun r m => by
            change a • f (r • m) = φ.hom r • (a • f m)
            rw [hsmul, smul_comm] }
      map_add' := fun a1 a2 => by ext m; exact add_smul a1 a2 (f m)
      map_smul' := fun r a => by
        ext m
        change (φ.hom r * a) • f m = φ.hom r • (a • f m)
        rw [mul_smul] }
  let linRU : (A ⊗[RU.{u}] M0.{u}) →ₗ[RU.{u}] N := TensorProduct.lift bilin
  let linA : (A ⊗[RU.{u}] M0.{u}) →ₗ[A] N :=
    { toFun := linRU
      map_add' := linRU.map_add
      map_smul' := fun a x => by
        induction x using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul b m =>
          change linRU ((a * b) ⊗ₜ[RU.{u}] m) = a • linRU (b ⊗ₜ[RU.{u}] m)
          simp [linRU, bilin, mul_smul]
        | add x1 x2 h1 h2 => rw [smul_add, map_add, h1, h2, map_add, smul_add] }
  exact ModuleCat.ofHom (show FiberM0 φ →ₗ[A] N from linA)

lemma fiberLift_tmul {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (N : ModuleCat.{u} A)
    (f : M0.{u} → N) (hadd : ∀ m1 m2, f (m1 + m2) = f m1 + f m2)
    (hsmul : ∀ (r : RU.{u}) (m : M0.{u}), f (r • m) = φ.hom r • f m) (a : A) (m : M0.{u}) :
    fiberLift φ N f hadd hsmul (fiberTmul φ a m) = a • f m := rfl

def dualToFiber {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) : DualPoly A →ₗ[A] FiberM0 φ :=
  Finsupp.lsum A fun p =>
    LinearMap.toSpanSingleton A (FiberM0 φ) (fiberTmul φ 1 (Finsupp.single p 1))

lemma dualToFiber_single {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (p : ℕ × ℕ) (a : A) :
    dualToFiber φ (Finsupp.single p a) = fiberTmul φ a (Finsupp.single p 1) := by
  simp only [dualToFiber, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  rw [fiberTmul_smul_left, mul_one]

lemma dualToFiber_dualShift0 {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (μ : DualPoly A) :
    dualToFiber φ (dualShift0 A μ) = φ.hom X0 • dualToFiber φ μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ1 μ2 ih1 ih2 => rw [map_add, map_add, map_add, smul_add, ih1, ih2]
  | single p a =>
    rcases p with ⟨i, j⟩
    rw [dualShift0_single, dualToFiber_single, fiberTmul_smul_left, mul_comm, fiberTmul_smul_RU,
      X0_smul_M0, shift0_single]
    by_cases hi : i = 0
    · simp [hi, fiberTmul_zero_right]
    · simp [hi, dualToFiber_single]

lemma dualToFiber_dualShift1 {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (μ : DualPoly A) :
    dualToFiber φ (dualShift1 A μ) = φ.hom X1 • dualToFiber φ μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ1 μ2 ih1 ih2 => rw [map_add, map_add, map_add, smul_add, ih1, ih2]
  | single p a =>
    rcases p with ⟨i, j⟩
    rw [dualShift1_single, dualToFiber_single, fiberTmul_smul_left, mul_comm, fiberTmul_smul_RU,
      X1_smul_M0, shift1_single]
    by_cases hj : j = 0
    · simp [hj, fiberTmul_zero_right]
    · simp [hj, dualToFiber_single]

def liftM0ToDual {A : Type u} [CommRing A] (φ : RU.{u} →+* A) (m : M0.{u}) : DualPoly A :=
  m.mapRange (fun c => φ (MvPolynomial.C c)) (by simp)

lemma liftM0ToDual_add {A : Type u} [CommRing A] (φ : RU.{u} →+* A) (u v : M0.{u}) :
    liftM0ToDual φ (u + v) = liftM0ToDual φ u + liftM0ToDual φ v :=
  Finsupp.mapRange_add (fun _ _ => by rw [map_add, map_add]) u v

lemma liftM0ToDual_single {A : Type u} [CommRing A] (φ : RU.{u} →+* A) (p : ℕ × ℕ) (c : Q.{u}) :
    liftM0ToDual φ (Finsupp.single p c) = Finsupp.single p (φ (MvPolynomial.C c)) := by
  simp [liftM0ToDual]

lemma liftM0ToDual_shift0 {A : Type u} [CommRing A] (φ : RU.{u} →+* A) (m : M0.{u}) :
    liftM0ToDual φ (shift0 m) = dualShift0 A (liftM0ToDual φ m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [liftM0ToDual]
  | add m1 m2 ih1 ih2 =>
    rw [map_add, liftM0ToDual_add, liftM0ToDual_add, map_add, ih1, ih2]
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [shift0_single, liftM0ToDual_single, dualShift0_single]
    by_cases hi : i = 0
    · simp [hi, liftM0ToDual]
    · simp [hi, liftM0ToDual_single]

lemma liftM0ToDual_shift1 {A : Type u} [CommRing A] (φ : RU.{u} →+* A) (m : M0.{u}) :
    liftM0ToDual φ (shift1 m) = dualShift1 A (liftM0ToDual φ m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [liftM0ToDual]
  | add m1 m2 ih1 ih2 =>
    rw [map_add, liftM0ToDual_add, liftM0ToDual_add, map_add, ih1, ih2]
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [shift1_single, liftM0ToDual_single, dualShift1_single]
    by_cases hj : j = 0
    · simp [hj, liftM0ToDual]
    · simp [hj, liftM0ToDual_single]

lemma dualToFiber_liftM0ToDual {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) (m : M0.{u}) :
    dualToFiber φ (liftM0ToDual φ.hom m) = fiberTmul φ 1 m := by
  induction m using Finsupp.induction_linear with
  | zero => simp [liftM0ToDual, fiberTmul_zero_right]
  | add m1 m2 ih1 ih2 =>
    rw [liftM0ToDual_add, map_add, ih1, ih2, fiberTmul_add_right]
  | single p c =>
    rw [liftM0ToDual_single, dualToFiber_single, ← one_mul (φ.hom (MvPolynomial.C c)),
      fiberTmul_smul_RU]
    congr 1
    rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

def sl2ActMap {A : CommRingCat.{u}} (g : Matrix (Fin 2) (Fin 2) A) (hg : g.det = 1)
    (φ φ' : RUObj.{u} ⟶ A)
    (hxy : g *ᵥ ![φ.hom X0, φ.hom X1] = ![φ'.hom X0, φ'.hom X1]) :
    FiberM0 φ ⟶ FiberM0 φ' := by
  have hxy0 : sl2Inv g 0 0 * φ'.hom X0 + sl2Inv g 0 1 * φ'.hom X1 = φ.hom X0 := by
    have h := congrArg (fun v => (sl2Inv g *ᵥ v) 0) hxy
    rw [Matrix.mulVec_mulVec, sl2Inv_mul g hg, Matrix.one_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm
  have hxy1 : sl2Inv g 1 0 * φ'.hom X0 + sl2Inv g 1 1 * φ'.hom X1 = φ.hom X1 := by
    have h := congrArg (fun v => (sl2Inv g *ᵥ v) 1) hxy
    rw [Matrix.mulVec_mulVec, sl2Inv_mul g hg, Matrix.one_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm
  refine fiberLift φ (FiberM0 φ') (fun m => dualToFiber φ' (sl2Dual g (liftM0ToDual φ.hom m)))
    (fun m1 m2 => by rw [liftM0ToDual_add, map_add, map_add]) (fun r m => ?_)
  induction r using MvPolynomial.induction_on with
  | C c =>
    have hcm : (MvPolynomial.C c : RU.{u}) • m = c • m := by
      rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
    rw [hcm]
    have hlift : liftM0ToDual φ.hom (c • m) = φ.hom (MvPolynomial.C c) • liftM0ToDual φ.hom m := by
      ext p
      simp only [liftM0ToDual, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← map_mul, ← map_mul]
    rw [hlift, map_smul, map_smul]
  | add r1 r2 ih1 ih2 =>
    rw [add_smul, liftM0ToDual_add, map_add, map_add, ih1, ih2, map_add, add_smul]
  | mul_X r i ih =>
    rw [mul_comm, mul_smul]
    fin_cases i
    · change dualToFiber φ' (sl2Dual g (liftM0ToDual φ.hom (X0 • (r • m)))) =
        φ.hom (X0 * r) • dualToFiber φ' (sl2Dual g (liftM0ToDual φ.hom m))
      rw [X0_smul_M0, liftM0ToDual_shift0, sl2Dual_dualShift0 g hg, map_add, map_smul,
        map_smul, dualToFiber_dualShift0, dualToFiber_dualShift1, ← mul_smul, ← mul_smul,
        ← add_smul, hxy0, ih, map_mul, mul_smul]
    · change dualToFiber φ' (sl2Dual g (liftM0ToDual φ.hom (X1 • (r • m)))) =
        φ.hom (X1 * r) • dualToFiber φ' (sl2Dual g (liftM0ToDual φ.hom m))
      rw [X1_smul_M0, liftM0ToDual_shift1, sl2Dual_dualShift1 g hg, map_add, map_smul,
        map_smul, dualToFiber_dualShift0, dualToFiber_dualShift1, ← mul_smul, ← mul_smul,
        ← add_smul, hxy1, ih, map_mul, mul_smul]

lemma sl2ActMap_tmul {A : CommRingCat.{u}} (g : Matrix (Fin 2) (Fin 2) A) (hg : g.det = 1)
    (φ φ' : RUObj.{u} ⟶ A)
    (hxy : g *ᵥ ![φ.hom X0, φ.hom X1] = ![φ'.hom X0, φ'.hom X1]) (a : A) (m : M0.{u}) :
    sl2ActMap g hg φ φ' hxy (fiberTmul φ a m) =
      a • dualToFiber φ' (sl2Dual g (liftM0ToDual φ.hom m)) :=
  rfl

lemma sl2ActMap_one {A : CommRingCat.{u}} (φ : RUObj.{u} ⟶ A) :
    sl2ActMap (1 : Matrix (Fin 2) (Fin 2) A) Matrix.det_one φ φ (Matrix.one_mulVec _) =
      𝟙 (FiberM0 φ) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine fiber_induction φ (P := fun z => sl2ActMap 1 Matrix.det_one φ φ (Matrix.one_mulVec _) z = z)
    (by rw [map_zero]) (fun a m => ?_) (fun x1 x2 h1 h2 => ?_) x
  · rw [sl2ActMap_tmul]
    change a • dualToFiber φ (sl2DualFun 1 (liftM0ToDual φ.hom m)) = fiberTmul φ a m
    rw [sl2DualFun_one, dualToFiber_liftM0ToDual, fiberTmul_smul_left, mul_one]
  · rw [map_add, h1, h2]

lemma sl2ActMap_comp_dualToFiber {A : CommRingCat.{u}} (g : Matrix (Fin 2) (Fin 2) A)
    (hg : g.det = 1) (φ φ' : RUObj.{u} ⟶ A)
    (hxy : g *ᵥ ![φ.hom X0, φ.hom X1] = ![φ'.hom X0, φ'.hom X1]) (μ : DualPoly A) :
    sl2ActMap g hg φ φ' hxy (dualToFiber φ μ) = dualToFiber φ' (sl2Dual g μ) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ1 μ2 ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]
  | single p a =>
    rw [dualToFiber_single, sl2ActMap_tmul, liftM0ToDual_single, map_one, map_one]
    have hsmul : Finsupp.single p a = a • Finsupp.single p (1 : A) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul]

lemma sl2ActMap_mul {A : CommRingCat.{u}} (h g : Matrix (Fin 2) (Fin 2) A)
    (hh : h.det = 1) (hg : g.det = 1) (φ φ' φ'' : RUObj.{u} ⟶ A)
    (hxy1 : g *ᵥ ![φ.hom X0, φ.hom X1] = ![φ'.hom X0, φ'.hom X1])
    (hxy2 : h *ᵥ ![φ'.hom X0, φ'.hom X1] = ![φ''.hom X0, φ''.hom X1]) :
    sl2ActMap g hg φ φ' hxy1 ≫ sl2ActMap h hh φ' φ'' hxy2 =
      sl2ActMap (h * g) (by rw [Matrix.det_mul, hh, hg, mul_one]) φ φ''
        (by rw [← Matrix.mulVec_mulVec, hxy1, hxy2]) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine fiber_induction φ (P := fun z =>
    sl2ActMap h hh φ' φ'' hxy2 (sl2ActMap g hg φ φ' hxy1 z) =
      sl2ActMap (h * g) (by rw [Matrix.det_mul, hh, hg, mul_one]) φ φ''
        (by rw [← Matrix.mulVec_mulVec, hxy1, hxy2]) z)
    (by rw [map_zero, map_zero, map_zero]) (fun a m => ?_) (fun x1 x2 h1 h2 => ?_) x
  · rw [sl2ActMap_tmul, map_smul, sl2ActMap_comp_dualToFiber, sl2ActMap_tmul]
    congr 2
    exact sl2DualFun_mul h g (liftM0ToDual φ.hom m)
  · rw [map_add, map_add, map_add, h1, h2]

-- Base change map between fibers of M0 along a ring hom f : A -> B
def fiberBaseChange {A B : CommRingCat.{u}} (f : A ⟶ B) (φ : RUObj.{u} ⟶ A) :
    FiberM0 φ ⟶ (ModuleCat.restrictScalars f.hom).obj (FiberM0 (φ ≫ f)) :=
  fiberLift φ ((ModuleCat.restrictScalars f.hom).obj (FiberM0 (φ ≫ f)))
    (fun m => fiberTmul (φ ≫ f) 1 m)
    (fun m1 m2 => fiberTmul_add_right (φ ≫ f) 1 m1 m2)
    (fun r m => by
      change fiberTmul (φ ≫ f) 1 (r • m) = f.hom (φ.hom r) • fiberTmul (φ ≫ f) 1 m
      rw [fiberTmul_smul_left, mul_one, ← one_mul (f.hom (φ.hom r))]
      exact (fiberTmul_smul_RU (φ ≫ f) 1 r m).symm)

lemma fiberBaseChange_tmul {A B : CommRingCat.{u}} (f : A ⟶ B) (φ : RUObj.{u} ⟶ A)
    (a : A) (m : M0.{u}) :
    fiberBaseChange f φ (fiberTmul φ a m) = fiberTmul (φ ≫ f) (f.hom a) m := by
  change f.hom a • fiberTmul (φ ≫ f) 1 m = fiberTmul (φ ≫ f) (f.hom a) m
  rw [fiberTmul_smul_left, mul_one]

lemma fiberBaseChange_cartesian {A B : CommRingCat.{u}} (f : A ⟶ B) (φ : RUObj.{u} ⟶ A) :
    Cartesian f (fiberBaseChange f φ) := by
  let : Algebra RU.{u} A := φ.hom.toAlgebra
  let : Algebra RU.{u} B := (φ ≫ f).hom.toAlgebra
  let : Algebra A B := f.hom.toAlgebra
  let : IsScalarTower RU.{u} A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module A (FiberM0 (φ ≫ f)) := Module.compHom (FiberM0 (φ ≫ f)) f.hom
  let : IsScalarTower A B (FiberM0 (φ ≫ f)) := IsScalarTower.of_compHom A B (FiberM0 (φ ≫ f))
  let e' : B ⊗[A] (A ⊗[RU.{u}] M0.{u}) ≃ₗ[B] (B ⊗[RU.{u}] M0.{u}) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange RU.{u} A B B M0.{u}
  refine IsBaseChange.of_equiv e' fun x => ?_
  change e' (1 ⊗ₜ[A] (x : A ⊗[RU.{u}] M0.{u})) = fiberBaseChange f φ x
  induction (x : A ⊗[RU.{u}] M0.{u}) using TensorProduct.induction_on with
  | zero =>
    rw [TensorProduct.tmul_zero, map_zero]
    exact (map_zero (fiberBaseChange f φ).hom).symm
  | tmul a m =>
    change e' (1 ⊗ₜ[A] (a ⊗ₜ[RU.{u}] m)) = fiberBaseChange f φ (fiberTmul φ a m)
    rw [fiberBaseChange_tmul]
    change e' (1 ⊗ₜ[A] (a ⊗ₜ[RU.{u}] m)) = (f.hom a ⊗ₜ[RU.{u}] m : B ⊗[RU.{u}] M0.{u})
    simp only [e', TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
    have hsm : (a • (1 : B)) = f.hom a := by
      change f.hom a * 1 = f.hom a
      exact mul_one _
    rw [hsm]
  | add x1 x2 h1 h2 =>
    rw [TensorProduct.tmul_add, map_add, h1, h2]
    exact (map_add (fiberBaseChange f φ).hom x1 x2).symm

-- Generic SL_2 algebra over any CommRing R, avoiding nested AddMonoidAlgebra diamonds.
section SL2Generic

variable (R : Type u) [CommRing R]

abbrev SL2Poly : Type u := MvPolynomial (Fin 4) R

def sl2DetRel : SL2Poly R :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1

def sl2DetIdeal : Ideal (SL2Poly R) := Ideal.span ({sl2DetRel R} : Set (SL2Poly R))

abbrev SL2Ring : Type u := SL2Poly R ⧸ sl2DetIdeal R

def sl2A : SL2Ring R := Ideal.Quotient.mk (sl2DetIdeal R) (MvPolynomial.X 0)
def sl2B : SL2Ring R := Ideal.Quotient.mk (sl2DetIdeal R) (MvPolynomial.X 1)
def sl2C : SL2Ring R := Ideal.Quotient.mk (sl2DetIdeal R) (MvPolynomial.X 2)
def sl2D : SL2Ring R := Ideal.Quotient.mk (sl2DetIdeal R) (MvPolynomial.X 3)

lemma sl2DetEq : sl2A R * sl2D R - sl2B R * sl2C R = 1 := by
  have hmem : sl2DetRel R ∈ sl2DetIdeal R := Ideal.subset_span (Set.mem_singleton _)
  have h0 : Ideal.Quotient.mk (sl2DetIdeal R) (sl2DetRel R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  simp only [sl2DetRel, map_sub, map_mul, map_one] at h0
  exact sub_eq_zero.mp h0

set_option maxHeartbeats 800000 in
lemma smooth_algebraMap_SL2Ring : (algebraMap R (SL2Ring R)).Smooth := by
  refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap R (SL2Ring R))
    ({sl2A R, sl2B R} : Set (SL2Ring R)) ?_ ?_
  · rw [Ideal.eq_top_iff_one]
    have h1 : sl2D R * sl2A R + (-sl2C R) * sl2B R = 1 := by
      linear_combination sl2DetEq R
    rw [← h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rintro ⟨r, hr⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · have hu0 : IsUnit (algebraMap (MvPolynomial (Fin 3) R)
          (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R)) (MvPolynomial.X 0)) :=
        IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 0)
      let inv0 : Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) := (hu0.unit⁻¹ : _)
      have hmul0 : algebraMap (MvPolynomial (Fin 3) R)
          (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R)) (MvPolynomial.X 0) * inv0 = 1 :=
        hu0.mul_val_inv
      let fwdPoly : SL2Poly R →ₐ[R] Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) :=
        MvPolynomial.aeval ![algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0),
          algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1),
          algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2),
          (1 + algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)) * inv0]
      let fwdRV : SL2Ring R →ₐ[R] Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) :=
        Ideal.Quotient.liftₐ (sl2DetIdeal R) fwdPoly fun p hp => by
          rw [sl2DetIdeal, Ideal.mem_span_singleton] at hp
          obtain ⟨q, rfl⟩ := hp
          rw [map_mul]
          have hrel : fwdPoly (sl2DetRel R) = 0 := by
            simp only [sl2DetRel, fwdPoly, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            calc
              algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                ((1 + algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                  algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)) * inv0) -
                algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                  algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1
                  = (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) * inv0) *
                    (1 + algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                      algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)) -
                    algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                      algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1 := by ring
              _ = 0 := by rw [hmul0]; ring
          rw [hrel, zero_mul]
      have hfa : fwdRV (sl2A R) = algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) := by
        change fwdPoly (MvPolynomial.X 0) = _; rw [MvPolynomial.aeval_X]; rfl
      have hfb_val : fwdRV (sl2B R) = algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) := by
        change fwdPoly (MvPolynomial.X 1) = _; rw [MvPolynomial.aeval_X]; rfl
      have hfc_val : fwdRV (sl2C R) = algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) := by
        change fwdPoly (MvPolynomial.X 2) = _; rw [MvPolynomial.aeval_X]; rfl
      have hfd_val : fwdRV (sl2D R) =
          (1 + algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)) * inv0 := by
        change fwdPoly (MvPolynomial.X 3) = _; rw [MvPolynomial.aeval_X]; rfl
      let fwd : Localization.Away (sl2A R) →ₐ[R]
          Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) :=
        { toRingHom := IsLocalization.Away.lift (x := sl2A R) (S := Localization.Away (sl2A R))
            (g := fwdRV.toRingHom) (by simpa [hfa] using hu0)
          commutes' := fun c => by
            change IsLocalization.Away.lift (sl2A R) _
              (algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (algebraMap R (SL2Ring R) c)) = _
            rw [IsLocalization.Away.lift_eq]
            exact fwdRV.commutes c }
      have hua : IsUnit (algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2A R)) :=
        IsLocalization.Away.algebraMap_isUnit (sl2A R)
      let bwdP3 : MvPolynomial (Fin 3) R →ₐ[R] Localization.Away (sl2A R) :=
        MvPolynomial.aeval ![algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2A R),
          algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2B R),
          algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2C R)]
      have hbx0 : bwdP3 (MvPolynomial.X 0) =
          algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2A R) := by
        rw [MvPolynomial.aeval_X]; rfl
      have hbx1 : bwdP3 (MvPolynomial.X 1) =
          algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2B R) := by
        rw [MvPolynomial.aeval_X]; rfl
      have hbx2 : bwdP3 (MvPolynomial.X 2) =
          algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2C R) := by
        rw [MvPolynomial.aeval_X]; rfl
      let bwd : Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) →ₐ[R]
          Localization.Away (sl2A R) :=
        { toRingHom := IsLocalization.Away.lift (x := (MvPolynomial.X 0 : MvPolynomial (Fin 3) R))
            (S := Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R))
            (g := bwdP3.toRingHom) (by simpa [hbx0] using hua)
          commutes' := fun c => by
            change IsLocalization.Away.lift (MvPolynomial.X 0) _
              (algebraMap (MvPolynomial (Fin 3) R) _ (algebraMap R (MvPolynomial (Fin 3) R) c)) = _
            rw [IsLocalization.Away.lift_eq]
            exact bwdP3.commutes c }
      have hfwd_eq : ∀ z : SL2Ring R,
          fwd (algebraMap (SL2Ring R) (Localization.Away (sl2A R)) z) = fwdRV z :=
        fun z => IsLocalization.Away.lift_eq (sl2A R) (by simpa [hfa] using hu0) z
      have hbwd_eq : ∀ z : MvPolynomial (Fin 3) R,
          bwd (algebraMap (MvPolynomial (Fin 3) R) _ z) = bwdP3 z :=
        fun z => IsLocalization.Away.lift_eq (MvPolynomial.X 0 : MvPolynomial (Fin 3) R)
          (by simpa [hbx0] using hua) z
      have hfb : fwd.comp bwd = AlgHom.id R _ := by
        apply IsLocalization.algHom_ext (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin 3) R))
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · change fwd (bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0))) =
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0)
          rw [hbwd_eq, hbx0, hfwd_eq, hfa]
        · change fwd (bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1))) =
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1)
          rw [hbwd_eq, hbx1, hfwd_eq, hfb_val]
        · change fwd (bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2))) =
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)
          rw [hbwd_eq, hbx2, hfwd_eq, hfc_val]
      have hbf : bwd.comp fwd = AlgHom.id R (Localization.Away (sl2A R)) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (sl2A R))
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · change bwd (fwd (algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2A R))) =
            algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2A R)
          rw [hfwd_eq, hfa, hbwd_eq, hbx0]
        · change bwd (fwd (algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2B R))) =
            algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2B R)
          rw [hfwd_eq, hfb_val, hbwd_eq, hbx1]
        · change bwd (fwd (algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2C R))) =
            algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2C R)
          rw [hfwd_eq, hfc_val, hbwd_eq, hbx2]
        · change bwd (fwd (algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2D R))) =
            algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2D R)
          rw [hfwd_eq, hfd_val]
          apply hua.mul_left_cancel
          calc
            algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2A R) *
                bwd ((1 + algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                  algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)) * inv0)
                = bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                  ((1 + algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                    algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)) * inv0)) := by
              rw [← hbx0, ← hbwd_eq, ← map_mul]
            _ = bwd ((algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) * inv0) *
                  (1 + algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                    algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2))) := by
              congr 1; ring
            _ = bwd (1 + algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                  algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)) := by
              rw [hmul0, one_mul]
            _ = 1 + algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2B R) *
                algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2C R) := by
              rw [map_add, map_one, map_mul, hbwd_eq, hbwd_eq, hbx1, hbx2]
            _ = algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2A R) *
                algebraMap (SL2Ring R) (Localization.Away (sl2A R)) (sl2D R) := by
              rw [← map_mul, ← map_mul, ← map_one (algebraMap (SL2Ring R) (Localization.Away (sl2A R))),
                ← map_add]
              congr 1
              linear_combination -(sl2DetEq R)
      let e : Localization.Away (sl2A R) ≃ₐ[R]
          Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) :=
        AlgEquiv.ofAlgHom fwd bwd hfb hbf
      have hsmP3 : (algebraMap R (MvPolynomial (Fin 3) R)).Smooth := by
        rw [RingHom.smooth_algebraMap]
        exact ⟨inferInstance, inferInstance⟩
      have hsmL3 : (algebraMap R (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R))).Smooth := by
        have hcomp : algebraMap R (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 3) R)) =
            (algebraMap (MvPolynomial (Fin 3) R) _).comp (algebraMap R (MvPolynomial (Fin 3) R)) :=
          (IsScalarTower.algebraMap_eq R (MvPolynomial (Fin 3) R) _).symm
        rw [hcomp]
        exact RingHom.Smooth.comp hsmP3
          (RingHom.Smooth.holdsForLocalizationAway _ (MvPolynomial.X 0 : MvPolynomial (Fin 3) R))
      have heq : algebraMap R (Localization.Away (sl2A R)) =
          e.symm.toRingHom.comp (algebraMap R _) := by
        ext x; exact (e.symm.commutes x).symm
      rw [show ((algebraMap (SL2Ring R) (Localization.Away (sl2A R))).comp
          (algebraMap R (SL2Ring R))) = algebraMap R (Localization.Away (sl2A R)) from rfl, heq]
      exact RingHom.Smooth.respectsIso.left _ e.symm.toRingEquiv hsmL3
    · have hu1 : IsUnit (algebraMap (MvPolynomial (Fin 3) R)
          (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R)) (MvPolynomial.X 1)) :=
        IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 1)
      let inv1 : Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) := (hu1.unit⁻¹ : _)
      have hmul1 : algebraMap (MvPolynomial (Fin 3) R)
          (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R)) (MvPolynomial.X 1) * inv1 = 1 :=
        hu1.mul_val_inv
      let fwdPoly : SL2Poly R →ₐ[R] Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) :=
        MvPolynomial.aeval ![algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0),
          algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1),
          (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1) * inv1,
          algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)]
      let fwdRV : SL2Ring R →ₐ[R] Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) :=
        Ideal.Quotient.liftₐ (sl2DetIdeal R) fwdPoly fun p hp => by
          rw [sl2DetIdeal, Ideal.mem_span_singleton] at hp
          obtain ⟨q, rfl⟩ := hp
          rw [map_mul]
          have hrel : fwdPoly (sl2DetRel R) = 0 := by
            simp only [sl2DetRel, fwdPoly, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            calc
              algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                  algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) -
                algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                  ((algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                    algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1) * inv1) - 1
                  = algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                      algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) -
                    (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) * inv1) *
                    (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                      algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1) - 1 := by ring
              _ = 0 := by rw [hmul1]; ring
          rw [hrel, zero_mul]
      have hfa : fwdRV (sl2A R) = algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) := by
        change fwdPoly (MvPolynomial.X 0) = _; rw [MvPolynomial.aeval_X]; rfl
      have hfb_val : fwdRV (sl2B R) = algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) := by
        change fwdPoly (MvPolynomial.X 1) = _; rw [MvPolynomial.aeval_X]; rfl
      have hfc_val : fwdRV (sl2C R) =
          (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1) * inv1 := by
        change fwdPoly (MvPolynomial.X 2) = _; rw [MvPolynomial.aeval_X]; rfl
      have hfd_val : fwdRV (sl2D R) = algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) := by
        change fwdPoly (MvPolynomial.X 3) = _; rw [MvPolynomial.aeval_X]; rfl
      let fwd : Localization.Away (sl2B R) →ₐ[R]
          Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) :=
        { toRingHom := IsLocalization.Away.lift (x := sl2B R) (S := Localization.Away (sl2B R))
            (g := fwdRV.toRingHom) (by simpa [hfb_val] using hu1)
          commutes' := fun c => by
            change IsLocalization.Away.lift (sl2B R) _
              (algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (algebraMap R (SL2Ring R) c)) = _
            rw [IsLocalization.Away.lift_eq]
            exact fwdRV.commutes c }
      have hub : IsUnit (algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2B R)) :=
        IsLocalization.Away.algebraMap_isUnit (sl2B R)
      let bwdP3 : MvPolynomial (Fin 3) R →ₐ[R] Localization.Away (sl2B R) :=
        MvPolynomial.aeval ![algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2A R),
          algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2B R),
          algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2D R)]
      have hbx0 : bwdP3 (MvPolynomial.X 0) =
          algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2A R) := by
        rw [MvPolynomial.aeval_X]; rfl
      have hbx1 : bwdP3 (MvPolynomial.X 1) =
          algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2B R) := by
        rw [MvPolynomial.aeval_X]; rfl
      have hbx2 : bwdP3 (MvPolynomial.X 2) =
          algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2D R) := by
        rw [MvPolynomial.aeval_X]; rfl
      let bwd : Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) →ₐ[R]
          Localization.Away (sl2B R) :=
        { toRingHom := IsLocalization.Away.lift (x := (MvPolynomial.X 1 : MvPolynomial (Fin 3) R))
            (S := Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R))
            (g := bwdP3.toRingHom) (by simpa [hbx1] using hub)
          commutes' := fun c => by
            change IsLocalization.Away.lift (MvPolynomial.X 1) _
              (algebraMap (MvPolynomial (Fin 3) R) _ (algebraMap R (MvPolynomial (Fin 3) R) c)) = _
            rw [IsLocalization.Away.lift_eq]
            exact bwdP3.commutes c }
      have hfwd_eq : ∀ z : SL2Ring R,
          fwd (algebraMap (SL2Ring R) (Localization.Away (sl2B R)) z) = fwdRV z :=
        fun z => IsLocalization.Away.lift_eq (sl2B R) (by simpa [hfb_val] using hu1) z
      have hbwd_eq : ∀ z : MvPolynomial (Fin 3) R,
          bwd (algebraMap (MvPolynomial (Fin 3) R) _ z) = bwdP3 z :=
        fun z => IsLocalization.Away.lift_eq (MvPolynomial.X 1 : MvPolynomial (Fin 3) R)
          (by simpa [hbx1] using hub) z
      have hfb : fwd.comp bwd = AlgHom.id R _ := by
        apply IsLocalization.algHom_ext (Submonoid.powers (MvPolynomial.X 1 : MvPolynomial (Fin 3) R))
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · change fwd (bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0))) =
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0)
          rw [hbwd_eq, hbx0, hfwd_eq, hfa]
        · change fwd (bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1))) =
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1)
          rw [hbwd_eq, hbx1, hfwd_eq, hfb_val]
        · change fwd (bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2))) =
            algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2)
          rw [hbwd_eq, hbx2, hfwd_eq, hfd_val]
      have hbf : bwd.comp fwd = AlgHom.id R (Localization.Away (sl2B R)) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (sl2B R))
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · change bwd (fwd (algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2A R))) =
            algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2A R)
          rw [hfwd_eq, hfa, hbwd_eq, hbx0]
        · change bwd (fwd (algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2B R))) =
            algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2B R)
          rw [hfwd_eq, hfb_val, hbwd_eq, hbx1]
        · change bwd (fwd (algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2C R))) =
            algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2C R)
          rw [hfwd_eq, hfc_val]
          apply hub.mul_left_cancel
          calc
            algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2B R) *
                bwd ((algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                  algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1) * inv1)
                = bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) *
                  ((algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                    algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1) * inv1)) := by
              rw [← hbx1, ← hbwd_eq, ← map_mul]
            _ = bwd ((algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 1) * inv1) *
                  (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                    algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1)) := by
              congr 1; ring
            _ = bwd (algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 0) *
                  algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X 2) - 1) := by
              rw [hmul1, one_mul]
            _ = algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2A R) *
                algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2D R) - 1 := by
              rw [map_sub, map_one, map_mul, hbwd_eq, hbwd_eq, hbx0, hbx2]
            _ = algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2B R) *
                algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2C R) := by
              rw [← map_mul, ← map_mul, ← map_one (algebraMap (SL2Ring R) (Localization.Away (sl2B R))),
                ← map_sub]
              congr 1
              linear_combination sl2DetEq R
        · change bwd (fwd (algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2D R))) =
            algebraMap (SL2Ring R) (Localization.Away (sl2B R)) (sl2D R)
          rw [hfwd_eq, hfd_val, hbwd_eq, hbx2]
      let e : Localization.Away (sl2B R) ≃ₐ[R]
          Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) :=
        AlgEquiv.ofAlgHom fwd bwd hfb hbf
      have hsmP3 : (algebraMap R (MvPolynomial (Fin 3) R)).Smooth := by
        rw [RingHom.smooth_algebraMap]
        exact ⟨inferInstance, inferInstance⟩
      have hsmL3 : (algebraMap R (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R))).Smooth := by
        have hcomp : algebraMap R (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 3) R)) =
            (algebraMap (MvPolynomial (Fin 3) R) _).comp (algebraMap R (MvPolynomial (Fin 3) R)) :=
          (IsScalarTower.algebraMap_eq R (MvPolynomial (Fin 3) R) _).symm
        rw [hcomp]
        exact RingHom.Smooth.comp hsmP3
          (RingHom.Smooth.holdsForLocalizationAway _ (MvPolynomial.X 1 : MvPolynomial (Fin 3) R))
      have heq : algebraMap R (Localization.Away (sl2B R)) =
          e.symm.toRingHom.comp (algebraMap R _) := by
        ext x; exact (e.symm.commutes x).symm
      rw [show ((algebraMap (SL2Ring R) (Localization.Away (sl2B R))).comp
          (algebraMap R (SL2Ring R))) = algebraMap R (Localization.Away (sl2B R)) from rfl, heq]
      exact RingHom.Smooth.respectsIso.left _ e.symm.toRingEquiv hsmL3

end SL2Generic

def RURing : Type u := RU.{u}
instance : CommRing RURing.{u} := inferInstanceAs (CommRing RU.{u})
abbrev RV : Type u := SL2Ring RURing.{u}
abbrev RVObj : CommRingCat.{u} := CommRingCat.of RV.{u}
abbrev V : Scheme.{u} := Spec RVObj.{u}

def aRV : RV.{u} := sl2A RURing.{u}
def bRV : RV.{u} := sl2B RURing.{u}
def cRV : RV.{u} := sl2C RURing.{u}
def dRV : RV.{u} := sl2D RURing.{u}

lemma detRV : aRV.{u} * dRV.{u} - bRV.{u} * cRV.{u} = 1 := sl2DetEq RURing.{u}

def ruToRV : RU.{u} →+* RV.{u} := algebraMap RURing.{u} (SL2Ring RURing.{u})

def s_V : V.{u} ⟶ U.{u} := Spec.map (CommRingCat.ofHom ruToRV.{u})

lemma smooth_s_V : Smooth s_V.{u} := by
  rw [s_V, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact smooth_algebraMap_SL2Ring RURing.{u}

def tRVHom : RU.{u} →+* RV.{u} :=
  MvPolynomial.eval₂Hom (ruToRV.{u}.comp MvPolynomial.C)
    ![aRV.{u} * ruToRV.{u} X0 + bRV.{u} * ruToRV.{u} X1,
      cRV.{u} * ruToRV.{u} X0 + dRV.{u} * ruToRV.{u} X1]

def invRVPoly : SL2Poly RURing.{u} →+* RV.{u} :=
  MvPolynomial.eval₂Hom (show RURing.{u} →+* RV.{u} from tRVHom.{u})
    ![dRV.{u}, -bRV.{u}, -cRV.{u}, aRV.{u}]

def invRVHom : RV.{u} →+* RV.{u} :=
  Ideal.Quotient.lift (sl2DetIdeal RURing.{u}) invRVPoly fun p hp => by
    rw [sl2DetIdeal, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul]
    have hrel : invRVPoly (sl2DetRel RURing.{u}) = 0 := by
      simp only [sl2DetRel, map_sub, map_mul, map_one]
      have h0 : invRVPoly (MvPolynomial.X 0) = dRV := by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂_X]; rfl
      have h1 : invRVPoly (MvPolynomial.X 1) = -bRV := by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂_X]; rfl
      have h2 : invRVPoly (MvPolynomial.X 2) = -cRV := by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂_X]; rfl
      have h3 : invRVPoly (MvPolynomial.X 3) = aRV := by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.X 3) = _; rw [MvPolynomial.eval₂_X]; rfl
      rw [h0, h1, h2, h3]
      linear_combination detRV.{u}
    rw [hrel, zero_mul]

lemma invRVHom_a : invRVHom.{u} aRV.{u} = dRV.{u} := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.X 0) = dRV
  rw [MvPolynomial.eval₂_X]; rfl

lemma invRVHom_b : invRVHom.{u} bRV.{u} = -bRV.{u} := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.X 1) = -bRV
  rw [MvPolynomial.eval₂_X]; rfl

lemma invRVHom_c : invRVHom.{u} cRV.{u} = -cRV.{u} := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.X 2) = -cRV
  rw [MvPolynomial.eval₂_X]; rfl

lemma invRVHom_d : invRVHom.{u} dRV.{u} = aRV.{u} := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.X 3) = aRV
  rw [MvPolynomial.eval₂_X]; rfl

lemma invRVHom_ru (r : RU.{u}) : invRVHom.{u} (ruToRV.{u} r) = tRVHom.{u} r := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.C (r : RURing.{u})) = tRVHom r
  rw [MvPolynomial.eval₂_C]

lemma invRVHom_inv : invRVHom.{u}.comp invRVHom.{u} = RingHom.id RV.{u} := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r0
    let r : RU.{u} := r0
    change invRVHom (invRVHom (ruToRV r)) = ruToRV r
    induction r using MvPolynomial.induction_on with
    | C q =>
      rw [invRVHom_ru]
      have ht : tRVHom (MvPolynomial.C q) = ruToRV (MvPolynomial.C q) := by
        simp [tRVHom]
      rw [ht, invRVHom_ru, ht]
    | add r1 r2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | mul_X r i ih =>
      simp only [map_mul, ih]
      congr 1
      fin_cases i
      · change invRVHom (invRVHom (ruToRV X0)) = ruToRV X0
        have hx0 : invRVHom (ruToRV X0) = aRV * ruToRV X0 + bRV * ruToRV X1 := by
          rw [invRVHom_ru]; simp [tRVHom, X0]
        have hx1 : invRVHom (ruToRV X1) = cRV * ruToRV X0 + dRV * ruToRV X1 := by
          rw [invRVHom_ru]; simp [tRVHom, X1]
        rw [hx0, map_add, map_mul, map_mul, invRVHom_a, invRVHom_b, hx0, hx1]
        linear_combination (ruToRV X0) * detRV.{u}
      · change invRVHom (invRVHom (ruToRV X1)) = ruToRV X1
        have hx0 : invRVHom (ruToRV X0) = aRV * ruToRV X0 + bRV * ruToRV X1 := by
          rw [invRVHom_ru]; simp [tRVHom, X0]
        have hx1 : invRVHom (ruToRV X1) = cRV * ruToRV X0 + dRV * ruToRV X1 := by
          rw [invRVHom_ru]; simp [tRVHom, X1]
        rw [hx1, map_add, map_mul, map_mul, invRVHom_c, invRVHom_d, hx0, hx1]
        linear_combination (ruToRV X1) * detRV.{u}
  · intro i
    fin_cases i
    · change invRVHom (invRVHom aRV) = aRV; rw [invRVHom_a, invRVHom_d]
    · change invRVHom (invRVHom bRV) = bRV; rw [invRVHom_b, map_neg, invRVHom_b, neg_neg]
    · change invRVHom (invRVHom cRV) = cRV; rw [invRVHom_c, map_neg, invRVHom_c, neg_neg]
    · change invRVHom (invRVHom dRV) = dRV; rw [invRVHom_d, invRVHom_a]

def t_V : V.{u} ⟶ U.{u} := Spec.map (CommRingCat.ofHom tRVHom.{u})

lemma smooth_t_V : Smooth t_V.{u} := by
  have hcomp : t_V.{u} = Spec.map (CommRingCat.ofHom invRVHom.{u}) ≫ s_V.{u} := by
    rw [t_V, s_V, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (invRVHom_ru r).symm
  rw [hcomp]
  have : IsIso (Spec.map (CommRingCat.ofHom invRVHom.{u})) := by
    refine ⟨⟨Spec.map (CommRingCat.ofHom invRVHom.{u}), ?_, ?_⟩⟩
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; exact CommRingCat.hom_ext invRVHom_inv
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1; exact CommRingCat.hom_ext invRVHom_inv
  have : Smooth (Spec.map (CommRingCat.ofHom invRVHom.{u})) := inferInstance
  have : Smooth s_V.{u} := smooth_s_V
  exact smooth_comp _ _

end

end OMA.S_mo_498817.Counterexample
open OMA.S_mo_498817
namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
universe u
noncomputable section

section CechSplit

variable {R A B D N L P : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]

lemma cech_injective (i : A →ₗ[R] D) (j : B →ₗ[R] D) (q : D →ₗ[R] P)
    (hex : Function.Exact (i.coprod j) q) (hsur : Function.Surjective q)
    (f : N →ₗ[R] L)
    (sA : A ⊗[R] L →ₗ[R] A ⊗[R] N) (sB : B ⊗[R] L →ₗ[R] B ⊗[R] N)
    (sD : D ⊗[R] L →ₗ[R] D ⊗[R] N)
    (hi : ∀ x, sD (i.rTensor L x) = i.rTensor N (sA x))
    (hj : ∀ x, sD (j.rTensor L x) = j.rTensor N (sB x))
    (hs : ∀ x, sD (f.lTensor D x) = x) :
    Function.Injective (f.rTensor P) := by
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  refine (injective_iff_map_eq_zero _).2 ?_
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N hsur x
  have hc : q.rTensor L (f.lTensor D y) = f.lTensor P (q.rTensor N y) := by
    clear hx
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul => rfl
    | add a b h k => simp only [map_add, h, k]
  obtain ⟨z, hz⟩ := (rTensor_exact L hex hsur _).mp (hc.trans hx)
  rw [← hs y, ← hz]
  have hzero : ∀ (w : (A × B) ⊗[R] L),
      q.rTensor N (sD ((i.coprod j).rTensor L w)) = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b h k => simp only [map_add, h, k, add_zero]
    | tmul ab l =>
      obtain ⟨a, b⟩ := ab
      have ha : ∀ v : A ⊗[R] N, q.rTensor N (i.rTensor N v) = 0 := by
        intro v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add a b h k => simp only [map_add, h, k, add_zero]
        | tmul t n =>
          have ht : q (i t) = 0 := (hex _).mpr ⟨(t, 0), by simp⟩
          simp only [LinearMap.rTensor_tmul, ht, TensorProduct.zero_tmul]
      have hb : ∀ v : B ⊗[R] N, q.rTensor N (j.rTensor N v) = 0 := by
        intro v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add a b h k => simp only [map_add, h, k, add_zero]
        | tmul t n =>
          have ht : q (j t) = 0 := (hex _).mpr ⟨(0, t), by simp⟩
          simp only [LinearMap.rTensor_tmul, ht, TensorProduct.zero_tmul]
      have he : (i.coprod j).rTensor L ((a, b) ⊗ₜ[R] l) =
          i.rTensor L (a ⊗ₜ[R] l) + j.rTensor L (b ⊗ₜ[R] l) := by
        simp only [LinearMap.rTensor_tmul, LinearMap.coprod_apply, TensorProduct.add_tmul]
      rw [he, map_add, hi, hj, map_add, ha, hb, add_zero]
  exact hzero z

end CechSplit

section Grid

variable {G : Diagram.{u}} {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

abbrev Pt (G : Diagram.{u}) (A : Type u) [CommRing A] :=
  Point G (CommRingCat.of A)

abbrev Arr (f : R →+* A) (x : Pt G R) (y : Pt G A) :=
  (change G (CommRingCat.ofHom f)).obj x ⟶ y

variable {x : Pt G R} {y : Pt G A} {z : Pt G B}

def push (N : QC G) {f : R →+* A} (a : Arr f x y) (m : N.val x) : N.val y :=
  N.res (CommRingCat.ofHom f) a m

lemma push_zero (N : QC G) {f : R →+* A} (a : Arr f x y) :
    push N a 0 = 0 := map_zero (N.res _ a).hom

lemma push_add (N : QC G) {f : R →+* A} (a : Arr f x y) (m n : N.val x) :
    push N a (m + n) = push N a m + push N a n := map_add (N.res _ a).hom _ _

lemma push_smul (N : QC G) {f : R →+* A} (a : Arr f x y) (r : R) (m : N.val x) :
    push N a (r • m) = f r • push N a m := (N.res _ a).hom.map_smul r m

lemma push_nat {N L : QC G} (h : QCMap N L) {f : R →+* A} (a : Arr f x y) (m : N.val x) :
    h.app y (push N a m) = push L a (h.app x m) := h.naturality _ a m

def fiberEquiv (N : QC G) [Algebra R A] (a : Arr (algebraMap R A) x y) :
    A ⊗[R] N.val x ≃ₗ[A] N.val y := by
  letI : Module R (N.val y) := Module.compHom (N.val y) (algebraMap R A)
  letI : IsScalarTower R A (N.val y) := IsScalarTower.of_compHom R A (N.val y)
  have h : IsBaseChange A (show N.val x →ₗ[R] N.val y from (N.res _ a).hom) :=
    by
      have ht := N.cartesian _ a
      unfold Cartesian at ht
      simp only [CommRingCat.hom_ofHom] at ht
      let bc (α : Algebra R A) (s : letI := α; IsScalarTower R A (N.val y)) :
          (N.val x →ₗ[R] N.val y) → Prop := by
        letI := α
        letI := s
        exact IsBaseChange A
      have he : ∀ (α β : Algebra R A) (s : letI := α; IsScalarTower R A (N.val y))
          (t : letI := β; IsScalarTower R A (N.val y)), α = β → bc α s = bc β t := by
        rintro α β s t rfl
        rfl
      convert! ht using 1
      exact he _ _ _ _ (toAlgebra_algebraMap (R := R) (S := A)).symm
  exact h.equiv

lemma fiberEquiv_tmul (N : QC G) [Algebra R A] (a : Arr (algebraMap R A) x y)
    (c : A) (m : N.val x) : fiberEquiv N a (c ⊗ₜ[R] m) = c • push N a m := rfl

lemma fiberEquiv_one (N : QC G) [Algebra R A] (a : Arr (algebraMap R A) x y)
    (m : N.val x) : fiberEquiv N a (1 ⊗ₜ[R] m) = push N a m := by
  rw [fiberEquiv_tmul, one_smul]

lemma fiberEquiv_nat {N L : QC G} (h : QCMap N L) [Algebra R A]
    (a : Arr (algebraMap R A) x y) (m : A ⊗[R] N.val x) :
    fiberEquiv L a ((h.app x).hom.lTensor A m) = h.app y (fiberEquiv N a m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m n hm hn => simp only [map_add, hm, hn]
  | tmul c m => rw [LinearMap.lTensor_tmul, fiberEquiv_tmul, fiberEquiv_tmul, map_smul, push_nat]

lemma push_induction (N : QC G) [Algebra R A] (a : Arr (algebraMap R A) x y)
    (P : N.val y → Prop) (zero : P 0) (smul : ∀ c : A, ∀ m : N.val x, P (c • push N a m))
    (add : ∀ v w, P v → P w → P (v + w)) (v : N.val y) : P v := by
  obtain ⟨t, rfl⟩ := (fiberEquiv N a).surjective v
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul c m => rw [fiberEquiv_tmul]; exact smul c m
  | add u v h k => rw [map_add]; exact add _ _ h k

end Grid

section Splitting

variable {G : Diagram.{u}} {R K A B : Type u} [CommRing R] [Field K] [CommRing A] [CommRing B]
  {x : Pt G R} {w : Pt G K} {y : Pt G A} {z : Pt G B}
  {N L : QC G}

def transRet [Algebra K A] (a : Arr (algebraMap K A) w y)
    (r : L.val w →ₗ[K] N.val w) : L.val y →ₗ[A] N.val y :=
  (fiberEquiv N a).toLinearMap.comp ((r.baseChange A).comp (fiberEquiv L a).symm.toLinearMap)

lemma transRet_push [Algebra K A] (a : Arr (algebraMap K A) w y)
    (r : L.val w →ₗ[K] N.val w) (m : L.val w) :
    transRet (N := N) (L := L) a r (push L a m) = push N a (r m) := by
  unfold transRet
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← fiberEquiv_one, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, fiberEquiv_one]

lemma transRet_left [Algebra K A] (a : Arr (algebraMap K A) w y) (h : QCMap N L)
    (r : L.val w →ₗ[K] N.val w) (hr : ∀ m, r (h.app w m) = m) (n : N.val y) :
    transRet (N := N) (L := L) a r (h.app y n) = n := by
  refine push_induction N a (fun v => transRet (N := N) (L := L) a r (h.app y v) = v)
    (by simp) ?_ ?_ n
  · intro c m
    rw [map_smul, map_smul, push_nat, transRet_push, hr]
  · intro v v' hv hv'
    rw [map_add, map_add, hv, hv']

lemma transRet_nat [Algebra K A] [Algebra K B]
    (a : Arr (algebraMap K A) w y) (b : Arr (algebraMap K B) w z)
    {f : A →+* B} (u : Arr f y z)
    (hc : ∀ (F : QC G) (m : F.val w), push F u (push F a m) = push F b m)
    (r : L.val w →ₗ[K] N.val w) (m : L.val y) :
    transRet (N := N) (L := L) b r (push L u m) =
      push N u (transRet (N := N) (L := L) a r m) := by
  refine push_induction L a (fun v => transRet (N := N) (L := L) b r (push L u v) =
    push N u (transRet (N := N) (L := L) a r v)) ?_ ?_ ?_ m
  · simp only [push_zero, map_zero]
  · intro c l
    rw [push_smul, map_smul, map_smul, push_smul, hc, transRet_push, transRet_push, hc]
  · intro v v' hv hv'
    rw [push_add, map_add, map_add, push_add, hv, hv']

def back [Algebra R A] [Algebra K A]
    (a : Arr (algebraMap R A) x y) (b : Arr (algebraMap K A) w y)
    (r : L.val w →ₗ[K] N.val w) :
    A ⊗[R] L.val x →ₗ[R] A ⊗[R] N.val x :=
  ((fiberEquiv N a).symm.toLinearMap.comp
    ((transRet (N := N) (L := L) b r).comp (fiberEquiv L a).toLinearMap)).restrictScalars R

lemma back_apply [Algebra R A] [Algebra K A]
    (a : Arr (algebraMap R A) x y) (b : Arr (algebraMap K A) w y)
    (r : L.val w →ₗ[K] N.val w) (m : A ⊗[R] L.val x) :
    fiberEquiv N a (back (N := N) (L := L) a b r m) =
      transRet (N := N) (L := L) b r (fiberEquiv L a m) :=
  (fiberEquiv N a).apply_symm_apply _

lemma back_left [Algebra R A] [Algebra K A]
    (a : Arr (algebraMap R A) x y) (b : Arr (algebraMap K A) w y)
    (h : QCMap N L) (r : L.val w →ₗ[K] N.val w)
    (hr : ∀ m, r (h.app w m) = m) (m : A ⊗[R] N.val x) :
    back (N := N) (L := L) a b r ((h.app x).hom.lTensor A m) = m := by
  apply (fiberEquiv N a).injective
  rw [back_apply, fiberEquiv_nat, transRet_left b h r hr]

lemma fiberEquiv_change [Algebra R A] [Algebra R B]
    (a : Arr (algebraMap R A) x y) (b : Arr (algebraMap R B) x z)
    (f : A →ₐ[R] B) (u : Arr f.toRingHom y z)
    (hc : ∀ (F : QC G) (m : F.val x), push F u (push F a m) = push F b m)
    (F : QC G) (m : A ⊗[R] F.val x) :
    fiberEquiv F b (f.toLinearMap.rTensor (F.val x) m) = push F u (fiberEquiv F a m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, push_zero]
  | add v v' h k => simp only [map_add, push_add, h, k]
  | tmul c n =>
    rw [LinearMap.rTensor_tmul, fiberEquiv_tmul, fiberEquiv_tmul, push_smul, hc]
    rfl

lemma back_nat [Algebra R A] [Algebra R B] [Algebra K A] [Algebra K B]
    (a : Arr (algebraMap R A) x y) (b : Arr (algebraMap R B) x z)
    (c : Arr (algebraMap K A) w y) (d : Arr (algebraMap K B) w z)
    (f : A →ₐ[R] B) (u : Arr f.toRingHom y z)
    (hx : ∀ (F : QC G) (m : F.val x), push F u (push F a m) = push F b m)
    (hw : ∀ (F : QC G) (m : F.val w), push F u (push F c m) = push F d m)
    (r : L.val w →ₗ[K] N.val w) (m : A ⊗[R] L.val x) :
    back (N := N) (L := L) b d r (f.toLinearMap.rTensor (L.val x) m) =
      f.toLinearMap.rTensor (N.val x) (back (N := N) (L := L) a c r m) := by
  apply (fiberEquiv N b).injective
  rw [back_apply, fiberEquiv_change a b f u hx, fiberEquiv_change a b f u hx, back_apply,
    transRet_nat c d u hw]

end Splitting

section FieldBase
variable {G : Diagram.{u}} {R K A B D P : Type u}
    [CommRing R] [Field K] [CommRing A] [CommRing B] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra R D] [Algebra K A] [Algebra K B] [Algebra K D]
    [AddCommGroup P] [Module R P]
    {x : Pt G R} {w : Pt G K} {y : Pt G A} {z : Pt G B} {t : Pt G D}
    {N L : QC G}

lemma field_injective [Nontrivial A] (b : Arr (algebraMap K A) w y)
    (h : QCMap N L) (hy : Function.Injective (h.app y)) : Function.Injective (h.app w) := by
  intro m n e
  have he : push N b m = push N b n := hy (by rw [push_nat, push_nat, e])
  apply Module.Flat.tensorProduct_mk_injective (R := K) (S := A) (M := N.val w)
  apply (fiberEquiv N b).injective
  change fiberEquiv N b (1 ⊗ₜ[K] m) = fiberEquiv N b (1 ⊗ₜ[K] n)
  rw [fiberEquiv_one, fiberEquiv_one, he]

lemma grid_injective [Nontrivial A] (i : A →ₐ[R] D) (j : B →ₐ[R] D)
    (q : D →ₗ[R] P) (hex : Function.Exact (i.toLinearMap.coprod j.toLinearMap) q)
    (hsur : Function.Surjective q)
    (a : Arr (algebraMap R A) x y) (b : Arr (algebraMap R B) x z)
    (d : Arr (algebraMap R D) x t)
    (e : Arr (algebraMap K A) w y) (f : Arr (algebraMap K B) w z)
    (g : Arr (algebraMap K D) w t)
    (u : Arr i.toRingHom y t) (v : Arr j.toRingHom z t)
    (hu : ∀ (F : QC G) (m : F.val x), push F u (push F a m) = push F d m)
    (hv : ∀ (F : QC G) (m : F.val x), push F v (push F b m) = push F d m)
    (hui : ∀ (F : QC G) (m : F.val w), push F u (push F e m) = push F g m)
    (hvj : ∀ (F : QC G) (m : F.val w), push F v (push F f m) = push F g m)
    (h : QCMap N L) (hy : Function.Injective (h.app y)) :
    Function.Injective ((h.app x).hom.rTensor P) := by
  obtain ⟨r, hr⟩ := (h.app w).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (field_injective e h hy))
  have hleft : ∀ m, r (h.app w m) = m := LinearMap.congr_fun hr
  exact cech_injective i.toLinearMap j.toLinearMap q hex hsur (h.app x).hom
    (back (N := N) (L := L) a e r) (back (N := N) (L := L) b f r)
    (back (N := N) (L := L) d g r)
    (back_nat a d e g i u hu hui r) (back_nat b d f g j v hv hvj r) (back_left d g h r hleft)

end FieldBase

section TensorDescent

variable {G : Diagram.{u}} {R A P : Type u} [CommRing R] [CommRing A]
  {x : Pt G R} {y : Pt G A} {N L : QC G} [AddCommGroup P] [Module R P]

def tensorFiber (N M : QC G) [Algebra R A] (a : Arr (algebraMap R A) x y) :
    A ⊗[R] (N.val x ⊗[R] M.val x) ≃ₗ[A] N.val y ⊗[A] M.val y :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R A (N.val x) (M.val x)).trans
    (TensorProduct.congr (fiberEquiv N a) (fiberEquiv M a))

lemma tensorFiber_tmul (N M : QC G) [Algebra R A] (a : Arr (algebraMap R A) x y)
    (c : A) (n : N.val x) (m : M.val x) :
    tensorFiber N M a (c ⊗ₜ[R] (n ⊗ₜ[R] m)) =
      (c • push N a n) ⊗ₜ[A] push M a m := by
  simp only [tensorFiber, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
    fiberEquiv_tmul, one_smul]

lemma tensorFiber_nat (M : QC G) [Algebra R A] (a : Arr (algebraMap R A) x y)
    (h : QCMap N L) (s : A ⊗[R] (N.val x ⊗[R] M.val x)) :
    tensorFiber L M a (((h.app x).hom.rTensor (M.val x)).lTensor A s) =
      (h.app y).hom.rTensor (M.val y) (tensorFiber N M a s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add v v' hv hv' => simp only [map_add, hv, hv']
  | tmul c m =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [TensorProduct.tmul_add, map_add, hv, hv']
    | tmul n m =>
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, tensorFiber_tmul, tensorFiber_tmul,
        LinearMap.rTensor_tmul, map_smul]
      congr 1
      exact congrArg (c • ·) (push_nat h a n).symm

lemma tensor_injective_pull (M : QC G) [Algebra R A] [Module.Flat R A]
    (a : Arr (algebraMap R A) x y) (h : QCMap N L)
    (hx : Function.Injective ((h.app x).hom.rTensor (M.val x))) :
    Function.Injective ((h.app y).hom.rTensor (M.val y)) := by
  intro s t he
  obtain ⟨s, rfl⟩ := (tensorFiber N M a).surjective s
  obtain ⟨t, rfl⟩ := (tensorFiber N M a).surjective t
  rw [← tensorFiber_nat, ← tensorFiber_nat] at he
  exact congrArg _ (Module.Flat.lTensor_preserves_injective_linearMap _
    hx ((tensorFiber L M a).injective he))

lemma tensor_injective_equiv (M : QC G) (h : QCMap N L)
    (e : M.val x ≃ₗ[R] P) (hp : Function.Injective ((h.app x).hom.rTensor P)) :
    Function.Injective ((h.app x).hom.rTensor (M.val x)) := by
  have hn : ∀ s : N.val x ⊗[R] M.val x,
      (h.app x).hom.rTensor P (e.lTensor (N.val x) s) =
        e.lTensor (L.val x) ((h.app x).hom.rTensor (M.val x) s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul => rfl
    | add v v' hv hv' => simp only [map_add, hv, hv']
  intro s t hst
  exact (e.lTensor (N.val x)).injective (hp (by rw [hn, hn, hst]))

end TensorDescent

section PolynomialTransition
open Polynomial
variable {G : Diagram.{u}} {K : Type u} [Field K] [CharZero K]
    {w : Pt G K} {t : Pt G (Polynomial K)}

lemma polynomial_joint (F : QC G) (a : Arr (algebraMap K (Polynomial K)) w t)
    (v : ∀ n : ℕ, Arr (Polynomial.evalRingHom (n : K)) t w)
    (hv : ∀ (n : ℕ) (m : F.val w), push F (v n) (push F a m) = m)
    {s s' : F.val t} (hs : ∀ n, push F (v n) s = push F (v n) s') : s = s' := by
  classical
  let b := Module.Free.chooseBasis K (F.val w)
  let e := fiberEquiv F a
  have hc : ∀ (n : ℕ) (x : Polynomial K ⊗[K] F.val w) i,
      Polynomial.eval (n : K) ((b.baseChange (Polynomial K)).repr x i) =
        b.repr (push F (v n) (e x)) i := by
    intro n x i
    induction x using TensorProduct.induction_on with
    | zero => simp [push_zero]
    | add x y h k => simp only [map_add, push_add, Finsupp.add_apply, eval_add, h, k]
    | tmul p m =>
      rw [Module.Basis.baseChange_repr_tmul]
      change Polynomial.eval (n : K) (b.repr m i • p) =
        b.repr (push F (v n) (fiberEquiv F a (p ⊗ₜ[K] m))) i
      rw [fiberEquiv_tmul, push_smul, hv, map_smul, Finsupp.smul_apply, smul_eq_mul]
      simp [Algebra.smul_def, mul_comm]
  apply e.symm.injective
  apply (b.baseChange (Polynomial K)).repr.injective
  ext i : 1
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro _ ⟨n, rfl⟩
  change Polynomial.eval (n : K) _ = Polynomial.eval (n : K) _
  rw [hc, hc, e.apply_symm_apply, e.apply_symm_apply, hs]

lemma polynomial_equal (a b : Arr (algebraMap K (Polynomial K)) w t)
    (v : ∀ n : ℕ, Arr (Polynomial.evalRingHom (n : K)) t w)
    (ha : ∀ (F : QC G) (n : ℕ) (m : F.val w), push F (v n) (push F a m) = m)
    (hb : ∀ (F : QC G) (n : ℕ) (m : F.val w), push F (v n) (push F b m) = m)
    (F : QC G) (m : F.val w) : push F a m = push F b m :=
  polynomial_joint F a v (ha F) (fun n => (ha F n m).trans (hb F n m).symm)

end PolynomialTransition

section Charts
variable {G : Diagram.{u}} {R A : Type u} [CommRing R] [CommRing A]
    (p : G ⋙ Grpd.objects ≅ yoneda.obj (Spec (CommRingCat.of R)))

def specPt (f : R →+* A) : Pt G A :=
  p.inv.app (op (Spec (CommRingCat.of A))) (Spec.map (CommRingCat.ofHom f))

lemma specPt_eq (f : R →+* A) :
    p.hom.app (op (Spec (CommRingCat.of A))) (specPt p f) = Spec.map (CommRingCat.ofHom f) :=
  ConcreteCategory.congr_hom (p.inv_hom_id_app _) _

lemma object_injective (X : Scheme.{u}) : Function.Injective (p.hom.app (op X)) :=
  Function.LeftInverse.injective (g := p.inv.app (op X))
    (fun x => ConcreteCategory.congr_hom (p.hom_inv_id_app _) x)

lemma specPt_change (f : R →+* A) :
    (change G (CommRingCat.ofHom f)).obj (specPt p (RingHom.id R)) = specPt p f := by
  apply object_injective p
  have e := ConcreteCategory.congr_hom
    (p.hom.naturality (Spec.map (CommRingCat.ofHom f)).op) (specPt p (RingHom.id R))
  refine e.trans ?_
  change Spec.map (CommRingCat.ofHom f) ≫
    p.hom.app _ (specPt p (RingHom.id R)) = p.hom.app _ (specPt p f)
  refine Eq.trans ?_ (specPt_eq p f).symm
  refine (congrArg (fun k => Spec.map (CommRingCat.ofHom f) ≫ k)
    (specPt_eq p (RingHom.id R))).trans ?_
  change _ ≫ Spec.map (𝟙 _) = _
  rw [Spec.map_id, Category.comp_id]

lemma global_of_atlas (M : QC G)
    (hi : ∀ (N L : QC G) (h : QCMap N L),
      OnCharts p (fun z => Function.Injective (h.app z)) →
      Function.Injective ((h.app (specPt p (RingHom.id R))).hom.rTensor
        (M.val (specPt p (RingHom.id R))))) :
    GloballyFlat p M := by
  intro N L h hh B y hy
  let g : CommRingCat.of R ⟶ B := Spec.preimage (p.hom.app (op (Spec B)) y)
  have hg : Spec.map g = p.hom.app (op (Spec B)) y := Spec.map_preimage _
  let : Algebra R B := g.hom.toAlgebra
  have hf : Flat (Spec.map g) := by rw [hg]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Flat)] at hf
  let : Module.Flat R B := RingHom.flat_algebraMap_iff.mp hf
  have e : (change G g).obj (specPt p (RingHom.id R)) = y := by
    refine (specPt_change p g.hom).trans ?_
    apply object_injective p
    exact (specPt_eq p g.hom).trans hg
  exact tensor_injective_pull (R := R) (A := B) (x := specPt p (RingHom.id R))
    (y := y) M (eqToHom e) h (hi N L h hh)

end Charts

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

instance : CharZero Q.{u} := ⟨fun _ _ h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)⟩

abbrev Mat2 (A : Type u) := Matrix (Fin 2) (Fin 2) A

def pole : RU.{u} →+* Q.{u} :=
  MvPolynomial.eval₂Hom (RingHom.id Q.{u}) ![1, 0]

lemma pole0 : pole.{u} X0 = 1 := by simp [pole, X0]
lemma pole1 : pole.{u} X1 = 0 := by simp [pole, X1]

def shear {A : Type u} [CommRing A] (r : A) : Mat2 A := !![1, r; 0, 1]

section Paths
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

structure Link (x : RU.{u} →+* A) (y : RU.{u} →+* B) (f : A →+* B) where
  mat : Mat2 B
  det : mat.det = 1
  target : mat *ᵥ ![f (x X0), f (x X1)] = ![y X0, y X1]

def unitLink (x : RU.{u} →+* A) (f : A →+* B) (y : RU.{u} →+* B)
    (e : ∀ r, f (x r) = y r) : Link x y f :=
  ⟨1, Matrix.det_one, by rw [Matrix.one_mulVec, e, e]⟩

def shearLink (f : Q.{u} →+* A) (x : RU.{u} →+* A)
    (hx : x X0 = 1) (hy : x X1 = 0) (t : A) : Link pole x f :=
  ⟨shear t, by simp [shear, Matrix.det_fin_two],
    by ext i; fin_cases i <;> simp [pole0, pole1, hx, hy, shear, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]⟩

def frameLink [Algebra Q.{u} A] (x : RU.{u} →+* A) (b d : A)
    (he : x X0 * d - b * x X1 = 1) : Link pole x (algebraMap Q.{u} A) :=
  ⟨!![x X0, b; x X1, d], by simpa [Matrix.det_fin_two] using he,
    by ext i; fin_cases i <;> simp [pole0, pole1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

variable {G : Diagram.{u}} (p : G ⋙ Grpd.objects ≅ yoneda.obj U.{u})

structure SLTransport where
  act : ∀ {A B : Type u} [CommRing A] [CommRing B] {x : RU.{u} →+* A} {y : RU.{u} →+* B}
    {f : A →+* B}, Link x y f → Arr f (specPt p x) (specPt p y)
  comp : ∀ {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {x : RU.{u} →+* A} {y : RU.{u} →+* B} {z : RU.{u} →+* C}
    {f : A →+* B} {g : B →+* C} {k : A →+* C}
    (a : Link x y f) (b : Link y z g) (c : Link x z k), (∀ r, g (f r) = k r) →
    b.mat * a.mat.map g = c.mat →
    ∀ (F : QC G) (m : F.val (specPt p x)),
      push F (act b) (push F (act a) m) = push F (act c) m
  periods : ∀ (n : ℕ) (F : QC G) (m : F.val (specPt p pole)),
    push F (act (shearLink (RingHom.id Q.{u}) pole pole0 pole1 n)) m = m

variable {p}

def polyPole : RU.{u} →+* Polynomial Q.{u} :=
  (algebraMap Q.{u} (Polynomial Q.{u})).comp pole

lemma polyPole0 : polyPole.{u} X0 = 1 := by simp [polyPole, pole0]
lemma polyPole1 : polyPole.{u} X1 = 0 := by simp [polyPole, pole1]

def polyLink (t : Polynomial Q.{u}) : Link pole polyPole (algebraMap Q.{u} (Polynomial Q.{u})) :=
  shearLink _ _ polyPole0 polyPole1 t

def evalLink (n : ℕ) : Link polyPole.{u} pole (Polynomial.evalRingHom (n : Q.{u})) :=
  unitLink _ _ _ (fun r => by simp [polyPole])

lemma shear_map (f : A →+* B) (r : A) : (shear r).map f = shear (f r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

lemma SLTransport.poly (T : SLTransport p) (F : QC G) (m : F.val (specPt p pole)) :
    push F (T.act (polyLink Polynomial.X)) m = push F (T.act (polyLink 0)) m := by
  apply polynomial_equal _ _ (fun n => T.act (evalLink n)) _ _ F m
  · intro E n v
    refine (T.comp _ _ (shearLink (RingHom.id Q.{u}) pole pole0 pole1 n)
      (fun r => by simp) ?_ E v).trans (T.periods n E v)
    change 1 * (shear Polynomial.X).map (Polynomial.evalRingHom (n : Q.{u})) = shear (n : Q.{u})
    rw [one_mul, shear_map]
    simp
  · intro E n v
    refine (T.comp _ _ (shearLink (RingHom.id Q.{u}) pole pole0 pole1 (0 : ℕ))
      (fun r => by simp) ?_ E v).trans (T.periods 0 E v)
    change 1 * (shear 0).map (Polynomial.evalRingHom (n : Q.{u})) = shear ((0 : ℕ) : Q.{u})
    rw [one_mul, shear_map, map_zero, Nat.cast_zero]

lemma SLTransport.frames (T : SLTransport p) [Algebra Q.{u} D]
    {z : RU.{u} →+* D} (a b : Link pole z (algebraMap Q.{u} D))
    (F : QC G) (m : F.val (specPt p pole)) :
    push F (T.act a) m = push F (T.act b) m := by
  have ha := a.target
  have hb := b.target
  have h00 : a.mat 0 0 = b.mat 0 0 := by
    have he := congrFun (ha.trans hb.symm) 0
    simpa [pole0, pole1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he
  have h10 : a.mat 1 0 = b.mat 1 0 := by
    have he := congrFun (ha.trans hb.symm) 1
    simpa [pole0, pole1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he
  let r := b.mat 1 1 * a.mat 0 1 - b.mat 0 1 * a.mat 1 1
  have he : b.mat * shear r = a.mat := by
    have da := a.det
    have db := b.det
    rw [Matrix.det_fin_two, h00, h10] at da
    rw [Matrix.det_fin_two] at db
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shear, Matrix.mul_apply, Fin.sum_univ_two, h00, h10, r]
    · linear_combination a.mat 0 1 * db - b.mat 0 1 * da
    · linear_combination a.mat 1 1 * db - b.mat 1 1 * da
  let u := (Polynomial.aeval r : Polynomial Q.{u} →ₐ[Q.{u}] D).toRingHom
  have hu : ∀ c, u (algebraMap Q.{u} (Polynomial Q.{u}) c) = algebraMap Q.{u} D c :=
    fun c => (Polynomial.aeval r : Polynomial Q.{u} →ₐ[Q.{u}] D).commutes c
  let l : Link polyPole z u :=
    ⟨b.mat, b.det, by
      change b.mat *ᵥ ![u (algebraMap Q.{u} _ (pole X0)), u (algebraMap Q.{u} _ (pole X1))] = _
      rw [hu, hu]
      exact b.target⟩
  have hm : l.mat * (polyLink Polynomial.X).mat.map u = a.mat := by
    change b.mat * (shear Polynomial.X).map u = _
    rw [shear_map, show u Polynomial.X = r by simp [u], he]
  have hm' : l.mat * (polyLink 0).mat.map u = b.mat := by
    change b.mat * (shear 0).map u = _
    have h0 : shear (0 : D) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [shear]
    rw [shear_map, map_zero, h0, mul_one]
  rw [← T.comp (polyLink Polynomial.X) l a hu hm, T.poly,
    T.comp (polyLink 0) l b hu hm']

end Paths
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

section Frames
variable {A D : Type u} [CommRing A] [CommRing D] [Algebra RU.{u} A] [Algebra RU.{u} D]
  [Algebra Q.{u} A] [Algebra Q.{u} D]
  [IsScalarTower Q.{u} RU.{u} A] [IsScalarTower Q.{u} RU.{u} D]

def atlasLink (A : Type u) [CommRing A] [Algebra RU.{u} A] :
    Link (RingHom.id RU.{u}) (algebraMap RU.{u} A) (algebraMap RU.{u} A) :=
  unitLink _ _ _ (fun _ => rfl)

def locLink (f : A →ₐ[RU.{u}] D) :
    Link (algebraMap RU.{u} A) (algebraMap RU.{u} D) f.toRingHom :=
  unitLink _ _ _ f.commutes

def nextFrame (f : A →ₐ[RU.{u}] D)
    (e : Link pole (algebraMap RU.{u} A) (algebraMap Q.{u} A)) :
    Link pole (algebraMap RU.{u} D) (algebraMap Q.{u} D) where
  mat := e.mat.map f.toRingHom
  det := by
    change (f.toRingHom.mapMatrix e.mat).det = 1
    rw [← RingHom.map_det, e.det, map_one]
  target := by
    have h := e.target
    rw [pole0, pole1, map_one, map_zero] at h ⊢
    have hv : (f.toRingHom ∘ ![(1 : A), 0]) = ![(1 : D), 0] := by
      ext i; fin_cases i <;> simp
    rw [← hv]
    ext i
    rw [← RingHom.map_mulVec, h]
    fin_cases i <;> simp

variable {G : Diagram.{u}} {p : G ⋙ Grpd.objects ≅ yoneda.obj U.{u}}

omit [Algebra Q.{u} A] [Algebra Q.{u} D] [IsScalarTower Q.{u} RU.{u} A]
  [IsScalarTower Q.{u} RU.{u} D] in
lemma SLTransport.along_atlas (T : SLTransport p) (f : A →ₐ[RU.{u}] D)
    (F : QC G) (m : F.val (specPt p (RingHom.id RU.{u}))) :
    push F (T.act (locLink f)) (push F (T.act (atlasLink A)) m) =
      push F (T.act (atlasLink D)) m := by
  apply T.comp _ _ _ f.commutes
  change (1 : Mat2 D) * (1 : Mat2 A).map f.toRingHom = 1
  rw [one_mul, Matrix.map_one _ (map_zero _) (map_one _)]

lemma SLTransport.along_frame (T : SLTransport p) (f : A →ₐ[RU.{u}] D)
    (e : Link pole (algebraMap RU.{u} A) (algebraMap Q.{u} A))
    (g : Link pole (algebraMap RU.{u} D) (algebraMap Q.{u} D))
    (F : QC G) (m : F.val (specPt p pole)) :
    push F (T.act (locLink f)) (push F (T.act e) m) = push F (T.act g) m := by
  refine (T.comp e (locLink f) (nextFrame f e) ?_ ?_ F m).trans (T.frames _ _ F m)
  · intro c
    rw [IsScalarTower.algebraMap_apply Q.{u} RU.{u} A,
      IsScalarTower.algebraMap_apply Q.{u} RU.{u} D]
    exact f.commutes _
  · exact one_mul _

def frame0 : Link pole (algebraMap RU.{u} RX0.{u}) (algebraMap Q.{u} RX0.{u}) :=
  frameLink _ 0 (IsLocalization.Away.invSelf X0) (by
    rw [zero_mul, sub_zero, IsLocalization.Away.mul_invSelf])

def frame1 : Link pole (algebraMap RU.{u} RX1.{u}) (algebraMap Q.{u} RX1.{u}) :=
  frameLink _ (-(IsLocalization.Away.invSelf X1)) 0 (by
    rw [mul_zero, neg_mul, zero_sub, neg_neg, mul_comm, IsLocalization.Away.mul_invSelf])

lemma SLTransport.global (T : SLTransport p) (M : QC G)
    (e : M.val (specPt p (RingHom.id RU.{u})) ≃ₗ[RU.{u}] M0.{u}) : GloballyFlat p M := by
  apply global_of_atlas p
  intro N L h hh
  have hop : IsOpenImmersion (p.hom.app (op (Spec (CommRingCat.of RX0.{u})))
      (specPt p (algebraMap RU.{u} RX0.{u}))) := by
    rw [specPt_eq]
    exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := RUObj.{u}) X0
  have hy := hh (CommRingCat.of RX0.{u}) (specPt p (algebraMap RU.{u} RX0.{u})) hop
  let ev : RX0.{u} →+* Q.{u} :=
    IsLocalization.Away.lift (S := RX0.{u}) (x := X0) (g := pole) (by rw [pole0]; exact isUnit_one)
  have : Nontrivial RX0.{u} :=
    ⟨0, 1, fun h => zero_ne_one ((map_zero ev).symm.trans ((congrArg ev h).trans (map_one ev)))⟩
  let g := nextFrame rx0To01.{u} frame0
  apply tensor_injective_equiv M h e
  exact grid_injective rx0To01 rx1To01 cechToM0 cech_exact cechToM0_surjective
    (T.act (atlasLink RX0.{u})) (T.act (atlasLink RX1.{u})) (T.act (atlasLink RX01.{u}))
    (T.act frame0) (T.act frame1) (T.act g)
    (T.act (locLink rx0To01)) (T.act (locLink rx1To01))
    (T.along_atlas rx0To01) (T.along_atlas rx1To01)
    (T.along_frame rx0To01 frame0 g) (T.along_frame rx1To01 frame1 g) h hy

lemma solution_of_transport (T : SLTransport p) (M : QC G)
    (e : M.val (specPt p (RingHom.id RU.{u})) ≃ₗ[RU.{u}] M0.{u}) (hs : SmoothGroupoid G p) :
    type_of% @OMA.S_mo_498817.main.{u} := by
  have hg := T.global M e
  have hn : ¬ Module.Flat RU.{u} (M.val (specPt p (RingHom.id RU.{u}))) := by
    intro hf
    exact not_flat_M0 (Module.Flat.of_linearEquiv e.symm)
  exact ⟨G, U, p, M, hs, hg, RUObj, specPt p (RingHom.id RU.{u}), hn⟩

end Frames
end
end OMA.S_mo_498817.Counterexample
open OMA.S_mo_498817
namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
universe u
noncomputable section

section Descent
variable {A B M N V : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    [Module A M] [Module A N] [Module B N] [IsScalarTower A B N]
    [Module A V] [Module (B ⊗[A] B) V] [IsScalarTower A (B ⊗[A] B) V]

lemma descend_element {i : M →ₗ[A] N} (hi : IsBaseChange B i)
    {j : M →ₗ[A] V} (hj : IsBaseChange (B ⊗[A] B) j)
    (l r : N → V) (hl0 : l 0 = 0) (hr0 : r 0 = 0)
    (hla : ∀ x y, l (x + y) = l x + l y)
    (hra : ∀ x y, r (x + y) = r x + r y)
    (hl : ∀ (b : B) m, l (b • i m) = (b ⊗ₜ[A] (1 : B)) • j m)
    (hr : ∀ (b : B) m, r (b • i m) = ((1 : B) ⊗ₜ[A] b) • j m)
    (x : N) (h : l x = r x) : ∃ m, i m = x := by
  let e : V ≃ₗ[A] B ⊗[A] N :=
    (hj.equiv.symm.restrictScalars A).trans
      ((TensorProduct.assoc A B B M).trans ((hi.equiv.restrictScalars A).lTensor B))
  have he : ∀ (a b : B) (m : M), e ((a ⊗ₜ[A] b) • j m) = a ⊗ₜ[A] (b • i m) := by
    intro a b m
    change e (hj.equiv ((a ⊗ₜ[A] b) ⊗ₜ[A] m)) = _
    change (hi.equiv.restrictScalars A).lTensor B
      (TensorProduct.assoc A B B M (hj.equiv.symm (hj.equiv ((a ⊗ₜ[A] b) ⊗ₜ[A] m)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hpair : ∀ y : N, (LinearMap.range i).mkQ.lTensor B (e (l y)) = 0 ∧
      e (r y) = (1 : B) ⊗ₜ[A] y := by
    intro y
    obtain ⟨t, rfl⟩ := hi.equiv.surjective y
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, hl0, hr0, TensorProduct.tmul_zero, and_self]
    | tmul b m =>
      rw [hi.equiv_tmul, hl, hr, he, he, one_smul, LinearMap.lTensor_tmul]
      rw [show (LinearMap.range i).mkQ (i m) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩, TensorProduct.tmul_zero]
      exact ⟨rfl, rfl⟩
    | add a b ha hb =>
      simp only [map_add, hla, hra, ha.1, hb.1, ha.2, hb.2, add_zero, TensorProduct.tmul_add, and_self]
  have hz := (hpair x).1
  rw [h, (hpair x).2, LinearMap.lTensor_tmul] at hz
  have hq : (LinearMap.range i).mkQ x = 0 :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B)
      (N ⧸ LinearMap.range i) (hz.trans (TensorProduct.tmul_zero _ _).symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp hq

end Descent
end
end OMA.S_mo_498817.Counterexample
namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

section DualMap

variable {A B C : CommRingCat.{u}}

def coeffPush (f : A ⟶ B) (v : DualPoly A) : DualPoly B :=
  v.mapRange f.hom f.hom.map_zero

lemma coeffPush_add (f : A ⟶ B) (v w : DualPoly A) :
    coeffPush f (v + w) = coeffPush f v + coeffPush f w :=
  Finsupp.mapRange_add (fun _ _ => map_add f.hom _ _) _ _

lemma coeffPush_smul (f : A ⟶ B) (c : A) (v : DualPoly A) :
    coeffPush f (c • v) = f.hom c • coeffPush f v := by
  ext i
  simp only [coeffPush, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, map_mul]

lemma coeffPush_single (f : A ⟶ B) (p : ℕ × ℕ) (a : A) :
    coeffPush f (Finsupp.single p a) = Finsupp.single p (f.hom a) :=
  Finsupp.mapRange_single

lemma coeffPush_comp (f : A ⟶ B) (g : B ⟶ C) (v : DualPoly A) :
    coeffPush g (coeffPush f v) = coeffPush (f ≫ g) v := by
  ext i
  simp only [coeffPush, Finsupp.mapRange_apply]; rfl

lemma coeffPush_id (v : DualPoly A) : coeffPush (𝟙 A) v = v := by
  ext i; simp only [coeffPush, Finsupp.mapRange_apply]; rfl

lemma coeffPush_sl2 (f : A ⟶ B) (g : Matrix (Fin 2) (Fin 2) A) (v : DualPoly A) :
    coeffPush f (sl2Dual g v) = sl2Dual (g.map f.hom) (coeffPush f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [coeffPush]
  | add v w h k => rw [map_add, coeffPush_add, coeffPush_add, map_add, h, k]
  | single p c =>
    obtain ⟨a, b⟩ := p
    rw [coeffPush_single]
    ext ⟨i, j⟩
    change f.hom (sl2DualFun g (Finsupp.single (a,b) c) (i,j)) =
      sl2DualFun (g.map f.hom) (Finsupp.single (a,b) (f.hom c)) (i,j)
    rw [sl2DualFun_apply, sl2DualFun_apply, polyPair_single_right, polyPair_single_right,
      map_mul, ← MvPolynomial.coeff_map]
    simp only [map_mul, map_pow, linChange_X0, linChange_X1, map_add, MvPolynomial.map_C,
      MvPolynomial.map_X, Matrix.map_apply]

lemma coeffPush_lift (f : A ⟶ B) (x : RUObj.{u} ⟶ A) (m : M0.{u}) :
    coeffPush f (liftM0ToDual x.hom m) = liftM0ToDual (x ≫ f).hom m := by
  ext i; simp only [coeffPush, liftM0ToDual, Finsupp.mapRange_apply]; rfl

lemma dualToFiber_surj (x : RUObj.{u} ⟶ A) : Function.Surjective (dualToFiber x) := by
  intro t
  refine fiber_induction x (P := fun t => ∃ m, dualToFiber x m = t)
    ⟨0, map_zero _⟩ ?_ ?_ t
  · intro a m
    exact ⟨a • liftM0ToDual x.hom m, by
      rw [map_smul, dualToFiber_liftM0ToDual, fiberTmul_smul_left, mul_one]⟩
  · rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, map_add _ _ _⟩

def rise {x : RUObj.{u} ⟶ A} {y : RUObj.{u} ⟶ B} (f : A ⟶ B) (e : x ≫ f = y) :
    FiberM0 x ⟶ (ModuleCat.restrictScalars f.hom).obj (FiberM0 y) := by
  subst y
  exact fiberBaseChange f x

variable {x : RUObj.{u} ⟶ A} {y : RUObj.{u} ⟶ B} {z : RUObj.{u} ⟶ C}

lemma rise_cart (f : A ⟶ B) (e : x ≫ f = y) : Cartesian f (rise f e) := by
  subst y
  exact fiberBaseChange_cartesian f x

lemma rise_tmul (f : A ⟶ B) (e : x ≫ f = y) (c : A) (m : M0.{u}) :
    rise f e (fiberTmul x c m) = fiberTmul y (f.hom c) m := by
  subst y
  exact fiberBaseChange_tmul f x c m

lemma rise_dual (f : A ⟶ B) (e : x ≫ f = y) (v : DualPoly A) :
    rise f e (dualToFiber x v) = dualToFiber y (coeffPush f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [coeffPush]; rfl
  | add v w hv hw => rw [map_add, map_add, hv, hw, coeffPush_add, map_add]; rfl
  | single p a => rw [dualToFiber_single, rise_tmul, coeffPush_single, dualToFiber_single]

lemma rise_smul (f : A ⟶ B) (e : x ≫ f = y) (c : A) (m : FiberM0 x) :
    rise f e (c • m) = f.hom c • rise f e m := (rise f e).hom.map_smul _ _

lemma rise_comp (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (h : f ≫ g = k)
    (e : x ≫ f = y) (d : y ≫ g = z) (q : x ≫ k = z) (t : FiberM0 x) :
    rise g d (rise f e t) = rise k q t := by
  subst k
  obtain ⟨v, rfl⟩ := dualToFiber_surj x t
  rw [rise_dual, rise_dual, rise_dual, coeffPush_comp]

lemma rise_id (m : FiberM0 x) : rise (𝟙 A) (Category.comp_id x) m = m := by
  obtain ⟨v, rfl⟩ := dualToFiber_surj x m
  rw [rise_dual, coeffPush_id]

lemma rise_inj (f : A ⟶ B) (e : x ≫ f = y) (h : f.hom.FaithfullyFlat) :
    Function.Injective (rise f e) := by
  let : Algebra A B := f.hom.toAlgebra
  let : Module.FaithfullyFlat A B := h
  let : Module A (FiberM0 y) := Module.compHom (FiberM0 y) f.hom
  let : IsScalarTower A B (FiberM0 y) := IsScalarTower.of_compHom A B (FiberM0 y)
  have hc : IsBaseChange B (show FiberM0 x →ₗ[A] FiberM0 y from (rise f e).hom) :=
    rise_cart f e
  intro v w he
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) (FiberM0 x)
  apply hc.equiv.injective
  change hc.equiv (1 ⊗ₜ[A] v) = hc.equiv (1 ⊗ₜ[A] w)
  rw [hc.equiv_tmul, hc.equiv_tmul, one_smul, one_smul]
  exact he

end DualMap
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

section DescentStep
variable {A B C : CommRingCat.{u}} {x : RUObj.{u} ⟶ A} {y : RUObj.{u} ⟶ B}

lemma base_algebra {D : Type u} [CommRing D] [Algebra A D]
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} (CommRingCat.of D)}
    (i : M ⟶ (ModuleCat.restrictScalars (algebraMap A D)).obj N)
    (hi : Cartesian (CommRingCat.ofHom (algebraMap A D)) i) :
    letI : Module A N := Module.compHom N (algebraMap A D)
    letI : IsScalarTower A D N := IsScalarTower.of_compHom A D N
    IsBaseChange D (show M →ₗ[A] N from i.hom) := by
  let : Module A N := Module.compHom N (algebraMap A D)
  let : IsScalarTower A D N := IsScalarTower.of_compHom A D N
  let bc (α : Algebra A D) (s : letI := α; IsScalarTower A D N) :
      (M →ₗ[A] N) → Prop := by
    letI := α
    letI := s
    exact IsBaseChange D
  have he : ∀ (α β : Algebra A D) (s : letI := α; IsScalarTower A D N)
      (t : letI := β; IsScalarTower A D N), α = β → bc α s = bc β t := by
    rintro α β s t rfl
    rfl
  unfold Cartesian at hi
  simp only [CommRingCat.hom_ofHom] at hi
  convert! hi using 1
  exact he _ _ _ _ (toAlgebra_algebraMap (R := A) (S := D)).symm

lemma rise_descend (f : A ⟶ B) (e : x ≫ f = y) (hf : f.hom.FaithfullyFlat)
    (v : FiberM0 y)
    (hc : ∀ (D : CommRingCat.{u}) (l r : B ⟶ D) (_w : f ≫ l = f ≫ r)
      (z : RUObj.{u} ⟶ D) (el : y ≫ l = z) (er : y ≫ r = z), rise l el v = rise r er v) :
    ∃ m : FiberM0 x, rise f e m = v := by
  let : Algebra A B := f.hom.toAlgebra
  let : Module.FaithfullyFlat A B := hf
  let D := CommRingCat.of (B ⊗[A] B)
  let l : B ⟶ D := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let r : B ⟶ D := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let k : A ⟶ D := CommRingCat.ofHom (algebraMap A (B ⊗[A] B))
  have hl : f ≫ l = k := rfl
  have hr : f ≫ r = k :=
    CommRingCat.hom_ext Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm
  let z : RUObj.{u} ⟶ D := x ≫ k
  have el : y ≫ l = z := by rw [← e, Category.assoc, hl]
  have er : y ≫ r = z := by rw [← e, Category.assoc, hr]
  let : Module A (FiberM0 y) := Module.compHom (FiberM0 y) f.hom
  let : IsScalarTower A B (FiberM0 y) := IsScalarTower.of_compHom A B (FiberM0 y)
  let : Module A (FiberM0 z) := Module.compHom (FiberM0 z) (algebraMap A (B ⊗[A] B))
  let : IsScalarTower A (B ⊗[A] B) (FiberM0 z) :=
    IsScalarTower.of_compHom A (B ⊗[A] B) (FiberM0 z)
  have hi : IsBaseChange B (show FiberM0 x →ₗ[A] FiberM0 y from (rise f e).hom) :=
    rise_cart f e
  have hj : IsBaseChange (B ⊗[A] B) (show FiberM0 x →ₗ[A] FiberM0 z from
      (rise k (show x ≫ k = z from rfl)).hom) :=
    base_algebra (D := B ⊗[A] B) (M := FiberM0 x) (N := FiberM0 z) _ (rise_cart k rfl)
  refine descend_element (A := A) (B := B) hi hj
    (fun m => rise l el m) (fun m => rise r er m)
    (map_zero (rise l el).hom) (map_zero (rise r er).hom)
    (map_add (rise l el).hom) (map_add (rise r er).hom) ?_ ?_ v
    (hc D l r (hl.trans hr.symm) z el er)
  · intro b m
    change rise l el (b • rise f e m) = (b ⊗ₜ[A] (1 : B)) • rise k (show x ≫ k = z from rfl) m
    erw [rise_smul, rise_comp f l k hl e el rfl]
    rfl
  · intro b m
    change rise r er (b • rise f e m) = ((1 : B) ⊗ₜ[A] b) • rise k (show x ≫ k = z from rfl) m
    erw [rise_smul, rise_comp f r k hr e er rfl]
    rfl

lemma ff_join (f : A ⟶ B) (g : A ⟶ C) (hf : f.hom.FaithfullyFlat) :
    ∃ (D : CommRingCat.{u}) (i : B ⟶ D) (j : C ⟶ D),
      f ≫ i = g ≫ j ∧ j.hom.FaithfullyFlat := by
  let : Algebra A B := f.hom.toAlgebra
  let : Algebra A C := g.hom.toAlgebra
  let : Module.FaithfullyFlat A B := hf
  refine ⟨CommRingCat.of (C ⊗[A] B), CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom,
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom, ?_, ?_⟩
  · exact CommRingCat.hom_ext Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm
  · change (algebraMap C (C ⊗[A] B)).FaithfullyFlat
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance

end DescentStep
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

variable {A B C : CommRingCat.{u}} {x y : RUObj.{u} ⟶ A}

abbrev Mat (A : CommRingCat.{u}) := Matrix (Fin 2) (Fin 2) A

lemma sl2_bij (g : Mat A) (hg : g.det = 1)
    (he : g *ᵥ ![x.hom X0, x.hom X1] = ![y.hom X0, y.hom X1]) :
    Function.Bijective (sl2ActMap g hg x y he) := by
  have hi : (sl2Inv g).det = 1 := by
    rw [Matrix.det_fin_two] at hg
    simp only [Matrix.det_fin_two, sl2Inv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply]
    linear_combination hg
  have hxy : sl2Inv g *ᵥ ![y.hom X0, y.hom X1] = ![x.hom X0, x.hom X1] := by
    rw [← he, Matrix.mulVec_mulVec, sl2Inv_mul g hg, Matrix.one_mulVec]
  let l := sl2ActMap g hg x y he
  let r := sl2ActMap (sl2Inv g) hi y x hxy
  have hl : Function.LeftInverse r l := by
    intro v
    obtain ⟨μ, rfl⟩ := dualToFiber_surj x v
    unfold l r
    rw [sl2ActMap_comp_dualToFiber, sl2ActMap_comp_dualToFiber]
    change dualToFiber x (sl2DualFun (sl2Inv g) (sl2DualFun g μ)) = _
    rw [sl2DualFun_mul, sl2Inv_mul g hg, sl2DualFun_one]
  have hr : Function.RightInverse r l := by
    intro v
    obtain ⟨μ, rfl⟩ := dualToFiber_surj y v
    unfold l r
    rw [sl2ActMap_comp_dualToFiber, sl2ActMap_comp_dualToFiber]
    change dualToFiber y (sl2DualFun g (sl2DualFun (sl2Inv g) μ)) = _
    rw [sl2DualFun_mul, mul_sl2Inv g hg, sl2DualFun_one]
  exact ⟨hl.injective, hr.surjective⟩

structure LocalMatrix (x y : RUObj.{u} ⟶ A) where
  represents : ∀ {B : CommRingCat.{u}}, (A ⟶ B) → Mat B → Prop
  cover : ∃ (B : CommRingCat.{u}) (f : A ⟶ B), f.hom.FaithfullyFlat ∧ ∃ g, represents f g
  change : ∀ {B C : CommRingCat.{u}} {f : A ⟶ B} {g : Mat B},
    represents f g → ∀ k : B ⟶ C, represents (f ≫ k) (g.map k.hom)
  det : ∀ {B : CommRingCat.{u}} {f : A ⟶ B} {g : Mat B}, represents f g → g.det = 1
  xy : ∀ {B : CommRingCat.{u}} {f : A ⟶ B} {g : Mat B}, represents f g →
    g *ᵥ ![(x ≫ f).hom X0, (x ≫ f).hom X1] = ![(y ≫ f).hom X0, (y ≫ f).hom X1]
  agree : ∀ {B : CommRingCat.{u}} {f : A ⟶ B} {g h : Mat B},
    represents f g → represents f h → ∀ μ : DualPoly B,
      dualToFiber (y ≫ f) (sl2Dual g μ) = dualToFiber (y ≫ f) (sl2Dual h μ)

namespace LocalMatrix
variable (T : LocalMatrix x y)

def onDual (f : A ⟶ B) (g : Mat B) (μ : DualPoly A) : FiberM0 (y ≫ f) :=
  dualToFiber (y ≫ f) (sl2Dual g (coeffPush f μ))

lemma onDual_next {D : CommRingCat.{u}} (f : A ⟶ B) (g : Mat B) (μ : DualPoly A)
    (k : B ⟶ D) (z : RUObj.{u} ⟶ D) (e : (y ≫ f) ≫ k = z) :
    rise k e (onDual (y := y) f g μ) =
      dualToFiber z (sl2Dual (g.map k.hom) (coeffPush (f ≫ k) μ)) := by
  rw [onDual, rise_dual, coeffPush_sl2, coeffPush_comp]

lemma onDual_agree (μ : DualPoly A)
    {f : A ⟶ B} {g : Mat B} (hg : T.represents f g)
    {k : A ⟶ C} {h : Mat C} (hh : T.represents k h)
    {D : CommRingCat.{u}} (l : B ⟶ D) (r : C ⟶ D) (w : f ≫ l = k ≫ r)
    (z : RUObj.{u} ⟶ D) (el : (y ≫ f) ≫ l = z) (er : (y ≫ k) ≫ r = z) :
    rise l el (onDual (y := y) f g μ) = rise r er (onDual (y := y) k h μ) := by
  rw [onDual_next, onDual_next, w]
  have hl := T.change hg l
  rw [w] at hl
  rw [← er, Category.assoc]
  exact T.agree hl (T.change hh r) _

def Satisfies (s : FiberM0 x) (t : FiberM0 y) : Prop :=
  ∀ {B : CommRingCat.{u}} {f : A ⟶ B} {g : Mat B} (h : T.represents f g),
    fiberBaseChange f y t =
      sl2ActMap g (T.det h) (x ≫ f) (y ≫ f) (T.xy h) (fiberBaseChange f x s)

lemma satisfies_exists (s : FiberM0 x) : ∃ t, T.Satisfies s t := by
  obtain ⟨μ, rfl⟩ := dualToFiber_surj x s
  obtain ⟨B, f, hf, g, hg⟩ := T.cover
  obtain ⟨t, ht⟩ := rise_descend f (show y ≫ f = y ≫ f from rfl) hf
    (onDual (y := y) f g μ) (fun _ => T.onDual_agree μ hg hg)
  refine ⟨t, ?_⟩
  intro C k h hh
  change rise k (show y ≫ k = y ≫ k from rfl) t =
    sl2ActMap h _ _ _ _ (rise k (show x ≫ k = x ≫ k from rfl) (dualToFiber x μ))
  rw [rise_dual, sl2ActMap_comp_dualToFiber]
  obtain ⟨D, l, r, w, hr⟩ := ff_join f k hf
  have el : (y ≫ f) ≫ l = (y ≫ k) ≫ r := by simp only [Category.assoc, w]
  apply rise_inj r (show (y ≫ k) ≫ r = (y ≫ k) ≫ r from rfl) hr
  refine Eq.trans ?_ (T.onDual_agree μ hg hh l r w _ el rfl)
  rw [← ht]
  exact (rise_comp k r (k ≫ r) rfl rfl rfl rfl t).trans
    (rise_comp f l (k ≫ r) w rfl el rfl t).symm

lemma satisfies_unique {s : FiberM0 x} {t u : FiberM0 y}
    (ht : T.Satisfies s t) (hu : T.Satisfies s u) : t = u := by
  obtain ⟨B, f, hf, g, hg⟩ := T.cover
  exact rise_inj f (show y ≫ f = y ≫ f from rfl) hf ((ht hg).trans (hu hg).symm)

set_option maxHeartbeats 1000000 in
def move : FiberM0 x →ₗ[A] FiberM0 y where
  toFun s := (T.satisfies_exists s).choose
  map_add' a b := by
    apply T.satisfies_unique (T.satisfies_exists (a + b)).choose_spec
    intro B f g hg
    erw [map_add, map_add, map_add, (T.satisfies_exists a).choose_spec hg,
      (T.satisfies_exists b).choose_spec hg]
    rfl
  map_smul' a b := by
    apply T.satisfies_unique (T.satisfies_exists (a • b)).choose_spec
    intro B f g hg
    change rise f (show y ≫ f = y ≫ f from rfl) (a • _) =
      sl2ActMap g _ _ _ _ (rise f (show x ≫ f = x ≫ f from rfl) (a • b))
    refine (rise_smul f (show y ≫ f = y ≫ f from rfl) a _).trans ?_
    let L := sl2ActMap g (T.det hg) _ _ (T.xy hg)
    refine (congrArg (fun u : FiberM0 (y ≫ f) => f.hom a • u)
      ((T.satisfies_exists b).choose_spec hg)).trans ?_
    exact (L.hom.map_smul (f.hom a) (fiberBaseChange f x b)).symm.trans
      (congrArg L (rise_smul f (show x ≫ f = x ≫ f from rfl) a b).symm)

lemma satisfies_move (v : FiberM0 x) : T.Satisfies v (T.move v) :=
  (T.satisfies_exists v).choose_spec

lemma move_dual {f : A ⟶ B} {g : Mat B} (hg : T.represents f g) (μ : DualPoly A) :
    fiberBaseChange f y (T.move (dualToFiber x μ)) =
      dualToFiber (y ≫ f) (sl2Dual g (coeffPush f μ)) := by
  rw [T.satisfies_move _ hg]
  change sl2ActMap g _ _ _ _ (rise f (show x ≫ f = x ≫ f from rfl) (dualToFiber x μ)) = _
  rw [rise_dual, sl2ActMap_comp_dualToFiber]

end LocalMatrix
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

lemma bijective_of_bc {A B M N M' N' : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup M'] [AddCommGroup N'] [Module A M] [Module A N]
    [Module A M'] [Module A N'] [Module B M'] [Module B N']
    [IsScalarTower A B M'] [IsScalarTower A B N']
    {i : M →ₗ[A] M'} {j : N →ₗ[A] N'} (hi : IsBaseChange B i) (hj : IsBaseChange B j)
    (f : M →ₗ[A] N) (g : M' →ₗ[B] N') (hg : Function.Bijective g)
    (e : ∀ m, j (f m) = g (i m)) : Function.Bijective f := by
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective A B]
  have he : (f.lTensor B : B ⊗[A] M → B ⊗[A] N) = hj.equiv.symm ∘ g ∘ hi.equiv := by
    funext v
    apply hj.equiv.injective
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w h k => simp only [map_add, h, k]
    | tmul b m => rw [LinearMap.lTensor_tmul, hi.equiv_tmul, hj.equiv_tmul, map_smul, e]
  rw [he]
  exact hj.equiv.symm.bijective.comp (hg.comp hi.equiv.bijective)

variable {A B C : CommRingCat.{u}} {x y : RUObj.{u} ⟶ A}

lemma LocalMatrix.bijective (T : LocalMatrix x y) : Function.Bijective T.move := by
  obtain ⟨B, f, hf, g, hg⟩ := T.cover
  let : Algebra A B := f.hom.toAlgebra
  let : Module.FaithfullyFlat A B := hf
  let : Module A (FiberM0 (x ≫ f)) := Module.compHom (FiberM0 (x ≫ f)) f.hom
  let : IsScalarTower A B (FiberM0 (x ≫ f)) := IsScalarTower.of_compHom A B _
  let : Module A (FiberM0 (y ≫ f)) := Module.compHom (FiberM0 (y ≫ f)) f.hom
  let : IsScalarTower A B (FiberM0 (y ≫ f)) := IsScalarTower.of_compHom A B _
  have hi : IsBaseChange B (show FiberM0 x →ₗ[A] FiberM0 (x ≫ f) from
      (fiberBaseChange f x).hom) := fiberBaseChange_cartesian f x
  have hj : IsBaseChange B (show FiberM0 y →ₗ[A] FiberM0 (y ≫ f) from
      (fiberBaseChange f y).hom) := fiberBaseChange_cartesian f y
  exact bijective_of_bc hi hj T.move (sl2ActMap g (T.det hg) _ _ (T.xy hg)).hom
    (sl2_bij _ _ _) (fun m => T.satisfies_move m hg)

variable {G : Diagram.{u}}

structure LocalSystem (G : Diagram.{u}) where
  atPt : ∀ {A : CommRingCat.{u}}, Point G A → (RUObj.{u} ⟶ A)
  data : ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) {x : Point G A} {y : Point G B},
    ((change G f).obj x ⟶ y) → LocalMatrix (atPt x ≫ f) (atPt y)
  one : ∀ {A : CommRingCat.{u}} (x : Point G A),
    (data (𝟙 A) (unitArrow x)).represents (𝟙 A) 1
  mul : ∀ {A B C D : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {x : Point G A} {y : Point G B} {z : Point G C}
    (a : (change G f).obj x ⟶ y) (b : (change G g).obj y ⟶ z)
    (k : C ⟶ D) {l r : Mat D},
    (data f a).represents (g ≫ k) l → (data g b).represents k r →
      (data (f ≫ g) (composite f g a b)).represents k (r * l)

namespace LocalSystem

variable (T : LocalSystem G) {v : Point G A} {w : Point G B} {z : Point G C}

def step (f : A ⟶ B) (a : (change G f).obj v ⟶ w) :
    FiberM0 (T.atPt v) ⟶ (ModuleCat.restrictScalars f.hom).obj (FiberM0 (T.atPt w)) :=
  fiberBaseChange f (T.atPt v) ≫
    (ModuleCat.restrictScalars f.hom).map (ModuleCat.ofHom (T.data f a).move)

lemma step_cartesian (f : A ⟶ B) (a : (change G f).obj v ⟶ w) :
    Cartesian f (T.step f a) := by
  let : Algebra A B := f.hom.toAlgebra
  let : Module A (FiberM0 (T.atPt v ≫ f)) :=
    Module.compHom (FiberM0 (T.atPt v ≫ f)) f.hom
  let : IsScalarTower A B (FiberM0 (T.atPt v ≫ f)) := IsScalarTower.of_compHom A B _
  let : Module A (FiberM0 (T.atPt w)) := Module.compHom (FiberM0 (T.atPt w)) f.hom
  let : IsScalarTower A B (FiberM0 (T.atPt w)) := IsScalarTower.of_compHom A B _
  have h : IsBaseChange B (show FiberM0 (T.atPt v) →ₗ[A] FiberM0 (T.atPt v ≫ f)
      from (fiberBaseChange f (T.atPt v)).hom) := fiberBaseChange_cartesian f (T.atPt v)
  let e := LinearEquiv.ofBijective (T.data f a).move (T.data f a).bijective
  refine IsBaseChange.of_equiv (h.equiv.trans e) ?_
  intro m
  rw [LinearEquiv.trans_apply, h.equiv_tmul, one_smul]
  rfl

lemma step_dual (f : A ⟶ B) (a : (change G f).obj v ⟶ w) (k : B ⟶ C)
    {g : Mat C} (hg : (T.data f a).represents k g) (μ : DualPoly A) :
    fiberBaseChange k (T.atPt w) (T.step f a (dualToFiber (T.atPt v) μ)) =
      dualToFiber (T.atPt w ≫ k) (sl2Dual g (coeffPush (f ≫ k) μ)) := by
  change fiberBaseChange k (T.atPt w)
    ((T.data f a).move (rise f (show T.atPt v ≫ f = T.atPt v ≫ f from rfl)
      (dualToFiber (T.atPt v) μ))) = _
  rw [rise_dual, (T.data f a).move_dual hg, coeffPush_comp]

lemma step_id (v : Point G A) (m : FiberM0 (T.atPt v)) :
    T.step (𝟙 A) (unitArrow v) m = m := by
  obtain ⟨μ, rfl⟩ := dualToFiber_surj _ m
  have h := T.step_dual _ _ _ (T.one v) μ
  have hc : coeffPush (𝟙 A ≫ 𝟙 A) μ = μ := coeffPush_id μ
  rw [hc, show sl2Dual 1 μ = μ from sl2DualFun_one _] at h
  exact (rise_id (x := T.atPt v) _).symm.trans h

lemma step_comp (f : A ⟶ B) (g : B ⟶ C)
    (a : (change G f).obj v ⟶ w) (b : (change G g).obj w ⟶ z)
    (m : FiberM0 (T.atPt v)) :
    T.step (f ≫ g) (composite f g a b) m = T.step g b (T.step f a m) := by
  obtain ⟨μ, rfl⟩ := dualToFiber_surj _ m
  obtain ⟨D, i, hi, s, hs⟩ := (T.data f a).cover
  obtain ⟨E, j, hj, t, ht⟩ := (T.data g b).cover
  obtain ⟨F, i', j', hq, hj'⟩ := ff_join i (g ≫ j) hi
  let k := j ≫ j'
  have hk : k.hom.FaithfullyFlat := RingHom.FaithfullyFlat.stableUnderComposition j.hom j'.hom hj hj'
  have hl := (T.data f a).change hs i'
  rw [hq, Category.assoc] at hl
  have hr := (T.data g b).change ht j'
  have hcomp := T.mul f g a b k hl hr
  obtain ⟨ν, hn⟩ := dualToFiber_surj (T.atPt w) (T.step f a (dualToFiber (T.atPt v) μ))
  have hmid := T.step_dual f a (g ≫ k) hl μ
  rw [← hn] at hmid
  have hm : dualToFiber (T.atPt w ≫ g ≫ k) (coeffPush (g ≫ k) ν) =
      dualToFiber (T.atPt w ≫ g ≫ k) (sl2Dual (s.map i'.hom) (coeffPush (f ≫ g ≫ k) μ)) :=
    (rise_dual (g ≫ k) (show T.atPt w ≫ g ≫ k = T.atPt w ≫ g ≫ k from rfl) ν).symm.trans hmid
  apply rise_inj k (show T.atPt z ≫ k = T.atPt z ≫ k from rfl) hk
  refine (T.step_dual _ _ k hcomp μ).trans ?_
  rw [← hn]
  refine Eq.trans ?_ (T.step_dual g b k hr ν).symm
  have ht' := congrArg (sl2ActMap (t.map j'.hom) ((T.data g b).det hr)
    ((T.atPt w ≫ g) ≫ k) (T.atPt z ≫ k) ((T.data g b).xy hr)) hm.symm
  erw [sl2ActMap_comp_dualToFiber, sl2ActMap_comp_dualToFiber] at ht'
  rw [Category.assoc]
  exact (congrArg (dualToFiber (T.atPt z ≫ k))
    (sl2DualFun_mul (t.map j'.hom) (s.map i'.hom) (coeffPush (f ≫ g ≫ k) μ)).symm).trans ht'

def sheaf : QC G where
  val v := FiberM0 (T.atPt v)
  res := fun {_ _} f {_ _} a => T.step f a
  cartesian := fun {_ _} f {_ _} a => T.step_cartesian f a
  identity v m := T.step_id v m
  composition := fun {_ _ _} f g {_ _ _} a b m => T.step_comp f g a b m

end LocalSystem
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

variable {A : CommRingCat.{u}}

lemma fiber_zero (x : RUObj.{u} ⟶ A) (r s : A)
    (h : r * x.hom X0 + s * x.hom X1 = 1) : Subsingleton (FiberM0 x) := by
  let : Algebra RU.{u} A := x.hom.toAlgebra
  exact tensor_M0_eq_zero_of_isUnit_span r s h

lemma fiber_eq_local (x : RUObj.{u} ⟶ A) (a b : FiberM0 x)
    (h : ∀ (B : CommRingCat.{u}) [IsLocalRing B] (f : A ⟶ B),
      fiberBaseChange f x a = fiberBaseChange f x b) : a = b := by
  by_contra ne
  have hne : (1 : A) • a ≠ (1 : A) • b := by simpa only [one_smul] using ne
  obtain ⟨P, hP, hp⟩ := (Module.eqIdeal A a b).exists_le_maximal
    ((Ideal.ne_top_iff_one _).mpr hne)
  let B := CommRingCat.of (Localization.AtPrime P)
  let f : A ⟶ B := CommRingCat.ofHom (algebraMap A (Localization.AtPrime P))
  let : Module A (FiberM0 (x ≫ f)) := Module.compHom _ f.hom
  let : IsScalarTower A (Localization.AtPrime P) (FiberM0 (x ≫ f)) :=
    IsScalarTower.of_compHom A (Localization.AtPrime P) _
  let i : FiberM0 x →ₗ[A] FiberM0 (x ≫ f) := (fiberBaseChange f x).hom
  have hi : IsBaseChange (Localization.AtPrime P) i :=
    base_algebra (D := Localization.AtPrime P) (M := FiberM0 x) (N := FiberM0 (x ≫ f))
      _ (fiberBaseChange_cartesian f x)
  have : IsLocalizedModule P.primeCompl i :=
    (isLocalizedModule_iff_isBaseChange P.primeCompl (Localization.AtPrime P) _).mpr hi
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists P.primeCompl i).mp
    (show i a = i b from h (CommRingCat.of (Localization.AtPrime P)) f)
  exact s.2 (hp hs)

lemma fiber_agree (x : RUObj.{u} ⟶ A) (g h : Mat A)
    (he : ∀ (B : CommRingCat.{u}) [IsLocalRing B] (f : A ⟶ B),
      g.map f.hom = h.map f.hom ∨
      ∃ r s : B, r * (x ≫ f).hom X0 + s * (x ≫ f).hom X1 = 1) (μ : DualPoly A) :
    dualToFiber x (sl2Dual g μ) = dualToFiber x (sl2Dual h μ) := by
  apply fiber_eq_local
  intro B _ f
  rcases he B f with e | ⟨r, s, e⟩
  · change rise f (show x ≫ f = x ≫ f from rfl) _ = rise f (show x ≫ f = x ≫ f from rfl) _
    rw [rise_dual, rise_dual, coeffPush_sl2, coeffPush_sl2, e]
  · exact (fiber_zero (x ≫ f) r s e).elim _ _

def atIdentity : FiberM0 (𝟙 RUObj.{u}) ≃ₗ[RU.{u}] M0.{u} := by
  let x := 𝟙 RUObj.{u}
  let d : FiberM0 x ⟶ ModuleCat.of RU.{u} M0.{u} :=
    fiberLift x (ModuleCat.of RU.{u} M0.{u}) (fun m => m) (fun _ _ => rfl) (fun _ _ => rfl)
  let e : M0.{u} →ₗ[RU.{u}] FiberM0 x :=
    { toFun := fiberTmul x 1
      map_add' := fiberTmul_add_right x 1
      map_smul' := fun a m => by
        change fiberTmul x 1 (a • m) = a • fiberTmul x 1 m
        erw [← fiberTmul_smul_RU, fiberTmul_smul_left, one_mul, mul_one]
        rfl }
  refine LinearEquiv.ofLinearMap d.hom e ?_ ?_
  · apply LinearMap.ext
    intro m
    change (1 : RU.{u}) • m = m
    rw [one_smul]
  · apply LinearMap.ext
    intro v
    refine fiber_induction x (P := fun t => e (d t) = t) (by simp) ?_ ?_ v
    · intro a m
      change fiberTmul x 1 (a • m) = fiberTmul x a m
      rw [← fiberTmul_smul_RU, one_mul]; rfl
    · intro t s ht hs
      rw [map_add, map_add, ht, hs]

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

variable {A B C : CommRingCat.{u}}
abbrev Coord (A : CommRingCat.{u}) := RUObj.{u} ⟶ A

def xy {A : CommRingCat.{u}} (x : Coord A) : Fin 2 → A := ![x.hom X0, x.hom X1]
def FreeAt (x : Coord A) : Prop := ∃ r s : A, r * x.hom X0 + s * x.hom X1 = 1

def moveN (x : Coord A) (n : ℤ) : Mat A :=
  1 + (n : A) • Nmat (x.hom X0) (x.hom X1)

def GoodMat (x y : Coord A) (g : Mat A) : Prop := g.det = 1 ∧ g *ᵥ xy x = xy y

def ShiftEq (x : Coord A) (g h : Mat A) : Prop :=
  ∃ n : ℤ, (n = 0 ∨ FreeAt x) ∧ h = g * moveN x n

def Orbit (x : Coord A) (g h : Mat A) : Prop :=
  ∀ (B : CommRingCat.{u}) [IsLocalRing B] (f : A ⟶ B),
    ShiftEq (x ≫ f) (g.map f.hom) (h.map f.hom)

section RingLemmas

lemma mat_map_mul (f : A ⟶ B) (g h : Mat A) :
    (g * h).map f.hom = g.map f.hom * h.map f.hom :=
  map_mul f.hom.mapMatrix g h

lemma mat_map_one (f : A ⟶ B) : (1 : Mat A).map f.hom = 1 :=
  map_one f.hom.mapMatrix

lemma mat_map_comp (f : A ⟶ B) (k : B ⟶ C) (g : Mat A) :
    (g.map f.hom).map k.hom = g.map (f ≫ k).hom := rfl

lemma mat_map_inv (f : A ⟶ B) (g : Mat A) :
    (sl2Inv g).map f.hom = sl2Inv (g.map f.hom) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Inv]

lemma mat_map_det (f : A ⟶ B) (g : Mat A) :
    (g.map f.hom).det = f.hom g.det := (f.hom.map_det g).symm

lemma xy_next (x : Coord A) (f : A ⟶ B) : xy (x ≫ f) = f.hom ∘ xy x := by
  ext i; fin_cases i <;> rfl

lemma moveN_zero (x : Coord A) : moveN x 0 = 1 := by simp [moveN]

lemma moveN_add (x : Coord A) (a b : ℤ) : moveN x a * moveN x b = moveN x (a+b) := by
  simp only [moveN, one_add_smul_Nmat_mul, Int.cast_add]

lemma moveN_next (x : Coord A) (a : ℤ) (f : A ⟶ B) :
    (moveN x a).map f.hom = moveN (x ≫ f) a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [moveN, Nmat]

variable {x y z : Coord A} {g h k l : Mat A}

lemma FreeAt.next (hx : FreeAt x) (f : A ⟶ B) : FreeAt (x ≫ f) := by
  obtain ⟨r, s, e⟩ := hx
  exact ⟨f.hom r, f.hom s, by simpa using congrArg f.hom e⟩

lemma GoodMat.one (x : Coord A) : GoodMat x x 1 := ⟨det_one, one_mulVec _⟩

lemma GoodMat.mul (hg : GoodMat x y g) (hh : GoodMat y z h) : GoodMat x z (h*g) := by
  exact ⟨by rw [det_mul, hg.1, hh.1, one_mul], by rw [← mulVec_mulVec, hg.2, hh.2]⟩

lemma GoodMat.inv (hg : GoodMat x y g) : GoodMat y x (sl2Inv g) := by
  have hd := hg.1
  refine ⟨?_, by rw [← hg.2, mulVec_mulVec, sl2Inv_mul g hd, one_mulVec]⟩
  rw [det_fin_two] at hd
  simp only [det_fin_two, sl2Inv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination hd

lemma GoodMat.next (hg : GoodMat x y g) (f : A ⟶ B) :
    GoodMat (x ≫ f) (y ≫ f) (g.map f.hom) := by
  refine ⟨by rw [mat_map_det, hg.1, map_one], ?_⟩
  rw [xy_next, xy_next]
  ext i
  exact (RingHom.map_mulVec f.hom g (xy x) i).symm.trans (congrArg (fun v => f.hom (v i)) hg.2)

lemma GoodMat.conj (hg : GoodMat x y g) (n : ℤ) : moveN y n * g = g * moveN x n := by
  have he := mul_Nmat_eq g hg.1 (x.hom X0) (x.hom X1)
  change g * Nmat _ _ = Nmat ((g *ᵥ xy x) 0) ((g *ᵥ xy x) 1) * g at he
  rw [hg.2] at he
  unfold moveN
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, he]
  rfl

lemma GoodMat.free (hg : GoodMat x y g) (hy : FreeAt y) : FreeAt x := by
  obtain ⟨r, s, hs⟩ := hy
  have h0 := congrFun hg.2 0
  have h1 := congrFun hg.2 1
  simp [xy, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  refine ⟨r * g 0 0 + s * g 1 0, r * g 0 1 + s * g 1 1, ?_⟩
  rw [← hs, ← h0, ← h1]
  ring

lemma ShiftEq.refl (x : Coord A) (g : Mat A) : ShiftEq x g g :=
  ⟨0, Or.inl rfl, by rw [moveN_zero, mul_one]⟩

lemma ShiftEq.symm (e : ShiftEq x g h) : ShiftEq x h g := by
  obtain ⟨n, hn, rfl⟩ := e
  exact ⟨-n, hn.imp_left (fun e => by simp [e]),
    by rw [mul_assoc, moveN_add, add_neg_cancel, moveN_zero, mul_one]⟩

lemma ShiftEq.trans (e : ShiftEq x g h) (d : ShiftEq x h k) : ShiftEq x g k := by
  obtain ⟨n, hn, rfl⟩ := e
  obtain ⟨m, hm, rfl⟩ := d
  refine ⟨n + m, ?_, by rw [mul_assoc, moveN_add]⟩
  by_cases he : FreeAt x
  · exact Or.inr he
  · exact Or.inl (by rw [hn.resolve_right he, hm.resolve_right he, add_zero])

lemma ShiftEq.next (e : ShiftEq x g h) (f : A ⟶ B) :
    ShiftEq (x ≫ f) (g.map f.hom) (h.map f.hom) := by
  obtain ⟨n, hn, rfl⟩ := e
  exact ⟨n, hn.imp_right (fun e => e.next f), by rw [mat_map_mul, moveN_next]⟩

lemma ShiftEq.mul (a : ShiftEq x g h) (b : ShiftEq y k l)
    (hg : GoodMat x y g) : ShiftEq x (k*g) (l*h) := by
  obtain ⟨n, hn, rfl⟩ := a
  obtain ⟨m, hm, rfl⟩ := b
  have h1 : ShiftEq x (k * g) ((k * moveN y m) * g) :=
    ⟨m, hm.imp_right hg.free, by rw [mul_assoc, hg.conj, mul_assoc]⟩
  exact h1.trans ⟨n, hn, by simp only [mul_assoc]⟩

lemma ShiftEq.inv (a : ShiftEq x g h) (hg : GoodMat x y g) (hh : GoodMat x y h) :
    ShiftEq y (sl2Inv g) (sl2Inv h) := by
  obtain ⟨n, hn, rfl⟩ := a
  refine ⟨-n, hn.imp (fun e => by simp [e]) hg.inv.free, ?_⟩
  have eq : (g * moveN x n) * (sl2Inv g * moveN y (-n)) = 1 := by
    rw [← hg.conj, ← mul_assoc, mul_assoc (moveN y n), mul_sl2Inv g hg.1,
      mul_one, moveN_add, add_neg_cancel, moveN_zero]
  exact (left_inv_eq_right_inv (sl2Inv_mul _ hh.1) eq)

lemma Orbit.refl (x : Coord A) (g : Mat A) : Orbit x g g :=
  fun _ _ _ => ShiftEq.refl _ _

lemma Orbit.symm (e : Orbit x g h) : Orbit x h g := fun B _ f => (e B f).symm

lemma Orbit.trans (e : Orbit x g h) (d : Orbit x h k) : Orbit x g k :=
  fun B _ f => (e B f).trans (d B f)

lemma Orbit.next (e : Orbit x g h) (f : A ⟶ B) :
    Orbit (x ≫ f) (g.map f.hom) (h.map f.hom) := fun C _ k => e C (f ≫ k)

lemma Orbit.mul (a : Orbit x g h) (b : Orbit y k l)
    (hg : GoodMat x y g) : Orbit x (k*g) (l*h) := by
  intro B _ f
  rw [mat_map_mul, mat_map_mul]
  exact (a B f).mul (b B f) (hg.next f)

lemma Orbit.inv (a : Orbit x g h) (hg : GoodMat x y g) (hh : GoodMat x y h) :
    Orbit y (sl2Inv g) (sl2Inv h) := by
  intro B _ f
  rw [mat_map_inv, mat_map_inv]
  exact (a B f).inv (hg.next f) (hh.next f)

end RingLemmas
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section
variable {A B C : CommRingCat.{u}}

lemma ff_local [IsLocalRing A] (f : A ⟶ B) (hf : f.hom.FaithfullyFlat) :
    ∃ (C : CommRingCat.{u}) (_ : IsLocalRing C) (k : B ⟶ C),
      (f ≫ k).hom.FaithfullyFlat ∧ IsLocalHom (f ≫ k).hom := by
  obtain ⟨q, hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hf).2
    ⟨IsLocalRing.maximalIdeal A, inferInstance⟩
  let C := CommRingCat.of (Localization.AtPrime q.asIdeal)
  let k : B ⟶ C := CommRingCat.ofHom (algebraMap B (Localization.AtPrime q.asIdeal))
  have eq : Ideal.comap f.hom q.asIdeal = IsLocalRing.maximalIdeal A :=
    congrArg PrimeSpectrum.asIdeal hq
  have h : IsLocalHom (f ≫ k).hom := by
    constructor
    intro a ha
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← eq]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q.asIdeal)
      q.asIdeal (f.hom a)).mp ha
  have hk : k.hom.Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ q.asIdeal.primeCompl)
  have hflat : (f ≫ k).hom.Flat := hf.flat.comp hk
  let : Algebra A C := (f ≫ k).hom.toAlgebra
  let : Module.Flat A C := hflat
  have : IsLocalRing C := inferInstanceAs (IsLocalRing (Localization.AtPrime q.asIdeal))
  have : IsLocalHom (algebraMap A C) := h
  exact ⟨C, ‹IsLocalRing C›, k, Module.FaithfullyFlat.of_flat_of_isLocalHom, h⟩

lemma ShiftEq.reflect [IsLocalRing B] (f : A ⟶ B) (hf : f.hom.FaithfullyFlat)
    [IsLocalHom f.hom] {x : Coord A} {g h : Mat A}
    (e : ShiftEq (x ≫ f) (g.map f.hom) (h.map f.hom)) : ShiftEq x g h := by
  obtain ⟨n, hn, he⟩ := e
  refine ⟨n, hn.imp_right ?_, ?_⟩
  · rintro ⟨r, s, hs⟩
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hs with hr | ht
    · have hu := (isUnit_map_iff f.hom (x.hom X0)).mp (isUnit_of_mul_isUnit_right hr)
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      exact ⟨v, 0, by rw [zero_mul, add_zero, hv]⟩
    · have hu := (isUnit_map_iff f.hom (x.hom X1)).mp (isUnit_of_mul_isUnit_right ht)
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      exact ⟨0, v, by rw [zero_mul, zero_add, hv]⟩
  · rw [← moveN_next, ← mat_map_mul] at he
    ext i j
    exact hf.injective (congrArg (fun k => k i j) he)

lemma Orbit.reflect (f : A ⟶ B) (hf : f.hom.FaithfullyFlat)
    {x : Coord A} {g h : Mat A} (e : Orbit (x ≫ f) (g.map f.hom) (h.map f.hom)) :
    Orbit x g h := by
  intro C _ i
  obtain ⟨D, l, r, w, hr⟩ := ff_join f i hf
  obtain ⟨E, hl, k, hk, hj⟩ := ff_local r hr
  have H := e E (l ≫ k)
  rw [Category.assoc, mat_map_comp, mat_map_comp, ← Category.assoc f, w,
    Category.assoc i] at H
  exact ShiftEq.reflect (r ≫ k) hk H

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped TensorProduct
universe u
noncomputable section

variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}

def FFC (k : A ⟶ B) : Prop := k.hom.FaithfullyFlat ∧ k.hom.FinitePresentation

lemma FFC.id (A : CommRingCat.{u}) : FFC (𝟙 A) :=
  ⟨RingHom.FaithfullyFlat.of_bijective Function.bijective_id, RingHom.FinitePresentation.id A⟩

lemma FFC.comp {i : A ⟶ B} {j : B ⟶ C} (hi : FFC i) (hj : FFC j) : FFC (i ≫ j) :=
  ⟨RingHom.FaithfullyFlat.stableUnderComposition _ _ hi.1 hj.1, hj.2.comp hi.2⟩

def atMap (x : X ⟶ U.{u}) (f : Spec A ⟶ X) : Coord A := Spec.preimage (f ≫ x)

lemma atMap_change (x : X ⟶ U.{u}) (f : Spec A ⟶ X) (k : A ⟶ B) :
    atMap x (Spec.map k ≫ f) = atMap x f ≫ k := by
  simp [atMap]

lemma atMap_comp (x : X ⟶ U.{u}) (g : Y ⟶ X) (f : Spec A ⟶ Y) :
    atMap (g ≫ x) f = atMap x (f ≫ g) := by simp [atMap]

structure Seed (x y : X ⟶ U.{u}) where
  mem : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ X) → Mat A → Prop
  valid : ∀ {A : CommRingCat.{u}} {f : Spec A ⟶ X} {g : Mat A},
    mem f g → GoodMat (atMap x f) (atMap y f) g
  stable : ∀ {A B : CommRingCat.{u}} {f : Spec A ⟶ X} {g : Mat A},
    mem f g → ∀ k : A ⟶ B, mem (Spec.map k ≫ f) (g.map k.hom)
  compat : ∀ {A : CommRingCat.{u}} {f : Spec A ⟶ X} {g h : Mat A},
    mem f g → mem f h → Orbit (atMap x f) g h
  live : ∀ {A : CommRingCat.{u}} (f : Spec A ⟶ X),
    ∃ (B : CommRingCat.{u}) (k : A ⟶ B), FFC k ∧ ∃ g, mem (Spec.map k ≫ f) g

structure Plot (x y : X ⟶ U.{u}) extends Seed x y where
  saturated : ∀ {A : CommRingCat.{u}} (f : Spec A ⟶ X) (g : Mat A),
    GoodMat (atMap x f) (atMap y f) g →
    (∀ (B : CommRingCat.{u}) (k : A ⟶ B) (h : Mat B),
      mem (Spec.map k ≫ f) h → Orbit (atMap x f ≫ k) (g.map k.hom) h) → mem f g

variable {x y z w : X ⟶ U.{u}} {f : Spec A ⟶ X} {g h : Mat A}

def Seed.test (S : Seed x y) (f : Spec A ⟶ X) (g : Mat A) : Prop :=
  GoodMat (atMap x f) (atMap y f) g ∧
    ∀ (B : CommRingCat.{u}) (k : A ⟶ B) (h : Mat B), S.mem (Spec.map k ≫ f) h →
      Orbit (atMap x f ≫ k) (g.map k.hom) h

lemma Seed.test_mem (S : Seed x y) (hg : S.mem f g) : S.test f g := by
  refine ⟨S.valid hg, fun B k h hh => ?_⟩
  rw [← atMap_change]
  exact S.compat (S.stable hg k) hh

def Seed.close (S : Seed x y) : Plot x y where
  mem := S.test
  valid := fun e => e.1
  stable := by
    intro A B f g e k
    refine ⟨?_, ?_⟩
    · rw [atMap_change, atMap_change]
      exact e.1.next k
    · intro C l h hh
      rw [← Category.assoc, ← Spec.map_comp] at hh
      rw [atMap_change, Category.assoc, mat_map_comp]
      exact e.2 C (k ≫ l) h hh
  compat := by
    intro A f g h hg hh
    obtain ⟨B, k, hk, m, hm⟩ := S.live f
    exact Orbit.reflect k hk.1 ((hg.2 B k m hm).trans (hh.2 B k m hm).symm)
  live := by
    intro A f
    obtain ⟨B, k, hk, m, hm⟩ := S.live f
    exact ⟨B, k, hk, m, S.test_mem hm⟩
  saturated := by
    intro A f g he ht
    exact ⟨he, fun B k h hh => ht B k h (S.test_mem hh)⟩

lemma Seed.close_mem (S : Seed x y) (e : S.mem f g) : S.close.mem f g := S.test_mem e

namespace Plot

lemma ext_mem {a b : Plot x y}
    (e : ∀ (A : CommRingCat.{u}) (f : Spec A ⟶ X) (g : Mat A), a.mem f g ↔ b.mem f g) :
    a = b := by
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      cases a
      cases b
      congr
      funext A f g
      exact propext (e A f g)

lemma ext_orbit {a b : Plot x y}
    (e : ∀ (A : CommRingCat.{u}) (f : Spec A ⟶ X) (g h : Mat A),
      a.mem f g → b.mem f h → Orbit (atMap x f) g h) : a = b := by
  apply ext_mem
  intro A f g
  constructor
  · intro hg
    apply b.saturated f g (a.valid hg)
    intro B k h hh
    rw [← atMap_change]
    exact e _ _ _ _ (a.stable hg k) hh
  · intro hg
    apply a.saturated f g (b.valid hg)
    intro B k h hh
    rw [← atMap_change]
    exact (e _ _ _ _ hh (b.stable hg k)).symm

lemma ext_live {a b : Plot x y}
    (e : ∀ (A : CommRingCat.{u}) (f : Spec A ⟶ X),
      ∃ (B : CommRingCat.{u}) (k : A ⟶ B), k.hom.FaithfullyFlat ∧
        ∃ g, a.mem (Spec.map k ≫ f) g ∧ b.mem (Spec.map k ≫ f) g) : a = b := by
  apply ext_orbit
  intro A f g h hg hh
  obtain ⟨B, k, hk, m, hma, hmb⟩ := e A f
  apply Orbit.reflect k hk
  rw [← atMap_change]
  exact (a.compat (a.stable hg k) hma).trans (b.compat hmb (b.stable hh k))

lemma ext_le {a b : Plot x y} (e : ∀ (A : CommRingCat.{u}) (f : Spec A ⟶ X) (g : Mat A),
    a.mem f g → b.mem f g) : a = b :=
  ext_orbit fun _ _ _ _ ha hb => b.compat (e _ _ _ ha) hb

lemma contains (a : Plot x y) (hg : a.mem f g) (hh : GoodMat (atMap x f) (atMap y f) h)
    (e : Orbit (atMap x f) g h) : a.mem f h := by
  apply a.saturated _ _ hh
  intro B k m hm
  apply (e.symm.next k).trans
  rw [← atMap_change]
  exact a.compat (a.stable hg k) hm

def pull (a : Plot x y) (p : Y ⟶ X) : Plot (p ≫ x) (p ≫ y) where
  mem f g := a.mem (f ≫ p) g
  valid := by
    intro A f g hg
    rw [atMap_comp, atMap_comp]
    exact a.valid hg
  stable := by
    intro A B f g hg k
    change a.mem ((_ ≫ _) ≫ _) _
    rw [Category.assoc]
    exact a.stable hg k
  compat := by
    intro A f g h hg hh
    rw [atMap_comp]; exact a.compat hg hh
  live := by
    intro A f
    obtain ⟨B, k, hk, g, hg⟩ := a.live (f ≫ p)
    refine ⟨B, k, hk, g, ?_⟩
    change a.mem ((_ ≫ _) ≫ _) _
    rwa [Category.assoc]
  saturated := by
    intro A f g e h
    rw [atMap_comp, atMap_comp] at e
    apply a.saturated _ _ e
    intro B k m hm
    rw [← atMap_comp]
    exact h B k m (by change a.mem ((_ ≫ _) ≫ _) _; rwa [Category.assoc])

def idSeed (x : X ⟶ U.{u}) : Seed x x where
  mem _ g := g = 1
  valid := by rintro A f _ rfl; exact GoodMat.one _
  stable := by rintro A B f _ rfl k; exact mat_map_one k
  compat := by rintro A f _ _ rfl rfl; exact Orbit.refl _ _
  live := fun {_} _ => ⟨_, 𝟙 _, FFC.id _, 1, rfl⟩

def ident (x : X ⟶ U.{u}) := (idSeed x).close

lemma ident_mem (x : X ⟶ U.{u}) (f : Spec A ⟶ X) : (ident x).mem f 1 :=
  (idSeed x).close_mem rfl

def invSeed (a : Plot x y) : Seed y x where
  mem f g := ∃ h, a.mem f h ∧ g = sl2Inv h
  valid := by rintro A f _ ⟨h, hh, rfl⟩; exact (a.valid hh).inv
  stable := by rintro A B f _ ⟨h, hh, rfl⟩ k; exact ⟨_, a.stable hh k, mat_map_inv k h⟩
  compat := by
    rintro A f _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact (a.compat hg hh).inv (a.valid hg) (a.valid hh)
  live := by
    intro A f
    obtain ⟨B, k, hk, g, hg⟩ := a.live f
    exact ⟨B, k, hk, _, g, hg, rfl⟩

def reverse (a : Plot x y) : Plot y x := a.invSeed.close

lemma inv_mem (a : Plot x y) (hg : a.mem f g) : a.reverse.mem f (sl2Inv g) :=
  a.invSeed.close_mem ⟨_, hg, rfl⟩

lemma pair_live (a : Plot x y) (b : Plot y z) (f : Spec A ⟶ X) :
    ∃ (B : CommRingCat.{u}) (k : A ⟶ B), FFC k ∧
      ∃ g h, a.mem (Spec.map k ≫ f) g ∧ b.mem (Spec.map k ≫ f) h := by
  obtain ⟨B, i, hi, g, hg⟩ := a.live f
  obtain ⟨C, j, hj, h, hh⟩ := b.live (Spec.map i ≫ f)
  refine ⟨C, i ≫ j, hi.comp hj, g.map j.hom, h, ?_, ?_⟩
  · rw [Spec.map_comp, Category.assoc]
    exact a.stable hg j
  · rwa [Spec.map_comp, Category.assoc]

def compSeed (a : Plot x y) (b : Plot y z) : Seed x z where
  mem f m := ∃ g h, a.mem f g ∧ b.mem f h ∧ m = h * g
  valid := by
    rintro A f _ ⟨g, h, hg, hh, rfl⟩
    exact (a.valid hg).mul (b.valid hh)
  stable := by
    rintro A B f _ ⟨g, h, hg, hh, rfl⟩ k
    exact ⟨_, _, a.stable hg k, b.stable hh k, mat_map_mul k _ _⟩
  compat := by
    rintro A f _ _ ⟨g, h, hg, hh, rfl⟩ ⟨l, r, hl, hr, rfl⟩
    exact (a.compat hg hl).mul (b.compat hh hr) (a.valid hg)
  live := by
    intro A f
    obtain ⟨B, k, hk, g, h, hg, hh⟩ := a.pair_live b f
    exact ⟨B, k, hk, _, g, h, hg, hh, rfl⟩

def comp (a : Plot x y) (b : Plot y z) : Plot x z := (a.compSeed b).close

lemma comp_mem (a : Plot x y) (b : Plot y z) (hg : a.mem f g) (hh : b.mem f h) :
    (a.comp b).mem f (h*g) := (a.compSeed b).close_mem ⟨_, _, hg, hh, rfl⟩

end Plot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}
variable {x y z w : X ⟶ U.{u}}

namespace Plot

theorem id_comp (a : Plot x y) : (ident x).comp a = a := by
  apply ext_live
  intro A f
  obtain ⟨B, k, hk, g, hg⟩ := a.live f
  exact ⟨B, k, hk.1, g, by simpa only [mul_one] using comp_mem _ _ (ident_mem x _) hg, hg⟩

theorem comp_id (a : Plot x y) : a.comp (ident y) = a := by
  apply ext_live
  intro A f
  obtain ⟨B, k, hk, g, hg⟩ := a.live f
  exact ⟨B, k, hk.1, g, by simpa only [one_mul] using comp_mem _ _ hg (ident_mem y _), hg⟩

theorem comp_inv (a : Plot x y) : a.comp a.reverse = ident x := by
  apply ext_live
  intro A f
  obtain ⟨B, k, hk, g, hg⟩ := a.live f
  exact ⟨B, k, hk.1, 1, by simpa only [sl2Inv_mul g (a.valid hg).1] using a.comp_mem a.reverse hg (a.inv_mem hg), ident_mem _ _⟩

theorem inv_comp (a : Plot x y) : a.reverse.comp a = ident y := by
  apply ext_live
  intro A f
  obtain ⟨B, k, hk, g, hg⟩ := a.live f
  exact ⟨B, k, hk.1, 1, by simpa only [mul_sl2Inv g (a.valid hg).1] using a.reverse.comp_mem a (a.inv_mem hg) hg, ident_mem _ _⟩

theorem assoc (a : Plot x y) (b : Plot y z) (c : Plot z w) :
    (a.comp b).comp c = a.comp (b.comp c) := by
  apply ext_live
  intro A f
  obtain ⟨B, k, hk, g, h, hg, hh⟩ := a.pair_live b f
  obtain ⟨C, j, hj, l, hl⟩ := c.live (Spec.map k ≫ f)
  have G := a.stable hg j
  have H := b.stable hh j
  refine ⟨C, k ≫ j, (hk.comp hj).1, l * (h.map j.hom * g.map j.hom), ?_⟩
  rw [Spec.map_comp, Category.assoc]
  exact ⟨comp_mem _ _ (a.comp_mem b G H) hl,
    by rw [← mul_assoc]; exact comp_mem _ _ G (b.comp_mem c H hl)⟩

theorem pull_ident (x : X ⟶ U.{u}) (p : Y ⟶ X) :
    (ident x).pull p = ident (p ≫ x) := by
  apply ext_live
  intro A f
  exact ⟨A, 𝟙 _, (FFC.id _).1, 1, ident_mem x _, ident_mem _ _⟩

theorem pull_comp (a : Plot x y) (b : Plot y z) (p : Y ⟶ X) :
    (a.comp b).pull p = (a.pull p).comp (b.pull p) := by
  apply ext_live
  intro A f
  obtain ⟨B, k, hk, g, h, hg, hh⟩ := (a.pull p).pair_live (b.pull p) f
  exact ⟨B, k, hk.1, h*g, a.comp_mem b hg hh, comp_mem _ _ hg hh⟩

theorem ext_affine_ff {x y : Spec A ⟶ U.{u}} {a b : Plot x y} {k : A ⟶ B}
    (hk : k.hom.FaithfullyFlat) {g : Mat B}
    (ha : a.mem (Spec.map k) g) (hb : b.mem (Spec.map k) g) : a = b := by
  apply ext_live
  intro C f
  obtain ⟨D, i, j, he, hj⟩ := ff_join k (Spec.preimage f) hk
  refine ⟨D, j, hj, g.map i.hom, ?_⟩
  have E : Spec.map j ≫ f = Spec.map i ≫ Spec.map k := by
    rw [← Spec.map_comp, he, Spec.map_comp, Spec.map_preimage]
  rw [E]
  exact ⟨a.stable ha i, b.stable hb i⟩

theorem ext_affine {x y : Spec A ⟶ U.{u}} {a b : Plot x y} {g : Mat A}
    (ha : a.mem (𝟙 _) g) (hb : b.mem (𝟙 _) g) : a = b :=
  ext_affine_ff (FFC.id A).1 (g := g) (by simpa using ha) (by simpa using hb)

end Plot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}

namespace Plot

abbrev algebraCode (A : CommRingCat.{u}) (n : ℕ) (I : Ideal (MvPolynomial (Fin n) A)) :=
  CommRingCat.of (MvPolynomial (Fin n) A ⧸ I)

def record {x y : Spec A ⟶ U.{u}} (a : Plot x y) :
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) A)),
      (A ⟶ algebraCode A n I) → Mat (algebraCode A n I) → Prop :=
  fun _ _ k g => a.mem (Spec.map k) g

theorem record_injective {x y : Spec A ⟶ U.{u}} :
    Function.Injective (record (x := x) (y := y)) := by
  intro a b h
  obtain ⟨B, k, hk, g, hg⟩ := a.live (𝟙 _)
  rw [Category.comp_id] at hg
  apply ext_affine_ff hk.1 hg
  let : Algebra A B := k.hom.toAlgebra
  have : Algebra.FinitePresentation A B := hk.2
  obtain ⟨n, p, hp, _⟩ := Algebra.FinitePresentation.out (R := A) (A := B)
  let I := RingHom.ker p.toRingHom
  let e : (MvPolynomial (Fin n) A ⧸ I) ≃+* B :=
    RingHom.quotientKerEquivOfSurjective hp
  let i : B ⟶ algebraCode A n I := CommRingCat.ofHom e.symm.toRingHom
  let j : algebraCode A n I ⟶ B := CommRingCat.ofHom e.toRingHom
  have hi : i ≫ j = 𝟙 B := CommRingCat.hom_ext (RingHom.ext fun b => e.apply_symm_apply b)
  have hg' : b.mem (Spec.map (k ≫ i)) (g.map i.hom) := by
    change record b n I (k ≫ i) (g.map i.hom)
    rw [← h]
    change a.mem (Spec.map (k ≫ i)) _
    rw [Spec.map_comp]
    exact a.stable hg i
  have H := b.stable hg' j
  rw [← Spec.map_comp, Category.assoc, mat_map_comp, hi, Category.comp_id] at H
  exact H

theorem small_affine (x y : Spec A ⟶ U.{u}) : Small.{u} (Plot x y) :=
  small_of_injective record_injective

theorem ext_cover (x y : X ⟶ U.{u}) (a b : Plot x y) (𝒰 : X.OpenCover)
    (h : ∀ i, a.pull (𝒰.f i) = b.pull (𝒰.f i)) : a = b := by
  apply ext_orbit
  intro A f g m hg hm B _ k
  let p := Spec.map k ≫ f
  let i := 𝒰.idx (p (IsLocalRing.closedPoint B))
  have hi : Set.range p ⊆ (𝒰.f i).opensRange := by
    rintro _ ⟨t, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint t).map p.continuous).mem_open
      (𝒰.f i).opensRange.2 (𝒰.covers _)
  let q := IsOpenImmersion.lift (𝒰.f i) p hi
  have hq : q ≫ 𝒰.f i = p := IsOpenImmersion.lift_fac _ _ _
  have hg' : (b.pull (𝒰.f i)).mem q (g.map k.hom) := by
    rw [← h]
    change a.mem (q ≫ _) _
    rw [hq]
    exact a.stable hg k
  change b.mem (q ≫ _) _ at hg'
  rw [hq] at hg'
  have E := b.compat hg' (b.stable hm k) B (𝟙 B)
  change ShiftEq (atMap x (Spec.map k ≫ f) ≫ 𝟙 B) (g.map k.hom) (m.map k.hom) at E
  rwa [Category.comp_id, atMap_change] at E

instance small (x y : X ⟶ U.{u}) : Small.{u} (Plot x y) := by
  letI : ∀ i : X.affineCover.I₀,
      Small.{u} (Plot (X.affineCover.f i ≫ x) (X.affineCover.f i ≫ y)) :=
    fun i => small_affine _ _
  exact small_of_injective (f := fun a : Plot x y => fun i => a.pull (X.affineCover.f i))
    fun a b h => ext_cover x y a b X.affineCover (congrFun h)

end Plot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}

structure Spot (X : Scheme.{u}) where
  point : X ⟶ U.{u}

namespace Spot

variable {x y z : Spot X}

def encode : Plot x.point y.point ≃ Shrink.{u} (Plot x.point y.point) := equivShrink _

instance : Groupoid.{u} (Spot X) where
  Hom x y := Shrink.{u} (Plot x.point y.point)
  id x := encode (Plot.ident x.point)
  comp a b := encode ((encode.symm a).comp (encode.symm b))
  inv a := encode (encode.symm a).reverse
  id_comp := by
    intro x y a
    simp only [Equiv.symm_apply_apply, Plot.id_comp, Equiv.apply_symm_apply]
  comp_id := by
    intro x y a
    simp only [Equiv.symm_apply_apply, Plot.comp_id, Equiv.apply_symm_apply]
  assoc := by
    intro x y z w a b c
    simp only [Equiv.symm_apply_apply, Plot.assoc]
  inv_comp := by
    intro x y a
    simp only [Equiv.symm_apply_apply, Plot.inv_comp]
  comp_inv := by
    intro x y a
    simp only [Equiv.symm_apply_apply, Plot.comp_inv]

def decode : (x ⟶ y) ≃ Plot x.point y.point := encode.symm

lemma decode_id (x : Spot X) : decode (𝟙 x) = Plot.ident x.point :=
  encode.symm_apply_apply _

lemma decode_comp (a : x ⟶ y) (b : y ⟶ z) :
    decode (a ≫ b) = (decode a).comp (decode b) :=
  encode.symm_apply_apply _

def Holds (a : x ⟶ y) (f : Spec A ⟶ X) (g : Mat A) : Prop := (decode a).mem f g

lemma holds_id (x : Spot X) (f : Spec A ⟶ X) : Holds (𝟙 x) f 1 := by
  rw [Holds, decode_id]; exact Plot.ident_mem _ _

lemma holds_eq {x y : Spot X} (h : x = y) (f : Spec A ⟶ X) :
    Holds (eqToHom h) f 1 := by
  subst y; exact holds_id _ _

lemma holds_comp {a : x ⟶ y} {b : y ⟶ z} {f : Spec A ⟶ X} {m n : Mat A}
    (ha : Holds a f m) (hb : Holds b f n) : Holds (a ≫ b) f (n * m) := by
  rw [Holds, decode_comp]; exact Plot.comp_mem _ _ ha hb

lemma holds_pre {a : y ⟶ z} {f : Spec A ⟶ X} {m : Mat A}
    (h : x = y) (ha : Holds a f m) : Holds (eqToHom h ≫ a) f m := by
  subst x
  simpa using ha

lemma hext {x' y' : Spot X} {a : x ⟶ y} {b : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (e : ∀ (A : CommRingCat.{u}) (f : Spec A ⟶ X) (g : Mat A),
      Holds a f g ↔ Holds b f g) : HEq a b := by
  subst x' y'
  exact heq_of_eq (decode.injective (Plot.ext_mem e))

def back (p : Y ⟶ X) : Spot X ⥤ Spot Y where
  obj x := ⟨p ≫ x.point⟩
  map a := encode ((decode a).pull p)
  map_id := by
    intro x
    apply decode.injective
    rw [decode_id, decode_id]
    exact (encode.symm_apply_apply _).trans (Plot.pull_ident _ p)
  map_comp := by
    intro x y z a b
    apply decode.injective
    rw [decode_comp, decode_comp]
    simp only [decode, Equiv.symm_apply_apply, Plot.pull_comp]

lemma holds_back (p : Y ⟶ X) (a : x ⟶ y) (f : Spec A ⟶ Y) (g : Mat A) :
    Holds ((back p).map a) f g ↔ Holds a (f ≫ p) g := by
  change (decode (decode.symm ((decode a).pull p))).mem f g ↔ _
  rw [Equiv.apply_symm_apply]
  rfl

lemma back_id (X : Scheme.{u}) : back (𝟙 X) = 𝟭 (Spot X) := by
  have h : ∀ x : Spot X, (back (𝟙 X)).obj x = x :=
    fun x => congrArg Spot.mk (Category.id_comp x.point)
  apply Functor.hext h
  intro x y a
  apply hext (h x) (h y)
  intro A f g
  rw [holds_back, Category.comp_id]
  rfl

lemma back_comp (p : Y ⟶ X) (q : Z ⟶ Y) :
    back (q ≫ p) = back p ⋙ back q := by
  have h : ∀ x : Spot X, (back (q ≫ p)).obj x = (back q).obj ((back p).obj x) :=
    fun x => congrArg Spot.mk (Category.assoc q p x.point)
  apply Functor.hext h
  intro x y a
  apply hext (h x) (h y)
  intro A f g
  rw [holds_back, Functor.comp_map, holds_back, holds_back, Category.assoc]

def diagram : Diagram.{u} where
  obj X := Grpd.of (Spot X.unop)
  map p := back p.unop
  map_id X := back_id _
  map_comp p q := back_comp _ _

def atlas : diagram.{u} ⋙ Grpd.objects ≅ yoneda.obj U.{u} :=
  NatIso.ofComponents (fun X =>
    (show Spot X.unop ≃ (X.unop ⟶ U.{u}) from
      ⟨Spot.point, Spot.mk, fun _ => rfl, fun _ => rfl⟩).toIso)
    (by intros; rfl)

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}

namespace Spot

lemma holds_composite (f : A ⟶ B) (g : B ⟶ C)
    {x : Point diagram A} {y : Point diagram B} {z : Point diagram C}
    {a : (change diagram f).obj x ⟶ y} {b : (change diagram g).obj y ⟶ z}
    {D : CommRingCat.{u}} (k : C ⟶ D) {m n : Mat D}
    (ha : Holds a (Spec.map (g ≫ k)) m) (hb : Holds b (Spec.map k) n) :
    Holds (composite f g a b) (Spec.map k) (n * m) := by
  unfold composite
  apply holds_pre
  apply holds_comp _ hb
  apply (holds_back (Spec.map g) a _ _).mpr
  rwa [← Spec.map_comp]

def matrixSeed {x y : Spec A ⟶ U.{u}} (g : Mat A)
    (hg : GoodMat (Spec.preimage x) (Spec.preimage y) g) : Seed x y where
  mem f h := h = g.map (Spec.preimage f).hom
  valid := by
    rintro B f _ rfl
    simpa [atMap] using hg.next (Spec.preimage f)
  stable := by
    rintro B C f _ rfl k
    rw [mat_map_comp]
    simp
  compat := by rintro B f _ _ rfl rfl; exact Orbit.refl _ _
  live := fun {_} _ => ⟨_, 𝟙 _, FFC.id _, _, rfl⟩

def arrowOf {x y : Spot (Spec A)} (g : Mat A)
    (hg : GoodMat (Spec.preimage x.point) (Spec.preimage y.point) g) : x ⟶ y :=
  decode.symm (matrixSeed g hg).close

lemma holds_arrowOf {x y : Spot (Spec A)} (g : Mat A)
    (hg : GoodMat (Spec.preimage x.point) (Spec.preimage y.point) g) (k : A ⟶ B) :
    Holds (arrowOf (x := x) (y := y) g hg) (Spec.map k) (g.map k.hom) := by
  rw [Holds, arrowOf, Equiv.apply_symm_apply]
  apply Seed.close_mem
  change g.map k.hom = g.map (Spec.preimage (Spec.map k)).hom
  rw [Spec.preimage_map]

lemma eq_of_holds {x y : Spot (Spec A)} {a b : x ⟶ y} {m : Mat A}
    (ha : Holds a (Spec.map (𝟙 A)) m) (hb : Holds b (Spec.map (𝟙 A)) m) : a = b :=
  decode.injective (Plot.ext_affine_ff (FFC.id A).1 ha hb)

lemma holds_period {x : Spot (Spec A)} (g : Mat A)
    (hg : GoodMat (Spec.preimage x.point) (Spec.preimage x.point) g)
    (e : ShiftEq (Spec.preimage x.point) 1 g) :
    Holds (𝟙 x) (Spec.map (𝟙 A)) g := by
  refine (decode (𝟙 x)).contains (holds_id x _) ?_ ?_
  · simpa [atMap] using hg
  · have E : Orbit (Spec.preimage x.point) 1 g := fun _ _ k => e.next k
    simpa [atMap] using E

lemma atMap_spec (x : Spec A ⟶ U.{u}) (f : A ⟶ B) :
    atMap x (Spec.map f) = Spec.preimage x ≫ f := by simp [atMap]

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}

namespace Spot

def coeff (x : Point diagram A) : Coord A :=
  Spec.preimage (Spot.point x)

lemma coeff_map (x : Point diagram A) (f : A ⟶ B) :
    coeff ((change diagram f).obj x) = coeff x ≫ f := by
  exact atMap_spec (Spot.point x) f

def localData {x y : Point diagram A} (a : x ⟶ y) : LocalMatrix (coeff x) (coeff y) where
  represents k g := Holds a (Spec.map k) g
  cover := by
    obtain ⟨B, k, hk, g, hg⟩ := (decode a).live (𝟙 _)
    rw [Category.comp_id] at hg
    exact ⟨_, k, hk.1, g, hg⟩
  change := by
    intro B C f g h k
    rw [Spec.map_comp]
    exact (decode a).stable h k
  det := fun h => ((decode a).valid h).1
  xy := by
    intro B f g hg
    have h := (decode a).valid hg
    rw [atMap_spec, atMap_spec] at h
    exact h.2
  agree := by
    intro B f g h hg hh μ
    apply fiber_agree
    intro C _ k
    have ha := ((decode a).valid hg).next k
    obtain ⟨n, hn, e⟩ := (decode a).compat hg hh C k
    rcases hn with rfl | hfree
    · left
      rw [e, moveN_zero, mul_one]
    · right
      have e' := ha.inv.free hfree
      rw [atMap_spec] at e'
      exact e'

def data (f : A ⟶ B) {x : Point diagram A} {y : Point diagram B}
    (a : (change diagram f).obj x ⟶ y) : LocalMatrix (coeff x ≫ f) (coeff y) :=
  (coeff_map x f) ▸ localData a

lemma data_iff (f : A ⟶ B) {x : Point diagram A} {y : Point diagram B}
    (a : (change diagram f).obj x ⟶ y) (k : B ⟶ C) (m : Mat C) :
    (data f a).represents k m ↔ Holds a (Spec.map k) m := by
  unfold data
  generalize coeff_map x f = e
  generalize coeff x ≫ f = t at e ⊢
  subst t
  rfl

def system : LocalSystem diagram.{u} where
  atPt x := coeff x
  data := fun {_ _} f {_ _} a => data f a
  one := by
    intro A x
    apply (data_iff _ _ _ _).mpr
    exact holds_eq _ _
  mul := by
    intro A B C D f g x y z a b k l r ha hb
    exact (data_iff _ _ _ _).mpr (holds_composite f g k ((data_iff _ _ _ _).mp ha)
      ((data_iff _ _ _ _).mp hb))

def fiberEquiv : system.sheaf.val (specPt atlas (RingHom.id RU.{u})) ≃ₗ[RU.{u}] M0.{u} := by
  change FiberM0 (Spec.preimage (Spec.map (𝟙 RUObj.{u}))) ≃ₗ[RU.{u}] M0.{u}
  rw [Spec.preimage_map]
  exact atIdentity

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix
universe u
noncomputable section

namespace Spot

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  {x : RU.{u} →+* A} {y : RU.{u} →+* B} {z : RU.{u} →+* C}
  {f : A →+* B} {g : B →+* C}

lemma coeff_spec (x : RU.{u} →+* A) :
    coeff (specPt atlas x) = CommRingCat.ofHom x := Spec.preimage_map _

lemma link_valid (a : Link x y f) :
    GoodMat (coeff ((change diagram (CommRingCat.ofHom f)).obj (specPt atlas x)))
      (coeff (specPt atlas y)) a.mat := by
  rw [coeff_map, coeff_spec, coeff_spec]
  exact ⟨a.det, a.target⟩

def act (a : Link x y f) : Arr f (specPt atlas x) (specPt atlas y) :=
  arrowOf a.mat (link_valid a)

lemma act_holds (a : Link x y f) (k : CommRingCat.of B ⟶ CommRingCat.of C) :
    Holds (act a) (Spec.map k) (a.mat.map k.hom) :=
  holds_arrowOf _ _ _

lemma act_comp (a : Link x y f) (b : Link y z g) (c : Link x z (g.comp f))
    (e : b.mat * a.mat.map g = c.mat) :
    composite (CommRingCat.ofHom f) (CommRingCat.ofHom g) (act a) (act b) = act c := by
  let k := 𝟙 (CommRingCat.of C)
  apply eq_of_holds _ (act_holds c k)
  have h := holds_composite (CommRingCat.ofHom f) (CommRingCat.ofHom g) k
    (act_holds a (CommRingCat.ofHom g ≫ k)) (act_holds b k)
  change Holds (A := CommRingCat.of C) _ _ (b.mat * a.mat.map g) at h
  rw [e] at h
  exact h

lemma act_period (n : ℕ) :
    act (shearLink (RingHom.id Q.{u}) pole pole0 pole1 n) =
      unitArrow (specPt atlas pole.{u}) := by
  let t := shearLink (RingHom.id Q.{u}) pole pole0 pole1 n
  have h := act_holds t (𝟙 _)
  have ha := (decode (act t)).valid h
  apply eq_of_holds h
  refine (decode (unitArrow (specPt atlas pole.{u}))).contains (holds_eq _ _) ha ?_
  rw [atMap_spec, Category.comp_id]
  change Orbit (coeff ((change diagram (𝟙 _)).obj (specPt atlas pole.{u}))) 1
    (shear (n : Q.{u}))
  rw [coeff_map, Category.comp_id, coeff_spec]
  suffices H : ShiftEq (CommRingCat.ofHom pole.{u}) 1 (shear (n : Q.{u})) from
    fun _ _ k => H.next k
  refine ⟨n, Or.inr ⟨1, 0, ?_⟩, ?_⟩
  · change (1 : Q.{u}) * pole X0 + 0 * pole X1 = 1
    simp [pole0]
  · rw [one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [moveN, Nmat, shear, pole0, pole1]

def transport : SLTransport atlas.{u} where
  act := fun {_ _} [_] [_] {_ _ _} a => act a
  comp := by
    intro A B C _ _ _ x y z f g k a b c he e F m
    have hk : g.comp f = k := RingHom.ext he
    subst k
    have h := F.composition (CommRingCat.ofHom f) (CommRingCat.ofHom g) (act a) (act b) m
    rw [act_comp a b c e] at h
    exact h.symm
  periods := by
    intro n F m
    rw [act_period]
    exact F.identity _ _

lemma solution_of_geometry (hs : SmoothGroupoid diagram.{u} atlas) :
    type_of% @OMA.S_mo_498817.main.{u} :=
  solution_of_transport transport system.sheaf fiberEquiv hs

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}

abbrev FP : MorphismProperty Scheme.{u} := (@Flat : MorphismProperty Scheme.{u}) ⊓ (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})

instance : FP.{u}.IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf (P := @Flat) (Q := @LocallyOfFinitePresentation)

instance : FP.{u}.IsMultiplicative where
  id_mem _ := ⟨inferInstance, inferInstance⟩
  comp_mem := by
    rintro X Y Z f g ⟨_, _⟩ ⟨_, _⟩
    exact ⟨inferInstance, inferInstance⟩

instance : FP.{u}.RespectsLeft @IsOpenImmersion where
  precomp := by
    rintro X Y Z i hi f ⟨_, _⟩
    exact ⟨inferInstance, inferInstance⟩

lemma FFC.iff (k : A ⟶ B) :
    FFC k ↔ FP (Spec.map k) ∧ Surjective (Spec.map k) := by
  unfold FFC
  rw [← flat_and_surjective_SpecMap_iff, ← LocallyOfFinitePresentation.SpecMap_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩

lemma affine_refine {S : Sieve X} (hs : S ∈ Scheme.fppfTopology X) (f : Spec A ⟶ X) :
    ∃ (ι : Type u) (_ : Finite ι) (B : ι → CommRingCat.{u}) (k : ∀ i, A ⟶ B i),
      (∀ i, FP (Spec.map (k i))) ∧
      (∀ i, S (Spec.map (k i) ≫ f)) ∧
      (∀ p : Spec A, ∃ i, p ∈ Set.range (Spec.map (k i))) := by
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.mem_grothendieckTopology_iff (P := FP)).mp
    (Scheme.fppfTopology.pullback_stable f hs)
  have : QuasiCompactCover 𝒰.toPreZeroHypercover := by
    apply QuasiCompactCover.of_isOpenMap
    intro i
    obtain ⟨_, _⟩ := 𝒰.map_prop i
    exact (𝒰.f i).isOpenMap
  obtain ⟨𝒱, q, hfin, hq⟩ := QuasiCompactCover.exists_hom.{u, u} 𝒰
  refine ⟨𝒱.I₀, hfin, 𝒱.X, fun i => Spec.preimage (𝒱.f i), ?_, ?_, ?_⟩
  · intro i
    rw [Spec.map_preimage]
    exact 𝒱.map_prop i
  · intro i
    rw [Spec.map_preimage]
    have hi : S.pullback f (𝒰.f (q.s₀ i)) := Presieve.ofArrows_le_iff.mp h𝒰 _
    have h := (S.pullback f).downward_closed hi (q.h₀ i)
    erw [q.w₀ i] at h
    exact h
  · intro p
    exact ⟨𝒱.idx p, by rw [Spec.map_preimage]; exact 𝒱.covers p⟩

variable {ι : Type u} [Finite ι] (D : ι → CommRingCat.{u})

abbrev piRing := CommRingCat.of (∀ i, D i)
abbrev pr (i : ι) : piRing D ⟶ D i := CommRingCat.ofHom (Pi.evalRingHom (D ·) i)
abbrev intoPi (k : ∀ i, A ⟶ D i) : A ⟶ piRing D :=
  CommRingCat.ofHom (RingHom.pi fun i => (k i).hom)

lemma intoPi_ffc (k : ∀ i, A ⟶ D i) (hk : ∀ i, FP (Spec.map (k i)))
    (hs : ∀ p : Spec A, ∃ i, p ∈ Set.range (Spec.map (k i))) :
    FFC (intoPi D k) := by
  rw [FFC.iff]
  let d := Sigma.desc fun i => Spec.map (k i)
  have he : sigmaSpec D ≫ Spec.map (intoPi D k) = d := by
    apply Sigma.hom_ext
    intro i
    rw [ι_sigmaSpec_assoc, ← Spec.map_comp, Sigma.ι_desc]
    rfl
  constructor
  · have hd : FP d := by
      let 𝒰 := sigmaOpenCover (fun i => Spec (D i))
      have : ∀ i, IsAffine (𝒰.X i) := fun i => isAffine_Spec _
      have hp (i : 𝒰.I₀) : FP (𝒰.f i ≫ d) := by
        change FP (Sigma.ι _ i ≫ Sigma.desc _)
        erw [Sigma.ι_desc]
        exact hk i
      constructor
      · apply HasRingHomProperty.of_source_openCover (P := @Flat) 𝒰
        intro i
        exact HasRingHomProperty.appTop (P := @Flat) _ (hp i).1
      · apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFinitePresentation) 𝒰
        intro i
        exact HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) _ (hp i).2
    have h : Spec.map (intoPi D k) = inv (sigmaSpec D) ≫ d := by rw [← he]; simp
    rw [h]
    exact FP.comp_mem _ _ ⟨inferInstance, inferInstance⟩ hd
  · rw [surjective_iff]
    intro p
    obtain ⟨i, t, rfl⟩ := hs p
    refine ⟨(Spec.map (pr D i)) t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Spec.map_comp]
    rfl

lemma local_factor [IsLocalRing B] (f : piRing D ⟶ B) :
    ∃ (i : ι) (k : D i ⟶ B), f = pr D i ≫ k := by
  let 𝒰 := sigmaOpenCover fun i => Spec (D i)
  let p := Spec.map f ≫ inv (sigmaSpec D)
  let i : ι := 𝒰.idx (p (IsLocalRing.closedPoint B))
  have hi : Set.range p ⊆ (𝒰.f i).opensRange := by
    rintro _ ⟨t, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint t).map p.continuous).mem_open
      (𝒰.f i).opensRange.2 (𝒰.covers _)
  let e := Sigma.ι (fun i => Spec (D i)) i
  let q : Spec B ⟶ Spec (D i) := IsOpenImmersion.lift e p hi
  have hq : q ≫ Sigma.ι (fun i => Spec (D i)) i = p := IsOpenImmersion.lift_fac e p hi
  refine ⟨i, Spec.preimage q, ?_⟩
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage]
  change Spec.map f = q ≫ Spec.map (CommRingCat.ofHom (Pi.evalRingHom (D ·) i))
  rw [← ι_sigmaSpec, ← Category.assoc, hq]
  simp [p]

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}

def piMat {ι : Type u} (D : ι → CommRingCat.{u}) (g : ∀ i, Mat (D i)) : Mat (piRing D) :=
  Matrix.of fun j k i => g i j k

lemma GoodMat.pi {ι : Type u} {D : ι → CommRingCat.{u}} (g : ∀ i, Mat (D i))
    {x y : Coord (piRing D)} (h : ∀ i, GoodMat (x ≫ pr D i) (y ≫ pr D i) (g i)) :
    GoodMat x y (piMat D g) := by
  constructor
  · change (piMat D g).det = (1 : ∀ i, D i)
    funext i
    change (pr D i).hom (piMat D g).det = 1
    rw [← mat_map_det]
    exact (h i).1
  · funext j
    change _ = (show (∀ i, D i) from xy y j)
    funext i
    have e := congrFun (h i).2 j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xy_next, Function.comp_apply] at e
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact e

namespace Spot

abbrev R := diagram.{u} ⋙ arrows
abbrev Section (X : Scheme.{u}) := R.obj (op X)

def src (a : Section X) : X ⟶ U.{u} := Spot.point a.1
def dst (a : Section X) : X ⟶ U.{u} := Spot.point a.2.1
def hasLift (a : Section X) (f : Spec A ⟶ X) (g : Mat A) : Prop :=
  Holds a.2.2 f g

lemma hasLift_map (a : Section X) (p : Y ⟶ X) (f : Spec A ⟶ Y) (g : Mat A) :
    hasLift (R.map p.op a) f g ↔ hasLift a (f ≫ p) g :=
  holds_back p a.2.2 f g

lemma hasLift_change {a : Section X} {f : Spec A ⟶ X} {g : Mat A} (h : hasLift a f g)
    (k : A ⟶ B) : hasLift a (Spec.map k ≫ f) (g.map k.hom) :=
  (decode a.2.2).stable h k

lemma hasLift_valid {a : Section X} {f : Spec A ⟶ X} {g : Mat A} (h : hasLift a f g) :
    GoodMat (atMap (src a) f) (atMap (dst a) f) g := (decode a.2.2).valid h

lemma hasLift_compat {a : Section X} {f : Spec A ⟶ X} {g h : Mat A} (hg : hasLift a f g)
    (hh : hasLift a f h) : Orbit (atMap (src a) f) g h := (decode a.2.2).compat hg hh

lemma hasLift_live (a : Section X) (f : Spec A ⟶ X) :
    ∃ (B : CommRingCat.{u}) (k : A ⟶ B), FFC k ∧ ∃ g, hasLift a (Spec.map k ≫ f) g :=
  (decode a.2.2).live f

def pack {x y : X ⟶ U.{u}} (a : Plot x y) : Section X :=
  ⟨⟨x⟩, ⟨y⟩, decode.symm a⟩

lemma hasLift_pack {x y : X ⟶ U.{u}} (a : Plot x y) (f : Spec A ⟶ X) (g : Mat A) :
    hasLift (pack a) f g ↔ a.mem f g := by
  change (decode (decode.symm a)).mem f g ↔ _
  rw [Equiv.apply_symm_apply]

lemma ext_sec {a b : Section X} (hx : src a = src b) (hy : dst a = dst b)
    (e : ∀ (A : CommRingCat.{u}) (f : Spec A ⟶ X) (g : Mat A), hasLift a f g →
      hasLift b f g) : a = b := by
  rcases a with ⟨⟨x⟩, ⟨y⟩, a⟩
  rcases b with ⟨⟨x'⟩, ⟨y'⟩, b⟩
  change x = x' at hx
  change y = y' at hy
  subst x' y'
  have h : a = b := decode.injective (Plot.ext_le e)
  rw [h]

lemma ext_sec_orbit {a b : Section X} (hx : src a = src b) (hy : dst a = dst b)
    (e : ∀ (A : CommRingCat.{u}) (f : Spec A ⟶ X) (g h : Mat A), hasLift a f g →
      hasLift b f h → Orbit (atMap (src a) f) g h) : a = b := by
  rcases a with ⟨⟨x⟩, ⟨y⟩, a⟩
  rcases b with ⟨⟨x'⟩, ⟨y'⟩, b⟩
  change x = x' at hx
  change y = y' at hy
  subst x' y'
  have h : a = b := decode.injective (Plot.ext_orbit e)
  rw [h]

variable {S : Sieve X} (a : Presieve.FamilyOfElements R S.arrows)

def seedMem (f : Spec A ⟶ X) (g : Mat A) : Prop :=
  ∃ h : S f, hasLift (a f h) (𝟙 _) g

lemma seedChange (ha : a.Compatible) {f : Spec A ⟶ X} {g : Mat A} (h : seedMem a f g)
    (k : A ⟶ B) : seedMem a (Spec.map k ≫ f) (g.map k.hom) := by
  obtain ⟨hf, hg⟩ := h
  refine ⟨S.downward_closed hf _, ?_⟩
  rw [ha.to_sieveCompatible, hasLift_map, Category.id_comp]
  simpa using hasLift_change hg k

def seedLocal (f : Spec A ⟶ X) (g : Mat A) : Prop :=
  ∀ (B : CommRingCat.{u}) [IsLocalRing B] (k : A ⟶ B),
    seedMem a (Spec.map k ≫ f) (g.map k.hom)

lemma seedLocal_of (ha : a.Compatible) {f : Spec A ⟶ X} {g : Mat A} (h : seedMem a f g) :
    seedLocal a f g := fun _ _ k => seedChange a ha h k

lemma seedLocal_change {f : Spec A ⟶ X} {g : Mat A} (h : seedLocal a f g)
    (k : A ⟶ B) : seedLocal a (Spec.map k ≫ f) (g.map k.hom) := by
  intro C _ j
  rw [← Category.assoc, ← Spec.map_comp, mat_map_comp]
  exact h C _

variable {x y : X ⟶ U.{u}}
  (hx : ∀ {Y : Scheme.{u}} (f : Y ⟶ X) (hf : S f), f ≫ x = src (a f hf))
  (hy : ∀ {Y : Scheme.{u}} (f : Y ⟶ X) (hf : S f), f ≫ y = dst (a f hf))

include hx in
lemma seedLocal_compat {f : Spec A ⟶ X} {g h : Mat A} (hg : seedLocal a f g)
    (hh : seedLocal a f h) : Orbit (atMap x f) g h := by
  intro B _ k
  obtain ⟨hf, hl⟩ := hg B k
  obtain ⟨_, hr⟩ := hh B k
  have he := hasLift_compat hl hr B (𝟙 B)
  rw [Category.comp_id, ← hx, atMap_comp, Category.id_comp, atMap_change] at he
  exact he

include hx hy in
lemma seedValid {f : Spec A ⟶ X} {g : Mat A} (hg : seedMem a f g) :
    GoodMat (atMap x f) (atMap y f) g := by
  obtain ⟨hf, h⟩ := hg
  have e := hasLift_valid h
  rw [← hx, ← hy, atMap_comp, atMap_comp, Category.id_comp] at e
  exact e

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z : Scheme.{u}}

namespace Spot
variable {S : Sieve X} (hs : S ∈ Scheme.fppfTopology X)
  (a : Presieve.FamilyOfElements R S.arrows) (ha : a.Compatible)
  {x y : X ⟶ U.{u}}
  (hx : ∀ {Y : Scheme.{u}} (f : Y ⟶ X) (hf : S f), f ≫ x = src (a f hf))
  (hy : ∀ {Y : Scheme.{u}} (f : Y ⟶ X) (hf : S f), f ≫ y = dst (a f hf))

include hs ha in
lemma seed_family (f : Spec A ⟶ X) :
    ∃ (ι : Type u) (_ : Finite ι) (D : ι → CommRingCat.{u}) (k : ∀ i, A ⟶ D i),
      FFC (intoPi D k) ∧ ∀ i, ∃ g, seedMem a (Spec.map (k i) ≫ f) g := by
  obtain ⟨ι, hι, B, k, hk, hS, hp⟩ := affine_refine hs f
  choose D j hj g hg using fun i => hasLift_live (a _ (hS i)) (𝟙 _)
  refine ⟨ι, hι, D, fun i => k i ≫ j i, intoPi_ffc D _ ?_ ?_, ?_⟩
  · intro i
    rw [Spec.map_comp]
    exact FP.comp_mem _ _ ((FFC.iff _).mp (hj i)).1 (hk i)
  · intro p
    obtain ⟨i, t, rfl⟩ := hp p
    obtain ⟨b, rfl⟩ := (surjective_iff _).mp ((FFC.iff _).mp (hj i)).2 t
    exact ⟨i, b, by rw [Spec.map_comp, Scheme.Hom.comp_apply]⟩
  · intro i
    rw [Spec.map_comp, Category.assoc]
    refine ⟨g i, S.downward_closed (hS i) _, ?_⟩
    rw [ha.to_sieveCompatible, hasLift_map, Category.id_comp]
    simpa using hg i

include hs ha hx hy in
lemma seed_live (f : Spec A ⟶ X) :
    ∃ (B : CommRingCat.{u}) (k : A ⟶ B), FFC k ∧ ∃ g,
      GoodMat (atMap x (Spec.map k ≫ f)) (atMap y (Spec.map k ≫ f)) g ∧
      seedLocal a (Spec.map k ≫ f) g := by
  obtain ⟨ι, hι, D, k, hk, hg⟩ := seed_family hs a ha f
  choose g hg using hg
  refine ⟨_, _, hk, piMat D g, GoodMat.pi _ ?_, ?_⟩
  · intro i
    rw [← atMap_change, ← atMap_change, ← Category.assoc, ← Spec.map_comp]
    exact seedValid a hx hy (hg i)
  · intro B _ j
    obtain ⟨i, l, rfl⟩ := local_factor D j
    rw [Spec.map_comp, Category.assoc, ← Category.assoc (Spec.map (pr D i)), ← Spec.map_comp]
    exact seedChange a ha (hg i) l

def gluedSeed (hs : S ∈ Scheme.fppfTopology X) (a : Presieve.FamilyOfElements R S.arrows)
    (ha : a.Compatible) {x y : X ⟶ U.{u}}
    (hx : ∀ {Y : Scheme.{u}} (f : Y ⟶ X) (hf : S f), f ≫ x = src (a f hf))
    (hy : ∀ {Y : Scheme.{u}} (f : Y ⟶ X) (hf : S f), f ≫ y = dst (a f hf)) : Seed x y where
  mem f g := GoodMat (atMap x f) (atMap y f) g ∧ seedLocal a f g
  valid := fun h => h.1
  stable := by
    intro A B f g hg k
    rw [atMap_change, atMap_change]
    exact ⟨hg.1.next k, seedLocal_change a hg.2 k⟩
  compat := fun hg hh => seedLocal_compat a hx hg.2 hh.2
  live := seed_live hs a ha hx hy

include hs ha hx hy in
lemma glues : a.IsAmalgamation (pack (gluedSeed hs a ha hx hy).close) := by
  intro Y p hp
  symm
  apply ext_sec (hx p hp).symm (hy p hp).symm
  intro A f g hg
  rw [hasLift_map, hasLift_pack]
  apply Seed.close_mem
  have h : seedMem a (f ≫ p) g := by
    refine ⟨S.downward_closed hp f, ?_⟩
    rw [ha.to_sieveCompatible, hasLift_map, Category.id_comp]
    exact hg
  exact ⟨seedValid a hx hy h, seedLocal_of a ha h⟩

include hs ha hx hy in
lemma unique_glue (b : Section X) (hb : a.IsAmalgamation b) (ex : src b = x) (ey : dst b = y) :
    b = pack (gluedSeed hs a ha hx hy).close := by
  symm
  refine ext_sec_orbit ?_ ?_ ?_
  · exact ex.symm
  · exact ey.symm
  intro A f g h hg hh
  rw [hasLift_pack] at hg
  obtain ⟨B, k, hk, m, hm⟩ := (gluedSeed hs a ha hx hy).live f
  apply Orbit.reflect k hk.1
  apply (hg.2 B k m hm).trans
  intro C _ j
  obtain ⟨hp, he⟩ := hm.2 C j
  rw [← hb _ hp, hasLift_map, Category.id_comp] at he
  have e := hasLift_compat he (hasLift_change (hasLift_change hh k) j) C (𝟙 C)
  rw [Category.comp_id, ex, atMap_change, atMap_change] at e
  exact e

lemma isSheaf : Presheaf.IsSheaf Scheme.fppfTopology R.{u} := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hs a ha
  let s : Presieve.FamilyOfElements (yoneda.obj U.{u}) S.arrows := fun {_} f h => src (a f h)
  let t : Presieve.FamilyOfElements (yoneda.obj U.{u}) S.arrows := fun {_} f h => dst (a f h)
  have cs : s.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    exact congrArg src (ha g₁ g₂ h₁ h₂ e)
  have ct : t.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    exact congrArg dst (ha g₁ g₂ h₁ h₂ e)
  have hyon : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj U.{u}) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨x, hx, ux⟩ := hyon S hs s cs
  obtain ⟨y, hy, uy⟩ := hyon S hs t ct
  refine ⟨_, glues hs a ha (x := x) (y := y) (fun _ h => hx _ h) (fun _ h => hy _ h), ?_⟩
  intro b hb
  exact unique_glue hs a ha (x := x) (y := y) (fun _ h => hx _ h) (fun _ h => hy _ h) b hb (ux _ (fun {_} f h => congrArg src (hb f h)))
    (uy _ (fun {_} f h => congrArg dst (hb f h)))

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z T W : Scheme.{u}}

namespace Spot

def sect (a : Section X) : yoneda.obj X ⟶ R := yonedaEquiv.symm a

lemma sect_app (a : Section X) (p : Y ⟶ X) :
    (sect a).app (op Y) p = R.map p.op a := rfl

lemma app_comp (a : yoneda.obj X ⟶ R) (f : Y ⟶ X) (g : Z ⟶ Y) :
    a.app (op Z) (g ≫ f) = R.map g.op (a.app (op Y) f) :=
  ConcreteCategory.congr_hom (a.naturality g.op) f

lemma src_app (a : yoneda.obj X ⟶ R) (p : Y ⟶ X) :
    src (a.app (op Y) p) = p ≫ src (a.app (op X) (𝟙 X)) := by
  have h := app_comp a (𝟙 X) p
  rw [Category.comp_id] at h
  exact congrArg src h

def identitySec (x : X ⟶ U.{u}) : Section X :=
  ⟨⟨x⟩, ⟨x⟩, 𝟙 (Spot.mk x)⟩

def backwards {x y : Spot X} (a : x ⟶ y) : y ⟶ x := CategoryTheory.inv a

def difference (a b : Section X) (h : src a = src b) : Section X :=
  ⟨a.2.1, b.2.1, backwards a.2.2 ≫ eqToHom (congrArg Spot.mk h) ≫ b.2.2⟩

abbrev Tri (X : Scheme.{u}) := Σ x : Spot X, Σ y : Spot X, x ⟶ y

lemma quotient_iff {x y z : Spot X} (a : x ⟶ y) (b : x ⟶ z) :
    (⟨y, z, backwards a ≫ b⟩ : Tri X) = ⟨y, y, 𝟙 y⟩ ↔
      (⟨x, y, a⟩ : Tri X) = ⟨x, z, b⟩ := by
  by_cases he : z = y
  · subst z
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    unfold backwards
    rw [← cancel_epi a, IsIso.hom_inv_id_assoc, Category.comp_id, eq_comm]
  · constructor
    · intro h
      exact (he (congrArg (fun a : Tri X => a.2.1) h)).elim
    · intro h
      exact (he (congrArg (fun a : Tri X => a.2.1) h.symm)).elim

lemma difference_iff (a b : Section X) (h : src a = src b) (f : Y ⟶ X) :
    R.map f.op (difference a b h) = identitySec (f ≫ dst a) ↔
      R.map f.op a = R.map f.op b := by
  change Tri X at a b
  rcases a with ⟨⟨x⟩, y, a⟩
  rcases b with ⟨⟨x'⟩, z, b⟩
  change x = x' at h
  subst x'
  change (⟨(back f).obj y, (back f).obj z, (back f).map (backwards a ≫ 𝟙 _ ≫ b)⟩ : Tri Y) =
    ⟨(back f).obj y, (back f).obj y, 𝟙 _⟩ ↔ _
  rw [Category.id_comp, Functor.map_comp, backwards, Functor.map_inv]
  exact quotient_iff ((back f).map a) ((back f).map b)

def Presents (v : yoneda.obj W ⟶ R) : Prop :=
  ∀ (X : Scheme.{u}) (a : yoneda.obj X ⟶ R),
    ∃ (P : Scheme.{u}) (p : P ⟶ X) (q : P ⟶ W),
      IsPullback (yoneda.map p) (yoneda.map q) a v ∧ Etale p ∧ Surjective p

lemma pb_criterion (p : Z ⟶ X) (q : Z ⟶ Y) (a : yoneda.obj X ⟶ R) (b : yoneda.obj Y ⟶ R)
    (e : ∀ (T : Scheme.{u}) (h : T ⟶ Z),
      a.app (op T) (h ≫ p) = b.app (op T) (h ≫ q))
    (inj : ∀ (T : Scheme.{u}) (h k : T ⟶ Z), h ≫ p = k ≫ p → h ≫ q = k ≫ q → h = k)
    (sur : ∀ (T : Scheme.{u}) (f : T ⟶ X) (g : T ⟶ Y),
      a.app (op T) f = b.app (op T) g → ∃ h : T ⟶ Z, h ≫ p = f ∧ h ≫ q = g) :
    IsPullback (yoneda.map p) (yoneda.map q) a b := by
  apply IsPullback.of_forall_isPullback_app
  intro T
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨?_, fun h k w => inj T.unop h k w.1 w.2, sur T.unop⟩
  exact ConcreteCategory.hom_ext _ _ (fun h => e T.unop h)

lemma equalizer_chart {v : yoneda.obj W ⟶ R} (hv : Presents v)
    (i : U.{u} ⟶ W) (hi : ∀ (T : Scheme.{u}) (f : T ⟶ U.{u}),
      v.app (op T) (f ≫ i) = identitySec f)
    (a b : Section X) (h : src a = src b) :
    ∃ (E : Scheme.{u}) (e : E ⟶ X), Mono e ∧
      ∀ (T : Scheme.{u}) (f : T ⟶ X),
        R.map f.op a = R.map f.op b ↔ ∃ g : T ⟶ E, g ≫ e = f := by
  let d := difference a b h
  obtain ⟨P, p, q, hp, _, _⟩ := hv X (sect d)
  let j := dst a ≫ i
  let E := equalizer q (p ≫ j)
  let l := equalizer.ι q (p ≫ j)
  have hl : l ≫ q = l ≫ p ≫ j := equalizer.condition q (p ≫ j)
  refine ⟨E, l ≫ p, ?_, ?_⟩
  · constructor
    intro T f g e
    apply (cancel_mono l).mp
    have h1 : (f ≫ l) ≫ p = (g ≫ l) ≫ p := by simpa using e
    have h2 : (f ≫ l) ≫ q = (g ≫ l) ≫ q := by
      simp only [Category.assoc, hl]
      simpa only [Category.assoc] using congrArg (fun k => k ≫ j) h1
    exact Types.ext_of_isPullback (hp.app (op T)) h1 h2
  · intro T f
    rw [← difference_iff a b h f, ← hi, Category.assoc]
    constructor
    · intro hf
      obtain ⟨g, hg, hq⟩ := Types.exists_of_isPullback (hp.app (op T)) f (f ≫ j) hf
      change g ≫ p = f at hg
      change g ≫ q = f ≫ j at hq
      let w : g ≫ q = g ≫ p ≫ j := by rw [← Category.assoc, hg, hq]
      exact ⟨equalizer.lift g w, by rw [← Category.assoc, equalizer.lift_ι]; exact hg⟩
    · rintro ⟨g, rfl⟩
      have he := ConcreteCategory.congr_hom (NatTrans.congr_app hp.w (op T)) (show T ⟶ P from g ≫ l)
      change R.map ((g ≫ l) ≫ p).op d = v.app (op T) ((g ≫ l) ≫ q) at he
      rw [Category.assoc, Category.assoc, hl] at he
      simpa only [Category.assoc] using he

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z T W : Scheme.{u}}

namespace Spot

lemma diagonal {v : yoneda.obj W ⟶ R} (hv : Presents v)
    (i : U.{u} ⟶ W) (hi : ∀ (T : Scheme.{u}) (f : T ⟶ U.{u}),
      v.app (op T) (f ≫ i) = identitySec f)
    (X Y : Scheme.{u}) (a : yoneda.obj X ⟶ R) (b : yoneda.obj Y ⟶ R) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ X) (q : Z ⟶ Y), IsPullback (yoneda.map p) (yoneda.map q) a b := by
  let x := src (a.app (op X) (𝟙 X))
  let y := src (b.app (op Y) (𝟙 Y))
  let S := pullback x y
  let p : S ⟶ X := pullback.fst x y
  let q : S ⟶ Y := pullback.snd x y
  have h : src (a.app (op S) p) = src (b.app (op S) q) := by
    rw [src_app, src_app b]
    exact pullback.condition
  obtain ⟨E, e, he, H⟩ := equalizer_chart hv i hi _ _ h
  refine ⟨E, e ≫ p, e ≫ q, pb_criterion _ _ _ _ ?_ ?_ ?_⟩
  · intro T f
    rw [← Category.assoc, ← Category.assoc, app_comp, app_comp b]
    exact (H T _).mpr ⟨f, rfl⟩
  · intro T f g h₁ h₂
    apply (cancel_mono e).mp
    apply pullback.hom_ext
    · simpa only [Category.assoc] using h₁
    · simpa only [Category.assoc] using h₂
  · intro T f g hfg
    have ht : f ≫ x = g ≫ y := (src_app a f).symm.trans ((congrArg src hfg).trans (src_app b g))
    let l := pullback.lift f g ht
    have hl : l ≫ p = f := pullback.lift_fst _ _ _
    have hr : l ≫ q = g := pullback.lift_snd _ _ _
    have h' := (H T l).mp
    rw [← app_comp, ← app_comp, hl, hr] at h'
    obtain ⟨k, hk⟩ := h' hfg
    exact ⟨k, by rw [← Category.assoc, hk, hl], by rw [← Category.assoc, hk, hr]⟩

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {X Y Z T W : Scheme.{u}}

lemma coord_ext {x y : Coord A} (e : xy x = xy y) : x = y := by
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    let i : ℚ →+* Q.{u} := ULift.ringEquiv.symm.toRingHom
    have h : (x.hom.comp MvPolynomial.C).comp i = (y.hom.comp MvPolynomial.C).comp i :=
      Subsingleton.elim _ _
    exact DFunLike.congr_fun h r.down
  · intro j
    fin_cases j
    · exact congrFun e 0
    · exact congrFun e 1

def gV : Mat RVObj.{u} := !![aRV, bRV; cRV, dRV]

lemma gV_good : GoodMat (Spec.preimage s_V.{u}) (Spec.preimage t_V) gV := by
  rw [s_V, t_V, Spec.preimage_map, Spec.preimage_map]
  constructor
  · rw [Matrix.det_fin_two]
    exact detRV
  · ext j
    fin_cases j <;> simp [gV, xy, Matrix.mulVec, dotProduct, Fin.sum_univ_two, tRVHom, X0, X1]

def evalV (x : Coord A) (g : Mat A) (h : g.det = 1) : RVObj.{u} ⟶ A :=
  let q := MvPolynomial.eval₂Hom (show RURing.{u} →+* A from x.hom)
    ![g 0 0, g 0 1, g 1 0, g 1 1]
  CommRingCat.ofHom (Ideal.Quotient.lift (sl2DetIdeal RURing.{u}) q fun p hp => by
    rw [sl2DetIdeal, Ideal.mem_span_singleton] at hp
    obtain ⟨r, rfl⟩ := hp
    rw [map_mul]
    have hz : q (sl2DetRel RURing.{u}) = 0 := by
      have he (i : Fin 4) : q (MvPolynomial.X i) = ![g 0 0, g 0 1, g 1 0, g 1 1] i :=
        MvPolynomial.eval₂Hom_X' _ _ i
      rw [sl2DetRel, map_sub, map_sub, map_mul, map_mul, map_one, he, he, he, he]
      exact sub_eq_zero.mpr ((Matrix.det_fin_two g).symm.trans h)
    rw [hz, zero_mul])

lemma evalV_matrix (x : Coord A) (g : Mat A) (h : g.det = 1) :
    gV.map (evalV x g h).hom = g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalV, gV, aRV, bRV, cRV, dRV, sl2A, sl2B, sl2C, sl2D] <;>
    erw [MvPolynomial.eval₂Hom_X'] <;> rfl

lemma evalV_src (x : Coord A) (g : Mat A) (h : g.det = 1) :
    Spec.preimage s_V ≫ evalV x g h = x := by
  rw [s_V, Spec.preimage_map]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change MvPolynomial.eval₂ _ _ (MvPolynomial.C (r : RURing.{u})) = x.hom r
  rw [MvPolynomial.eval₂_C]

lemma evalV_dst {x y : Coord A} {g : Mat A} (h : GoodMat x y g) :
    Spec.preimage t_V ≫ evalV x g h.1 = y := by
  have H := gV_good.next (evalV x g h.1)
  rw [evalV_src, evalV_matrix] at H
  exact coord_ext (H.2.symm.trans h.2)

lemma evalV_ext {f k : RVObj.{u} ⟶ A}
    (e : Spec.preimage s_V ≫ f = Spec.preimage s_V ≫ k)
    (h : gV.map f.hom = gV.map k.hom) : f = k := by
  rw [s_V, Spec.preimage_map] at e
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (show RU.{u} from r)
  · intro j
    fin_cases j
    · exact congrArg (fun m => m 0 0) h
    · exact congrArg (fun m => m 0 1) h
    · exact congrArg (fun m => m 1 0) h
    · exact congrArg (fun m => m 1 1) h

namespace Spot

def universal : Section V.{u} :=
  ⟨⟨s_V⟩, ⟨t_V⟩, arrowOf gV gV_good⟩

def v : yoneda.obj V.{u} ⟶ R := sect universal

lemma v_src (p : X ⟶ V.{u}) : src (v.app (op X) p) = p ≫ s_V := rfl
lemma v_dst (p : X ⟶ V.{u}) : dst (v.app (op X) p) = p ≫ t_V := rfl

lemma v_hasLift (k : RVObj.{u} ⟶ A) :
    hasLift (v.app (op (Spec A)) (Spec.map k)) (𝟙 _) (gV.map k.hom) := by
  rw [v, sect_app, hasLift_map, Category.id_comp]
  exact holds_arrowOf _ _ _

lemma v_repr {a : Section (Spec A)} {g : Mat A} (h : hasLift a (𝟙 _) g) :
    ∃ (k : RVObj.{u} ⟶ A), gV.map k.hom = g ∧ v.app (op (Spec A)) (Spec.map k) = a := by
  have E := hasLift_valid h
  simp only [atMap, Category.id_comp] at E
  let k := evalV (Spec.preimage (src a)) g E.1
  have hs : src (v.app (op (Spec A)) (Spec.map k)) = src a := by
    rw [v_src, ← Spec.map_preimage s_V, ← Spec.map_comp, evalV_src, Spec.map_preimage]
  have ht : dst (v.app (op (Spec A)) (Spec.map k)) = dst a := by
    rw [v_dst, ← Spec.map_preimage t_V, ← Spec.map_comp, evalV_dst E, Spec.map_preimage]
  have hg := v_hasLift k
  rw [evalV_matrix] at hg
  refine ⟨k, evalV_matrix _ _ _, ?_⟩
  generalize v.app (op (Spec A)) (Spec.map k) = b at hs ht hg ⊢
  change Tri (Spec A) at a b
  rcases a with ⟨⟨x⟩, ⟨y⟩, a⟩
  rcases b with ⟨⟨x'⟩, ⟨y'⟩, b⟩
  change x' = x at hs
  change y' = y at ht
  subst x' y'
  have : b = a := decode.injective (Plot.ext_affine hg h)
  rw [this]

lemma v_live (a : Section X) (f : Spec A ⟶ X) :
    ∃ (B : CommRingCat.{u}) (k : A ⟶ B), FFC k ∧ ∃ (b : Spec B ⟶ V.{u}),
      v.app (op (Spec B)) b = R.map (Spec.map k ≫ f).op a := by
  obtain ⟨B, k, hk, g, hg⟩ := hasLift_live a f
  have h : hasLift (R.map (Spec.map k ≫ f).op a) (𝟙 _) g := by
    rw [hasLift_map, Category.id_comp]; exact hg
  obtain ⟨p, _, hp⟩ := v_repr h
  exact ⟨B, k, hk, Spec.map p, hp⟩

lemma identity_v : ∃ (i : U.{u} ⟶ V.{u}), ∀ (T : Scheme.{u}) (f : T ⟶ U.{u}),
    v.app (op T) (f ≫ i) = identitySec f := by
  have h : hasLift (identitySec (𝟙 U.{u})) (𝟙 _) 1 := holds_id _ _
  obtain ⟨k, _, hk⟩ := v_repr h
  refine ⟨Spec.map k, fun T f => ?_⟩
  rw [app_comp, hk]
  change (⟨(back f).obj ⟨𝟙 U⟩, (back f).obj ⟨𝟙 U⟩, (back f).map (𝟙 _)⟩ : Tri T) = _
  rw [CategoryTheory.Functor.map_id]
  change identitySec (f ≫ 𝟙 _) = identitySec f
  rw [Category.comp_id]

lemma geometry (hv : Presents v.{u}) : SmoothGroupoid diagram.{u} atlas := by
  obtain ⟨i, hi⟩ := identity_v.{u}
  refine ⟨isSheaf, diagonal hv i hi, V, v, ?_, ?_, hv⟩
  · change Smooth (𝟙 V.{u} ≫ s_V)
    rw [Category.id_comp]; exact smooth_s_V
  · change Smooth (𝟙 V.{u} ≫ t_V)
    rw [Category.id_comp]; exact smooth_t_V

lemma solution_of_atlas (hv : Presents v.{u}) : type_of% @OMA.S_mo_498817.main.{u} :=
  solution_of_geometry (geometry hv)

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {x y : Coord A} {g h : Mat A}

lemma cast_unit (x : Coord A) {n : ℤ} (hn : n ≠ 0) : IsUnit (n : A) := by
  let u : Q.{u} →+* A := x.hom.comp MvPolynomial.C
  have h : (n : Q.{u}) ≠ 0 := by
    intro e
    apply hn
    exact Int.cast_injective (α := ℚ) (by
      rw [Int.cast_zero]
      exact congrArg ULift.down e)
  simpa using (isUnit_iff_ne_zero.mpr h).map u

def Actual (x : Coord A) (g h : Mat A) (n : ℤ) : Prop :=
  (n = 0 ∨ FreeAt x) ∧ h = g * moveN x n

lemma Actual.next {n : ℤ} (a : Actual x g h n) (f : A ⟶ B) :
    Actual (x ≫ f) (g.map f.hom) (h.map f.hom) n := by
  refine ⟨a.1.imp_right (fun d => d.next f), ?_⟩
  rw [a.2, mat_map_mul, moveN_next]

lemma Actual.limits {n : ℤ} (a : Actual x g h n) (hg : g.det = 1) :
    let u := sl2Inv g * h
    u 0 1 = n * (x.hom X0 * x.hom X0) ∧ u 1 0 = n * -(x.hom X1 * x.hom X1) := by
  rw [a.2, ← mul_assoc, sl2Inv_mul g hg, one_mul]
  simp [moveN, Nmat]

lemma FreeAt.either [IsLocalRing A] (h : FreeAt x) :
    IsUnit (x.hom X0 * x.hom X0) ∨ IsUnit (-(x.hom X1 * x.hom X1)) := by
  obtain ⟨r, s, he⟩ := h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one he with e | e
  · exact .inl (IsUnit.mul (isUnit_of_mul_isUnit_right e) (isUnit_of_mul_isUnit_right e))
  · exact .inr (IsUnit.mul (isUnit_of_mul_isUnit_right e) (isUnit_of_mul_isUnit_right e)).neg

lemma label_unique [IsLocalRing A] (hg : g.det = 1)
    {n m : ℤ} (a : Actual x g h n) (b : Actual x g h m) : n = m := by
  by_contra ne
  have hf : FreeAt x := by
    rcases a.1 with rfl | H
    · exact b.1.resolve_left (Ne.symm ne)
    · exact H
  have hu := cast_unit x (sub_ne_zero.mpr ne)
  rw [Int.cast_sub] at hu
  have go (r : A) (hr : IsUnit r) (e : (n : A) * r = m * r) : False :=
    (hu.mul hr).ne_zero (by rw [sub_mul, e, sub_self])
  rcases hf.either with e | e
  · exact go _ e ((a.limits hg).1.symm.trans (b.limits hg).1)
  · exact go _ e ((a.limits hg).2.symm.trans (b.limits hg).2)

def Label (x : Coord A) (g h : Mat A) (b : A) : Prop :=
  ∀ (B : CommRingCat.{u}) [IsLocalRing B] (k : A ⟶ B) (n : ℤ),
    Actual (x ≫ k) (g.map k.hom) (h.map k.hom) n → k.hom b = (n : B)

def Tagged (x : Coord A) (g h : Mat A) (s : A) (n : ℤ) : Prop :=
  ∀ (B : CommRingCat.{u}) [IsLocalRing B] (k : A ⟶ B) (m : ℤ),
    Actual (x ≫ k) (g.map k.hom) (h.map k.hom) m → n ≠ m → k.hom s = 0

lemma tagged_aux (x : Coord A) {s u r : A} {n m : ℤ} (e : s*u = s*(n*r))
    (w : u = m*r) (hne : n ≠ m) : s*r = 0 := by
  have hu := cast_unit x (sub_ne_zero.mpr hne)
  rw [Int.cast_sub] at hu
  apply hu.mul_left_cancel
  rw [mul_zero, sub_mul]
  rw [w] at e
  linear_combination -e

lemma tag_exists_at (x : Coord A) (g h : Mat A) (hg : g.det = 1) (ho : Orbit x g h)
    (P : Ideal A) [P.IsPrime] :
    ∃ s : A, s ∉ P ∧ ∃ n : ℤ, Tagged x g h s n := by
  let B := CommRingCat.of (Localization.AtPrime P)
  let f : A ⟶ B := CommRingCat.ofHom (algebraMap A (Localization.AtPrime P))
  obtain ⟨n, hn⟩ := ho (CommRingCat.of (Localization.AtPrime P)) f
  change Actual (x ≫ f) (g.map f.hom) (h.map f.hom) n at hn
  let r := x.hom X0 * x.hom X0
  let t := -(x.hom X1 * x.hom X1)
  let u := sl2Inv g * h
  have H := hn.limits (by rw [mat_map_det, hg, map_one])
  have e₀ : f.hom (u 0 1) = f.hom ((n : A)*r) := by
    rw [map_mul, map_intCast]
    change u.map f.hom 0 1 = _ * f.hom (_ * _)
    unfold u; rw [map_mul, mat_map_mul, mat_map_inv]
    exact H.1
  have e₁ : f.hom (u 1 0) = f.hom ((n : A)*t) := by
    rw [map_mul, map_intCast]
    change u.map f.hom 1 0 = _ * f.hom (-(_ * _))
    unfold u; rw [map_neg, map_mul, mat_map_mul, mat_map_inv]
    exact H.2
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp e₀
  obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp e₁
  have vanish (C : CommRingCat.{u}) [IsLocalRing C] (k : A ⟶ C) (m : ℤ)
      (hm : Actual (x ≫ k) (g.map k.hom) (h.map k.hom) m) (ne : n ≠ m) :
      k.hom (s.val * r) = 0 ∧ k.hom (v.val * t) = 0 := by
    have hm' := hm.limits (by rw [mat_map_det, hg, map_one])
    have h₁ := congrArg k.hom hs
    have h₂ := congrArg k.hom hv
    simp only [map_mul, map_intCast] at h₁ h₂
    rw [map_mul k.hom s.val r, map_mul k.hom v.val t]
    constructor
    · refine tagged_aux (x ≫ k) h₁ ?_ ne
      change u.map k.hom 0 1 = _ * k.hom (_ * _)
      unfold u
      rw [mat_map_mul, mat_map_inv, map_mul]
      exact hm'.1
    · refine tagged_aux (x ≫ k) h₂ ?_ ne
      change u.map k.hom 1 0 = _ * k.hom (-(_ * _))
      unfold u
      rw [mat_map_mul, mat_map_inv, map_neg, map_mul]
      exact hm'.2
  have hs' : s.val ∉ P := s.2
  have hv' : v.val ∉ P := v.2
  rcases hn.1 with rfl | hf
  · refine ⟨s.val * v.val, Ideal.IsPrime.mul_notMem ‹_› hs' hv', 0, ?_⟩
    intro C _ k m hm ne
    obtain ⟨e, e'⟩ := vanish C k m hm ne
    rw [map_mul] at e e' ⊢
    rcases (hm.1.resolve_left (Ne.symm ne)).either with H | H
    · have hu : IsUnit (k.hom r) := by unfold r; rw [map_mul]; exact H
      rw [hu.mul_right_cancel (e.trans (zero_mul _).symm), zero_mul]
    · have hu : IsUnit (k.hom t) := by unfold t; rw [map_neg, map_mul]; exact H
      rw [hu.mul_right_cancel (e'.trans (zero_mul _).symm), mul_zero]
  · have : IsLocalRing B := inferInstanceAs (IsLocalRing (Localization.AtPrime P))
    rcases hf.either with H | H
    · have hr : r ∉ P := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P r).mp
        (by change IsUnit (f.hom r); unfold r; rw [map_mul]; exact H)
      exact ⟨_, Ideal.IsPrime.mul_notMem ‹_› hs' hr, n, fun C _ k m e ne => (vanish C k m e ne).1⟩
    · have ht : t ∉ P := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P t).mp
        (by change IsUnit (f.hom t); unfold t; rw [map_neg, map_mul]; exact H)
      exact ⟨_, Ideal.IsPrime.mul_notMem ‹_› hv' ht, n, fun C _ k m e ne => (vanish C k m e ne).2⟩

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C : CommRingCat.{u}} {x y : Coord A} {g h : Mat A}

lemma finite_label (hg : g.det = 1) (ho : Orbit x g h) :
    ∃ (c : A) (S : Finset ℤ), Label x g h c ∧
      ∀ (B : CommRingCat.{u}) [IsLocalRing B] (k : A ⟶ B) (n : ℤ),
        Actual (x ≫ k) (g.map k.hom) (h.map k.hom) n → n ∈ S := by
  let s := {t : A | ∃ n : ℤ, Tagged x g h t n}
  have H : 1 ∈ Submodule.span A s := by
    by_contra hn
    obtain ⟨P, hP, hp⟩ := Ideal.exists_le_maximal (Ideal.span s)
      ((Ideal.ne_top_iff_one _).mpr hn)
    obtain ⟨a, ha, e⟩ := tag_exists_at x g h hg ho P
    exact ha (hp (Ideal.subset_span e))
  let L (t : A) : Prop := ∃ (a : A) (S : Finset ℤ),
    ∀ (B : CommRingCat.{u}) [IsLocalRing B] (k : A ⟶ B) (n : ℤ),
      Actual (x ≫ k) (g.map k.hom) (h.map k.hom) n →
        k.hom a = k.hom t * n ∧ (n ∈ S ∨ k.hom t = 0)
  have e : L 1 := by
    refine Submodule.span_induction (p := fun t _ => L t) ?_ ?_ ?_ ?_ H
    · rintro t ⟨m, hm⟩
      refine ⟨t * m, {m}, ?_⟩
      intro B _ k n hn
      by_cases hmn : m = n
      · subst m; simp
      · simp [hm B k n hn hmn]
    · exact ⟨0, ∅, by intros; simp⟩
    · rintro t u _ _ ⟨a, S, ha⟩ ⟨b, T, hb⟩
      refine ⟨a + b, S ∪ T, ?_⟩
      intro B _ k n hn
      obtain ⟨ea, ma⟩ := ha B k n hn
      obtain ⟨eb, mb⟩ := hb B k n hn
      rw [map_add, map_add, ea, eb, add_mul]
      refine ⟨rfl, ?_⟩
      rcases ma with m | m
      · exact .inl (Finset.mem_union.mpr (.inl m))
      rcases mb with p | p
      · exact .inl (Finset.mem_union.mpr (.inr p))
      · exact .inr (by rw [m, p, add_zero])
    · rintro t u _ ⟨a, S, ha⟩
      refine ⟨t*a, S, ?_⟩
      intro B _ k n hn
      obtain ⟨e, m⟩ := ha B k n hn
      rw [smul_eq_mul, map_mul, map_mul, e, mul_assoc]
      exact ⟨rfl, m.imp_right fun w => by rw [w, mul_zero]⟩
  obtain ⟨c, S, he⟩ := e
  refine ⟨c, S, ?_, ?_⟩
  · intro B _ k n hn
    simpa using (he B k n hn).1
  · intro B _ k n hn
    simpa using (he B k n hn).2

lemma eq_local_tests (a b : A)
    (h : ∀ (B : CommRingCat.{u}) [IsLocalRing B] (k : A ⟶ B), k.hom a = k.hom b) : a = b := by
  by_contra ne
  have hn : (1 : A) • a ≠ (1 : A) • b := by simpa using ne
  obtain ⟨P, hP, hp⟩ := (Module.eqIdeal A a b).exists_le_maximal
    ((Ideal.ne_top_iff_one _).mpr hn)
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp
    (h (CommRingCat.of (Localization.AtPrime P)) (CommRingCat.ofHom
      (algebraMap A (Localization.AtPrime P))))
  exact s.2 (hp hs)

lemma Actual.trans {l : Mat A} {n m : ℤ} (a : Actual x g h n) (b : Actual x h l m) :
    Actual x g l (n+m) := by
  refine ⟨?_, ?_⟩
  · rcases a.1 with rfl | e
    · simpa using b.1
    · exact .inr e
  · rw [b.2, a.2, mul_assoc, moveN_add]

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
open scoped TensorProduct
universe u
noncomputable section

section Additive
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

lemma split_cocycle [Module.FaithfullyFlat A B] (c : B ⊗[A] B)
    (e : Algebra.TensorProduct.map (AlgHom.id A B)
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) c -
      Algebra.TensorProduct.map (AlgHom.id A B)
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) c = 1 ⊗ₜ[A] c) :
    ∃ b : B, (1 : B) ⊗ₜ[A] b - b ⊗ₜ[A] (1 : B) = c := by
  let r : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight
  let l : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let d := r.toLinearMap - l.toLinearMap
  let Q := LinearMap.range d
  have h (z : B ⊗[A] B) :
      Q.mkQ.lTensor B (Algebra.TensorProduct.map (AlgHom.id A B) r z -
        Algebra.TensorProduct.map (AlgHom.id A B) l z) = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, add_sub_add_comm, map_add, hx, hy, zero_add]
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, ← TensorProduct.tmul_sub,
        LinearMap.lTensor_tmul]
      have he : Q.mkQ (r y - l y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
      rw [he, TensorProduct.tmul_zero]
  have H := h c
  rw [e, LinearMap.lTensor_tmul] at H
  have hc : Q.mkQ c = 0 := Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B)
    ((B ⊗[A] B) ⧸ Q) (H.trans (TensorProduct.tmul_zero _ _).symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp hc

end Additive

variable {A B C D : CommRingCat.{u}} {x : Coord B} {g : Mat B}

lemma Label.map {g h : Mat B} {c : B} (hc : Label x g h c) (k : B ⟶ C) :
    Label (x ≫ k) (g.map k.hom) (h.map k.hom) (k.hom c) := by
  intro D _ j n a
  rw [Category.assoc, mat_map_comp, mat_map_comp] at a
  exact hc D (k ≫ j) n a

lemma cocycle_eq {g h l : Mat B} {c d e : B} (a : Label x g h c) (b : Label x h l d)
    (p : Label x g l e) (h₁ : Orbit x g h) (h₂ : Orbit x h l) : e - c = d := by
  apply eq_local_tests
  intro C _ k
  obtain ⟨n, hn⟩ := h₁ C k
  obtain ⟨m, hm⟩ := h₂ C k
  have ht := Actual.trans (n := n) (m := m) hn hm
  rw [map_sub, a C k n hn, b C k m hm, p C k (n+m) ht, Int.cast_add, add_sub_cancel_left]

lemma cocycle_nat {l r : B ⟶ D} {c : D}
    (hc : Label (x ≫ l) (g.map l.hom) (g.map r.hom) c)
    (ho : Orbit (x ≫ l) (g.map l.hom) (g.map r.hom))
    (hx : x ≫ l = x ≫ r)
    (a b d : D ⟶ C) (e₁ : l ≫ d = l ≫ a)
    (e₂ : r ≫ a = l ≫ b) (e₃ : r ≫ d = r ≫ b) :
    d.hom c - a.hom c = b.hom c := by
  have h₁ := hc.map a
  have h₂ := hc.map b
  have h₃ := hc.map d
  have h₄ := ho.next a
  have h₅ := ho.next b
  have he : (x ≫ l) ≫ b = (x ≫ l) ≫ a := by
    rw [Category.assoc, ← e₂, ← Category.assoc, ← hx]
  rw [Category.assoc, mat_map_comp, mat_map_comp, e₁, e₃, ← Category.assoc] at h₃
  rw [mat_map_comp, mat_map_comp] at h₁ h₂ h₄ h₅
  rw [he, ← e₂] at h₂ h₅
  exact cocycle_eq h₁ h₂ h₃ h₄ h₅

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
open scoped TensorProduct
universe u
noncomputable section
variable {A B C D : CommRingCat.{u}}

def Indexed (f : A ⟶ B) (x : Coord A) (g : Mat B) (b : B) (S : Finset ℤ) : Prop :=
  ∀ (C : CommRingCat.{u}) [IsLocalRing C] (p q : B ⟶ C), f ≫ p = f ≫ q →
    ∃ n ∈ S, Actual ((x ≫ f) ≫ p) (g.map p.hom) (g.map q.hom) n ∧
      q.hom b - p.hom b = (n : C)

lemma tensor_lift (A B : CommRingCat.{u}) [Algebra A B]
    {C : CommRingCat.{u}} (p q : B ⟶ C)
    (e : p.hom.comp (algebraMap A B) = q.hom.comp (algebraMap A B)) :
    ∃ w : CommRingCat.of (B ⊗[A] B) ⟶ C,
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ w = p ∧
      CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ w = q := by
  let : Algebra A C := (p.hom.comp (algebraMap A B)).toAlgebra
  let l : B →ₐ[A] C := ⟨p.hom, fun _ => rfl⟩
  let r : B →ₐ[A] C := ⟨q.hom, fun a => DFunLike.congr_fun e.symm a⟩
  let w := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  refine ⟨CommRingCat.ofHom w.toRingHom, CommRingCat.hom_ext ?_, CommRingCat.hom_ext ?_⟩
  · ext b
    change w (b ⊗ₜ[A] (1 : B)) = p.hom b
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  · ext b
    change w ((1 : B) ⊗ₜ[A] b) = q.hom b
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl

set_option maxHeartbeats 800000 in
lemma exists_index (f : A ⟶ B) (hf : f.hom.FaithfullyFlat) (x : Coord A)
    (g : Mat B) (hg : g.det = 1)
    (he : ∀ (D : CommRingCat.{u}) (l r : B ⟶ D), f ≫ l = f ≫ r →
      Orbit ((x ≫ f) ≫ l) (g.map l.hom) (g.map r.hom)) :
    ∃ (b : B) (S : Finset ℤ), Indexed f x g b S := by
  let : Algebra A B := f.hom.toAlgebra
  let : Module.FaithfullyFlat A B := hf
  let D := CommRingCat.of (B ⊗[A] B)
  let L : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let J : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight
  let l : B ⟶ D := CommRingCat.ofHom L.toRingHom
  let r : B ⟶ D := CommRingCat.ofHom J.toRingHom
  have w : f ≫ l = f ≫ r :=
    CommRingCat.hom_ext Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  have ho := he D l r w
  obtain ⟨c, S, hc, hS⟩ := finite_label (by rw [mat_map_det, hg, map_one]) ho
  let E := CommRingCat.of (B ⊗[A] (B ⊗[A] B))
  let a : D ⟶ E := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B) L).toRingHom
  let d : D ⟶ E := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B) J).toRingHom
  let b : D ⟶ E := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have h := cocycle_nat hc ho (by rw [Category.assoc, Category.assoc, w]) a b d
    (by apply CommRingCat.hom_ext; apply RingHom.ext; intro t
        change t ⊗ₜ[A] J 1 = t ⊗ₜ[A] L 1
        rw [map_one, map_one]) rfl rfl
  obtain ⟨s, hs⟩ := split_cocycle (A := A) (B := B) c h
  refine ⟨s, S, ?_⟩
  intro C _ p q e
  obtain ⟨j, h₁, h₂⟩ := tensor_lift A B p q (congrArg CommRingCat.Hom.hom e)
  change l ≫ j = p at h₁
  change r ≫ j = q at h₂
  subst p q
  obtain ⟨n, hn⟩ := ho C j
  refine ⟨n, hS C j n hn, ?_, ?_⟩
  · rw [← Category.assoc]
    exact hn
  · have ht : j.hom (r.hom s - l.hom s) = (n : C) :=
      (congrArg j.hom hs).trans (hc C j n hn)
    rw [map_sub] at ht
    exact ht

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
open scoped TensorProduct
universe u
noncomputable section
variable {A B C D : CommRingCat.{u}}

def sliceAlg (A B : CommRingCat.{u}) [Algebra A B] (b : B) : Subalgebra A B where
  carrier := {z | ∀ (C : CommRingCat.{u}) [IsLocalRing C] (p q : B ⟶ C),
    p.hom.comp (algebraMap A B) = q.hom.comp (algebraMap A B) →
    p.hom b = q.hom b → p.hom z = q.hom z}
  zero_mem' := by intros C _ p q hp e; simp
  one_mem' := by intros C _ p q hp e; simp
  add_mem' := by
    intro x y hx hy C _ p q hp e
    rw [map_add, map_add, hx C p q hp e, hy C p q hp e]
  mul_mem' := by
    intro x y hx hy C _ p q hp e
    rw [map_mul, map_mul, hx C p q hp e, hy C p q hp e]
  algebraMap_mem' := fun a C _ p q hp _ => DFunLike.congr_fun hp a

lemma slice_mem (A B : CommRingCat.{u}) [Algebra A B] (b : B) :
    b ∈ sliceAlg A B b := fun _ _ _ _ _ e => e

lemma Indexed.test {f : A ⟶ B} {x : Coord A} {g : Mat B} {b : B} {S : Finset ℤ}
    (hi : Indexed f x g b S) (hg : g.det = 1) [IsLocalRing C] (p q : B ⟶ C)
    (e : f ≫ p = f ≫ q) :
    p.hom b = q.hom b ↔ g.map p.hom = g.map q.hom := by
  obtain ⟨n, _, hn, he⟩ := hi C p q e
  constructor
  · intro h
    have h0 : n = 0 := by
      by_contra ne
      exact (cast_unit ((x ≫ f) ≫ p) ne).ne_zero (by rw [← he, h, sub_self])
    rw [hn.2, h0, moveN_zero, mul_one]
  · intro h
    have h0 := label_unique (by rw [mat_map_det, hg, map_one]) hn
      (show Actual _ _ _ 0 from ⟨Or.inl rfl, by rw [moveN_zero, mul_one, h]⟩)
    rw [h0, Int.cast_zero] at he
    exact (sub_eq_zero.mp he).symm

lemma graph_open_aux {R S : CommRingCat.{u}} (m : R ⟶ S) (hm : Function.Surjective m.hom)
    (e : R) (he : IsUnit (m.hom e)) (h : ∀ a b : R, m.hom a = m.hom b → e*a = e*b) :
    IsOpenImmersion (Spec.map m) := by
  let : Algebra R S := m.hom.toAlgebra
  have : IsLocalization.Away e S := by
    refine IsLocalization.Away.mk e he ?_ ?_
    · intro t
      obtain ⟨z, rfl⟩ := hm t
      exact ⟨0, z, by rw [pow_zero, mul_one]; rfl⟩
    · intro a b h'
      exact ⟨1, by rw [pow_one]; exact h a b h'⟩
  exact IsOpenImmersion.of_isLocalization e

section Slice
variable (A B : CommRingCat.{u}) [Algebra A B] (b : B)

abbrev sliceRing := CommRingCat.of (sliceAlg A B b)
abbrev sliceInc : sliceRing A B b ⟶ B :=
  CommRingCat.ofHom (sliceAlg A B b).val.toRingHom
abbrev sliceBase : A ⟶ sliceRing A B b :=
  CommRingCat.ofHom (algebraMap A (sliceAlg A B b))

def sliceMult : (B ⊗[A] (sliceAlg A B b)) →ₐ[A] B :=
  Algebra.TensorProduct.lift (AlgHom.id A B) (sliceAlg A B b).val (fun _ _ => Commute.all _ _)

lemma sliceMult_left (t : B) :
    sliceMult A B b (t ⊗ₜ[A] 1) = t := by simp [sliceMult]

lemma sliceMult_right (t : sliceAlg A B b) :
    sliceMult A B b (1 ⊗ₜ[A] t) = (t : B) := by simp [sliceMult]

set_option maxHeartbeats 1200000 in
lemma slice_open [Module.Flat A B] (x : Coord A) (S : Finset ℤ)
    (hS : ∀ (C : CommRingCat.{u}) [IsLocalRing C] (p q : B ⟶ C),
      p.hom.comp (algebraMap A B) = q.hom.comp (algebraMap A B) →
      ∃ n ∈ S, q.hom b - p.hom b = (n : C)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (sliceMult A B b).toRingHom)) := by
  let L := sliceAlg A B b
  let D := CommRingCat.of (B ⊗[A] L)
  let E := CommRingCat.of (B ⊗[A] B)
  let w : D ⟶ E := CommRingCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id A B) L.val).toRingHom
  let m : D ⟶ B := CommRingCat.ofHom (sliceMult A B b).toRingHom
  let l : B ⟶ E := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let r : B ⟶ E := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let t : L := ⟨b, slice_mem A B b⟩
  let δ : D := (1 : B) ⊗ₜ[A] t - b ⊗ₜ[A] (1 : L)
  let e : D := ∏ n ∈ S.erase 0, (δ - (n : D))
  have hw : Function.Injective w.hom := by
    have h := (Module.Flat.iff_lTensor_preserves_injective_linearMap (R := A) (M := B)).mp
      inferInstance L.val.toLinearMap (show Function.Injective L.val from Subtype.val_injective)
    exact h
  have hs : m.hom δ = 0 := by
    unfold δ; rw [map_sub]
    change sliceMult A B b (1 ⊗ₜ[A] t) - sliceMult A B b (b ⊗ₜ[A] 1) = 0
    rw [sliceMult_left, sliceMult_right]
    exact sub_self _
  have he : IsUnit (m.hom e) := by
    unfold e
    rw [map_prod]
    apply IsUnit.prod_iff.mpr
    intro n hn
    rw [map_sub, hs, map_intCast, zero_sub]
    exact (cast_unit (x ≫ CommRingCat.ofHom (algebraMap A B)) (Finset.mem_erase.mp hn).1).neg
  refine graph_open_aux m (fun z => ⟨z ⊗ₜ[A] (1 : L), sliceMult_left _ _ _ z⟩) e he ?_
  intro z z' hz
  apply hw
  apply eq_local_tests (A := E)
  intro C _ j
  let p := l ≫ j
  let q := r ≫ j
  have H : p.hom.comp (algebraMap A B) = q.hom.comp (algebraMap A B) :=
    congrArg (fun f => j.hom.comp f) Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  obtain ⟨n, hn, hd⟩ := hS C p q H
  rw [map_mul, map_mul, map_mul, map_mul]
  by_cases h0 : n = 0
  · rw [h0, Int.cast_zero] at hd
    have h' : p.hom b = q.hom b := (sub_eq_zero.mp hd).symm
    have heq (a : B ⊗[A] L) : j.hom (w.hom a) = p.hom (m.hom a) := by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
      | tmul u v =>
        have hv := v.2 C p q H h'
        change j.hom (u ⊗ₜ[A] (v : B)) = p.hom (u * (v : B))
        rw [map_mul, hv]
        change _ = j.hom (u ⊗ₜ[A] (1 : B)) * j.hom ((1 : B) ⊗ₜ[A] (v : B))
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [heq z, heq z', hz]
  · have hz' : j.hom (w.hom e) = 0 := by
      unfold e
      rw [map_prod, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h0, hn⟩)
      rw [map_sub, map_sub, map_intCast, map_intCast]
      apply sub_eq_zero.mpr
      unfold δ
      rw [map_sub, map_sub]
      exact hd
    rw [hz', zero_mul, zero_mul]

end Slice
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
open scoped TensorProduct
universe u
noncomputable section
variable {A B C D : CommRingCat.{u}} {X Y Z : Scheme.{u}}

lemma slice_flat (A B : CommRingCat.{u}) [Algebra A B] (b : B) (x : Coord A) (S : Finset ℤ)
    (hf : FP (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hS : ∀ (C : CommRingCat.{u}) [IsLocalRing C] (p q : B ⟶ C),
      p.hom.comp (algebraMap A B) = q.hom.comp (algebraMap A B) →
      ∃ n ∈ S, q.hom b - p.hom b = (n : C)) :
    FP (Spec.map (sliceInc A B b)) := by
  have hfl : Module.Flat A B := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf.1)
  let D := CommRingCat.of (B ⊗[A] (sliceAlg A B b))
  let r : sliceRing A B b ⟶ D := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let m : D ⟶ B := CommRingCat.ofHom (sliceMult A B b).toRingHom
  have hm : IsOpenImmersion (Spec.map m) := slice_open A B b x S hS
  have hr : FP (Spec.map r) := MorphismProperty.of_isPullback
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct A B (sliceAlg A B b))) hf
  have h : sliceInc A B b = r ≫ m :=
    CommRingCat.hom_ext (RingHom.ext fun z => (sliceMult_right A B b z).symm)
  rw [h, Spec.map_comp]
  exact FP.comp_mem _ _ ⟨inferInstance, inferInstance⟩ hr

namespace Spot

lemma orbit_of_v {f : A ⟶ B} {r : RVObj.{u} ⟶ B} {a : Section (Spec A)}
    (he : v.app (op (Spec B)) (Spec.map r) = R.map (Spec.map f).op a) :
    ∀ (D : CommRingCat.{u}) (p q : B ⟶ D), f ≫ p = f ≫ q →
      Orbit ((Spec.preimage (src a) ≫ f) ≫ p)
        ((gV.map r.hom).map p.hom) ((gV.map r.hom).map q.hom) := by
  intro D p q h
  have hg := v_hasLift r
  rw [he, hasLift_map, Category.id_comp] at hg
  have hp := hasLift_change hg p
  have hq := hasLift_change hg q
  rw [← Spec.map_comp, ← h, Spec.map_comp] at hq
  have ht := hasLift_compat hp hq
  rw [atMap_change, atMap_spec] at ht
  exact ht

lemma chart_ring (f : A ⟶ B) (hf : FFC f) (r : RVObj.{u} ⟶ B) (a : Section (Spec A))
    (he : v.app (op (Spec B)) (Spec.map r) = R.map (Spec.map f).op a) :
    ∃ (C : CommRingCat.{u}) (u : A ⟶ C) (t : RVObj.{u} ⟶ C) (j : C ⟶ B),
      u ≫ j = f ∧ t ≫ j = r ∧ FP (Spec.map j) ∧
        ∀ (D : CommRingCat.{u}) (p q : B ⟶ D), f ≫ p = f ≫ q → r ≫ p = r ≫ q →
          j ≫ p = j ≫ q := by
  let x := Spec.preimage (src a)
  let g := gV.map r.hom
  have hg : g.det = 1 := (hasLift_valid (v_hasLift r)).1
  obtain ⟨b, S, h⟩ := exists_index f hf.1 x g hg (orbit_of_v he)
  have hs : Spec.preimage s_V ≫ r = x ≫ f := by
    have e := congrArg src he
    change Spec.map r ≫ s_V = Spec.map f ≫ src a at e
    rw [← atMap_spec, ← atMap_spec]
    exact congrArg Spec.preimage e
  let : Algebra A B := f.hom.toAlgebra
  let L := sliceAlg A B b
  have hk (z : RVObj.{u}) : r.hom z ∈ L := by
    intro C _ p q e w
    have h1 : f ≫ p = f ≫ q := CommRingCat.hom_ext e
    have h2 := (h.test hg p q h1).mp w
    have h3 : r ≫ p = r ≫ q := by
      apply evalV_ext
      · rw [← Category.assoc, ← Category.assoc, hs, Category.assoc, Category.assoc, h1]
      · exact h2
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h3) z
  let t : RVObj.{u} ⟶ sliceRing A B b := CommRingCat.ofHom (r.hom.codRestrict L.toSubring hk)
  refine ⟨_, sliceBase A B b, t, sliceInc A B b, rfl, rfl, ?_, ?_⟩
  · apply slice_flat _ _ _ x S ((FFC.iff _).mp hf).1
    intro C _ p q e
    obtain ⟨n, hn, _, he⟩ := h C p q (CommRingCat.hom_ext e)
    exact ⟨n, hn, he⟩
  · intro D p q e w
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    apply eq_local_tests (A := D)
    intro E _ k
    have e₁ : f ≫ p ≫ k = f ≫ q ≫ k := by rw [← Category.assoc, e, Category.assoc]
    have w₁ : g.map (p ≫ k).hom = g.map (q ≫ k).hom := by
      unfold g
      rw [mat_map_comp, mat_map_comp, ← Category.assoc, w, Category.assoc]
    exact z.2 E (p ≫ k) (q ≫ k) (congrArg CommRingCat.Hom.hom e₁)
      ((h.test hg _ _ e₁).mpr w₁)

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

lemma open_image (f : X ⟶ Y) (h : FP f) :
    ∃ (W : Scheme.{u}) (e : X ⟶ W) (j : W ⟶ Y),
      e ≫ j = f ∧ IsOpenImmersion j ∧ Surjective e ∧ FP e := by
  obtain ⟨_, _⟩ := h
  let U : Y.Opens := ⟨Set.range f, f.isOpenMap.isOpen_range⟩
  let e := IsOpenImmersion.lift U.ι f (by simp [U])
  have he : e ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨U, e, U.ι, he, inferInstance, ?_, ?_⟩
  · constructor
    rintro ⟨y, x, hx⟩
    exact ⟨x, by apply U.ι.injective; rw [← Scheme.Hom.comp_apply, he]; exact hx⟩
  · have hp : IsPullback (𝟙 X) e f U.ι :=
      IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, he]⟩
    exact MorphismProperty.of_isPullback hp ⟨inferInstance, inferInstance⟩

lemma open_mono (f : X ⟶ Y) [Mono f] (q : Z ⟶ X) [Surjective q] (h : FP (q ≫ f)) :
    IsOpenImmersion f := by
  obtain ⟨W, e, j, he, hj, hs, hf, hl⟩ := open_image _ h
  have hw : ∀ {T : Scheme.{u}} (a b : T ⟶ Z), a ≫ e = b ≫ e → a ≫ q = b ≫ q := by
    intro T a b ha
    apply (cancel_mono f).mp
    rw [Category.assoc, Category.assoc, ← he, ← Category.assoc, ha, Category.assoc]
  let g := EffectiveEpi.desc e q hw
  have hg : g ≫ f = j := by
    apply (cancel_epi e).mp
    rw [← Category.assoc, EffectiveEpi.fac, he]
  have hg' : Mono g := mono_of_mono_fac hg
  have hq : Set.range f ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := q.surjective x
    exact ⟨e z, by rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]⟩
  let k := IsOpenImmersion.lift j f hq
  have hk : k ≫ j = f := IsOpenImmersion.lift_fac _ _ _
  have : IsIso k := ⟨g, (cancel_mono f).mp (by rw [Category.assoc, hg, hk, Category.id_comp]),
    (cancel_mono j).mp (by rw [Category.assoc, hk, hg, Category.id_comp])⟩
  rw [← hk]
  infer_instance

lemma mono_open_near (e : X ⟶ Y) [Mono e]
    (h : ∀ x : X, ∃ (Z : Scheme.{u}) (j : Z ⟶ Y), IsOpenImmersion j ∧
      e x ∈ Set.range j ∧ ∃ i : Z ⟶ X, i ≫ e = j) : IsOpenImmersion e := by
  apply IsZariskiLocalAtTarget.of_forall_source_exists_preimage (P := @IsOpenImmersion)
  intro x
  obtain ⟨Z, j, hj, hx, i, hi⟩ := h x
  let U := j.opensRange
  let W := e ⁻¹ᵁ U
  refine ⟨U, hx, ?_⟩
  let k := IsOpenImmersion.lift j (W.ι ≫ e) (by
    rintro _ ⟨w, rfl⟩
    exact w.2)
  have hk : k ≫ j = W.ι ≫ e := IsOpenImmersion.lift_fac _ _ _
  let l := IsOpenImmersion.lift W.ι i (by
    rintro _ ⟨t, rfl⟩
    refine ⟨⟨i t, ?_⟩, rfl⟩
    change e (i t) ∈ Set.range j
    exact ⟨t, by rw [← Scheme.Hom.comp_apply, hi]⟩)
  have hl : l ≫ W.ι = i := IsOpenImmersion.lift_fac _ _ _
  have : IsIso k := by
    refine ⟨l, ?_, ?_⟩
    · apply (cancel_mono (W.ι ≫ e)).mp
      rw [Category.assoc, ← Category.assoc l, hl, hi, hk, Category.id_comp]
    · apply (cancel_mono j).mp
      rw [Category.assoc, hk, ← Category.assoc, hl, hi, Category.id_comp]
  change IsOpenImmersion (W.ι ≫ e)
  rw [← hk]
  infer_instance

lemma maps_to_affine {u v : X ⟶ Y}
    (h : ∀ (A : CommRingCat.{u}) (k : Spec A ⟶ X), k ≫ u = k ≫ v) : u = v := by
  apply X.affineCover.hom_ext
  intro i
  exact h _ _

lemma together (e : Z ⟶ X) [Surjective e] [Flat e] [LocallyOfFinitePresentation e]
    (a b : T ⟶ X) :
    ∃ (H : Scheme.{u}) (k : H ⟶ T) (_ : Epi k) (l r : H ⟶ Z),
      l ≫ e = k ≫ a ∧ r ≫ e = k ≫ b := by
  let p := pullback.fst a e
  let q := pullback.snd a e
  let u := pullback.fst (p ≫ b) e
  let v := pullback.snd (p ≫ b) e
  refine ⟨_, u ≫ p, inferInstance, u ≫ q, v, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, show q ≫ e = p ≫ a from pullback.condition.symm]
  · rw [Category.assoc]; exact pullback.condition.symm

end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

lemma relation_v (p q : RVObj.{u} ⟶ A) (he : v.app (op (Spec A)) (Spec.map p) =
    v.app (op (Spec A)) (Spec.map q)) :
    (Spec.preimage s_V ≫ p = Spec.preimage s_V ≫ q) ∧
    Orbit (Spec.preimage s_V ≫ p) (gV.map p.hom) (gV.map q.hom) := by
  have h := v_hasLift q
  rw [← he] at h
  have e := congrArg src he
  rw [v_src, v_src] at e
  have t := hasLift_compat (v_hasLift p) h
  rw [v_src, atMap_comp, Category.id_comp, atMap_spec] at t
  exact ⟨by rw [← atMap_spec, ← atMap_spec, atMap, atMap, e], t⟩

lemma eq_near_point [IsLocalRing K] (p q : RVObj.{u} ⟶ A)
    (he : v.app (op (Spec A)) (Spec.map p) = v.app (op (Spec A)) (Spec.map q))
    (f : A ⟶ K) (hf : p ≫ f = q ≫ f) :
    ∃ (C : CommRingCat.{u}) (j : C ⟶ K) (k : A ⟶ C),
      k ≫ j = f ∧ IsOpenImmersion (Spec.map k) ∧ p ≫ k = q ≫ k := by
  obtain ⟨hx, ho⟩ := relation_v p q he
  let P := Ideal.comap f.hom (IsLocalRing.maximalIdeal K)
  obtain ⟨s, hs, n, hn⟩ := tag_exists_at _ _ _
    (hasLift_valid (v_hasLift p)).1 ho P
  have hu : IsUnit (f.hom s) := IsLocalRing.notMem_maximalIdeal.mp hs
  have h0 : n = 0 := by
    by_contra ne
    apply hu.ne_zero
    apply hn K f 0 _ ne
    exact ⟨Or.inl rfl, by rw [moveN_zero, mul_one, mat_map_comp, mat_map_comp, hf]⟩
  subst n
  let C := CommRingCat.of (Localization.Away s)
  let k : A ⟶ C := CommRingCat.ofHom (algebraMap A (Localization.Away s))
  let j : C ⟶ K := CommRingCat.ofHom (IsLocalization.Away.lift (g := f.hom) (x := s) hu)
  refine ⟨C, j, k, CommRingCat.hom_ext (RingHom.ext fun t => ?_),
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := A) s, ?_⟩
  · exact IsLocalization.Away.lift_eq s hu t
  apply evalV_ext
  · rw [← Category.assoc, ← Category.assoc, hx]
  · ext i l
    apply eq_local_tests (A := C)
    intro D _ z
    obtain ⟨m, hmn, h⟩ := ho D (k ≫ z)
    have hm : 0 = m := by
      by_contra ne
      have hu' : IsUnit (k.hom s) := IsLocalization.Away.algebraMap_isUnit s
      exact (hu'.map z.hom).ne_zero (hn D (k ≫ z) m ⟨hmn, h⟩ ne)
    rw [← hm, moveN_zero, mul_one] at h
    exact congrArg (fun a => a i l) h.symm

lemma equal_open (p q : X ⟶ V.{u}) (h : v.app (op X) p = v.app (op X) q) :
    IsOpenImmersion (equalizer.ι p q) := by
  let e := equalizer.ι p q
  apply mono_open_near
  intro t
  let K := (equalizer p q).residueField t
  let f := (equalizer p q).fromSpecResidueField t
  obtain ⟨A, u, hu, ht, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show e t ∈ (⊤ : X.Opens) from trivial)
  have hi : Set.range (f ≫ e) ⊆ Set.range u := by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact ht
  let l := IsOpenImmersion.lift u (f ≫ e) hi
  have hl : l ≫ u = f ≫ e := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨p', hp⟩ := Spec.map_surjective (u ≫ p)
  obtain ⟨q', hq⟩ := Spec.map_surjective (u ≫ q)
  obtain ⟨k, hk⟩ := Spec.map_surjective l
  have h₁ : v.app (op (Spec A)) (Spec.map p') = v.app (op (Spec A)) (Spec.map q') := by
    rw [hp, hq, app_comp v p, app_comp v q, h]
  have h₂ : p' ≫ k = q' ≫ k := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hk, hp, hq, ← Category.assoc, ← Category.assoc, hl,
      Category.assoc, Category.assoc, show e ≫ p = e ≫ q from equalizer.condition _ _]
  obtain ⟨C, j, r, hj, hr, her⟩ := eq_near_point p' q' h₁ k h₂
  let w := Spec.map r ≫ u
  have hw : w ≫ p = w ≫ q := by
    rw [show w = Spec.map r ≫ u from rfl, Category.assoc, Category.assoc, ← hp, ← hq,
      ← Spec.map_comp, ← Spec.map_comp, her]
  refine ⟨_, w, inferInstance, ?_, equalizer.lift w hw, equalizer.lift_ι _ _⟩
  let z := IsLocalRing.closedPoint K
  refine ⟨Spec.map j z, ?_⟩
  change (Spec.map r ≫ u) (Spec.map j z) = e t
  erw [← Scheme.Hom.comp_apply, ← Category.assoc, ← Spec.map_comp, hj, hk, hl,
    Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

lemma sep (f : X ⟶ Y) [Surjective f] [Flat f] [LocallyOfFinitePresentation f] :
    Function.Injective (R.map f.op) := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp isSheaf.{u}
  exact Presieve.isSeparatedFor_singleton.mp (h.isSheafFor _
    (Precoverage.generate_mem_toGrothendieck f.singleton_mem_fppfPrecoverage)).isSeparatedFor

structure Patch (a : yoneda.obj X ⟶ R) where
  W : Scheme.{u}
  p : W ⟶ X
  q : W ⟶ V.{u}
  comm : a.app (op W) p = v.app (op W) q
  joint : ∀ (T : Scheme.{u}) (l r : T ⟶ W), l ≫ p = r ≫ p → l ≫ q = r ≫ q → l = r
  sample : ∃ (B : Scheme.{u}) (e : B ⟶ W), Surjective e ∧ FP e ∧ FP (e ≫ p)

lemma patch_of_lift (a : yoneda.obj X ⟶ R) (i : Spec A ⟶ X) [IsOpenImmersion i]
    (f : A ⟶ B) (hf : FFC f) (r : RVObj.{u} ⟶ B)
    (he : v.app (op (Spec B)) (Spec.map r) = a.app (op (Spec B)) (Spec.map f ≫ i)) :
    ∃ (P : Patch a) (e : Spec B ⟶ P.W),
      e ≫ P.p = Spec.map f ≫ i ∧ e ≫ P.q = Spec.map r := by
  rw [app_comp] at he
  obtain ⟨C, u, t, j, hu, ht, hj, hw⟩ := chart_ring f hf r _ he
  obtain ⟨W, e, l, hel, hl, hs, he'⟩ := open_image _ hj
  let p := l ≫ Spec.map u ≫ i
  let q := l ≫ Spec.map t
  have h1 : e ≫ p = Spec.map f ≫ i := by
    unfold p
    rw [← Category.assoc, hel, ← Category.assoc, ← Spec.map_comp, hu]
  have h2 : e ≫ q = Spec.map r := by
    unfold q
    rw [← Category.assoc, hel, ← Spec.map_comp, ht]
  have h3 : a.app (op W) p = v.app (op W) q := by
    obtain ⟨_, _⟩ := he'
    apply sep e
    rw [← app_comp, ← app_comp, h1, h2, he, app_comp]
  have h4 : FP (e ≫ p) := by
    rw [h1]
    exact FP.comp_mem _ _ ((FFC.iff f).mp hf).1 ⟨inferInstance, inferInstance⟩
  refine ⟨⟨W, p, q, h3, ?_, ⟨_, e, hs, he', h4⟩⟩, e, h1, h2⟩
  intro T α β ha hb
  obtain ⟨_, _⟩ := he'
  obtain ⟨Z, k, hk, d, d', hd, hd'⟩ := together e α β
  apply (cancel_epi k).mp
  rw [← hd, ← hd']
  apply (cancel_mono l).mp
  rw [Category.assoc, Category.assoc, hel]
  have H₁ : d ≫ Spec.map f = d' ≫ Spec.map f := by
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, ← h1, ← Category.assoc d e, ← Category.assoc d' e, hd, hd',
      Category.assoc, Category.assoc, ha]
  have H₂ : d ≫ Spec.map r = d' ≫ Spec.map r := by
    rw [← h2, ← Category.assoc d e, ← Category.assoc d' e, hd, hd', Category.assoc, Category.assoc, hb]
  apply maps_to_affine
  intro D m
  obtain ⟨z, hz⟩ := Spec.map_surjective (m ≫ d)
  obtain ⟨z', hz'⟩ := Spec.map_surjective (m ≫ d')
  have h (L : CommRingCat.{u}) (b : L ⟶ B)
      (H : d ≫ Spec.map b = d' ≫ Spec.map b) : b ≫ z = b ≫ z' := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hz, hz', Category.assoc, Category.assoc, H]
  rw [← Category.assoc, ← Category.assoc, ← hz, ← hz', ← Spec.map_comp,
    ← Spec.map_comp, hw D z z' (h _ f H₁) (h _ r H₂)]

lemma Patch.pull {a : yoneda.obj X ⟶ R} (P : Patch a) (b : T ⟶ X) (c : T ⟶ V.{u})
    (h : a.app (op T) b = v.app (op T) c) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ P.W) (k : Z ⟶ T),
      IsOpenImmersion k ∧ j ≫ P.p = k ≫ b ∧ j ≫ P.q = k ≫ c ∧
      ∀ (Y : Scheme.{u}) (l : Y ⟶ P.W) (r : Y ⟶ T), l ≫ P.p = r ≫ b →
        l ≫ P.q = r ≫ c → ∃ m : Y ⟶ Z, m ≫ j = l ∧ m ≫ k = r := by
  let s := pullback.fst P.p b
  let t := pullback.snd P.p b
  let u := s ≫ P.q
  let w := t ≫ c
  have hw : s ≫ P.p = t ≫ b := pullback.condition
  have he : v.app (op (pullback P.p b)) u = v.app (op (pullback P.p b)) w := by
    unfold u w
    rw [app_comp, app_comp v c, ← P.comm, ← h, ← app_comp, ← app_comp, hw]
  let e := equalizer.ι u w
  have ho : IsOpenImmersion e := equal_open _ _ he
  have hp : (e ≫ s) ≫ P.p = (e ≫ t) ≫ b := by rw [Category.assoc, Category.assoc, hw]
  have hq : (e ≫ s) ≫ P.q = (e ≫ t) ≫ c := by
    rw [Category.assoc, Category.assoc]; exact equalizer.condition u w
  have hm : Mono (e ≫ t) := by
    constructor
    intro Y l r h
    have h₁ : l ≫ e ≫ s = r ≫ e ≫ s := by
      apply P.joint
      · rw [Category.assoc l (e ≫ s), Category.assoc r (e ≫ s), hp, ← Category.assoc l (e ≫ t), ← Category.assoc r (e ≫ t), h]
      · rw [Category.assoc l (e ≫ s), Category.assoc r (e ≫ s), hq, ← Category.assoc l (e ≫ t), ← Category.assoc r (e ≫ t), h]
    apply (cancel_mono e).mp
    apply pullback.hom_ext
    · exact (Category.assoc ..).trans (h₁.trans (Category.assoc ..).symm)
    · exact (Category.assoc ..).trans (h.trans (Category.assoc ..).symm)
  refine ⟨_, e ≫ s, e ≫ t, ?_, hp, hq, ?_⟩
  · obtain ⟨B, j, hj, ⟨hjf, hjl⟩, hcomp⟩ := P.sample
    let l := pullback.fst j s
    let r := pullback.snd j s
    have hpb : IsPullback l r j s := IsPullback.of_hasPullback j s
    have hpb' : IsPullback l (r ≫ t) (j ≫ P.p) b :=
      hpb.paste_vert (IsPullback.of_hasPullback P.p b)
    have hrt : FP (r ≫ t) := MorphismProperty.of_isPullback hpb' hcomp
    have hr : Surjective r := by unfold r; infer_instance
    let y := pullback.snd r e
    let z := pullback.fst r e
    have hy : Surjective y := by unfold y; infer_instance
    apply open_mono _ y
    rw [← Category.assoc, show y ≫ e = z ≫ r from pullback.condition.symm, Category.assoc]
    have hz : IsOpenImmersion z := by unfold z; infer_instance
    exact FP.comp_mem _ _ ⟨inferInstance, inferInstance⟩ hrt
  · intro Y l r hp hq
    let d := pullback.lift l r hp
    have hdu : d ≫ u = d ≫ w := by
      unfold u w s t d
      rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hq]
    exact ⟨equalizer.lift d hdu, by rw [← Category.assoc, equalizer.lift_ι]; exact pullback.lift_fst _ _ _,
      by rw [← Category.assoc, equalizer.lift_ι]; exact pullback.lift_snd _ _ _⟩

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

variable (a : yoneda.obj X ⟶ R)

def Pairs : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj Y := {t : (Y.unop ⟶ X) × (Y.unop ⟶ V.{u}) //
    a.app Y t.1 = v.app Y t.2}
  map {Y Z} f := ↾fun t => ⟨(f.unop ≫ t.1.1, f.unop ≫ t.1.2),
    (app_comp a _ f.unop).trans ((congrArg (R.map f) t.2).trans (app_comp v _ f.unop).symm)⟩
  map_id := by
    intro Y; ext t <;> simp
  map_comp := by
    intro Y Z T f g; ext t <;> simp

lemma pairs_sheaf : Presheaf.IsSheaf Scheme.zariskiTopology (Pairs a) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T S hs b hb
  let s : Presieve.FamilyOfElements (yoneda.obj X) S.arrows := fun {_} f h => (b f h).1.1
  let t : Presieve.FamilyOfElements (yoneda.obj V.{u}) S.arrows := fun {_} f h => (b f h).1.2
  have h₁ : s.Compatible := by
    intro Y Z W f g p q hp hq e
    exact congrArg (fun x : (Pairs a).obj (op W) => x.1.1) (hb f g hp hq e)
  have h₂ : t.Compatible := by
    intro Y Z W f g p q hp hq e
    exact congrArg (fun x : (Pairs a).obj (op W) => x.1.2) (hb f g hp hq e)
  have hy (U : Scheme.{u}) : Presieve.IsSheaf Scheme.zariskiTopology (yoneda.obj U) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨p, hp, up⟩ := hy X S hs s h₁
  obtain ⟨q, hq, uq⟩ := hy V S hs t h₂
  have e₁ {Y : Scheme.{u}} (f : Y ⟶ T) (h : S f) : f ≫ p = (b f h).1.1 := hp f h
  have e₂ {Y : Scheme.{u}} (f : Y ⟶ T) (h : S f) : f ≫ q = (b f h).1.2 := hq f h
  have hR : Presieve.IsSheaf Scheme.zariskiTopology R.{u} := Presieve.isSheaf_of_le _
    (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage)
    ((isSheaf_iff_isSheaf_of_type _ _).mp isSheaf)
  have H : a.app (op T) p = v.app (op T) q := by
    apply (hR S hs).isSeparatedFor.ext
    intro Y f h
    rw [← app_comp, ← app_comp, e₁ f h, e₂ f h]
    exact (b f h).2
  refine ⟨⟨(p, q), H⟩, ?_, ?_⟩
  · intro Y f h
    exact Subtype.ext (Prod.ext (e₁ f h) (e₂ f h))
  · intro y hy
    apply Subtype.ext
    apply Prod.ext
    · apply up
      intro Y f h
      exact congrArg (fun z : (Pairs a).obj (op Y) => z.1.1) (hy f h)
    · apply uq
      intro Y f h
      exact congrArg (fun z : (Pairs a).obj (op Y) => z.1.2) (hy f h)

variable {a}

def Patch.incl (P : Patch a) : yoneda.obj P.W ⟶ Pairs a :=
  yonedaEquiv.symm ⟨(P.p, P.q), P.comm⟩

lemma Patch.isOpen (P : Patch a) : IsOpenImmersion.presheaf P.incl := by
  apply MorphismProperty.relative.of_exists
  intro T γ
  let t := γ.app (op T) (𝟙 T)
  have hγ (Y : Scheme.{u}) (f : Y ⟶ T) :
      γ.app (op Y) f = (Pairs a).map f.op t := by
    have h := ConcreteCategory.congr_hom (γ.naturality f.op) (𝟙 T)
    change γ.app (op Y) (f ≫ 𝟙 _) = _ at h
    rwa [Category.comp_id] at h
  obtain ⟨Z, j, k, hk, hp, hq, H⟩ := P.pull t.1.1 t.1.2 t.2
  refine ⟨Z, yoneda.map j, k, ?_, hk⟩
  apply IsPullback.of_forall_isPullback_app
  intro Y
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro h
    change P.incl.app (op Y.unop) (h ≫ j) = γ.app (op Y.unop) (h ≫ k)
    rw [hγ]
    apply Subtype.ext
    apply Prod.ext
    · change (h ≫ j) ≫ P.p = (h ≫ k) ≫ t.1.1
      rw [Category.assoc, Category.assoc, hp]
    · change (h ≫ j) ≫ P.q = (h ≫ k) ≫ t.1.2
      rw [Category.assoc, Category.assoc, hq]
  · exact fun _ _ w => (cancel_mono k).mp w.2
  · intro l r h
    change P.incl.app (op Y.unop) l = γ.app (op Y.unop) r at h
    rw [hγ] at h
    exact H _ l r (congrArg (fun z : (Pairs a).obj (op Y.unop) => z.1.1) h)
      (congrArg (fun z : (Pairs a).obj (op Y.unop) => z.1.2) h)

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot
variable {a : yoneda.obj X ⟶ R}

def Covers {ι : Type u} (P : ι → Patch a) : Prop :=
  ∀ (T : Scheme.{u}) (p : T ⟶ X) (q : T ⟶ V.{u}), a.app (op T) p = v.app (op T) q →
    ∀ t : T, ∃ (i : ι) (D : Scheme.{u}) (j : D ⟶ T) (k : D ⟶ (P i).W),
      t ∈ Set.range j ∧ k ≫ (P i).p = j ≫ p ∧ k ≫ (P i).q = j ≫ q

lemma open_cover_of_points {T : Scheme.{u}} (Y : T → Scheme.{u}) (k : ∀ t, Y t ⟶ T)
    (hk : ∀ t, IsOpenImmersion (k t)) (hs : ∀ t, t ∈ Set.range (k t)) :
    Presieve.ofArrows Y k ∈ Scheme.precoverage @IsOpenImmersion T := by
  apply (Scheme.presieve₀_mem_precoverage_iff (P := @IsOpenImmersion) (⟨T, Y, k⟩ : PreZeroHypercover T)).mpr
  exact ⟨fun t => ⟨t, hs t⟩, hk⟩

lemma sigma_surj {ι : Type u} {P : ι → Patch a} (h : Covers P) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc (fun i => (P i).incl)) := by
  constructor
  intro T s
  let t : (Pairs a).obj (op T) := s
  let p := t.1.1
  let q := t.1.2
  have hl (x : T) : ∃ (Y : Scheme.{u}) (k : Y ⟶ T), IsOpenImmersion k ∧ x ∈ Set.range k ∧
      Presheaf.imageSieve (Sigma.desc (fun i => (P i).incl)) s k := by
    obtain ⟨i, D, j, l, ⟨d, hd⟩, hp, hq⟩ := h T p q t.2 x
    obtain ⟨Z, m, k, hk, e₁, e₂, H⟩ := (P i).pull p q t.2
    obtain ⟨g, _, hg⟩ := H D l j hp hq
    let r := Sigma.ι (fun i => yoneda.obj (P i).W) i
    refine ⟨Z, k, hk, ⟨g d, by rw [← Scheme.Hom.comp_apply, hg, hd]⟩, r.app (op Z) m, ?_⟩
    have hr : r ≫ Sigma.desc (fun i => (P i).incl) = (P i).incl := Sigma.ι_desc _ _
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op Z)) m
    exact he.trans (Subtype.ext (Prod.ext e₁ e₂))
  choose Y k hk hs he using hl
  apply Scheme.zariskiTopology.superset_covering _ (Precoverage.generate_mem_toGrothendieck
    (open_cover_of_points Y k hk hs))
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact he

lemma represented {ι : Type u} (P : ι → Patch a) (h : Covers P) :
    ∃ (W : Scheme.{u}) (p : W ⟶ X) (q : W ⟶ V.{u}),
      IsPullback (yoneda.map p) (yoneda.map q) a v := by
  have := sigma_surj h
  let F : Sheaf Scheme.zariskiTopology.{u} (Type u) := ⟨Pairs a, pairs_sheaf a⟩
  have hr : (Pairs a).IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable (F := F)
      (f := fun i => (P i).incl) (fun i => (P i).isOpen)
  obtain ⟨W, ⟨e⟩⟩ := hr
  let d : yoneda.obj W ≅ Pairs a := Functor.representableByEquiv e
  let s := d.hom.app (op W) (𝟙 W)
  have he (T : Scheme.{u}) (f : T ⟶ W) :
      d.hom.app (op T) f = (Pairs a).map f.op s := by
    have he := ConcreteCategory.congr_hom (d.hom.naturality f.op) (𝟙 W)
    change d.hom.app (op T) (f ≫ 𝟙 _) = _ at he
    rwa [Category.comp_id] at he
  refine ⟨W, s.1.1, s.1.2, pb_criterion _ _ _ _ ?_ ?_ ?_⟩
  · intro T f
    exact ((Pairs a).map f.op s).2
  · intro T f g h₁ h₂
    apply (d.app (op T)).toEquiv.injective
    change d.hom.app (op T) f = d.hom.app (op T) g
    rw [he, he]
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro T p q hp
    obtain ⟨f, hf⟩ := (d.app (op T)).toEquiv.surjective ⟨(p, q), hp⟩
    change d.hom.app (op T) f = _ at hf
    rw [he] at hf
    exact ⟨f, congrArg (fun z : (Pairs a).obj (op T) => z.1.1) hf,
      congrArg (fun z : (Pairs a).obj (op T) => z.1.2) hf⟩

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

def Off (z : U.{u}) : Prop := X0 ∉ z.asIdeal ∨ X1 ∉ z.asIdeal

lemma off_of_field [IsLocalRing A] (x : Coord A) (h : FreeAt x) (z : Spec A) :
    Off (Spec.map x z) := by
  rcases h.either with e | e
  · left
    exact fun he => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ he (isUnit_of_mul_isUnit_right e))
  · right
    exact fun he => z.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ he (isUnit_of_mul_isUnit_right (show IsUnit (x.hom X1 * x.hom X1) from by simpa using e.neg)))

lemma good_neighborhood (s : X ⟶ U.{u}) (z : X) :
    ∃ (A : CommRingCat.{u}) (i : Spec A ⟶ X), IsOpenImmersion i ∧ z ∈ Set.range i ∧
      (Off (s z) → FreeAt (atMap s i)) := by
  have aux (r : RU.{u}) (hr : r ∉ (s z).asIdeal) :
      ∃ (A : CommRingCat.{u}) (i : Spec A ⟶ X), IsOpenImmersion i ∧ z ∈ Set.range i ∧
        IsUnit ((atMap s i).hom r) := by
    let O : U.{u}.Opens := PrimeSpectrum.basicOpen r
    obtain ⟨A, i, hi, hz, h⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (show z ∈ s ⁻¹ᵁ O from hr)
    refine ⟨A, i, hi, hz, ?_⟩
    by_contra hu
    obtain ⟨P, hp, he⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hu)
    let p : Spec A := ⟨P, inferInstance⟩
    have H : r ∉ ((i ≫ s) p).asIdeal := h ⟨p, rfl⟩
    have e : Spec.map (atMap s i) = i ≫ s := Spec.map_preimage _
    rw [← e] at H
    exact H (he (Ideal.subset_span (Set.mem_singleton _)))
  by_cases h : Off (s z)
  · rcases h with h | h
    · obtain ⟨A, i, hi, hz, hu⟩ := aux X0 h
      obtain ⟨r, hr⟩ := hu.exists_left_inv
      exact ⟨A, i, hi, hz, fun _ => ⟨r, 0, by rw [zero_mul, add_zero, hr]⟩⟩
    · obtain ⟨A, i, hi, hz, hu⟩ := aux X1 h
      obtain ⟨r, hr⟩ := hu.exists_left_inv
      exact ⟨A, i, hi, hz, fun _ => ⟨0, r, by rw [zero_mul, zero_add, hr]⟩⟩
  · obtain ⟨A, i, hi, hz, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (show z ∈ (⊤ : X.Opens) from trivial)
    exact ⟨A, i, hi, hz, fun e => (h e).elim⟩

lemma shift_exists (r : RVObj.{u} ⟶ A) (n : ℤ) (hn : n = 0 ∨ FreeAt (Spec.preimage s_V ≫ r)) :
    ∃ l : RVObj.{u} ⟶ A, v.app (op (Spec A)) (Spec.map l) = v.app (op (Spec A)) (Spec.map r) ∧
      ∀ (K : CommRingCat.{u}) (k : A ⟶ K) (q : RVObj.{u} ⟶ K),
        Spec.preimage s_V ≫ r ≫ k = Spec.preimage s_V ≫ q →
        Actual ((Spec.preimage s_V ≫ r) ≫ k) (gV.map (r ≫ k).hom) (gV.map q.hom) n →
        l ≫ k = q := by
  let a := v.app (op (Spec A)) (Spec.map r)
  let x := Spec.preimage s_V ≫ r
  let g := gV.map r.hom
  let m := g * moveN x n
  have ha : hasLift a (𝟙 _) g := v_hasLift r
  have h₁ : atMap (src a) (𝟙 _) = x := by
    rw [v_src, atMap_comp, Category.id_comp, atMap_spec]
  have h₂ : GoodMat x x (moveN x n) :=
    ⟨det_one_add_smul_Nmat _ _ _, one_add_smul_Nmat_mulVec _ _ _⟩
  have h₃ : hasLift a (𝟙 _) m := by
    refine (decode a.2.2).contains ha ?_ ?_
    · have H := hasLift_valid ha
      rw [h₁] at H
      change GoodMat (atMap (src a) _) _ _
      rw [h₁]
      exact h₂.mul H
    · change Orbit (atMap (src a) _) _ _
      rw [h₁]
      exact fun _ _ k => (show ShiftEq x g m from ⟨n, hn, rfl⟩).next k
  obtain ⟨l, hl, he⟩ := v_repr h₃
  refine ⟨l, he, ?_⟩
  intro K k q hq hm
  apply evalV_ext
  · have H := (relation_v l r he).1
    rw [← Category.assoc, H, Category.assoc, hq]
  · rw [← mat_map_comp, hl, hm.2]
    unfold m g
    rw [mat_map_mul, moveN_next, mat_map_comp]

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

lemma lifts_at (a : yoneda.obj X ⟶ R) (x : X) :
    ∃ (A : CommRingCat.{u}) (i : Spec A ⟶ X), IsOpenImmersion i ∧
      ∃ (B : CommRingCat.{u}) (f : A ⟶ B), FFC f ∧ x ∈ Set.range (Spec.map f ≫ i) ∧
      ∃ (r : RVObj.{u} ⟶ B), v.app (op (Spec B)) (Spec.map r) = a.app (op (Spec B)) (Spec.map f ≫ i) ∧
        (Off (src (a.app (op X) (𝟙 X)) x) → FreeAt (Spec.preimage s_V ≫ r)) := by
  obtain ⟨A, i, hi, ⟨y, hy⟩, hF⟩ := good_neighborhood (src (a.app (op X) (𝟙 X))) x
  obtain ⟨B, f, hf, b, hb⟩ := v_live (a.app (op X) (𝟙 X)) i
  rw [← app_comp, Category.comp_id] at hb
  obtain ⟨z, hz⟩ := (surjective_iff _).mp ((FFC.iff f).mp hf).2 y
  obtain ⟨r, hr⟩ := Spec.map_surjective b
  rw [← hr] at hb
  refine ⟨A, i, hi, B, f, hf, ⟨z, by rw [Scheme.Hom.comp_apply, hz, hy]⟩, r, hb, ?_⟩
  intro h
  have e := congrArg src hb
  rw [v_src, src_app] at e
  rw [← atMap_spec, atMap, e]
  change FreeAt (atMap (src (a.app (op X) (𝟙 X))) (Spec.map f ≫ i))
  rw [atMap_change]
  exact (hF h).next f

set_option maxHeartbeats 700000 in
lemma shifts (r : RVObj.{u} ⟶ B) (s : Spec B ⟶ U.{u}) (hs : Spec.map r ≫ s_V = s) (x : U.{u})
    (hf : Off x → FreeAt (Spec.preimage s_V ≫ r)) :
    ∃ L : ℤ → (RVObj.{u} ⟶ B),
      (∀ n, v.app (op (Spec B)) (Spec.map (L n)) = v.app (op (Spec B)) (Spec.map r)) ∧
      ∀ (K : CommRingCat.{u}) [IsLocalRing K] (k : B ⟶ K) (q : Spec K ⟶ V.{u}),
        v.app (op (Spec K)) (Spec.map k ≫ Spec.map r) = v.app (op (Spec K)) q →
        s (Spec.map k (IsLocalRing.closedPoint K)) = x → ∃ n, Spec.map k ≫ Spec.map (L n) = q := by
  classical
  let N (n : ℤ) := if n = 0 ∨ FreeAt (Spec.preimage s_V ≫ r) then n else 0
  have hn (n : ℤ) : N n = 0 ∨ FreeAt (Spec.preimage s_V ≫ r) := by
    unfold N
    split
    · assumption
    · exact Or.inl rfl
  choose L e h using fun n => shift_exists r (N n) (hn n)
  refine ⟨L, e, ?_⟩
  intro K _ k q he hx
  obtain ⟨w, hw⟩ := Spec.map_surjective q
  rw [← hw, ← Spec.map_comp] at he
  obtain ⟨hp, ho⟩ := relation_v (r ≫ k) w he
  have ht := ho K (𝟙 K)
  rw [Category.comp_id, ← Category.assoc] at ht
  obtain ⟨n, h₁, h₂⟩ := ht
  have h₃ : n = 0 ∨ FreeAt (Spec.preimage s_V ≫ r) := by
    apply h₁.imp_right
    intro H
    apply hf
    rw [← hx]
    have E := off_of_field _ H (IsLocalRing.closedPoint K)
    have em : Spec.map ((Spec.preimage s_V ≫ r) ≫ k) = Spec.map k ≫ s := by
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hs]
    rw [em] at E
    exact E
  refine ⟨n, ?_⟩
  rw [← Spec.map_comp, ← hw]
  congr 1
  apply h n K k w hp
  rw [show N n = n from if_pos h₃]
  exact ⟨h₁, h₂⟩

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

lemma patches_at (a : yoneda.obj X ⟶ R) (x : X) :
    ∃ P : ℤ → Patch a,
    ∀ (T : Scheme.{u}) (p : T ⟶ X) (q : T ⟶ V.{u}), a.app (op T) p = v.app (op T) q →
    ∀ t : T, p t = x → ∃ (i : ℤ) (D : Scheme.{u}) (j : D ⟶ T) (k : D ⟶ (P i).W),
      t ∈ Set.range j ∧ k ≫ (P i).p = j ≫ p ∧ k ≫ (P i).q = j ≫ q := by
  obtain ⟨A, i, hi, B, f, hf, ⟨y, hy⟩, r, hr, hF⟩ := lifts_at a x
  let d := Spec.map f ≫ i
  let s := src (a.app (op X) (𝟙 X))
  have hs : Spec.map r ≫ s_V = d ≫ s := (congrArg src hr).trans (src_app _ _)
  obtain ⟨L, hL, H⟩ := shifts r _ hs (s x) hF
  choose P e ep eq using fun n => patch_of_lift a i f hf (L n) ((hL n).trans hr)
  refine ⟨P, ?_⟩
  intro T p q h t ht
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := d) t y (ht.trans hy.symm)
  let K := (pullback p d).residueField z
  let u := (pullback p d).fromSpecResidueField z
  let j := u ≫ pullback.fst p d
  let l := u ≫ pullback.snd p d
  have hj : j ≫ p = l ≫ d := by
    unfold j l
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hjt : j (IsLocalRing.closedPoint K) = t := by
    unfold j u
    erw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hz]
  obtain ⟨k, hk⟩ := Spec.map_surjective l
  have he : v.app (op (Spec K)) (Spec.map k ≫ Spec.map r) = v.app (op (Spec K)) (j ≫ q) := by
    rw [hk, app_comp v (Spec.map r), hr, ← app_comp, ← hj, app_comp a p, h, app_comp v q]
  have hx : (d ≫ s) (Spec.map k (IsLocalRing.closedPoint K)) = s x := by
    have hkd : Spec.map k ≫ d = j ≫ p := by rw [hk, hj]
    have H := congrArg (fun m : Spec K ⟶ X => m (IsLocalRing.closedPoint K)) hkd
    change d (Spec.map k (IsLocalRing.closedPoint K)) = p (j (IsLocalRing.closedPoint K)) at H
    rw [hjt, ht] at H
    exact congrArg s H
  obtain ⟨n, hn⟩ := H K k (j ≫ q) he hx
  refine ⟨n, Spec K, j, Spec.map k ≫ e n, ⟨_, hjt⟩, ?_, ?_⟩
  · rw [Category.assoc, ep, hk, hj]
  · rw [Category.assoc, eq, hn]

lemma v_rep (a : yoneda.obj X ⟶ R) :
    ∃ (W : Scheme.{u}) (p : W ⟶ X) (q : W ⟶ V.{u}),
      IsPullback (yoneda.map p) (yoneda.map q) a v := by
  choose P hP using patches_at a
  apply represented (fun i : X × ℤ => P i.1 i.2)
  intro T p q h t
  obtain ⟨n, hn⟩ := hP (p t) T p q h t rfl
  exact ⟨(p t, n), hn⟩

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

variable {a : yoneda.obj X ⟶ R} {p : P ⟶ X} {q : P ⟶ V.{u}}

lemma pb_comm (hp : IsPullback (yoneda.map p) (yoneda.map q) a v) :
    a.app (op P) p = v.app (op P) q := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hp.w (op P)) (𝟙 P)
  change a.app (op P) (𝟙 P ≫ p) = v.app (op P) (𝟙 P ≫ q) at e
  rwa [Category.id_comp, Category.id_comp] at e

lemma pb_base (hp : IsPullback (yoneda.map p) (yoneda.map q) a v) (d : Y ⟶ X) :
    IsPullback (yoneda.map (pullback.snd p d)) (yoneda.map (pullback.fst p d ≫ q))
      (yoneda.map d ≫ a) v := by
  rw [yoneda.map_comp]
  exact ((IsPullback.of_hasPullback p d).flip.map yoneda).paste_vert hp

lemma section_open (hp : IsPullback (yoneda.map p) (yoneda.map q) a v)
    (e : Y ⟶ P) (u : Y ⟶ X) [IsOpenImmersion u] (he : e ≫ p = u) :
    IsOpenImmersion e := by
  have hc : a.app (op Y) u = v.app (op Y) (e ≫ q) := by
    rw [← he, app_comp a p, app_comp v q, pb_comm hp]
  let S : Patch a := ⟨Y, u, e ≫ q, hc, fun _ _ _ h _ => (cancel_mono u).mp h,
    Y, 𝟙 Y, inferInstance, ⟨inferInstance, inferInstance⟩, by
      rw [Category.id_comp]
      exact ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨Z, j, k, hk, h₁, h₂, H⟩ := S.pull p q (pb_comm hp)
  have hj : j ≫ e = k := by
    apply Types.ext_of_isPullback (hp.app (op Z))
    · change (j ≫ e) ≫ p = k ≫ p
      rw [Category.assoc, he]
      exact h₁
    · change (j ≫ e) ≫ q = k ≫ q
      rw [Category.assoc]
      exact h₂
  obtain ⟨m, _, hm⟩ := H Y (𝟙 Y) e ((Category.id_comp u).trans he.symm) (Category.id_comp _)
  have : Mono e := mono_of_mono_fac he
  apply mono_open_near
  intro y
  exact ⟨Z, k, hk, ⟨m y, by rw [← Scheme.Hom.comp_apply, hm]⟩, j, hj⟩

lemma surj_chart (hp : IsPullback (yoneda.map p) (yoneda.map q) a v) : Surjective p := by
  constructor
  intro x
  obtain ⟨A, i, _, B, f, _, ⟨y, hy⟩, r, hr, _⟩ := lifts_at a x
  obtain ⟨e, he, _⟩ := Types.exists_of_isPullback (hp.app (op (Spec B))) (Spec.map f ≫ i)
    (Spec.map r) hr.symm
  change Spec B ⟶ P at e
  change e ≫ p = _ at he
  exact ⟨e y, by rw [← Scheme.Hom.comp_apply, he, hy]⟩

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

lemma etale_local {a : yoneda.obj X ⟶ R} {p : P ⟶ X} {q : P ⟶ V.{u}}
    (hp : IsPullback (yoneda.map p) (yoneda.map q) a v)
    (b : X ⟶ V.{u}) (hb : a.app (op X) (𝟙 X) = v.app (op X) b) (z : P) :
    ∃ (C : CommRingCat.{u}) (e : Spec C ⟶ P), IsOpenImmersion e ∧ z ∈ Set.range e ∧ Etale (e ≫ p) := by
  let s := b ≫ s_V
  obtain ⟨C, i, hi, hz, hF⟩ := good_neighborhood s (p z)
  obtain ⟨r, hr⟩ := Spec.map_surjective (i ≫ b)
  have hs : Spec.map r ≫ s_V = i ≫ s := by rw [hr, Category.assoc]
  have hf : Off (s (p z)) → FreeAt (Spec.preimage s_V ≫ r) := by
    rw [← atMap_spec, atMap, hs]
    exact hF
  obtain ⟨L, hL, H⟩ := shifts r _ hs (s (p z)) hf
  let K := P.residueField z
  let j := P.fromSpecResidueField z
  have hi' : Set.range (j ≫ p) ⊆ Set.range i := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hz
  let l := IsOpenImmersion.lift i (j ≫ p) hi'
  have hl : l ≫ i = j ≫ p := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨k, hk⟩ := Spec.map_surjective l
  have hb' (Y : Scheme.{u}) (d : Y ⟶ X) :
      v.app (op Y) (d ≫ b) = a.app (op Y) d := by
    rw [app_comp, ← hb, ← app_comp, Category.comp_id]
  have he : v.app (op (Spec K)) (Spec.map k ≫ Spec.map r) = v.app (op (Spec K)) (j ≫ q) := by
    rw [hk, hr, ← Category.assoc, hl, hb', app_comp a p, pb_comm hp, app_comp v q]
  have hx : (i ≫ s) (Spec.map k (IsLocalRing.closedPoint K)) = s (p z) := by
    have hki : Spec.map k ≫ i = j ≫ p := by rw [hk, hl]
    have H := congrArg (fun m : Spec K ⟶ X => m (IsLocalRing.closedPoint K)) hki
    change i (Spec.map k (IsLocalRing.closedPoint K)) = p (j (IsLocalRing.closedPoint K)) at H
    have hj : j (IsLocalRing.closedPoint K) = z := Scheme.fromSpecResidueField_apply _ _
    rw [hj] at H
    exact congrArg s H
  obtain ⟨n, hn⟩ := H K k (j ≫ q) he hx
  have hw : a.app (op (Spec C)) i = v.app (op (Spec C)) (Spec.map (L n)) := by
    rw [hL, hr, hb']
  obtain ⟨e, h₁, h₂⟩ := Types.exists_of_isPullback (hp.app (op (Spec C))) i (Spec.map (L n)) hw
  change Spec C ⟶ P at e
  change e ≫ p = i at h₁
  change e ≫ q = Spec.map (L n) at h₂
  have hke : Spec.map k ≫ e = j := by
    apply Types.ext_of_isPullback (hp.app (op (Spec K)))
    · change (Spec.map k ≫ e) ≫ p = j ≫ p
      rw [Category.assoc, h₁, hk, hl]
    · change (Spec.map k ≫ e) ≫ q = j ≫ q
      rw [Category.assoc, h₂, hn]
  refine ⟨C, e, section_open hp e i h₁, ⟨Spec.map k (IsLocalRing.closedPoint K), ?_⟩, ?_⟩
  · erw [← Scheme.Hom.comp_apply, hke, Scheme.fromSpecResidueField_apply]
  · rw [h₁]; infer_instance

end Spot
end
end OMA.S_mo_498817.Counterexample

namespace OMA.S_mo_498817.Counterexample
open CategoryTheory AlgebraicGeometry Opposite Matrix Limits
universe u
noncomputable section
variable {A B C D K : CommRingCat.{u}} {X Y Z T P : Scheme.{u}}

namespace Spot

lemma from_source_cover (D : MorphismProperty Scheme.{u}) {F} [HasRingHomProperty D F]
    (w : P ⟶ X) (𝒰 : P.OpenCover) (h : ∀ i, D (𝒰.f i ≫ w)) : D w :=
  IsZariskiLocalAtSource.of_openCover (P := D) 𝒰 h

lemma from_target_cover (D : MorphismProperty Scheme.{u}) {F} [HasRingHomProperty D F]
    (w : P ⟶ X) (𝒰 : X.OpenCover) (h : ∀ i, D (pullback.snd w (𝒰.f i))) : D w :=
  IsZariskiLocalAtTarget.of_openCover (P := D) 𝒰 h

lemma etale_split {a : yoneda.obj X ⟶ R} {p : P ⟶ X} {q : P ⟶ V.{u}}
    (hp : IsPullback (yoneda.map p) (yoneda.map q) a v)
    (b : X ⟶ V.{u}) (hb : a.app (op X) (𝟙 X) = v.app (op X) b) : Etale p := by
  choose C e he hz het using etale_local hp b hb
  let 𝒰 : P.OpenCover := Scheme.Cover.mkOfCovers P (fun z => Spec (C z)) e
    (fun z => ⟨z, hz z⟩) he
  exact from_source_cover @Etale p 𝒰 (fun z => het z)

lemma etale_affine {a : yoneda.obj (Spec A) ⟶ R} {p : P ⟶ Spec A} {q : P ⟶ V.{u}}
    (hp : IsPullback (yoneda.map p) (yoneda.map q) a v) : Etale p := by
  obtain ⟨B, f, hf, b, hb⟩ := v_live (a.app (op (Spec A)) (𝟙 _)) (𝟙 _)
  obtain ⟨⟨h₁, _⟩, h₂⟩ := (FFC.iff f).mp hf
  apply MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := Spec.map f)
  · exact ⟨⟨h₂, h₁⟩, inferInstance⟩
  apply etale_split (pb_base hp (Spec.map f)) b
  change a.app (op (Spec B)) (𝟙 _ ≫ Spec.map f) = _
  rw [Category.id_comp]
  rw [← app_comp, Category.comp_id, Category.comp_id] at hb
  exact hb.symm

lemma presents_v : Presents v.{u} := by
  intro X a
  obtain ⟨P, p, q, hp⟩ := v_rep a
  refine ⟨P, p, q, hp, ?_, surj_chart hp⟩
  exact from_target_cover @Etale p X.affineCover (fun i =>
    etale_affine (pb_base hp (X.affineCover.f i)))

end Spot
end
end OMA.S_mo_498817.Counterexample

theorem OMA.solution : type_of% @OMA.S_mo_498817.main := by
  exact Counterexample.Spot.solution_of_atlas Counterexample.Spot.presents_v
