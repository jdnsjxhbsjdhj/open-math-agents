import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Theorem 10.2 (a) of Bender and Glauberman: a maximal subgroup `M` of a minimal simple group of odd
order has a normal Hall subgroup for the primes at which `M` has rank at least three.

Let `N` be the largest normal subgroup of `M` whose primes are in this set. The Fitting subgroup `F` of
`M / N` has rank at most two, so `M / N` has its commutator subgroup in `F` (`Fit57.five7`, Theorem 4.18
and Section 5). A Sylow subgroup `P` of `M` for a prime of the set has its normalizer in `M` (uniqueness
theorem), so `P` is in the commutator subgroup of `M` (Theorem 10.2 (c), `focal`). Then the image of `P`
is in `F`, in a normal `r`-subgroup of `M / N`, which is trivial. So `P ≤ N` (`hall`).

Credit: @bigdegenenergy
-/

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

namespace Unq

section
open Matrix
open scoped commutatorElement
namespace Fit57

theorem par {F : Type*} [Field F] (R X : Matrix (Fin 2) (Fin 2) F)
    (hns : ¬ (R 0 1 = 0 ∧ R 1 0 = 0 ∧ R 0 0 = R 1 1)) (h : X * R = R * X) :
    ∃ l m : F, X = l • R + m • 1 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  by_cases hb : R 0 1 = 0
  · by_cases hc : R 1 0 = 0
    · have hw : R 0 0 - R 1 1 ≠ 0 := fun e => hns ⟨hb, hc, sub_eq_zero.1 e⟩
      have f0 : X 0 1 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hw
        rw [hb] at h01; linear_combination -h01
      have g0 : X 1 0 = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hw
        rw [hc] at h10; linear_combination h10
      refine ⟨(X 0 0 - X 1 1) / (R 0 0 - R 1 1),
        X 0 0 - (X 0 0 - X 1 1) / (R 0 0 - R 1 1) * R 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, f0, g0]
      field_simp
      ring
    · refine ⟨X 1 0 / R 1 0, X 0 0 - X 1 0 / R 1 0 * R 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc]
      · rw [hb] at h00 ⊢
        have : X 0 1 * R 1 0 = 0 := by linear_combination h00
        simpa [hc] using this
      · field_simp
        linear_combination h10
  · refine ⟨X 0 1 / R 0 1, X 0 0 - X 0 1 / R 0 1 * R 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb]
    · field_simp
      linear_combination -h00
    · field_simp
      linear_combination -h01

theorem line {F : Type*} [Field F] (E : Matrix (Fin 2) (Fin 2) F) (hE : E ≠ 0) (v y : Fin 2 → F)
    (hv0 : v ≠ 0) (hv : E *ᵥ v = 0) (hy : E *ᵥ y = 0) : ∃ c : F, y = c • v := by
  have key : v 0 * y 1 = v 1 * y 0 := by
    by_contra hne
    apply hE
    have hne' : v 0 * y 1 - v 1 * y 0 ≠ 0 := sub_ne_zero.2 hne
    ext i j
    have h1 := congrFun hv i
    have h2 := congrFun hy i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h1 h2
    fin_cases j
    · refine (mul_eq_zero.1 ?_).resolve_right hne'
      simp only [Fin.zero_eta]
      linear_combination y 1 * h1 - v 1 * h2
    · refine (mul_eq_zero.1 ?_).resolve_right hne'
      simp only [Fin.mk_one]
      linear_combination v 0 * h2 - y 0 * h1
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv0 (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨y 1 / v 1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul] at key
      exact (mul_eq_zero.1 key.symm).resolve_left h1
    · simp [h1]
  · refine ⟨y 0 / v 0, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination key

/-- In a solvable group of odd order of invertible matrices of size two, commutators have
trace two. -/
theorem trace_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {H : Type*} [Group H] [Finite H]
    [Group.IsSolvable H] (hodd : Odd (Nat.card H)) (ρ : H →* Matrix (Fin 2) (Fin 2) F)
    (hinj : Function.Injective ρ) : ∀ x ∈ commutator H, (ρ x).trace = 2 := by
  classical
  have hdet : ∀ x ∈ commutator H, (ρ x).det = 1 := by
    intro x hx
    have := Abelianization.commutator_subset_ker ((Matrix.detMonoidHom.comp ρ).toHomUnits) hx
    exact congrArg Units.val (MonoidHom.mem_ker.1 this)
  have hroot : ∀ h : H, h ^ 2 = 1 → h = 1 := by
    intro h hh
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hodd.coprime_two_left
      (orderOf_dvd_of_pow_eq_one hh) (orderOf_dvd_natCard h))
  have hsq : ∀ h n : H, (h ^ 2) * n = n * h ^ 2 → h * n = n * h := by
    intro h n hc
    obtain ⟨m, hm⟩ := hodd
    have h4 : (h ^ 2) ^ (m + 1) = h := by
      rw [← pow_mul, show 2 * (m + 1) = Nat.card H + 1 by omega, pow_succ, pow_card_eq_one',
        one_mul]
    have h5 : Commute ((h ^ 2) ^ (m + 1)) n := Commute.pow_left hc _
    rw [h4] at h5
    exact h5
  by_cases hab : commutator H = ⊥
  · intro x hx
    rw [hab, Subgroup.mem_bot] at hx
    rw [hx, map_one, Matrix.trace_one]; simp
  -- a nontrivial commutative normal subgroup in the commutator subgroup
  obtain ⟨N, hNn, hNle, hNb, hNc⟩ : ∃ N : Subgroup H, N.Normal ∧ N ≤ commutator H ∧ N ≠ ⊥ ∧
      ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
    have hs : ∃ n, derivedSeries H n = ⊥ := (inferInstance : Group.IsSolvable H).solvable
    let k := Nat.find hs
    have hk : derivedSeries H k = ⊥ := Nat.find_spec hs
    have hk1 : 2 ≤ k := by
      by_contra hlt
      apply hab
      have h1 : derivedSeries H 1 ≤ derivedSeries H k := derivedSeries_antitone H (by omega)
      rw [hk, derivedSeries_one] at h1
      exact le_bot_iff.1 h1
    refine ⟨derivedSeries H (k - 1), derivedSeries_normal H _, ?_, ?_, ?_⟩
    · rw [← derivedSeries_one]; exact derivedSeries_antitone H (by omega)
    · exact Nat.find_min hs (by omega)
    · intro a ha b hb
      have h1 : ⁅a, b⁆ ∈ derivedSeries H k := by
        rw [show k = (k - 1) + 1 by omega, derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha hb
      rw [hk, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.1 h1
  have hcom : ∀ a ∈ N, ∀ b ∈ N, ρ a * ρ b = ρ b * ρ a := fun a ha b hb => by
    rw [← map_mul, hNc a ha b hb, map_mul]
  have hm1 : ∀ x, (ρ x).trace = ρ x 0 0 + ρ x 1 1 := fun x => Matrix.trace_fin_two _
  by_cases hA : ∃ n ∈ N, (ρ n).trace ≠ 2
  · exfalso
    obtain ⟨n, hn, hs⟩ := hA
    have hd := hdet n (hNle hn)
    have hs2 : (ρ n).trace ≠ -2 := by
      intro hs2
      have h0 : (ρ n + 1).det = 0 := by
        rw [hm1] at hs2
        rw [Matrix.det_fin_two] at hd ⊢
        simp
        linear_combination hd + hs2
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have h1 : ρ n *ᵥ v = -v := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
        exact eq_neg_of_add_eq_zero_left hv
      have hk : ∀ k : ℕ, ρ (n ^ k) *ᵥ v = (-1 : F) ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, pow_succ]
          simp
      have h3 := hk (Nat.card H)
      rw [pow_card_eq_one', map_one, Matrix.one_mulVec, hodd.neg_one_pow] at h3
      apply hv0
      ext i
      have h4 := congrFun h3 i
      simp only [Pi.smul_apply, smul_eq_mul] at h4
      refine (mul_eq_zero.1 ?_).resolve_left h2
      linear_combination h4
    have hk : (ρ n).trace ^ 2 - 4 ≠ 0 := by
      intro h
      have : ((ρ n).trace - 2) * ((ρ n).trace + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact hs (sub_eq_zero.1 h)
      · exact hs2 (eq_neg_of_add_eq_zero_left h)
    have hns : ¬ (ρ n 0 1 = 0 ∧ ρ n 1 0 = 0 ∧ ρ n 0 0 = ρ n 1 1) := by
      rintro ⟨hb, hc, he⟩
      apply hk
      rw [Matrix.det_fin_two, hb, he] at hd
      rw [hm1, he]
      linear_combination 4 * hd
    have hcent : ∀ h : H, h * n = n * h := by
      intro h
      have hmN : h * n * h⁻¹ ∈ N := hNn.conj_mem n hn h
      obtain ⟨l, m, hlm⟩ := par (ρ n) (ρ (h * n * h⁻¹)) hns (hcom _ hmN _ hn)
      have ht : (ρ (h * n * h⁻¹)).trace = (ρ n).trace := by
        rw [map_mul, Matrix.trace_mul_comm, ← map_mul]
        congr 2; group
      have hd' := hdet _ (hNle hmN)
      rw [hlm, hm1] at ht
      rw [hlm] at hd'
      rw [hm1] at hk
      rw [Matrix.det_fin_two] at hd hd'
      simp [Matrix.trace_fin_two] at ht hd'
      have hl : (l - 1) * (l + 1) = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hk
        generalize ρ n 0 0 = a at *
        generalize ρ n 1 1 = d at *
        generalize ρ n 0 1 = b at *
        generalize ρ n 1 0 = c at *
        linear_combination (-4 : F) * hd' + 4 * l ^ 2 * hd + (2 * m + l * (a + d) + (a + d)) * ht
      rcases mul_eq_zero.1 hl with h1 | h1
      · have hl1 : l = 1 := sub_eq_zero.1 h1
        rw [hl1] at ht
        have hm : m = 0 := by
          refine (mul_eq_zero.1 ?_).resolve_left h2
          linear_combination ht
        rw [hl1, hm] at hlm
        have h3 := hinj (hlm.trans (by simp : (1 : F) • ρ n + (0 : F) • (1 : Matrix (Fin 2) (Fin 2) F) = ρ n))
        exact mul_inv_eq_iff_eq_mul.1 h3
      · have hl1 : l = -1 := eq_neg_of_add_eq_zero_left h1
        rw [hl1] at ht
        have hm : m = ρ n 0 0 + ρ n 1 1 := by
          have : 2 * (m - (ρ n 0 0 + ρ n 1 1)) = 0 := by linear_combination ht
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
        have h3 : ρ (h * n * h⁻¹ * n) = ρ 1 := by
          rw [map_mul, hlm, hl1, hm, map_one]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          · linear_combination hd
          · ring
          · ring
          · linear_combination hd
        have h4 : h * n * h⁻¹ = n⁻¹ := eq_inv_of_mul_eq_one_left (hinj h3)
        apply hsq
        have h5 : h ^ 2 * n * (h ^ 2)⁻¹ = n := by
          calc h ^ 2 * n * (h ^ 2)⁻¹ = h * (h * n * h⁻¹) * h⁻¹ := by
                simp only [pow_two, _root_.mul_inv_rev, mul_assoc]
            _ = h * n⁻¹ * h⁻¹ := by rw [h4]
            _ = (h * n * h⁻¹)⁻¹ := by simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
            _ = n := by rw [h4, inv_inv]
        exact mul_inv_eq_iff_eq_mul.1 h5
    apply hab
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    apply hinj
    obtain ⟨l, m, e1⟩ := par (ρ n) (ρ a) hns (by rw [← map_mul, hcent, map_mul])
    obtain ⟨l', m', e2⟩ := par (ρ n) (ρ b) hns (by rw [← map_mul, hcent, map_mul])
    rw [map_mul, map_mul, e1, e2]
    simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul, mul_comm]
    abel
  · push Not at hA
    obtain ⟨⟨n, hn⟩, hn1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hNb
    have hn1 : n ≠ 1 := fun e => hn1' (Subtype.ext e)
    have hR1 : ρ n ≠ 1 := fun e => hn1 (hinj (e.trans (map_one ρ).symm))
    have ht := hA n hn
    have hd := hdet n (hNle hn)
    have hns : ¬ (ρ n 0 1 = 0 ∧ ρ n 1 0 = 0 ∧ ρ n 0 0 = ρ n 1 1) := by
      rintro ⟨hb, hc, he⟩
      rw [hm1, he] at ht
      have h1 : ρ n 1 1 = 1 := by
        have : 2 * (ρ n 1 1 - 1) = 0 := by linear_combination ht
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
      apply hR1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, he, h1]
    have hE0 : ρ n - 1 ≠ 0 := fun h => hR1 (sub_eq_zero.1 h)
    have hEd : (ρ n - 1).det = 0 := by
      rw [hm1] at ht
      rw [Matrix.det_fin_two] at hd ⊢
      simp
      linear_combination hd - ht
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hEd
    have hnv : ρ n *ᵥ v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hv
      exact sub_eq_zero.1 hv
    have hfix : ∀ m ∈ N, ρ m *ᵥ v = v := by
      intro m hm
      obtain ⟨l, k, hlk⟩ := par (ρ n) (ρ m) hns (hcom _ hm _ hn)
      have h1 := hA m hm
      rw [hlk, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ht, Matrix.trace_one] at h1
      simp at h1
      have h3 : l + k = 1 := by
        have : 2 * (l + k - 1) = 0 := by linear_combination h1
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
      rw [hlk, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hnv, Matrix.one_mulVec,
        ← add_smul, h3, one_smul]
    have hline : ∀ h : H, ∃ c : F, ρ h *ᵥ v = c • v := by
      intro h
      refine line (ρ n - 1) hE0 v _ hv0 hv ?_
      have hm : h⁻¹ * n * h ∈ N := by simpa using hNn.conj_mem n hn h⁻¹
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, Matrix.mulVec_mulVec, ← map_mul,
        show n * h = h * (h⁻¹ * n * h) by group, map_mul, ← Matrix.mulVec_mulVec, hfix _ hm]
    choose χ hχ using hline
    have hcan : ∀ a b : F, a • v = b • v → a = b := fun a b h => smul_left_injective F hv0 h
    let X : H →* F :=
      { toFun := χ
        map_one' := hcan _ _ (by rw [← hχ, map_one, Matrix.one_mulVec, one_smul])
        map_mul' := fun a b => hcan _ _ (by
          rw [← hχ, map_mul, ← Matrix.mulVec_mulVec, hχ, Matrix.mulVec_smul, hχ, smul_smul,
            mul_comm]) }
    intro x hx
    have h1 : χ x = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker X.toHomUnits hx))
    have h3 : (ρ x - 1).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hχ, h1, one_smul, sub_self]
    have h4 := hdet x hx
    rw [hm1]
    rw [Matrix.det_fin_two] at h3 h4
    simp at h3
    linear_combination h4 - h3

theorem unip {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {H : Type*} [Group H] [Finite H]
    [Group.IsSolvable H] (hodd : Odd (Nat.card H)) (ρ : H →* Matrix (Fin 2) (Fin 2) F)
    (hinj : Function.Injective ρ) : ∀ x ∈ commutator H, (ρ x - 1) * (ρ x - 1) = 0 := by
  intro x hx
  have h1 := trace_two h2 hodd ρ hinj x hx
  have h3 : (ρ x).det = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.1
      (Abelianization.commutator_subset_ker ((Matrix.detMonoidHom.comp ρ).toHomUnits) hx))
  rw [Matrix.trace_fin_two] at h1
  rw [Matrix.det_fin_two] at h3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ρ x 0 0 * h1 - h3
  · linear_combination ρ x 0 1 * h1
  · linear_combination ρ x 1 0 * h1
  · linear_combination ρ x 1 1 * h1 - h3

theorem cyc {V : Type*} [Group V] (h : IsCyclic V) (f g : MulAut V) : f * g = g * f := by
  obtain ⟨v, hv⟩ := h.exists_generator
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hv (f v))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hv (g v))
  ext w
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hv w)
  simp only [MulAut.mul_apply, map_zpow, ← hm, ← hn, ← _root_.zpow_mul]
  congr 1; ring

/-- A solvable group of odd order that acts on an elementary abelian group of order at most
`p ^ 2`: the elements of the commutator subgroup act as unipotent maps. -/
theorem plane {V : Type*} [Group V] [Finite V] {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≤ 2)
    (hV : Nat.card V = p ^ k) (hcomm : ∀ a b : V, a * b = b * a) (hexp : ∀ a : V, a ^ p = 1)
    {A : Type*} [Group A] [Finite A] [Group.IsSolvable A] (hodd : Odd (Nat.card A))
    (θ : A →* MulAut V) : ∀ x ∈ commutator A, ∀ d, θ x (d⁻¹ * θ x d) = d⁻¹ * θ x d := by
  intro x hx d
  have : Fact p.Prime := ⟨hp⟩
  by_cases hk1 : k ≤ 1
  · have hc : IsCyclic V := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with h | h
      · rw [h, pow_zero] at hV
        have := (Nat.card_eq_one_iff_unique.1 hV).1
        exact isCyclic_of_subsingleton
      · rw [h, pow_one] at hV
        exact isCyclic_of_prime_card hV
    have h1 : commutator A ≤ θ.ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact cyc hc _ _
    have h2 : θ x = 1 := h1 hx
    rw [h2]; rfl
  have hk2 : k = 2 := by omega
  subst hk2
  let _ : CommGroup V := { ‹Group V› with mul_comm := hcomm }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (n := p) fun a => hexp a.toMul
  have hfr : Module.finrank (ZMod p) (Additive V) = 2 := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive V)
    rw [Nat.card_zmod, show Nat.card (Additive V) = p ^ 2 from hV] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  let b := Module.finBasisOfFinrankEq (ZMod p) (Additive V) hfr
  let f : MulAut V →* Module.End (ZMod p) (Additive V) :=
    { toFun := fun φ => AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive φ.toMonoidHom)
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hf : ∀ (φ : MulAut V) (v : V), f φ (Additive.ofMul v) = Additive.ofMul (φ v) :=
    fun _ _ => rfl
  let g := LinearMap.toMatrixAlgEquiv b
  let ρ : θ.range →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    (g : Module.End (ZMod p) (Additive V) →* Matrix (Fin 2) (Fin 2) (ZMod p)).comp
      (f.comp θ.range.subtype)
  have hρ : ∀ y : θ.range, ρ y = g (f y) := fun _ => rfl
  have hinj : Function.Injective ρ := by
    intro y z hyz
    rw [hρ, hρ] at hyz
    have h1 := g.injective hyz
    apply Subtype.ext
    ext v
    have h2 := congrArg (fun T : Module.End (ZMod p) (Additive V) => T (Additive.ofMul v)) h1
    exact h2
  have hs : Group.IsSolvable θ.range := Group.isSolvable_of_surjective θ.rangeRestrict_surjective
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h1)
  have hx' : θ.rangeRestrict x ∈ commutator θ.range := by
    have h1 : (commutator A).map θ.rangeRestrict ≤ commutator θ.range := by
      rw [commutator_def, Subgroup.map_commutator, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    exact h1 ⟨x, hx, rfl⟩
  have h3 := unip h2 (hodd.of_dvd_nat (Subgroup.card_range_dvd θ)) ρ hinj _ hx'
  have h4 : (f (θ x) - 1) * (f (θ x) - 1) = 0 := by
    apply g.injective
    rw [map_mul, map_sub, map_one, map_zero]
    exact h3
  have h5 := congrArg (fun T : Module.End (ZMod p) (Additive V) => T (Additive.ofMul d)) h4
  have h6 : θ x (θ x d / d) / (θ x d / d) = 1 := h5
  have h7 : d⁻¹ * θ x d = θ x d / d := by rw [div_eq_mul_inv, mul_comm]
  rw [h7]
  exact div_eq_one.1 h6
end Fit57
end

section
namespace Fit57
/-- If an automorphism `φ` with `φ ^ r = 1`, `r ≠ p`, moves an element `x` of a `p`-group by a
fixed element, then it fixes `x`. -/
theorem fix_of_step {D : Type*} [Group D] {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p)
    (hD : IsPGroup p D) (φ : MulAut D) (hφ : φ ^ r = 1) {x : D}
    (h : φ (x⁻¹ * φ x) = x⁻¹ * φ x) : φ x = x := by
  have hk : ∀ k : ℕ, (φ ^ k) x = x * (x⁻¹ * φ x) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, h, pow_succ', ← mul_assoc,
        mul_inv_cancel_left]
  have h1 := hk r
  rw [hφ, MulAut.one_apply] at h1
  have h2 : (x⁻¹ * φ x) ^ r = 1 := (mul_eq_left.mp h1.symm)
  obtain ⟨j, hj⟩ := hD (x⁻¹ * φ x)
  have hc : Nat.Coprime r (p ^ j) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  have h3 : x⁻¹ * φ x = 1 := by
    have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hj)
    rw [hc.gcd_eq_one] at h4
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
  exact (inv_mul_eq_one.mp h3).symm

/-- Powers of a product in class two. -/
theorem class_two_pow {D : Type*} [Group D] {a b z : D} (hz : ∀ g, z * g = g * z)
    (h : b * a = a * b * z) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n * z ^ (n * (n - 1) / 2) := by
  have hz' : ∀ (k : ℕ) (g : D), z ^ k * g = g * z ^ k := fun k g =>
    (Commute.pow_left (show Commute z g from hz g) k)
  have h1 : ∀ n : ℕ, b ^ n * a = a * b ^ n * z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc b ^ (n + 1) * a = b ^ n * (b * a) := by rw [pow_succ, mul_assoc]
        _ = (b ^ n * a) * b * z := by rw [h]; simp only [mul_assoc]
        _ = a * b ^ n * (z ^ n * b) * z := by rw [ih]; simp only [mul_assoc]
        _ = a * b ^ (n + 1) * z ^ (n + 1) := by rw [hz']; simp only [pow_succ, mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
      rw [← Finset.sum_range_id_mul_two, ← Finset.sum_range_id_mul_two,
        Nat.mul_div_cancel _ two_pos, Nat.mul_div_cancel _ two_pos, Finset.sum_range_succ, add_comm]
    calc (a * b) ^ (n + 1) = a ^ n * b ^ n * (z ^ (n * (n - 1) / 2) * (a * b)) := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = a ^ n * (b ^ n * a) * b * z ^ (n * (n - 1) / 2) := by rw [hz']; simp only [mul_assoc]
      _ = a ^ n * a * b ^ n * (z ^ n * b) * z ^ (n * (n - 1) / 2) := by
          rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [hz', ht, pow_add z, pow_succ a, pow_succ b]; simp only [mul_assoc]

/-- Elementary abelian subgroups have order at most `p ^ 2` if none has order `p ^ 3`. -/
theorem ea_card {D : Type*} [Group D] [Finite D] {p : ℕ} (hp : p.Prime)
    (hE : ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
      Nat.card E ≠ p ^ 3) (E : Subgroup D) (h1 : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (h2 : ∀ a ∈ E, a ^ p = 1) : ∃ k ≤ 2, Nat.card E = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p E := fun a => ⟨1, by
    rw [pow_one]; exact Subtype.ext (h2 a a.2)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  refine ⟨k, ?_, hk⟩
  by_contra hlt
  obtain ⟨F, hF⟩ := Sylow.exists_subgroup_card_pow_prime (G := E) p (n := 3)
    (hk ▸ pow_dvd_pow p (by omega))
  refine hE (F.map E.subtype) ?_ ?_ ?_
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    exact h1 _ a.2 _ b.2
  · rintro _ ⟨a, -, rfl⟩
    exact h2 _ a.2
  · rw [Subgroup.card_map_of_injective E.subtype_injective, hF]

/-- A nontrivial finite `p`-group has a proper subgroup that contains all `p`-th powers and all
commutators. -/
theorem exists_max {D : Type*} [Group D] [Finite D] [Nontrivial D] {p : ℕ} (hp : p.Prime)
    (hD : IsPGroup p D) : ∃ M : Subgroup D, M ≠ ⊤ ∧ (∀ x : D, x ^ p ∈ M) ∧
      ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hD
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := D)
    rw [hk, pow_zero] at this
    omega
  obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := D) p (n := k - 1)
    (hk ▸ pow_dvd_pow p (by omega))
  have hi : M.index = p := by
    have h1 := M.index_mul_card
    rw [hM, hk] at h1
    have h2 : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h1
  have hn : M.Normal := by
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [hi, hk, hp.pow_minFac hk0]
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Subgroup.index_top] at hi
    exact hp.one_lt.ne hi
  · intro x
    have := M.pow_index_mem x
    rwa [hi] at this
  · intro a b
    have hc : Nat.card (D ⧸ M) = p := hi
    have := isCyclic_of_prime_card hc
    rw [← QuotientGroup.eq_one_iff]
    have h1 := (IsCyclic.isMulCommutative (α := D ⧸ M)).is_comm.comm (a : D ⧸ M) (b : D ⧸ M)
    change (a : D ⧸ M) * b * (a : D ⧸ M)⁻¹ * (b : D ⧸ M)⁻¹ = 1
    rw [h1]
    group


/-- Restriction of an action to an invariant subgroup. -/
theorem exists_res {A D : Type*} [Group A] [Group D] (θ : A →* MulAut D) (K : Subgroup D)
    (h : ∀ a, ∀ y ∈ K, θ a y ∈ K) : ∃ r : A →* MulAut K, ∀ a (x : K), ((r a x : K) : D) = θ a x :=
  ⟨MonoidHom.mk' (fun a =>
    { toFun := fun y => ⟨θ a y, h a y y.2⟩
      invFun := fun y => ⟨θ a⁻¹ y, h a⁻¹ y y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp) })
    fun a b => MulEquiv.ext fun y => Subtype.ext (by
      change θ (a * b) y = θ a (θ b y)
      rw [map_mul]; rfl), fun _ _ => rfl⟩

/-- A solvable group `A` of odd order acts on a `p`-group `D`, `p` odd, without elementary abelian
subgroups of order `p ^ 3`. An element of the commutator subgroup of `A` that acts with order
dividing a prime `r ≠ p` acts trivially. -/
theorem act_prime {A : Type*} [Group A] [Finite A] [Group.IsSolvable A] (hodd : Odd (Nat.card A))
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hrp : r ≠ p) :
    ∀ n : ℕ, ∀ (D : Type) [Group D] [Finite D], Nat.card D = n → IsPGroup p D →
      (∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) → ∀ θ : A →* MulAut D, ∀ g ∈ commutator A, (θ g) ^ r = 1 →
        θ g = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro D _ _ hn hD hE θ g hg hφ
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have hnt : Nontrivial D := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hne (MulEquiv.ext fun x => Subsingleton.elim _ _)
  have hstep : ∀ x, θ g (x⁻¹ * θ g x) = x⁻¹ * θ g x → θ g x = x := fun x h =>
    fix_of_step hp hr hrp hD (θ g) hφ h
  -- proper invariant subgroups are fixed
  have hfix : ∀ K : Subgroup D, K ≠ ⊤ → (∀ a, ∀ x ∈ K, θ a x ∈ K) → ∀ x ∈ K, θ g x = x := by
    intro K hK hinv
    have hlt : Nat.card K < n := by
      rw [← hn]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group K) fun h =>
        hK (Subgroup.eq_top_of_card_eq K h)
    obtain ⟨ρ, hρ⟩ := exists_res θ K hinv
    have hpw : ∀ (k : ℕ) (x : K), (((ρ g ^ k) x : K) : D) = (θ g ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ihk =>
        intro x
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ← ihk]; exact hρ _ _
    have h1 := ih _ hlt K rfl (hD.to_subgroup K) (by
      intro E h1 h2 h3
      refine hE (E.map K.subtype) ?_ ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact congrArg Subtype.val (h1 a ha b hb)
      · rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (h2 a ha)
      · rw [Subgroup.card_map_of_injective K.subtype_injective, h3]) ρ g hg (by
      ext x
      rw [hpw, hφ]; rfl)
    intro x hx
    exact (hρ g ⟨x, hx⟩).symm.trans (congrArg (fun f : MulAut K => ((f ⟨x, hx⟩ : K) : D)) h1)
  have hfix' : ∀ K : Subgroup D, K ≠ ⊤ → (∀ a, ∀ x ∈ K, θ a x ∈ K) → ∀ a, ∀ x ∈ K,
      θ (a * g * a⁻¹) x = x := by
    intro K hK hinv a x hx
    have h1 := hfix K hK hinv _ (hinv a⁻¹ x hx)
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, h1, ← MulAut.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, MulAut.one_apply]
  -- the elements `x⁻¹ * φ x`, for the conjugates `φ` of `θ g`, generate
  have hgen : Subgroup.closure (Set.range fun q : A × D => q.2⁻¹ * θ (q.1 * g * q.1⁻¹) q.2) = ⊤ := by
    by_contra hL
    refine hne (MulEquiv.ext fun x => hstep x ?_)
    refine hfix _ hL ?_ _ (Subgroup.subset_closure ⟨(1, x), by simp⟩)
    intro a y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨b, x⟩, rfl⟩ := hy
      refine Subgroup.subset_closure ⟨(a * b, θ a x), ?_⟩
      change (θ a x)⁻¹ * θ (a * b * g * (a * b)⁻¹) (θ a x) = θ a (x⁻¹ * θ (b * g * b⁻¹) x)
      rw [map_mul (θ a), map_inv, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul]
      congr 3; group
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  -- proper normal invariant subgroups are central
  have hcen : ∀ K : Subgroup D, K ≠ ⊤ → (∀ a, ∀ x ∈ K, θ a x ∈ K) →
      (∀ x ∈ K, ∀ g, g * x * g⁻¹ ∈ K) → ∀ x ∈ K, ∀ g, g * x = x * g := by
    intro K hK hinv hnor x hx
    have h1 : Subgroup.closure (Set.range fun q : A × D => q.2⁻¹ * θ (q.1 * g * q.1⁻¹) q.2) ≤
        Subgroup.centralizer {x} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨⟨a, d⟩, rfl⟩
      have h2 := hfix' K hK hinv a _ (hnor x hx d)
      rw [map_mul (θ _), map_mul (θ _), map_inv (θ _), hfix' K hK hinv a x hx] at h2
      refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
      change d⁻¹ * θ (a * g * a⁻¹) d * x = x * (d⁻¹ * θ (a * g * a⁻¹) d)
      generalize θ (a * g * a⁻¹) d = e at h2 ⊢
      have h3 : e * x = d * x * d⁻¹ * e := by rw [← h2]; group
      rw [mul_assoc, h3]; group
    intro g
    exact Subgroup.mem_centralizer_singleton_iff.mp (h1 (hgen ▸ Subgroup.mem_top g))
  -- the subgroup generated by powers and commutators
  let S : Set D := (Set.range fun x : D => x ^ p) ∪
    Set.range fun q : D × D => q.1 * q.2 * q.1⁻¹ * q.2⁻¹
  let N : Subgroup D := Subgroup.closure S
  have hNt : N ≠ ⊤ := by
    obtain ⟨M, hM, h1, h2⟩ := exists_max hp hD
    intro h
    apply hM
    rw [eq_top_iff, ← h, Subgroup.closure_le]
    rintro _ (⟨x, rfl⟩ | ⟨q, rfl⟩)
    · exact h1 x
    · exact h2 _ _
  have hNmap : ∀ f : D →* D, ∀ x ∈ N, f x ∈ N := by
    intro f y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      apply Subgroup.subset_closure
      rcases hy with ⟨x, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨f x, by simp⟩
      · exact Or.inr ⟨(f q.1, f q.2), by simp⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  have hNi : ∀ a, ∀ x ∈ N, θ a x ∈ N := fun a => hNmap (θ a).toMonoidHom
  have hNn : ∀ x ∈ N, ∀ g, g * x * g⁻¹ ∈ N := fun x hx g =>
    hNmap (MulAut.conj g).toMonoidHom x hx
  have hNc := hcen N hNt hNi hNn
  have hpow : ∀ x : D, x ^ p ∈ N := fun x => Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have hcom : ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ N := fun a b =>
    Subgroup.subset_closure (Or.inr ⟨(a, b), rfl⟩)
  have hdiv : p ∣ p * (p - 1) / 2 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    refine ⟨m, ?_⟩
    have : p - 1 = m * 2 := by omega
    rw [this, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
  -- `p`-th power is multiplicative
  have hmul : ∀ a b : D, (a * b) ^ p = a ^ p * b ^ p := by
    intro a b
    let z := b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹
    have hzN : z ∈ N := hcom b⁻¹ a⁻¹
    have hz : ∀ g, z * g = g * z := fun g => (hNc z hzN g).symm
    have h1 : b * a = a * b * z := by simp only [z]; group
    have hzp : z ^ p = 1 := by
      have h2 := class_two_pow (a := a) (b := b) hz h1
      have h3 : ∀ n : ℕ, b * a ^ n = a ^ n * b * z ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have h5 : z ^ n * a = a * z ^ n := Commute.pow_left (show Commute z a from hz a) n
          calc b * a ^ (n + 1) = (b * a ^ n) * a := by rw [pow_succ, mul_assoc]
            _ = a ^ n * b * (z ^ n * a) := by rw [ihn]; simp only [mul_assoc]
            _ = a ^ n * (b * a) * z ^ n := by rw [h5]; simp only [mul_assoc]
            _ = a ^ n * a * b * (z * z ^ n) := by rw [h1]; simp only [mul_assoc]
            _ = _ := by rw [← pow_succ', ← pow_succ]
      have h4 := h3 p
      rw [hNc _ (hpow a) b] at h4
      exact (mul_eq_left.mp h4.symm)
    rw [class_two_pow hz h1 p]
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, pow_mul, hzp, one_pow, mul_one]
  have hexp : ∀ x : D, x ^ p = 1 := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range fun q : A × D => q.2⁻¹ * θ (q.1 * g * q.1⁻¹) q.2) :=
      hgen ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨a, x⟩, rfl⟩ := hy
      change (x⁻¹ * θ (a * g * a⁻¹) x) ^ p = 1
      rw [hmul, ← map_pow (θ _), hfix' N hNt hNi a _ (hpow x), inv_pow, inv_mul_cancel]
    | one => exact one_pow _
    | mul a b _ _ ha hb => rw [hmul, ha, hb, one_mul]
    | inv a _ ha => rw [inv_pow, ha, inv_one]
  by_cases hab : ∀ a b : D, a * b = b * a
  · obtain ⟨k, hk, hc⟩ := ea_card hp hE ⊤ (fun a _ b _ => hab a b) fun a _ => hexp a
    rw [Subgroup.card_top] at hc
    exact hne (MulEquiv.ext fun d => hstep d (plane hp hp2 hk hc hab hexp hodd θ g hg d))
  push Not at hab
  obtain ⟨x, b, hxb⟩ := hab
  let Z := Subgroup.center D
  have hZm : ∀ z ∈ Z, ∀ g, g * z = z * g := fun z hz g => Subgroup.mem_center_iff.mp hz g
  have hxZ : x ∉ Z := fun h => hxb (hZm x h b).symm
  have hbig : ∀ T : Set D, (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) →
      ∃ k ≤ 2, Nat.card (Subgroup.closure T) = p ^ k := by
    intro T hT
    refine ea_card hp hE _ ?_ fun a _ => hexp a
    intro a ha b hb
    have := Subgroup.isMulCommutative_closure hT
    exact congrArg Subtype.val (this.is_comm.comm (⟨a, ha⟩ : Subgroup.closure T) ⟨b, hb⟩)
  let E := Subgroup.closure ((Z : Set D) ∪ {x})
  have hZE : Z ≤ E := fun z hz => Subgroup.subset_closure (Or.inl hz)
  have hxE : x ∈ E := Subgroup.subset_closure (Or.inr rfl)
  obtain ⟨k, hk, hkE⟩ := hbig ((Z : Set D) ∪ {x}) (by
    rintro a (ha | rfl) b (hb | rfl)
    · exact hZm b hb a
    · exact (hZm a ha _).symm
    · exact hZm b hb _
    · rfl)
  have hkE' : Nat.card E = p ^ k := hkE
  have hZpos : 1 < Nat.card Z := by
    have := hD.center_nontrivial
    exact Finite.one_lt_card
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hD.to_subgroup Z)
  have hj1 : j ≠ 0 := by rintro rfl; rw [hj] at hZpos; simp at hZpos
  have hjk : j < k := by
    have h1 : Nat.card Z < Nat.card E := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hZE) fun h => hxZ ?_
      rw [Subgroup.eq_of_le_of_card_ge hZE h.ge]
      exact hxE
    rw [hj, hkE'] at h1
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h1
  have hj' : j = 1 := by omega
  have hk' : k = 2 := by omega
  subst hj' hk'
  have hCE : Subgroup.centralizer {x} ≤ E := by
    intro w hw
    have hw' := Subgroup.mem_centralizer_singleton_iff.mp hw
    let E' := Subgroup.closure ((Z : Set D) ∪ {x, w})
    obtain ⟨m, hm, hmE⟩ := hbig ((Z : Set D) ∪ {x, w}) (by
      rintro a (ha | rfl | rfl) b (hb | rfl | rfl)
      · exact hZm b hb a
      · exact (hZm a ha _).symm
      · exact (hZm a ha _).symm
      · exact hZm b hb _
      · rfl
      · exact hw'.symm
      · exact hZm b hb _
      · exact hw'
      · rfl)
    have hEE : E ≤ E' := Subgroup.closure_mono (by
      rintro a (ha | rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl))
    have : E = E' := Subgroup.eq_of_le_of_card_ge hEE (by
      rw [hkE']
      exact hmE.le.trans (Nat.pow_le_pow_right hp.pos hm))
    rw [this]
    exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have hNZ : N ≤ Z := fun z hz => Subgroup.mem_center_iff.mpr (hNc z hz)
  let f : D →* Z := MonoidHom.mk' (fun d => ⟨d * x * d⁻¹ * x⁻¹, hNZ (hcom d x)⟩) (by
    intro a b
    apply Subtype.ext
    change a * b * x * (a * b)⁻¹ * x⁻¹ = a * x * a⁻¹ * x⁻¹ * (b * x * b⁻¹ * x⁻¹)
    have h1 := hNc _ (hcom b x) (a * x * a⁻¹ * x⁻¹)
    have h2 := hNc _ (hcom b x) a
    rw [h1]
    calc a * b * x * (a * b)⁻¹ * x⁻¹ = (a * (b * x * b⁻¹ * x⁻¹)) * (x * a⁻¹ * x⁻¹) := by group
      _ = _ := by rw [h2]; group)
  have hker : f.ker ≤ E := by
    intro d hd
    apply hCE
    have h1 : d * x * d⁻¹ * x⁻¹ = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hd)
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by
      have h2 := mul_inv_eq_one.mp h1
      exact mul_inv_eq_iff_eq_mul.mp h2)
  have hcD : Nat.card D ≤ p ^ 3 := by
    have h1 := f.ker.index_mul_card
    rw [Subgroup.index_ker] at h1
    have h2 : Nat.card f.range ≤ p := by
      have := Subgroup.card_le_card_group f.range
      rwa [hj, pow_one] at this
    have h3 : Nat.card f.ker ≤ p ^ 2 := hkE' ▸ Subgroup.card_le_of_le hker
    calc Nat.card D = Nat.card f.range * Nat.card f.ker := h1.symm
      _ ≤ p * p ^ 2 := Nat.mul_le_mul h2 h3
      _ = p ^ 3 := by ring
  have hZi : ∀ a, ∀ z ∈ Z, θ a z ∈ Z := by
    intro a z hz
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨g, rfl⟩ := (θ a).surjective g
    rw [← map_mul, ← map_mul, hZm z hz g]
  have hZt : Z ≠ ⊤ := fun h => hxZ (h ▸ Subgroup.mem_top x)
  have hmapZ : ∀ a, Z.map (θ a).toMonoidHom = Z := by
    intro a
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hZi a z hz
    · exact (Subgroup.card_map_of_injective (θ a).injective).ge
  let Θ : A →* MulAut (D ⧸ Z) := MonoidHom.mk' (fun a => QuotientGroup.congr Z Z (θ a) (hmapZ a))
    fun a b => MulEquiv.ext fun d => by
      induction d using QuotientGroup.induction_on with
      | H d =>
        change ((θ (a * b) d : D) : D ⧸ Z) = ((θ a (θ b d) : D) : D ⧸ Z)
        rw [map_mul]; rfl
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (hD.to_quotient Z)
  have hi2 : i ≤ 2 := by
    have h1 := Z.index_mul_card
    change Nat.card (D ⧸ Z) * Nat.card Z = _ at h1
    rw [hi, hj, ← pow_add] at h1
    rw [← h1] at hcD
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcD
    omega
  refine hne (MulEquiv.ext fun d => hstep d (hstep _ ?_))
  refine hfix Z hZt hZi _ ?_
  have h1 := plane (V := D ⧸ Z) hp hp2 hi2 hi (by
    intro a b
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have h2 := hNZ (hcom b⁻¹ a⁻¹)
        have h3 : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ := by group
        rw [h3]; exact h2) (by
    intro a
    induction a using QuotientGroup.induction_on with
    | H a => rw [← QuotientGroup.mk_pow, hexp]; rfl) hodd Θ g hg (d : D ⧸ Z)
  exact QuotientGroup.eq.mp h1.symm

/-- The same for an element that acts with order prime to `p`. -/
theorem act_pow {A : Type*} [Group A] [Finite A] [Group.IsSolvable A] (hodd : Odd (Nat.card A))
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hrp : r ≠ p)
    (D : Type) [Group D] [Finite D] (hD : IsPGroup p D)
    (hE : ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) (θ : A →* MulAut D) :
    ∀ k : ℕ, ∀ g ∈ commutator A, g ^ r ^ k = 1 → θ g = 1 := by
  intro k
  induction k with
  | zero => intro g _ h; rw [pow_zero, pow_one] at h; rw [h, map_one]
  | succ k ih =>
    intro g hg h
    refine act_prime hodd hp hr hp2 hrp _ D rfl hD hE θ g hg ?_
    rw [← map_pow]
    exact ih _ (Subgroup.pow_mem _ hg r) (by rw [← pow_mul, ← pow_succ']; exact h)
end Fit57
end

section
open Subgroup
open scoped commutatorElement
namespace Fit57

theorem top_of_sylow {K : Type*} [Group K] [Finite K] (H : Subgroup K)
    (h : ∀ p : ℕ, p.Prime → ∃ P : Sylow p K, (P : Subgroup K) ≤ H) : H = ⊤ := by
  by_contra hH
  have h1 : H.index ≠ 1 := fun h => hH (Subgroup.index_eq_one.1 h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := h p hp
  exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hP))

theorem nil_of_comm {T : Type*} [Group T] [Finite T]
    (h : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ a b : T, (∃ k : ℕ, a ^ p ^ k = 1) →
      (∃ k : ℕ, b ^ q ^ k = 1) → a * b = b * a) : Group.IsNilpotent T := by
  refine (Group.isNilpotent_of_finite_tfae (G := T)).out 0 3 rfl rfl |>.2 ?_
  intro p hp P
  refine Subgroup.normalizer_eq_top_iff.1 (top_of_sylow _ fun q hq => ?_)
  by_cases hqp : q = p
  · subst hqp
    exact ⟨P, Subgroup.le_normalizer⟩
  · have : Fact q.Prime := ⟨hq⟩
    refine ⟨default, fun x hx => ?_⟩
    have hc : ∀ y ∈ (P : Subgroup T), x * y = y * x := by
      intro y hy
      obtain ⟨i, hi⟩ := (default : Sylow q T).isPGroup' ⟨x, hx⟩
      obtain ⟨j, hj⟩ := P.isPGroup' ⟨y, hy⟩
      exact h q p hq hp.out hqp x y ⟨i, congrArg Subtype.val hi⟩ ⟨j, congrArg Subtype.val hj⟩
    refine Subgroup.mem_normalizer_iff.2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · rw [hc y hy, mul_inv_cancel_right]; exact hy
    · have h1 := hc _ hy
      have h2 : x * y * x⁻¹ = y := by
        have h3 : x * y * x⁻¹ * x = x * y := by group
        rw [h3] at h1
        exact mul_left_cancel h1
      rwa [h2] at hy

theorem cent_le {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (F : Subgroup G) [F.Normal]
    (hmax : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) :
    centralizer (F : Set G) ≤ F := by
  classical
  by_contra hC
  let C := centralizer (F : Set G)
  have hCn : C.Normal := inferInstance
  let D : ℕ → Subgroup G := fun k => (derivedSeries C k).map C.subtype
  have hD : ∀ k, (D k).Normal := fun k => by
    have : (derivedSeries C k).Characteristic := inferInstance
    exact ConjAct.normal_of_characteristic_of_normal
  have hDC : ∀ k, D k ≤ C := fun k => Subgroup.map_subtype_le _
  have hs : ∃ k, D k ≤ F := by
    obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable C).solvable
    refine ⟨n, ?_⟩
    change (derivedSeries C n).map C.subtype ≤ F
    rw [hn, Subgroup.map_bot]; exact bot_le
  have hk := Nat.find_spec hs
  have hk0 : Nat.find hs ≠ 0 := by
    intro h
    rw [h] at hk
    apply hC
    change (derivedSeries C 0).map C.subtype ≤ F at hk
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at hk
    exact hk
  have hk1 := Nat.find_min hs (m := Nat.find hs - 1) (by omega)
  apply hk1
  refine hmax _ (hD _) ?_
  set K := D (Nat.find hs - 1) with hK
  have hcK : ∀ a ∈ K, ∀ b ∈ K, ⁅a, b⁆ ∈ F := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    apply hk
    refine ⟨⁅a, b⁆, ?_, by simp⟩
    rw [show Nat.find hs = (Nat.find hs - 1) + 1 by omega]
    exact Subgroup.commutator_mem_commutator ha hb
  refine Subgroup.isNilpotent_of_ker_le_center (Abelianization.of (G := K)) ?_
  rw [Abelianization.ker_of, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  refine Subgroup.mem_center_iff.2 fun c => Subtype.ext ?_
  exact (Subgroup.mem_centralizer_iff.1 (hDC _ c.2) _ (hcK a a.2 b b.2)).symm

theorem pel {G : Type*} [Group G] [Finite G] {F O : Subgroup G} [O.Normal] {p k : ℕ}
    (hp : p.Prime) {a b : G} (ha : a ^ p ^ k = 1) (hc : ⁅a, b⁆ ∈ F)
    (hcomm : ∀ v ∈ F, ¬ p ∣ orderOf v → a * v = v * a) (hO : IsPGroup p O)
    (hFO : ∀ u ∈ F, (∃ j : ℕ, u ^ p ^ j = 1) → u ∈ O) : ∃ j : ℕ, ⁅a, b⁆ ^ p ^ j = 1 := by
  set c := ⁅a, b⁆ with hcdef
  obtain ⟨e, m, hm, hem⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos c).ne' p hp.ne_one
  have hco : (p ^ e).Coprime m := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hco
  have hN : c ^ ((p ^ e : ℕ) * (m : ℕ) : ℤ) = 1 := by
    rw [← Nat.cast_mul, ← hem, zpow_natCast, pow_orderOf_eq_one]
  let v := c ^ (s * (p ^ e : ℕ))
  let u := c ^ (t * (m : ℕ))
  have hcuv : c = u * v := by
    change c = c ^ (t * (m : ℕ)) * c ^ (s * (p ^ e : ℕ))
    rw [← zpow_add, add_comm, hst, zpow_one]
  have hvm : v ^ m = 1 := by
    change (c ^ (s * (p ^ e : ℕ))) ^ m = 1
    rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm, zpow_mul, hN, one_zpow]
  have hup : u ^ p ^ e = 1 := by
    change (c ^ (t * (m : ℕ))) ^ p ^ e = 1
    rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm, mul_comm (m : ℤ), zpow_mul, hN, one_zpow]
  have hvF : v ∈ F := F.zpow_mem hc _
  have huF : u ∈ F := F.zpow_mem hc _
  have hvo : ¬ p ∣ orderOf v := fun h => hm (h.trans (orderOf_dvd_of_pow_eq_one hvm))
  have hav : Commute a v := hcomm v hvF hvo
  have huv : Commute u v := (Commute.refl c).zpow_zpow _ _
  have huO := hFO u huF ⟨e, hup⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (u⁻¹ * a) ^ p ^ j = 1 := by
    have h1 : (u⁻¹ * a) ^ p ^ k ∈ O := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).2 (O.inv_mem huO), one_mul, ← QuotientGroup.mk_pow, ha]
      rfl
    obtain ⟨i, hi⟩ := hO ⟨_, h1⟩
    refine ⟨k + i, ?_⟩
    rw [pow_add, pow_mul]
    exact congrArg Subtype.val hi
  have hbab : b * a * b⁻¹ = v⁻¹ * (u⁻¹ * a) := by
    have h1 : b * a * b⁻¹ = c⁻¹ * a := by rw [hcdef, commutatorElement_def]; group
    rw [h1, hcuv, mul_inv_rev, mul_assoc]
  have hvw : Commute v⁻¹ (u⁻¹ * a) :=
    (huv.symm.inv_right.mul_right hav.symm).inv_left
  have h2 : v⁻¹ ^ p ^ (k + j) = 1 := by
    have h3 : (b * a * b⁻¹) ^ p ^ (k + j) = 1 := by
      rw [conj_pow, pow_add, pow_mul, ha, one_pow]; group
    rw [hbab, hvw.mul_pow, add_comm, pow_add, pow_mul (u⁻¹ * a), hj, one_pow, mul_one] at h3
    rw [add_comm, pow_add]; exact h3
  have hv1 : v = 1 := by
    rw [inv_pow, inv_eq_one] at h2
    refine orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
      (Nat.Coprime.pow_left (k + j) ((Nat.Prime.coprime_iff_not_dvd hp).2 hvo))
      (orderOf_dvd_of_pow_eq_one h2) dvd_rfl)
  exact ⟨e, by rw [hcuv, hv1, mul_one]; exact hup⟩
end Fit57
end

section
open Subgroup
open scoped commutatorElement
namespace Fit57
theorem five7 (G : Type) [Group G] [Finite G] (hodd : Odd (Nat.card G)) (hsol : Group.IsSolvable G)
    (F : Subgroup G) (hFn : F.Normal) (hFnil : Group.IsNilpotent F)
    (hmax : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F)
    (hrank : ∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) : commutator G ≤ F := by
  classical
  -- the Sylow subgroups of `F`
  have hex : ∀ l : ℕ, l.Prime → ∃ O : Subgroup G, O.Normal ∧ O ≤ F ∧ IsPGroup l O ∧
      (∃ P : Sylow l F, ∀ x ∈ (P : Subgroup F), (x : G) ∈ O) ∧
      (∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u ∈ O) := by
    intro l hl
    have : Fact l.Prime := ⟨hl⟩
    let P : Sylow l F := default
    have hPn : (P : Subgroup F).Normal :=
      (Group.isNilpotent_of_finite_tfae (G := F)).out 0 3 rfl rfl |>.1 hFnil l ⟨hl⟩ P
    have hPc : (P : Subgroup F).Characteristic := P.characteristic_of_normal hPn
    refine ⟨(P : Subgroup F).map F.subtype, ConjAct.normal_of_characteristic_of_normal,
      Subgroup.map_subtype_le _, P.isPGroup'.map _, ⟨P, fun x hx => ⟨x, hx, rfl⟩⟩, ?_⟩
    rintro u hu ⟨j, hj⟩
    have h1 : IsPGroup l (zpowers (⟨u, hu⟩ : F)) := by
      rintro ⟨_, i, rfl⟩
      refine ⟨j, Subtype.ext (Subtype.ext ?_)⟩
      change (u ^ i) ^ l ^ j = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hj, one_zpow]
    obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
    have h2 : Q = P := by
      have := P.unique_of_normal hPn
      exact Subsingleton.elim _ _
    exact ⟨⟨u, hu⟩, h2 ▸ hQ (mem_zpowers _), rfl⟩
  choose! O hOn hOF hOp hOs hOe using hex
  -- coprime elements of the commutator subgroup centralize them
  have hact : ∀ l r : ℕ, l.Prime → r.Prime → r ≠ l → ∀ x ∈ commutator G, (∃ k : ℕ, x ^ r ^ k = 1) →
      x ∈ centralizer (O l : Set G) := by
    rintro l r hl hr hrl x hx ⟨k, hk⟩
    have : Fact l.Prime := ⟨hl⟩
    have hn := hOn l hl
    by_cases hl2 : l = 2
    · obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 (hOp l hl)
      have h1 : Nat.card (O l) = 1 := by
        refine Nat.eq_one_of_dvd_coprimes (hodd.coprime_two_left.pow_left j) ?_
          (Subgroup.card_subgroup_dvd_card (O l))
        rw [hj, hl2]
      rw [Subgroup.card_eq_one.1 h1]
      refine mem_centralizer_iff.2 fun y hy => ?_
      rw [Subgroup.mem_bot.1 hy, one_mul, mul_one]
    · have h1 := act_pow hodd hl hr hl2 hrl (O l) (hOp l hl) (by
        intro E h1 h2 h3
        have h4 := hrank l (E.map (O l).subtype) hl
          ((Subgroup.map_subtype_le _).trans (hOF l hl)) (by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            exact congrArg Subtype.val (h1 a ha b hb)) (by
            rintro _ ⟨a, ha, rfl⟩
            exact congrArg Subtype.val (h2 a ha))
        rw [Subgroup.card_map_of_injective (O l).subtype_injective, h3] at h4
        exact lt_irrefl _ h4) (MulAut.conjNormal (H := O l)) k x hx hk
      refine mem_centralizer_iff.2 fun y hy => ?_
      have h2 := congrArg (fun f : MulAut (O l) => ((f ⟨y, hy⟩ : O l) : G)) h1
      have h3 : x * y * x⁻¹ = y := h2
      exact (mul_inv_eq_iff_eq_mul.1 h3).symm
  -- elements of `F` of order prime to `p` commute with `p`-elements of the commutator subgroup
  have hcop : ∀ p : ℕ, p.Prime → ∀ x ∈ commutator G, (∃ k : ℕ, x ^ p ^ k = 1) → ∀ v ∈ F,
      ¬ p ∣ orderOf v → x * v = v * x := by
    intro p hp x hx hxk v hv hpv
    have h1 : (centralizer {x}).subgroupOf (zpowers v) = ⊤ := by
      refine top_of_sylow _ fun l hl => ⟨default, fun y hy => ?_⟩
      have : Fact l.Prime := ⟨hl⟩
      obtain ⟨j, hj⟩ := (default : Sylow l (zpowers v)).isPGroup' ⟨y, hy⟩
      have hj' : (y : G) ^ l ^ j = 1 := congrArg (fun t => ((t : zpowers v) : G)) (congrArg Subtype.val hj)
      rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff]
      by_cases hlp : l = p
      · have h2 : (y : G) = 1 := by
          refine orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
            (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpv))
            (hlp ▸ orderOf_dvd_of_pow_eq_one hj') (orderOf_dvd_of_mem_zpowers y.2))
        rw [h2, one_mul, mul_one]
      · have h2 := hOe l hl y ((zpowers_le.2 hv) y.2) ⟨j, hj'⟩
        exact mem_centralizer_iff.1 (hact l p hl hp (Ne.symm hlp) x hx hxk) _ h2
    have h2 : (⟨v, mem_zpowers v⟩ : zpowers v) ∈ (centralizer {x}).subgroupOf (zpowers v) :=
      h1 ▸ Subgroup.mem_top _
    exact (mem_centralizer_singleton_iff.1 (Subgroup.mem_subgroupOf.1 h2)).symm
  refine hmax _ inferInstance (nil_of_comm ?_)
  rintro p q hp hq hpq ⟨a, ha⟩ ⟨b, hb⟩ ⟨k, hk⟩ ⟨m, hm⟩
  have hk' : a ^ p ^ k = 1 := congrArg Subtype.val hk
  have hm' : b ^ q ^ m = 1 := congrArg Subtype.val hm
  apply Subtype.ext
  change a * b = b * a
  have hcC : ∀ l, l.Prime → ⁅a, b⁆ ∈ centralizer (O l : Set G) := by
    intro l hl
    have := hOn l hl
    have hCn : (centralizer (O l : Set G)).Normal := inferInstance
    by_cases hlp : p = l
    · have h1 := hact l q hl hq (fun h => hpq (hlp.trans h.symm)) b hb ⟨m, hm'⟩
      rw [commutatorElement_def]
      exact mul_mem (hCn.conj_mem _ h1 a) (inv_mem h1)
    · have h1 := hact l p hl hp hlp a ha ⟨k, hk'⟩
      rw [commutatorElement_def, show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
      exact mul_mem h1 (hCn.conj_mem _ (inv_mem h1) b)
  have hcF : ⁅a, b⁆ ∈ F := by
    apply cent_le F hmax
    have h1 : (centralizer {⁅a, b⁆}).subgroupOf F = ⊤ := by
      refine top_of_sylow _ fun l hl => ?_
      obtain ⟨P, hP⟩ := hOs l hl
      refine ⟨P, fun y hy => ?_⟩
      rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff]
      exact mem_centralizer_iff.1 (hcC l hl) _ (hP y hy)
    refine mem_centralizer_iff.2 fun y hy => ?_
    have h2 : (⟨y, hy⟩ : F) ∈ (centralizer {⁅a, b⁆}).subgroupOf F := h1 ▸ Subgroup.mem_top _
    exact mem_centralizer_singleton_iff.1 (Subgroup.mem_subgroupOf.1 h2)
  have := hOn p hp
  have := hOn q hq
  obtain ⟨i, hi⟩ := pel hp hk' hcF (hcop p hp a ha ⟨k, hk'⟩) (hOp p hp) (hOe p hp)
  have hcF' : ⁅b, a⁆ ∈ F := by rw [← commutatorElement_inv]; exact F.inv_mem hcF
  obtain ⟨j, hj⟩ := pel hq hm' hcF' (hcop q hq b hb ⟨m, hm'⟩) (hOp q hq) (hOe q hq)
  rw [← commutatorElement_inv, inv_pow, inv_eq_one] at hj
  rw [← commutatorElement_eq_one_iff_mul_comm]
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
    (Nat.Coprime.pow i j ((Nat.coprime_primes hp hq).2 hpq))
    (orderOf_dvd_of_pow_eq_one hi) (orderOf_dvd_of_pow_eq_one hj))
end Fit57
end

section
open Subgroup
namespace Uq

/-- `E` is elementary abelian for the prime `p`. -/
def EA {G : Type*} [Group G] (p : ℕ) (E : Subgroup G) : Prop :=
  (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ ∀ a ∈ E, a ^ p = 1
end Uq
end

section
open Subgroup
open scoped commutatorElement
namespace Uq

theorem zp {G : Type*} [Group G] {l : ℕ} {u : G} {j : ℕ} (hj : u ^ l ^ j = 1) :
    IsPGroup l (zpowers u) := by
  rintro ⟨_, i, rfl⟩
  refine ⟨j, Subtype.ext ?_⟩
  change (u ^ i) ^ l ^ j = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hj, one_zpow]

/-- The Sylow subgroup of a normal nilpotent subgroup. -/
theorem oq {G : Type*} [Group G] [Finite G] (F : Subgroup G) (hFn : F.Normal)
    (hFnil : Group.IsNilpotent F) (l : ℕ) (hl : l.Prime) :
    ∃ O : Subgroup G, O.Normal ∧ O ≤ F ∧ IsPGroup l O ∧
      (∃ P : Sylow l F, ∀ x ∈ (P : Subgroup F), (x : G) ∈ O) ∧
      (∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u ∈ O) := by
  have : Fact l.Prime := ⟨hl⟩
  let P : Sylow l F := default
  have hPn : (P : Subgroup F).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := F)).out 0 3 rfl rfl |>.1 hFnil l ⟨hl⟩ P
  have hPc : (P : Subgroup F).Characteristic := P.characteristic_of_normal hPn
  refine ⟨(P : Subgroup F).map F.subtype, ConjAct.normal_of_characteristic_of_normal,
    Subgroup.map_subtype_le _, P.isPGroup'.map _, ⟨P, fun x hx => ⟨x, hx, rfl⟩⟩, ?_⟩
  rintro u hu ⟨j, hj⟩
  have h1 : IsPGroup l (zpowers (⟨u, hu⟩ : F)) := zp (j := j) (Subtype.ext hj)
  obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
  have h2 : Q = P := by
    have := P.unique_of_normal hPn
    exact Subsingleton.elim _ _
  exact ⟨⟨u, hu⟩, h2 ▸ hQ (mem_zpowers _), rfl⟩

/-- An element that commutes with the `l`-elements of `F`, `l ≠ p`, commutes with each element of
`F` of order prime to `p`. -/
theorem cop {G : Type*} [Group G] [Finite G] {F : Subgroup G} {p : ℕ} (hp : p.Prime) {x : G}
    (h : ∀ l : ℕ, l.Prime → l ≠ p → ∀ u ∈ F, (∃ j : ℕ, u ^ l ^ j = 1) → u * x = x * u) :
    ∀ v ∈ F, ¬ p ∣ orderOf v → x * v = v * x := by
  intro v hv hpv
  have h1 : (centralizer {x}).subgroupOf (zpowers v) = ⊤ := by
    refine Fit57.top_of_sylow _ fun l hl => ⟨default, fun y hy => ?_⟩
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨j, hj⟩ := (default : Sylow l (zpowers v)).isPGroup' ⟨y, hy⟩
    have hj' : (y : G) ^ l ^ j = 1 :=
      congrArg (fun t => ((t : zpowers v) : G)) (congrArg Subtype.val hj)
    rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff]
    by_cases hlp : l = p
    · have h2 : (y : G) = 1 := by
        refine orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
          (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpv))
          (hlp ▸ orderOf_dvd_of_pow_eq_one hj') (orderOf_dvd_of_mem_zpowers y.2))
      rw [h2, one_mul, mul_one]
    · exact h l hl hlp y ((zpowers_le.2 hv) y.2) ⟨j, hj'⟩
  have h2 : (⟨v, mem_zpowers v⟩ : zpowers v) ∈ (centralizer {x}).subgroupOf (zpowers v) :=
    h1 ▸ Subgroup.mem_top _
  exact (mem_centralizer_singleton_iff.1 (Subgroup.mem_subgroupOf.1 h2)).symm

theorem norm_le_syl {G : Type*} [Group G] [Finite G] {l : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hNl : IsPGroup l N) (P : Sylow l G) : N ≤ P := by
  have h1 : IsPGroup l (N ⊔ P : Subgroup G) := IsPGroup.to_sup_of_normal_left hNl P.isPGroup'
  rw [← P.is_maximal' h1 le_sup_right]
  exact le_sup_left

/-- The Fitting subgroup. -/
theorem fit (G : Type*) [Group G] [Finite G] : ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
    ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F := by
  classical
  let I := {l : ℕ // l ∈ (Nat.card G).primeFactors}
  have hI : ∀ i : I, Fact (i.1).Prime := fun i => ⟨Nat.prime_of_mem_primeFactors i.2⟩
  let O : I → Subgroup G := fun i => ((default : Sylow i.1 G) : Subgroup G).normalCore
  have hOn : ∀ i, (O i).Normal := fun i => Subgroup.normalCore_normal _
  have hOp : ∀ i, IsPGroup i.1 (O i) := fun i =>
    (default : Sylow i.1 G).isPGroup'.to_le (Subgroup.normalCore_le _)
  have hcomm : Pairwise fun i j => ∀ x y : G, x ∈ O i → y ∈ O j → Commute x y := by
    intro i j hij x y hx hy
    have hd : Disjoint (O i) (O j) :=
      IsPGroup.disjoint_of_ne i.1 j.1 (fun h => hij (Subtype.ext h)) _ _ (hOp i) (hOp j)
    exact Subgroup.commute_of_normal_of_disjoint _ _ (hOn i) (hOn j) hd x y hx hy
  have hnil : ∀ i, Group.IsNilpotent (O i) := fun i => (hOp i).isNilpotent
  refine ⟨⨆ i, O i, Subgroup.iSup_normal _ , ?_, fun N hN hNn => ?_⟩
  · rw [← Subgroup.noncommPiCoprod_range (hcomm := hcomm)]
    exact Group.nilpotent_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  · have h1 : (⨆ i, O i).subgroupOf N = ⊤ := by
      refine Fit57.top_of_sylow _ fun l hl => ?_
      have : Fact l.Prime := ⟨hl⟩
      obtain ⟨Q, hQn, hQN, hQl, ⟨P, hP⟩, -⟩ := oq N hN hNn l hl
      refine ⟨P, fun x hx => Subgroup.mem_subgroupOf.2 ?_⟩
      by_cases hd : l ∣ Nat.card G
      · have hi : l ∈ (Nat.card G).primeFactors :=
          Nat.mem_primeFactors.2 ⟨hl, hd, Nat.card_pos.ne'⟩
        refine (le_iSup O ⟨l, hi⟩) ?_
        exact (Subgroup.normal_le_normalCore.2 (norm_le_syl hQn hQl _)) (hP x hx)
      · have h2 : (x : G) = 1 := by
          obtain ⟨j, hj⟩ := P.isPGroup' ⟨x, hx⟩
          have hj' : (x : G) ^ l ^ j = 1 :=
            congrArg (fun t => ((t : N) : G)) (congrArg Subtype.val hj)
          exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
            (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hl).2 hd))
            (orderOf_dvd_of_pow_eq_one hj') (orderOf_dvd_natCard _))
        rw [h2]; exact one_mem _
    intro x hx
    have h2 : (⟨x, hx⟩ : N) ∈ (⨆ i, O i).subgroupOf N := h1 ▸ Subgroup.mem_top _
    exact h2
end Uq
end

end Unq

open Subgroup
open scoped commutatorElement
open Unq

/-- Normalizers grow in `p`-groups. -/
theorem norm_grow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {T P : Subgroup G} (hP : IsPGroup p P) (hTP : T ≤ P)
    (hne : T ≠ P) : ∃ U : Subgroup G, T ≤ U ∧ U ≤ P ∧ U ≤ Subgroup.normalizer (T : Set G) ∧
      Nat.card T < Nat.card U := by
  have : Fact p.Prime := ⟨hp⟩
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have h1 : T.subgroupOf P < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    hne (le_antisymm hTP (Subgroup.subgroupOf_eq_top.mp h))
  have h2 := Group.normalizerCondition_of_isNilpotent (G := P) _ h1
  refine ⟨P ⊓ Subgroup.normalizer (T : Set G), le_inf hTP Subgroup.le_normalizer, inf_le_left,
    inf_le_right, ?_⟩
  obtain ⟨x, hx, hxT⟩ := SetLike.exists_of_lt h2
  apply Set.Finite.card_lt_card (Set.toFinite _)
  refine ⟨le_inf hTP Subgroup.le_normalizer, fun hle => hxT ?_⟩
  apply hle
  suffices h : (x : G) ∈ Subgroup.normalizer (T : Set G) from ⟨x.2, h⟩
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    exact (Subgroup.mem_normalizer_iff.mp hx ⟨y, hTP hy⟩).mp hy
  · intro hy
    have hyP : y ∈ P := by
      have h3 := P.mul_mem (P.mul_mem (P.inv_mem x.2) (hTP hy)) x.2
      convert h3 using 1
      group
    exact (Subgroup.mem_normalizer_iff.mp hx ⟨y, hyP⟩).mpr hy

/-- An action of a solvable group `A` of odd order on a `p`-group `D` without elementary abelian
subgroups of order `p ^ 3`: with a Sylow `p`-subgroup `T` of `A`, `A = N(T) C_A(D)`. -/
theorem frat {A : Type*} [Group A] [Finite A] [Group.IsSolvable A] (hodd : Odd (Nat.card A))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (D : Type) [Group D] [Finite D] (hD : IsPGroup p D)
    (hE : ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
      Nat.card E ≠ p ^ 3) (θ : A →* MulAut D) (T : Sylow p A) :
    ∀ g : A, ∃ w ∈ normalizer ((T : Subgroup A) : Set A), ∃ c ∈ θ.ker, w * c = g := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let R := θ.range
  have hsurj : Function.Surjective θ.rangeRestrict := θ.rangeRestrict_surjective
  have hker : θ.rangeRestrict.ker = θ.ker := θ.ker_rangeRestrict
  let C := (commutator A).map θ.rangeRestrict
  have hCn : C.Normal := Subgroup.Normal.map inferInstance _ hsurj
  have hCp : IsPGroup p C := by
    rw [IsPGroup.iff_orderOf]
    rintro ⟨y, hy⟩
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hy
    rw [Subgroup.orderOf_mk]
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos _).ne' fun {r} hr hrd => ?_⟩
    by_contra hrp
    -- the `r`-part of `g` acts trivially
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' r hr.ne_one
    have h1 : θ (g ^ m) = 1 := Fit57.act_pow hodd hp hr hp2 hrp D hD hE θ k _
      (Subgroup.pow_mem _ hg m) (by rw [← pow_mul, mul_comm, ← hkm, pow_orderOf_eq_one])
    have h2 : θ.rangeRestrict g ^ m = 1 := by
      rw [← map_pow]; exact Subtype.ext h1
    exact hm (hrd.trans (orderOf_dvd_of_pow_eq_one h2))
  have hCT : C ≤ (T.mapSurjective hsurj : Sylow p R) := by
    have h1 : IsPGroup p (C ⊔ (T.mapSurjective hsurj : Sylow p R) : Subgroup R) :=
      IsPGroup.to_sup_of_normal_left hCp (T.mapSurjective hsurj).isPGroup'
    rw [← (T.mapSurjective hsurj).is_maximal' h1 le_sup_right]
    exact le_sup_left
  have hcK : commutator A ≤ (T : Subgroup A) ⊔ θ.ker := by
    rw [← hker, ← Subgroup.comap_map_eq]
    exact fun x hx => hCT ⟨x, hx, rfl⟩
  have hKn : ((T : Subgroup A) ⊔ θ.ker).Normal := ⟨fun k hk g => by
    have h1 : ⁅g, k⁆ ∈ (T : Subgroup A) ⊔ θ.ker :=
      hcK (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have h2 := mul_mem h1 hk
    rw [commutatorElement_def] at h2
    simpa using h2⟩
  have h1 := T.normalizer_sup_eq_top' (N := (T : Subgroup A) ⊔ θ.ker) le_sup_left
  have h2 : (T : Subgroup A) ≤ normalizer (T : Set A) := Subgroup.le_normalizer
  rw [← sup_assoc, sup_eq_left.mpr h2] at h1
  intro g
  obtain ⟨w, hw, c, hc, h⟩ := Subgroup.mem_sup_of_normal_right.mp (h1 ▸ Subgroup.mem_top g)
  exact ⟨w, hw, c, hc, h⟩

/-- The conjugate `a Q a⁻¹`. -/
def cj {S : Type*} [Group S] (a : S) (Q : Subgroup S) : Subgroup S :=
  Q.map (MulAut.conj a).toMonoidHom

theorem mem_cj {S : Type*} [Group S] {a x : S} {Q : Subgroup S} :
    x ∈ cj a Q ↔ a⁻¹ * x * a ∈ Q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : a⁻¹ * (a * y * a⁻¹) * a = y := by group
    change a⁻¹ * (a * y * a⁻¹) * a ∈ Q
    rw [h]; exact hy
  · intro h
    refine ⟨_, h, ?_⟩
    change a * (a⁻¹ * x * a) * a⁻¹ = x
    group

theorem card_cj {S : Type*} [Group S] (a : S) (Q : Subgroup S) : Nat.card (cj a Q) = Nat.card Q :=
  Subgroup.card_map_of_injective (MulAut.conj a).injective

/-- Theorem 10.1 (b), for conjugates of `Q`: `M` contains `N(Q)`, `Q` is a Sylow subgroup, and each
nontrivial `q`-subgroup `D` has either `N(D)` in each conjugate of `M` that contains a larger
`q`-subgroup of `N(D)`, or the factorization `N(D) = N(T) C(D)`. -/
theorem trans {S : Type*} [Group S] [Finite S] {q : ℕ} (hq : q.Prime) (M : Subgroup S)
    (Q : Sylow q S) (hQM : (Q : Subgroup S) ≤ M) (hN : normalizer ((Q : Subgroup S) : Set S) ≤ M)
    (hD : ∀ D T : Subgroup S, D ≠ ⊥ → IsPGroup q D → IsPGroup q T → D ≤ T →
      T ≤ normalizer (D : Set S) → ¬ q ∣ T.relIndex (normalizer (D : Set S)) →
      (∀ d, T ≤ cj d M → normalizer (D : Set S) ≤ cj d M) ∨
      ∀ g ∈ normalizer (D : Set S), ∃ w ∈ normalizer (T : Set S), ∃ c ∈ centralizer (D : Set S),
        w * c = g) :
    ∀ n : ℕ, ∀ (a b : S) (D : Subgroup S), Nat.card S - Nat.card D = n → D ≤ cj a Q → D ≤ cj b Q →
      ∃ c ∈ centralizer (D : Set S), b⁻¹ * c * a ∈ M := by
  have : Fact q.Prime := ⟨hq⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro a b D hn hDa hDb
  have hcp : ∀ a : S, IsPGroup q (cj a (Q : Subgroup S)) := fun a => Q.isPGroup'.map _
  have hsz : ∀ H : Subgroup S, Nat.card H ≤ Nat.card S := fun H => Subgroup.card_le_card_group H
  -- a conjugate of `Q` inside another one
  have hself : ∀ a b : S, cj a (Q : Subgroup S) ≤ cj b Q → b⁻¹ * a ∈ M := by
    intro a b h
    apply hN
    have h1 : cj a (Q : Subgroup S) = cj b Q :=
      Subgroup.eq_of_le_of_card_ge h (by rw [card_cj, card_cj])
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have h2 : a * y * a⁻¹ ∈ cj a (Q : Subgroup S) ↔ a * y * a⁻¹ ∈ cj b (Q : Subgroup S) := by rw [h1]
    rw [mem_cj, mem_cj] at h2
    have h3 : a⁻¹ * (a * y * a⁻¹) * a = y := by group
    have h4 : b⁻¹ * (a * y * a⁻¹) * b = b⁻¹ * a * y * (b⁻¹ * a)⁻¹ := by group
    rw [h3, h4] at h2
    exact h2
  by_cases hbot : D = ⊥
  · refine ⟨b * a⁻¹, ?_, ?_⟩
    · rw [hbot, Subgroup.mem_centralizer_iff]
      intro x hx
      rw [Subgroup.mem_bot.mp hx, one_mul, mul_one]
    · have h : b⁻¹ * (b * a⁻¹) * a = 1 := by group
      rw [h]; exact one_mem _
  by_cases hea : D = cj a Q
  · exact ⟨1, one_mem _, by rw [mul_one]; exact hself a b (hea ▸ hDb)⟩
  by_cases heb : D = cj b Q
  · refine ⟨1, one_mem _, ?_⟩
    have h := inv_mem (hself b a (heb ▸ hDa))
    rw [mul_one]
    convert h using 1
    group
  obtain ⟨A, hDA, hAP, hAN, hAc⟩ := norm_grow hq (hcp a) hDa hea
  obtain ⟨B, hDB, hBQ, hBN, hBc⟩ := norm_grow hq (hcp b) hDb heb
  have hDp : IsPGroup q D := (hcp a).to_le hDa
  set N := normalizer (D : Set S) with hNdef
  -- a Sylow subgroup of `N(D)` that contains `A`
  obtain ⟨T0, hT0⟩ := (((hcp a).to_le hAP).comap_of_injective N.subtype
    N.subtype_injective).exists_le_sylow
  obtain ⟨B0, hB0⟩ := (((hcp b).to_le hBQ).comap_of_injective N.subtype
    N.subtype_injective).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N B0 T0
  let T : Subgroup S := (T0 : Subgroup N).map N.subtype
  have hTN : T ≤ N := Subgroup.map_subtype_le _
  have hTp : IsPGroup q T := T0.isPGroup'.map _
  have hAT : A ≤ T := fun x hx => ⟨⟨x, hAN hx⟩, hT0 hx, rfl⟩
  have hBT : ∀ x ∈ B, (g : S) * x * (g : S)⁻¹ ∈ T := by
    intro x hx
    have h1 : g * ⟨x, hBN hx⟩ * g⁻¹ ∈ (T0 : Subgroup N) := by
      rw [← hg]
      exact ⟨⟨x, hBN hx⟩, hB0 hx, rfl⟩
    exact ⟨_, h1, rfl⟩
  have hTi : ¬ q ∣ T.relIndex N := by
    change ¬ q ∣ (T.subgroupOf N).index
    have h1 : T.subgroupOf N = T0 := Subgroup.comap_map_eq_self_of_injective N.subtype_injective _
    rw [h1]; exact T0.not_dvd_index
  obtain ⟨P1, hP1⟩ := hTp.exists_le_sylow
  obtain ⟨d, hd⟩ := MulAction.exists_smul_eq S Q P1
  have hTd : T ≤ cj d Q := by
    have h1 : (P1 : Subgroup S) = cj d Q := by rw [← hd]; rfl
    exact h1 ▸ hP1
  -- induction for `A` and for `g B g⁻¹`
  obtain ⟨c1, hc1, h1⟩ := ih _ (by have := hsz A; omega) a d A rfl hAP (hAT.trans hTd)
  have hB' : Nat.card (cj (g : S) B) = Nat.card B := card_cj _ _
  obtain ⟨c2, hc2, h2⟩ := ih _ (by have := hsz (cj (g : S) B); omega) d ((g : S) * b) (cj (g : S) B)
    rfl (by
      rintro _ ⟨x, hx, rfl⟩
      exact hTd (hBT x hx)) (by
      rintro _ ⟨x, hx, rfl⟩
      have h3 := mem_cj.mp (hBQ hx)
      refine mem_cj.mpr ?_
      change ((g : S) * b)⁻¹ * ((g : S) * x * (g : S)⁻¹) * ((g : S) * b) ∈ _
      convert h3 using 1
      group)
  have hc1D : c1 ∈ centralizer (D : Set S) := Subgroup.centralizer_le hDA hc1
  have hc2D : (g : S)⁻¹ * c2 * g ∈ centralizer (D : Set S) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have h3 : (g : S) * x * (g : S)⁻¹ ∈ cj (g : S) B := ⟨x, hDB hx, rfl⟩
    have h4 := Subgroup.mem_centralizer_iff.mp hc2 _ h3
    calc x * ((g : S)⁻¹ * c2 * g) = (g : S)⁻¹ * ((g : S) * x * (g : S)⁻¹ * c2) * g := by group
      _ = (g : S)⁻¹ * (c2 * ((g : S) * x * (g : S)⁻¹)) * g := by rw [h4]
      _ = _ := by group
  -- it is enough to move `g` into `d M d⁻¹` by an element of `C(D)`
  suffices h3 : ∃ c ∈ centralizer (D : Set S), d⁻¹ * ((g : S) * c) * d ∈ M by
    obtain ⟨c, hc, h3⟩ := h3
    refine ⟨(g : S)⁻¹ * c2 * g * c * c1, mul_mem (mul_mem hc2D hc) hc1D, ?_⟩
    have h4 := mul_mem (mul_mem h2 h3) h1
    convert h4 using 1
    group
  have hDT : D ≤ T := hDA.trans hAT
  rcases hD D T hbot hDp hTp hDT hTN hTi with h | h
  · refine ⟨1, one_mem _, ?_⟩
    rw [mul_one]
    exact mem_cj.mp (h d (hTd.trans (Subgroup.map_mono hQM)) g.2)
  · obtain ⟨w, hw, c, hc, hwc⟩ := h g g.2
    obtain ⟨c3, hc3, h3⟩ := ih _ (by
      have := hsz T; have := Subgroup.card_le_of_le hAT; omega) d (w⁻¹ * d) T rfl hTd (by
      intro x hx
      have h4 := mem_cj.mp (hTd ((Subgroup.mem_normalizer_iff.mp hw x).mp hx))
      refine mem_cj.mpr ?_
      convert h4 using 1
      group)
    refine ⟨c⁻¹ * c3, mul_mem (inv_mem hc) (Subgroup.centralizer_le hDT hc3), ?_⟩
    rw [← hwc]
    convert h3 using 1
    group

/-- A `q`-subgroup `Q` of `M` with `N(Q) ≤ M` that is a Sylow subgroup of `M` is a Sylow subgroup
of the group. -/
theorem syl_of {S : Type*} [Group S] [Finite S] {q : ℕ} (hq : q.Prime) {M Q : Subgroup S}
    (hQM : Q ≤ M) (hQ : IsPGroup q Q) (hQi : ¬ q ∣ Q.relIndex M)
    (hN : normalizer (Q : Set S) ≤ M) : ∃ P : Sylow q S, (P : Subgroup S) = Q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, hP⟩ := hQ.exists_le_sylow
  refine ⟨P, ?_⟩
  by_contra hne
  obtain ⟨U, hQU, hUP, hUN, hc⟩ := norm_grow hq P.isPGroup' hP fun h => hne h.symm
  have hU : IsPGroup q U := P.isPGroup'.to_le hUP
  obtain ⟨n, hn⟩ := hU.index (Q.subgroupOf U)
  have h1 : Q.relIndex U = q ^ n := hn
  have h2 : Q.relIndex U * U.relIndex M = Q.relIndex M :=
    Subgroup.relIndex_mul_relIndex Q U M hQU (hUN.trans hN)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, Subgroup.relIndex_eq_one] at h1
    exact absurd (Subgroup.card_le_of_le h1) (not_le.mpr hc)
  exact hQi ((dvd_pow_self q hn0).trans (h1 ▸ h2 ▸ dvd_mul_right _ _))

/-- **Theorem 10.2 (c).** -/
theorem focal :
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ (M Q : Subgroup S) (q : ℕ), IsCoatom M → q.Prime → Q ≤ M → IsPGroup q Q →
    ¬ q ∣ Q.relIndex M → normalizer (Q : Set S) ≤ M → Q ≤ ⁅M, M⁆ := by
  intro S _ _ _ hodd hsol _ hnn huniq M Q q hM hq hQM hQ hQi hN
  classical
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x0, -, hx0⟩ := hnn
  obtain ⟨P, rfl⟩ := syl_of hq hQM hQ hQi hN
  have hMt : M ≠ ⊤ := hM.1
  by_cases hqS : q ∣ Nat.card S
  swap
  · have h1 : (P : Subgroup S) = ⊥ := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQ
      apply Subgroup.card_eq_one.mp
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [hn, h, pow_zero]
      · exact absurd ((dvd_pow_self q h.ne').trans
          (hn ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup S))) hqS
    rw [h1]; exact bot_le
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqS)
  -- the main step for `N(D)`
  have key : ∀ D T : Subgroup S, D ≠ ⊥ → IsPGroup q D → IsPGroup q T → D ≤ T →
      T ≤ normalizer (D : Set S) → ¬ q ∣ T.relIndex (normalizer (D : Set S)) →
      (∀ d, T ≤ cj d M → normalizer (D : Set S) ≤ cj d M) ∨
      ∀ g ∈ normalizer (D : Set S), ∃ w ∈ normalizer (T : Set S), ∃ c ∈ centralizer (D : Set S),
        w * c = g := by
    intro D T hD0 hDp hTp hDT hTN hTi
    have hNt : normalizer (D : Set S) ≠ ⊤ := by
      intro h
      have hn : D.Normal := Subgroup.normalizer_eq_top_iff.mp h
      rcases hn.eq_bot_or_eq_top with h | h
      · exact hD0 h
      · have h1 : IsPGroup q (centralizer {x0} : Subgroup S) := hDp.to_le (h ▸ le_top)
        exact hx0 h1.isNilpotent
    by_cases hE : ∃ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ q = 1) ∧
        Nat.card E = q ^ 3
    · left
      obtain ⟨E, h1, h2, h3⟩ := hE
      intro d hd
      let F := E.map D.subtype
      have hF1 : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact congrArg Subtype.val (h1 a ha b hb)
      have hF2 : ∀ a ∈ F, a ^ q = 1 := by
        rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (h2 a ha)
      have hF3 : Nat.card F = q ^ 3 := by
        rw [Subgroup.card_map_of_injective D.subtype_injective, h3]
      have hFD : F ≤ D := Subgroup.map_subtype_le _
      obtain ⟨M0, -, hu⟩ := huniq q q F F hq hq hF1 hF2 hF3.ge hF1 hF2
        (hF3 ▸ Nat.pow_le_pow_right hq.pos (by norm_num))
        fun a ha => Subgroup.mem_centralizer_iff.mpr fun b hb => hF1 b hb a ha
      obtain ⟨L, hL, hNL⟩ := (eq_top_or_exists_le_coatom (normalizer (D : Set S))).resolve_left hNt
      have hMd : IsCoatom (cj d M) :=
        (OrderIso.isCoatom_iff (MulAut.conj d).mapSubgroup M).mpr hM
      have e1 := hu L ⟨hL, hFD.trans (Subgroup.le_normalizer.trans hNL)⟩
      have e2 := hu _ ⟨hMd, hFD.trans (hDT.trans hd)⟩
      rw [e2, ← e1]; exact hNL
    · right
      intro g hg
      let N := normalizer (D : Set S)
      have hNs : Group.IsSolvable N := hsol _ hNt
      have hNo : Odd (Nat.card N) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)
      have hTp' : IsPGroup q (T.subgroupOf N) := hTp.comap_of_injective N.subtype N.subtype_injective
      let T1 : Sylow q N := hTp'.toSylow hTi
      obtain ⟨w, hw, c, hc, hwc⟩ := frat hNo hq hq2 D hDp (fun E h1 h2 h3 => hE ⟨E, h1, h2, h3⟩)
        D.normalizerMonoidHom T1 ⟨g, hg⟩
      refine ⟨w, ?_, c, ?_, congrArg Subtype.val hwc⟩
      · rw [Subgroup.mem_normalizer_iff]
        have h2 : ∀ y : N, (y : S) ∈ T ↔ ((w * y * w⁻¹ : N) : S) ∈ T :=
          fun y => Subgroup.mem_normalizer_iff.mp hw y
        intro y
        constructor
        · intro hy
          exact (h2 ⟨y, hTN hy⟩).mp hy
        · intro hy
          have h3 : y ∈ N := by
            have h4 := mul_mem (mul_mem (inv_mem w.2) (hTN hy)) w.2
            convert h4 using 1
            group
          exact (h2 ⟨y, h3⟩).mpr hy
      · rw [D.normalizerMonoidHom_ker] at hc
        exact hc
  -- `M` controls the fusion in `P`
  have hfus : ∀ x ∈ (P : Subgroup S), ∀ u : S, u * x * u⁻¹ ∈ (P : Subgroup S) →
      ∃ m ∈ M, m * x * m⁻¹ = u * x * u⁻¹ := by
    intro x hx u hu
    obtain ⟨c, hc, h⟩ := trans hq M P hQM hN key _ 1 u⁻¹ (zpowers x) rfl
      (Subgroup.zpowers_le.mpr (mem_cj.mpr (by simpa using hx)))
      (Subgroup.zpowers_le.mpr (mem_cj.mpr (by rwa [inv_inv])))
    rw [inv_inv, mul_one] at h
    refine ⟨u * c, h, ?_⟩
    have h1 := Subgroup.mem_centralizer_iff.mp hc x (Subgroup.mem_zpowers x)
    calc u * c * x * (u * c)⁻¹ = u * (c * x) * c⁻¹ * u⁻¹ := by group
      _ = u * x * u⁻¹ := by rw [← h1]; group
  have htop : _root_.commutator S = ⊤ := by
    rcases (inferInstance : (_root_.commutator S).Normal).eq_bot_or_eq_top with h | h
    · exfalso
      have hc : ∀ a b : S, a * b = b * a := by
        intro a b
        have h1 : ⁅a, b⁆ ∈ _root_.commutator S :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        rw [h, Subgroup.mem_bot] at h1
        exact commutatorElement_eq_one_iff_mul_comm.mp h1
      apply hx0
      let _ : CommGroup (centralizer {x0} : Subgroup S) :=
        { (inferInstance : Group (centralizer {x0} : Subgroup S)) with
          mul_comm := fun a b => Subtype.ext (hc a b) }
      exact CommGroup.isNilpotent
    · exact h
  have h1 := Subgroup.commutator_inf_eq_focalSubgroup P
  rw [htop, top_inf_eq] at h1
  rw [h1, Subgroup.focalSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨hg, x, hx, u, rfl⟩
  have hu : u * x * u⁻¹ ∈ (P : Subgroup S) := by
    have h2 := mul_mem (inv_mem hg) hx
    rw [commutatorElement_def] at h2
    convert h2 using 1
    group
  obtain ⟨m, hm, h2⟩ := hfus x hx u hu
  have h3 : ⁅x, u⁆ = ⁅x, m⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    calc x * u * x⁻¹ * u⁻¹ = x * (u * x * u⁻¹)⁻¹ := by group
      _ = x * (m * x * m⁻¹)⁻¹ := by rw [h2]
      _ = _ := by group
  rw [h3]
  exact Subgroup.commutator_mem_commutator (hQM hx) hm

/-- Let `G` be a solvable group of odd order and `π` a set of primes. If `G` has rank at most two at
the primes that are not in `π`, and a Sylow `r`-subgroup in the commutator subgroup for each `r` in
`π`, then `G` has a normal Hall `π`-subgroup. -/
theorem hall (G : Type) [Group G] [Finite G] (hsol : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (π : ℕ → Prop)
    (h1 : ∀ r, r.Prime → ¬ π r → ∀ E : Subgroup G, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ r = 1) → Nat.card E ≠ r ^ 3)
    (h2 : ∀ r, r.Prime → π r → ∃ P : Sylow r G, (P : Subgroup G) ≤ commutator G) :
    ∃ N : Subgroup G, N.Normal ∧ (∀ r, r.Prime → r ∣ Nat.card N → π r) ∧
      ∀ r, r.Prime → π r → ¬ r ∣ N.index := by
  classical
  -- a maximal normal `π`-subgroup
  obtain ⟨N, ⟨hNn, hNπ⟩, hmax⟩ := (Set.toFinite {N : Subgroup G | N.Normal ∧
    ∀ r, r.Prime → r ∣ Nat.card N → π r}).exists_maximal ⟨⊥, inferInstance, fun r hr h => by
      rw [Subgroup.card_bot] at h; exact absurd (Nat.dvd_one.mp h) hr.ne_one⟩
  refine ⟨N, hNn, hNπ, ?_⟩
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hfk : f.ker = N := QuotientGroup.ker_mk' N
  have hsolQ : Group.IsSolvable (G ⧸ N) := Group.isSolvable_of_surjective hf
  have hoddQ : Odd (Nat.card (G ⧸ N)) := hodd.of_dvd_nat (Subgroup.card_quotient_dvd_card N)
  have hcard : ∀ K : Subgroup (G ⧸ N), Nat.card (K.comap f) = Nat.card N * Nat.card K := by
    intro K
    have e1 := Subgroup.card_mul_index (K.comap f)
    have e2 := Subgroup.card_mul_index K
    have e3 := Subgroup.card_mul_index N
    rw [Subgroup.index_comap_of_surjective K hf] at e1
    have e4 : N.index = Nat.card (G ⧸ N) := rfl
    have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [e1, mul_assoc, e2, ← e4, e3]
  -- a normal `r`-subgroup of the quotient is trivial for `r` in `π`
  have hO : ∀ r, r.Prime → π r → ∀ O : Subgroup (G ⧸ N), O.Normal → IsPGroup r O → O = ⊥ := by
    intro r hr hπ O hOn hOr
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hOr
    have hle : N ≤ O.comap f := by
      intro x hx
      have : f x = 1 := by rw [← MonoidHom.mem_ker, hfk]; exact hx
      rw [Subgroup.mem_comap, this]; exact one_mem _
    have h3 : O.comap f ≤ N := hmax ⟨hOn.comap f, fun s hs hd => by
      rw [hcard, hk] at hd
      rcases hs.dvd_mul.mp hd with h | h
      · exact hNπ s hs h
      · rw [(Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow h)]; exact hπ⟩ hle
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    have h4 : x ∈ f.ker := by rw [hfk]; exact h3 hy
    exact MonoidHom.mem_ker.mp h4
  obtain ⟨F, hFn, hFnil, hFmax⟩ := Uq.fit (G ⧸ N)
  have hrank : ∀ (p : ℕ) (E : Subgroup (G ⧸ N)), p.Prime → E ≤ F →
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3 := by
    intro p E hp hEF hE1 hE2
    have : Fact p.Prime := ⟨hp⟩
    have hEp : IsPGroup p E := fun a => ⟨1, by rw [pow_one]; exact Subtype.ext (hE2 a a.2)⟩
    by_contra hlt
    push Not at hlt
    by_cases hπ : π p
    · obtain ⟨O, hOn, -, hOp, -, hO2⟩ := Uq.oq F hFn hFnil p hp
      have h3 : E ≤ ⊥ := by
        rw [← hO p hp hπ O hOn hOp]
        exact fun u hu => hO2 u (hEF hu) ⟨1, by rw [pow_one]; exact hE2 u hu⟩
      have h4 := Subgroup.card_le_of_le h3
      rw [Subgroup.card_bot] at h4
      have := Nat.one_lt_pow (n := 3) (by norm_num) hp.one_lt
      omega
    · obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hEp
      have hn3 : 3 ≤ n := by
        rw [hn] at hlt
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hlt
      obtain ⟨E1, hE1c⟩ := Sylow.exists_subgroup_card_pow_prime (G := E) p (n := 3)
        (hn ▸ pow_dvd_pow p hn3)
      let E' := E1.map E.subtype
      have hE'E : E' ≤ E := Subgroup.map_subtype_le _
      have hE'c : Nat.card E' = p ^ 3 := by
        rw [Subgroup.card_map_of_injective E.subtype_injective, hE1c]
      have hNp : ¬ p ∣ Nat.card N := fun h => hπ (hNπ p hp h)
      obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := (E'.comap f : Subgroup G)) p
        (n := 3) (by rw [hcard, hE'c]; exact dvd_mul_left _ _)
      let P' := P.map (E'.comap f).subtype
      have hP'c : Nat.card P' = p ^ 3 := by
        rw [Subgroup.card_map_of_injective (E'.comap f).subtype_injective, hP]
      have hP'E : ∀ x ∈ P', f x ∈ E := by
        rintro _ ⟨x, -, rfl⟩
        exact hE'E x.2
      have hP'N : ∀ x ∈ P', x ∈ N → x = 1 := by
        intro x hx hxN
        apply orderOf_eq_one_iff.mp
        refine Nat.eq_one_of_dvd_coprimes
          (Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hNp)) ?_
          (Subgroup.orderOf_dvd_natCard N hxN)
        rw [← hP'c]; exact Subgroup.orderOf_dvd_natCard _ hx
      refine h1 p hp hπ P' ?_ ?_ hP'c
      · intro a ha b hb
        have h3 : a * b * (b * a)⁻¹ = 1 := by
          refine hP'N _ (mul_mem (mul_mem ha hb) (inv_mem (mul_mem hb ha))) ?_
          rw [← hfk, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
            hE1 _ (hP'E a ha) _ (hP'E b hb), mul_inv_cancel]
        exact mul_inv_eq_one.mp h3
      · intro a ha
        refine hP'N _ (pow_mem ha p) ?_
        rw [← hfk, MonoidHom.mem_ker, map_pow]
        exact hE2 _ (hP'E a ha)
  have hc := Fit57.five7 (G ⧸ N) hoddQ hsolQ F hFn hFnil hFmax hrank
  intro r hr hπ hd
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨P, hP⟩ := h2 r hr hπ
  obtain ⟨O, hOn, -, hOp, -, hO2⟩ := Uq.oq F hFn hFnil r hr
  have hPN : (P : Subgroup G) ≤ N := by
    intro x hx
    obtain ⟨j, hj⟩ := P.isPGroup' ⟨x, hx⟩
    have hj' : x ^ r ^ j = 1 := congrArg Subtype.val hj
    have h3 : f x ∈ commutator (G ⧸ N) := by
      have h4 : (commutator G).map f ≤ commutator (G ⧸ N) := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact h4 ⟨x, hP hx, rfl⟩
    have h5 := hO2 (f x) (hc h3) ⟨j, by rw [← map_pow, hj', map_one]⟩
    rw [hO r hr hπ O hOn hOp, Subgroup.mem_bot, ← MonoidHom.mem_ker, hfk] at h5
    exact h5
  exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hPN))

/-- **Theorem 10.2 (a).** -/
theorem hallA :
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ M : Subgroup S, IsCoatom M → ∃ N ≤ M, M ≤ normalizer (N : Set S) ∧
    (Nat.card N).Coprime (N.relIndex M) ∧
    (∀ r, r.Prime → r ∣ Nat.card N → ∃ A ≤ N, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ a ∈ A, a ^ r = 1) ∧ r ^ 3 ≤ Nat.card A) ∧
    ∀ r, r.Prime → ∀ A ≤ M, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ r = 1) →
      r ^ 3 ≤ Nat.card A → r ∣ Nat.card N := by
  intro S _ _ _ hodd hsol hloc hnn huniq M hM
  classical
  let π : ℕ → Prop := fun r => ∃ A ≤ M, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
    (∀ a ∈ A, a ^ r = 1) ∧ r ^ 3 ≤ Nat.card A
  have hpg : ∀ (r : ℕ) (A : Subgroup S), (∀ a ∈ A, a ^ r = 1) → IsPGroup r A :=
    fun r A h a => ⟨1, by rw [pow_one]; exact Subtype.ext (h a a.2)⟩
  obtain ⟨N0, hNn, hNπ, hNi⟩ := hall M (hsol M hM.1)
    (hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)) π (by
    intro r hr hπ E h1 h2 h3
    refine hπ ⟨E.map M.subtype, Subgroup.map_subtype_le _, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg Subtype.val (h1 a ha b hb)
    · rintro _ ⟨a, ha, rfl⟩
      exact congrArg Subtype.val (h2 a ha)
    · rw [Subgroup.card_map_of_injective M.subtype_injective, h3]) (by
    rintro r hr ⟨A, hAM, h1, h2, h3⟩
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨P, hP⟩ := ((hpg r A h2).comap_of_injective M.subtype
      M.subtype_injective).exists_le_sylow
    refine ⟨P, ?_⟩
    let Q := (P : Subgroup M).map M.subtype
    have hQM : Q ≤ M := Subgroup.map_subtype_le _
    have hAQ : A ≤ Q := fun x hx => ⟨⟨x, hAM hx⟩, hP hx, rfl⟩
    have hQs : Q.subgroupOf M = P := Subgroup.comap_map_eq_self_of_injective M.subtype_injective _
    have hr1 : 1 < r ^ 3 := Nat.one_lt_pow (by norm_num) hr.one_lt
    have hNt : normalizer (Q : Set S) ≠ ⊤ := by
      intro h
      have hn : Q.Normal := Subgroup.normalizer_eq_top_iff.mp h
      rcases hn.eq_bot_or_eq_top with h | h
      · have h4 := Subgroup.card_le_of_le hAQ
        rw [h, Subgroup.card_bot] at h4
        omega
      · exact hM.1 (top_le_iff.mp (h ▸ hQM))
    obtain ⟨L, hL, hNL⟩ := (eq_top_or_exists_le_coatom (normalizer (Q : Set S))).resolve_left hNt
    obtain ⟨M0, -, hu⟩ := huniq r r A A hr hr h1 h2 h3 h1 h2
      ((Nat.pow_le_pow_right hr.pos (by norm_num)).trans h3)
      fun a ha => Subgroup.mem_centralizer_iff.mpr fun b hb => h1 b hb a ha
    have e1 := hu L ⟨hL, hAQ.trans (Subgroup.le_normalizer.trans hNL)⟩
    have e2 := hu M ⟨hM, hAM⟩
    have h5 := focal S hodd hsol hloc hnn huniq M Q r hM hr hQM (P.isPGroup'.map _) (by
      change ¬ r ∣ (Q.subgroupOf M).index
      rw [hQs]; exact P.not_dvd_index) (by rw [e2, ← e1]; exact hNL)
    rw [← Subgroup.map_subtype_commutator] at h5
    exact (Subgroup.map_le_map_iff_of_injective M.subtype_injective).mp h5)
  have hc : Nat.card (N0.map M.subtype) = Nat.card N0 :=
    Subgroup.card_map_of_injective M.subtype_injective
  have hs : (N0.map M.subtype).subgroupOf M = N0 :=
    Subgroup.comap_map_eq_self_of_injective M.subtype_injective _
  have hmem : ∀ r, r.Prime → ∀ A ≤ M, (∀ a ∈ A, a ^ r = 1) → ¬ r ∣ N0.index →
      A ≤ N0.map M.subtype := by
    intro r hr A hAM h2 hi x hx
    have h4 : (QuotientGroup.mk' N0) ⟨x, hAM hx⟩ = 1 := by
      apply orderOf_eq_one_iff.mp
      refine Nat.eq_one_of_dvd_coprimes ((Nat.Prime.coprime_iff_not_dvd hr).mpr hi)
        (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_natCard _)
      rw [← map_pow]
      have h5 : (⟨x, hAM hx⟩ : M) ^ r = 1 := Subtype.ext (h2 x hx)
      rw [h5, map_one]
    exact ⟨⟨x, hAM hx⟩, (QuotientGroup.eq_one_iff _).mp h4, rfl⟩
  refine ⟨N0.map M.subtype, Subgroup.map_subtype_le _, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [Subgroup.mem_normalizer_iff]
    have key : ∀ g ∈ M, ∀ y ∈ N0.map M.subtype, g * y * g⁻¹ ∈ N0.map M.subtype := by
      rintro g hg _ ⟨y, hy, rfl⟩
      exact ⟨_, hNn.conj_mem y hy ⟨g, hg⟩, rfl⟩
    intro y
    refine ⟨key m hm y, fun hy => ?_⟩
    have h3 := key m⁻¹ (inv_mem hm) _ hy
    convert h3 using 1
    group
  · rw [hc]
    change (Nat.card N0).Coprime ((N0.map M.subtype).subgroupOf M).index
    rw [hs]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun r hr h1 h2 => ?_)
    exact hNi r hr (hNπ r hr h2) h1
  · intro r hr hd
    rw [hc] at hd
    obtain ⟨A, hAM, h1, h2, h3⟩ := hNπ r hr hd
    exact ⟨A, hmem r hr A hAM h2 (hNi r hr ⟨A, hAM, h1, h2, h3⟩), h1, h2, h3⟩
  · intro r hr A hAM h1 h2 h3
    have hA := hmem r hr A hAM h2 (hNi r hr ⟨A, hAM, h1, h2, h3⟩)
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hpg r A h2)
    refine dvd_trans ?_ (Subgroup.card_dvd_of_le hA)
    rw [hn]
    refine dvd_pow_self r ?_
    rintro rfl
    have := Nat.one_lt_pow (n := 3) (by norm_num) hr.one_lt
    rw [hn, pow_zero] at h3
    omega

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1.hallA
