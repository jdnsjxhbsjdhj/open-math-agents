import OMAReductions.R_mo_458772_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_458772_R1_H2

section WeylAlgebra

variable {D : Type} [DivisionRing D] [Algebra ℂ D]

private lemma comm_d_pow_x_succ {x d : D} (hcomm : d * x - x * d = 1) :
    ∀ i : ℕ, d * x ^ (i + 1) - x ^ (i + 1) * d = ((i + 1 : ℕ) : ℂ) • x ^ i
  | 0 => by
    simp [hcomm]
  | i + 1 => by
    have ih := comm_d_pow_x_succ hcomm i
    have hsplit :
        d * x ^ (i + 2) - x ^ (i + 2) * d =
          (d * x ^ (i + 1) - x ^ (i + 1) * d) * x + x ^ (i + 1) * (d * x - x * d) := by
      rw [pow_succ x (i + 1)]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hsplit, ih, hcomm, mul_one, smul_mul_assoc, ← pow_succ]
    have h1 : x ^ (i + 1) = (1 : ℂ) • x ^ (i + 1) := (one_smul ℂ _).symm
    conv_lhs => rhs; rw [h1]
    rw [← add_smul]
    push_cast
    rfl

private lemma comm_pow_d_x_succ {x d : D} (hcomm : d * x - x * d = 1) :
    ∀ j : ℕ, d ^ (j + 1) * x - x * d ^ (j + 1) = ((j + 1 : ℕ) : ℂ) • d ^ j
  | 0 => by
    simp [hcomm]
  | j + 1 => by
    have ih := comm_pow_d_x_succ hcomm j
    have hsplit :
        d ^ (j + 2) * x - x * d ^ (j + 2) =
          d * (d ^ (j + 1) * x - x * d ^ (j + 1)) + (d * x - x * d) * d ^ (j + 1) := by
      rw [pow_succ' d (j + 1)]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hsplit, ih, hcomm, one_mul, mul_smul_comm, ← pow_succ']
    have h1 : d ^ (j + 1) = (1 : ℂ) • d ^ (j + 1) := (one_smul ℂ _).symm
    conv_lhs => rhs; rw [h1]
    rw [← add_smul]
    push_cast
    rfl

private noncomputable def weylEval (x d : D) : ((ℕ × ℕ) →₀ ℂ) →ₗ[ℂ] D :=
  Finsupp.linearCombination ℂ (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2)

private lemma weylEval_single (x d : D) (i j : ℕ) (c : ℂ) :
    weylEval x d (Finsupp.single (i, j) c) = c • (x ^ i * d ^ j) := by
  simp [weylEval]

private noncomputable def shiftX : ((ℕ × ℕ) →₀ ℂ) →ₗ[ℂ] ((ℕ × ℕ) →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun p : ℕ × ℕ =>
    match p.1 with
    | 0 => 0
    | k + 1 => Finsupp.single (k, p.2) ((k + 1 : ℕ) : ℂ))

private noncomputable def shiftD : ((ℕ × ℕ) →₀ ℂ) →ₗ[ℂ] ((ℕ × ℕ) →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun p : ℕ × ℕ =>
    match p.2 with
    | 0 => 0
    | k + 1 => Finsupp.single (p.1, k) ((k + 1 : ℕ) : ℂ))

private lemma shiftX_apply (f : (ℕ × ℕ) →₀ ℂ) (i j : ℕ) :
    shiftX f (i, j) = f (i + 1, j) * ((i + 1 : ℕ) : ℂ) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, Finsupp.add_apply, ih₁, ih₂, add_mul]
  | single p c =>
    rcases p with ⟨a, b⟩
    cases a with
    | zero =>
      simp [shiftX]
    | succ k =>
      simp only [shiftX, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply, Prod.mk.injEq, Nat.succ.injEq]
      split_ifs with h
      · rw [h.1]
      · simp

private lemma shiftD_apply (f : (ℕ × ℕ) →₀ ℂ) (i j : ℕ) :
    shiftD f (i, j) = f (i, j + 1) * ((j + 1 : ℕ) : ℂ) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, Finsupp.add_apply, ih₁, ih₂, add_mul]
  | single p c =>
    rcases p with ⟨a, b⟩
    cases b with
    | zero =>
      simp [shiftD]
    | succ k =>
      simp only [shiftD, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply, Prod.mk.injEq, Nat.succ.injEq]
      split_ifs with h
      · rw [h.2]
      · simp

private lemma weylEval_shiftX {x d : D} (hcomm : d * x - x * d = 1) (f : (ℕ × ℕ) →₀ ℂ) :
    weylEval x d (shiftX f) = d * weylEval x d f - weylEval x d f * d := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, add_mul, ih₁, ih₂]
    abel
  | single p c =>
    rcases p with ⟨a, b⟩
    cases a with
    | zero =>
      simp only [shiftX, Finsupp.linearCombination_single, smul_zero, map_zero, weylEval_single,
        pow_zero, one_mul, mul_smul_comm, smul_mul_assoc]
      rw [← smul_sub, ← pow_succ', ← pow_succ, sub_self, smul_zero]
    | succ k =>
      simp only [shiftX, Finsupp.linearCombination_single, map_smul, weylEval_single]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1
      have hsub : d * (x ^ (k + 1) * d ^ b) - (x ^ (k + 1) * d ^ b) * d =
          (d * x ^ (k + 1) - x ^ (k + 1) * d) * d ^ b := by
        have hcomm_d : d ^ b * d = d * d ^ b := (Commute.pow_self d b).eq
        rw [sub_mul, mul_assoc d (x ^ (k + 1)) (d ^ b),
          mul_assoc (x ^ (k + 1)) (d ^ b) d, hcomm_d, mul_assoc (x ^ (k + 1)) d (d ^ b)]
      rw [hsub, comm_d_pow_x_succ hcomm k, smul_mul_assoc]

private lemma weylEval_shiftD {x d : D} (hcomm : d * x - x * d = 1) (f : (ℕ × ℕ) →₀ ℂ) :
    weylEval x d (shiftD f) = weylEval x d f * x - x * weylEval x d f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, add_mul, ih₁, ih₂]
    abel
  | single p c =>
    rcases p with ⟨a, b⟩
    cases b with
    | zero =>
      simp only [shiftD, Finsupp.linearCombination_single, smul_zero, map_zero, weylEval_single,
        pow_zero, mul_one, mul_smul_comm, smul_mul_assoc]
      rw [← smul_sub, ← pow_succ, ← pow_succ', sub_self, smul_zero]
    | succ k =>
      simp only [shiftD, Finsupp.linearCombination_single, map_smul, weylEval_single]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1
      have hsub : (x ^ a * d ^ (k + 1)) * x - x * (x ^ a * d ^ (k + 1)) =
          x ^ a * (d ^ (k + 1) * x - x * d ^ (k + 1)) := by
        have hcomm_x : x * x ^ a = x ^ a * x := (Commute.self_pow x a).eq
        rw [mul_sub, mul_assoc (x ^ a) (d ^ (k + 1)) x,
          ← mul_assoc x (x ^ a) (d ^ (k + 1)), hcomm_x, mul_assoc (x ^ a) x (d ^ (k + 1))]
      rw [hsub, comm_pow_d_x_succ hcomm k, mul_smul_comm]

private def totalDeg (f : (ℕ × ℕ) →₀ ℂ) : ℕ :=
  f.support.sup (fun p => p.1 + p.2)

private lemma eq_single_zero_of_totalDeg_eq_zero {f : (ℕ × ℕ) →₀ ℂ} (h0 : totalDeg f = 0) :
    f = Finsupp.single (0, 0) (f (0, 0)) := by
  ext ⟨i, j⟩
  by_cases hij : (i, j) = (0, 0)
  · rw [hij, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hij]
    by_contra hne
    have hmem : (i, j) ∈ f.support := Finsupp.mem_support_iff.mpr hne
    have hle : i + j ≤ totalDeg f := Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hmem
    rw [h0] at hle
    exact hij (Prod.ext (by omega) (by omega))

private lemma totalDeg_eq_zero_of_shifts_eq_zero {f : (ℕ × ℕ) →₀ ℂ}
    (hx : shiftX f = 0) (hd : shiftD f = 0) : totalDeg f = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  rintro ⟨i, j⟩ hmem
  have hne : f (i, j) ≠ 0 := Finsupp.mem_support_iff.mp hmem
  have hi : i = 0 := by
    cases i with
    | zero => rfl
    | succ k =>
      have h0 : shiftX f (k, j) = 0 := by rw [hx]; rfl
      rw [shiftX_apply] at h0
      have hcast : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact absurd ((mul_eq_zero.mp h0).resolve_right hcast) hne
  have hj : j = 0 := by
    cases j with
    | zero => rfl
    | succ k =>
      have h0 : shiftD f (i, k) = 0 := by rw [hd]; rfl
      rw [shiftD_apply] at h0
      have hcast : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact absurd ((mul_eq_zero.mp h0).resolve_right hcast) hne
  omega

private lemma totalDeg_shiftX_lt {f : (ℕ × ℕ) →₀ ℂ} (hpos : 0 < totalDeg f) :
    totalDeg (shiftX f) < totalDeg f := by
  have hle : totalDeg (shiftX f) ≤ totalDeg f - 1 := by
    apply Finset.sup_le
    rintro ⟨i, j⟩ hmem
    have hne : shiftX f (i, j) ≠ 0 := Finsupp.mem_support_iff.mp hmem
    rw [shiftX_apply] at hne
    have hmem' : (i + 1, j) ∈ f.support :=
      Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hle' : (i + 1) + j ≤ totalDeg f :=
      Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hmem'
    omega
  omega

private lemma totalDeg_shiftD_lt {f : (ℕ × ℕ) →₀ ℂ} (hpos : 0 < totalDeg f) :
    totalDeg (shiftD f) < totalDeg f := by
  have hle : totalDeg (shiftD f) ≤ totalDeg f - 1 := by
    apply Finset.sup_le
    rintro ⟨i, j⟩ hmem
    have hne : shiftD f (i, j) ≠ 0 := Finsupp.mem_support_iff.mp hmem
    rw [shiftD_apply] at hne
    have hmem' : (i, j + 1) ∈ f.support :=
      Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hle' : i + (j + 1) ≤ totalDeg f :=
      Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hmem'
    omega
  omega

private lemma weylEval_eq_zero_imp {x d : D} (hcomm : d * x - x * d = 1) :
    ∀ (N : ℕ) (f : (ℕ × ℕ) →₀ ℂ), totalDeg f ≤ N → weylEval x d f = 0 → f = 0
  | 0, f, hdeg, hval => by
    have h0 : totalDeg f = 0 := Nat.eq_zero_of_le_zero hdeg
    have hf : f = Finsupp.single (0, 0) (f (0, 0)) := eq_single_zero_of_totalDeg_eq_zero h0
    rw [hf, weylEval_single, pow_zero, pow_zero, mul_one, ← Algebra.algebraMap_eq_smul_one] at hval
    have hc0 : f (0, 0) = 0 := (RingHom.injective (algebraMap ℂ D)) (by simpa using hval)
    rw [hf, hc0, Finsupp.single_zero]
  | N + 1, f, hdeg, hval => by
    by_cases hpos : 0 < totalDeg f
    · have hdx : shiftX f = 0 := by
        apply weylEval_eq_zero_imp hcomm N (shiftX f)
        · have := totalDeg_shiftX_lt hpos; omega
        · rw [weylEval_shiftX hcomm, hval, mul_zero, zero_mul, sub_self]
      have hdd : shiftD f = 0 := by
        apply weylEval_eq_zero_imp hcomm N (shiftD f)
        · have := totalDeg_shiftD_lt hpos; omega
        · rw [weylEval_shiftD hcomm, hval, mul_zero, zero_mul, sub_self]
      have h0 : totalDeg f = 0 := totalDeg_eq_zero_of_shifts_eq_zero hdx hdd
      omega
    · exact weylEval_eq_zero_imp hcomm 0 f (by omega) hval

private lemma mem_range_weylEval_of_mem_adjoin {x d : D} (hcomm : d * x - x * d = 1)
    {a : D} (ha : a ∈ Algebra.adjoin ℂ ({x, d} : Set D)) :
    a ∈ LinearMap.range (weylEval x d) := by
  let S : Submodule ℂ D := LinearMap.range (weylEval x d)
  let T : Subalgebra ℂ D :=
    { carrier := {u : D | ∀ s ∈ S, u * s ∈ S}
      mul_mem' := fun hu hv s hs => by
        rw [mul_assoc]
        exact hu _ (hv _ hs)
      one_mem' := fun s hs => by
        rw [one_mul]
        exact hs
      add_mem' := fun hu hv s hs => by
        rw [add_mul]
        exact S.add_mem (hu _ hs) (hv _ hs)
      zero_mem' := fun s _ => by
        rw [zero_mul]
        exact S.zero_mem
      algebraMap_mem' := fun c s hs => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact S.smul_mem c hs }
  have hxT : x ∈ T := by
    intro s hs
    obtain ⟨f, rfl⟩ := hs
    induction f using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero, mul_zero]
      exact S.zero_mem
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [map_add, mul_add]
      exact S.add_mem ih₁ ih₂
    | single p c =>
      rcases p with ⟨i, j⟩
      refine ⟨Finsupp.single (i + 1, j) c, ?_⟩
      simp only [weylEval_single, mul_smul_comm, ← mul_assoc, ← pow_succ']
  have hdT : d ∈ T := by
    intro s hs
    obtain ⟨f, rfl⟩ := hs
    induction f using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero, mul_zero]
      exact S.zero_mem
    | add f₁ f₂ ih₁ ih₂ =>
      simp only [map_add, mul_add]
      exact S.add_mem ih₁ ih₂
    | single p c =>
      rcases p with ⟨i, j⟩
      cases i with
      | zero =>
        refine ⟨Finsupp.single (0, j + 1) c, ?_⟩
        simp only [weylEval_single, pow_zero, one_mul, mul_smul_comm, ← pow_succ']
      | succ k =>
        have hstep : d * (x ^ (k + 1) * d ^ j) =
            ((k + 1 : ℕ) : ℂ) • (x ^ k * d ^ j) + x ^ (k + 1) * d ^ (j + 1) := by
          have h1 := comm_d_pow_x_succ hcomm k
          have h2 : d * x ^ (k + 1) = ((k + 1 : ℕ) : ℂ) • x ^ k + x ^ (k + 1) * d := by
            rw [← h1]
            abel
          rw [← mul_assoc, h2, add_mul, smul_mul_assoc, mul_assoc, ← pow_succ']
        rw [weylEval_single, mul_smul_comm, hstep]
        refine S.smul_mem c (S.add_mem ?_ ?_)
        · exact ⟨Finsupp.single (k, j) ((k + 1 : ℕ) : ℂ), weylEval_single x d k j _⟩
        · exact ⟨Finsupp.single (k + 1, j + 1) 1, by simp [weylEval_single]⟩
  have hle : Algebra.adjoin ℂ ({x, d} : Set D) ≤ T := by
    apply Algebra.adjoin_le
    intro u hu
    rcases hu with rfl | rfl
    · exact hxT
    · exact hdT
  have h1S : (1 : D) ∈ S := ⟨Finsupp.single (0, 0) 1, by simp [weylEval_single]⟩
  have ha1 : a * 1 ∈ S := hle ha 1 h1S
  rwa [mul_one] at ha1

private lemma center_eq_scalars
    (hD : OMA.S_mo_458772.IsFirstWeylDivisionAlgebra D)
    {z : D} (hz : ∀ w : D, z * w = w * z) :
    ∃ l : ℂ, z = algebraMap ℂ D l := by
  classical
  obtain ⟨x, d, hcomm, hfrac⟩ := hD
  obtain ⟨a, ha, b, hb, hbne, hzab⟩ := hfrac z
  obtain ⟨f₀, hf₀⟩ := mem_range_weylEval_of_mem_adjoin hcomm ha
  obtain ⟨g₀, hg₀⟩ := mem_range_weylEval_of_mem_adjoin hcomm hb
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hg₀
    exact hbne hg₀.symm
  have hzb : z * weylEval x d g₀ = weylEval x d f₀ := by
    rw [hg₀, hf₀, hzab, mul_assoc, inv_mul_cancel₀ hbne, mul_one]
  let P : ℕ → Prop := fun N =>
    ∃ f g : (ℕ × ℕ) →₀ ℂ, g ≠ 0 ∧ totalDeg g = N ∧ z * weylEval x d g = weylEval x d f
  have hP : ∃ N, P N := ⟨totalDeg g₀, f₀, g₀, hg₀_ne, rfl, hzb⟩
  let N := Nat.find hP
  obtain ⟨f, g, hg_ne, hg_deg, hzg⟩ := Nat.find_spec hP
  have hN0 : N = 0 := by
    by_contra hNne
    have hpos : 0 < totalDeg g := by omega
    by_cases hsx : shiftX g ≠ 0
    · have hlt : totalDeg (shiftX g) < Nat.find hP := by
        rw [← hg_deg]
        exact totalDeg_shiftX_lt hpos
      have hcomm_eq : z * weylEval x d (shiftX g) = weylEval x d (shiftX f) := by
        rw [weylEval_shiftX hcomm, weylEval_shiftX hcomm, mul_sub, ← mul_assoc, hz d,
          mul_assoc, hzg, ← mul_assoc, hzg]
      exact Nat.find_min hP hlt ⟨shiftX f, shiftX g, hsx, rfl, hcomm_eq⟩
    · push Not at hsx
      have hsd : shiftD g ≠ 0 := by
        intro hsd0
        have h0 := totalDeg_eq_zero_of_shifts_eq_zero hsx hsd0
        omega
      have hlt : totalDeg (shiftD g) < Nat.find hP := by
        rw [← hg_deg]
        exact totalDeg_shiftD_lt hpos
      have hcomm_eq : z * weylEval x d (shiftD g) = weylEval x d (shiftD f) := by
        rw [weylEval_shiftD hcomm, weylEval_shiftD hcomm, mul_sub, ← mul_assoc, hzg,
          ← mul_assoc, hz x, mul_assoc, hzg]
      exact Nat.find_min hP hlt ⟨shiftD f, shiftD g, hsd, rfl, hcomm_eq⟩
  have hg0 : totalDeg g = 0 := by omega
  have hg_single : g = Finsupp.single (0, 0) (g (0, 0)) :=
    eq_single_zero_of_totalDeg_eq_zero hg0
  set β : ℂ := g (0, 0)
  have hβ_ne : β ≠ 0 := by
    intro h0
    apply hg_ne
    rw [hg_single, h0, Finsupp.single_zero]
  have hwg : weylEval x d g = algebraMap ℂ D β := by
    rw [hg_single, weylEval_single, pow_zero, pow_zero, mul_one, Algebra.algebraMap_eq_smul_one]
  let h : (ℕ × ℕ) →₀ ℂ := β⁻¹ • f
  have hzh : z = weylEval x d h := by
    have h1 : z * algebraMap ℂ D β = weylEval x d f := by rwa [hwg] at hzg
    calc z = z * (algebraMap ℂ D β * algebraMap ℂ D β⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hβ_ne, map_one, mul_one]
      _ = (z * algebraMap ℂ D β) * algebraMap ℂ D β⁻¹ := by rw [mul_assoc]
      _ = weylEval x d f * algebraMap ℂ D β⁻¹ := by rw [h1]
      _ = algebraMap ℂ D β⁻¹ * weylEval x d f := (Algebra.commutes β⁻¹ _).symm
      _ = β⁻¹ • weylEval x d f := by rw [Algebra.smul_def]
      _ = weylEval x d h := by simp [h]
  have hshx : shiftX h = 0 := by
    apply weylEval_eq_zero_imp hcomm (totalDeg (shiftX h)) (shiftX h) le_rfl
    rw [weylEval_shiftX hcomm, ← hzh, ← hz d, sub_self]
  have hshd : shiftD h = 0 := by
    apply weylEval_eq_zero_imp hcomm (totalDeg (shiftD h)) (shiftD h) le_rfl
    rw [weylEval_shiftD hcomm, ← hzh, hz x, sub_self]
  have hh0 : totalDeg h = 0 := totalDeg_eq_zero_of_shifts_eq_zero hshx hshd
  have hh_single : h = Finsupp.single (0, 0) (h (0, 0)) :=
    eq_single_zero_of_totalDeg_eq_zero hh0
  have hwh : weylEval x d h = algebraMap ℂ D (h (0, 0)) := by
    calc weylEval x d h = weylEval x d (Finsupp.single (0, 0) (h (0, 0))) :=
          congrArg (weylEval x d) hh_single
      _ = h (0, 0) • (x ^ 0 * d ^ 0) := weylEval_single x d 0 0 (h (0, 0))
      _ = algebraMap ℂ D (h (0, 0)) := by
          rw [pow_zero, pow_zero, mul_one, Algebra.algebraMap_eq_smul_one]
  exact ⟨h (0, 0), hzh.trans hwh⟩

private lemma exists_eq_algebraMap_of_aeval_eq_zero {c : D} :
    ∀ (k : ℕ) (p : Polynomial ℂ),
      p.natDegree ≤ k → p ≠ 0 → Polynomial.aeval c p = 0 →
      ∃ α : ℂ, c = algebraMap ℂ D α
  | 0, p, hdeg, hpne, hpeval => by
    have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hcne : p.coeff 0 ≠ 0 := by
      intro hc0
      apply hpne
      rw [hpC, hc0, map_zero]
    rw [hpC, Polynomial.aeval_C] at hpeval
    exact absurd ((RingHom.injective (algebraMap ℂ D)) (by simpa using hpeval)) hcne
  | k + 1, p, hdeg, hpne, hpeval => by
    by_cases h0 : p.natDegree = 0
    · exact exists_eq_algebraMap_of_aeval_eq_zero 0 p (by omega) hpne hpeval
    · have hdeg_ne : p.degree ≠ 0 := by
        intro hd0
        exact h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0))
      obtain ⟨α, hroot⟩ := IsAlgClosed.exists_root p hdeg_ne
      obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hqne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hpq
        exact hpne hpq
      have hlin_ne : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero α
      have hqdeg : q.natDegree ≤ k := by
        have hmul : p.natDegree = (Polynomial.X - Polynomial.C α).natDegree + q.natDegree := by
          rw [hpq, Polynomial.natDegree_mul hlin_ne hqne]
        rw [Polynomial.natDegree_X_sub_C] at hmul
        omega
      have hmul_eval : (c - algebraMap ℂ D α) * Polynomial.aeval c q = 0 := by
        have h := congrArg (Polynomial.aeval c) hpq
        rw [hpeval, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h
        exact h.symm
      rcases mul_eq_zero.mp hmul_eval with hleft | hright
      · exact ⟨α, sub_eq_zero.mp hleft⟩
      · exact exists_eq_algebraMap_of_aeval_eq_zero k q hqdeg hqne hright

private lemma algEquiv_pow_inner {g : D ≃ₐ[ℂ] D} {c : D} (hc : c ≠ 0)
    (hinner : ∀ z : D, g z = c * z * c⁻¹) :
    ∀ k : ℕ, ∀ z : D, (g ^ k) z = c ^ k * z * (c ^ k)⁻¹
  | 0, z => by
    simp
  | k + 1, z => by
    have ih := algEquiv_pow_inner hc hinner k
    change ((g ^ k) * g) z = c ^ (k + 1) * z * (c ^ (k + 1))⁻¹
    rw [AlgEquiv.mul_apply, hinner, ih, pow_succ, mul_inv_rev]
    simp only [mul_assoc]

end WeylAlgebra

end OMA.P_mo_458772_R1_H2

theorem OMA.solution : OMA.R_mo_458772_R1.H2 := by
  intro D _ _ hD g n hn hgn ⟨c, hc, hinner⟩
  have hcn_comm : ∀ z : D, c ^ n * z = z * c ^ n := by
    intro z
    have hpow := OMA.P_mo_458772_R1_H2.algEquiv_pow_inner hc hinner n z
    rw [hgn] at hpow
    have h1 : z = c ^ n * z * (c ^ n)⁻¹ := hpow
    have hcn_ne : c ^ n ≠ 0 := pow_ne_zero n hc
    calc c ^ n * z = (c ^ n * z * (c ^ n)⁻¹) * c ^ n := by
          rw [mul_assoc, inv_mul_cancel₀ hcn_ne, mul_one]
      _ = z * c ^ n := by rw [← h1]
  obtain ⟨l, hcl⟩ := OMA.P_mo_458772_R1_H2.center_eq_scalars hD hcn_comm
  let p : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C l
  have hpne : p ≠ 0 := by
    intro hp0
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff n) hp0
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
      Polynomial.coeff_zero, show n ≠ 0 by omega, ↓reduceIte, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hpeval : Polynomial.aeval c p = 0 := by
    simp [p, hcl]
  obtain ⟨α, rfl⟩ :=
    OMA.P_mo_458772_R1_H2.exists_eq_algebraMap_of_aeval_eq_zero p.natDegree p le_rfl hpne hpeval
  ext z
  rw [hinner z]
  change algebraMap ℂ D α * z * (algebraMap ℂ D α)⁻¹ = z
  rw [Algebra.commutes α z, mul_assoc, mul_inv_cancel₀ hc, mul_one]
