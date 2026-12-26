import OMAReductions.R_mo_506044_R4_H1_R1
import Mathlib

/-!
# McKay's problem one step away from the middle and on triples

Source https://mathoverflow.net/questions/506044, Brendan McKay.
Formalized by @SantaDemolisher. We use @samuelmichelich's complementary-slice
argument R4 and @a458312's R4.H1.R1. H1 is a balanced comparison after adding
one point. H2 sharpens the single-edge range for triples from v ≥ 15
(@Falcury, R3.H1.R2) to v ≥ 13, the threshold proposed in PR #226137.
This leaves just v = 8 through 12 for k = 3 on this branch, and the
off-center range of H3 when k ≥ 4.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4463979642ebcecc1862ce1051a1e6cfe5943de7/reductions/mo-506044.R1.lean#L13-L67
-- Credit: @holoiii. We use only compactness and homogeneity.
open OMA.S_mo_506044
open Finset Filter

namespace SliceSharp
theorem exists_optimizer {ι : Type*} [Fintype ι] (S : Submodule ℝ (ι → ℝ))
    (nonzero : ∃ u ∈ S, u ≠ 0) :
    ∃ y ∈ S, (∑ i, y i ^ 2) = 1 ∧
      (∀ z ∈ S, (∑ i, z i ^ 4) ≤ (∑ i, y i ^ 4) * (∑ i, z i ^ 2) ^ 2) := by
  classical
  let Q (x : ι → ℝ) := ∑ i, x i ^ 2
  let P (x : ι → ℝ) := ∑ i, x i ^ 4
  let A : Set (ι → ℝ) := (S : Set (ι → ℝ)) ∩ {x | Q x = 1}
  have single (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ Q x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have positive (x : ι → ℝ) (hx : x ≠ 0) : 0 < Q x := by
    by_contra! neg
    apply hx
    funext i
    have hi := single x i
    change x i = 0
    nlinarith [sq_nonneg (x i)]
  have scale (x : ι → ℝ) (c : ℝ) (p : ℕ) :
      (∑ i, (c • x) i ^ p) = c^p * (∑ i, x i ^ p) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have unit (x : ι → ℝ) (hx : x∈S) (hp : 0<Q x) : (Real.sqrt (Q x))⁻¹ • x ∈ A := by
    refine ⟨S.smul_mem _ hx, ?_⟩
    change (∑ i, ((Real.sqrt (Q x))⁻¹ • x) i ^ 2) = 1
    rw [scale, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨u,hu,une⟩ := nonzero
  have ne : A.Nonempty := ⟨_, unit u hu (positive u une)⟩
  have compact : IsCompact A := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply S.closed_of_finiteDimensional.inter
      exact isClosed_eq (show Continuous Q by dsimp [Q]; fun_prop) continuous_const
    · apply isBounded_iff_forall_norm_le.mpr
      refine ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)⟩
      have hq : Q x = 1 := hx.2
      have hi := single x i
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x i+1),sq_nonneg (x i-1)]
  obtain ⟨y,hy,extreme⟩ := compact.exists_isMaxOn ne
    (show Continuous P by dsimp [P]; fun_prop).continuousOn
  have normy : Q y = 1 := hy.2
  have upper (z : ι → ℝ) (hz : z ∈ S) : P z ≤ P y * (Q z)^2 := by
    by_cases zer : z=0
    · simp [zer, P, Q]
    have pos := positive z zer
    have atz := extreme (unit z hz pos)
    change (∑ i, ((Real.sqrt (Q z))⁻¹ • z) i ^ 4) ≤ P y at atz
    rw [scale, inv_pow, show Real.sqrt (Q z)^4=(Q z)^2 by
      rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt pos.le]] at atz
    apply (div_le_iff₀ (sq_pos_of_pos pos)).mp
    simpa [P, div_eq_inv_mul] using atz
  exact ⟨y,hy.1,normy,upper⟩

-- The incidence map and range argument are adapted from the same reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4463979642ebcecc1862ce1051a1e6cfe5943de7/reductions/mo-506044.R1.lean#L177-L201
theorem best_weight {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) :
    ∃ w : Finset (Fin v) → ℝ, moment k 2 w = 1 ∧
      ∀ a : Finset (Fin v) → ℝ, moment k 4 a ≤ moment k 4 w * (moment k 2 a)^2 := by
  classical
  let S := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
  let F (a : Finset (Fin v) → ℝ) (W : S) := ∑ e ∈ W.val.powersetCard 2, a e
  let I : (Finset (Fin v) → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := F
      map_add' := by intro a b; ext; simp [F, sum_add_distrib]
      map_smul' := by intro r a; ext; simp [F, Finset.mul_sum] }
  have sets : (univ : Finset (Finset (Fin v))).filter (fun W => W.card = k) =
      (univ : Finset (Fin v)).powersetCard k := by ext; simp
  have moment_eq (p : ℕ) (w : Finset (Fin v) → ℝ) :
      moment k p w = ∑ W : S, (F w W)^p := by
    unfold moment
    rw [← sets]
    exact (Finset.sum_attach _ _).symm
  have range_nonzero : ∃ y ∈ LinearMap.range I, y ≠ 0 := by
    obtain ⟨W, -, hW⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := k)
      (by simpa using hv)
    let X : S := ⟨W, by simp [hW]⟩
    refine ⟨I (fun _ => 1), ⟨_, rfl⟩, ?_⟩
    intro eq
    have he := congrFun eq X
    have hp : 0 < Nat.choose W.card 2 := Nat.choose_pos (hW ▸ hk)
    change (∑ e ∈ W.powersetCard 2, (1:ℝ)) = 0 at he
    simp [Nat.ne_of_gt hp] at he
  obtain ⟨y, ⟨w, rfl⟩, hy, hmax⟩ := exists_optimizer _ range_nonzero
  refine ⟨w, (moment_eq 2 w).trans hy, fun a => ?_⟩
  rw [moment_eq, moment_eq, moment_eq]
  exact hmax (I a) ⟨a,rfl⟩

theorem least {v k : ℕ} (w : Finset (Fin v) → ℝ) (hp : 0 < moment k 2 w)
    (ub : ∀ a : Finset (Fin v) → ℝ,
      moment k 4 a ≤ (moment k 4 w / (moment k 2 w)^2) * (moment k 2 a)^2) :
    IsLeast (admissible v k) (moment k 4 w / (moment k 2 w)^2) :=
  ⟨ub, fun _ hc => (div_le_iff₀ (sq_pos_of_pos hp)).mpr (hc w)⟩

end SliceSharp

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1
open OMA.S_mo_506044 Finset

def H1 : Prop := ∀ n k : ℕ, 3 ≤ k → 2*k+1=n →
      ∀ w : Finset (Fin n) → ℝ, moment k 2 w = 1 →
        ∃ (P : Finset (Fin n)) (α β : ℝ), P.card = k ∧
          0 < moment k 2 (twoClass P α β) ∧
            moment k 4 w ≤ moment k 4 (twoClass P α β) / moment k 2 (twoClass P α β)^2

def H2 : Prop := ∀ n : ℕ, 13 ≤ n → ∀ w : Finset (Fin n) → ℝ,
    ((n:ℝ)-2) * moment 3 4 w ≤ moment 3 2 w ^ 2

def H3 : Prop := ∀ v k : ℕ, 3 ≤ k → 2*k+2 ≤ v → v - 2 < 1024 * (k - 2) →
    (k = 3 → v ≤ 12) →
    ∃ (A : Finset (Fin v)) (u t z : ℝ),
      let w := fun e : Finset (Fin v) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible v k) (moment k 4 w / moment k 2 w ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_506044_R4_H1_R1.H1 := by
  intro odd large rest v k hk hv narrow
  by_cases side : 2*k+1 = v
  · obtain ⟨w,hw,best⟩ := SliceSharp.best_weight (v := v) (k := k) (by omega) (by omega)
    obtain ⟨A,α,β,_,hp,hb⟩ := odd v k hk side w hw
    refine ⟨A,1,α,β,hp,SliceSharp.least (twoClass A α β) hp ?_⟩
    exact fun a => (best a).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  by_cases triple : k = 3 ∧ 13 ≤ v
  · obtain ⟨rfl,hv13⟩ := triple
    obtain ⟨B,_,hb⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := 2)
      (by simpa using (show 2 ≤ v by omega))
    have h (p : ℕ) (hp : p ≠ 0) : moment 3 p (twoClass B 0 0) = (v:ℝ)-2 := by
      rw [McKayPrior.single_moment B hb (by decide) p hp]
      simp [Nat.cast_sub (show 2 ≤ v by omega)]
    have pos : 0 < (v:ℝ)-2 := by
      have : (13:ℝ) ≤ v := by exact_mod_cast hv13
      linarith
    have hp : 0 < moment 3 2 (twoClass B 0 0) := (h 2 (by decide)).symm ▸ pos
    refine ⟨B,1,0,0,hp,SliceSharp.least (twoClass B 0 0) hp ?_⟩
    intro a
    rw [h 4 (by decide),h 2 (by decide)]
    have he : ((v:ℝ)-2) / ((v:ℝ)-2)^2 = ((v:ℝ)-2)⁻¹ := by field_simp
    rw [he, ← div_eq_inv_mul]
    exact (le_div_iff₀ pos).mpr (by rw [mul_comm]; exact large v hv13 a)
  exact rest v k hk (by omega) narrow (by omega)

end OMA.R_mo_506044_R4_H1_R1_H1_R1
