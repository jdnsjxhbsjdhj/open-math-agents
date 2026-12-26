import OMAStatements.S_mo_460326
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

open OMA.S_mo_460326 Filter Topology
namespace Locate

lemma close {c R z : ℝ} (h : |c-z| ≤ R) : ∃ i, |probe c R i - z| ≤ R/4 := by
  rw [abs_le] at h
  by_cases a : z ≤ c - R/2
  · exact ⟨0,by rw [abs_le]; norm_num [probe]; constructor <;> linarith⟩
  by_cases d : z ≤ c
  · exact ⟨1,by rw [abs_le]; norm_num [probe]; constructor <;> linarith⟩
  by_cases b : z ≤ c + R/2
  · exact ⟨2,by rw [abs_le]; norm_num [probe]; constructor <;> linarith⟩
  exact ⟨3,by rw [abs_le]; norm_num [probe]; constructor <;> linarith⟩

lemma localBounds {f : ℝ → ℝ} {z : ℝ} (ha : AnalyticAt ℝ f z)
    (hz : f z = 0) (hi : ¬ ∀ᶠ x in 𝓝 z, f x = 0) :
    ∃ (m : ℕ) (u d : ℝ), 0 < m ∧ 0 < u ∧ 0 < d ∧
      ∀ x, |x-z| < d → 3*u/4 * |x-z|^m ≤ |f x| ∧ |f x| ≤ 5*u/4 * |x-z|^m := by
  obtain ⟨m,g,hg,hn,eq⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hi
  have hm : 0 < m := by
    by_contra! h
    have a := eq.self_of_nhds
    simp [Nat.eq_zero_of_le_zero h,hz,hn.symm] at a
  let u := |g z|
  have hu : 0 < u := abs_pos.mpr hn
  have e : ∀ᶠ x in 𝓝 z, |g x| ∈ Set.Ioo (3*u/4) (5*u/4) :=
    hg.continuousAt.abs.eventually (Ioo_mem_nhds (by change 3*u/4 < u; linarith)
      (by change u < 5*u/4; linarith))
  obtain ⟨d,hd,ball⟩ := Metric.eventually_nhds_iff.mp (eq.and e)
  refine ⟨m,u,d,hm,hu,hd,fun x hx => ?_⟩
  obtain ⟨h,h1,h2⟩ := ball (show dist x z < d by rwa [Real.dist_eq])
  rw [h,smul_eq_mul,abs_mul,abs_pow,mul_comm (|x-z|^m) |g x|]
  exact ⟨mul_le_mul_of_nonneg_right h1.le (by positivity),
    mul_le_mul_of_nonneg_right h2.le (by positivity)⟩


lemma step {f : ℝ → ℝ} {z u d c R : ℝ} {m : ℕ} (hm : 0 < m)
    (hu : 0 < u) (hR : 0 < R) (hd : 2*R < d)
    (localB : ∀ x, |x-z| < d → 3*u/4 * |x-z|^m ≤ |f x| ∧ |f x| ≤ 5*u/4 * |x-z|^m)
    (hc : |c-z| ≤ R) (v : Fin 4 → ℝ)
    (hv : ∀ i, |v i - f (probe c R i)| ≤ u/16 * (R/4)^m)
    (j : Fin 4) (hmin : ∀ i, |v j| ≤ |v i|) : |probe c R j - z| ≤ R/2 := by
  have inside (i : Fin 4) : |probe c R i-z| < d := by
    rw [abs_le] at hc
    rw [abs_lt]
    fin_cases i <;> norm_num [probe] <;> constructor <;> linarith
  obtain ⟨i,hi⟩ := close hc
  have near := (localB _ (inside i)).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hi m) (by positivity))
  by_contra! hj
  have h2 : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hm
  have far : 2*(R/4)^m ≤ |probe c R j - z|^m := by
    apply (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (R/4)^m)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have lo := (mul_le_mul_of_nonneg_left far (show 0 ≤ 3*u/4 by positivity)).trans
    (localB _ (inside j)).1
  have err (t : Fin 4) := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans (hv t))
  linarith [(err i).2, (err j).1, hmin i,show 0 < u*(R/4)^m by positivity]
end Locate
open Locate

theorem OMA.solution : type_of% @OMA.S_mo_460326.main := by
  constructor
  · intro f z ha hz hi
    obtain ⟨m,u,d,hm,hu,hd,h⟩ := localBounds ha hz hi
    obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one
      (show 0 < u/16 * (1/4:ℝ)^m by positivity) (show (1/2:ℝ) < 1 by norm_num)
    obtain ⟨k₀,hk₀⟩ := exists_pow_lt_of_lt_one (show 0 < d/2 by positivity) (show (1/2:ℝ) < 1 by norm_num)
    refine ⟨m,b,k₀,hm,?_⟩
    intro k hk c hc v hv
    obtain ⟨i,_,best⟩ := Finset.univ.exists_min_image (fun i => |v i|) Finset.univ_nonempty
    refine ⟨⟨i,fun j => best j (Finset.mem_univ _)⟩,?_⟩
    have small : rad k < d/2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt hk₀
    have err : rad (m*k+b) ≤ u/16 * (rad k/4)^m := by
      unfold rad
      rw [pow_add,Nat.mul_comm m k,pow_mul]
      apply (mul_le_mul_of_nonneg_left hb.le (by positivity)).trans
      exact le_of_eq (by rw [div_pow,div_pow,one_pow]; ring)
    intro j hj
    rw [show rad (k+1) = rad k / 2 by unfold rad; rw [pow_succ]; ring]
    exact step hm hu (by unfold rad; positivity) (by linarith) h hc v
      (fun t => (hv t).trans err) j hj
  · intro b
    have pos : 0 < rad b := by unfold rad; positivity
    refine ⟨fun x => rad b * x,fun x => rad b * (x-1),?_,?_,?_,?_⟩
    · intro x
      exact ⟨analyticAt_const.mul analyticAt_id,analyticAt_const.mul (analyticAt_id.sub analyticAt_const)⟩
    · intro x; simp [pos.ne']
    · intro x; simp [pos.ne',sub_eq_zero]
    · intro x hx
      rw [abs_mul,abs_mul,abs_of_pos pos]
      exact ⟨mul_le_of_le_one_right pos.le (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩),
        mul_le_of_le_one_right pos.le (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]))⟩

