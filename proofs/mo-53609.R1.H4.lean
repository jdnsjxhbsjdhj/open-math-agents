import OMAReductions.R_mo_53609_R1
import Mathlib

section

open Filter
open scoped Topology

private def dot {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∑ l, a l * b l

private noncomputable def eucNorm {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  Real.sqrt (dot a a)

private def flagRem {d k : ℕ} (v : Fin k → Fin d → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun l => y l - ∑ i, dot y (v i) * v i l

private def snocVec {d k : ℕ} (v : Fin k → Fin d → ℝ) (w : Fin d → ℝ) :
    Fin (k + 1) → Fin d → ℝ :=
  Fin.snoc (α := fun _ => Fin d → ℝ) v w

private lemma dot_comm {d : ℕ} (a b : Fin d → ℝ) : dot a b = dot b a := by
  simp only [dot, mul_comm]

private lemma dot_self_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ dot a a :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma eucNorm_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ eucNorm a :=
  Real.sqrt_nonneg _

private lemma eucNorm_sq {d : ℕ} (a : Fin d → ℝ) : eucNorm a ^ 2 = dot a a :=
  Real.sq_sqrt (dot_self_nonneg a)

private lemma dot_smul_left {d : ℕ} (c : ℝ) (a b : Fin d → ℝ) :
    dot (c • a) b = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma dot_smul_right {d : ℕ} (c : ℝ) (a b : Fin d → ℝ) :
    dot a (c • b) = c * dot a b := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma eucNorm_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (a : Fin d → ℝ) :
    eucNorm (c • a) = c * eucNorm a := by
  unfold eucNorm
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

private lemma eucNorm_zero {d : ℕ} : eucNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucNorm, dot]

private lemma continuous_dot_right {d : ℕ} (a : Fin d → ℝ) :
    Continuous (fun b : Fin d → ℝ => dot a b) := by
  unfold dot
  fun_prop

private lemma continuous_dot_self {d : ℕ} :
    Continuous (fun a : Fin d → ℝ => dot a a) := by
  unfold dot
  fun_prop

private lemma continuous_eucNorm {d : ℕ} :
    Continuous (fun a : Fin d → ℝ => eucNorm a) := by
  unfold eucNorm dot
  fun_prop

private lemma mem_closedBall_of_eucNorm_le {d : ℕ} {a : Fin d → ℝ} {M : ℝ}
    (h : eucNorm a ≤ M) : a ∈ Metric.closedBall (0 : Fin d → ℝ) M := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((eucNorm_nonneg a).trans h)).2 fun i =>
    (Real.abs_le_sqrt ?_).trans h
  rw [sq]
  exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (a j))
    (Finset.mem_univ i)

private lemma orthonormal_le_dim {d k : ℕ} {v : Fin k → Fin d → ℝ}
    (hv : ∀ i j, dot (v i) (v j) = if i = j then 1 else 0) : k ≤ d := by
  have := (Matrix.rank_mul_le_left (Matrix.of v) (Matrix.of v).transpose).trans (Matrix.rank_le_width _)
  rwa [show Matrix.of v * (Matrix.of v).transpose = 1 from Matrix.ext hv, Matrix.rank_one,
    Fintype.card_fin] at this

private lemma dot_flagRem_eq_zero {d k : ℕ} {v : Fin k → Fin d → ℝ}
    (hv : ∀ i j, dot (v i) (v j) = if i = j then 1 else 0) (y : Fin d → ℝ) (i : Fin k) :
    dot (v i) (flagRem v y) = 0 := by
  have hsub : dot (v i) (flagRem v y) =
      dot (v i) y - ∑ j, dot y (v j) * dot (v i) (v j) := by
    simp only [dot, flagRem, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsub]
  simp [hv, dot_comm]

private lemma dot_flagRem_of_orth {d k : ℕ} {v : Fin k → Fin d → ℝ} {w : Fin d → ℝ}
    (hw : ∀ i, dot (v i) w = 0) (y : Fin d → ℝ) :
    dot (flagRem v y) w = dot y w := by
  have hsub : dot (flagRem v y) w = dot y w - ∑ i, dot y (v i) * dot (v i) w := by
    calc
      dot (flagRem v y) w
          = ∑ l, (y l * w l - (∑ i, dot y (v i) * v i l) * w l) := by
            simp only [dot, flagRem, sub_mul]
      _ = dot y w - ∑ l, ∑ i, dot y (v i) * (v i l * w l) := by
            rw [Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = dot y w - ∑ i, dot y (v i) * dot (v i) w := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by
              rw [← Finset.mul_sum]
              rfl
  rw [hsub]
  simp [hw]

private lemma flagRem_snoc {d k : ℕ} {v : Fin k → Fin d → ℝ} {w : Fin d → ℝ}
    (hw : ∀ i, dot (v i) w = 0) (y : Fin d → ℝ) :
    flagRem (snocVec v w) y = flagRem v y - dot (flagRem v y) w • w := by
  ext l
  simp only [flagRem, snocVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, dot_flagRem_of_orth hw]
  ring

private lemma orthonormal_snoc {d k : ℕ} {v : Fin k → Fin d → ℝ} {w : Fin d → ℝ}
    (hv : ∀ i j, dot (v i) (v j) = if i = j then 1 else 0)
    (hw1 : dot w w = 1) (hw0 : ∀ i, dot (v i) w = 0) :
    ∀ i j : Fin (k + 1), dot (snocVec v w i) (snocVec v w j) = if i = j then 1 else 0 := by
  intro i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [snocVec, hw1]
    · simp [snocVec, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne']
      rw [dot_comm, hw0]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [snocVec, Fin.snoc_last, Fin.snoc_castSucc, hw0, (Fin.castSucc_lt_last i').ne]
    · simp [snocVec, Fin.snoc_castSucc, hv]

private lemma extract_flag {d : ℕ} (x : ℕ → Fin d → ℝ) :
    ∀ (m k : ℕ), d < k + m →
    ∀ (v : Fin k → Fin d → ℝ) (u : ℕ → ℕ),
      (∀ i j, dot (v i) (v j) = if i = j then 1 else 0) →
      StrictMono u →
      (∀ i, Tendsto (fun r => dot (x (u r)) (v i)) atTop atTop) →
      (∀ i j : Fin k, i.val + 1 = j.val →
        Tendsto (fun r => dot (x (u r)) (v j) / dot (x (u r)) (v i)) atTop (𝓝 0)) →
      (∀ i : Fin k, i.val + 1 = k →
        Tendsto (fun r => eucNorm (flagRem v (x (u r))) / dot (x (u r)) (v i)) atTop (𝓝 0)) →
      ∃ (k' : ℕ) (v' : Fin k' → Fin d → ℝ) (c : Fin d → ℝ) (u' : ℕ → ℕ),
        k' ≤ d ∧
        StrictMono u' ∧
        (∀ i j, dot (v' i) (v' j) = if i = j then 1 else 0) ∧
        (∀ i, dot (v' i) c = 0) ∧
        Tendsto (fun r => flagRem v' (x (u' r))) atTop (𝓝 c) ∧
        (∀ i, Tendsto (fun r => dot (x (u' r)) (v' i)) atTop atTop) ∧
        (∀ i j : Fin k', i.val + 1 = j.val →
          Tendsto (fun r => dot (x (u' r)) (v' j) / dot (x (u' r)) (v' i)) atTop (𝓝 0)) := by
  intro m
  induction m with
  | zero =>
    intro k hkd v u hv
    have := orthonormal_le_dim hv
    omega
  | succ m ih =>
    intro k hkd v u hv hu htop hrat hlast
    by_cases hinf : Tendsto (fun r => eucNorm (flagRem v (x (u r)))) atTop atTop
    · obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hinf.eventually_ge_atTop 1)
      let α : ℕ → ℝ := fun r => eucNorm (flagRem v (x (u (r + N0))))
      let wseq : ℕ → Fin d → ℝ := fun r => (α r)⁻¹ • flagRem v (x (u (r + N0)))
      have hαpos : ∀ r, 0 < α r := fun r =>
        lt_of_lt_of_le zero_lt_one (hN0 _ (Nat.le_add_left N0 r))
      have hw_dot : ∀ r, dot (wseq r) (wseq r) = 1 := by
        intro r
        dsimp [wseq]
        rw [dot_smul_left, dot_smul_right]
        have hsq : α r ^ 2 = dot (flagRem v (x (u (r + N0)))) (flagRem v (x (u (r + N0)))) :=
          eucNorm_sq _
        rw [← hsq]
        field_simp [(hαpos r).ne']
      have hw_ball : ∀ r, wseq r ∈ Metric.closedBall (0 : Fin d → ℝ) 1 := fun r =>
        mem_closedBall_of_eucNorm_le (by simp [eucNorm, hw_dot r])
      obtain ⟨vnew, _, ψ, hψ, hψlim⟩ :=
        (isCompact_closedBall (0 : Fin d → ℝ) 1).tendsto_subseq hw_ball
      have hvnew1 : dot vnew vnew = 1 :=
        tendsto_nhds_unique (continuous_dot_self.continuousAt.tendsto.comp hψlim)
          (by simpa only [Function.comp_def, hw_dot] using tendsto_const_nhds)
      have hvnew0 : ∀ i, dot (v i) vnew = 0 := fun i =>
        tendsto_nhds_unique ((continuous_dot_right (v i)).continuousAt.tendsto.comp hψlim)
          (by simpa only [Function.comp_def, wseq, dot_smul_right, dot_flagRem_eq_zero hv,
            mul_zero] using tendsto_const_nhds)
      let v' : Fin (k + 1) → Fin d → ℝ := snocVec v vnew
      let shift : ℕ → ℕ := fun r => ψ r + N0
      have hshift : StrictMono shift := fun a b hab => Nat.add_lt_add_right (hψ hab) N0
      let u' : ℕ → ℕ := u ∘ shift
      have hu' : StrictMono u' := hu.comp hshift
      have hv' : ∀ i j, dot (v' i) (v' j) = if i = j then 1 else 0 :=
        orthonormal_snoc hv hvnew1 hvnew0
      have hαlim : Tendsto (fun r => α (ψ r)) atTop atTop := hinf.comp hshift.tendsto_atTop
      let q : ℕ → ℝ := fun r => dot (wseq (ψ r)) vnew
      have hqlim : Tendsto q atTop (𝓝 1) := by
        have h := (continuous_dot_right vnew).continuousAt.tendsto.comp hψlim
        rw [hvnew1] at h
        exact h.congr fun r => dot_comm _ _
      have hlast_eq : ∀ r, dot (x (u' r)) (v' (Fin.last k)) = q r * α (ψ r) := by
        intro r
        rw [show v' (Fin.last k) = vnew from Fin.snoc_last _ _]
        dsimp [q, wseq, u', shift]
        rw [dot_smul_left, ← dot_flagRem_of_orth hvnew0]
        field_simp [(hαpos (ψ r)).ne']
      have htop' : ∀ i : Fin (k + 1), Tendsto (fun r => dot (x (u' r)) (v' i)) atTop atTop := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa only [hlast_eq] using hqlim.pos_mul_atTop zero_lt_one hαlim
        · simpa only [v', u', snocVec, Fin.snoc_castSucc, Function.comp_def] using
            (htop i').comp hshift.tendsto_atTop
      have hrat' : ∀ i j : Fin (k + 1), i.val + 1 = j.val →
          Tendsto (fun r => dot (x (u' r)) (v' j) / dot (x (u' r)) (v' i)) atTop (𝓝 0) := by
        intro i j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; simp at hij
          · intro hij
            have h2 : Tendsto (fun r => q r * (α (ψ r) / dot (x (u (shift r))) (v i')))
                atTop (𝓝 (1 * 0)) :=
              hqlim.mul ((hlast i' (by simpa using hij)).comp hshift.tendsto_atTop)
            rw [mul_zero] at h2
            refine h2.congr fun r => ?_
            rw [hlast_eq r]
            simp only [v', u', snocVec, Function.comp_apply, Fin.snoc_castSucc]
            ring
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; have := j'.isLt; simp at hij; omega
          · intro hij
            simpa only [v', u', snocVec, Fin.snoc_castSucc, Function.comp_def] using
              (hrat i' j' (by simpa using hij)).comp hshift.tendsto_atTop
      have hlast' : ∀ i : Fin (k + 1), i.val + 1 = k + 1 →
          Tendsto (fun r => eucNorm (flagRem v' (x (u' r))) / dot (x (u' r)) (v' i))
            atTop (𝓝 0) := by
        intro i hi
        obtain rfl : i = Fin.last k := Fin.ext (by simpa using hi)
        have hscaled_lim : Tendsto (fun r => wseq (ψ r) - q r • vnew) atTop (𝓝 0) := by
          simpa [Function.comp_def] using hψlim.sub (hqlim.smul (tendsto_const_nhds (x := vnew)))
        have hscaled_eq : ∀ r, (α (ψ r))⁻¹ • flagRem v' (x (u' r)) =
            wseq (ψ r) - q r • vnew := by
          intro r
          change (α (ψ r))⁻¹ • flagRem (snocVec v vnew) (x (u' r)) = _
          rw [flagRem_snoc hvnew0, smul_sub, smul_smul]
          congr 1
          dsimp [q, wseq, u', shift]
          rw [dot_smul_left]
        have hnorm_lim : Tendsto (fun r => eucNorm (flagRem v' (x (u' r))) / α (ψ r))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun r => eucNorm (wseq (ψ r) - q r • vnew)) atTop (𝓝 0) := by
            simpa only [eucNorm_zero, Function.comp_def] using
              continuous_eucNorm.continuousAt.tendsto.comp hscaled_lim
          refine h1.congr fun r => ?_
          rw [← hscaled_eq r, eucNorm_smul (inv_nonneg.mpr (hαpos (ψ r)).le), inv_mul_eq_div]
        have hdiv : Tendsto (fun r => (eucNorm (flagRem v' (x (u' r))) / α (ψ r)) / q r)
            atTop (𝓝 (0 / 1)) := hnorm_lim.div hqlim one_ne_zero
        rw [zero_div] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hqlim.eventually (eventually_gt_nhds zero_lt_one)] with r hr
        rw [hlast_eq r]
        field_simp [(hαpos (ψ r)).ne', hr.ne']
      exact ih (k + 1) (by omega) v' u' hv' hu' htop' hrat' hlast'
    · obtain ⟨M, hM⟩ := not_forall.1 (mt Filter.tendsto_atTop.2 hinf)
      obtain ⟨ψ, hψ, hψM⟩ := extraction_of_frequently_atTop (not_eventually.1 hM)
      have hball : ∀ r, flagRem v (x (u (ψ r))) ∈ Metric.closedBall (0 : Fin d → ℝ) M :=
        fun r => mem_closedBall_of_eucNorm_le (not_le.1 (hψM r)).le
      obtain ⟨c, _, σ, hσ, hσlim⟩ :=
        (isCompact_closedBall (0 : Fin d → ℝ) M).tendsto_subseq hball
      have hcomp_tend := (hψ.comp hσ).tendsto_atTop
      refine ⟨k, v, c, u ∘ ψ ∘ σ, orthonormal_le_dim hv, hu.comp (hψ.comp hσ), hv, fun i =>
        tendsto_nhds_unique ((continuous_dot_right (v i)).continuousAt.tendsto.comp hσlim)
          (by simpa only [Function.comp_def, dot_flagRem_eq_zero hv] using tendsto_const_nhds),
        hσlim, fun i => (htop i).comp hcomp_tend, fun i j hij => (hrat i j hij).comp hcomp_tend⟩

theorem OMA.solution : OMA.R_mo_53609_R1.H4 := by
  intro input x hx
  obtain ⟨k, v, c, u, hk, hu, hortho, hperp, hres, htop, hrat⟩ :=
    extract_flag x (input.1 + 1) 0 (by omega) Fin.elim0 id
      (fun i => Fin.elim0 i) strictMono_id
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨k, v, c, hk, hortho, hperp, ?_, u, hu, ?_⟩
  · intro T hT
    have hTpos : 0 < T := by linarith
    have hnear : ∀ᶠ r in atTop,
        (∑ l, (flagRem v (x (u r)) l - c l) ^ 2) < (1 / T) ^ 2 := by
      have hlim : Tendsto (fun r => ∑ l, (flagRem v (x (u r)) l - c l) ^ 2) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          ((by fun_prop : Continuous fun z : Fin input.1 → ℝ => ∑ l, (z l - c l) ^ 2).tendsto
            c).comp hres
      exact hlim.eventually (eventually_lt_nhds (by positivity))
    have hgt : ∀ᶠ r in atTop, ∀ i : Fin k, T < dot (x (u r)) (v i) :=
      eventually_all.2 fun i => (htop i).eventually_gt_atTop T
    have hgap : ∀ᶠ r in atTop, ∀ i j : Fin k, i.val + 1 = j.val →
        T * dot (x (u r)) (v j) < dot (x (u r)) (v i) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 fun hij => ?_
      filter_upwards [(hrat i j hij).eventually (eventually_lt_nhds (div_pos one_pos hTpos)),
        (htop i).eventually_gt_atTop 0] with r hr1 hr2
      rw [div_lt_div_iff₀ hr2 hTpos] at hr1
      linarith
    obtain ⟨r, hrnear, hrgt, hrgap⟩ := (hnear.and (hgt.and hgap)).exists
    refine ⟨x (u r), fun i => dot (x (u r)) (v i), hx (u r), ?_, hrgt, hrgap⟩
    convert hrnear using 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [flagRem]
    ring
  · intro l hl
    have hlim : Tendsto (fun r => dot (fun j => (l j : ℝ)) (flagRem v (x (u r)))) atTop
        (𝓝 (∑ j, (l j : ℝ) * c j)) :=
      (continuous_dot_right fun j => (l j : ℝ)).continuousAt.tendsto.comp hres
    refine hlim.congr fun r => ?_
    rw [dot_comm, dot_flagRem_of_orth fun i => (dot_comm _ _).trans (hl i)]
    exact dot_comm _ _

end
