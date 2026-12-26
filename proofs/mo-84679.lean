import OMAStatements.S_mo_84679

open OMA.S_mo_84679

namespace OMA.P_mo_84679

lemma writable_iff {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) (D : Finset (Fin n)) :
    IsDirtyPaperWritable M D ↔
      ∀ v : Fin k → ZMod 2, (∀ i : Fin n, i ∉ D → M.vecMul v i = 0) → v = 0 := by
  classical
  let B : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun i j => if j ∈ D then 0 else M i j
  let mask (s w : Fin n → ZMod 2) (j : Fin n) := if j ∈ D then s j else w j
  have hm (w : Fin n → ZMod 2) : B.mulVec w = M.mulVec (mask 0 w) := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ D <;> simp [B, mask, hj]
  have hv (v : Fin k → ZMod 2) (j : Fin n) :
      B.transpose.mulVec v j = if j ∈ D then 0 else M.vecMul v j := by
    rw [Matrix.mulVec_transpose]
    by_cases hj : j ∈ D <;> simp [Matrix.vecMul, dotProduct, B, hj]
  have hr : Module.finrank (ZMod 2) (LinearMap.range B.transpose.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) := Matrix.rank_transpose B
  have hk := LinearMap.finrank_range_add_finrank_ker B.transpose.mulVecLin
  constructor
  · intro h v hzero
    have hs : Function.Surjective B.mulVecLin := by
      intro m
      obtain ⟨y, hy, hmy⟩ := h 0 m
      have e : mask 0 y = y := by
        funext j
        by_cases hj : j ∈ D <;> simp [mask, hj, hy j]
      exact ⟨y, by simpa only [Matrix.mulVecLin_apply, hm, e] using hmy⟩
    rw [hr, LinearMap.range_eq_top.mpr hs, finrank_top] at hk
    have hz : LinearMap.ker B.transpose.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    apply Matrix.ker_mulVecLin_eq_bot_iff.mp hz
    funext j
    by_cases hj : j ∈ D <;> simp [hv, hj, hzero j]
  · intro h s m
    have hz : LinearMap.ker B.transpose.mulVecLin = ⊥ := by
      apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
      intro v hB
      exact h v fun j hj => by simpa [hv, hj] using congrFun hB j
    rw [hz, finrank_bot, add_zero, hr] at hk
    have hs := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hk)
    obtain ⟨w, hw⟩ := hs (m - M.mulVec (mask s 0))
    have e : mask s w = mask s 0 + mask 0 w := by
      funext j
      by_cases hj : j ∈ D <;> simp [mask, hj]
    change B.mulVec w = _ at hw
    exact ⟨mask s w, fun j hj => by simp [mask, hj], by
      rw [e, Matrix.mulVec_add, ← hm, hw]
      abel⟩

lemma parity_apply {k : ℕ} (y : Fin (k + 1) → ZMod 2) (r : Fin k) :
    (parityCheck1 k).mulVec y r = y r.castSucc + y (Fin.last k) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, parityCheck1, Fin.castSucc_ne_last]

end OMA.P_mo_84679

open OMA.P_mo_84679

theorem OMA.solution : type_of% @OMA.S_mo_84679.main := by
  refine ⟨?_, ⟨fun _ _ M D => writable_iff M D, ?_⟩, ?_⟩
  · intro P Q N hP hQ hN
    let a := P / (P + N)
    let d := P * N * (P + Q + N) / (P + N)
    let u := P * (P + Q + N)
    have hPN : 0 < P + N := by positivity
    have hQN : 0 < Q + N := by positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have hu : 0 < u := by dsimp [u]; positivity
    have hS (x : ℝ) : detUS P Q x = P * Q := by unfold detUS; ring
    have hY (x : ℝ) : detUY P Q N x = P * Q * (1 - x)^2 + N * (P + x^2 * Q) := by
      unfold detUY
      ring
    have hs (x : ℝ) : detUY P Q N x = Q * (P + N) * (x - a)^2 + d := by
      dsimp [detUY, a, d]
      field_simp [hPN.ne'] <;> ring
    have hmin (x : ℝ) : d ≤ detUY P Q N x := by rw [hs]; exact le_add_of_nonneg_left (by positivity)
    have hpos (x : ℝ) : 0 < detUY P Q N x := hd.trans_le (hmin x)
    have hrate (x : ℝ) : costaRate P Q N x = (1 / 2 : ℝ) * Real.log (u / detUY P Q N x) := by
      have hA : P + x^2 * Q ≠ 0 := by positivity
      have hT : P + Q + N ≠ 0 := by positivity
      unfold costaRate mutualInfoUY mutualInfoUS
      have hDx := hpos x
      rw [hS, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2
      dsimp [u]
      field_simp [hA, hT, hP.ne', hQ.ne', (hpos x).ne'] <;> ring
    have hcap : awgnCapacity P N = (1 / 2 : ℝ) * Real.log (u / d) := by
      unfold awgnCapacity
      congr 2
      dsimp [u, d]
      field_simp [hP.ne', hN.ne', hPN.ne', show P + Q + N ≠ 0 by positivity] <;> ring
    have heq : costaRate P Q N a = awgnCapacity P N := by rw [hrate, hcap, hs]; simp
    have hlt (x : ℝ) (hx : x ≠ a) : costaRate P Q N x < awgnCapacity P N := by
      have hden : d < detUY P Q N x := by
        rw [hs]
        exact lt_add_of_pos_left _ (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)))
      rw [hrate, hcap]
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hu (hpos x))
        (div_lt_div_of_pos_left hu hd hden)) (by norm_num)
    have hzero : (0 : ℝ) ≠ a := ne_of_lt (div_pos hP hPN)
    have hone : (1 : ℝ) ≠ a := ne_of_gt ((div_lt_one hPN).mpr (by linarith))
    have hy1 : detUY P Q N 1 = N * (P + Q) := by rw [hY]; ring
    refine ⟨fun x => ⟨hS x, hY x, hs x, hrate x⟩, heq, ?_, ?_,
      ⟨?_, hlt 0 hzero⟩, ⟨by rw [hrate, hy1], hlt 1 hone, ?_⟩⟩
    · intro x
      rcases eq_or_ne x a with rfl | h
      · exact heq.le
      · exact (hlt x h).le
    · intro x
      exact ⟨fun h => by_contra fun hx => (hlt x hx).ne h, fun h => h ▸ heq⟩
    · rw [hrate, hY]
      congr 2
      dsimp [u]
      field_simp [hP.ne', hQN.ne'] <;> ring
    · intro hPN' hthreshold
      have hmul := (div_lt_iff₀ (sub_pos.mpr hPN')).mp hthreshold
      have harg : u / (N * (P + Q)) < 1 := (div_lt_one (by positivity)).mpr (by dsimp [u]; nlinarith)
      rw [hrate, hy1]
      exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by positivity) harg)
  · intro k i b m
    let c : ZMod 2 := Fin.lastCases b (fun r => m r - b) i
    let y : Fin (k + 1) → ZMod 2 := fun j => Fin.lastCases c (fun r => m r - c) j
    refine ⟨y, ⟨?_, funext fun r => ?_⟩, ?_⟩
    · cases i using Fin.lastCases <;> simp [y, c, sub_sub_cancel]
    · rw [parity_apply]
      simp [y]
    · intro z hz
      have hrow (r : Fin k) := congrFun hz.2 r
      simp only [parity_apply] at hrow
      have hl : z (Fin.last k) = c := by
        cases i using Fin.lastCases with
        | last => simpa [c] using hz.1
        | cast r =>
          have h := hrow r
          rw [hz.1] at h
          simpa [c] using eq_sub_of_add_eq' h
      funext j
      refine Fin.lastCases (by simpa [y] using hl) (fun r => ?_) j
      simpa [y, hl] using eq_sub_of_add_eq (hrow r)
  · intro Δ hΔ m s hm hm'
    dsimp only
    let z : ℤ := ⌊(m - s) / Δ + 1 / 2⌋
    change -(Δ / 2) ≤ m - s - Δ * z ∧ m - s - Δ * z < Δ / 2 ∧
      |m - s - Δ * z| ≤ Δ / 2 ∧ centeredMod Δ (m - s - Δ * z + s) = m
    have h₁ : (z : ℝ) - 1 / 2 ≤ (m - s) / Δ := by have := Int.floor_le ((m - s) / Δ + 1 / 2); change (z : ℝ) ≤ _ at this; linarith
    have h₂ : (m - s) / Δ < (z : ℝ) + 1 / 2 := by have := Int.lt_floor_add_one ((m - s) / Δ + 1 / 2); change _ < (z : ℝ) + 1 at this; linarith
    have hlo : -(Δ / 2) ≤ m - s - Δ * z := by nlinarith [(le_div_iff₀ hΔ).mp h₁]
    have hhi : m - s - Δ * z < Δ / 2 := by nlinarith [(div_lt_iff₀ hΔ).mp h₂]
    have hf : ⌊m / Δ + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]
      have hlo' : -(1 / 2 : ℝ) ≤ m / Δ := (le_div_iff₀ hΔ).mpr (by linarith)
      have hhi' : m / Δ < 1 / 2 := (div_lt_iff₀ hΔ).mpr (by linarith)
      constructor <;> push_cast <;> linarith
    refine ⟨hlo, hhi, abs_le.mpr ⟨hlo, hhi.le⟩, ?_⟩
    have e : (m - s - Δ * z + s) / Δ + 1 / 2 = m / Δ + 1 / 2 - z := by
      field_simp [hΔ.ne'] <;> ring
    rw [centeredMod, e, Int.floor_sub_intCast, hf]
    push_cast
    ring
