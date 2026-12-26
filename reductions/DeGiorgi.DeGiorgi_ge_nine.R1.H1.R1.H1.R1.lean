import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R1.H1` (Bombieri-De Giorgi-Giusti 1969, Theorem A:
existence of a C^3, O(4) x O(4)-invariant, block-swap anti-symmetric, non-zero entire minimal
graph over R^8) into four classical analytic pillars via normalized Dirichlet ball exhaustion:

- `H1`: Explicit quartic polynomial subsolution: `W(x, y) = |x|^4 - |y|^4` satisfies the strict
  minimal surface subsolution inequality `M(W) > 0` on `{|x| > |y|}`.
- `H2`: Classical strict comparison principle for the minimal surface operator on bounded open
  subsets of `R^8`.
- `H3`: Jenkins-Serrin classical Dirichlet family on balls `B_R` (`R >= 2`) with radial-skew
  boundary data `lam * (|x|^2 - |y|^2)`, continuous in `lam` at `e_0`, vanishing at `lam = 0`.
- `H4`: Bombieri-De Giorgi-Giusti / Bombieri-De Giorgi-Miranda / Schauder `C^3_loc` precompactness
  for the normalized radial-skew Dirichlet sequence on exhausting balls `B_{k+2}`.

In `main` and the private lemmas below, we prove completely in Lean 4:
1. Relation between `Δ` and iterated coordinate `lineDeriv` for `C^2` functions on `R^8`.
2. Strict positivity of the minimal surface operator on the quadratic barrier `eps * (|w|^2 - R^2)`.
3. Boundary characterization of the octant ball `B_R ∩ {|x| > |y|}`.
4. Normalization via `H1` + `H2` + `H3` + Intermediate Value Theorem to obtain `lam_k in [0, R_k^2]`
   with `G_k(e_0) = 1`, and non-negativity `0 <= G_k` on `closedBall 0 R_k ∩ {|x| >= |y|}`.
5. Pointwise `C^2` limit passage from `H4` preserving `O(4) x O(4)` radial skew-symmetry,
   non-vanishing (`F(e_0) = 1`), and the entire minimal surface equation `M(F) = 0` on `R^8`.
-/

open scoped Laplacian

namespace OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1

/-- Bombieri-De Giorgi-Giusti quartic polynomial strict subsolution on `{|x| > |y|}` in `R^8`. -/
def H1 : Prop :=
  let W : EuclideanSpace ℝ (Fin 8) → ℝ := fun w =>
    (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) ^ 2 -
    (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) ^ 2
  ∀ w : EuclideanSpace ℝ (Fin 8),
    (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
      (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) →
    0 < (1 + ∑ i : Fin 8, (lineDeriv ℝ W w (EuclideanSpace.single i 1)) ^ 2) * (Δ W w) -
      ∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ W w (EuclideanSpace.single i 1) *
        lineDeriv ℝ W w (EuclideanSpace.single j 1) *
        lineDeriv ℝ (fun z => lineDeriv ℝ W z (EuclideanSpace.single i 1)) w
          (EuclideanSpace.single j 1)

/-- Classical strict comparison principle for the minimal surface operator on bounded open sets
in `R^8`. -/
def H2 : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin 8))) (u v : EuclideanSpace ℝ (Fin 8) → ℝ),
    IsOpen Ω →
    Bornology.IsBounded Ω →
    ContinuousOn u (closure Ω) →
    ContinuousOn v (closure Ω) →
    ContDiffOn ℝ 2 u Ω →
    ContDiffOn ℝ 2 v Ω →
    (∀ w ∈ Ω,
      (1 + ∑ i : Fin 8, (lineDeriv ℝ v w (EuclideanSpace.single i 1)) ^ 2) * (Δ v w) -
        ∑ i : Fin 8, ∑ j : Fin 8,
          lineDeriv ℝ v w (EuclideanSpace.single i 1) *
          lineDeriv ℝ v w (EuclideanSpace.single j 1) *
          lineDeriv ℝ (fun z => lineDeriv ℝ v z (EuclideanSpace.single i 1)) w
            (EuclideanSpace.single j 1) <
      (1 + ∑ i : Fin 8, (lineDeriv ℝ u w (EuclideanSpace.single i 1)) ^ 2) * (Δ u w) -
        ∑ i : Fin 8, ∑ j : Fin 8,
          lineDeriv ℝ u w (EuclideanSpace.single i 1) *
          lineDeriv ℝ u w (EuclideanSpace.single j 1) *
          lineDeriv ℝ (fun z => lineDeriv ℝ u z (EuclideanSpace.single i 1)) w
            (EuclideanSpace.single j 1)) →
    (∀ w ∈ frontier Ω, u w ≤ v w) →
    ∀ w ∈ closure Ω, u w ≤ v w

/-- Jenkins-Serrin classical Dirichlet family for the minimal surface equation on balls `B_R`
with radial-skew boundary data `lam * (|x|^2 - |y|^2)`. -/
def H3 : Prop :=
  ∀ R : ℝ, 2 ≤ R →
    ∃ F : ℝ → EuclideanSpace ℝ (Fin 8) → ℝ,
      (∀ lam : ℝ, 0 ≤ lam →
        ContinuousOn (F lam) (Metric.closedBall 0 R) ∧
        ContDiffOn ℝ 3 (F lam) (Metric.ball 0 R) ∧
        (∃ f : ℝ → ℝ → ℝ,
          (∀ w, F lam w = f (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)
                            (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2)) ∧
          (∀ r s, f s r = -f r s)) ∧
        (∀ w ∈ Metric.ball 0 R,
          (1 + ∑ i : Fin 8, (lineDeriv ℝ (F lam) w (EuclideanSpace.single i 1)) ^ 2) *
            (Δ (F lam) w) -
          ∑ i : Fin 8, ∑ j : Fin 8,
            lineDeriv ℝ (F lam) w (EuclideanSpace.single i 1) *
            lineDeriv ℝ (F lam) w (EuclideanSpace.single j 1) *
            lineDeriv ℝ (fun z => lineDeriv ℝ (F lam) z (EuclideanSpace.single i 1)) w
              (EuclideanSpace.single j 1) = 0) ∧
        (∀ w ∈ Metric.sphere 0 R,
          F lam w = lam * ((∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) -
                           (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2)))) ∧
      F 0 (EuclideanSpace.single 0 1) = 0 ∧
      ContinuousOn (fun lam => F lam (EuclideanSpace.single 0 1)) (Set.Icc 0 (R ^ 2))

/-- Bombieri-De Giorgi-Giusti / Bombieri-De Giorgi-Miranda / Schauder `C^3_loc` precompactness
for normalized radial-skew Dirichlet solutions on exhausting balls `B_{k+2}`. -/
def H4 : Prop :=
  let e : Fin 8 → EuclideanSpace ℝ (Fin 8) := fun i => EuclideanSpace.single i 1
  ∀ (G : ℕ → EuclideanSpace ℝ (Fin 8) → ℝ) (lam : ℕ → ℝ),
    (∀ k : ℕ, 0 ≤ lam k) →
    (∀ k : ℕ, ContinuousOn (G k) (Metric.closedBall 0 ((k : ℝ) + 2))) →
    (∀ k : ℕ, ContDiffOn ℝ 3 (G k) (Metric.ball 0 ((k : ℝ) + 2))) →
    (∀ k : ℕ, ∃ f : ℝ → ℝ → ℝ,
      (∀ w, G k w = f (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)
                      (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2)) ∧
      (∀ r s, f s r = -f r s)) →
    (∀ k : ℕ, ∀ w ∈ Metric.ball 0 ((k : ℝ) + 2),
      (1 + ∑ i : Fin 8, (lineDeriv ℝ (G k) w (e i)) ^ 2) * (Δ (G k) w) -
        ∑ i : Fin 8, ∑ j : Fin 8,
          lineDeriv ℝ (G k) w (e i) * lineDeriv ℝ (G k) w (e j) *
          lineDeriv ℝ (fun z => lineDeriv ℝ (G k) z (e i)) w (e j) = 0) →
    (∀ k : ℕ, ∀ w ∈ Metric.sphere 0 ((k : ℝ) + 2),
      G k w = lam k * ((∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) -
                       (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2))) →
    (∀ k : ℕ, ∀ w ∈ Metric.closedBall 0 ((k : ℝ) + 2),
      (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) ≤
        (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) → 0 ≤ G k w) →
    (∀ k : ℕ, G k (e 0) = 1) →
    ∃ F : EuclideanSpace ℝ (Fin 8) → ℝ,
      ContDiff ℝ 3 F ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ w, Filter.Tendsto (fun m => G (φ m) w) Filter.atTop (nhds (F w))) ∧
        (∀ w i, Filter.Tendsto (fun m => lineDeriv ℝ (G (φ m)) w (e i))
          Filter.atTop (nhds (lineDeriv ℝ F w (e i)))) ∧
        (∀ w i j, Filter.Tendsto
          (fun m => lineDeriv ℝ (fun z => lineDeriv ℝ (G (φ m)) z (e i)) w (e j))
          Filter.atTop (nhds (lineDeriv ℝ (fun z => lineDeriv ℝ F z (e i)) w (e j))))

section

private lemma sum_sq_eq_blocks (w : EuclideanSpace ℝ (Fin 8)) :
    (∑ i : Fin 8, (w i) ^ 2) =
      (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) +
      (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

private lemma norm_sq_eq_blocks (w : EuclideanSpace ℝ (Fin 8)) :
    ‖w‖ ^ 2 =
      (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) +
      (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact sum_sq_eq_blocks w

private lemma contDiff_block1 :
    ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 8) =>
      ∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) := by
  refine ContDiff.sum fun i _ => ?_
  have hproj : ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 8) => w ⟨i.val, by omega⟩) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, by omega⟩ : Fin 8) :
      EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)).contDiff
  exact hproj.pow 2

private lemma contDiff_block2 :
    ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 8) =>
      ∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) := by
  refine ContDiff.sum fun i _ => ?_
  have hproj : ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 8) => w ⟨i.val + 4, by omega⟩) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val + 4, by omega⟩ : Fin 8) :
      EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)).contDiff
  exact hproj.pow 2

private lemma contDiff_quartic :
    ContDiff ℝ 3 (fun w : EuclideanSpace ℝ (Fin 8) =>
      (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) ^ 2 -
      (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) ^ 2) :=
  (contDiff_block1.pow 2).sub (contDiff_block2.pow 2)

private lemma contDiff_quad (ε R : ℝ) :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 8) =>
      ε * ((∑ i : Fin 8, (w i) ^ 2) - R ^ 2)) := by
  refine contDiff_const.mul ?_
  refine (ContDiff.sum fun i _ => ?_).sub contDiff_const
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)).contDiff.pow 2

private lemma lineDeriv_eq_fderiv_of_contDiffAt
    {g : EuclideanSpace ℝ (Fin 8) → ℝ} {w : EuclideanSpace ℝ (Fin 8)}
    (hg : ContDiffAt ℝ 2 g w) (v : EuclideanSpace ℝ (Fin 8)) :
    lineDeriv ℝ g w v = fderiv ℝ g w v :=
  (hg.differentiableAt (by norm_num)).lineDeriv_eq_fderiv

private lemma second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt
    {g : EuclideanSpace ℝ (Fin 8) → ℝ} {w : EuclideanSpace ℝ (Fin 8)}
    (hg : ContDiffAt ℝ 2 g w) (u v : EuclideanSpace ℝ (Fin 8)) :
    lineDeriv ℝ (fun z => lineDeriv ℝ g z u) w v = iteratedFDeriv ℝ 2 g w ![v, u] := by
  have hev : (fun z => lineDeriv ℝ g z u) =ᶠ[nhds w] (fun z => fderiv ℝ g z u) := by
    filter_upwards [hg.eventually (by norm_num)] with z hz
    exact (hz.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have h_eq : lineDeriv ℝ (fun z => lineDeriv ℝ g z u) w v =
      lineDeriv ℝ (fun z => fderiv ℝ g z u) w v := by
    unfold lineDeriv
    have hcomp : (fun t : ℝ => lineDeriv ℝ g (w + t • v) u) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ g (w + t • v) u) := by
      have hcont : ContinuousAt (fun t : ℝ => w + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : w + (0 : ℝ) • v = w := by simp
      rw [← h0] at hev
      exact hcont.eventually hev
    exact hcomp.deriv_eq
  rw [h_eq]
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ g) w := hg.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) w := hf1.differentiableAt one_ne_zero
  have hclm := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const u w)
  have hld := hclm.differentiableAt.lineDeriv_eq_fderiv (v := v)
  rw [hld, hclm.fderiv, iteratedFDeriv_two_apply]
  simp

private lemma laplacian_eq_sum_second_lineDeriv
    {g : EuclideanSpace ℝ (Fin 8) → ℝ} {w : EuclideanSpace ℝ (Fin 8)}
    (hg : ContDiffAt ℝ 2 g w) :
    Δ g w = ∑ i : Fin 8,
      lineDeriv ℝ (fun z => lineDeriv ℝ g z (EuclideanSpace.single i 1)) w
        (EuclideanSpace.single i 1) := by
  have hL := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin 8) ℝ)
  rw [congrFun hL w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  exact (second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hg _ _).symm

private lemma hasDerivAt_quad_line (ε R : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    HasDerivAt
      (fun t : ℝ => ε * ((∑ k : Fin 8, ((w + t • EuclideanSpace.single i (1 : ℝ)) k) ^ 2) - R ^ 2))
      (2 * ε * w i) 0 := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 8)),
      HasDerivAt (fun t : ℝ => ((w + t • EuclideanSpace.single i (1 : ℝ)) k) ^ 2)
        (2 * w k * (if k = i then (1 : ℝ) else 0)) 0 := by
    intro k _
    have hcoord : (fun t : ℝ => (w + t • EuclideanSpace.single i (1 : ℝ)) k) =
        fun t : ℝ => w k + t * (if k = i then (1 : ℝ) else 0) := by
      ext t
      simp [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    have hlin : HasDerivAt (fun t : ℝ => (w + t • EuclideanSpace.single i (1 : ℝ)) k)
        (if k = i then (1 : ℝ) else 0) 0 := by
      rw [hcoord]
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (if k = i then (1 : ℝ) else 0)).const_add (w k)
      rwa [one_mul] at h
    have hsq := hlin.pow 2
    have hder : (2 : ℕ) * ((w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) k) ^ (2 - 1) *
        (if k = i then (1 : ℝ) else 0) = 2 * w k * (if k = i then (1 : ℝ) else 0) := by
      simp
    rw [hder] at hsq
    exact hsq
  have hsum := HasDerivAt.fun_sum hterm
  have hsum' : (∑ k : Fin 8, 2 * w k * (if k = i then (1 : ℝ) else 0)) = 2 * w i := by
    simp [mul_ite]
  rw [hsum'] at hsum
  have htot := (hsum.sub_const (R ^ 2)).const_mul ε
  have hval : ε * (2 * w i) = 2 * ε * w i := by ring
  rwa [hval] at htot

private lemma lineDeriv_quad (ε R : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    lineDeriv ℝ (fun z : EuclideanSpace ℝ (Fin 8) => ε * ((∑ k : Fin 8, (z k) ^ 2) - R ^ 2))
      w (EuclideanSpace.single i 1) = 2 * ε * w i :=
  (hasDerivAt_quad_line ε R w i).deriv

private lemma second_lineDeriv_quad (ε R : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8) :
    lineDeriv ℝ
      (fun z => lineDeriv ℝ
        (fun y : EuclideanSpace ℝ (Fin 8) => ε * ((∑ k : Fin 8, (y k) ^ 2) - R ^ 2))
        z (EuclideanSpace.single i 1))
      w (EuclideanSpace.single j 1) = if i = j then 2 * ε else 0 := by
  have hfun :
      (fun z : EuclideanSpace ℝ (Fin 8) =>
        lineDeriv ℝ
          (fun y : EuclideanSpace ℝ (Fin 8) => ε * ((∑ k : Fin 8, (y k) ^ 2) - R ^ 2))
          z (EuclideanSpace.single i 1)) =
      fun z => 2 * ε * z i := by
    ext z
    exact lineDeriv_quad ε R z i
  rw [hfun]
  unfold lineDeriv
  have hcoord : (fun t : ℝ => 2 * ε * (w + t • EuclideanSpace.single j (1 : ℝ)) i) =
      fun t : ℝ => 2 * ε * w i + t * (if i = j then 2 * ε else 0) := by
    ext t
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hcoord]
  have hd : HasDerivAt (fun t : ℝ => 2 * ε * w i + t * (if i = j then 2 * ε else 0))
      (if i = j then 2 * ε else 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then 2 * ε else 0)).const_add
      (2 * ε * w i)
    rwa [one_mul] at h
  exact hd.deriv

private lemma mseOp_quad_pos {ε : ℝ} (hε : 0 < ε) (R : ℝ) (w : EuclideanSpace ℝ (Fin 8)) :
    let q : EuclideanSpace ℝ (Fin 8) → ℝ := fun z => ε * ((∑ k : Fin 8, (z k) ^ 2) - R ^ 2)
    0 < (1 + ∑ i : Fin 8, (lineDeriv ℝ q w (EuclideanSpace.single i 1)) ^ 2) * (Δ q w) -
      ∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ q w (EuclideanSpace.single i 1) *
        lineDeriv ℝ q w (EuclideanSpace.single j 1) *
        lineDeriv ℝ (fun z => lineDeriv ℝ q z (EuclideanSpace.single i 1)) w
          (EuclideanSpace.single j 1) := by
  intro q
  have hq_cd : ContDiffAt ℝ 2 q w := (contDiff_quad ε R).contDiffAt
  have hlap : Δ q w = 16 * ε := by
    rw [laplacian_eq_sum_second_lineDeriv hq_cd]
    have hterm : ∀ i : Fin 8,
        lineDeriv ℝ (fun z => lineDeriv ℝ q z (EuclideanSpace.single i 1)) w
          (EuclideanSpace.single i 1) = 2 * ε := fun i => by
      simpa using second_lineDeriv_quad ε R w i i
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hgrad : (∑ i : Fin 8, (lineDeriv ℝ q w (EuclideanSpace.single i 1)) ^ 2) =
      4 * ε ^ 2 * ∑ i : Fin 8, (w i) ^ 2 := by
    have hterm : ∀ i : Fin 8,
        (lineDeriv ℝ q w (EuclideanSpace.single i 1)) ^ 2 = 4 * ε ^ 2 * (w i) ^ 2 := fun i => by
      rw [lineDeriv_quad]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  have hhess :
      (∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ q w (EuclideanSpace.single i 1) *
        lineDeriv ℝ q w (EuclideanSpace.single j 1) *
        lineDeriv ℝ (fun z => lineDeriv ℝ q z (EuclideanSpace.single i 1)) w
          (EuclideanSpace.single j 1)) =
      8 * ε ^ 3 * ∑ i : Fin 8, (w i) ^ 2 := by
    have hinner : ∀ i : Fin 8,
        (∑ j : Fin 8,
          lineDeriv ℝ q w (EuclideanSpace.single i 1) *
          lineDeriv ℝ q w (EuclideanSpace.single j 1) *
          lineDeriv ℝ (fun z => lineDeriv ℝ q z (EuclideanSpace.single i 1)) w
            (EuclideanSpace.single j 1)) =
        8 * ε ^ 3 * (w i) ^ 2 := fun i => by
      have hterm : ∀ j : Fin 8,
          lineDeriv ℝ q w (EuclideanSpace.single i 1) *
          lineDeriv ℝ q w (EuclideanSpace.single j 1) *
          lineDeriv ℝ (fun z => lineDeriv ℝ q z (EuclideanSpace.single i 1)) w
            (EuclideanSpace.single j 1) =
          if j = i then 8 * ε ^ 3 * (w i) ^ 2 else 0 := fun j => by
        rw [lineDeriv_quad, lineDeriv_quad, second_lineDeriv_quad]
        by_cases h : j = i
        · subst h; simp; ring
        · have h' : i ≠ j := Ne.symm h
          simp [h, h']
      simp_rw [hterm]
      simp
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hlap, hgrad, hhess]
  have hS_nonneg : 0 ≤ ∑ i : Fin 8, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hval :
      (1 + 4 * ε ^ 2 * ∑ i : Fin 8, (w i) ^ 2) * (16 * ε) -
        8 * ε ^ 3 * ∑ i : Fin 8, (w i) ^ 2 =
      16 * ε + 56 * ε ^ 3 * ∑ i : Fin 8, (w i) ^ 2 := by
    ring
  rw [hval]
  positivity

private lemma radial_skew_eq_zero_on_cone
    {G : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hG : ∃ f : ℝ → ℝ → ℝ,
      (∀ w, G w = f (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)
                    (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2)) ∧
      (∀ r s, f s r = -f r s))
    {w : EuclideanSpace ℝ (Fin 8)}
    (heq : (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) =
           (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)) :
    G w = 0 := by
  obtain ⟨f, hrad, hskew⟩ := hG
  rw [hrad w, heq]
  have h := hskew (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)
                  (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)
  linarith

private lemma octant_ball_isOpen (R : ℝ) :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      {w | (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
           (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)}) :=
  Metric.isOpen_ball.inter (isOpen_lt contDiff_block2.continuous contDiff_block1.continuous)

private lemma octant_ball_isBounded (R : ℝ) :
    Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      {w | (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
           (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)}) :=
  Metric.isBounded_ball.subset Set.inter_subset_left

private lemma closure_octant_ball_subset (R : ℝ) :
    closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      {w | (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
           (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)}) ⊆
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      {w | (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) ≤
           (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)} := by
  refine closure_minimal ?_ (Metric.isClosed_closedBall.inter
    (isClosed_le contDiff_block2.continuous contDiff_block1.continuous))
  intro w hw
  have hlt : (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
      (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) := hw.2
  exact ⟨Metric.ball_subset_closedBall hw.1, le_of_lt hlt⟩

private lemma frontier_octant_ball_cases (R : ℝ) {w : EuclideanSpace ℝ (Fin 8)}
    (hw : w ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      {z | (∑ i : Fin 4, (z ⟨i.val + 4, by omega⟩) ^ 2) <
           (∑ i : Fin 4, (z ⟨i.val, by omega⟩) ^ 2)})) :
    (w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) R ∧
      (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) ≤
        (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)) ∧
    (w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) R ∨
      (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) =
        (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)) := by
  have hcl : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      {z | (∑ i : Fin 4, (z ⟨i.val + 4, by omega⟩) ^ 2) ≤
           (∑ i : Fin 4, (z ⟨i.val, by omega⟩) ^ 2)} :=
    closure_octant_ball_subset R hw.1
  refine ⟨hcl, ?_⟩
  have hnot : w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      {z | (∑ i : Fin 4, (z ⟨i.val + 4, by omega⟩) ^ 2) <
           (∑ i : Fin 4, (z ⟨i.val, by omega⟩) ^ 2)} := by
    have h := hw.2
    rwa [(octant_ball_isOpen R).interior_eq] at h
  by_cases hlt : dist w 0 < R
  · right
    have hball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R := hlt
    have hnotlt : ¬ ((∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
                     (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)) := fun h => hnot ⟨hball, h⟩
    have hle2 : (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) ≤
        (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) := hcl.2
    linarith
  · left
    have hle : dist w 0 ≤ R := hcl.1
    exact le_antisymm hle (not_lt.mp hlt)

private lemma e0_block1 :
    (∑ i : Fin 4, ((EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) ⟨i.val, by omega⟩) ^ 2) = 1 := by
  simp

private lemma e0_block2 :
    (∑ i : Fin 4, ((EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) ⟨i.val + 4, by omega⟩) ^ 2) = 0 := by
  simp

private lemma e0_mem_octant_ball {R : ℝ} (hR : 2 ≤ R) :
    EuclideanSpace.single (0 : Fin 8) (1 : ℝ) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R ∩
      {w | (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
           (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)} := by
  refine ⟨?_, ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 8) (1 : ℝ)‖ = 1 := by
      simp
    linarith
  · change (∑ i : Fin 4, ((EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) ⟨i.val + 4, by omega⟩) ^ 2) <
      (∑ i : Fin 4, ((EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) ⟨i.val, by omega⟩) ^ 2)
    rw [e0_block1, e0_block2]
    norm_num

private lemma radial_point_blocks {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let w : EuclideanSpace ℝ (Fin 8) :=
      Real.sqrt r • EuclideanSpace.single 0 1 + Real.sqrt s • EuclideanSpace.single 4 1
    (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) = r ∧
    (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) = s := by
  intro w
  constructor
  · simp [w, Fin.sum_univ_four, Real.sq_sqrt hr]
  · simp [w, Fin.sum_univ_four, Real.sq_sqrt hs]

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  let W : EuclideanSpace ℝ (Fin 8) → ℝ := fun w =>
    (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) ^ 2 -
    (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) ^ 2
  have hex_k : ∀ k : ℕ, ∃ (Gk : EuclideanSpace ℝ (Fin 8) → ℝ) (lamk : ℝ),
      0 ≤ lamk ∧
      ContinuousOn Gk (Metric.closedBall 0 ((k : ℝ) + 2)) ∧
      ContDiffOn ℝ 3 Gk (Metric.ball 0 ((k : ℝ) + 2)) ∧
      (∃ f : ℝ → ℝ → ℝ,
        (∀ w, Gk w = f (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)
                       (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2)) ∧
        (∀ r s, f s r = -f r s)) ∧
      (∀ w ∈ Metric.ball 0 ((k : ℝ) + 2),
        (1 + ∑ i : Fin 8, (lineDeriv ℝ Gk w (EuclideanSpace.single i 1)) ^ 2) * (Δ Gk w) -
          ∑ i : Fin 8, ∑ j : Fin 8,
            lineDeriv ℝ Gk w (EuclideanSpace.single i 1) *
            lineDeriv ℝ Gk w (EuclideanSpace.single j 1) *
            lineDeriv ℝ (fun z => lineDeriv ℝ Gk z (EuclideanSpace.single i 1)) w
              (EuclideanSpace.single j 1) = 0) ∧
      (∀ w ∈ Metric.sphere 0 ((k : ℝ) + 2),
        Gk w = lamk * ((∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) -
                       (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2))) ∧
      (∀ w ∈ Metric.closedBall 0 ((k : ℝ) + 2),
        (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) ≤
          (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) → 0 ≤ Gk w) ∧
      Gk (EuclideanSpace.single 0 1) = 1 := by
    intro k
    set R : ℝ := (k : ℝ) + 2
    have hR : 2 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨Ffam, hF_all, hF0, hFcont⟩ := h3 R hR
    set Ω : Set (EuclideanSpace ℝ (Fin 8)) :=
      Metric.ball 0 R ∩
        {w | (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
             (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)}
    have hΩ_open : IsOpen Ω := octant_ball_isOpen R
    have hΩ_bdd : Bornology.IsBounded Ω := octant_ball_isBounded R
    have hR2_nonneg : 0 ≤ R ^ 2 := sq_nonneg R
    obtain ⟨hFR2_cont, hFR2_cd, hFR2_rad, hFR2_pde, hFR2_bc⟩ := hF_all (R ^ 2) hR2_nonneg
    have hW_le_FR2 : ∀ w ∈ closure Ω, W w ≤ Ffam (R ^ 2) w := by
      refine h2 Ω W (Ffam (R ^ 2)) hΩ_open hΩ_bdd
        contDiff_quartic.continuous.continuousOn
        (hFR2_cont.mono ((closure_octant_ball_subset R).trans Set.inter_subset_left))
        ((contDiff_quartic.of_le (by norm_num)).contDiffOn)
        ((hFR2_cd.of_le (by norm_num)).mono Set.inter_subset_left) ?_ ?_
      · intro w hw
        rw [hFR2_pde w hw.1]
        exact h1 w hw.2
      · intro w hw
        obtain ⟨hcl, hcase⟩ := frontier_octant_ball_cases R hw
        rcases hcase with hsph | hcone
        · rw [hFR2_bc w hsph]
          have hnorm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hsph
          have hsum :
              (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) +
              (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) = R ^ 2 := by
            rw [← norm_sq_eq_blocks w, hnorm]
          dsimp only [W]
          nlinarith
        · rw [radial_skew_eq_zero_on_cone hFR2_rad hcone]
          dsimp only [W]
          rw [hcone, sub_self]
    have h1_le_FR2 : (1 : ℝ) ≤ Ffam (R ^ 2) (EuclideanSpace.single 0 1) := by
      have he0_cl : EuclideanSpace.single (0 : Fin 8) (1 : ℝ) ∈ closure Ω :=
        subset_closure (e0_mem_octant_ball hR)
      have hle := hW_le_FR2 _ he0_cl
      have hWe0 : W (EuclideanSpace.single 0 1) = 1 := by
        dsimp only [W]
        rw [e0_block1, e0_block2]
        norm_num
      linarith
    have h1_mem : (1 : ℝ) ∈ Set.Icc (Ffam 0 (EuclideanSpace.single 0 1))
        (Ffam (R ^ 2) (EuclideanSpace.single 0 1)) := by
      rw [hF0]
      exact ⟨by norm_num, h1_le_FR2⟩
    obtain ⟨lamk, hlamk_mem, hlamk_eq⟩ :=
      intermediate_value_Icc hR2_nonneg hFcont h1_mem
    obtain ⟨hG_cont, hG_cd, hG_rad, hG_pde, hG_bc⟩ := hF_all lamk hlamk_mem.1
    refine ⟨Ffam lamk, lamk, hlamk_mem.1, hG_cont, hG_cd, hG_rad, hG_pde, hG_bc, ?_, hlamk_eq⟩
    intro w hw_cb hw_le
    by_cases hcone :
        (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) =
        (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2)
    · rw [radial_skew_eq_zero_on_cone hG_rad hcone]
    · have hlt :
          (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) <
          (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) := lt_of_le_of_ne hw_le hcone
      by_cases hball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R
      · by_contra hneg
        push Not at hneg
        let ε : ℝ := (-Ffam lamk w) / (2 * (R ^ 2 + 1))
        have hε_pos : 0 < ε := by
          have hden : 0 < 2 * (R ^ 2 + 1) := by positivity
          exact div_pos (neg_pos.mpr hneg) hden
        let q : EuclideanSpace ℝ (Fin 8) → ℝ := fun z => ε * ((∑ i : Fin 8, (z i) ^ 2) - R ^ 2)
        have hq_le : ∀ z ∈ closure Ω, q z ≤ Ffam lamk z := by
          refine h2 Ω q (Ffam lamk) hΩ_open hΩ_bdd
            (contDiff_quad ε R).continuous.continuousOn
            (hG_cont.mono ((closure_octant_ball_subset R).trans Set.inter_subset_left))
            (contDiff_quad ε R).contDiffOn
            ((hG_cd.of_le (by norm_num)).mono Set.inter_subset_left) ?_ ?_
          · intro z hz
            rw [hG_pde z hz.1]
            exact mseOp_quad_pos hε_pos R z
          · intro z hz
            obtain ⟨hcl, hcase⟩ := frontier_octant_ball_cases R hz
            have hq_nonpos : q z ≤ 0 := by
              have hznorm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl.1
              have hzsq : (∑ i : Fin 8, (z i) ^ 2) ≤ R ^ 2 := by
                rw [sum_sq_eq_blocks, ← norm_sq_eq_blocks]
                nlinarith [norm_nonneg z]
              dsimp only [q]
              nlinarith
            rcases hcase with hsph | hzc
            · rw [hG_bc z hsph]
              have hbc_nonneg : 0 ≤ lamk * ((∑ i : Fin 4, (z ⟨i.val, by omega⟩) ^ 2) -
                                            (∑ i : Fin 4, (z ⟨i.val + 4, by omega⟩) ^ 2)) :=
                mul_nonneg hlamk_mem.1 (sub_nonneg.mpr hcl.2)
              linarith
            · rw [radial_skew_eq_zero_on_cone hG_rad hzc]
              exact hq_nonpos
        have hqw : q w ≤ Ffam lamk w := hq_le w (subset_closure ⟨hball, hlt⟩)
        have hsum_nonneg : 0 ≤ ∑ i : Fin 8, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hqw_gt : Ffam lamk w < q w := by
          dsimp only [q, ε]
          have hden : 0 < 2 * (R ^ 2 + 1) := by positivity
          have h1 : (-Ffam lamk w) / (2 * (R ^ 2 + 1)) * (-R ^ 2) ≤
              (-Ffam lamk w) / (2 * (R ^ 2 + 1)) * ((∑ i : Fin 8, (w i) ^ 2) - R ^ 2) := by
            nlinarith [div_pos (neg_pos.mpr hneg) hden]
          have h2' : Ffam lamk w < (-Ffam lamk w) / (2 * (R ^ 2 + 1)) * (-R ^ 2) := by
            rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
            nlinarith
          linarith
        linarith
      · have hsph : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) R := by
          have hle : dist w 0 ≤ R := hw_cb
          have hnotlt : ¬ dist w 0 < R := hball
          exact le_antisymm hle (not_lt.mp hnotlt)
        rw [hG_bc w hsph]
        exact mul_nonneg hlamk_mem.1 (sub_nonneg.mpr hw_le)
  choose G lam hlam_nn hG_cont hG_cd hG_rad hG_pde hG_bc hG_nonneg hG_e0 using hex_k
  obtain ⟨F, hF_cd, φ, hφ_mono, hlim0, hlim1, hlim2⟩ :=
    h4 G lam hlam_nn hG_cont hG_cd hG_rad hG_pde hG_bc hG_nonneg hG_e0
  refine ⟨F, hF_cd, ?_, ?_, ?_⟩
  · let f : ℝ → ℝ → ℝ := fun r s =>
      if 0 ≤ r ∧ 0 ≤ s then
        F (Real.sqrt r • EuclideanSpace.single 0 1 + Real.sqrt s • EuclideanSpace.single 4 1)
      else 0
    refine ⟨f, ?_, ?_⟩
    · intro w
      have hr : 0 ≤ ∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hs : 0 ≤ ∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      dsimp only [f]
      rw [if_pos ⟨hr, hs⟩]
      let w' : EuclideanSpace ℝ (Fin 8) :=
        Real.sqrt (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) • EuclideanSpace.single 0 1 +
        Real.sqrt (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2) • EuclideanSpace.single 4 1
      have hbl := radial_point_blocks hr hs
      have hseq : ∀ m : ℕ, G (φ m) w = G (φ m) w' := fun m => by
        obtain ⟨fm, hm_rad, _⟩ := hG_rad (φ m)
        rw [hm_rad w, hm_rad w', hbl.1, hbl.2]
      have ht1 := hlim0 w
      have ht2 := hlim0 w'
      have ht1' : Filter.Tendsto (fun m => G (φ m) w') Filter.atTop (nhds (F w)) := by
        simpa [hseq] using ht1
      exact tendsto_nhds_unique ht1' ht2
    · intro r s
      by_cases h : 0 ≤ r ∧ 0 ≤ s
      · dsimp only [f]
        rw [if_pos ⟨h.2, h.1⟩, if_pos h]
        let w1 : EuclideanSpace ℝ (Fin 8) :=
          Real.sqrt r • EuclideanSpace.single 0 1 + Real.sqrt s • EuclideanSpace.single 4 1
        let w2 : EuclideanSpace ℝ (Fin 8) :=
          Real.sqrt s • EuclideanSpace.single 0 1 + Real.sqrt r • EuclideanSpace.single 4 1
        have hbl1 := radial_point_blocks h.1 h.2
        have hbl2 := radial_point_blocks h.2 h.1
        have hseq : ∀ m : ℕ, G (φ m) w2 = -G (φ m) w1 := fun m => by
          obtain ⟨fm, hm_rad, hm_skew⟩ := hG_rad (φ m)
          rw [hm_rad w2, hm_rad w1, hbl1.1, hbl1.2, hbl2.1, hbl2.2, hm_skew]
        have ht2 := hlim0 w2
        have ht1 := (hlim0 w1).neg
        have ht2' : Filter.Tendsto (fun m => -G (φ m) w1) Filter.atTop (nhds (F w2)) := by
          simpa [hseq] using ht2
        exact tendsto_nhds_unique ht2' ht1
      · dsimp only [f]
        have h' : ¬ (0 ≤ s ∧ 0 ≤ r) := fun ⟨hs, hr⟩ => h ⟨hr, hs⟩
        rw [if_neg h', if_neg h, neg_zero]
  · refine ⟨EuclideanSpace.single 0 1, ?_⟩
    have hconst : Filter.Tendsto (fun m => G (φ m) (EuclideanSpace.single 0 1))
        Filter.atTop (nhds (1 : ℝ)) := by
      simp [hG_e0]
    have hFe0 : F (EuclideanSpace.single 0 1) = 1 :=
      tendsto_nhds_unique (hlim0 (EuclideanSpace.single 0 1)) hconst
    rw [hFe0]
    norm_num
  · intro w
    have hev_ball : ∀ᶠ m in Filter.atTop,
        w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) (((φ m : ℕ) : ℝ) + 2) := by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖
      refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
      simp only [Metric.mem_ball, dist_zero_right]
      have hφ_ge : N ≤ φ m := le_trans hm (hφ_mono.id_le m)
      have hcast : (N : ℝ) ≤ ((φ m : ℕ) : ℝ) := Nat.cast_le.mpr hφ_ge
      linarith
    have hlim_lap : Filter.Tendsto (fun m => Δ (G (φ m)) w) Filter.atTop (nhds (Δ F w)) := by
      have hsum_lim : Filter.Tendsto
          (fun m => ∑ i : Fin 8,
            lineDeriv ℝ (fun z => lineDeriv ℝ (G (φ m)) z (EuclideanSpace.single i 1)) w
              (EuclideanSpace.single i 1))
          Filter.atTop
          (nhds (∑ i : Fin 8,
            lineDeriv ℝ (fun z => lineDeriv ℝ F z (EuclideanSpace.single i 1)) w
              (EuclideanSpace.single i 1))) :=
        tendsto_finsetSum Finset.univ fun i _ => hlim2 w i i
      rw [← laplacian_eq_sum_second_lineDeriv ((hF_cd.of_le (by norm_num)).contDiffAt)] at hsum_lim
      refine hsum_lim.congr' ?_
      filter_upwards [hev_ball] with m hm
      have hcd : ContDiffAt ℝ 2 (G (φ m)) w :=
        ((hG_cd (φ m)).of_le (by norm_num)).contDiffAt (Metric.isOpen_ball.mem_nhds hm)
      exact (laplacian_eq_sum_second_lineDeriv hcd).symm
    have hlim_grad : Filter.Tendsto
        (fun m => 1 + ∑ i : Fin 8, (lineDeriv ℝ (G (φ m)) w (EuclideanSpace.single i 1)) ^ 2)
        Filter.atTop
        (nhds (1 + ∑ i : Fin 8, (lineDeriv ℝ F w (EuclideanSpace.single i 1)) ^ 2)) :=
      tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun i _ => (hlim1 w i).pow 2)
    have hlim_hess : Filter.Tendsto
        (fun m => ∑ i : Fin 8, ∑ j : Fin 8,
          lineDeriv ℝ (G (φ m)) w (EuclideanSpace.single i 1) *
          lineDeriv ℝ (G (φ m)) w (EuclideanSpace.single j 1) *
          lineDeriv ℝ (fun z => lineDeriv ℝ (G (φ m)) z (EuclideanSpace.single i 1)) w
            (EuclideanSpace.single j 1))
        Filter.atTop
        (nhds (∑ i : Fin 8, ∑ j : Fin 8,
          lineDeriv ℝ F w (EuclideanSpace.single i 1) *
          lineDeriv ℝ F w (EuclideanSpace.single j 1) *
          lineDeriv ℝ (fun z => lineDeriv ℝ F z (EuclideanSpace.single i 1)) w
            (EuclideanSpace.single j 1))) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ =>
          ((hlim1 w i).mul (hlim1 w j)).mul (hlim2 w i j)
    have hlim_mse := (hlim_grad.mul hlim_lap).sub hlim_hess
    have hlim_zero : Filter.Tendsto
        (fun m =>
          (1 + ∑ i : Fin 8, (lineDeriv ℝ (G (φ m)) w (EuclideanSpace.single i 1)) ^ 2) *
            (Δ (G (φ m)) w) -
          ∑ i : Fin 8, ∑ j : Fin 8,
            lineDeriv ℝ (G (φ m)) w (EuclideanSpace.single i 1) *
            lineDeriv ℝ (G (φ m)) w (EuclideanSpace.single j 1) *
            lineDeriv ℝ (fun z => lineDeriv ℝ (G (φ m)) z (EuclideanSpace.single i 1)) w
              (EuclideanSpace.single j 1))
        Filter.atTop (nhds (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_ball] with m hm
      exact (hG_pde (φ m) w hm).symm
    exact tendsto_nhds_unique hlim_mse hlim_zero

end OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1
