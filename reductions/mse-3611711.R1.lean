import OMAStatements.S_mse_3611711
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mse_3611711_R1
open Metric Set
open OMA.S_mse_3611711 (Pair pt poly bound mesh guaranteed certificate)

/-- The disk lattice is a net even at the boundary. -/
def H1 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ z : ℂ, ‖z‖ ≤ 1 →
    ∃ u ∈ mesh k, dist z u ≤ 2 / (k : ℝ)

/-- The coefficient bound controls the modulus of continuity, and the
polynomial has the required normalization. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : Fin n → Pair),
    Differentiable ℂ (poly n a) ∧ HasDerivAt (poly n a) 1 0 ∧
    ∀ z u : ℂ, ‖z‖ ≤ 1 → ‖u‖ ≤ 1 →
      dist (poly n a z) (poly n a u) ≤ bound n a * dist z u

/-- Rational Taylor polynomials approximate a normalized dilation uniformly. -/
def H3 : Prop :=
  ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∀ t : ℝ, 0 < t → t < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (a : Fin n → Pair), ∀ z : ℂ, ‖z‖ ≤ 1 →
        dist (poly n a z) ((f ((t : ℂ) * z) - f 0) / (t : ℂ)) < ε

/-- A compact subset of a disk-free set admits separated, finitely many
rational holes covering it with a uniform margin at every larger radius. -/
def H4 : Prop :=
  ∀ (K U : Set ℂ), IsCompact K → K ⊆ U →
    ∀ r s : ℝ, r < s → (∀ x : ℂ, ¬ ball x r ⊆ U) →
      ∃ (ε : ℝ) (A : Finset Pair), 0 < ε ∧
        ∀ x ∈ K, (∀ w ∈ A, ε < dist x (pt w)) ∧
          ∃ w ∈ A, dist x (pt w) + ε < s

lemma mesh_norm {k : ℕ} {z : ℂ} (hz : z ∈ mesh k) : ‖z‖ ≤ 1 := by
  unfold mesh at hz
  exact (Finset.mem_filter.mp hz).2

private lemma certificate_sound (h1 : H1) (h2 : H2) {R : ℝ} :
    certificate R → ¬ guaranteed R := by
  rintro ⟨s, n, k, a, A, hs, hsR, hk, hA⟩ hg
  obtain ⟨w, hw⟩ := hg (poly n a) (h2 n a).1.differentiableOn
    (h2 n a).2.1.deriv (s : ℝ) (by exact_mod_cast hs) hsR
  have img (y : ℂ) (hy : y ∈ ball (0 : ℂ) 1) :
      (∀ v ∈ A, poly n a y ≠ pt v) ∧ ∃ v ∈ A, dist (poly n a y) (pt v) < (s : ℝ) := by
    have hyn : ‖y‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hy : ‖y‖ < 1).le
    obtain ⟨u, hu, hyu⟩ := h1 k hk y hyn
    have hb : 0 ≤ bound n a := by
      unfold bound
      positivity
    have hdist := (h2 n a).2.2 y u hyn (mesh_norm hu)
    have he := hdist.trans (mul_le_mul_of_nonneg_left hyu hb)
    obtain ⟨hsep, v, hv, hvd⟩ := hA u hu
    refine ⟨?_, v, hv, ?_⟩
    · intro v hv hEq
      have hle : dist (poly n a u) (pt v) ≤ bound n a * (2 / (k : ℝ)) := by
        rw [← hEq, dist_comm]
        exact he
      exact (not_lt_of_ge hle) (hsep v hv)
    · linarith [dist_triangle (poly n a y) (poly n a u) (pt v)]
  have hw0 : w ∈ ball w (s : ℝ) := mem_ball_self (by exact_mod_cast hs)
  obtain ⟨y, hy, hyw⟩ := hw hw0
  obtain ⟨_, v, hv, hvd⟩ := img y hy
  rw [hyw, dist_comm] at hvd
  obtain ⟨z, hz, hEq⟩ := hw (show pt v ∈ ball w (s : ℝ) from hvd)
  exact (img z hz).1 v hv hEq

private lemma certificate_complete (h3 : H3) (h4 : H4) {R : ℝ} :
    ¬ guaranteed R → certificate R := by
  classical
  intro h
  unfold guaranteed at h
  push Not at h
  obtain ⟨f, hf, hf0, r, hr, hrR, hfail⟩ := h
  have hR : 0 < R := hr.trans hrR
  obtain ⟨t, ht0, ht1⟩ := exists_between ((div_lt_one hR).2 hrR)
  have ht : 0 < t := (div_pos hr hR).trans ht0
  have hrt : r / t < R := (div_lt_iff₀ ht).2 (by
    have htr := (div_lt_iff₀ hR).1 ht0
    simpa [mul_comm] using htr)
  obtain ⟨s, hrs, hsR⟩ := exists_rat_btwn hrt
  have hs : 0 < s := by exact_mod_cast (div_pos hr ht).trans hrs
  let g : ℂ → ℂ := fun y => (y - f 0) / (t : ℂ)
  let F : ℂ → ℂ := fun z => g (f ((t : ℂ) * z))
  let K := F '' closedBall (0 : ℂ) 1
  let U := g '' (f '' ball (0 : ℂ) 1)
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hmap : MapsTo (fun z : ℂ => (t : ℂ) * z) (closedBall 0 1) (ball 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
    change dist ((t : ℂ) * z) 0 < 1
    rw [dist_zero_right, norm_mul, hnt]
    exact (mul_le_of_le_one_right ht.le hz').trans_lt ht1
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    have hcontg : Continuous g := (continuous_id.sub continuous_const).div_const _
    exact hcontg.comp_continuousOn (hf.continuousOn.comp
      (continuous_const.mul continuous_id).continuousOn hmap)
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨f ((t : ℂ) * z), ⟨_, hmap hz, rfl⟩, rfl⟩
  have hU (x : ℂ) : ¬ ball x (r / t) ⊆ U := by
    intro hsub
    apply hfail (f 0 + (t : ℂ) * x)
    intro y hy
    have heq : g y - x = (y - (f 0 + (t : ℂ) * x)) / (t : ℂ) := by
      dsimp [g]
      field_simp
      <;> ring
    have hgy : g y ∈ ball x (r / t) := by
      change dist (g y) x < r / t
      rw [dist_eq_norm, heq, norm_div, hnt, div_lt_div_iff_of_pos_right ht, ← dist_eq_norm]
      exact hy
    obtain ⟨v, hv, hvy⟩ := hsub hgy
    have hvy' : (v - f 0) / (t : ℂ) = (y - f 0) / (t : ℂ) := hvy
    have : v = y := by
      have he := (div_left_inj' htC).mp hvy'
      linear_combination he
    exact this ▸ hv
  obtain ⟨ε, A, hε, hA⟩ := h4 K U hK hKU (r / t) (s : ℝ) hrs hU
  obtain ⟨n, a, ha⟩ := h3 f hf hf0 t ht ht1 (ε / 3) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (bound n a * 2 / (ε / 3))
  let k := m + 1
  have hk : 0 < k := Nat.succ_pos _
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_succ m)
  have hb : bound n a * (2 / (k : ℝ)) < ε / 3 := by
    rw [← mul_div_assoc, div_lt_iff₀ hkR]
    have hm' := (div_lt_iff₀ (show 0 < ε / 3 by positivity)).mp (hm.trans_le hmk)
    simpa [mul_comm] using hm'
  refine ⟨s, n, k, a, A, hs, hsR, hk, ?_⟩
  intro z hz
  have hzn := mesh_norm hz
  have hzK : F z ∈ K := ⟨z, by simpa [mem_closedBall, dist_zero_right] using hzn, rfl⟩
  have hd : dist (poly n a z) (F z) < ε / 3 := ha z hzn
  obtain ⟨hsep, w, hw, hcov⟩ := hA (F z) hzK
  refine ⟨?_, w, hw, ?_⟩
  · intro v hv
    have hh := dist_triangle (F z) (poly n a z) (pt v)
    rw [dist_comm (F z) (poly n a z)] at hh
    linarith [hsep v hv]
  · linarith [dist_triangle (poly n a z) (F z) (pt w)]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_3611711.main := by
  intro h1 h2 h3 h4 R
  exact ⟨certificate_complete h3 h4, certificate_sound h1 h2⟩

end OMA.R_mse_3611711_R1
