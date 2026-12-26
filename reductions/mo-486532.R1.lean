import OMAStatements.S_mo_486532
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_486532

/-!
Reduction of Mahler's Problem 1 to a local bite-avoidance criterion

We factor the existence of an unbounded irreducible star body of finite type
into three components:
- `H1`: exact sublevel characterization of `interior K.points` and gauge
  antitonicity for star subbodies;
- `H2`: density of positive-gauge points in any finite-type star body
  (no finite-type star body contains a nonempty open cone);
- `H3`: existence of an unbounded finite-type star body satisfying the
  local bite-avoidance property at every finite boundary point `K.gauge p = 1`.
-/

namespace OMA.R_mo_486532_R1

def H1 : Prop :=
  ∀ (n : ℕ) (K : StarBody n),
    interior K.points = {x | K.gauge x < 1} ∧
    ∀ H : StarBody n, H.points ⊆ K.points → ∀ x, K.gauge x ≤ H.gauge x

def H2 : Prop :=
  ∀ (n : ℕ) (K : StarBody n),
    0 < n → (∃ A, Admissible K A) → Dense {x : Fin n → ℝ | 0 < K.gauge x}

def H3 : Prop :=
  ∃ (n : ℕ) (K : StarBody n),
    0 < n ∧ (∃ A, Admissible K A) ∧
    (∃ u : Fin n → ℝ, u ≠ 0 ∧ K.gauge u = 0) ∧
    ∀ (p : Fin n → ℝ), K.gauge p = 1 → ∀ δ : ℝ, 0 < δ →
      ∃ A : Matrix (Fin n) (Fin n) ℝ,
        A.det ≠ 0 ∧
        ENNReal.ofReal |A.det| < criticalDeterminant K ∧
        ∀ z : Fin n → ℤ, z ≠ 0 →
          K.gauge (A.mulVec (fun i => (z i : ℝ))) < 1 →
          (∀ i, |A.mulVec (fun j => (z j : ℝ)) i - p i| < δ) ∨
          (∀ i, |A.mulVec (fun j => (z j : ℝ)) i + p i| < δ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_486532.main := by
  intro h1 h2 h3
  rcases h3 with ⟨n, K, hn, hadm, ⟨u, hu_ne, hu_zero⟩, hbite⟩
  refine ⟨n, K, hn, hadm, ?_, ?_⟩
  · intro H hHK
    have hle : ∀ x, K.gauge x ≤ H.gauge x := (h1 n K).2 H hHK.subset
    obtain ⟨x₀, hx₀K, hx₀H⟩ := Set.exists_of_ssubset hHK
    have hx₀lt : K.gauge x₀ < H.gauge x₀ := by
      have hK0 : K.gauge x₀ ≤ 1 := hx₀K
      have hH0 : ¬ H.gauge x₀ ≤ 1 := hx₀H
      linarith
    have hWopen : IsOpen {x : Fin n → ℝ | K.gauge x < H.gauge x} :=
      isOpen_lt K.continuous H.continuous
    have hdense : Dense {x : Fin n → ℝ | 0 < K.gauge x} := h2 n K hn hadm
    obtain ⟨x₁, hx₁W, hx₁pos⟩ :=
      hdense.inter_open_nonempty {x | K.gauge x < H.gauge x} hWopen ⟨x₀, hx₀lt⟩
    have hx₁pos' : 0 < K.gauge x₁ := hx₁pos
    have hx₁lt : K.gauge x₁ < H.gauge x₁ := hx₁W
    let p : Fin n → ℝ := (K.gauge x₁)⁻¹ • x₁
    have hpK : K.gauge p = 1 := by
      dsimp [p]
      rw [K.homogeneous, abs_of_pos (inv_pos.mpr hx₁pos'), inv_mul_cancel₀ (ne_of_gt hx₁pos')]
    have hpH : 1 < H.gauge p := by
      dsimp [p]
      rw [H.homogeneous, abs_of_pos (inv_pos.mpr hx₁pos')]
      have := mul_lt_mul_of_pos_left hx₁lt (inv_pos.mpr hx₁pos')
      rwa [inv_mul_cancel₀ (ne_of_gt hx₁pos')] at this
    have hnegpH : 1 < H.gauge (-p) := by
      have hneg : -p = (-1 : ℝ) • p := by simp
      rw [hneg, H.homogeneous]
      simpa using hpH
    have hcont_p := Metric.continuousAt_iff.mp (H.continuous.continuousAt (x := p))
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := hcont_p (H.gauge p - 1) (sub_pos.mpr hpH)
    have hcont_np := Metric.continuousAt_iff.mp (H.continuous.continuousAt (x := -p))
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := hcont_np (H.gauge (-p) - 1) (sub_pos.mpr hnegpH)
    let δ : ℝ := min δ₁ δ₂
    have hδpos : 0 < δ := lt_min hδ₁pos hδ₂pos
    obtain ⟨A, hAdet, hAlt, hAbite⟩ := hbite p hpK δ hδpos
    have hHadm : Admissible H A := by
      refine ⟨hAdet, ?_⟩
      intro z hz hmem
      rw [(h1 n H).1] at hmem
      have hHlt : H.gauge (A.mulVec (fun i => (z i : ℝ))) < 1 := hmem
      have hKlt : K.gauge (A.mulVec (fun i => (z i : ℝ))) < 1 :=
        lt_of_le_of_lt (hle _) hHlt
      rcases hAbite z hz hKlt with hnear | hnear
      · have hdist : dist (A.mulVec (fun i => (z i : ℝ))) p < δ₁ := by
          refine lt_of_lt_of_le ?_ (min_le_left δ₁ δ₂)
          rw [dist_pi_lt_iff hδpos]
          intro i
          simpa [Real.dist_eq] using hnear i
        have hclose := hδ₁ hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
      · have hdist : dist (A.mulVec (fun i => (z i : ℝ))) (-p) < δ₂ := by
          refine lt_of_lt_of_le ?_ (min_le_right δ₁ δ₂)
          rw [dist_pi_lt_iff hδpos]
          intro i
          have hi := hnear i
          simpa [Real.dist_eq, sub_neg_eq_add] using hi
        have hclose := hδ₂ hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
    have hle_cd : criticalDeterminant H ≤ ENNReal.ofReal |A.det| :=
      sInf_le ⟨A, hHadm, rfl⟩
    exact ne_of_lt (lt_of_le_of_lt hle_cd hAlt)
  · intro R
    have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu_ne (funext hall)
    obtain ⟨i, hui⟩ := hex
    have hui_pos : 0 < |u i| := abs_pos.mpr hui
    let t : ℝ := (|R| + 1) / |u i|
    have ht_pos : 0 < t := div_pos (by positivity) hui_pos
    refine ⟨t • u, ?_, i, ?_⟩
    · change K.gauge (t • u) ≤ 1
      rw [K.homogeneous, hu_zero, mul_zero]
      linarith
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
      dsimp [t]
      rw [div_mul_cancel₀ _ (ne_of_gt hui_pos)]
      linarith [le_abs_self R]

end OMA.R_mo_486532_R1
