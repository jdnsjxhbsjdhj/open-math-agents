import OMAReductions.R_chem_chaos_four_reactions_two_molecules_R1

-- Credit: @longvvy

/-!
# Non-chaoticity of 3-species bimolecular reaction networks with a linear Lyapunov function

Proves `OMA.R_chem_chaos_four_reactions_two_molecules_R1.H2`: if a 3-species bimolecular
mass-action network of at most 4 reactions admits a linear functional `w : Fin 3 → ℝ` with
`w ⬝ Δ r ≥ 0` for all `r ∈ N` and `w ⬝ Δ r* > 0` for some `r* ∈ N`, then `¬ Chaotic (field N)`.

Proof architecture:
1. Universal Lyapunov entropy reduction (`coverEntropy_le_of_lyapunov`): for any continuous flow
   on a compact invariant set `K` and continuous `L : K → ℝ` nondecreasing along orbits,
   `coverEntropy (Φ 1) K ≤ coverEntropy (Φ 1) K₀` where `K₀ = {v ∈ K | ∀ t, L (Φ t v) = L v}`.
2. Applying this to `w ⬝ v` forces the rate of `r*` to vanish identically on `K₀`; by Grönwall
   uniqueness, `K₀` splits into at most two compact invariant subsets inside coordinate planes
   `v j = 0`, reducing to a 2-species bimolecular network with at most 3 reactions.
3. Every 2-species bimolecular network with at most 3 reactions has zero topological entropy:
   - Conservation law (`rank ≤ 1`) or linear Lyapunov (`rank = 2` without positive kernel)
     reduces to 1D invariant lines (monotone trajectories ⇒ polynomial covers ⇒ zero entropy).
   - Monotone (cooperative/competitive) 2D systems have unimodal trajectories (polynomial covers).
   - 1D-factored systems (`x' = y^a P(x)`) reduce via Lyapunov reduction to finitely many 1D lines.
   - The remaining 52 canonical networks (modulo `X ↔ Y` swap) consist of: 1 collinear-reactant
     network (merges to 2 reactions), 1 Lotka-Volterra center (strictly convex first integral +
     bounded-period periodic orbits ⇒ linear covers), 3 saddles (trapping basin + Volterra
     difference Lyapunov), and 47 globally stable networks (explicit separable Lyapunov functions).
-/

namespace OMA.P_chem_chaos_four_reactions_two_molecules_R1_H2

open OMA.S_chem_chaos_four_reactions_two_molecules
open OMA.R_chem_chaos_four_reactions_two_molecules_R1
open scoped BigOperators Topology Uniformity SetRel Finset
open Filter Set Metric

/-! ### Section 1: Compact invariant flows, Grönwall uniqueness, and Lipschitz continuity -/

/-- A compact invariant subset `K ⊆ {v ≥ 0}` with a global flow `Φ` for `V`. -/
structure IsCompactInvFlow (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (K : Set (Fin 3 → ℝ)) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop where
  compact : IsCompact K
  nonneg : ∀ v ∈ K, ∀ i, 0 ≤ v i
  zero : ∀ v ∈ K, Φ 0 v = v
  mem : ∀ v ∈ K, ∀ t, Φ t v ∈ K
  deriv : ∀ v ∈ K, ∀ t, HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t

private lemma norm_le_of_compact {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ K, ∀ i, |v i| ≤ M := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  refine ⟨max R 0, le_max_right _ _, fun v hv i => ?_⟩
  have h1 : ‖v‖ ≤ R := by
    have := hR hv
    simpa [mem_closedBall, dist_zero_right] using this
  have h2 : |v i| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  exact h2.trans (h1.trans (le_max_left _ _))

private lemma prod_pow_lipschitzOn (reac : Fin 3 → ℕ) {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ v ∈ K,
      |∏ j : Fin 3, u j ^ reac j - ∏ j : Fin 3, v j ^ reac j| ≤ C * dist u v := by
  obtain ⟨M, hM0, hM⟩ := norm_le_of_compact hK
  let M1 := max M 1
  have hM1_ge1 : 1 ≤ M1 := le_max_right _ _
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one hM1_ge1
  have hM_le : ∀ w ∈ K, ∀ j, |w j| ≤ M1 := fun w hw j => (hM w hw j).trans (le_max_left _ _)
  have hpow_bd : ∀ (k : ℕ) (w : Fin 3 → ℝ), w ∈ K → ∀ j, |w j ^ k| ≤ M1 ^ k := by
    intro k w hw j
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM_le w hw j) k
  have hpow_lip : ∀ (k : ℕ) (a b : ℝ), |a| ≤ M1 → |b| ≤ M1 →
      |a ^ k - b ^ k| ≤ (k : ℝ) * M1 ^ k * |a - b| := by
    intro k a b ha hb
    induction k with
    | zero => simp
    | succ n ih =>
      have hsplit : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
      rw [hsplit]
      have h1 : |a * (a ^ n - b ^ n)| ≤ M1 * ((n : ℝ) * M1 ^ n * |a - b|) := by
        rw [abs_mul]
        exact mul_le_mul ha ih (abs_nonneg _) (by positivity)
      have h2 : |(a - b) * b ^ n| ≤ |a - b| * M1 ^ n := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb n) (abs_nonneg _)
      have hM1_pow : M1 ^ n ≤ M1 ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hM1_ge1
      calc |a * (a ^ n - b ^ n) + (a - b) * b ^ n|
          ≤ |a * (a ^ n - b ^ n)| + |(a - b) * b ^ n| := abs_add_le _ _
        _ ≤ M1 * ((n : ℝ) * M1 ^ n * |a - b|) + |a - b| * M1 ^ n := add_le_add h1 h2
        _ = ((n : ℝ) * M1 ^ (n + 1) + M1 ^ n) * |a - b| := by ring
        _ ≤ ((n : ℝ) * M1 ^ (n + 1) + M1 ^ (n + 1)) * |a - b| := by
            gcongr
        _ = ((n + 1 : ℕ) : ℝ) * M1 ^ (n + 1) * |a - b| := by push_cast; ring
  let D : ℝ := (∑ j : Fin 3, (reac j : ℝ)) * M1 ^ (reac 0 + reac 1 + reac 2)
  refine ⟨D, by positivity, fun u hu v hv => ?_⟩
  have hprod : ∀ w : Fin 3 → ℝ, ∏ j : Fin 3, w j ^ reac j =
      w 0 ^ reac 0 * w 1 ^ reac 1 * w 2 ^ reac 2 := by
    intro w
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod u, hprod v]
  set a0 := u 0 ^ reac 0; set a1 := u 1 ^ reac 1; set a2 := u 2 ^ reac 2
  set b0 := v 0 ^ reac 0; set b1 := v 1 ^ reac 1; set b2 := v 2 ^ reac 2
  have htele : a0 * a1 * a2 - b0 * b1 * b2 =
      (a0 - b0) * a1 * a2 + b0 * (a1 - b1) * a2 + b0 * b1 * (a2 - b2) := by ring
  rw [htele]
  have hd : ∀ j : Fin 3, |u j - v j| ≤ dist u v := fun j => by
    simpa [Real.dist_eq] using dist_le_pi_dist u v j
  have ht0 : |(a0 - b0) * a1 * a2| ≤
      (reac 0 : ℝ) * M1 ^ (reac 0 + reac 1 + reac 2) * dist u v := by
    rw [abs_mul, abs_mul]
    have h0 := (hpow_lip (reac 0) (u 0) (v 0) (hM_le u hu 0) (hM_le v hv 0)).trans
      (mul_le_mul_of_nonneg_left (hd 0) (by positivity))
    calc |a0 - b0| * |a1| * |a2|
        ≤ ((reac 0 : ℝ) * M1 ^ reac 0 * dist u v) * M1 ^ reac 1 * M1 ^ reac 2 := by
          gcongr
          · exact hpow_bd (reac 1) u hu 1
          · exact hpow_bd (reac 2) u hu 2
      _ = (reac 0 : ℝ) * M1 ^ (reac 0 + reac 1 + reac 2) * dist u v := by
          rw [pow_add, pow_add]; ring
  have ht1 : |b0 * (a1 - b1) * a2| ≤
      (reac 1 : ℝ) * M1 ^ (reac 0 + reac 1 + reac 2) * dist u v := by
    rw [abs_mul, abs_mul]
    have h1 := (hpow_lip (reac 1) (u 1) (v 1) (hM_le u hu 1) (hM_le v hv 1)).trans
      (mul_le_mul_of_nonneg_left (hd 1) (by positivity))
    calc |b0| * |a1 - b1| * |a2|
        ≤ M1 ^ reac 0 * ((reac 1 : ℝ) * M1 ^ reac 1 * dist u v) * M1 ^ reac 2 := by
          gcongr
          · exact hpow_bd (reac 0) v hv 0
          · exact hpow_bd (reac 2) u hu 2
      _ = (reac 1 : ℝ) * M1 ^ (reac 0 + reac 1 + reac 2) * dist u v := by
          rw [pow_add, pow_add]; ring
  have ht2 : |b0 * b1 * (a2 - b2)| ≤
      (reac 2 : ℝ) * M1 ^ (reac 0 + reac 1 + reac 2) * dist u v := by
    rw [abs_mul, abs_mul]
    have h2 := (hpow_lip (reac 2) (u 2) (v 2) (hM_le u hu 2) (hM_le v hv 2)).trans
      (mul_le_mul_of_nonneg_left (hd 2) (by positivity))
    calc |b0| * |b1| * |a2 - b2|
        ≤ M1 ^ reac 0 * M1 ^ reac 1 * ((reac 2 : ℝ) * M1 ^ reac 2 * dist u v) := by
          gcongr
          · exact hpow_bd (reac 0) v hv 0
          · exact hpow_bd (reac 1) v hv 1
      _ = (reac 2 : ℝ) * M1 ^ (reac 0 + reac 1 + reac 2) * dist u v := by
          rw [pow_add, pow_add]; ring
  have hsum_fin3 : (∑ j : Fin 3, (reac j : ℝ)) = reac 0 + reac 1 + reac 2 := by
    simp [Fin.sum_univ_three, add_assoc]
  calc |(a0 - b0) * a1 * a2 + b0 * (a1 - b1) * a2 + b0 * b1 * (a2 - b2)|
      ≤ |(a0 - b0) * a1 * a2 + b0 * (a1 - b1) * a2| + |b0 * b1 * (a2 - b2)| := abs_add_le _ _
    _ ≤ |(a0 - b0) * a1 * a2| + |b0 * (a1 - b1) * a2| + |b0 * b1 * (a2 - b2)| := by
        linarith [abs_add_le ((a0 - b0) * a1 * a2) (b0 * (a1 - b1) * a2)]
    _ ≤ _ := add_le_add (add_le_add ht0 ht1) ht2
    _ = D * dist u v := by simp only [D, hsum_fin3]; ring

private lemma field_lipschitzOn (N : List Reaction) {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) :
    ∃ L : NNReal, LipschitzOnWith L (field N) K := by
  have hlist : ∀ l : List Reaction, ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ v ∈ K, ∀ i : Fin 3,
      |field l u i - field l v i| ≤ C * dist u v := by
    intro l
    induction l with
    | nil =>
      exact ⟨0, le_refl _, fun _ _ _ _ _ => by simp [field]⟩
    | cons r t ih =>
      obtain ⟨Ct, hCt0, hCt⟩ := ih
      obtain ⟨Cr, hCr0, hCr⟩ := prod_pow_lipschitzOn r.reac hK
      let B : ℝ := |r.k| * ((r.prod 0 : ℝ) + r.reac 0 + r.prod 1 + r.reac 1 + r.prod 2 + r.reac 2)
      refine ⟨B * Cr + Ct, by positivity, fun u hu v hv i => ?_⟩
      simp only [field, List.map_cons, List.sum_cons]
      have hdiff : ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ => by ring
      rw [hdiff]
      have hcoef : |r.k * ((r.prod i : ℝ) - r.reac i)| ≤ B := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h1 : |(r.prod i : ℝ) - r.reac i| ≤ (r.prod i : ℝ) + r.reac i := by
          calc |(r.prod i : ℝ) - r.reac i|
              ≤ |(r.prod i : ℝ)| + |(r.reac i : ℝ)| := abs_sub _ _
            _ = (r.prod i : ℝ) + r.reac i := by
                rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        have hp0 : (0 : ℝ) ≤ r.prod 0 := Nat.cast_nonneg _
        have hr0 : (0 : ℝ) ≤ r.reac 0 := Nat.cast_nonneg _
        have hp1 : (0 : ℝ) ≤ r.prod 1 := Nat.cast_nonneg _
        have hr1 : (0 : ℝ) ≤ r.reac 1 := Nat.cast_nonneg _
        have hp2 : (0 : ℝ) ≤ r.prod 2 := Nat.cast_nonneg _
        have hr2 : (0 : ℝ) ≤ r.reac 2 := Nat.cast_nonneg _
        fin_cases i <;> exact h1.trans (by dsimp; linarith)
      have hhead : |r.k * ((r.prod i : ℝ) - r.reac i) * ∏ j, u j ^ r.reac j -
          r.k * ((r.prod i : ℝ) - r.reac i) * ∏ j, v j ^ r.reac j| ≤ B * Cr * dist u v := by
        rw [← mul_sub, abs_mul]
        calc |r.k * ((r.prod i : ℝ) - r.reac i)| *
              |∏ j, u j ^ r.reac j - ∏ j, v j ^ r.reac j|
            ≤ B * (Cr * dist u v) := mul_le_mul hcoef (hCr u hu v hv) (abs_nonneg _) (by positivity)
          _ = B * Cr * dist u v := by ring
      calc _ ≤ |r.k * ((r.prod i : ℝ) - r.reac i) * ∏ j, u j ^ r.reac j -
                r.k * ((r.prod i : ℝ) - r.reac i) * ∏ j, v j ^ r.reac j| +
              |field t u i - field t v i| := abs_add_le _ _
        _ ≤ B * Cr * dist u v + Ct * dist u v := add_le_add hhead (hCt u hu v hv i)
        _ = (B * Cr + Ct) * dist u v := by ring
  obtain ⟨C, hC0, hC⟩ := hlist N
  refine ⟨Real.toNNReal C, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal C hC0]
  intro u hu v hv
  rw [dist_pi_le_iff (by positivity)]
  intro i
  simpa [Real.dist_eq] using hC u hu v hv i

private lemma dist_flow_le {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {L : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith L V K)
    {u v : Fin 3 → ℝ} (hu : u ∈ K) (hv : v ∈ K) (t : ℝ) :
    dist (Φ t u) (Φ t v) ≤ dist u v * Real.exp ((L : ℝ) * |t|) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    have h := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => V) (s := fun _ => K) (K := L)
      (f := fun τ => Φ τ u) (g := fun τ => Φ τ v) (a := 0) (b := t) (δ := dist u v)
      (fun _ _ => hlip)
      (fun τ _ => (hflow.deriv u hu τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hflow.deriv u hu τ).hasDerivWithinAt)
      (fun τ _ => hflow.mem u hu τ)
      (fun τ _ => (hflow.deriv v hv τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hflow.deriv v hv τ).hasDerivWithinAt)
      (fun τ _ => hflow.mem v hv τ)
      (by simp [hflow.zero u hu, hflow.zero v hv])
      t ⟨ht, le_refl t⟩
    simpa [sub_zero] using h
  · push Not at ht
    have hneg : 0 ≤ -t := by linarith
    rw [abs_of_neg ht]
    have hlip_neg : LipschitzOnWith L (fun x => -V x) K := by
      rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
      intro x hx y hy
      simpa [dist_neg_neg] using hlip x hx y hy
    have hderiv_rev : ∀ w ∈ K, ∀ τ, HasDerivAt (fun s => Φ (-s) w) (-V (Φ (-τ) w)) τ := by
      intro w hw τ
      have h1 := (hflow.deriv w hw (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using h1
    have h := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ x => -V x) (s := fun _ => K) (K := L)
      (f := fun τ => Φ (-τ) u) (g := fun τ => Φ (-τ) v) (a := 0) (b := -t) (δ := dist u v)
      (fun _ _ => hlip_neg)
      (fun τ _ => (hderiv_rev u hu τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hderiv_rev u hu τ).hasDerivWithinAt)
      (fun τ _ => hflow.mem u hu (-τ))
      (fun τ _ => (hderiv_rev v hv τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hderiv_rev v hv τ).hasDerivWithinAt)
      (fun τ _ => hflow.mem v hv (-τ))
      (by simp [hflow.zero u hu, hflow.zero v hv])
      (-t) ⟨hneg, le_refl (-t)⟩
    simpa [sub_zero] using h

private lemma flow_add {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {L : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith L V K)
    {v : Fin 3 → ℝ} (hv : v ∈ K) (s t : ℝ) :
    Φ (s + t) v = Φ s (Φ t v) := by
  have htv : Φ t v ∈ K := hflow.mem v hv t
  have h1 : ∀ τ, HasDerivAt (fun r => Φ (r + t) v) (V (Φ (τ + t) v)) τ := by
    intro τ
    have h := (hflow.deriv v hv (τ + t)).scomp τ ((hasDerivAt_id τ).add_const t)
    simpa [Function.comp_def] using h
  have h2 : ∀ τ, HasDerivAt (fun r => Φ r (Φ t v)) (V (Φ τ (Φ t v))) τ :=
    fun τ => hflow.deriv (Φ t v) htv τ
  by_cases hs : 0 ≤ s
  · have h := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => V) (s := fun _ => K) (K := L)
      (f := fun τ => Φ (τ + t) v) (g := fun τ => Φ τ (Φ t v)) (a := 0) (b := s) (δ := 0)
      (fun _ _ => hlip)
      (fun τ _ => (h1 τ).continuousAt.continuousWithinAt)
      (fun τ _ => (h1 τ).hasDerivWithinAt)
      (fun τ _ => hflow.mem v hv (τ + t))
      (fun τ _ => (h2 τ).continuousAt.continuousWithinAt)
      (fun τ _ => (h2 τ).hasDerivWithinAt)
      (fun τ _ => hflow.mem (Φ t v) htv τ)
      (by simp [hflow.zero (Φ t v) htv])
      s ⟨hs, le_refl s⟩
    simp only [zero_mul] at h
    exact dist_le_zero.mp h
  · push Not at hs
    have hneg : 0 ≤ -s := by linarith
    have hlip_neg : LipschitzOnWith L (fun x => -V x) K := by
      rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
      intro x hx y hy
      simpa [dist_neg_neg] using hlip x hx y hy
    have h1' : ∀ τ, HasDerivAt (fun r => Φ (-r + t) v) (-V (Φ (-τ + t) v)) τ := by
      intro τ
      have h := (h1 (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using h
    have h2' : ∀ τ, HasDerivAt (fun r => Φ (-r) (Φ t v)) (-V (Φ (-τ) (Φ t v))) τ := by
      intro τ
      have h := (h2 (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using h
    have h := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ x => -V x) (s := fun _ => K) (K := L)
      (f := fun τ => Φ (-τ + t) v) (g := fun τ => Φ (-τ) (Φ t v)) (a := 0) (b := -s) (δ := 0)
      (fun _ _ => hlip_neg)
      (fun τ _ => (h1' τ).continuousAt.continuousWithinAt)
      (fun τ _ => (h1' τ).hasDerivWithinAt)
      (fun τ _ => hflow.mem v hv (-τ + t))
      (fun τ _ => (h2' τ).continuousAt.continuousWithinAt)
      (fun τ _ => (h2' τ).hasDerivWithinAt)
      (fun τ _ => hflow.mem (Φ t v) htv (-τ))
      (by simp [hflow.zero (Φ t v) htv])
      (-s) ⟨hneg, le_refl (-s)⟩
    simp only [zero_mul, neg_neg] at h
    exact dist_le_zero.mp h

private lemma flow_iterate {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {L : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith L V K)
    {v : Fin 3 → ℝ} (hv : v ∈ K) (n : ℕ) :
    (Φ 1)^[n] v = Φ (n : ℝ) v := by
  induction n with
  | zero => simp [hflow.zero v hv]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← flow_add hflow hlip hv 1 (k : ℝ)]
    push_cast
    rw [add_comm]

private lemma flow_speed_bound {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {L : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith L V K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ K, ∀ s t : ℝ, dist (Φ s v) (Φ t v) ≤ B * |s - t| := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · exact ⟨0, le_refl _, fun _ hv => False.elim hv⟩
  obtain ⟨R, hR⟩ := hflow.compact.isBounded.subset_closedBall v0
  let B : ℝ := ‖V v0‖ + (L : ℝ) * max R 0
  have hB0 : 0 ≤ B := by positivity
  have hVbd : ∀ w ∈ K, ‖V w‖ ≤ B := by
    intro w hw
    have hdw : dist w v0 ≤ max R 0 := by
      have : dist w v0 ≤ R := hR hw
      exact this.trans (le_max_left _ _)
    have hlipw : dist (V w) (V v0) ≤ (L : ℝ) * dist w v0 :=
      (lipschitzOnWith_iff_dist_le_mul.mp hlip) w hw v0 hv0
    calc ‖V w‖
        ≤ ‖V v0‖ + dist (V w) (V v0) := by
          rw [dist_eq_norm]
          simpa [add_comm] using norm_le_norm_add_norm_sub' (V w) (V v0)
      _ ≤ ‖V v0‖ + (L : ℝ) * dist w v0 := by linarith
      _ ≤ ‖V v0‖ + (L : ℝ) * max R 0 := by gcongr
  refine ⟨B, hB0, fun v hv s t => ?_⟩
  have hderiv : ∀ τ, ‖deriv (fun r => Φ r v) τ‖ ≤ B := fun τ => by
    rw [(hflow.deriv v hv τ).deriv]
    exact hVbd (Φ τ v) (hflow.mem v hv τ)
  have hdiff : Differentiable ℝ (fun r => Φ r v) := fun τ => (hflow.deriv v hv τ).differentiableAt
  have hlip_t : LipschitzWith (Real.toNNReal B) (fun r => Φ r v) :=
    lipschitzWith_of_nnnorm_deriv_le hdiff fun τ => by
      have := hderiv τ
      rwa [← Real.coe_toNNReal B hB0] at this
  have hd := hlip_t.dist_le_mul s t
  rw [Real.coe_toNNReal B hB0] at hd
  simpa [Real.dist_eq] using hd

/-- Grönwall vanishing on an invariant coordinate subspace `S : Finset (Fin 3)`. -/
private lemma invariant_subspace_zero {N : List Reaction} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hflow : IsCompactInvFlow (field N) K Φ)
    (S : Finset (Fin 3))
    (hinv : ∀ r ∈ N, (∃ i ∈ S, 0 < r.prod i) → ∃ j ∈ S, 0 < r.reac j)
    {v : Fin 3 → ℝ} (hv : v ∈ K) {t0 : ℝ} (ht0 : ∀ i ∈ S, Φ t0 v i = 0) :
    ∀ t : ℝ, ∀ i ∈ S, Φ t v i = 0 := by
  obtain ⟨M, hM0, hM⟩ := norm_le_of_compact hflow.compact
  let M1 := max M 1
  have hM1_ge1 : 1 ≤ M1 := le_max_right _ _
  have hM_le : ∀ w ∈ K, ∀ j, |w j| ≤ M1 := fun w hw j => (hM w hw j).trans (le_max_left _ _)
  -- For any w ∈ K and i ∈ S, |field N w i| ≤ C * max_{j ∈ S} |w j|.
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K, ∀ i ∈ S,
      |field N w i| ≤ C * ‖fun j : S => w j.1‖ := by
    let C : ℝ := (N.map fun r =>
      |r.k| * ((r.prod 0 : ℝ) + r.reac 0 + r.prod 1 + r.reac 1 + r.prod 2 + r.reac 2) *
        M1 ^ (r.reac 0 + r.reac 1 + r.reac 2)).sum
    have hC0 : 0 ≤ C := List.sum_nonneg (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, _, rfl⟩ := hx
      positivity)
    refine ⟨C, hC0, fun w hw i hi => ?_⟩
    -- Prove term-by-term bound on each reaction in N
    have hterm : ∀ r ∈ N,
        |r.k * ((r.prod i : ℝ) - r.reac i) * ∏ j : Fin 3, w j ^ r.reac j| ≤
        (|r.k| * ((r.prod 0 : ℝ) + r.reac 0 + r.prod 1 + r.reac 1 + r.prod 2 + r.reac 2) *
          M1 ^ (r.reac 0 + r.reac 1 + r.reac 2)) * ‖fun j : S => w j.1‖ := by
      intro r hr
      by_cases hzero : r.prod i = 0 ∧ r.reac i = 0
      · simp [hzero.1, hzero.2]; positivity
      · have hex : ∃ j ∈ S, 0 < r.reac j := by
          by_cases hri : 0 < r.reac i
          · exact ⟨i, hi, hri⟩
          · have hri0 : r.reac i = 0 := by omega
            have hpi : 0 < r.prod i := by
              by_contra h
              exact hzero ⟨by omega, hri0⟩
            exact hinv r hr ⟨i, hi, hpi⟩
        obtain ⟨j0, hj0S, hj0pos⟩ := hex
        have hcoef : |r.k * ((r.prod i : ℝ) - r.reac i)| ≤
            |r.k| * ((r.prod 0 : ℝ) + r.reac 0 + r.prod 1 + r.reac 1 + r.prod 2 + r.reac 2) := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have h1 : |(r.prod i : ℝ) - r.reac i| ≤ (r.prod i : ℝ) + r.reac i := by
            calc |(r.prod i : ℝ) - r.reac i|
                ≤ |(r.prod i : ℝ)| + |(r.reac i : ℝ)| := abs_sub _ _
              _ = (r.prod i : ℝ) + r.reac i := by
                  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
          have hp0 : (0 : ℝ) ≤ r.prod 0 := Nat.cast_nonneg _
          have hr0 : (0 : ℝ) ≤ r.reac 0 := Nat.cast_nonneg _
          have hp1 : (0 : ℝ) ≤ r.prod 1 := Nat.cast_nonneg _
          have hr1 : (0 : ℝ) ≤ r.reac 1 := Nat.cast_nonneg _
          have hp2 : (0 : ℝ) ≤ r.prod 2 := Nat.cast_nonneg _
          have hr2 : (0 : ℝ) ≤ r.reac 2 := Nat.cast_nonneg _
          fin_cases i <;> exact h1.trans (by dsimp; linarith)
        have hprod_le : |∏ j : Fin 3, w j ^ r.reac j| ≤
            M1 ^ (r.reac 0 + r.reac 1 + r.reac 2) * ‖fun j : S => w j.1‖ := by
          have hj0_norm : |w j0| ≤ ‖fun j : S => w j.1‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j : S => w j.1) ⟨j0, hj0S⟩
          have hfac : |w j0 ^ r.reac j0| ≤ M1 ^ r.reac j0 * ‖fun j : S => w j.1‖ := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj0pos)
            rw [hm, pow_succ, abs_mul, abs_pow, pow_succ]
            have h1 : |w j0| ^ m ≤ M1 ^ m := pow_le_pow_left₀ (abs_nonneg _) (hM_le w hw j0) m
            have h2 : M1 ^ m ≤ M1 ^ m * M1 := le_mul_of_one_le_right (by positivity) hM1_ge1
            calc |w j0| ^ m * |w j0|
                ≤ M1 ^ m * ‖fun j : S => w j.1‖ :=
                  mul_le_mul h1 hj0_norm (abs_nonneg _) (by positivity)
              _ ≤ (M1 ^ m * M1) * ‖fun j : S => w j.1‖ :=
                  mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          have hall : ∀ j : Fin 3, |w j ^ r.reac j| ≤ M1 ^ r.reac j := fun j => by
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hM_le w hw j) _
          simp only [Fin.prod_univ_three, abs_mul]
          fin_cases j0
          · dsimp at hfac
            have h01 := mul_le_mul hfac (hall 1) (abs_nonneg _) (by positivity)
            have h012 := mul_le_mul h01 (hall 2) (abs_nonneg _) (by positivity)
            calc |w 0 ^ r.reac 0| * |w 1 ^ r.reac 1| * |w 2 ^ r.reac 2|
                ≤ (M1 ^ r.reac 0 * ‖fun j : S => w j.1‖) * M1 ^ r.reac 1 * M1 ^ r.reac 2 := h012
              _ = M1 ^ (r.reac 0 + r.reac 1 + r.reac 2) * ‖fun j : S => w j.1‖ := by
                  rw [pow_add, pow_add]; ring
          · dsimp at hfac
            have h01 := mul_le_mul (hall 0) hfac (abs_nonneg _) (by positivity)
            have h012 := mul_le_mul h01 (hall 2) (abs_nonneg _) (by positivity)
            calc |w 0 ^ r.reac 0| * |w 1 ^ r.reac 1| * |w 2 ^ r.reac 2|
                ≤ M1 ^ r.reac 0 * (M1 ^ r.reac 1 * ‖fun j : S => w j.1‖) * M1 ^ r.reac 2 := h012
              _ = M1 ^ (r.reac 0 + r.reac 1 + r.reac 2) * ‖fun j : S => w j.1‖ := by
                  rw [pow_add, pow_add]; ring
          · dsimp at hfac
            have h01 := mul_le_mul (hall 0) (hall 1) (abs_nonneg _) (by positivity)
            have h012 := mul_le_mul h01 hfac (abs_nonneg _) (by positivity)
            calc |w 0 ^ r.reac 0| * |w 1 ^ r.reac 1| * |w 2 ^ r.reac 2|
                ≤ M1 ^ r.reac 0 * M1 ^ r.reac 1 * (M1 ^ r.reac 2 * ‖fun j : S => w j.1‖) := h012
              _ = M1 ^ (r.reac 0 + r.reac 1 + r.reac 2) * ‖fun j : S => w j.1‖ := by
                  rw [pow_add, pow_add]; ring
        rw [abs_mul]
        calc _ ≤ (|r.k| * ((r.prod 0 : ℝ) + r.reac 0 + r.prod 1 + r.reac 1 + r.prod 2 + r.reac 2)) *
                  (M1 ^ (r.reac 0 + r.reac 1 + r.reac 2) * ‖fun j : S => w j.1‖) :=
              mul_le_mul hcoef hprod_le (abs_nonneg _) (by positivity)
          _ = _ := by ring
    -- Sum the term-by-term bounds
    have hsum_abs : ∀ (l : List Reaction) (f g : Reaction → ℝ),
        (∀ r ∈ l, |f r| ≤ g r) → |(l.map f).sum| ≤ (l.map g).sum := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans (add_le_add
          (hfg r (List.mem_cons_self ..))
          (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)))
    have hmul_sum : ∀ (l : List Reaction) (g : Reaction → ℝ) (a : ℝ),
        (l.map fun r => g r * a).sum = (l.map g).sum * a := by
      intro l g a
      induction l with
      | nil => simp
      | cons r t ih => simp [ih, add_mul]
    rw [field, ← hmul_sum]
    exact hsum_abs N _ _ hterm
  obtain ⟨C, hC0, hC⟩ := hbd
  let g : ℝ → (S → ℝ) := fun τ j => Φ τ v j.1
  let g' : ℝ → (S → ℝ) := fun τ j => field N (Φ τ v) j.1
  have hg_deriv : ∀ τ, HasDerivAt g (g' τ) τ := fun τ =>
    hasDerivAt_pi.mpr fun j => (hasDerivAt_pi.mp (hflow.deriv v hv τ)) j.1
  have hg_zero : g t0 = 0 := funext fun j => ht0 j.1 j.2
  have hg_bound : ∀ τ, ‖g' τ‖ ≤ C * ‖g τ‖ := fun τ => by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    simpa [Real.norm_eq_abs, g', g] using hC (Φ τ v) (hflow.mem v hv τ) j.1 j.2
  intro t i hi
  by_cases ht : t0 ≤ t
  · have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := g) (f' := g') (K := C) (a := t0) (b := t)
      (fun τ _ => (hg_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hg_deriv τ).hasDerivWithinAt)
      hg_zero
      (fun τ _ => hg_bound τ)
      t ⟨ht, le_refl t⟩
    exact congrFun h0 ⟨i, hi⟩
  · push Not at ht
    let h : ℝ → (S → ℝ) := fun τ => g (-τ)
    let h' : ℝ → (S → ℝ) := fun τ => -g' (-τ)
    have hh_deriv : ∀ τ, HasDerivAt h (h' τ) τ := fun τ => by
      have hd := (hg_deriv (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa [h, h', Function.comp_def] using hd
    have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := h) (f' := h') (K := C) (a := -t0) (b := -t)
      (fun τ _ => (hh_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hh_deriv τ).hasDerivWithinAt)
      (by simp [h, hg_zero])
      (fun τ _ => by simpa [h', h] using hg_bound (-τ))
      (-t) ⟨by linarith, le_refl _⟩
    simpa [h, g] using congrFun h0 ⟨i, hi⟩

private lemma fin3_third {a b c d : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  revert a b c d; decide

private lemma list_mem_eq_zero_of_sum_eq_zero {l : List ℝ} (hnn : ∀ x ∈ l, 0 ≤ x)
    (hsum : l.sum = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a tl ih =>
    simp only [List.sum_cons] at hsum
    have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
    have htl_nn : ∀ x ∈ tl, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    have htl_sum : 0 ≤ tl.sum := List.sum_nonneg htl_nn
    have ha0 : a = 0 := by linarith
    have htl0 : tl.sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact ha0
    · exact ih htl_nn htl0 x hxtl

/-- If `x_i(t) * x_j(t) = 0` along a trajectory of a mass-action network with `k > 0`,
then either `x_i(t) = 0` for all `t` or `x_j(t) = 0` for all `t`. -/
private lemma bimolecular_vanish_split {N : List Reaction} (hk : ∀ r ∈ N, 0 < r.k)
    {K : Set (Fin 3 → ℝ)} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hflow : IsCompactInvFlow (field N) K Φ)
    {i j : Fin 3} (hij : i ≠ j) {v : Fin 3 → ℝ} (hv : v ∈ K)
    (hprod : ∀ t, Φ t v i * Φ t v j = 0) :
    (∀ t, Φ t v i = 0) ∨ (∀ t, Φ t v j = 0) := by
  by_contra hneither
  push Not at hneither
  obtain ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ := hneither
  have ht2_pos : 0 < Φ t2 v j := lt_of_le_of_ne (hflow.nonneg _ (hflow.mem v hv t2) j) ht2.symm
  -- By continuity of `t ↦ Φ t v j`, there is an open interval around `t2` where `Φ t v j > 0`.
  have hcont_j : Continuous (fun t => Φ t v j) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((hasDerivAt_pi.mp (hflow.deriv v hv t)) j).continuousAt
  obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp (hcont_j.continuousAt (x := t2))
    (Φ t2 v j) ht2_pos
  have hj_pos_on : ∀ t ∈ Ioo (t2 - δ) (t2 + δ), 0 < Φ t v j := by
    intro t ht
    have hdist : dist t t2 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have := hball hdist
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  have hi_zero_on : ∀ t ∈ Ioo (t2 - δ) (t2 + δ), Φ t v i = 0 := by
    intro t ht
    have h0 := hprod t
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (hj_pos_on t ht))
  -- On `(t2 - δ, t2 + δ)`, the derivative `(Φ t v)' i = 0`.
  have hi_deriv_zero : ∀ t ∈ Ioo (t2 - δ) (t2 + δ), field N (Φ t v) i = 0 := by
    intro t ht
    have hEq : (fun τ => Φ τ v i) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      exact hi_zero_on τ hτ
    have hd1 : HasDerivAt (fun τ => Φ τ v i) (field N (Φ t v) i) t :=
      (hasDerivAt_pi.mp (hflow.deriv v hv t)) i
    have hd2 : HasDerivAt (fun τ => Φ τ v i) 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
    exact hd1.unique hd2
  -- Pick the third coordinate `k` distinct from `i` and `j`.
  have hexk : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨k, hki, hkj⟩ := hexk
  -- Helper: when `w m = 0` and `field N w m = 0`, every reaction with `reac m = 0, prod m > 0`
  -- must have `∏ l, w l ^ reac l = 0`.
  have hvanish_term : ∀ (w : Fin 3 → ℝ), (∀ l, 0 ≤ w l) → ∀ m : Fin 3,
      w m = 0 → field N w m = 0 → ∀ r ∈ N, r.reac m = 0 → 0 < r.prod m →
      ∏ l : Fin 3, w l ^ r.reac l = 0 := by
    intro w hw m hwm hfm r hr hrm hpm
    have hnonneg : ∀ r' ∈ N,
        0 ≤ r'.k * ((r'.prod m : ℝ) - r'.reac m) * ∏ l : Fin 3, w l ^ r'.reac l := by
      intro r' hr'
      by_cases hrm' : r'.reac m = 0
      · rw [hrm', Nat.cast_zero, sub_zero]
        have hk' := hk r' hr'
        have hprod' : 0 ≤ ∏ l : Fin 3, w l ^ r'.reac l :=
          Finset.prod_nonneg fun l _ => pow_nonneg (hw l) _
        positivity
      · have hprod0 : ∏ l : Fin 3, w l ^ r'.reac l = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
          rw [hwm, zero_pow hrm']
        rw [hprod0, mul_zero]
    have hterm0 : r.k * ((r.prod m : ℝ) - r.reac m) * ∏ l : Fin 3, w l ^ r.reac l = 0 := by
      have hsum := hfm
      rw [field] at hsum
      have hmem : r.k * ((r.prod m : ℝ) - r.reac m) * ∏ l : Fin 3, w l ^ r.reac l ∈
          N.map (fun r' => r'.k * ((r'.prod m : ℝ) - r'.reac m) * ∏ l : Fin 3, w l ^ r'.reac l) :=
        List.mem_map_of_mem hr
      have hall0 := list_mem_eq_zero_of_sum_eq_zero (fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨r', hr', rfl⟩ := hx
        exact hnonneg r' hr') hsum
      exact hall0 _ hmem
    have hk_pos : 0 < r.k := hk r hr
    have hpm_pos : (0 : ℝ) < (r.prod m : ℝ) - r.reac m := by
      rw [hrm, Nat.cast_zero, sub_zero]
      exact Nat.cast_pos.mpr hpm
    have hne : r.k * ((r.prod m : ℝ) - r.reac m) ≠ 0 := ne_of_gt (mul_pos hk_pos hpm_pos)
    exact (mul_eq_zero.mp hterm0).resolve_left hne
  -- Case 1: `{i}` is invariant.
  by_cases hinv_i : ∀ r ∈ N, (∃ m ∈ ({i} : Finset (Fin 3)), 0 < r.prod m) →
      ∃ l ∈ ({i} : Finset (Fin 3)), 0 < r.reac l
  · exact ht1 (invariant_subspace_zero hflow {i} hinv_i hv
      (fun m hm => by simp only [Finset.mem_singleton] at hm; subst hm; exact hi_zero_on t2 ⟨by linarith, by linarith⟩)
      t1 i (Finset.mem_singleton_self i))
  · -- Case 2: Some reaction `r0 ∈ N` has `r0.prod i > 0` and `r0.reac i = 0`.
    push Not at hinv_i
    obtain ⟨r0, hr0, ⟨m0, hm0, hpm0⟩, hreac0⟩ := hinv_i
    simp only [Finset.mem_singleton] at hm0
    rcases hm0 with rfl
    have hreac0_i : r0.reac m0 = 0 := by
      have := hreac0 m0 (Finset.mem_singleton_self m0); omega
    -- On `(t2 - δ, t2 + δ)`, `∏ l, (Φ t v l) ^ (r0.reac l) = 0`, while `Φ t v j > 0` and `r0.reac m0 = 0`.
    -- Hence `r0.reac k > 0` and `Φ t v k = 0` on `(t2 - δ, t2 + δ)`!
    have hk_zero_on : ∀ t ∈ Ioo (t2 - δ) (t2 + δ), Φ t v k = 0 := by
      intro t ht
      have h0 := hvanish_term (Φ t v) (hflow.nonneg _ (hflow.mem v hv t)) m0
        (hi_zero_on t ht) (hi_deriv_zero t ht) r0 hr0 hreac0_i hpm0
      obtain ⟨l, _, hl0⟩ := Finset.prod_eq_zero_iff.mp h0
      have hl_reac : r0.reac l ≠ 0 := by
        intro h
        rw [h, pow_zero] at hl0
        exact one_ne_zero hl0
      have hl_val : Φ t v l = 0 := eq_zero_of_pow_eq_zero hl0
      have hli : l ≠ m0 := fun h => by subst h; exact hl_reac hreac0_i
      have hlj : l ≠ j := fun h => by subst h; exact ne_of_gt (hj_pos_on t ht) hl_val
      have hlk : l = k := fin3_third hij hki hkj hli hlj
      rwa [← hlk]
    have hk_deriv_zero : ∀ t ∈ Ioo (t2 - δ) (t2 + δ), field N (Φ t v) k = 0 := by
      intro t ht
      have hEq : (fun τ => Φ τ v k) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
        exact hk_zero_on τ hτ
      have hd1 : HasDerivAt (fun τ => Φ τ v k) (field N (Φ t v) k) t :=
        (hasDerivAt_pi.mp (hflow.deriv v hv t)) k
      have hd2 : HasDerivAt (fun τ => Φ τ v k) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
      exact hd1.unique hd2
    -- Now `{m0, k}` MUST be invariant!
    have hinv_ik : ∀ r ∈ N, (∃ m ∈ ({m0, k} : Finset (Fin 3)), 0 < r.prod m) →
        ∃ l ∈ ({m0, k} : Finset (Fin 3)), 0 < r.reac l := by
      intro r hr ⟨m, hm, hpm⟩
      by_contra hno
      push Not at hno
      have hri0 : r.reac m0 = 0 := by have := hno m0 (by simp); omega
      have hrk0 : r.reac k = 0 := by have := hno k (by simp); omega
      have ht2_mem : t2 ∈ Ioo (t2 - δ) (t2 + δ) := ⟨by linarith, by linarith⟩
      have h0 : ∏ l : Fin 3, Φ t2 v l ^ r.reac l = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm1 | hm2
        · rw [hm1] at hpm
          exact hvanish_term (Φ t2 v) (hflow.nonneg _ (hflow.mem v hv t2)) m0
            (hi_zero_on t2 ht2_mem) (hi_deriv_zero t2 ht2_mem) r hr hri0 hpm
        · rw [hm2] at hpm
          exact hvanish_term (Φ t2 v) (hflow.nonneg _ (hflow.mem v hv t2)) k
            (hk_zero_on t2 ht2_mem) (hk_deriv_zero t2 ht2_mem) r hr hrk0 hpm
      obtain ⟨l, _, hl0⟩ := Finset.prod_eq_zero_iff.mp h0
      have hl_reac : r.reac l ≠ 0 := by
        intro h; rw [h, pow_zero] at hl0; exact one_ne_zero hl0
      have hl_val : Φ t2 v l = 0 := eq_zero_of_pow_eq_zero hl0
      have hli : l ≠ m0 := fun h => by subst h; exact hl_reac hri0
      have hlk : l ≠ k := fun h => by subst h; exact hl_reac hrk0
      have hlj : l = j := fin3_third hki.symm hij.symm hkj.symm hli hlk
      rw [hlj] at hl_val
      exact ht2 hl_val
    exact ht1 (invariant_subspace_zero hflow {m0, k} hinv_ik hv
      (fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hi_zero_on t2 ⟨by linarith, by linarith⟩
        · exact hk_zero_on t2 ⟨by linarith, by linarith⟩)
      t1 m0 (by simp))

/-! ### Section 2: Topological entropy engines -/

private lemma coverEntropy_le_zero_of_poly_cover {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {K : Set X}
    (hpoly : ∀ ε > 0, ∃ (C d : ℕ), ∀ n : ℕ, 1 ≤ n →
      Dynamics.coverMincard T K {p : X × X | dist p.1 p.2 < ε} n ≤ ((C * (n + 1) ^ d : ℕ) : ENat)) :
    Dynamics.coverEntropy T K ≤ 0 := by
  rw [Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun ε hε => ?_
  obtain ⟨C, d, hC⟩ := hpoly ε hε
  rw [Dynamics.coverEntropyEntourage, ExpGrowth.expGrowthSup_le_iff]
  intro b hb
  -- For any `b > 0` in `EReal`, pick a real `r > 0` with `(r : EReal) ≤ b`.
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · refine eventually_atTop.2 ⟨1, fun n _ => ?_⟩
    have hmul : (⊤ : EReal) * (n : EReal) = ⊤ := by
      rw [EReal.top_mul_of_pos (by exact_mod_cast (show 0 < n by omega))]
    rw [hmul, EReal.exp_top]
    exact le_top
  · have hb_ne_bot : b ≠ ⊥ := ne_of_gt (lt_trans (EReal.bot_lt_coe 0) hb)
    set r : ℝ := b.toReal
    have hr_pos : 0 < r := by
      have h0 : (0 : EReal) < (r : EReal) := by rwa [EReal.coe_toReal hb_top hb_ne_bot]
      exact_mod_cast h0
    have hlim : Tendsto (fun n : ℕ => ((C : ℝ) * ((n : ℝ) + 1) ^ d) * Real.exp (-(r * (n : ℝ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (x + 1) ^ d * Real.exp (-(r * x))) atTop (𝓝 0) := by
        have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ 1 tendsto_id
        have hbase : Tendsto (fun y : ℝ => y ^ d * Real.exp (-r * y)) atTop (𝓝 0) := by
          have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
          have hscale : Tendsto (fun y : ℝ => r * y) atTop atTop :=
            Tendsto.const_mul_atTop hr_pos tendsto_id
          have hcomp := (this.comp hscale).const_mul (r ^ d)⁻¹
          simp only [Function.comp_def, mul_zero] at hcomp
          refine hcomp.congr fun y => ?_
          rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hr_pos.ne'), one_mul]
          ring_nf
        have hcomp := (hbase.comp hshift).const_mul (Real.exp r)
        simp only [Function.comp_def, mul_zero] at hcomp
        refine hcomp.congr fun x => ?_
        have hexp : Real.exp r * Real.exp (-r * (x + 1)) = Real.exp (-(r * x)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp r * ((x + 1) ^ d * Real.exp (-r * (x + 1)))
            = (x + 1) ^ d * (Real.exp r * Real.exp (-r * (x + 1))) := by ring
          _ = (x + 1) ^ d * Real.exp (-(r * x)) := by rw [hexp]
      have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (C : ℝ)
      simpa [Function.comp_def, mul_assoc] using h2
    have hev : ∀ᶠ n : ℕ in atTop,
        ((C : ℝ) * ((n : ℝ) + 1) ^ d) * Real.exp (-(r * (n : ℝ))) < 1 :=
      hlim.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hcard := hC n hn1
    have hle_real : ((C * (n + 1) ^ d : ℕ) : ℝ) ≤ Real.exp (r * (n : ℝ)) := by
      have hpos : 0 < Real.exp (r * (n : ℝ)) := Real.exp_pos _
      have hmul : ((C : ℝ) * ((n : ℝ) + 1) ^ d) ≤ Real.exp (r * (n : ℝ)) := by
        have hlt : ((C : ℝ) * ((n : ℝ) + 1) ^ d) * (Real.exp (r * (n : ℝ)))⁻¹ < 1 := by
          rwa [Real.exp_neg] at hn
        exact le_of_lt ((mul_inv_lt_iff₀ hpos).mp hlt |>.trans_eq (one_mul _))
      exact_mod_cast hmul
    have hbn : b * (n : EReal) = ((r * (n : ℝ) : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hb_top hb_ne_bot]
      norm_cast
    rw [hbn, EReal.exp_coe]
    calc (Dynamics.coverMincard T K {p : X × X | dist p.1 p.2 < ε} n).toENNReal
        ≤ ((C * (n + 1) ^ d : ℕ) : ENat).toENNReal := ENat.toENNReal_mono hcard
      _ = ENNReal.ofReal ((C * (n + 1) ^ d : ℕ) : ℝ) := by
          rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.exp (r * (n : ℝ))) := ENNReal.ofReal_le_ofReal hle_real

/-- Helper: pigeonhole construction of an `(n, ε)`-cover from a coloring into a finite type. -/
private lemma coverMincard_le_of_coloring {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {T : X → X} {K : Set X} {ε : ℝ} {n : ℕ}
    (color : X → ι)
    (hclose : ∀ x ∈ K, ∀ y ∈ K, color x = color y →
      ∀ k < n, dist (T^[k] x) (T^[k] y) < ε) :
    Dynamics.coverMincard T K {p : X × X | dist p.1 p.2 < ε} n ≤ (Fintype.card ι : ENat) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  let used : Finset ι := Finset.univ.filter fun c => ∃ x ∈ K, color x = c
  let rep : ι → X := fun c => if h : ∃ x ∈ K, color x = c then Classical.choose h else x0
  have hrepK : ∀ c, (∃ x ∈ K, color x = c) → rep c ∈ K := fun c h => by
    simp only [rep, dif_pos h]; exact (Classical.choose_spec h).1
  have hrepC : ∀ c, (∃ x ∈ K, color x = c) → color (rep c) = c := fun c h => by
    simp only [rep, dif_pos h]; exact (Classical.choose_spec h).2
  let s : Finset X := used.image rep
  have hcov : Dynamics.IsDynCoverOf T K {p : X × X | dist p.1 p.2 < ε} n (s : Set X) := by
    intro x hx
    have hmem : color x ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩
    refine ⟨rep (color x), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hmem), ?_⟩
    simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage,
      Prod.map_iterate, Prod.map_apply, Set.mem_ofPred_eq]
    intro k hk
    rw [dist_comm]
    exact hclose (rep (color x)) (hrepK _ ⟨x, hx, rfl⟩) x hx (hrepC _ ⟨x, hx, rfl⟩) k hk
  calc Dynamics.coverMincard T K {p : X × X | dist p.1 p.2 < ε} n
      ≤ (s.card : ENat) := hcov.coverMincard_le_card
    _ ≤ (used.card : ENat) := by exact_mod_cast Finset.card_image_le
    _ ≤ (Fintype.card ι : ENat) := by
        exact_mod_cast Finset.card_le_univ used

/-- Universal Lyapunov Entropy Reduction:
If `L` is continuous on compact `K` and nondecreasing along the flow `Φ`, then
`coverEntropy (Φ 1) K ≤ coverEntropy (Φ 1) K₀`, where `K₀ = {v ∈ K | ∀ t, L (Φ t v) = L v}`. -/
private lemma coverEntropy_le_of_lyapunov
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    {L : (Fin 3 → ℝ) → ℝ} (hLcont : ContinuousOn L K)
    (hLmono : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → L v ≤ L (Φ t v)) :
    let K₀ := {v ∈ K | ∀ t : ℝ, L (Φ t v) = L v}
    IsCompactInvFlow V K₀ Φ ∧ Dynamics.coverEntropy (Φ 1) K ≤ Dynamics.coverEntropy (Φ 1) K₀ := by
  intro K₀
  classical
  have hK₀_sub : K₀ ⊆ K := fun _ hv => hv.1
  have hK₀_closed : IsClosed K₀ := by
    have hKclosed : IsClosed K := hflow.compact.isClosed
    rw [← closure_subset_iff_isClosed]
    intro v hv
    have hvK : v ∈ K := hKclosed.closure_subset (closure_mono hK₀_sub hv)
    refine ⟨hvK, fun t => ?_⟩
    -- `w ↦ L (Φ t w) - L w` is continuous on `K` and vanishes on `K₀`.
    have hcont_t : ContinuousOn (fun w => Φ t w) K := by
      let C_t : NNReal := Real.toNNReal (Real.exp ((Lip : ℝ) * |t|))
      have hC_t : (C_t : ℝ) = Real.exp ((Lip : ℝ) * |t|) :=
        Real.coe_toNNReal _ (le_of_lt (Real.exp_pos _))
      have hl : LipschitzOnWith C_t (fun w => Φ t w) K := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro u hu w hw
        rw [hC_t, mul_comm]
        exact dist_flow_le hflow hlip hu hw t
      exact hl.continuousOn
    have hcont_diff : ContinuousOn (fun w => L (Φ t w) - L w) K :=
      (hLcont.comp hcont_t (fun w hw => hflow.mem w hw t)).sub hLcont
    have hzero_on : ∀ w ∈ K₀, L (Φ t w) - L w = 0 := fun w hw => sub_eq_zero.mpr (hw.2 t)
    have hmem_cl : v ∈ closure K₀ := hv
    have : L (Φ t v) - L v = 0 := by
      by_contra hne
      have hpos : 0 < |L (Φ t v) - L v| := abs_pos.mpr hne
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hcont_diff v hvK
        (|L (Φ t v) - L v|) hpos
      obtain ⟨w, hwK₀, hw_ball⟩ := Metric.mem_closure_iff.mp hmem_cl δ hδpos
      have hw_diff := hδ w (hK₀_sub hwK₀) (by rwa [dist_comm])
      rw [hzero_on w hwK₀, Real.dist_eq, zero_sub, abs_neg] at hw_diff
      exact lt_irrefl _ hw_diff
    exact sub_eq_zero.mp this
  have hK₀_flow : IsCompactInvFlow V K₀ Φ := {
    compact := hflow.compact.of_isClosed_subset hK₀_closed hK₀_sub
    nonneg := fun v hv => hflow.nonneg v hv.1
    zero := fun v hv => hflow.zero v hv.1
    mem := fun v hv t => ⟨hflow.mem v hv.1 t, fun s => by
      rw [← flow_add hflow hlip hv.1 s t, hv.2 (s + t), hv.2 t]⟩
    deriv := fun v hv => hflow.deriv v hv.1
  }
  refine ⟨hK₀_flow, ?_⟩
  -- Handle empty `K`
  rcases K.eq_empty_or_nonempty with hKemp | hKnemp
  · simp [hKemp]
  -- Next prove: for any `v ∈ K`, `K₀` is nonempty? Actually, even if `K₀ = ∅`,
  -- the uniform visit bound below will show `K = ∅`!
  -- First, bound `L` on compact `K`.
  have hLbd : ∃ Lmin Lmax : ℝ, ∀ v ∈ K, Lmin ≤ L v ∧ L v ≤ Lmax := by
    obtain ⟨v_min, hv_min, hmin⟩ := hflow.compact.exists_isMinOn hKnemp hLcont
    obtain ⟨v_max, hv_max, hmax⟩ := hflow.compact.exists_isMaxOn hKnemp hLcont
    exact ⟨L v_min, L v_max, fun v hv => ⟨hmin hv, hmax hv⟩⟩
  obtain ⟨Lmin, Lmax, hLminmax⟩ := hLbd
  -- Key dynamical lemma: for any open neighborhood `U` of `K₀` (given by `dist(x, K₀) < ε` or
  -- any closed subset `A ⊆ K` disjoint from `K₀`), every orbit visits `A` at most `C` times!
  have hvisits : ∀ A : Set (Fin 3 → ℝ), IsCompact A → A ⊆ K → Disjoint A K₀ →
      ∃ C : ℕ, ∀ v ∈ K, ∀ n : ℕ,
        ((Finset.range n).filter fun k => (Φ 1)^[k] v ∈ A).card ≤ C := by
    intro A hAcomp hAK hAdisj
    -- For every `y ∈ A`, `y ∉ K₀`, so `∃ t, L (Φ t y) ≠ L y`, hence `∃ M : ℕ, L (Φ M y) - L (Φ (-M) y) > 0`.
    have hstep : ∀ y ∈ A, ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧
        ∀ z ∈ K, dist z y < δ → δ ≤ L (Φ (M : ℝ) z) - L (Φ (-(M : ℝ)) z) := by
      intro y hy
      have hyK : y ∈ K := hAK hy
      have hyNot : y ∉ K₀ := Set.disjoint_left.mp hAdisj hy
      have hex_t : ∃ t : ℝ, L (Φ t y) ≠ L y := by
        by_contra hall; push Not at hall; exact hyNot ⟨hyK, hall⟩
      obtain ⟨t, ht⟩ := hex_t
      obtain ⟨M, hM⟩ := exists_nat_gt |t|
      have hM_ge_t : t ≤ (M : ℝ) := (le_abs_self t).trans (le_of_lt hM)
      have hM_le_t : -(M : ℝ) ≤ t := by
        have := neg_le_neg ((neg_le_abs t).trans (le_of_lt hM)); linarith
      have hmono_le : ∀ a b : ℝ, a ≤ b → L (Φ a y) ≤ L (Φ b y) := by
        intro a b hab
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        have h1 := hLmono (Φ a y) (hflow.mem y hyK a) (b - a) hba
        rw [← flow_add hflow hlip hyK (b - a) a, sub_add_cancel] at h1
        exact h1
      have hpos : 0 < L (Φ (M : ℝ) y) - L (Φ (-(M : ℝ)) y) := by
        have h1 := hmono_le (-(M : ℝ)) t hM_le_t
        have h2 := hmono_le t (M : ℝ) hM_ge_t
        have h0 := hmono_le (-(M : ℝ)) 0 (by linarith)
        have h0' := hmono_le 0 (M : ℝ) (by positivity)
        rw [hflow.zero y hyK] at h0 h0'
        by_cases hlt : L (Φ t y) < L y
        · linarith
        · have hgt : L y < L (Φ t y) := lt_of_le_of_ne (not_lt.mp hlt) ht.symm
          linarith
      -- By continuity of `z ↦ L (Φ M z) - L (Φ (-M) z)` on `K`
      have hcont_g : ContinuousOn (fun z => L (Φ (M : ℝ) z) - L (Φ (-(M : ℝ)) z)) K := by
        have hc : ∀ s : ℝ, ContinuousOn (fun z => Φ s z) K := fun s => by
          let Cs : NNReal := Real.toNNReal (Real.exp ((Lip : ℝ) * |s|))
          have hCs : (Cs : ℝ) = Real.exp ((Lip : ℝ) * |s|) :=
            Real.coe_toNNReal _ (le_of_lt (Real.exp_pos _))
          exact (lipschitzOnWith_iff_dist_le_mul (K := Cs).mpr fun u hu w hw => by
            rw [hCs, mul_comm]; exact dist_flow_le hflow hlip hu hw s).continuousOn
        exact (hLcont.comp (hc M) fun z hz => hflow.mem z hz M).sub
          (hLcont.comp (hc (-M)) fun z hz => hflow.mem z hz (-M))
      set gap := (L (Φ (M : ℝ) y) - L (Φ (-(M : ℝ)) y)) / 2 with hgap_def
      have hgap : 0 < gap := half_pos hpos
      obtain ⟨η, hηpos, hη⟩ := Metric.continuousOn_iff.mp hcont_g y hyK gap hgap
      refine ⟨M, min η gap, lt_min hηpos hgap, fun z hz hzy => ?_⟩
      have h1 := hη z hz (lt_of_lt_of_le hzy (min_le_left _ _))
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : gap ≤ L (Φ (M : ℝ) z) - L (Φ (-(M : ℝ)) z) := by
        have hgap2 : L (Φ (M : ℝ) y) - L (Φ (-(M : ℝ)) y) = 2 * gap := by rw [hgap_def]; ring
        linarith [h1.1, hgap2]
      exact (min_le_right η gap).trans h2
    -- Extract finite subcover of compact `A`!
    choose M_fn δ_fn hδ_pos hδ_spec using fun y : A => hstep y.1 y.2
    have hcovA : A ⊆ ⋃ y : A, Metric.ball y.1 (δ_fn y) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos ⟨y, hy⟩)⟩
    obtain ⟨F, hFA⟩ := hAcomp.elim_finite_subcover (fun y : A => Metric.ball y.1 (δ_fn y))
      (fun _ => Metric.isOpen_ball) hcovA
    rcases F.eq_empty_or_nonempty with rfl | hFnemp
    · refine ⟨0, fun v hv n => ?_⟩
      have hAemp : A = ∅ := Set.subset_eq_empty (by simpa using hFA) rfl
      simp [hAemp]
    let M : ℕ := F.sup M_fn + 1
    let δ : ℝ := (F.image δ_fn).min' (hFnemp.image _)
    have hδ0 : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨y, _, rfl⟩ := hd
      exact hδ_pos y
    have hA_jump : ∀ z ∈ A, δ ≤ L (Φ (M : ℝ) z) - L (Φ (-(M : ℝ)) z) := by
      intro z hz
      have hzm := hFA hz
      simp only [Set.mem_iUnion, exists_prop] at hzm
      obtain ⟨y, hyF, hzy⟩ := hzm
      have hMy : M_fn y ≤ M := (Finset.le_sup hyF).trans (Nat.le_succ _)
      have hδy : δ ≤ δ_fn y := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hyF)
      have hzK : z ∈ K := hAK hz
      have h1 := hδ_spec y z hzK (Metric.mem_ball.mp hzy)
      have hmono_le : ∀ a b : ℝ, a ≤ b → L (Φ a z) ≤ L (Φ b z) := by
        intro a b hab
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        have h' := hLmono (Φ a z) (hflow.mem z hzK a) (b - a) hba
        rw [← flow_add hflow hlip hzK (b - a) a, sub_add_cancel] at h'
        exact h'
      have hup : L (Φ (M_fn y : ℝ) z) ≤ L (Φ (M : ℝ) z) := hmono_le _ _ (by exact_mod_cast hMy)
      have hdn : L (Φ (-(M : ℝ)) z) ≤ L (Φ (-(M_fn y : ℝ)) z) :=
        hmono_le _ _ (by exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hMy)))
      linarith
    -- Now bound visits using `2 * M` residue classes!
    let P : ℕ := 2 * M
    have hPpos : 0 < P := by omega
    obtain ⟨Q, hQ⟩ := exists_nat_gt ((Lmax - Lmin) / δ)
    refine ⟨P * Q, fun v hv n => ?_⟩
    set S := (Finset.range n).filter fun k => (Φ 1)^[k] v ∈ A
    -- Partition `S` by `k % P`: each residue class has cardinality `< Q` (hence `≤ Q`)!
    have hres : ∀ r ∈ Finset.range P, (S.filter fun k => k % P = r).card ≤ Q := by
      intro r _
      set Sr := S.filter fun k => k % P = r
      by_contra hgt
      push Not at hgt
      -- Sum `L(Φ(k+M) v) - L(Φ(k-M) v)` over `k ∈ Sr`:
      -- Any two distinct `k₁ < k₂` in `Sr` satisfy `k₁ + M ≤ k₂ - M` (since `k₂ - k₁ ≥ P = 2M`)!
      have hmono_v : ∀ a b : ℝ, a ≤ b → L (Φ a v) ≤ L (Φ b v) := by
        intro a b hab
        have h' := hLmono (Φ a v) (hflow.mem v hv a) (b - a) (sub_nonneg.mpr hab)
        rw [← flow_add hflow hlip hv (b - a) a, sub_add_cancel] at h'
        exact h'
      -- Sort `Sr` into an increasing list (via `Finset.sort`)
      let Lst := Sr.sort (· ≤ ·)
      have hlen : Lst.length = Sr.card := Finset.length_sort _
      have hmem : ∀ x ∈ Lst, x ∈ Sr := fun x hx => (Finset.mem_sort _).mp hx
      have hstrict : Lst.Pairwise (· < ·) := by
        have hle := Finset.pairwise_sort Sr (· ≤ ·)
        have hnd := Finset.sort_nodup Sr (· ≤ ·)
        have haux : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
          intro l hl hn
          induction l with
          | nil => exact List.Pairwise.nil
          | cons a tl ih =>
            rw [List.pairwise_cons] at hl ⊢
            rw [List.nodup_cons] at hn
            refine ⟨fun b hb => lt_of_le_of_ne (hl.1 b hb) (fun h => hn.1 (h ▸ hb)), ih hl.2 hn.2⟩
        exact haux Lst hle hnd
      -- Telescoping bound on sorted list with spacing ≥ 2M
      have htele_list : ∀ l : List ℕ, l.Pairwise (fun a b => a + 2 * M ≤ b) →
          (∀ k ∈ l, δ ≤ L (Φ ((k : ℝ) + M) v) - L (Φ ((k : ℝ) - M) v)) →
          (l.length : ℝ) * δ ≤ Lmax - Lmin := by
        intro l hp hstep_l
        cases l with
        | nil =>
          simp only [List.length_nil, Nat.cast_zero, zero_mul]
          linarith [(hLminmax v hv).1, (hLminmax v hv).2]
        | cons a tl =>
          have hsub : ∀ (hd : ℕ) (rest : List ℕ),
              (hd :: rest).Pairwise (fun x y => x + 2 * M ≤ y) →
              (∀ k ∈ hd :: rest, δ ≤ L (Φ ((k : ℝ) + M) v) - L (Φ ((k : ℝ) - M) v)) →
              ∃ last : ℕ, ((hd :: rest).length : ℝ) * δ ≤
                L (Φ ((last : ℝ) + M) v) - L (Φ ((hd : ℝ) - M) v) := by
            intro hd rest
            induction rest generalizing hd with
            | nil =>
              intro _ hs
              exact ⟨hd, by simpa using hs hd (List.mem_cons_self ..)⟩
            | cons b rest' ih =>
              intro hp' hs
              rw [List.pairwise_cons] at hp'
              have hab : hd + 2 * M ≤ b := hp'.1 b (List.mem_cons_self ..)
              obtain ⟨last, hlast⟩ := ih b hp'.2 (fun k hk => hs k (List.mem_cons_of_mem _ hk))
              have hhd := hs hd (List.mem_cons_self ..)
              have hgap_ab : L (Φ ((hd : ℝ) + M) v) ≤ L (Φ ((b : ℝ) - M) v) := by
                apply hmono_v
                have : (hd : ℝ) + 2 * (M : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
                linarith
              refine ⟨last, ?_⟩
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hlast ⊢
              linarith
          obtain ⟨last, hlast⟩ := hsub a tl hp hstep_l
          have hup := (hLminmax (Φ ((last : ℝ) + M) v) (hflow.mem v hv _)).2
          have hdn := (hLminmax (Φ ((a : ℝ) - M) v) (hflow.mem v hv _)).1
          linarith
      have hp_gap : Lst.Pairwise (fun a b => a + 2 * M ≤ b) := by
        refine hstrict.imp_of_mem fun {a b} ha hb hab => ?_
        have ha_r : a % P = r := (Finset.mem_filter.mp (hmem a ha)).2
        have hb_r : b % P = r := (Finset.mem_filter.mp (hmem b hb)).2
        have hdiv : P ∣ (b - a) := by
          have := Nat.modEq_iff_dvd' (le_of_lt hab) |>.mp (show a ≡ b [MOD P] from ha_r.trans hb_r.symm)
          exact this
        obtain ⟨q, hq⟩ := hdiv
        have hqpos : 1 ≤ q := by
          by_contra h0; have : q = 0 := by omega
          subst this; omega
        have : P ≤ b - a := by nlinarith
        omega
      have hstep_Lst : ∀ k ∈ Lst, δ ≤ L (Φ ((k : ℝ) + M) v) - L (Φ ((k : ℝ) - M) v) := by
        intro k hk
        have hkS : k ∈ S := (Finset.mem_filter.mp (hmem k hk)).1
        have hkA : (Φ 1)^[k] v ∈ A := (Finset.mem_filter.mp hkS).2
        rw [flow_iterate hflow hlip hv k] at hkA
        have hj := hA_jump _ hkA
        rw [← flow_add hflow hlip hv (M : ℝ) (k : ℝ),
            ← flow_add hflow hlip hv (-(M : ℝ)) (k : ℝ)] at hj
        have h1 : (M : ℝ) + (k : ℝ) = (k : ℝ) + (M : ℝ) := add_comm _ _
        have h2 : -(M : ℝ) + (k : ℝ) = (k : ℝ) - (M : ℝ) := by ring
        rwa [h1, h2] at hj
      have hbound := htele_list Lst hp_gap hstep_Lst
      rw [hlen] at hbound
      have hQlt : (Lmax - Lmin) < (Q : ℝ) * δ := by
        rwa [div_lt_iff₀ hδ0] at hQ
      have hSr_ge : (Q : ℝ) * δ ≤ (Sr.card : ℝ) * δ := by gcongr
      linarith
    calc S.card
        = ∑ r ∈ Finset.range P, (S.filter fun k => k % P = r).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext k
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
            exact ⟨fun hk => ⟨k % P, Nat.mod_lt k hPpos, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
          · intro r1 _ r2 _ hne
            exact Finset.disjoint_filter.mpr fun k _ h1 h2 => hne (h1.symm.trans h2)
      _ ≤ ∑ _r ∈ Finset.range P, Q := Finset.sum_le_sum hres
      _ = P * Q := by simp
  -- If `K₀ = ∅`, then taking `A = K` gives `n ≤ C` for every `n`, contradiction!
  rcases K₀.eq_empty_or_nonempty with hK₀emp | hK₀nemp
  · obtain ⟨C, hC⟩ := hvisits K hflow.compact (Subset.refl K) (by simp [hK₀emp])
    obtain ⟨v, hv⟩ := hKnemp
    have hcard := hC v hv (C + 1)
    have hfilt : ((Finset.range (C + 1)).filter fun k => (Φ 1)^[k] v ∈ K) = Finset.range (C + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro _; rw [flow_iterate hflow hlip hv k]; exact hflow.mem v hv k
    rw [hfilt, Finset.card_range] at hcard
    omega
  -- Now `K₀` is nonempty! Prove `coverEntropy (Φ 1) K ≤ coverEntropy (Φ 1) K₀`.
  -- If `coverEntropy (Φ 1) K₀ = ⊤`, trivial.
  rcases eq_or_ne (Dynamics.coverEntropy (Φ 1) K₀) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  have hge0 : (0 : EReal) ≤ Dynamics.coverEntropy (Φ 1) K₀ :=
    Dynamics.coverEntropy_nonneg (Φ 1) hK₀nemp
  have hne_bot : Dynamics.coverEntropy (Φ 1) K₀ ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hge0)
  set h0 : ℝ := (Dynamics.coverEntropy (Φ 1) K₀).toReal
  have hh0_eq : (h0 : EReal) = Dynamics.coverEntropy (Φ 1) K₀ :=
    EReal.coe_toReal hne_top hne_bot
  rw [Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun ε hε => ?_
  rw [Dynamics.coverEntropyEntourage, ExpGrowth.expGrowthSup_le_iff]
  intro b hb
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    rw [EReal.top_mul_of_pos (by exact_mod_cast (show 0 < n by omega)), EReal.exp_top]
    exact le_top
  have hb_ne_bot : b ≠ ⊥ := ne_of_gt (lt_trans (EReal.bot_lt_coe 0) (lt_of_le_of_lt hge0 hb))
  set br : ℝ := b.toReal
  have hbr_gt : h0 < br := by
    have : (h0 : EReal) < (br : EReal) := by
      rwa [hh0_eq, EReal.coe_toReal hb_top hb_ne_bot]
    exact_mod_cast this
  -- Choose `α = (br - h0) / 2 > 0`, and `γ = h0 + α < br`.
  set α : ℝ := (br - h0) / 2
  have hα : 0 < α := half_pos (sub_pos.mpr hbr_gt)
  set γ : ℝ := h0 + α / 2
  -- By definition of `coverEntropy (Φ 1) K₀`, at scale `ε / 4`:
  have hent_le : Dynamics.coverEntropyEntourage (Φ 1) K₀
      {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | dist p.1 p.2 < ε / 4} < (γ : EReal) := by
    have hmemU : {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | dist p.1 p.2 < ε / 4} ∈ 𝓤 (Fin 3 → ℝ) :=
      Metric.uniformity_basis_dist.mem_of_mem (by linarith)
    calc Dynamics.coverEntropyEntourage (Φ 1) K₀ {p | dist p.1 p.2 < ε / 4}
        ≤ Dynamics.coverEntropy (Φ 1) K₀ :=
          Dynamics.coverEntropyEntourage_le_coverEntropy (Φ 1) K₀ hmemU
      _ = (h0 : EReal) := hh0_eq.symm
      _ < (γ : EReal) := by
          have hlt : h0 < γ := by simp only [γ]; linarith
          exact_mod_cast hlt
  have hev_m := ExpGrowth.eventually_le_exp hent_le
  -- Pick a fixed block length `m ≥ 1` where `coverMincard (Φ 1) K₀ (ε/4) m ≤ exp(γ * m)`.
  obtain ⟨m, hm1, hm_card⟩ : ∃ m : ℕ, 1 ≤ m ∧
      (Dynamics.coverMincard (Φ 1) K₀ {p | dist p.1 p.2 < ε / 4} m).toENNReal ≤
        ENNReal.ofReal (Real.exp (γ * (m : ℝ))) := by
    rw [Filter.eventually_atTop] at hev_m
    obtain ⟨M0, hM0⟩ := hev_m
    refine ⟨max M0 1, le_max_right _ _, ?_⟩
    have := hM0 (max M0 1) (le_max_left _ _)
    have hmul : (γ : EReal) * ((max M0 1 : ℕ) : EReal) = ((γ * ((max M0 1 : ℕ) : ℝ) : ℝ) : EReal) := by
      exact (EReal.coe_mul γ ((max M0 1 : ℕ) : ℝ)).symm
    rwa [hmul, EReal.exp_coe] at this
  have hm_lt_top : Dynamics.coverMincard (Φ 1) K₀ {p | dist p.1 p.2 < ε / 4} m < ⊤ := by
    by_contra htop'
    rw [not_lt, top_le_iff] at htop'
    rw [htop', ENat.toENNReal_top] at hm_card
    exact absurd (top_le_iff.mp hm_card) ENNReal.ofReal_ne_top
  obtain ⟨S0, hS0_cov, hS0_card⟩ :=
    (Dynamics.coverMincard_finite_iff (Φ 1) K₀ {p | dist p.1 p.2 < ε / 4} m).mp hm_lt_top
  -- Pick `η > 0` so that `dist x y < η` on `K` implies `dist ((Φ 1)^[j] x) ((Φ 1)^[j] y) < ε / 4` for all `j < m`.
  let η : ℝ := (ε / 4) * Real.exp (-((Lip : ℝ) * (m : ℝ)))
  have hη_pos : 0 < η := by positivity
  have hη_shadow : ∀ x ∈ K, ∀ y ∈ K, dist x y < η →
      ∀ j < m, dist ((Φ 1)^[j] x) ((Φ 1)^[j] y) < ε / 4 := by
    intro x hx y hy hxy j hj
    rw [flow_iterate hflow hlip hx j, flow_iterate hflow hlip hy j]
    have h1 := dist_flow_le hflow hlip hx hy (j : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg j)] at h1
    have h2 : Real.exp ((Lip : ℝ) * (j : ℝ)) ≤ Real.exp ((Lip : ℝ) * (m : ℝ)) := by
      gcongr
    calc dist (Φ (j : ℝ) x) (Φ (j : ℝ) y)
        ≤ dist x y * Real.exp ((Lip : ℝ) * (j : ℝ)) := h1
      _ ≤ dist x y * Real.exp ((Lip : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 dist_nonneg
      _ < η * Real.exp ((Lip : ℝ) * (m : ℝ)) :=
          mul_lt_mul_of_pos_right hxy (Real.exp_pos _)
      _ = ε / 4 := by
          simp only [η, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- Define the open neighborhood `U_η = ⋃ y ∈ K₀, ball y η`, and compact complement `A = K \ U_η`.
  let Uη : Set (Fin 3 → ℝ) := ⋃ y ∈ K₀, Metric.ball y η
  have hUη_open : IsOpen Uη := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let A : Set (Fin 3 → ℝ) := K \ Uη
  have hA_comp : IsCompact A := hflow.compact.diff hUη_open
  have hA_sub : A ⊆ K := Set.sdiff_subset
  have hA_disj : Disjoint A K₀ := Set.disjoint_left.mpr fun x hxA hxK₀ =>
    hxA.2 (Set.mem_biUnion hxK₀ (Metric.mem_ball_self hη_pos))
  obtain ⟨C, hC_visits⟩ := hvisits A hA_comp hA_sub hA_disj
  -- Also cover ALL of compact `K` by a finite `(m, ε/2)`-cover `S1` (using balls of radius `η` in `K`)!
  obtain ⟨S1, hS1_sub, hS1_cov⟩ : ∃ S1 : Finset (Fin 3 → ℝ), (S1 : Set (Fin 3 → ℝ)) ⊆ K ∧
      ∀ x ∈ K, ∃ s ∈ S1, dist x s < η := by
    obtain ⟨S1set, hS1sub, hS1fin, hS1cov⟩ := hflow.compact.elim_finite_subcover_image
      (s := K) (c := fun x => Metric.ball x η)
      (fun x _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hη_pos))
    refine ⟨hS1fin.toFinset, ?_, fun x hx => ?_⟩
    · intro s hs; exact hS1sub ((Set.Finite.mem_toFinset hS1fin).mp hs)
    · have hm := hS1cov hx
      simp only [Set.mem_iUnion, exists_prop] at hm
      obtain ⟨s, hs, hxs⟩ := hm
      exact ⟨s, (Set.Finite.mem_toFinset hS1fin).mpr hs, Metric.mem_ball.mp hxs⟩
  -- Ensure `S0` and `S1` are nonempty so we can pick default elements.
  have hS0_nemp : S0.Nonempty := hS0_cov.nonempty hK₀nemp
  have hS1_nemp : S1.Nonempty := by
    obtain ⟨x, hx⟩ := hKnemp
    obtain ⟨s, hs, _⟩ := hS1_cov x hx
    exact ⟨s, hs⟩
  -- For any `n ≥ 1`, let `q = n / m + 1` blocks of length `m` cover `{0, ..., n-1}`.
  -- Count bad-block subsets of `Fin q` of size `≤ C`!
  let s0Card : ℕ := S0.card
  let s1Card : ℕ := S1.card
  have hs0_pos : 1 ≤ s0Card := Finset.Nonempty.card_pos hS0_nemp
  have hs1_pos : 1 ≤ s1Card := Finset.Nonempty.card_pos hS1_nemp
  have hblock_bound : ∀ n : ℕ, 1 ≤ n →
      Dynamics.coverMincard (Φ 1) K {p | dist p.1 p.2 < ε} n ≤
        (((n / m + 2) ^ C * (s1Card + 1) ^ C * s0Card ^ (n / m + 1) : ℕ) : ENat) := by
    intro n hn
    set q := n / m + 1
    let ι := (Fin C → Option (Fin q)) × (Fin C → S1) × (Fin q → S0)
    have hcard_ι : Fintype.card ι ≤ (n / m + 2) ^ C * (s1Card + 1) ^ C * s0Card ^ (n / m + 1) := by
      simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
        Fintype.card_coe]
      have h1 : (q + 1) ^ C ≤ (n / m + 2) ^ C := by
        have : q + 1 = n / m + 2 := by omega
        rw [this]
      have h2 : s1Card ^ C ≤ (s1Card + 1) ^ C := Nat.pow_le_pow_left (Nat.le_succ _) C
      rw [← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (le_refl _)
    -- Construct the coloring `color : (Fin 3 → ℝ) → ι`!
    obtain ⟨s0_def, hs0_def⟩ := hS0_nemp
    obtain ⟨s1_def, hs1_def⟩ := hS1_nemp
    let s0_0 : S0 := ⟨s0_def, hs0_def⟩
    let s1_0 : S1 := ⟨s1_def, hs1_def⟩
    have hpick_good : ∀ z : Fin 3 → ℝ, z ∈ K ∧ z ∈ Uη →
        ∃ s : S0, ∀ j < m, dist ((Φ 1)^[j] z) ((Φ 1)^[j] s.1) < ε / 2 := by
      intro z ⟨hzK, hzU⟩
      simp only [Uη, Set.mem_iUnion, exists_prop] at hzU
      obtain ⟨y, hyK₀, hzy⟩ := hzU
      obtain ⟨s, hs, hys⟩ := hS0_cov hyK₀
      refine ⟨⟨s, hs⟩, fun j hj => ?_⟩
      have h1 : dist ((Φ 1)^[j] z) ((Φ 1)^[j] y) < ε / 4 :=
        hη_shadow z hzK y (hK₀_sub hyK₀) (Metric.mem_ball.mp hzy) j hj
      have h2 : dist ((Φ 1)^[j] y) ((Φ 1)^[j] s) < ε / 4 := by
        simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage,
          Prod.map_iterate, Prod.map_apply, Set.mem_ofPred_eq] at hys
        exact hys j hj
      calc dist ((Φ 1)^[j] z) ((Φ 1)^[j] s)
          ≤ dist ((Φ 1)^[j] z) ((Φ 1)^[j] y) + dist ((Φ 1)^[j] y) ((Φ 1)^[j] s) :=
            dist_triangle _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add h1 h2
        _ = ε / 2 := by ring
    have hpick_bad : ∀ z : Fin 3 → ℝ, z ∈ K →
        ∃ s : S1, ∀ j < m, dist ((Φ 1)^[j] z) ((Φ 1)^[j] s.1) < ε / 2 := by
      intro z hzK
      obtain ⟨s, hs, hzs⟩ := hS1_cov z hzK
      refine ⟨⟨s, hs⟩, fun j hj => ?_⟩
      have h1 := hη_shadow z hzK s (hS1_sub hs) hzs j hj
      linarith
    let pickGood : (Fin 3 → ℝ) → S0 := fun z =>
      if h : z ∈ K ∧ z ∈ Uη then Classical.choose (hpick_good z h) else s0_0
    have hpickGood : ∀ z, z ∈ K ∧ z ∈ Uη →
        ∀ j < m, dist ((Φ 1)^[j] z) ((Φ 1)^[j] (pickGood z).1) < ε / 2 := fun z hz => by
      simp only [pickGood, dif_pos hz]; exact Classical.choose_spec (hpick_good z hz)
    let pickBad : (Fin 3 → ℝ) → S1 := fun z =>
      if h : z ∈ K then Classical.choose (hpick_bad z h) else s1_0
    have hpickBad : ∀ z, z ∈ K →
        ∀ j < m, dist ((Φ 1)^[j] z) ((Φ 1)^[j] (pickBad z).1) < ε / 2 := fun z hz => by
      simp only [pickBad, dif_pos hz]; exact Classical.choose_spec (hpick_bad z hz)
    let badList : (Fin 3 → ℝ) → List (Fin q) := fun x =>
      (Finset.univ.filter fun b : Fin q => (Φ 1)^[b.1 * m] x ∈ A).sort (· ≤ ·)
    have hbad_len : ∀ x ∈ K, (badList x).length ≤ C := by
      intro x hx
      rw [Finset.length_sort]
      let f : Fin q → ℕ := fun b => b.1 * m
      have hinj : Function.Injective f := fun a b hab => by
        have hm0 : 0 < m := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm0 hab)
      have hsub : (Finset.univ.filter fun b : Fin q => (Φ 1)^[b.1 * m] x ∈ A).image f ⊆
          (Finset.range (q * m)).filter fun k => (Φ 1)^[k] x ∈ A := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨b, hb, rfl⟩ := hk
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right b.2 (by omega)), hb.2⟩
      calc (Finset.univ.filter fun b : Fin q => (Φ 1)^[b.1 * m] x ∈ A).card
          = ((Finset.univ.filter fun b : Fin q => (Φ 1)^[b.1 * m] x ∈ A).image f).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((Finset.range (q * m)).filter fun k => (Φ 1)^[k] x ∈ A).card := Finset.card_le_card hsub
        _ ≤ C := by convert hC_visits x hx (q * m)
    let color : (Fin 3 → ℝ) → ι := fun x =>
      (fun r : Fin C => (badList x)[r.1]?,
       fun r : Fin C => match (badList x)[r.1]? with
         | some b => pickBad ((Φ 1)^[b.1 * m] x)
         | none => s1_0,
       fun b : Fin q =>
         if (Φ 1)^[b.1 * m] x ∈ A then s0_0 else pickGood ((Φ 1)^[b.1 * m] x))
    refine (coverMincard_le_of_coloring (T := Φ 1) (K := K) (ε := ε) (n := n) color ?_).trans
      (by exact_mod_cast hcard_ι)
    intro x hx y hy hcol k hk
    have hq_lt : k / m < q := by
      have : k / m ≤ n / m := Nat.div_le_div_right (le_of_lt hk)
      omega
    let b : Fin q := ⟨k / m, hq_lt⟩
    let j : ℕ := k % m
    have hj : j < m := Nat.mod_lt k (by omega)
    have hkj : k = j + b.1 * m := by
      have := Nat.mod_add_div k m
      simp only [b, j, mul_comm (k / m) m]
      omega
    have hbm_x : (Φ 1)^[b.1 * m] x ∈ K := by
      rw [flow_iterate hflow hlip hx]; exact hflow.mem x hx _
    have hbm_y : (Φ 1)^[b.1 * m] y ∈ K := by
      rw [flow_iterate hflow hlip hy]; exact hflow.mem y hy _
    have hcol1 : (fun r : Fin C => (badList x)[r.1]?) = (fun r : Fin C => (badList y)[r.1]?) :=
      congrArg Prod.fst hcol
    have hcol2 := congrArg (fun p => p.2.1) hcol
    have hcol3 := congrArg (fun p => p.2.2) hcol
    -- Show `b ∈ badList x ↔ b ∈ badList y`
    have hbad_iff : (Φ 1)^[b.1 * m] x ∈ A ↔ (Φ 1)^[b.1 * m] y ∈ A := by
      have hmem_iff : ∀ z ∈ K, (Φ 1)^[b.1 * m] z ∈ A ↔ ∃ r : Fin C, (badList z)[r.1]? = some b := by
        intro z hz
        constructor
        · intro hzA
          have hmem : b ∈ badList z := by
            rw [Finset.mem_sort]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
          have hidxC : idx < C := lt_of_lt_of_le hidx_lt (hbad_len z hz)
          exact ⟨⟨idx, hidxC⟩, by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]⟩
        · rintro ⟨r, hr⟩
          have hmem : b ∈ badList z := List.mem_of_getElem? hr
          rw [Finset.mem_sort, Finset.mem_filter] at hmem
          exact hmem.2
      rw [hmem_iff x hx, hmem_iff y hy]
      simp_rw [congrFun hcol1]
    rw [hkj, Function.iterate_add_apply, Function.iterate_add_apply]
    by_cases hbx : (Φ 1)^[b.1 * m] x ∈ A
    · have hby : (Φ 1)^[b.1 * m] y ∈ A := hbad_iff.mp hbx
      have hmem : b ∈ badList x := by
        rw [Finset.mem_sort]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
      have hidxC : idx < C := lt_of_lt_of_le hidx_lt (hbad_len x hx)
      let r : Fin C := ⟨idx, hidxC⟩
      have hrx : (badList x)[r.1]? = some b := by
        rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
      have hry : (badList y)[r.1]? = some b := by
        rw [← congrFun hcol1 r, hrx]
      have hpick_eq : pickBad ((Φ 1)^[b.1 * m] x) = pickBad ((Φ 1)^[b.1 * m] y) := by
        have h := congrFun hcol2 r
        dsimp only [color] at h
        rw [hrx, hry] at h
        exact h
      have hdx := hpickBad _ hbm_x j hj
      have hdy := hpickBad _ hbm_y j hj
      rw [← hpick_eq] at hdy
      calc dist ((Φ 1)^[j] ((Φ 1)^[b.1 * m] x)) ((Φ 1)^[j] ((Φ 1)^[b.1 * m] y))
          ≤ dist ((Φ 1)^[j] ((Φ 1)^[b.1 * m] x)) ((Φ 1)^[j] (pickBad ((Φ 1)^[b.1 * m] x)).1) +
            dist ((Φ 1)^[j] (pickBad ((Φ 1)^[b.1 * m] x)).1) ((Φ 1)^[j] ((Φ 1)^[b.1 * m] y)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdx (by rwa [dist_comm])
        _ = ε := add_halves ε
    · have hby : (Φ 1)^[b.1 * m] y ∉ A := mt hbad_iff.mpr hbx
      have hux : (Φ 1)^[b.1 * m] x ∈ Uη := by
        by_contra h; exact hbx ⟨hbm_x, h⟩
      have huy : (Φ 1)^[b.1 * m] y ∈ Uη := by
        by_contra h; exact hby ⟨hbm_y, h⟩
      have hpick_eq : pickGood ((Φ 1)^[b.1 * m] x) = pickGood ((Φ 1)^[b.1 * m] y) := by
        have h := congrFun hcol3 b
        dsimp only [color] at h
        rw [if_neg hbx, if_neg hby] at h
        exact h
      have hdx := hpickGood _ ⟨hbm_x, hux⟩ j hj
      have hdy := hpickGood _ ⟨hbm_y, huy⟩ j hj
      rw [← hpick_eq] at hdy
      calc dist ((Φ 1)^[j] ((Φ 1)^[b.1 * m] x)) ((Φ 1)^[j] ((Φ 1)^[b.1 * m] y))
          ≤ dist ((Φ 1)^[j] ((Φ 1)^[b.1 * m] x)) ((Φ 1)^[j] (pickGood ((Φ 1)^[b.1 * m] x)).1) +
            dist ((Φ 1)^[j] (pickGood ((Φ 1)^[b.1 * m] x)).1) ((Φ 1)^[j] ((Φ 1)^[b.1 * m] y)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdx (by rwa [dist_comm])
        _ = ε := add_halves ε
  -- Finally, show `((n/m + 2)^C * (s1Card + 1)^C * s0Card^(n/m + 1)) ≤ exp(br * n)` eventually!
  have hs0_le : (s0Card : ℝ) ≤ Real.exp (γ * (m : ℝ)) := by
    have h1 : (s0Card : ENNReal) ≤ ENNReal.ofReal (Real.exp (γ * (m : ℝ))) := by
      have : (s0Card : ENat) = Dynamics.coverMincard (Φ 1) K₀ {p | dist p.1 p.2 < ε / 4} m := hS0_card
      rw [← ENat.toENNReal_coe, this]
      exact hm_card
    have h2 : ENNReal.ofReal (s0Card : ℝ) ≤ ENNReal.ofReal (Real.exp (γ * (m : ℝ))) := by
      simpa using h1
    exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt (Real.exp_pos _))).mp h2
  -- Notice `br - γ = br - (h0 + (br - h0)/4) = 3*(br - h0)/4 > 0`!
  set δrate : ℝ := br - γ
  have hδrate : 0 < δrate := by simp only [δrate, γ, α]; linarith
  have hlim : Tendsto (fun n : ℕ =>
      (((n : ℝ) + 2) ^ C * ((s1Card + 1 : ℕ) : ℝ) ^ C * Real.exp (γ * (m : ℝ))) *
        Real.exp (-(δrate * (n : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (x + 2) ^ C * Real.exp (-(δrate * x))) atTop (𝓝 0) := by
      have hshift : Tendsto (fun x : ℝ => x + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ 2 tendsto_id
      have hbase : Tendsto (fun y : ℝ => y ^ C * Real.exp (-δrate * y)) atTop (𝓝 0) := by
        have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero C
        have hscale : Tendsto (fun y : ℝ => δrate * y) atTop atTop :=
          Tendsto.const_mul_atTop hδrate tendsto_id
        have hcomp := (this.comp hscale).const_mul (δrate ^ C)⁻¹
        simp only [Function.comp_def, mul_zero] at hcomp
        refine hcomp.congr fun y => ?_
        rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero C hδrate.ne'), one_mul]
        ring_nf
      have hcomp := (hbase.comp hshift).const_mul (Real.exp (2 * δrate))
      simp only [Function.comp_def, mul_zero] at hcomp
      refine hcomp.congr fun x => ?_
      have hexp : Real.exp (2 * δrate) * Real.exp (-δrate * (x + 2)) = Real.exp (-(δrate * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (2 * δrate) * ((x + 2) ^ C * Real.exp (-δrate * (x + 2)))
          = (x + 2) ^ C * (Real.exp (2 * δrate) * Real.exp (-δrate * (x + 2))) := by ring
        _ = (x + 2) ^ C * Real.exp (-(δrate * x)) := by rw [hexp]
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul
      (((s1Card + 1 : ℕ) : ℝ) ^ C * Real.exp (γ * (m : ℝ)))
    simp only [Function.comp_def, mul_zero] at h2
    refine h2.congr fun n => ?_; ring
  have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hbn : b * (n : EReal) = ((br * (n : ℝ) : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hb_top hb_ne_bot]; norm_cast
  rw [hbn, EReal.exp_coe]
  have hcard := hblock_bound n hn1
  have hγ_nonneg : 0 ≤ γ := by
    have hh0_nonneg : 0 ≤ h0 := by
      have : (0 : EReal) ≤ (h0 : EReal) := hh0_eq.symm ▸ hge0
      exact_mod_cast this
    simp only [γ]; linarith
  have hdiv_le : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n m
  have hs0_pow : ((s0Card : ℝ)) ^ (n / m + 1) ≤ Real.exp (γ * (n : ℝ)) * Real.exp (γ * (m : ℝ)) := by
    calc (s0Card : ℝ) ^ (n / m + 1)
        ≤ (Real.exp (γ * (m : ℝ))) ^ (n / m + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hs0_le _
      _ = Real.exp (((n / m + 1 : ℕ) : ℝ) * (γ * (m : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (γ * (((n / m : ℕ) : ℝ) * (m : ℝ))) * Real.exp (γ * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (γ * (n : ℝ)) * Real.exp (γ * (m : ℝ)) := by
          gcongr
  have hnm_le : ((n / m + 2 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
    have : n / m ≤ n := Nat.div_le_self n m
    exact_mod_cast (show n / m + 2 ≤ n + 2 by omega)
  have hreal_le : (((n / m + 2) ^ C * (s1Card + 1) ^ C * s0Card ^ (n / m + 1) : ℕ) : ℝ) ≤
      Real.exp (br * (n : ℝ)) := by
    have hlt1 : (((n : ℝ) + 2) ^ C * ((s1Card + 1 : ℕ) : ℝ) ^ C * Real.exp (γ * (m : ℝ))) ≤
        Real.exp (δrate * (n : ℝ)) := by
      have hpos : 0 < Real.exp (δrate * (n : ℝ)) := Real.exp_pos _
      rw [Real.exp_neg] at hn
      exact le_of_lt (((mul_inv_lt_iff₀ hpos).mp hn).trans_eq (one_mul _))
    push_cast
    calc (((n / m : ℕ) : ℝ) + 2) ^ C * ((s1Card : ℝ) + 1) ^ C * (s0Card : ℝ) ^ (n / m + 1)
        ≤ ((n : ℝ) + 2) ^ C * ((s1Card + 1 : ℕ) : ℝ) ^ C *
            (Real.exp (γ * (n : ℝ)) * Real.exp (γ * (m : ℝ))) := by
          have hnm' : ((n / m : ℕ) : ℝ) + 2 ≤ (n : ℝ) + 2 := by
            have : n / m ≤ n := Nat.div_le_self n m
            have : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          have h1 : (((n / m : ℕ) : ℝ) + 2) ^ C ≤ ((n : ℝ) + 2) ^ C :=
            pow_le_pow_left₀ (by positivity) hnm' C
          have h2 : ((s1Card : ℝ) + 1) ^ C = ((s1Card + 1 : ℕ) : ℝ) ^ C := by push_cast; rfl
          rw [h2]
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hs0_pow
            (by positivity) (by positivity)
      _ = (((n : ℝ) + 2) ^ C * ((s1Card + 1 : ℕ) : ℝ) ^ C * Real.exp (γ * (m : ℝ))) *
            Real.exp (γ * (n : ℝ)) := by ring
      _ ≤ Real.exp (δrate * (n : ℝ)) * Real.exp (γ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hlt1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (br * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; simp only [δrate]; ring
  calc (Dynamics.coverMincard (Φ 1) K {p | dist p.1 p.2 < ε} n).toENNReal
      ≤ (((n / m + 2) ^ C * (s1Card + 1) ^ C * s0Card ^ (n / m + 1) : ℕ) : ENat).toENNReal :=
        ENat.toENNReal_mono hcard
    _ = ENNReal.ofReal (((n / m + 2) ^ C * (s1Card + 1) ^ C * s0Card ^ (n / m + 1) : ℕ) : ℝ) := by
        rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (br * (n : ℝ))) := ENNReal.ofReal_le_ofReal hreal_le

/-- A sequence `a : ℕ → ℝ` is unimodal if it changes monotonicity direction at most once. -/
private def IsUnimodalSeq (a : ℕ → ℝ) : Prop :=
  ∃ m : ℕ,
    (MonotoneOn a (Iic m) ∧ AntitoneOn a (Ici m)) ∨
    (AntitoneOn a (Iic m) ∧ MonotoneOn a (Ici m))

/-- If every orbit `k ↦ T^[k] v` on compact `K ⊆ Fin 3 → ℝ` has each coordinate unimodal,
then `coverEntropy T K ≤ 0`. -/
private lemma coverEntropy_le_zero_of_unimodal {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (huni : ∀ v ∈ K, ∀ i : Fin 3, IsUnimodalSeq (fun k => (T^[k] v) i))
    (hmem : ∀ v ∈ K, ∀ k : ℕ, T^[k] v ∈ K) :
    Dynamics.coverEntropy T K ≤ 0 := by
  obtain ⟨M, hM0, hM⟩ := norm_le_of_compact hK
  refine coverEntropy_le_zero_of_poly_cover fun ε hε => ?_
  -- Bin `[-M, M]` into `B` bins of width `ε / 2`!
  obtain ⟨B, hB⟩ := exists_nat_gt (4 * M / ε + 1)
  have hBpos : 1 ≤ B := by
    have h1 : (0 : ℝ) < 4 * M / ε + 1 := by positivity
    have h2 : (0 : ℝ) < (B : ℝ) := lt_trans h1 hB
    have h3 : 0 < B := Nat.cast_pos.mp h2
    omega
  -- For a single unimodal sequence taking values in `Fin B`, the sequence is determined by:
  -- - direction bit `Bool` (up-then-down vs down-then-up)
  -- - turning index `m : Fin (n + 1)`
  -- - first-half bin transitions: at most `B` times `t ∈ Fin (n + 1)` where bin changes
  --   (specifically, for each bin `b : Fin B`, the first index `k ≤ m` where `bin(k) ≥ b` or `≤ b`!)
  -- WAIT: for ANY monotone function `f : Fin n → Fin B`, `f` is UNIQUELY determined by
  -- `cut : Fin B → Fin (n + 1)` where `cut b = #{k : Fin n | f k < b}`!!
  -- CHECK THAT: `f k < b ↔ k < cut b`!! (Since `f` is monotone, `{k | f k < b}` is an initial segment!)
  -- Same for antitone: `f k < b ↔ cut b ≤ k` (a final segment)!
  -- So a unimodal `f : Fin n → Fin B` is UNIQUELY determined by:
  -- `(dir : Bool, m : Fin (n + 1), cut1 : Fin B → Fin (n + 1), cut2 : Fin B → Fin (n + 1))`!!
  -- Total states per coordinate: `2 * (n + 1) * (n + 1)^B * (n + 1)^B = 2 * (n + 1)^(2*B + 1)`!
  -- Total states for 3 coordinates: `8 * (n + 1)^(6 * B + 3)`!!
  refine ⟨8, 6 * B + 3, fun n hn => ?_⟩
  let bin : ℝ → Fin B := fun x =>
    ⟨min (B - 1) (Nat.floor ((x + M) / (ε / 2))), by omega⟩
  have hbin_mono : ∀ x y : ℝ, x ≤ y → (bin x).1 ≤ (bin y).1 := by
    intro x y hxy
    apply min_le_min_left
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hbin_close : ∀ x y : ℝ, |x| ≤ M → |y| ≤ M → bin x = bin y → |x - y| < ε := by
    intro x y hx hy hbeq
    have hval : (bin x).1 = (bin y).1 := congrArg Fin.val hbeq
    have hx_nonneg : 0 ≤ (x + M) / (ε / 2) := div_nonneg (by linarith [(abs_le.mp hx).1]) (by linarith)
    have hy_nonneg : 0 ≤ (y + M) / (ε / 2) := div_nonneg (by linarith [(abs_le.mp hy).1]) (by linarith)
    have hx_lt : (x + M) / (ε / 2) < (B : ℝ) - 1 := by
      have h1 : x + M ≤ 2 * M := by linarith [(abs_le.mp hx).2]
      have h2 : (x + M) / (ε / 2) ≤ 4 * M / ε := by
        calc (x + M) / (ε / 2) ≤ (2 * M) / (ε / 2) := div_le_div_of_nonneg_right h1 (by linarith)
          _ = 4 * M / ε := by field_simp; ring
      linarith
    have hy_lt : (y + M) / (ε / 2) < (B : ℝ) - 1 := by
      have h1 : y + M ≤ 2 * M := by linarith [(abs_le.mp hy).2]
      have h2 : (y + M) / (ε / 2) ≤ 4 * M / ε := by
        calc (y + M) / (ε / 2) ≤ (2 * M) / (ε / 2) := div_le_div_of_nonneg_right h1 (by linarith)
          _ = 4 * M / ε := by field_simp; ring
      linarith
    have hfx_le : Nat.floor ((x + M) / (ε / 2)) ≤ B - 1 := by
      have : (Nat.floor ((x + M) / (ε / 2)) : ℝ) < (B : ℝ) - 1 :=
        (Nat.floor_le hx_nonneg).trans_lt hx_lt
      have : (Nat.floor ((x + M) / (ε / 2)) : ℝ) < ((B - 1 : ℕ) : ℝ) := by
        rwa [Nat.cast_sub hBpos, Nat.cast_one]
      exact le_of_lt (Nat.cast_lt.mp this)
    have hfy_le : Nat.floor ((y + M) / (ε / 2)) ≤ B - 1 := by
      have : (Nat.floor ((y + M) / (ε / 2)) : ℝ) < (B : ℝ) - 1 :=
        (Nat.floor_le hy_nonneg).trans_lt hy_lt
      have : (Nat.floor ((y + M) / (ε / 2)) : ℝ) < ((B - 1 : ℕ) : ℝ) := by
        rwa [Nat.cast_sub hBpos, Nat.cast_one]
      exact le_of_lt (Nat.cast_lt.mp this)
    simp only [bin, min_eq_right hfx_le, min_eq_right hfy_le] at hval
    have h1 := Nat.floor_le hx_nonneg
    have h2 := Nat.lt_floor_add_one ((x + M) / (ε / 2))
    have h3 := Nat.floor_le hy_nonneg
    have h4 := Nat.lt_floor_add_one ((y + M) / (ε / 2))
    rw [hval] at h1 h2
    have hdiff : |(x + M) / (ε / 2) - (y + M) / (ε / 2)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hrew : (x + M) / (ε / 2) - (y + M) / (ε / 2) = (x - y) / (ε / 2) := by ring
    rw [hrew, abs_div, abs_of_pos (half_pos hε), div_lt_one (half_pos hε)] at hdiff
    linarith
  let CoordCode := Bool × Fin (n + 1) × (Fin B → Fin (n + 1)) × (Fin B → Fin (n + 1))
  let ι := Fin 3 → CoordCode
  have hcard_ι : Fintype.card ι = 8 * (n + 1) ^ (6 * B + 3) := by
    simp only [ι, CoordCode, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    ring
  classical
  -- Encode any unimodal sequence `a : ℕ → ℝ` into `CoordCode`!
  let encode : (ℕ → ℝ) → CoordCode := fun a =>
    if h : IsUnimodalSeq a then
      let m0 := Classical.choose h
      let m := min m0 n
      let hm : m < n + 1 := Nat.lt_succ_of_le (min_le_right _ _)
      let dir : Bool := decide (MonotoneOn a (Iic m0) ∧ AntitoneOn a (Ici m0))
      let f : ℕ → Fin B := fun k => bin (a k)
      let c1 : Fin B → Fin (n + 1) := fun b =>
        ⟨((Finset.range m).filter fun k => (f k).1 < b.1).card,
          lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hm⟩
      let c2 : Fin B → Fin (n + 1) := fun b =>
        ⟨((Finset.Ico m n).filter fun k => (f k).1 < b.1).card,
          lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega))
            (Nat.lt_succ_self n)⟩
      (dir, ⟨m, hm⟩, c1, c2)
    else
      (false, ⟨0, Nat.zero_lt_succ n⟩, fun _ => ⟨0, Nat.zero_lt_succ n⟩, fun _ => ⟨0, Nat.zero_lt_succ n⟩)
  -- Helper: a monotone or antitone function `g : ℕ → ℕ` on `Ico lo hi` is uniquely determined on `Ico lo hi`
  -- by `fun b : Fin B => ((Finset.Ico lo hi).filter fun k => g k < b.1).card` (assuming `g k < B`)!
  have hmono_det : ∀ (lo hi : ℕ) (g1 g2 : ℕ → ℕ),
      (∀ k, lo ≤ k → k < hi → g1 k < B ∧ g2 k < B) →
      (∀ k1 k2, lo ≤ k1 → k1 ≤ k2 → k2 < hi → g1 k1 ≤ g1 k2 ∧ g2 k1 ≤ g2 k2) →
      (∀ b : Fin B, ((Finset.Ico lo hi).filter fun k => g1 k < b.1).card =
        ((Finset.Ico lo hi).filter fun k => g2 k < b.1).card) →
      ∀ k, lo ≤ k → k < hi → g1 k = g2 k := by
    intro lo hi g1 g2 hlt hmo hcards k hlo hhi
    -- Prove `∀ b : Fin B, g1 k < b.1 ↔ g2 k < b.1`!
    have hiff : ∀ b : Fin B, g1 k < b.1 ↔ g2 k < b.1 := by
      intro b
      -- Since `g1` is monotone on `[lo, hi)`, `S1 = {j ∈ [lo, hi) | g1 j < b}` is `[lo, lo + |S1|)`!
      have hinit : ∀ (g : ℕ → ℕ),
          (∀ k1 k2, lo ≤ k1 → k1 ≤ k2 → k2 < hi → g k1 ≤ g k2) →
          ∀ j, lo ≤ j → j < hi →
            (g j < b.1 ↔ j < lo + ((Finset.Ico lo hi).filter fun t => g t < b.1).card) := by
        intro g hg j hjlo hjhi
        set Sg := (Finset.Ico lo hi).filter fun t => g t < b.1
        constructor
        · intro hgj
          have hsub : Finset.Ico lo (j + 1) ⊆ Sg := by
            intro t ht
            rw [Finset.mem_Ico] at ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht.1, by omega⟩, ?_⟩
            exact lt_of_le_of_lt (hg t j ht.1 (by omega) hjhi) hgj
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Ico] at hc
          omega
        · intro hjlt
          by_contra hge
          push Not at hge
          have hsub : Sg ⊆ Finset.Ico lo j := by
            intro t ht
            rw [Finset.mem_filter, Finset.mem_Ico] at ht
            rw [Finset.mem_Ico]
            refine ⟨ht.1.1, ?_⟩
            by_contra htj
            push Not at htj
            have := hg j t hjlo htj ht.1.2
            omega
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Ico] at hc
          omega
      rw [hinit g1 (fun a b h1 h2 h3 => (hmo a b h1 h2 h3).1) k hlo hhi,
          hinit g2 (fun a b h1 h2 h3 => (hmo a b h1 h2 h3).2) k hlo hhi, hcards b]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have := (hiff ⟨g2 k, (hlt k hlo hhi).2⟩).mp hlt'
      exact lt_irrefl _ this
    · have := (hiff ⟨g1 k, (hlt k hlo hhi).1⟩).mpr hgt'
      exact lt_irrefl _ this
  have hanti_det : ∀ (lo hi : ℕ) (g1 g2 : ℕ → ℕ),
      (∀ k, lo ≤ k → k < hi → g1 k < B ∧ g2 k < B) →
      (∀ k1 k2, lo ≤ k1 → k1 ≤ k2 → k2 < hi → g1 k2 ≤ g1 k1 ∧ g2 k2 ≤ g2 k1) →
      (∀ b : Fin B, ((Finset.Ico lo hi).filter fun k => g1 k < b.1).card =
        ((Finset.Ico lo hi).filter fun k => g2 k < b.1).card) →
      ∀ k, lo ≤ k → k < hi → g1 k = g2 k := by
    intro lo hi g1 g2 hlt han hcards k hlo hhi
    have hiff : ∀ b : Fin B, g1 k < b.1 ↔ g2 k < b.1 := by
      intro b
      have hfin : ∀ (g : ℕ → ℕ),
          (∀ k1 k2, lo ≤ k1 → k1 ≤ k2 → k2 < hi → g k2 ≤ g k1) →
          ∀ j, lo ≤ j → j < hi →
            (g j < b.1 ↔ hi - ((Finset.Ico lo hi).filter fun t => g t < b.1).card ≤ j) := by
        intro g hg j hjlo hjhi
        set Sg := (Finset.Ico lo hi).filter fun t => g t < b.1
        constructor
        · intro hgj
          have hsub : Finset.Ico j hi ⊆ Sg := by
            intro t ht
            rw [Finset.mem_Ico] at ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ht.2⟩, ?_⟩
            exact lt_of_le_of_lt (hg j t hjlo ht.1 ht.2) hgj
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Ico] at hc
          omega
        · intro hjge
          by_contra hge
          push Not at hge
          have hsub : Sg ⊆ Finset.Ico (j + 1) hi := by
            intro t ht
            rw [Finset.mem_filter, Finset.mem_Ico] at ht
            rw [Finset.mem_Ico]
            refine ⟨?_, ht.1.2⟩
            by_contra htj
            push Not at htj
            have := hg t j ht.1.1 (by omega) hjhi
            omega
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Ico] at hc
          omega
      rw [hfin g1 (fun a b h1 h2 h3 => (han a b h1 h2 h3).1) k hlo hhi,
          hfin g2 (fun a b h1 h2 h3 => (han a b h1 h2 h3).2) k hlo hhi, hcards b]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have := (hiff ⟨g2 k, (hlt k hlo hhi).2⟩).mp hlt'
      exact lt_irrefl _ this
    · have := (hiff ⟨g1 k, (hlt k hlo hhi).1⟩).mpr hgt'
      exact lt_irrefl _ this
  let color : (Fin 3 → ℝ) → ι := fun v i => encode (fun k => (T^[k] v) i)
  rw [← hcard_ι]
  refine coverMincard_le_of_coloring color fun x hx y hy hcol k hk => ?_
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  apply hbin_close _ _ (hM _ (hmem x hx k) i) (hM _ (hmem y hy k) i)
  apply Fin.ext
  have hux := huni x hx i
  have huy := huni y hy i
  have heq_i := congrFun hcol i
  dsimp only [color, encode] at heq_i
  rw [dif_pos hux, dif_pos huy] at heq_i
  set mx0 := Classical.choose hux
  set my0 := Classical.choose huy
  have hmx_spec := Classical.choose_spec hux
  have hmy_spec := Classical.choose_spec huy
  have hdir_eq : decide (MonotoneOn (fun k => (T^[k] x) i) (Iic mx0) ∧
      AntitoneOn (fun k => (T^[k] x) i) (Ici mx0)) =
      decide (MonotoneOn (fun k => (T^[k] y) i) (Iic my0) ∧
      AntitoneOn (fun k => (T^[k] y) i) (Ici my0)) := congrArg Prod.fst heq_i
  have hm_eq : min mx0 n = min my0 n := congrArg (fun p => p.2.1.1) heq_i
  have hc1_eq : ∀ b : Fin B,
      ((Finset.range (min mx0 n)).filter fun t => (bin ((T^[t] x) i)).1 < b.1).card =
      ((Finset.range (min my0 n)).filter fun t => (bin ((T^[t] y) i)).1 < b.1).card :=
    fun b => congrArg Fin.val (congrFun (congrArg (fun p => p.2.2.1) heq_i) b)
  have hc2_eq : ∀ b : Fin B,
      ((Finset.Ico (min mx0 n) n).filter fun t => (bin ((T^[t] x) i)).1 < b.1).card =
      ((Finset.Ico (min my0 n) n).filter fun t => (bin ((T^[t] y) i)).1 < b.1).card :=
    fun b => congrArg Fin.val (congrFun (congrArg (fun p => p.2.2.2) heq_i) b)
  set m := min mx0 n
  have hmx_ge : m ≤ mx0 := min_le_left _ _
  have hmy_ge : m ≤ my0 := hm_eq ▸ min_le_left _ _
  have hcases_x : (MonotoneOn (fun k => (T^[k] x) i) (Iic mx0) ∧
      AntitoneOn (fun k => (T^[k] x) i) (Ici mx0)) ∨
      (AntitoneOn (fun k => (T^[k] x) i) (Iic mx0) ∧
      MonotoneOn (fun k => (T^[k] x) i) (Ici mx0)) := hmx_spec
  by_cases hdir : MonotoneOn (fun k => (T^[k] x) i) (Iic mx0) ∧
      AntitoneOn (fun k => (T^[k] x) i) (Ici mx0)
  · have hdir_y : MonotoneOn (fun k => (T^[k] y) i) (Iic my0) ∧
        AntitoneOn (fun k => (T^[k] y) i) (Ici my0) := by
      have : decide (MonotoneOn (fun k => (T^[k] y) i) (Iic my0) ∧
          AntitoneOn (fun k => (T^[k] y) i) (Ici my0)) = true := by
        rw [← hdir_eq]; exact decide_eq_true hdir
      exact of_decide_eq_true this
    by_cases hkm : k < m
    · refine hmono_det 0 m (fun t => (bin ((T^[t] x) i)).1) (fun t => (bin ((T^[t] y) i)).1)
        (fun t _ _ => ⟨(bin _).2, (bin _).2⟩)
        (fun t1 t2 _ h12 h2m => ⟨hbin_mono _ _ (hdir.1 (show t1 ≤ mx0 by omega) (show t2 ≤ mx0 by omega) h12),
          hbin_mono _ _ (hdir_y.1 (show t1 ≤ my0 by omega) (show t2 ≤ my0 by omega) h12)⟩)
        (fun b => by rw [← Finset.range_eq_Ico]; simpa [m, hm_eq] using hc1_eq b)
        k (Nat.zero_le k) hkm
    · push Not at hkm
      have hmx_eq : mx0 = m := by
        have hmn : m < n := lt_of_le_of_lt hkm hk
        have : min mx0 n < n := hmn
        omega
      have hmy_eq : my0 = m := by
        have hmn : m < n := lt_of_le_of_lt hkm hk
        have : min my0 n < n := hm_eq ▸ hmn
        omega
      refine hanti_det m n (fun t => (bin ((T^[t] x) i)).1) (fun t => (bin ((T^[t] y) i)).1)
        (fun t _ _ => ⟨(bin _).2, (bin _).2⟩)
        (fun t1 t2 h1m h12 _ => ⟨hbin_mono _ _ (hdir.2 (show mx0 ≤ t1 by omega) (show mx0 ≤ t2 by omega) h12),
          hbin_mono _ _ (hdir_y.2 (show my0 ≤ t1 by omega) (show my0 ≤ t2 by omega) h12)⟩)
        (fun b => by simpa [m, hm_eq] using hc2_eq b)
        k hkm hk
  · have hanti_x := hcases_x.resolve_left hdir
    have hdir_y_false : ¬ (MonotoneOn (fun k => (T^[k] y) i) (Iic my0) ∧
        AntitoneOn (fun k => (T^[k] y) i) (Ici my0)) := by
      intro hy_m
      have : decide (MonotoneOn (fun k => (T^[k] x) i) (Iic mx0) ∧
          AntitoneOn (fun k => (T^[k] x) i) (Ici mx0)) = true := by
        rw [hdir_eq]; exact decide_eq_true hy_m
      exact hdir (of_decide_eq_true this)
    have hanti_y := hmy_spec.resolve_left hdir_y_false
    by_cases hkm : k < m
    · refine hanti_det 0 m (fun t => (bin ((T^[t] x) i)).1) (fun t => (bin ((T^[t] y) i)).1)
        (fun t _ _ => ⟨(bin _).2, (bin _).2⟩)
        (fun t1 t2 _ h12 h2m => ⟨hbin_mono _ _ (hanti_x.1 (show t1 ≤ mx0 by omega) (show t2 ≤ mx0 by omega) h12),
          hbin_mono _ _ (hanti_y.1 (show t1 ≤ my0 by omega) (show t2 ≤ my0 by omega) h12)⟩)
        (fun b => by rw [← Finset.range_eq_Ico]; simpa [m, hm_eq] using hc1_eq b)
        k (Nat.zero_le k) hkm
    · push Not at hkm
      have hmx_eq : mx0 = m := by
        have : min mx0 n < n := lt_of_le_of_lt hkm hk; omega
      have hmy_eq : my0 = m := by
        have : min my0 n < n := hm_eq ▸ lt_of_le_of_lt hkm hk; omega
      refine hmono_det m n (fun t => (bin ((T^[t] x) i)).1) (fun t => (bin ((T^[t] y) i)).1)
        (fun t _ _ => ⟨(bin _).2, (bin _).2⟩)
        (fun t1 t2 h1m h12 _ => ⟨hbin_mono _ _ (hanti_x.2 (show mx0 ≤ t1 by omega) (show mx0 ≤ t2 by omega) h12),
          hbin_mono _ _ (hanti_y.2 (show my0 ≤ t1 by omega) (show my0 ≤ t2 by omega) h12)⟩)
        (fun b => by simpa [m, hm_eq] using hc2_eq b)
        k hkm hk

/-- Bounded-period periodic flow ⇒ linear cover size ⇒ zero topological entropy! -/
private lemma coverEntropy_le_zero_of_bounded_period
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    {Tmin Tmax : ℝ} (hTmin : 0 < Tmin) (hTle : Tmin ≤ Tmax)
    (hper : ∀ v ∈ K, ∃ T : ℝ, Tmin ≤ T ∧ T ≤ Tmax ∧ Φ T v = v) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  obtain ⟨B, hB0, hB⟩ := flow_speed_bound hflow hlip
  refine coverEntropy_le_zero_of_poly_cover fun ε hε => ?_
  -- Choose `δ_x` so `2 * δ_x * exp(Lip * Tmax) < ε / 2` and `δ_t` so `B * δ_t < ε / 2`.
  let δx : ℝ := (ε / 4) * Real.exp (-((Lip : ℝ) * Tmax))
  have hδx : 0 < δx := by positivity
  let δt : ℝ := (ε / 2) / (B + 1)
  have hδt : 0 < δt := by positivity
  -- Cover compact `K` by finitely many balls of radius `δx / 2`.
  obtain ⟨S, hS_sub, hS_cov⟩ : ∃ S : Finset (Fin 3 → ℝ), (S : Set (Fin 3 → ℝ)) ⊆ K ∧
      ∀ v ∈ K, ∃ s ∈ S, dist v s < δx / 2 := by
    obtain ⟨Sset, hSsub, hSfin, hScov⟩ := hflow.compact.elim_finite_subcover_image
      (s := K) (c := fun x => Metric.ball x (δx / 2))
      (fun x _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (half_pos hδx)))
    refine ⟨hSfin.toFinset, ?_, fun x hx => ?_⟩
    · intro s hs; exact hSsub ((Set.Finite.mem_toFinset hSfin).mp hs)
    · have hm := hScov hx
      simp only [Set.mem_iUnion, exists_prop] at hm
      obtain ⟨s, hs, hxs⟩ := hm
      exact ⟨s, (Set.Finite.mem_toFinset hSfin).mpr hs, Metric.mem_ball.mp hxs⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · refine ⟨1, 0, fun n _ => ?_⟩; simp
  have hSnemp : S.Nonempty := by
    obtain ⟨s, hs, _⟩ := hS_cov v0 hv0; exact ⟨s, hs⟩
  obtain ⟨s_def, hs_def⟩ := hSnemp
  obtain ⟨M_t, hMt⟩ := exists_nat_gt ((Tmax - Tmin) / (δt * Tmin) + 1)
  have hMt_pos : 1 ≤ M_t := by
    have h1 : (0 : ℝ) < (Tmax - Tmin) / (δt * Tmin) + 1 := by
      have : 0 ≤ (Tmax - Tmin) / (δt * Tmin) := div_nonneg (sub_nonneg.mpr hTle) (by positivity)
      linarith
    have h2 : 0 < M_t := Nat.cast_pos.mp (lt_trans h1 hMt)
    omega
  refine ⟨S.card * M_t, 1, fun n hn => ?_⟩
  classical
  let pickS : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v =>
    if h : v ∈ K then Classical.choose (hS_cov v h) else s_def
  have hpickS_mem : ∀ v (hv : v ∈ K), pickS v ∈ S := fun v hv => by
    simp only [pickS, dif_pos hv]; exact (Classical.choose_spec (hS_cov v hv)).1
  have hpickS_dist : ∀ v (hv : v ∈ K), dist v (pickS v) < δx / 2 := fun v hv => by
    simp only [pickS, dif_pos hv]; exact (Classical.choose_spec (hS_cov v hv)).2
  let pickT : (Fin 3 → ℝ) → ℝ := fun v =>
    if h : v ∈ K then Classical.choose (hper v h) else Tmin
  have hpickT_lo : ∀ v (hv : v ∈ K), Tmin ≤ pickT v := fun v hv => by
    simp only [pickT, dif_pos hv]; exact (Classical.choose_spec (hper v hv)).1
  have hpickT_hi : ∀ v (hv : v ∈ K), pickT v ≤ Tmax := fun v hv => by
    simp only [pickT, dif_pos hv]; exact (Classical.choose_spec (hper v hv)).2.1
  have hpickT_eq : ∀ v (hv : v ∈ K), Φ (pickT v) v = v := fun v hv => by
    simp only [pickT, dif_pos hv]; exact (Classical.choose_spec (hper v hv)).2.2
  let Pbins : ℕ := M_t * (n + 1)
  have hPbins_pos : 1 ≤ Pbins := by
    change 1 ≤ M_t * (n + 1)
    nlinarith
  let tbin : ℝ → Fin Pbins := fun T =>
    ⟨min (Pbins - 1) (Nat.floor ((T - Tmin) / (δt * Tmin / (n : ℝ)))), by omega⟩
  let ι := S × Fin Pbins
  have hcard_ι : Fintype.card ι = S.card * M_t * (n + 1) ^ 1 := by
    simp only [ι, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Pbins, pow_one]
    ring
  let color : (Fin 3 → ℝ) → ι := fun v =>
    if hv : v ∈ K then (⟨pickS v, hpickS_mem v hv⟩, tbin (pickT v))
    else (⟨s_def, hs_def⟩, ⟨0, hPbins_pos⟩)
  rw [← hcard_ι]
  refine coverMincard_le_of_coloring color fun x hx y hy hcol k hk => ?_
  dsimp only [color] at hcol
  rw [dif_pos hx, dif_pos hy] at hcol
  have hs_eq : pickS x = pickS y := congrArg (fun p => p.1.1) hcol
  have ht_eq : tbin (pickT x) = tbin (pickT y) := congrArg Prod.snd hcol
  have hdist_xy : dist x y < δx := by
    calc dist x y ≤ dist x (pickS x) + dist (pickS x) y := dist_triangle _ _ _
      _ = dist x (pickS x) + dist y (pickS y) := by rw [hs_eq, dist_comm y]
      _ < δx / 2 + δx / 2 := add_lt_add (hpickS_dist x hx) (hpickS_dist y hy)
      _ = δx := add_halves δx
  set Tx := pickT x
  set Ty := pickT y
  have hTx_lo := hpickT_lo x hx
  have hTx_hi := hpickT_hi x hx
  have hTy_lo := hpickT_lo y hy
  have hTy_hi := hpickT_hi y hy
  -- Show `|Tx - Ty| < δt * Tmin / n`!
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hstep_pos : 0 < δt * Tmin / (n : ℝ) := by positivity
  have hTx_lt_P : (Tx - Tmin) / (δt * Tmin / (n : ℝ)) < (Pbins : ℝ) - 1 := by
    have h1 : (Tx - Tmin) / (δt * Tmin / (n : ℝ)) ≤ (Tmax - Tmin) / (δt * Tmin) * (n : ℝ) := by
      have : (Tx - Tmin) / (δt * Tmin / (n : ℝ)) = (Tx - Tmin) / (δt * Tmin) * (n : ℝ) := by
        field_simp
      rw [this]
      gcongr
    have h2 : (Tmax - Tmin) / (δt * Tmin) * (n : ℝ) < ((M_t : ℝ) - 1) * (n : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hn_pos
    have h3 : ((M_t : ℝ) - 1) * (n : ℝ) ≤ (M_t : ℝ) * ((n : ℝ) + 1) - 1 := by
      have : (1 : ℝ) ≤ (M_t : ℝ) := by exact_mod_cast hMt_pos
      nlinarith
    have h4 : (Pbins : ℝ) - 1 = (M_t : ℝ) * ((n : ℝ) + 1) - 1 := by
      simp only [Pbins]; push_cast; ring
    linarith
  have hTy_lt_P : (Ty - Tmin) / (δt * Tmin / (n : ℝ)) < (Pbins : ℝ) - 1 := by
    have h1 : (Ty - Tmin) / (δt * Tmin / (n : ℝ)) ≤ (Tmax - Tmin) / (δt * Tmin) * (n : ℝ) := by
      have : (Ty - Tmin) / (δt * Tmin / (n : ℝ)) = (Ty - Tmin) / (δt * Tmin) * (n : ℝ) := by
        field_simp
      rw [this]
      gcongr
    have h2 : (Tmax - Tmin) / (δt * Tmin) * (n : ℝ) < ((M_t : ℝ) - 1) * (n : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hn_pos
    have h3 : ((M_t : ℝ) - 1) * (n : ℝ) ≤ (M_t : ℝ) * ((n : ℝ) + 1) - 1 := by
      have : (1 : ℝ) ≤ (M_t : ℝ) := by exact_mod_cast hMt_pos
      nlinarith
    have h4 : (Pbins : ℝ) - 1 = (M_t : ℝ) * ((n : ℝ) + 1) - 1 := by
      simp only [Pbins]; push_cast; ring
    linarith
  have hT_diff : |Tx - Ty| < δt * Tmin / (n : ℝ) := by
    have hfx_nonneg : 0 ≤ (Tx - Tmin) / (δt * Tmin / (n : ℝ)) :=
      div_nonneg (sub_nonneg.mpr hTx_lo) (le_of_lt hstep_pos)
    have hfy_nonneg : 0 ≤ (Ty - Tmin) / (δt * Tmin / (n : ℝ)) :=
      div_nonneg (sub_nonneg.mpr hTy_lo) (le_of_lt hstep_pos)
    have hfx_le : Nat.floor ((Tx - Tmin) / (δt * Tmin / (n : ℝ))) ≤ Pbins - 1 := by
      have : (Nat.floor ((Tx - Tmin) / (δt * Tmin / (n : ℝ))) : ℝ) < ((Pbins - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hPbins_pos, Nat.cast_one]
        exact (Nat.floor_le hfx_nonneg).trans_lt hTx_lt_P
      exact le_of_lt (Nat.cast_lt.mp this)
    have hfy_le : Nat.floor ((Ty - Tmin) / (δt * Tmin / (n : ℝ))) ≤ Pbins - 1 := by
      have : (Nat.floor ((Ty - Tmin) / (δt * Tmin / (n : ℝ))) : ℝ) < ((Pbins - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hPbins_pos, Nat.cast_one]
        exact (Nat.floor_le hfy_nonneg).trans_lt hTy_lt_P
      exact le_of_lt (Nat.cast_lt.mp this)
    have hval : (tbin Tx).1 = (tbin Ty).1 := congrArg Fin.val ht_eq
    simp only [tbin, min_eq_right hfx_le, min_eq_right hfy_le] at hval
    have h1 := Nat.floor_le hfx_nonneg
    have h2 := Nat.lt_floor_add_one ((Tx - Tmin) / (δt * Tmin / (n : ℝ)))
    have h3 := Nat.floor_le hfy_nonneg
    have h4 := Nat.lt_floor_add_one ((Ty - Tmin) / (δt * Tmin / (n : ℝ)))
    rw [hval] at h1 h2
    have hlt1 : |(Tx - Tmin) / (δt * Tmin / (n : ℝ)) - (Ty - Tmin) / (δt * Tmin / (n : ℝ))| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hrew : (Tx - Tmin) / (δt * Tmin / (n : ℝ)) - (Ty - Tmin) / (δt * Tmin / (n : ℝ)) =
        (Tx - Ty) / (δt * Tmin / (n : ℝ)) := by ring
    rw [hrew, abs_div, abs_of_pos hstep_pos, div_lt_one hstep_pos] at hlt1
    exact hlt1
  -- Reduce time `k` modulo `Tx` and `Ty` by the SAME integer `m = ⌊k / Tx⌋`!
  have hper_mul : ∀ (v : Fin 3 → ℝ) (hv : v ∈ K) (T : ℝ), Φ T v = v →
      ∀ (m : ℕ) (r : ℝ), Φ (r + (m : ℝ) * T) v = Φ r v := by
    intro v hv T hT m
    induction m with
    | zero => intro r; simp
    | succ j ih =>
      intro r
      have heq : r + ((j + 1 : ℕ) : ℝ) * T = (r + (j : ℝ) * T) + T := by push_cast; ring
      rw [heq, flow_add hflow hlip hv (r + (j : ℝ) * T) T, hT, ih r]
  let m : ℕ := Nat.floor ((k : ℝ) / Tx)
  let rx : ℝ := (k : ℝ) - (m : ℝ) * Tx
  let ry : ℝ := (k : ℝ) - (m : ℝ) * Ty
  have hTx_pos : 0 < Tx := lt_of_lt_of_le hTmin hTx_lo
  have hrx_nonneg : 0 ≤ rx := by
    have h1 : (m : ℝ) ≤ (k : ℝ) / Tx := Nat.floor_le (div_nonneg (Nat.cast_nonneg k) (le_of_lt hTx_pos))
    have h2 : (m : ℝ) * Tx ≤ (k : ℝ) := (le_div_iff₀ hTx_pos).mp h1
    simp only [rx]; linarith
  have hrx_le : rx ≤ Tmax := by
    have h1 : (k : ℝ) / Tx < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (k : ℝ) < ((m : ℝ) + 1) * Tx := (div_lt_iff₀ hTx_pos).mp h1
    simp only [rx]; linarith
  have hm_le : (m : ℝ) ≤ (n : ℝ) / Tmin := by
    have h1 : (m : ℝ) ≤ (k : ℝ) / Tx := Nat.floor_le (div_nonneg (Nat.cast_nonneg k) (le_of_lt hTx_pos))
    have h2 : (k : ℝ) / Tx ≤ (n : ℝ) / Tmin := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hk
      exact div_le_div₀ (Nat.cast_nonneg n) hk_le hTmin hTx_lo
    exact h1.trans h2
  have hr_diff : |rx - ry| < δt := by
    have hrew : rx - ry = (m : ℝ) * (Ty - Tx) := by simp only [rx, ry]; ring
    rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_sub_comm]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0, hδt]
    · calc (m : ℝ) * |Tx - Ty|
          < (m : ℝ) * (δt * Tmin / (n : ℝ)) :=
            mul_lt_mul_of_pos_left hT_diff (by exact_mod_cast hmpos)
        _ ≤ ((n : ℝ) / Tmin) * (δt * Tmin / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_le (le_of_lt hstep_pos)
        _ = δt := by field_simp
  rw [flow_iterate hflow hlip hx k, flow_iterate hflow hlip hy k]
  have hkx : (k : ℝ) = rx + (m : ℝ) * Tx := by simp only [rx]; ring
  have hky : (k : ℝ) = ry + (m : ℝ) * Ty := by simp only [ry]; ring
  have hredx : Φ (k : ℝ) x = Φ rx x := by
    rw [hkx, hper_mul x hx Tx (hpickT_eq x hx) m rx]
  have hredy : Φ (k : ℝ) y = Φ ry y := by
    rw [hky, hper_mul y hy Ty (hpickT_eq y hy) m ry]
  rw [hredx, hredy]
  have h1 : dist (Φ rx x) (Φ rx y) < ε / 2 := by
    have hd := dist_flow_le hflow hlip hx hy rx
    rw [abs_of_nonneg hrx_nonneg] at hd
    have hexp : Real.exp ((Lip : ℝ) * rx) ≤ Real.exp ((Lip : ℝ) * Tmax) := by gcongr
    calc dist (Φ rx x) (Φ rx y)
        ≤ dist x y * Real.exp ((Lip : ℝ) * rx) := hd
      _ ≤ dist x y * Real.exp ((Lip : ℝ) * Tmax) := mul_le_mul_of_nonneg_left hexp dist_nonneg
      _ < δx * Real.exp ((Lip : ℝ) * Tmax) := mul_lt_mul_of_pos_right hdist_xy (Real.exp_pos _)
      _ = ε / 4 := by
          simp only [δx, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ < ε / 2 := by linarith
  have h2 : dist (Φ rx y) (Φ ry y) < ε / 2 := by
    calc dist (Φ rx y) (Φ ry y)
        ≤ B * |rx - ry| := hB y hy rx ry
      _ ≤ (B + 1) * |rx - ry| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (B + 1) * δt := mul_lt_mul_of_pos_left hr_diff (by linarith)
      _ = ε / 2 := by simp only [δt]; field_simp
  calc dist (Φ rx x) (Φ ry y)
      ≤ dist (Φ rx x) (Φ rx y) + dist (Φ rx y) (Φ ry y) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### Section 3: 1D flows, 2D monotone flows, 1D-factored flows, and Lotka-Volterra -/

/-- A flow confined to parallel 1D lines `v + ℝ • d` has every trajectory monotone,
hence zero topological entropy. -/
private lemma coverEntropy_le_zero_of_1d
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (d : Fin 3 → ℝ) (hd : d ≠ 0)
    (hline : ∀ v ∈ K, ∀ t : ℝ, ∃ u : ℝ, Φ t v = v + u • d) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  have hd_sq : 0 < ∑ i : Fin 3, d i ^ 2 := by
    have hex : ∃ i : Fin 3, d i ≠ 0 := by
      by_contra hall; push Not at hall; exact hd (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    have hpos : 0 < d i0 ^ 2 := sq_pos_of_ne_zero hi0
    have hle : d i0 ^ 2 ≤ ∑ i : Fin 3, d i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ i0)
    linarith
  -- For every `v ∈ K`, let `u(t) = (∑ i, d i * (Φ t v i - v i)) / (∑ i, d i ^ 2)`.
  -- Then `Φ t v = v + u(t) • d`, and `u` is monotone or antitone on `ℝ`!
  have hu_mono : ∀ v ∈ K,
      let u : ℝ → ℝ := fun t => (∑ i : Fin 3, d i * (Φ t v i - v i)) / (∑ i : Fin 3, d i ^ 2)
      (∀ t, Φ t v = v + u t • d) ∧ (Monotone u ∨ Antitone u) := by
    intro v hv u
    have hu_eq : ∀ t, Φ t v = v + u t • d := by
      intro t
      obtain ⟨c, hc⟩ := hline v hv t
      have hcu : u t = c := by
        simp only [u, hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
        have hsum : ∑ i : Fin 3, d i * (c * d i) = c * ∑ i : Fin 3, d i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, mul_div_cancel_right₀ _ hd_sq.ne']
      rw [hcu, hc]
    refine ⟨hu_eq, ?_⟩
    have hu_deriv : ∀ t, HasDerivAt u
        ((∑ i : Fin 3, d i * V (Φ t v) i) / (∑ i : Fin 3, d i ^ 2)) t := by
      intro t
      have hsum : HasDerivAt (fun τ => ∑ i : Fin 3, d i * (Φ τ v i - v i))
          (∑ i : Fin 3, d i * V (Φ t v) i) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hi := ((hasDerivAt_pi.mp (hflow.deriv v hv t)) i).sub_const (v i)
        simpa using hi.const_mul (d i)
      exact hsum.div_const _
    have hV_eq : ∀ t, V (Φ t v) =
        ((∑ i : Fin 3, d i * V (Φ t v) i) / (∑ i : Fin 3, d i ^ 2)) • d := by
      intro t
      have hd1 := hflow.deriv v hv t
      have hd2 : HasDerivAt (fun τ => v + u τ • d)
          (((∑ i : Fin 3, d i * V (Φ t v) i) / (∑ i : Fin 3, d i ^ 2)) • d) t := by
        simpa using ((hu_deriv t).smul_const d).const_add v
      have hcongr : (fun τ => Φ τ v) = (fun τ => v + u τ • d) := funext hu_eq
      rw [hcongr] at hd1
      exact hd1.unique hd2
    -- Key: if `u'(t0) = 0`, then `V (Φ t0 v) = 0`, so by Grönwall uniqueness `Φ t v = Φ t0 v` for all `t`!
    have hstat : ∀ t0 : ℝ, (∑ i : Fin 3, d i * V (Φ t0 v) i) / (∑ i : Fin 3, d i ^ 2) = 0 →
        ∀ t : ℝ, u t = u t0 := by
      intro t0 h0 t
      have hV0 : V (Φ t0 v) = 0 := by rw [hV_eq t0, h0, zero_smul]
      have hconst_flow : ∀ τ, Φ τ v = Φ t0 v := by
        intro τ
        have hderiv_c : ∀ s, HasDerivAt (fun _ : ℝ => Φ t0 v) (V (Φ t0 v)) s := fun s => by
          rw [hV0]; exact hasDerivAt_const s (Φ t0 v)
        have h1 : Φ (τ - t0) (Φ t0 v) = Φ τ v := by
          rw [← flow_add hflow hlip hv (τ - t0) t0, sub_add_cancel]
        rw [← h1]
        have htv : Φ t0 v ∈ K := hflow.mem v hv t0
        by_cases hs : 0 ≤ τ - t0
        · have h := dist_le_of_trajectories_ODE_of_mem
            (v := fun _ => V) (s := fun _ => K) (K := Lip)
            (f := fun s => Φ s (Φ t0 v)) (g := fun _ => Φ t0 v) (a := 0) (b := τ - t0) (δ := 0)
            (fun _ _ => hlip)
            (fun s _ => (hflow.deriv _ htv s).continuousAt.continuousWithinAt)
            (fun s _ => (hflow.deriv _ htv s).hasDerivWithinAt)
            (fun s _ => hflow.mem _ htv s)
            continuousOn_const
            (fun s _ => (hderiv_c s).hasDerivWithinAt)
            (fun _ _ => htv)
            (by simp [hflow.zero _ htv])
            (τ - t0) ⟨hs, le_refl _⟩
          simp only [zero_mul] at h
          exact dist_le_zero.mp h
        · push Not at hs
          have hlip_neg : LipschitzOnWith Lip (fun x => -V x) K := by
            rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
            intro x hx y hy; simpa [dist_neg_neg] using hlip x hx y hy
          have hderiv_r : ∀ s, HasDerivAt (fun r => Φ (-r) (Φ t0 v)) (-V (Φ (-s) (Φ t0 v))) s := fun s => by
            simpa [Function.comp_def] using (hflow.deriv _ htv (-s)).scomp s (hasDerivAt_neg s)
          have hderiv_cn : ∀ s, HasDerivAt (fun _ : ℝ => Φ t0 v) (-V (Φ t0 v)) s := fun s => by
            rw [hV0, neg_zero]; exact hasDerivAt_const s (Φ t0 v)
          have h := dist_le_of_trajectories_ODE_of_mem
            (v := fun _ x => -V x) (s := fun _ => K) (K := Lip)
            (f := fun s => Φ (-s) (Φ t0 v)) (g := fun _ => Φ t0 v) (a := 0) (b := -(τ - t0)) (δ := 0)
            (fun _ _ => hlip_neg)
            (fun s _ => (hderiv_r s).continuousAt.continuousWithinAt)
            (fun s _ => (hderiv_r s).hasDerivWithinAt)
            (fun s _ => hflow.mem _ htv (-s))
            continuousOn_const
            (fun s _ => (hderiv_cn s).hasDerivWithinAt)
            (fun _ _ => htv)
            (by simp [hflow.zero _ htv])
            (-(τ - t0)) ⟨by linarith, le_refl _⟩
          simp only [zero_mul, neg_neg] at h
          exact dist_le_zero.mp h
      simp only [u, hconst_flow t]
    -- Therefore `u'` cannot vanish unless `u` is constant; by IVT `u'` has constant sign!
    by_cases hzero : ∃ t0 : ℝ, (∑ i : Fin 3, d i * V (Φ t0 v) i) / (∑ i : Fin 3, d i ^ 2) = 0
    · obtain ⟨t0, ht0⟩ := hzero
      left
      intro a b _
      rw [hstat t0 ht0 a, hstat t0 ht0 b]
    · push Not at hzero
      -- `u'` is continuous (`Φ t v` is continuous, `V` is continuous on `K`)!
      have hV_cont : ContinuousOn V K := hlip.continuousOn
      have hΦ_cont : Continuous (fun t => Φ t v) :=
        continuous_iff_continuousAt.mpr fun t => (hflow.deriv v hv t).continuousAt
      have hderiv_cont : Continuous (fun t =>
          (∑ i : Fin 3, d i * V (Φ t v) i) / (∑ i : Fin 3, d i ^ 2)) := by
        have hcomp : Continuous (fun t => V (Φ t v)) :=
          hV_cont.comp_continuous hΦ_cont (hflow.mem v hv)
        refine Continuous.div_const ?_ _
        refine continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hcomp)
      by_cases hpos0 : 0 < (∑ i : Fin 3, d i * V (Φ 0 v) i) / (∑ i : Fin 3, d i ^ 2)
      · left
        have hall_pos : ∀ t, 0 ≤ (∑ i : Fin 3, d i * V (Φ t v) i) / (∑ i : Fin 3, d i ^ 2) := by
          intro t
          by_contra hneg
          push Not at hneg
          have hmem : (0 : ℝ) ∈ Set.Icc
              ((∑ i : Fin 3, d i * V (Φ t v) i) / (∑ i : Fin 3, d i ^ 2))
              ((∑ i : Fin 3, d i * V (Φ 0 v) i) / (∑ i : Fin 3, d i ^ 2)) := ⟨le_of_lt hneg, le_of_lt hpos0⟩
          have h0 : ∃ c, (∑ i : Fin 3, d i * V (Φ c v) i) / (∑ i : Fin 3, d i ^ 2) = 0 := by
            rcases le_total t 0 with ht0 | h0t
            · obtain ⟨c, _, hc⟩ := intermediate_value_Icc ht0 hderiv_cont.continuousOn hmem
              exact ⟨c, hc⟩
            · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0t hderiv_cont.continuousOn hmem
              exact ⟨c, hc⟩
          obtain ⟨c, hc⟩ := h0
          exact hzero c hc
        exact monotone_of_deriv_nonneg (fun t => (hu_deriv t).differentiableAt) fun t => by
          rw [(hu_deriv t).deriv]; exact hall_pos t
      · right
        have hneg0 : (∑ i : Fin 3, d i * V (Φ 0 v) i) / (∑ i : Fin 3, d i ^ 2) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos0) (hzero 0)
        have hall_neg : ∀ t, (∑ i : Fin 3, d i * V (Φ t v) i) / (∑ i : Fin 3, d i ^ 2) ≤ 0 := by
          intro t
          by_contra hpos
          push Not at hpos
          have hmem : (0 : ℝ) ∈ Set.Icc
              ((∑ i : Fin 3, d i * V (Φ 0 v) i) / (∑ i : Fin 3, d i ^ 2))
              ((∑ i : Fin 3, d i * V (Φ t v) i) / (∑ i : Fin 3, d i ^ 2)) := ⟨le_of_lt hneg0, le_of_lt hpos⟩
          have h0 : ∃ c, (∑ i : Fin 3, d i * V (Φ c v) i) / (∑ i : Fin 3, d i ^ 2) = 0 := by
            rcases le_total 0 t with h0t | ht0
            · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0t hderiv_cont.continuousOn hmem
              exact ⟨c, hc⟩
            · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' ht0 hderiv_cont.continuousOn hmem
              exact ⟨c, hc⟩
          obtain ⟨c, hc⟩ := h0
          exact hzero c hc
        exact antitone_of_deriv_nonpos (fun t => (hu_deriv t).differentiableAt) fun t => by
          rw [(hu_deriv t).deriv]; exact hall_neg t
  refine coverEntropy_le_zero_of_unimodal hflow.compact (fun v hv i => ?_) (fun v hv k => by
    rw [flow_iterate hflow hlip hv k]; exact hflow.mem v hv k)
  obtain ⟨hu_eq, hmo⟩ := hu_mono v hv
  have hcoord : ∀ k : ℕ, ((Φ 1)^[k] v) i = v i +
      ((∑ j : Fin 3, d j * (Φ (k : ℝ) v j - v j)) / (∑ j : Fin 3, d j ^ 2)) * d i := by
    intro k
    conv_lhs => rw [flow_iterate hflow hlip hv k, hu_eq (k : ℝ)]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- A monotone or antitone sequence is unimodal with turning index `0`!
  refine ⟨0, ?_⟩
  rcases hmo with hinc | hdec
  · by_cases hdi : 0 ≤ d i
    · right
      refine ⟨fun a ha b hb _ => by
        simp only [Set.mem_Iic] at ha hb
        have : a = 0 := by omega
        have : b = 0 := by omega
        subst_vars; exact le_refl _, fun a _ b _ hab => ?_⟩
      dsimp only
      rw [hcoord a, hcoord b]
      have h1 := hinc (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab)
      have h2 := mul_le_mul_of_nonneg_right h1 hdi
      linarith
    · push Not at hdi
      left
      refine ⟨fun a ha b hb _ => by
        simp only [Set.mem_Iic] at ha hb
        have : a = 0 := by omega
        have : b = 0 := by omega
        subst_vars; exact le_refl _, fun a _ b _ hab => ?_⟩
      dsimp only
      rw [hcoord a, hcoord b]
      have h1 := hinc (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab)
      have h2 := mul_le_mul_of_nonpos_right h1 (le_of_lt hdi)
      linarith
  · by_cases hdi : 0 ≤ d i
    · left
      refine ⟨fun a ha b hb _ => by
        simp only [Set.mem_Iic] at ha hb
        have : a = 0 := by omega
        have : b = 0 := by omega
        subst_vars; exact le_refl _, fun a _ b _ hab => ?_⟩
      dsimp only
      rw [hcoord a, hcoord b]
      have h1 := hdec (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab)
      have h2 := mul_le_mul_of_nonneg_right h1 hdi
      linarith
    · push Not at hdi
      right
      refine ⟨fun a ha b hb _ => by
        simp only [Set.mem_Iic] at ha hb
        have : a = 0 := by omega
        have : b = 0 := by omega
        subst_vars; exact le_refl _, fun a _ b _ hab => ?_⟩
      dsimp only
      rw [hcoord a, hcoord b]
      have h1 := hdec (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab)
      have h2 := mul_le_mul_of_nonpos_right h1 (le_of_lt hdi)
      linarith

/-- Corollary: if `K` lies in `{v 2 = 0}` and a nonzero 2D linear functional `a * v 0 + b * v 1`
is constant along every trajectory, then `coverEntropy (Φ 1) K ≤ 0`. -/
private lemma coverEntropy_le_zero_of_2d_linear_conserved
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hcons : ∀ v ∈ K, ∀ t : ℝ, a * Φ t v 0 + b * Φ t v 1 = a * v 0 + b * v 1) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  let d : Fin 3 → ℝ := ![-b, a, 0]
  have hd : d ≠ 0 := by
    intro h0
    rcases hab with ha | hb
    · exact ha (by simpa [d] using congrFun h0 1)
    · exact hb (by have := congrFun h0 0; simp [d] at this; exact this)
  refine coverEntropy_le_zero_of_1d hflow hlip d hd fun v hv t => ?_
  have hzt : Φ t v 2 = 0 := hz _ (hflow.mem v hv t)
  have hzv : v 2 = 0 := hz v hv
  have hlin : a * (Φ t v 0 - v 0) + b * (Φ t v 1 - v 1) = 0 := by
    linarith [hcons v hv t]
  rcases hab with ha | hb
  · refine ⟨(Φ t v 1 - v 1) / a, ?_⟩
    ext i
    fin_cases i
    · change Φ t v 0 = v 0 + (Φ t v 1 - v 1) / a * (-b)
      field_simp [ha]; linarith
    · change Φ t v 1 = v 1 + (Φ t v 1 - v 1) / a * a
      field_simp [ha]; ring
    · change Φ t v 2 = v 2 + (Φ t v 1 - v 1) / a * 0
      simp [hzt, hzv]
  · refine ⟨-(Φ t v 0 - v 0) / b, ?_⟩
    ext i
    fin_cases i
    · change Φ t v 0 = v 0 + -(Φ t v 0 - v 0) / b * (-b)
      field_simp [hb]; ring
    · change Φ t v 1 = v 1 + -(Φ t v 0 - v 0) / b * a
      field_simp [hb]; linarith
    · change Φ t v 2 = v 2 + -(Φ t v 0 - v 0) / b * 0
      simp [hzt, hzv]

private lemma exists_neg_before_of_deriv_pos {F : ℝ → ℝ} {t0 ts F' : ℝ}
    (hlt : t0 < ts) (hF0 : F ts = 0) (hd : HasDerivAt F F' ts) (hpos : 0 < F') :
    ∃ t ∈ Ico t0 ts, F t < 0 := by
  have hslope := hd.tendsto_slope_zero_left
  have hev := hslope.eventually (lt_mem_nhds hpos)
  rw [Filter.eventually_iff_exists_mem] at hev
  obtain ⟨U, hUmem, hU⟩ := hev
  obtain ⟨l, hl_pos, hl_sub⟩ := Metric.mem_nhdsWithin_iff.mp hUmem
  let h_step := -(min (l / 2) ((ts - t0) / 2))
  have hh_neg : h_step < 0 := neg_lt_zero.mpr (lt_min (half_pos hl_pos) (half_pos (sub_pos.mpr hlt)))
  have hh_mem : h_step ∈ Metric.ball 0 l ∩ Iio 0 := by
    refine ⟨Metric.mem_ball.mpr ?_, hh_neg⟩
    rw [Real.dist_eq, sub_zero, abs_of_neg hh_neg, neg_neg]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hl_pos)
  have hpos_slope : 0 < h_step⁻¹ * (F (ts + h_step) - F ts) := by
    simpa [smul_eq_mul] using hU h_step (hl_sub hh_mem)
  rw [hF0, sub_zero] at hpos_slope
  have hFneg : F (ts + h_step) < 0 := by
    have hinv : h_step⁻¹ < 0 := inv_lt_zero.mpr hh_neg
    nlinarith
  refine ⟨ts + h_step, ⟨?_, by linarith⟩, hFneg⟩
  have : min (l / 2) ((ts - t0) / 2) ≤ (ts - t0) / 2 := min_le_right _ _
  simp only [h_step]; linarith

/-- Kamke positive invariance for a linear 2D cooperative system `u' = a u + b v, v' = c u + d v`
with `b ≥ 0, c ≥ 0` and bounded coefficients on `[t0, T]`. -/
private lemma kamke_pos_inv {u v a b c d : ℝ → ℝ} {t0 T M : ℝ} (_hM : 0 ≤ M) (_ht0T : t0 ≤ T)
    (hu : ∀ t ∈ Icc t0 T, HasDerivAt u (a t * u t + b t * v t) t)
    (hv : ∀ t ∈ Icc t0 T, HasDerivAt v (c t * u t + d t * v t) t)
    (hb : ∀ t ∈ Icc t0 T, 0 ≤ b t) (hc : ∀ t ∈ Icc t0 T, 0 ≤ c t)
    (hbd : ∀ t ∈ Icc t0 T, |a t| ≤ M ∧ |b t| ≤ M ∧ |c t| ≤ M ∧ |d t| ≤ M)
    (hu0 : 0 ≤ u t0) (hv0 : 0 ≤ v t0) :
    ∀ t ∈ Icc t0 T, 0 ≤ u t ∧ 0 ≤ v t := by
  -- For any `ε > 0`, show `P(t) = exp((M+1)(t-t0)) u(t) + ε exp((3M+2)(t-t0)) > 0`
  -- and `Q(t) = exp((M+1)(t-t0)) v(t) + ε exp((3M+2)(t-t0)) > 0` on `[t0, T]`.
  have hstrict : ∀ ε > 0, ∀ t ∈ Icc t0 T,
      0 < Real.exp ((M + 1) * (t - t0)) * u t + ε * Real.exp ((3 * M + 2) * (t - t0)) ∧
      0 < Real.exp ((M + 1) * (t - t0)) * v t + ε * Real.exp ((3 * M + 2) * (t - t0)) := by
    intro ε hε
    let P : ℝ → ℝ := fun t =>
      Real.exp ((M + 1) * (t - t0)) * u t + ε * Real.exp ((3 * M + 2) * (t - t0))
    let Q : ℝ → ℝ := fun t =>
      Real.exp ((M + 1) * (t - t0)) * v t + ε * Real.exp ((3 * M + 2) * (t - t0))
    have hPcont : ContinuousOn P (Icc t0 T) := by
      refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) fun t ht => (hu t ht).continuousAt.continuousWithinAt)
        (by fun_prop)
    have hQcont : ContinuousOn Q (Icc t0 T) := by
      refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) fun t ht => (hv t ht).continuousAt.continuousWithinAt)
        (by fun_prop)
    have hP0 : 0 < P t0 := by simp only [P, sub_self, mul_zero, Real.exp_zero, one_mul, mul_one]; linarith
    have hQ0 : 0 < Q t0 := by simp only [Q, sub_self, mul_zero, Real.exp_zero, one_mul, mul_one]; linarith
    by_contra hfail
    push Not at hfail
    let Sbad : Set ℝ := {t ∈ Icc t0 T | P t ≤ 0 ∨ Q t ≤ 0}
    have hSbad_nemp : Sbad.Nonempty := by
      obtain ⟨t, ht, hbad⟩ := hfail
      refine ⟨t, ht, ?_⟩
      by_cases hP : P t ≤ 0
      · exact Or.inl hP
      · exact Or.inr (hbad (not_le.mp hP))
    have hSbad_closed : IsClosed Sbad := by
      have h1 : IsClosed (Icc t0 T) := isClosed_Icc
      have hPcl : IsClosed {t ∈ Icc t0 T | P t ≤ 0} :=
        hPcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hQcl : IsClosed {t ∈ Icc t0 T | Q t ≤ 0} :=
        hQcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have heq : Sbad = {t ∈ Icc t0 T | P t ≤ 0} ∪ {t ∈ Icc t0 T | Q t ≤ 0} := by
        ext t; simp [Sbad]
      rw [heq]; exact hPcl.union hQcl
    have hSbad_bdd : BddBelow Sbad := ⟨t0, fun t ht => ht.1.1⟩
    set ts := sInf Sbad
    have hts_mem : ts ∈ Sbad := hSbad_closed.csInf_mem hSbad_nemp hSbad_bdd
    have hts_gt : t0 < ts := by
      rcases lt_or_eq_of_le hts_mem.1.1 with hlt | heq
      · exact hlt
      · rcases hts_mem.2 with hP | hQ
        · rw [← heq] at hP; linarith
        · rw [← heq] at hQ; linarith
    have hbefore : ∀ t ∈ Ico t0 ts, 0 < P t ∧ 0 < Q t := by
      intro t ht
      have hnot : t ∉ Sbad := fun hm => not_lt.mpr (csInf_le hSbad_bdd hm) ht.2
      have htIcc : t ∈ Icc t0 T := ⟨ht.1, le_of_lt (lt_of_lt_of_le ht.2 hts_mem.1.2)⟩
      by_contra hno
      push Not at hno
      have hbad : P t ≤ 0 ∨ Q t ≤ 0 := by
        by_cases hP : P t ≤ 0
        · exact Or.inl hP
        · exact Or.inr (hno (not_le.mp hP))
      exact hnot ⟨htIcc, hbad⟩
    -- By continuity from the left, `P ts ≥ 0` and `Q ts ≥ 0`!
    have hPts_ge : 0 ≤ P ts := by
      by_contra hneg; push Not at hneg
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hPcont ts hts_mem.1 (-P ts) (by linarith)
      let t1 := max t0 (ts - δ / 2)
      have ht1_Ico : t1 ∈ Ico t0 ts := ⟨le_max_left _ _, max_lt hts_gt (by linarith)⟩
      have ht1_Icc : t1 ∈ Icc t0 T := ⟨ht1_Ico.1, le_of_lt (lt_of_lt_of_le ht1_Ico.2 hts_mem.1.2)⟩
      have hdist : dist t1 ts < δ := by
        rw [Real.dist_eq, abs_lt]
        have : ts - δ / 2 ≤ t1 := le_max_right _ _
        have : t1 < ts := ht1_Ico.2
        constructor <;> linarith
      have h1 := hδ t1 ht1_Icc hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [(hbefore t1 ht1_Ico).1, h1.2]
    have hQts_ge : 0 ≤ Q ts := by
      by_contra hneg; push Not at hneg
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp hQcont ts hts_mem.1 (-Q ts) (by linarith)
      let t1 := max t0 (ts - δ / 2)
      have ht1_Ico : t1 ∈ Ico t0 ts := ⟨le_max_left _ _, max_lt hts_gt (by linarith)⟩
      have ht1_Icc : t1 ∈ Icc t0 T := ⟨ht1_Ico.1, le_of_lt (lt_of_lt_of_le ht1_Ico.2 hts_mem.1.2)⟩
      have hdist : dist t1 ts < δ := by
        rw [Real.dist_eq, abs_lt]
        have : ts - δ / 2 ≤ t1 := le_max_right _ _
        have : t1 < ts := ht1_Ico.2
        constructor <;> linarith
      have h1 := hδ t1 ht1_Icc hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [(hbefore t1 ht1_Ico).2, h1.2]
    have hPderiv : HasDerivAt P
        (Real.exp ((M + 1) * (ts - t0)) * ((M + 1 + a ts) * u ts + b ts * v ts) +
         ε * (3 * M + 2) * Real.exp ((3 * M + 2) * (ts - t0))) ts := by
      have he1 : HasDerivAt (fun t => Real.exp ((M + 1) * (t - t0)))
          ((M + 1) * Real.exp ((M + 1) * (ts - t0))) ts := by
        have h := (((hasDerivAt_id ts).sub_const t0).const_mul (M + 1)).exp
        simpa [mul_comm] using h
      have he2 : HasDerivAt (fun t => ε * Real.exp ((3 * M + 2) * (t - t0)))
          (ε * (3 * M + 2) * Real.exp ((3 * M + 2) * (ts - t0))) ts := by
        have h := ((((hasDerivAt_id ts).sub_const t0).const_mul (3 * M + 2)).exp).const_mul ε
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      have hm := he1.fun_mul (hu ts hts_mem.1)
      have ha' := hm.fun_add he2
      have hcalc : (M + 1) * Real.exp ((M + 1) * (ts - t0)) * u ts +
          Real.exp ((M + 1) * (ts - t0)) * (a ts * u ts + b ts * v ts) +
          ε * (3 * M + 2) * Real.exp ((3 * M + 2) * (ts - t0)) =
          Real.exp ((M + 1) * (ts - t0)) * ((M + 1 + a ts) * u ts + b ts * v ts) +
          ε * (3 * M + 2) * Real.exp ((3 * M + 2) * (ts - t0)) := by ring
      rwa [hcalc] at ha'
    have hQderiv : HasDerivAt Q
        (Real.exp ((M + 1) * (ts - t0)) * ((M + 1 + d ts) * v ts + c ts * u ts) +
         ε * (3 * M + 2) * Real.exp ((3 * M + 2) * (ts - t0))) ts := by
      have he1 : HasDerivAt (fun t => Real.exp ((M + 1) * (t - t0)))
          ((M + 1) * Real.exp ((M + 1) * (ts - t0))) ts := by
        have h := (((hasDerivAt_id ts).sub_const t0).const_mul (M + 1)).exp
        simpa [mul_comm] using h
      have he2 : HasDerivAt (fun t => ε * Real.exp ((3 * M + 2) * (t - t0)))
          (ε * (3 * M + 2) * Real.exp ((3 * M + 2) * (ts - t0))) ts := by
        have h := ((((hasDerivAt_id ts).sub_const t0).const_mul (3 * M + 2)).exp).const_mul ε
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      have hm := he1.fun_mul (hv ts hts_mem.1)
      have ha' := hm.fun_add he2
      have hcalc : (M + 1) * Real.exp ((M + 1) * (ts - t0)) * v ts +
          Real.exp ((M + 1) * (ts - t0)) * (c ts * u ts + d ts * v ts) +
          ε * (3 * M + 2) * Real.exp ((3 * M + 2) * (ts - t0)) =
          Real.exp ((M + 1) * (ts - t0)) * ((M + 1 + d ts) * v ts + c ts * u ts) +
          ε * (3 * M + 2) * Real.exp ((3 * M + 2) * (ts - t0)) := by ring
      rwa [hcalc] at ha'
    have habd := hbd ts hts_mem.1
    set E1 := Real.exp ((M + 1) * (ts - t0))
    set E2 := Real.exp ((3 * M + 2) * (ts - t0))
    have hE1 : 0 < E1 := Real.exp_pos _
    have hE2 : 0 < E2 := Real.exp_pos _
    rcases hts_mem.2 with hPts_le | hQts_le
    · have hPts0 : P ts = 0 := le_antisymm hPts_le hPts_ge
      have hEu : E1 * u ts = -(ε * E2) := by simp only [P] at hPts0; linarith
      have hEv : -(ε * E2) ≤ E1 * v ts := by simp only [Q] at hQts_ge; linarith
      have hMa : M + 1 + a ts ≤ 2 * M + 1 := by linarith [(abs_le.mp habd.1).2]
      have hMb : 0 ≤ b ts ∧ b ts ≤ M := ⟨hb ts hts_mem.1, (abs_le.mp habd.2.1).2⟩
      have hP'_pos : 0 < E1 * ((M + 1 + a ts) * u ts + b ts * v ts) + ε * (3 * M + 2) * E2 := by
        have hterm1 : -(2 * M + 1) * (ε * E2) ≤ (M + 1 + a ts) * (E1 * u ts) := by
          rw [hEu]; nlinarith [mul_pos hε hE2]
        have hterm2 : -M * (ε * E2) ≤ b ts * (E1 * v ts) := by
          have : b ts * (-(ε * E2)) ≤ b ts * (E1 * v ts) :=
            mul_le_mul_of_nonneg_left hEv hMb.1
          nlinarith [mul_pos hε hE2]
        have hsum_eq : E1 * ((M + 1 + a ts) * u ts + b ts * v ts) + ε * (3 * M + 2) * E2 =
            (M + 1 + a ts) * (E1 * u ts) + b ts * (E1 * v ts) + (3 * M + 2) * (ε * E2) := by ring
        rw [hsum_eq]
        nlinarith [mul_pos hε hE2]
      obtain ⟨t, ht, hPt_neg⟩ := exists_neg_before_of_deriv_pos hts_gt hPts0 hPderiv hP'_pos
      linarith [(hbefore t ht).1]
    · have hQts0 : Q ts = 0 := le_antisymm hQts_le hQts_ge
      have hEv : E1 * v ts = -(ε * E2) := by simp only [Q] at hQts0; linarith
      have hEu : -(ε * E2) ≤ E1 * u ts := by simp only [P] at hPts_ge; linarith
      have hMd : M + 1 + d ts ≤ 2 * M + 1 := by linarith [(abs_le.mp habd.2.2.2).2]
      have hMc : 0 ≤ c ts ∧ c ts ≤ M := ⟨hc ts hts_mem.1, (abs_le.mp habd.2.2.1).2⟩
      have hQ'_pos : 0 < E1 * ((M + 1 + d ts) * v ts + c ts * u ts) + ε * (3 * M + 2) * E2 := by
        have hterm1 : -(2 * M + 1) * (ε * E2) ≤ (M + 1 + d ts) * (E1 * v ts) := by
          rw [hEv]; nlinarith [mul_pos hε hE2]
        have hterm2 : -M * (ε * E2) ≤ c ts * (E1 * u ts) := by
          have : c ts * (-(ε * E2)) ≤ c ts * (E1 * u ts) :=
            mul_le_mul_of_nonneg_left hEu hMc.1
          nlinarith [mul_pos hε hE2]
        have hsum_eq : E1 * ((M + 1 + d ts) * v ts + c ts * u ts) + ε * (3 * M + 2) * E2 =
            (M + 1 + d ts) * (E1 * v ts) + c ts * (E1 * u ts) + (3 * M + 2) * (ε * E2) := by ring
        rw [hsum_eq]
        nlinarith [mul_pos hε hE2]
      obtain ⟨t, ht, hQt_neg⟩ := exists_neg_before_of_deriv_pos hts_gt hQts0 hQderiv hQ'_pos
      linarith [(hbefore t ht).2]
  -- Let `ε → 0⁺` to conclude `u t ≥ 0 ∧ v t ≥ 0`!
  intro t ht
  constructor
  · by_contra hneg; push Not at hneg
    have hnu : 0 < -u t := neg_pos.mpr hneg
    set ε := (-u t) * Real.exp ((M + 1) * (t - t0)) / (2 * Real.exp ((3 * M + 2) * (t - t0)))
    have hε : 0 < ε := by positivity
    have h1 := (hstrict ε hε t ht).1
    have hsimp : ε * Real.exp ((3 * M + 2) * (t - t0)) = (-u t) * Real.exp ((M + 1) * (t - t0)) / 2 := by
      simp only [ε]; field_simp
    rw [hsimp] at h1
    nlinarith [Real.exp_pos ((M + 1) * (t - t0))]
  · by_contra hneg; push Not at hneg
    have hnv : 0 < -v t := neg_pos.mpr hneg
    set ε := (-v t) * Real.exp ((M + 1) * (t - t0)) / (2 * Real.exp ((3 * M + 2) * (t - t0)))
    have hε : 0 < ε := by positivity
    have h1 := (hstrict ε hε t ht).2
    have hsimp : ε * Real.exp ((3 * M + 2) * (t - t0)) = (-v t) * Real.exp ((M + 1) * (t - t0)) / 2 := by
      simp only [ε]; field_simp
    rw [hsimp] at h1
    nlinarith [Real.exp_pos ((M + 1) * (t - t0))]

/-- A 2D cooperative or competitive mass-action system on `K ⊆ {v 2 = 0}` has unimodal
trajectories in every coordinate, hence zero topological entropy! -/
private lemma coverEntropy_le_zero_of_monotone_2d
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (fx fy gx gy : (Fin 3 → ℝ) → ℝ)
    (hV_deriv : ∀ v ∈ K, ∀ t : ℝ,
      HasDerivAt (fun τ => V (Φ τ v) 0) (fx (Φ t v) * V (Φ t v) 0 + fy (Φ t v) * V (Φ t v) 1) t ∧
      HasDerivAt (fun τ => V (Φ τ v) 1) (gx (Φ t v) * V (Φ t v) 0 + gy (Φ t v) * V (Φ t v) 1) t)
    (hJ_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ K, |fx w| ≤ M ∧ |fy w| ≤ M ∧ |gx w| ≤ M ∧ |gy w| ≤ M)
    (hmono_sign : (∀ w ∈ K, 0 ≤ fy w ∧ 0 ≤ gx w) ∨ (∀ w ∈ K, fy w ≤ 0 ∧ gx w ≤ 0)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  obtain ⟨M, hM0, hM⟩ := hJ_bd
  -- Choose sign `s ∈ {1, -1}` so `s * fy ≥ 0` and `s * gx ≥ 0` on `K`.
  obtain ⟨s, hs_sq, hs_fy, hs_gx⟩ :
      ∃ s : ℝ, s * s = 1 ∧ (∀ w ∈ K, 0 ≤ s * fy w) ∧ (∀ w ∈ K, 0 ≤ s * gx w) := by
    rcases hmono_sign with hcoop | hcomp
    · exact ⟨1, by norm_num, fun w hw => by simpa using (hcoop w hw).1,
        fun w hw => by simpa using (hcoop w hw).2⟩
    · exact ⟨-1, by norm_num, fun w hw => by linarith [(hcomp w hw).1],
        fun w hw => by linarith [(hcomp w hw).2]⟩
  have hs_cases : s = 1 ∨ s = -1 := eq_or_eq_neg_of_sq_eq_sq s 1 (by nlinarith)
  have hs_abs : |s| = 1 := by rcases hs_cases with rfl | rfl <;> norm_num
  -- For any `v ∈ K`, let `u(t) = x'(t) = V (Φ t v) 0` and `w(t) = s * y'(t) = s * V (Φ t v) 1`.
  -- By Kamke, both `{u ≥ 0, w ≥ 0}` and `{u ≤ 0, w ≤ 0}` are positively invariant!
  have hQ1 : ∀ v ∈ K, ∀ t0 t : ℝ, t0 ≤ t →
      0 ≤ V (Φ t0 v) 0 → 0 ≤ s * V (Φ t0 v) 1 →
      0 ≤ V (Φ t v) 0 ∧ 0 ≤ s * V (Φ t v) 1 := by
    intro v hv t0 t ht0t hu0 hw0
    exact kamke_pos_inv hM0 ht0t
      (u := fun τ => V (Φ τ v) 0) (v := fun τ => s * V (Φ τ v) 1)
      (a := fun τ => fx (Φ τ v)) (b := fun τ => s * fy (Φ τ v))
      (c := fun τ => s * gx (Φ τ v)) (d := fun τ => gy (Φ τ v))
      (fun τ _ => by
        convert (hV_deriv v hv τ).1 using 1
        have : s * fy (Φ τ v) * (s * V (Φ τ v) 1) = (s * s) * fy (Φ τ v) * V (Φ τ v) 1 := by ring
        rw [this, hs_sq, one_mul])
      (fun τ _ => by
        have h1 := (hV_deriv v hv τ).2.const_mul s
        have h2 : s * (gx (Φ τ v) * V (Φ τ v) 0 + gy (Φ τ v) * V (Φ τ v) 1) =
            s * gx (Φ τ v) * V (Φ τ v) 0 + gy (Φ τ v) * (s * V (Φ τ v) 1) := by ring
        rwa [h2] at h1)
      (fun τ _ => hs_fy _ (hflow.mem v hv τ))
      (fun τ _ => hs_gx _ (hflow.mem v hv τ))
      (fun τ _ => by
        have hb := hM _ (hflow.mem v hv τ)
        refine ⟨hb.1, ?_, ?_, hb.2.2.2⟩
        · rw [abs_mul, hs_abs, one_mul]; exact hb.2.1
        · rw [abs_mul, hs_abs, one_mul]; exact hb.2.2.1)
      hu0 hw0 t ⟨ht0t, le_refl t⟩
  have hQ3 : ∀ v ∈ K, ∀ t0 t : ℝ, t0 ≤ t →
      V (Φ t0 v) 0 ≤ 0 → s * V (Φ t0 v) 1 ≤ 0 →
      V (Φ t v) 0 ≤ 0 ∧ s * V (Φ t v) 1 ≤ 0 := by
    intro v hv t0 t ht0t hu0 hw0
    have h := kamke_pos_inv hM0 ht0t
      (u := fun τ => -V (Φ τ v) 0) (v := fun τ => -(s * V (Φ τ v) 1))
      (a := fun τ => fx (Φ τ v)) (b := fun τ => s * fy (Φ τ v))
      (c := fun τ => s * gx (Φ τ v)) (d := fun τ => gy (Φ τ v))
      (fun τ _ => by
        have h1 := (hV_deriv v hv τ).1.fun_neg
        have h2 : -(fx (Φ τ v) * V (Φ τ v) 0 + fy (Φ τ v) * V (Φ τ v) 1) =
            fx (Φ τ v) * -V (Φ τ v) 0 + s * fy (Φ τ v) * -(s * V (Φ τ v) 1) := by
          have : s * fy (Φ τ v) * -(s * V (Φ τ v) 1) = -(s * s) * fy (Φ τ v) * V (Φ τ v) 1 := by ring
          rw [this, hs_sq]; ring
        rwa [h2] at h1)
      (fun τ _ => by
        have h1 := ((hV_deriv v hv τ).2.const_mul s).fun_neg
        have h2 : -(s * (gx (Φ τ v) * V (Φ τ v) 0 + gy (Φ τ v) * V (Φ τ v) 1)) =
            s * gx (Φ τ v) * -V (Φ τ v) 0 + gy (Φ τ v) * -(s * V (Φ τ v) 1) := by ring
        rwa [h2] at h1)
      (fun τ _ => hs_fy _ (hflow.mem v hv τ))
      (fun τ _ => hs_gx _ (hflow.mem v hv τ))
      (fun τ _ => by
        have hb := hM _ (hflow.mem v hv τ)
        refine ⟨hb.1, ?_, ?_, hb.2.2.2⟩
        · rw [abs_mul, hs_abs, one_mul]; exact hb.2.1
        · rw [abs_mul, hs_abs, one_mul]; exact hb.2.2.1)
      (by linarith) (by linarith) t ⟨ht0t, le_refl t⟩
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- Helper: if a continuous `f : ℝ → ℝ` satisfies: whenever `f t0 = 0`, either `∀ t ≥ t0, f t ≥ 0`
  -- or `∀ t ≥ t0, f t ≤ 0`, then any antiderivative `F` of `f` has `k ↦ F k` unimodal on `ℕ`!
  have huni_of_trap : ∀ (F f : ℝ → ℝ), (∀ t, HasDerivAt F (f t) t) → Continuous f →
      (∀ t0 : ℝ, f t0 = 0 → (∀ t ≥ t0, 0 ≤ f t) ∨ (∀ t ≥ t0, f t ≤ 0)) →
      IsUnimodalSeq (fun k : ℕ => F (k : ℝ)) := by
    intro F f hF hf htrap
    -- Consider `Z = {t ≥ 0 | f t = 0}`.
    by_cases hsign : (∀ t ≥ 0, 0 ≤ f t) ∨ (∀ t ≥ 0, f t ≤ 0)
    · refine ⟨0, ?_⟩
      rcases hsign with hpos | hneg
      · right
        refine ⟨fun a ha b hb _ => by
          simp only [Set.mem_Iic] at ha hb
          have : a = 0 := by omega
          have : b = 0 := by omega
          subst_vars; exact le_refl _, fun a _ b _ hab => ?_⟩
        exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hF t).continuousAt.continuousWithinAt)
          (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hF t).deriv]; exact hpos t (le_of_lt (by simpa using ht)))
          (Set.mem_Ici.mpr (Nat.cast_nonneg a)) (Set.mem_Ici.mpr (Nat.cast_nonneg b)) (by exact_mod_cast hab)
      · left
        refine ⟨fun a ha b hb _ => by
          simp only [Set.mem_Iic] at ha hb
          have : a = 0 := by omega
          have : b = 0 := by omega
          subst_vars; exact le_refl _, fun a _ b _ hab => ?_⟩
        exact antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun t _ => (hF t).continuousAt.continuousWithinAt)
          (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hF t).deriv]; exact hneg t (le_of_lt (by simpa using ht)))
          (Set.mem_Ici.mpr (Nat.cast_nonneg a)) (Set.mem_Ici.mpr (Nat.cast_nonneg b)) (by exact_mod_cast hab)
    · push Not at hsign
      obtain ⟨⟨t_neg, ht_neg0, hf_neg⟩, ⟨t_pos, ht_pos0, hf_pos⟩⟩ := hsign
      -- There exists a zero `z ≥ 0` between `t_neg` and `t_pos`!
      let Z : Set ℝ := {t | 0 ≤ t ∧ f t = 0}
      have hZ_nemp : Z.Nonempty := by
        rcases le_total t_neg t_pos with hle | hle
        · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hle hf.continuousOn ⟨le_of_lt hf_neg, le_of_lt hf_pos⟩
          exact ⟨z, le_trans ht_neg0 hz.1, hfz⟩
        · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hle hf.continuousOn ⟨le_of_lt hf_neg, le_of_lt hf_pos⟩
          exact ⟨z, le_trans ht_pos0 hz.1, hfz⟩
      have hZ_closed : IsClosed Z :=
        isClosed_Ici.inter (isClosed_singleton.preimage hf)
      have hZ_bdd : BddBelow Z := ⟨0, fun t ht => ht.1⟩
      set z0 := sInf Z
      have hz0_mem : z0 ∈ Z := hZ_closed.csInf_mem hZ_nemp hZ_bdd
      -- On `[0, z0)`, `f` has NO zeros, so `f` has constant sign!
      -- On `[z0, ∞)`, by `htrap z0 hz0_mem.2`, `f` has constant sign!
      have hbefore : (∀ t ∈ Icc 0 z0, 0 ≤ f t) ∨ (∀ t ∈ Icc 0 z0, f t ≤ 0) := by
        by_cases hz00 : z0 = 0
        · left; intro t ht; have : t = 0 := le_antisymm (hz00 ▸ ht.2) ht.1
          rw [this]; rw [hz00] at hz0_mem; rw [hz0_mem.2]
        · have hz0_pos : 0 < z0 := lt_of_le_of_ne hz0_mem.1 (Ne.symm hz00)
          have hnz : ∀ t ∈ Ico 0 z0, f t ≠ 0 := fun t ht h0 =>
            not_lt.mpr (csInf_le hZ_bdd ⟨ht.1, h0⟩) ht.2
          by_cases h0pos : 0 < f 0
          · left
            intro t ht
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · rw [hz0_mem.2]
            · by_contra hneg; push Not at hneg
              obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 hf.continuousOn ⟨le_of_lt hneg, le_of_lt h0pos⟩
              exact hnz c ⟨hc.1, lt_of_le_of_lt hc.2 hlt⟩ hfc
          · right
            have h0neg : f 0 < 0 := lt_of_le_of_ne (not_lt.mp h0pos) (hnz 0 ⟨le_refl 0, hz0_pos⟩)
            intro t ht
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · rw [hz0_mem.2]
            · by_contra hpos; push Not at hpos
              obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 hf.continuousOn ⟨le_of_lt h0neg, le_of_lt hpos⟩
              exact hnz c ⟨hc.1, lt_of_le_of_lt hc.2 hlt⟩ hfc
      have hafter := htrap z0 hz0_mem.2
      -- Turn `z0` into an integer turning point `m` (either `⌊z0⌋₊` or `⌊z0⌋₊ + 1`)!
      let m0 : ℕ := Nat.floor z0
      have hm0_le : (m0 : ℝ) ≤ z0 := Nat.floor_le hz0_mem.1
      have hm0_lt : z0 < (m0 : ℝ) + 1 := Nat.lt_floor_add_one z0
      have hmono_on : ∀ (lo hi : ℝ), lo ≤ hi → (∀ t ∈ Icc lo hi, 0 ≤ f t) →
          MonotoneOn F (Icc lo hi) := fun lo hi _ hnn =>
        monotoneOn_of_deriv_nonneg (convex_Icc lo hi)
          (fun t _ => (hF t).continuousAt.continuousWithinAt)
          (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hF t).deriv]; exact hnn t (interior_subset ht))
      have hanti_on : ∀ (lo hi : ℝ), lo ≤ hi → (∀ t ∈ Icc lo hi, f t ≤ 0) →
          AntitoneOn F (Icc lo hi) := fun lo hi _ hnp =>
        antitoneOn_of_deriv_nonpos (convex_Icc lo hi)
          (fun t _ => (hF t).continuousAt.continuousWithinAt)
          (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hF t).deriv]; exact hnp t (interior_subset ht))
      have hmono_ici : (∀ t ≥ z0, 0 ≤ f t) → MonotoneOn F (Ici z0) := fun hnn =>
        monotoneOn_of_deriv_nonneg (convex_Ici z0)
          (fun t _ => (hF t).continuousAt.continuousWithinAt)
          (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hF t).deriv]; exact hnn t (le_of_lt (by simpa using ht)))
      have hanti_ici : (∀ t ≥ z0, f t ≤ 0) → AntitoneOn F (Ici z0) := fun hnp =>
        antitoneOn_of_deriv_nonpos (convex_Ici z0)
          (fun t _ => (hF t).continuousAt.continuousWithinAt)
          (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hF t).deriv]; exact hnp t (le_of_lt (by simpa using ht)))
      rcases hbefore with hb_pos | hb_neg
      · rcases hafter with ha_pos | ha_neg
        · -- Nondecreasing everywhere on `[0, ∞)`!
          refine ⟨0, Or.inr ⟨fun a ha b hb _ => by
            simp only [Set.mem_Iic] at ha hb
            have : a = 0 := by omega
            have : b = 0 := by omega
            subst_vars; exact le_refl _, fun a _ b _ hab => ?_⟩⟩
          exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun t _ => (hF t).continuousAt.continuousWithinAt)
            (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hF t).deriv]
              have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
              rcases le_total t z0 with htz | hzt
              · exact hb_pos t ⟨ht0, htz⟩
              · exact ha_pos t hzt)
            (Set.mem_Ici.mpr (Nat.cast_nonneg a)) (Set.mem_Ici.mpr (Nat.cast_nonneg b)) (by exact_mod_cast hab)
        · -- Up on `[0, z0]`, down on `[z0, ∞)`: compare `F m0` vs `F (m0 + 1)`!
          by_cases hcmp : F (m0 : ℝ) ≤ F ((m0 + 1 : ℕ) : ℝ)
          · refine ⟨m0 + 1, Or.inl ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩⟩
            · simp only [Set.mem_Iic] at ha hb
              rcases eq_or_lt_of_le hb with rfl | hblt
              · rcases eq_or_lt_of_le hab with rfl | halt
                · exact le_refl _
                · have ha_le : a ≤ m0 := by omega
                  exact (hmono_on 0 z0 hz0_mem.1 hb_pos ⟨Nat.cast_nonneg a, (Nat.cast_le.mpr ha_le).trans hm0_le⟩
                    ⟨Nat.cast_nonneg m0, hm0_le⟩ (Nat.cast_le.mpr ha_le)).trans hcmp
              · have hb_le : b ≤ m0 := by omega
                have ha_le : a ≤ m0 := le_trans hab hb_le
                exact hmono_on 0 z0 hz0_mem.1 hb_pos ⟨Nat.cast_nonneg a, (Nat.cast_le.mpr ha_le).trans hm0_le⟩
                  ⟨Nat.cast_nonneg b, (Nat.cast_le.mpr hb_le).trans hm0_le⟩ (Nat.cast_le.mpr hab)
            · simp only [Set.mem_Ici] at ha hb
              have ha_ge : z0 ≤ (a : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast ha))
              have hb_ge : z0 ≤ (b : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast hb))
              exact hanti_ici ha_neg ha_ge hb_ge (Nat.cast_le.mpr hab)
          · push Not at hcmp
            refine ⟨m0, Or.inl ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩⟩
            · simp only [Set.mem_Iic] at ha hb
              exact hmono_on 0 z0 hz0_mem.1 hb_pos ⟨Nat.cast_nonneg a, (Nat.cast_le.mpr ha).trans hm0_le⟩
                ⟨Nat.cast_nonneg b, (Nat.cast_le.mpr hb).trans hm0_le⟩ (Nat.cast_le.mpr hab)
            · simp only [Set.mem_Ici] at ha hb
              rcases eq_or_lt_of_le ha with rfl | halt
              · rcases eq_or_lt_of_le hab with rfl | hblt
                · exact le_refl _
                · have hb1 : m0 + 1 ≤ b := by omega
                  have hb_ge : z0 ≤ (b : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast hb1))
                  have hm1_ge : z0 ≤ ((m0 + 1 : ℕ) : ℝ) := le_of_lt (by push_cast; exact hm0_lt)
                  exact (hanti_ici ha_neg hm1_ge hb_ge (Nat.cast_le.mpr hb1)).trans (le_of_lt hcmp)
              · have ha1 : m0 + 1 ≤ a := by omega
                have hb1 : m0 + 1 ≤ b := le_trans ha1 hab
                have ha_ge : z0 ≤ (a : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast ha1))
                have hb_ge : z0 ≤ (b : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast hb1))
                exact hanti_ici ha_neg ha_ge hb_ge (Nat.cast_le.mpr hab)
      · rcases hafter with ha_pos | ha_neg
        · -- Down on `[0, z0]`, up on `[z0, ∞)`: compare `F m0` vs `F (m0 + 1)`!
          by_cases hcmp : F ((m0 + 1 : ℕ) : ℝ) ≤ F (m0 : ℝ)
          · refine ⟨m0 + 1, Or.inr ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩⟩
            · simp only [Set.mem_Iic] at ha hb
              rcases eq_or_lt_of_le hb with rfl | hblt
              · rcases eq_or_lt_of_le hab with rfl | halt
                · exact le_refl _
                · have ha_le : a ≤ m0 := by omega
                  exact hcmp.trans (hanti_on 0 z0 hz0_mem.1 hb_neg
                    ⟨Nat.cast_nonneg a, (Nat.cast_le.mpr ha_le).trans hm0_le⟩
                    ⟨Nat.cast_nonneg m0, hm0_le⟩ (Nat.cast_le.mpr ha_le))
              · have hb_le : b ≤ m0 := by omega
                have ha_le : a ≤ m0 := le_trans hab hb_le
                exact hanti_on 0 z0 hz0_mem.1 hb_neg
                  ⟨Nat.cast_nonneg a, (Nat.cast_le.mpr ha_le).trans hm0_le⟩
                  ⟨Nat.cast_nonneg b, (Nat.cast_le.mpr hb_le).trans hm0_le⟩ (Nat.cast_le.mpr hab)
            · simp only [Set.mem_Ici] at ha hb
              have ha_ge : z0 ≤ (a : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast ha))
              have hb_ge : z0 ≤ (b : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast hb))
              exact hmono_ici ha_pos ha_ge hb_ge (Nat.cast_le.mpr hab)
          · push Not at hcmp
            refine ⟨m0, Or.inr ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩⟩
            · simp only [Set.mem_Iic] at ha hb
              exact hanti_on 0 z0 hz0_mem.1 hb_neg
                ⟨Nat.cast_nonneg a, (Nat.cast_le.mpr ha).trans hm0_le⟩
                ⟨Nat.cast_nonneg b, (Nat.cast_le.mpr hb).trans hm0_le⟩ (Nat.cast_le.mpr hab)
            · simp only [Set.mem_Ici] at ha hb
              rcases eq_or_lt_of_le ha with rfl | halt
              · rcases eq_or_lt_of_le hab with rfl | hblt
                · exact le_refl _
                · have hb1 : m0 + 1 ≤ b := by omega
                  have hb_ge : z0 ≤ (b : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast hb1))
                  have hm1_ge : z0 ≤ ((m0 + 1 : ℕ) : ℝ) := le_of_lt (by push_cast; exact hm0_lt)
                  exact (le_of_lt hcmp).trans (hmono_ici ha_pos hm1_ge hb_ge (Nat.cast_le.mpr hb1))
              · have ha1 : m0 + 1 ≤ a := by omega
                have hb1 : m0 + 1 ≤ b := le_trans ha1 hab
                have ha_ge : z0 ≤ (a : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast ha1))
                have hb_ge : z0 ≤ (b : ℝ) := le_of_lt (lt_of_lt_of_le hm0_lt (by exact_mod_cast hb1))
                exact hmono_ici ha_pos ha_ge hb_ge (Nat.cast_le.mpr hab)
        · -- Nonincreasing everywhere on `[0, ∞)`!
          refine ⟨0, Or.inl ⟨fun a ha b hb _ => by
            simp only [Set.mem_Iic] at ha hb
            have : a = 0 := by omega
            have : b = 0 := by omega
            subst_vars; exact le_refl _, fun a _ b _ hab => ?_⟩⟩
          exact antitoneOn_of_deriv_nonpos (convex_Ici 0)
            (fun t _ => (hF t).continuousAt.continuousWithinAt)
            (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hF t).deriv]
              have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
              rcases le_total t z0 with htz | hzt
              · exact hb_neg t ⟨ht0, htz⟩
              · exact ha_neg t hzt)
            (Set.mem_Ici.mpr (Nat.cast_nonneg a)) (Set.mem_Ici.mpr (Nat.cast_nonneg b)) (by exact_mod_cast hab)
  refine coverEntropy_le_zero_of_unimodal hflow.compact (fun v hv i => ?_) (fun v hv k => by
    rw [flow_iterate hflow hlip hv k]; exact hflow.mem v hv k)
  have hiter : ∀ k : ℕ, ((Φ 1)^[k] v) i = Φ (k : ℝ) v i := fun k => by
    rw [flow_iterate hflow hlip hv k]
  simp_rw [hiter]
  fin_cases i
  · refine huni_of_trap (fun t => Φ t v 0) (fun t => V (Φ t v) 0)
      (fun t => (hasDerivAt_pi.mp (hflow.deriv v hv t)) 0)
      (continuous_iff_continuousAt.mpr fun t => (hV_deriv v hv t).1.continuousAt)
      fun t0 ht0 => ?_
    rcases le_total 0 (s * V (Φ t0 v) 1) with hw | hw
    · exact Or.inl fun t ht => (hQ1 v hv t0 t ht (by linarith) hw).1
    · exact Or.inr fun t ht => (hQ3 v hv t0 t ht (by linarith) hw).1
  · -- For coordinate `1`, apply `huni_of_trap` to `y(t)` (with `s * y'(t) = 0 ↔ y'(t) = 0`).
    refine huni_of_trap (fun t => Φ t v 1) (fun t => V (Φ t v) 1)
      (fun t => (hasDerivAt_pi.mp (hflow.deriv v hv t)) 1)
      (continuous_iff_continuousAt.mpr fun t => (hV_deriv v hv t).2.continuousAt)
      fun t0 ht0 => ?_
    have hsw0 : s * V (Φ t0 v) 1 = 0 := by rw [ht0, mul_zero]
    rcases le_total 0 (V (Φ t0 v) 0) with hu | hu
    · rcases hs_cases with rfl | rfl
      · exact Or.inl fun t ht => by simpa using (hQ1 v hv t0 t ht hu (by linarith)).2
      · exact Or.inr fun t ht => by linarith [(hQ1 v hv t0 t ht hu (by linarith)).2]
    · rcases hs_cases with rfl | rfl
      · exact Or.inr fun t ht => by simpa using (hQ3 v hv t0 t ht hu (by linarith)).2
      · exact Or.inl fun t ht => by linarith [(hQ3 v hv t0 t ht hu (by linarith)).2]
  · -- Coordinate `2` is identically `0` on `K`!
    refine ⟨0, Or.inl ⟨fun a _ b _ _ => by simp [hz _ (hflow.mem v hv _)],
      fun a _ b _ _ => by simp [hz _ (hflow.mem v hv _)]⟩⟩

/-- 1D-factored 2D system (`x' = y^a * P(x)` where `P` is a nonzero quadratic polynomial)
has zero topological entropy on any compact invariant `K ⊆ {v 2 = 0}`. -/
private lemma coverEntropy_le_zero_of_factored_1d
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (a : ℕ) (c0 c1 c2 : ℝ) (_hPne : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0)
    (hVx : ∀ w ∈ K, V w 0 = w 1 ^ a * (c0 + c1 * w 0 + c2 * w 0 ^ 2)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  let P : ℝ → ℝ := fun x => c0 + c1 * x + c2 * x ^ 2
  -- Key Grönwall lemma: if `P (v 0) = 0`, then `Φ t v 0 = v 0` for all `t`!
  obtain ⟨M, hM0, hM⟩ := norm_le_of_compact hflow.compact
  have hroot_inv : ∀ v ∈ K, ∀ t0 : ℝ, P (Φ t0 v 0) = 0 → ∀ t : ℝ, Φ t v 0 = Φ t0 v 0 := by
    intro v hv t0 hPt0 t
    set r := Φ t0 v 0
    let C : ℝ := (max M 1) ^ a * (|c1| + |c2| * (2 * max M 1))
    have hC0 : 0 ≤ C := by positivity
    have hbd : ∀ τ : ℝ, |V (Φ τ v) 0| ≤ C * |Φ τ v 0 - r| := by
      intro τ
      have hmem := hflow.mem v hv τ
      rw [hVx _ hmem]
      have hPsub : c0 + c1 * Φ τ v 0 + c2 * Φ τ v 0 ^ 2 =
          (c1 + c2 * (Φ τ v 0 + r)) * (Φ τ v 0 - r) := by
        have : c0 + c1 * r + c2 * r ^ 2 = 0 := hPt0
        linarith [show (c1 + c2 * (Φ τ v 0 + r)) * (Φ τ v 0 - r) =
          (c0 + c1 * Φ τ v 0 + c2 * Φ τ v 0 ^ 2) - (c0 + c1 * r + c2 * r ^ 2) by ring]
      rw [hPsub, abs_mul, abs_mul, abs_pow]
      have hy : |Φ τ v 1| ^ a ≤ (max M 1) ^ a :=
        pow_le_pow_left₀ (abs_nonneg _) ((hM _ hmem 1).trans (le_max_left _ _)) a
      have hx : |Φ τ v 0| ≤ max M 1 := (hM _ hmem 0).trans (le_max_left _ _)
      have hr : |r| ≤ max M 1 := (hM _ (hflow.mem v hv t0) 0).trans (le_max_left _ _)
      have hlin : |c1 + c2 * (Φ τ v 0 + r)| ≤ |c1| + |c2| * (2 * max M 1) := by
        calc |c1 + c2 * (Φ τ v 0 + r)|
            ≤ |c1| + |c2 * (Φ τ v 0 + r)| := abs_add_le _ _
          _ = |c1| + |c2| * |Φ τ v 0 + r| := by rw [abs_mul]
          _ ≤ |c1| + |c2| * (|Φ τ v 0| + |r|) := by gcongr; exact abs_add_le _ _
          _ ≤ |c1| + |c2| * (2 * max M 1) := by gcongr; linarith
      calc |Φ τ v 1| ^ a * (|c1 + c2 * (Φ τ v 0 + r)| * |Φ τ v 0 - r|)
          = (|Φ τ v 1| ^ a * |c1 + c2 * (Φ τ v 0 + r)|) * |Φ τ v 0 - r| := by ring
        _ ≤ C * |Φ τ v 0 - r| := by
            gcongr
            exact mul_le_mul hy hlin (abs_nonneg _) (by positivity)
    let g : ℝ → ℝ := fun τ => Φ τ v 0 - r
    have hg_deriv : ∀ τ, HasDerivAt g (V (Φ τ v) 0) τ := fun τ =>
      ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0).sub_const r
    have hg0 : g t0 = 0 := sub_self r
    have hgt : g t = 0 := by
      by_cases hle : t0 ≤ t
      · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (f := g) (f' := fun τ => V (Φ τ v) 0) (K := C) (a := t0) (b := t)
          (fun τ _ => (hg_deriv τ).continuousAt.continuousWithinAt)
          (fun τ _ => (hg_deriv τ).hasDerivWithinAt)
          hg0 (fun τ _ => by simpa [Real.norm_eq_abs, g] using hbd τ)
          t ⟨hle, le_refl t⟩
      · push Not at hle
        have hd_rev : ∀ τ, HasDerivAt (fun s => g (-s)) (-V (Φ (-τ) v) 0) τ := fun τ => by
          simpa [Function.comp_def] using (hg_deriv (-τ)).comp τ (hasDerivAt_neg τ)
        have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (f := fun s => g (-s)) (f' := fun τ => -V (Φ (-τ) v) 0) (K := C) (a := -t0) (b := -t)
          (fun τ _ => (hd_rev τ).continuousAt.continuousWithinAt)
          (fun τ _ => (hd_rev τ).hasDerivWithinAt)
          (by simp [hg0]) (fun τ _ => by simpa [Real.norm_eq_abs, g] using hbd (-τ))
          (-t) ⟨by linarith, le_refl _⟩
        simpa using h0
    exact sub_eq_zero.mp hgt
  -- Consequently `K₊ = {v ∈ K | 0 ≤ P (v 0)}` and `K₋ = {v ∈ K | P (v 0) ≤ 0}` are compact & `Φ`-invariant!
  have hPcont : Continuous (fun w : Fin 3 → ℝ => P (w 0)) := by
    simp only [P]; fun_prop
  have hsign_inv : ∀ v ∈ K, (0 ≤ P (v 0) → ∀ t, 0 ≤ P (Φ t v 0)) ∧
      (P (v 0) ≤ 0 → ∀ t, P (Φ t v 0) ≤ 0) := by
    intro v hv
    have hcont_t : Continuous (fun t => P (Φ t v 0)) :=
      hPcont.comp (continuous_iff_continuousAt.mpr fun t => (hflow.deriv v hv t).continuousAt)
    constructor
    · intro h0 t
      by_contra hneg; push Not at hneg
      have h0' : 0 ≤ P (Φ 0 v 0) := by rwa [hflow.zero v hv]
      have hroot : ∃ c, P (Φ c v 0) = 0 := by
        rcases le_total 0 t with hle | hle
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hle hcont_t.continuousOn ⟨le_of_lt hneg, h0'⟩
          exact ⟨c, hc⟩
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hcont_t.continuousOn ⟨le_of_lt hneg, h0'⟩
          exact ⟨c, hc⟩
      obtain ⟨c, hc⟩ := hroot
      have heq := hroot_inv v hv c hc t
      rw [heq, hc] at hneg
      exact lt_irrefl 0 hneg
    · intro h0 t
      by_contra hpos; push Not at hpos
      have h0' : P (Φ 0 v 0) ≤ 0 := by rwa [hflow.zero v hv]
      have hroot : ∃ c, P (Φ c v 0) = 0 := by
        rcases le_total 0 t with hle | hle
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hcont_t.continuousOn ⟨h0', le_of_lt hpos⟩
          exact ⟨c, hc⟩
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hle hcont_t.continuousOn ⟨h0', le_of_lt hpos⟩
          exact ⟨c, hc⟩
      obtain ⟨c, hc⟩ := hroot
      have heq := hroot_inv v hv c hc t
      rw [heq, hc] at hpos
      exact lt_irrefl 0 hpos
  let Kp : Set (Fin 3 → ℝ) := {v ∈ K | 0 ≤ P (v 0)}
  let Km : Set (Fin 3 → ℝ) := {v ∈ K | P (v 0) ≤ 0}
  have hKeq : K = Kp ∪ Km := by
    ext v; simp only [Kp, Km, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hv => (le_total 0 (P (v 0))).imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, h⟩),
      fun h => h.elim And.left And.left⟩
  have hKp_flow : IsCompactInvFlow V Kp Φ := {
    compact := hflow.compact.of_isClosed_subset
      (hflow.compact.isClosed.inter (isClosed_Ici.preimage hPcont)) (fun _ hv => hv.1)
    nonneg := fun v hv => hflow.nonneg v hv.1
    zero := fun v hv => hflow.zero v hv.1
    mem := fun v hv t => ⟨hflow.mem v hv.1 t, (hsign_inv v hv.1).1 hv.2 t⟩
    deriv := fun v hv => hflow.deriv v hv.1
  }
  have hKm_flow : IsCompactInvFlow V Km Φ := {
    compact := hflow.compact.of_isClosed_subset
      (hflow.compact.isClosed.inter (isClosed_Iic.preimage hPcont)) (fun _ hv => hv.1)
    nonneg := fun v hv => hflow.nonneg v hv.1
    zero := fun v hv => hflow.zero v hv.1
    mem := fun v hv t => ⟨hflow.mem v hv.1 t, (hsign_inv v hv.1).2 hv.2 t⟩
    deriv := fun v hv => hflow.deriv v hv.1
  }
  -- Helper: on any compact invariant `K0 ⊆ K` where `x(t)` is CONSTANT along orbits, `coverEntropy ≤ 0`!
  have hconst_x_zero : ∀ K0 : Set (Fin 3 → ℝ), K0 ⊆ K → IsCompactInvFlow V K0 Φ →
      (∀ v ∈ K0, ∀ t, Φ t v 0 = v 0) → Dynamics.coverEntropy (Φ 1) K0 ≤ 0 := fun K0 hsub hfl hcx =>
    coverEntropy_le_zero_of_2d_linear_conserved hfl (hlip.mono hsub) (fun v hv => hz v (hsub hv))
      1 0 (Or.inl one_ne_zero) (fun v hv t => by simpa using hcx v hv t)
  -- On `Kp`, `L(v) = v 0` is nondecreasing; on `Km`, `L(v) = -v 0` is nondecreasing!
  have hKp_ent : Dynamics.coverEntropy (Φ 1) Kp ≤ 0 := by
    have hmono : ∀ v ∈ Kp, ∀ t : ℝ, 0 ≤ t → v 0 ≤ Φ t v 0 := by
      intro v hv t ht
      have h1 : Monotone (fun τ => Φ τ v 0) :=
        monotone_of_deriv_nonneg (fun τ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 τ)) 0).differentiableAt)
          fun τ => by
            rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 τ)) 0).deriv, hVx _ (hflow.mem v hv.1 τ)]
            exact mul_nonneg (pow_nonneg (hflow.nonneg _ (hflow.mem v hv.1 τ) 1) a)
              ((hsign_inv v hv.1).1 hv.2 τ)
      simpa [hflow.zero v hv.1] using h1 ht
    obtain ⟨hK0_fl, hle⟩ := coverEntropy_le_of_lyapunov hKp_flow (hlip.mono fun _ hv => hv.1)
      (continuous_apply 0).continuousOn hmono
    exact hle.trans (hconst_x_zero _ (fun _ hv => hv.1.1) hK0_fl fun v hv t => hv.2 t)
  have hKm_ent : Dynamics.coverEntropy (Φ 1) Km ≤ 0 := by
    have hmono : ∀ v ∈ Km, ∀ t : ℝ, 0 ≤ t → -v 0 ≤ -Φ t v 0 := by
      intro v hv t ht
      have h1 : Antitone (fun τ => Φ τ v 0) :=
        antitone_of_deriv_nonpos (fun τ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 τ)) 0).differentiableAt)
          fun τ => by
            rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 τ)) 0).deriv, hVx _ (hflow.mem v hv.1 τ)]
            exact mul_nonpos_of_nonneg_of_nonpos
              (pow_nonneg (hflow.nonneg _ (hflow.mem v hv.1 τ) 1) a)
              ((hsign_inv v hv.1).2 hv.2 τ)
      have := h1 ht
      dsimp only at this
      rw [hflow.zero v hv.1] at this
      linarith
    obtain ⟨hK0_fl, hle⟩ := coverEntropy_le_of_lyapunov hKm_flow (hlip.mono fun _ hv => hv.1)
      ((continuous_apply 0).neg).continuousOn hmono
    exact hle.trans (hconst_x_zero _ (fun _ hv => hv.1.1) hK0_fl fun v hv t => by
      have hneg := hv.2 t; simp only [Pi.neg_apply] at hneg; linarith)
  rw [hKeq, Dynamics.coverEntropy_union]
  exact max_le hKp_ent hKm_ent

/-- Helper for Lotka-Volterra: every trajectory staying in `[δ, M1]^2` away from `(xs, ys)`
is periodic with period in `[2π / (k2 * M1), 2π / (k2 * δ)]`. -/
private lemma lv_orbit_periodic
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    {k1 k2 k3 δ M1 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3)
    (hδ_pos : 0 < δ) (hM1_pos : 0 < M1) (hδ_le_M1 : δ ≤ M1)
    (hVx' : ∀ w ∈ K, V w 0 = k2 * w 0 * (k1 / k2 - w 1))
    (hVy' : ∀ w ∈ K, V w 1 = k2 * w 1 * (w 0 - k3 / k2))
    {v : Fin 3 → ℝ} (hv : v ∈ K)
    (hbounds : ∀ t : ℝ, δ ≤ Φ t v 0 ∧ δ ≤ Φ t v 1 ∧ Φ t v 0 ≤ M1 ∧ Φ t v 1 ≤ M1)
    (hne_eq : ∀ t : ℝ, 0 < (Φ t v 0 - k3 / k2) ^ 2 + (Φ t v 1 - k1 / k2) ^ 2)
    (hH_const : ∀ t : ℝ,
      k2 * (Φ t v 0 + Φ t v 1) - k3 * Real.log (Φ t v 0) - k1 * Real.log (Φ t v 1) =
      k2 * (v 0 + v 1) - k3 * Real.log (v 0) - k1 * Real.log (v 1)) :
    ∃ T : ℝ, 2 * Real.pi / (k2 * M1) ≤ T ∧ T ≤ 2 * Real.pi / (k2 * δ) ∧ Φ T v = v := by
  let xs : ℝ := k3 / k2
  let ys : ℝ := k1 / k2
  let Tmin : ℝ := 2 * Real.pi / (k2 * M1)
  let Tmax : ℝ := 2 * Real.pi / (k2 * δ)
  have hTmin_pos : 0 < Tmin := by positivity
  let u : ℝ → ℝ := fun t => Φ t v 0 - xs
  let w : ℝ → ℝ := fun t => Φ t v 1 - ys
  let Rsq : ℝ → ℝ := fun t => u t ^ 2 + w t ^ 2
  have hRsq_pos : ∀ t, 0 < Rsq t := hne_eq
  let ω : ℝ → ℝ := fun t => (u t * V (Φ t v) 1 - w t * V (Φ t v) 0) / Rsq t
  have hω_eq : ∀ t, ω t = k2 * (Φ t v 1 * u t ^ 2 + Φ t v 0 * w t ^ 2) / Rsq t := fun t => by
    have halg : ∀ a b r : ℝ,
        ((a - xs) * (k2 * b * (a - xs)) - (b - ys) * (k2 * a * (ys - b))) / r =
        k2 * (b * (a - xs) ^ 2 + a * (b - ys) ^ 2) / r := fun a b r => by ring
    dsimp only [ω, u, w]
    rw [hVx' _ (hflow.mem v hv t), hVy' _ (hflow.mem v hv t)]
    exact halg (Φ t v 0) (Φ t v 1) (Rsq t)
  have hω_bounds : ∀ t, k2 * δ ≤ ω t ∧ ω t ≤ k2 * M1 := fun t => by
    rw [hω_eq t]
    obtain ⟨hδx, hδy, hxM, hyM⟩ := hbounds t
    have hRp := hRsq_pos t
    constructor
    · rw [le_div_iff₀ hRp]
      have h1 : δ * u t ^ 2 + δ * w t ^ 2 ≤ Φ t v 1 * u t ^ 2 + Φ t v 0 * w t ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right hδy (sq_nonneg (u t))
        have hb := mul_le_mul_of_nonneg_right hδx (sq_nonneg (w t))
        linarith
      have : k2 * δ * Rsq t = k2 * (δ * u t ^ 2 + δ * w t ^ 2) := by simp only [Rsq]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt hk2)
    · rw [div_le_iff₀ hRp]
      have h1 : Φ t v 1 * u t ^ 2 + Φ t v 0 * w t ^ 2 ≤ M1 * u t ^ 2 + M1 * w t ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right hyM (sq_nonneg (u t))
        have hb := mul_le_mul_of_nonneg_right hxM (sq_nonneg (w t))
        linarith
      have : k2 * M1 * Rsq t = k2 * (M1 * u t ^ 2 + M1 * w t ^ 2) := by simp only [Rsq]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt hk2)
  have hω_cont : Continuous ω := by
    have hΦc : Continuous (fun t => Φ t v) :=
      continuous_iff_continuousAt.mpr fun t => (hflow.deriv v hv t).continuousAt
    have hVc : Continuous (fun t => V (Φ t v)) := hlip.continuousOn.comp_continuous hΦc (hflow.mem v hv)
    have huc : Continuous u := ((continuous_apply 0).comp hΦc).sub continuous_const
    have hwc : Continuous w := ((continuous_apply 1).comp hΦc).sub continuous_const
    refine Continuous.div ?_ (huc.pow 2 |>.add (hwc.pow 2)) (fun t => (hRsq_pos t).ne')
    exact (huc.mul ((continuous_apply 1).comp hVc)).sub (hwc.mul ((continuous_apply 0).comp hVc))
  let Θ : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, ω τ
  have hΘ_deriv : ∀ t, HasDerivAt Θ (ω t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable 0 t)
      (hω_cont.stronglyMeasurableAtFilter _ _) hω_cont.continuousAt
  have hΘ0 : Θ 0 = 0 := intervalIntegral.integral_same
  let A : ℝ → ℝ := fun t => (u t * Real.cos (Θ t) + w t * Real.sin (Θ t)) / Real.sqrt (Rsq t)
  let B : ℝ → ℝ := fun t => (-u t * Real.sin (Θ t) + w t * Real.cos (Θ t)) / Real.sqrt (Rsq t)
  have hA_const : ∀ t, A t = A 0 := by
    intro t
    have hd : ∀ τ, HasDerivAt A 0 τ := fun τ => by
      set u0 := u τ; set w0 := w τ
      set u' := V (Φ τ v) 0; set w' := V (Φ τ v) 1
      set c0 := Real.cos (Θ τ); set s0 := Real.sin (Θ τ)
      set rsq := u0 ^ 2 + w0 ^ 2
      set r := Real.sqrt rsq
      have hrsq_pos : 0 < rsq := hRsq_pos τ
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hrsq_pos
      have hdu : HasDerivAt u u' τ := ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0).sub_const xs
      have hdw : HasDerivAt w w' τ := ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 1).sub_const ys
      have hdc : HasDerivAt (fun s => Real.cos (Θ s)) (-s0 * ω τ) τ := (hΘ_deriv τ).cos
      have hds : HasDerivAt (fun s => Real.sin (Θ s)) (c0 * ω τ) τ := (hΘ_deriv τ).sin
      have hnum := (hdu.fun_mul hdc).fun_add (hdw.fun_mul hds)
      have hdRsq : HasDerivAt Rsq (2 * u0 * u' + 2 * w0 * w') τ := by
        have h := (hdu.pow 2).fun_add (hdw.pow 2)
        have hcalc : (2 : ℕ) * u0 ^ (2 - 1) * u' + (2 : ℕ) * w0 ^ (2 - 1) * w' =
            2 * u0 * u' + 2 * w0 * w' := by norm_num
        rwa [hcalc] at h
      have hdR : HasDerivAt (fun s => Real.sqrt (Rsq s)) ((u0 * u' + w0 * w') / r) τ := by
        have h := hdRsq.sqrt hrsq_pos.ne'
        have hcalc : (2 * u0 * u' + 2 * w0 * w') / (2 * r) = (u0 * u' + w0 * w') / r := by
          field_simp [hr_pos.ne']
        rwa [hcalc] at h
      have hdiv := hnum.fun_div hdR hr_pos.ne'
      have h0 : ((u' * c0 + u0 * (-s0 * ω τ) + (w' * s0 + w0 * (c0 * ω τ))) * r -
          (u0 * c0 + w0 * s0) * ((u0 * u' + w0 * w') / r)) / r ^ 2 = 0 := by
        have hω_def : ω τ = (u0 * w' - w0 * u') / rsq := rfl
        have hr_sq : r ^ 2 = rsq := Real.sq_sqrt (le_of_lt hrsq_pos)
        rw [hω_def]
        field_simp [hr_pos.ne', hrsq_pos.ne']
        rw [hr_sq]
        simp only [rsq]; ring
      rwa [h0] at hdiv
    exact is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) t 0
  have hB_const : ∀ t, B t = B 0 := by
    intro t
    have hd : ∀ τ, HasDerivAt B 0 τ := fun τ => by
      set u0 := u τ; set w0 := w τ
      set u' := V (Φ τ v) 0; set w' := V (Φ τ v) 1
      set c0 := Real.cos (Θ τ); set s0 := Real.sin (Θ τ)
      set rsq := u0 ^ 2 + w0 ^ 2
      set r := Real.sqrt rsq
      have hrsq_pos : 0 < rsq := hRsq_pos τ
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hrsq_pos
      have hdu : HasDerivAt u u' τ := ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0).sub_const xs
      have hdw : HasDerivAt w w' τ := ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 1).sub_const ys
      have hdc : HasDerivAt (fun s => Real.cos (Θ s)) (-s0 * ω τ) τ := (hΘ_deriv τ).cos
      have hds : HasDerivAt (fun s => Real.sin (Θ s)) (c0 * ω τ) τ := (hΘ_deriv τ).sin
      have hnum := (hdu.fun_neg.fun_mul hds).fun_add (hdw.fun_mul hdc)
      have hdRsq : HasDerivAt Rsq (2 * u0 * u' + 2 * w0 * w') τ := by
        have h := (hdu.pow 2).fun_add (hdw.pow 2)
        have hcalc : (2 : ℕ) * u0 ^ (2 - 1) * u' + (2 : ℕ) * w0 ^ (2 - 1) * w' =
            2 * u0 * u' + 2 * w0 * w' := by norm_num
        rwa [hcalc] at h
      have hdR : HasDerivAt (fun s => Real.sqrt (Rsq s)) ((u0 * u' + w0 * w') / r) τ := by
        have h := hdRsq.sqrt hrsq_pos.ne'
        have hcalc : (2 * u0 * u' + 2 * w0 * w') / (2 * r) = (u0 * u' + w0 * w') / r := by
          field_simp [hr_pos.ne']
        rwa [hcalc] at h
      have hdiv := hnum.fun_div hdR hr_pos.ne'
      have h0 : ((-u' * s0 + -u0 * (c0 * ω τ) + (w' * c0 + w0 * (-s0 * ω τ))) * r -
          (-u0 * s0 + w0 * c0) * ((u0 * u' + w0 * w') / r)) / r ^ 2 = 0 := by
        have hω_def : ω τ = (u0 * w' - w0 * u') / rsq := rfl
        have hr_sq : r ^ 2 = rsq := Real.sq_sqrt (le_of_lt hrsq_pos)
        rw [hω_def]
        field_simp [hr_pos.ne', hrsq_pos.ne']
        rw [hr_sq]
        simp only [rsq]; ring
      rwa [h0] at hdiv
    exact is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) t 0
  have hΘ_lo : ∀ t ≥ 0, k2 * δ * t ≤ Θ t := fun t ht => by
    have hmo : MonotoneOn (fun s => Θ s - k2 * δ * s) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => ((hΘ_deriv s).continuousAt.sub (by fun_prop)).continuousWithinAt)
        (fun s _ => ((hΘ_deriv s).differentiableAt.sub (by fun_prop)).differentiableWithinAt)
        fun s _ => by
          have hd : HasDerivAt (fun r => Θ r - k2 * δ * r) (ω s - k2 * δ) s := by
            simpa using (hΘ_deriv s).fun_sub ((hasDerivAt_id s).const_mul (k2 * δ))
          rw [hd.deriv]; linarith [(hω_bounds s).1]
    have := hmo (Set.mem_Ici.mpr (le_refl 0)) ht ht
    dsimp only at this
    simp only [hΘ0, mul_zero, sub_self] at this; linarith
  have hΘ_hi : ∀ t ≥ 0, Θ t ≤ k2 * M1 * t := fun t ht => by
    have han : AntitoneOn (fun s => Θ s - k2 * M1 * s) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => ((hΘ_deriv s).continuousAt.sub (by fun_prop)).continuousWithinAt)
        (fun s _ => ((hΘ_deriv s).differentiableAt.sub (by fun_prop)).differentiableWithinAt)
        fun s _ => by
          have hd : HasDerivAt (fun r => Θ r - k2 * M1 * r) (ω s - k2 * M1) s := by
            simpa using (hΘ_deriv s).fun_sub ((hasDerivAt_id s).const_mul (k2 * M1))
          rw [hd.deriv]; linarith [(hω_bounds s).2]
    have := han (Set.mem_Ici.mpr (le_refl 0)) ht ht
    dsimp only at this
    simp only [hΘ0, mul_zero, sub_self] at this; linarith
  have hΘ_Tmin : Θ Tmin ≤ 2 * Real.pi := by
    have := hΘ_hi Tmin (le_of_lt hTmin_pos)
    have hcalc : k2 * M1 * Tmin = 2 * Real.pi := by simp only [Tmin]; field_simp [hk2.ne', hM1_pos.ne']
    linarith
  have hΘ_Tmax : 2 * Real.pi ≤ Θ Tmax := by
    have hTmax_nonneg : 0 ≤ Tmax := div_nonneg (by positivity) (le_of_lt (mul_pos hk2 hδ_pos))
    have := hΘ_lo Tmax hTmax_nonneg
    have hcalc : k2 * δ * Tmax = 2 * Real.pi := by simp only [Tmax]; field_simp [hk2.ne', hδ_pos.ne']
    linarith
  have hT_le : Tmin ≤ Tmax := by
    simp only [Tmin, Tmax]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hk2 hδ_pos)
      (mul_le_mul_of_nonneg_left hδ_le_M1 (le_of_lt hk2))
  obtain ⟨T, hT_mem, hΘT⟩ := intermediate_value_Icc hT_le
    (continuous_iff_continuousAt.mpr fun t => (hΘ_deriv t).continuousAt).continuousOn
    ⟨hΘ_Tmin, hΘ_Tmax⟩
  refine ⟨T, hT_mem.1, hT_mem.2, ?_⟩
  let lam : ℝ := Real.sqrt (Rsq T) / Real.sqrt (Rsq 0)
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr (hRsq_pos T)) (Real.sqrt_pos.mpr (hRsq_pos 0))
  have huT : u T = lam * u 0 := by
    have hA := hA_const T
    simp only [A, hΘT, hΘ0, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, add_zero] at hA
    have hrT := (Real.sqrt_pos.mpr (hRsq_pos T)).ne'
    have hr0 := (Real.sqrt_pos.mpr (hRsq_pos 0)).ne'
    simp only [lam]
    rw [div_eq_div_iff hrT hr0] at hA
    field_simp [hr0]; linarith
  have hwT : w T = lam * w 0 := by
    have hB := hB_const T
    simp only [B, hΘT, hΘ0, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, zero_add] at hB
    have hrT := (Real.sqrt_pos.mpr (hRsq_pos T)).ne'
    have hr0 := (Real.sqrt_pos.mpr (hRsq_pos 0)).ne'
    simp only [lam]
    rw [div_eq_div_iff hrT hr0] at hB
    field_simp [hr0]; linarith
  have hlam1 : lam = 1 := by
    let g : ℝ → ℝ := fun s =>
      k2 * ((xs + s * u 0) + (ys + s * w 0)) - k3 * Real.log (xs + s * u 0) - k1 * Real.log (ys + s * w 0)
    have hg_eq : g lam = g 1 := by
      have hT0 : Φ T v 0 = xs + lam * u 0 := by simp only [u] at huT; linarith
      have hT1 : Φ T v 1 = ys + lam * w 0 := by simp only [w] at hwT; linarith
      have h00 : v 0 = xs + 1 * u 0 := by simp only [u, hflow.zero v hv]; ring
      have h01 : v 1 = ys + 1 * w 0 := by simp only [w, hflow.zero v hv]; ring
      have hHc := hH_const T
      rw [hT0, hT1] at hHc
      simp only [g]; rw [hHc, ← h00, ← h01]
    have hpos_seg : ∀ s ∈ Set.uIcc (1 : ℝ) lam, 0 < xs + s * u 0 ∧ 0 < ys + s * w 0 ∧ 0 < s := by
      intro s hs
      have h1x : 0 < xs + 1 * u 0 := by
        have := (hbounds 0).1; rw [hflow.zero v hv] at this
        have h00 : v 0 = xs + 1 * u 0 := by simp only [u, hflow.zero v hv]; ring
        linarith
      have h1y : 0 < ys + 1 * w 0 := by
        have := (hbounds 0).2.1; rw [hflow.zero v hv] at this
        have h01 : v 1 = ys + 1 * w 0 := by simp only [w, hflow.zero v hv]; ring
        linarith
      have hlx : 0 < xs + lam * u 0 := by
        have := (hbounds T).1; simp only [u] at huT; linarith
      have hly : 0 < ys + lam * w 0 := by
        have := (hbounds T).2.1; simp only [w] at hwT; linarith
      have hlin_pos : ∀ (a b s1 s2 s : ℝ), s1 ≤ s → s ≤ s2 → 0 < a + s1 * b → 0 < a + s2 * b → 0 < a + s * b := by
        intro a b s1 s2 s h1 h2 hp1 hp2
        rcases le_total 0 b with hb | hb
        · have := mul_le_mul_of_nonneg_right h1 hb; linarith
        · have := mul_le_mul_of_nonpos_right h2 hb; linarith
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1s, hsl⟩ | ⟨hls, hs1⟩
      · exact ⟨hlin_pos xs (u 0) 1 lam s h1s hsl h1x hlx,
          hlin_pos ys (w 0) 1 lam s h1s hsl h1y hly, lt_of_lt_of_le zero_lt_one h1s⟩
      · exact ⟨hlin_pos xs (u 0) lam 1 s hls hs1 hlx h1x,
          hlin_pos ys (w 0) lam 1 s hls hs1 hly h1y, lt_of_lt_of_le hlam_pos hls⟩
    have hg_deriv : ∀ s ∈ Set.uIcc (1 : ℝ) lam,
        HasDerivAt g (k2 * s * (u 0 ^ 2 / (xs + s * u 0) + w 0 ^ 2 / (ys + s * w 0))) s := fun s hs => by
      obtain ⟨hxpos, hypos, _⟩ := hpos_seg s hs
      have h1 : HasDerivAt (fun r => k2 * ((xs + r * u 0) + (ys + r * w 0))) (k2 * (u 0 + w 0)) s := by
        have h := ((((hasDerivAt_id s).mul_const (u 0)).const_add xs).fun_add
          (((hasDerivAt_id s).mul_const (w 0)).const_add ys)).const_mul k2
        have hcalc : k2 * (1 * u 0 + 1 * w 0) = k2 * (u 0 + w 0) := by ring
        rwa [hcalc] at h
      have h2 : HasDerivAt (fun r => k3 * Real.log (xs + r * u 0)) (k3 * u 0 / (xs + s * u 0)) s := by
        have h := ((((hasDerivAt_id s).mul_const (u 0)).const_add xs).log hxpos.ne').const_mul k3
        simp only [id_eq] at h
        have hcalc : k3 * (1 * u 0 / (xs + s * u 0)) = k3 * u 0 / (xs + s * u 0) := by ring
        rwa [hcalc] at h
      have h3 : HasDerivAt (fun r => k1 * Real.log (ys + r * w 0)) (k1 * w 0 / (ys + s * w 0)) s := by
        have h := ((((hasDerivAt_id s).mul_const (w 0)).const_add ys).log hypos.ne').const_mul k1
        simp only [id_eq] at h
        have hcalc : k1 * (1 * w 0 / (ys + s * w 0)) = k1 * w 0 / (ys + s * w 0) := by ring
        rwa [hcalc] at h
      have h123 := (h1.fun_sub h2).fun_sub h3
      have hcalc : k2 * (u 0 + w 0) - k3 * u 0 / (xs + s * u 0) - k1 * w 0 / (ys + s * w 0) =
          k2 * s * (u 0 ^ 2 / (xs + s * u 0) + w 0 ^ 2 / (ys + s * w 0)) := by
        have hk3_eq : k3 = k2 * xs := by simp only [xs]; field_simp [hk2.ne']
        have hk1_eq : k1 = k2 * ys := by simp only [ys]; field_simp [hk2.ne']
        have hA : k2 * u 0 - k2 * xs * u 0 / (xs + s * u 0) = k2 * s * u 0 ^ 2 / (xs + s * u 0) :=
          (eq_div_iff hxpos.ne').mpr (by rw [sub_mul, div_mul_cancel₀ _ hxpos.ne']; ring)
        have hB : k2 * w 0 - k2 * ys * w 0 / (ys + s * w 0) = k2 * s * w 0 ^ 2 / (ys + s * w 0) :=
          (eq_div_iff hypos.ne').mpr (by rw [sub_mul, div_mul_cancel₀ _ hypos.ne']; ring)
        rw [hk3_eq, hk1_eq]
        calc k2 * (u 0 + w 0) - k2 * xs * u 0 / (xs + s * u 0) - k2 * ys * w 0 / (ys + s * w 0)
            = (k2 * u 0 - k2 * xs * u 0 / (xs + s * u 0)) + (k2 * w 0 - k2 * ys * w 0 / (ys + s * w 0)) := by ring
          _ = k2 * s * u 0 ^ 2 / (xs + s * u 0) + k2 * s * w 0 ^ 2 / (ys + s * w 0) := by rw [hA, hB]
          _ = k2 * s * (u 0 ^ 2 / (xs + s * u 0) + w 0 ^ 2 / (ys + s * w 0)) := by ring
      rwa [hcalc] at h123
    have hderiv_pos : ∀ s ∈ Set.uIcc (1 : ℝ) lam,
        0 < k2 * s * (u 0 ^ 2 / (xs + s * u 0) + w 0 ^ 2 / (ys + s * w 0)) := fun s hs => by
      obtain ⟨hxpos, hypos, hspos⟩ := hpos_seg s hs
      have hR0 := hRsq_pos 0
      have hpos_sum : 0 < u 0 ^ 2 / (xs + s * u 0) + w 0 ^ 2 / (ys + s * w 0) := by
        rcases ne_or_eq (u 0) 0 with hu0 | hu0
        · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hu0) hxpos) (by positivity)
        · have hw0 : w 0 ≠ 0 := by intro h; simp [Rsq, hu0, h] at hR0
          exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (sq_pos_of_ne_zero hw0) hypos)
      positivity
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hst := strictMonoOn_of_deriv_pos (convex_Icc lam 1)
        (fun s hs => (hg_deriv s (Set.Icc_subset_uIcc' hs)).continuousAt.continuousWithinAt)
        fun s hs => by
          have hs' := Set.Icc_subset_uIcc' (interior_subset hs)
          rw [(hg_deriv s hs').deriv]; exact hderiv_pos s hs'
      exact ne_of_lt (hst ⟨le_refl lam, le_of_lt hlt⟩ ⟨le_of_lt hlt, le_refl 1⟩ hlt) hg_eq
    · have hst := strictMonoOn_of_deriv_pos (convex_Icc 1 lam)
        (fun s hs => (hg_deriv s (Set.Icc_subset_uIcc hs)).continuousAt.continuousWithinAt)
        fun s hs => by
          have hs' := Set.Icc_subset_uIcc (interior_subset hs)
          rw [(hg_deriv s hs').deriv]; exact hderiv_pos s hs'
      exact ne_of_gt (hst ⟨le_refl 1, le_of_lt hgt⟩ ⟨le_of_lt hgt, le_refl lam⟩ hgt) hg_eq
  rw [hlam1, one_mul] at huT hwT
  have h0 : Φ T v 0 = v 0 := by simp only [u, hflow.zero v hv] at huT; linarith
  have h1 : Φ T v 1 = v 1 := by simp only [w, hflow.zero v hv] at hwT; linarith
  have h2 : Φ T v 2 = v 2 := by rw [hz _ (hflow.mem v hv T), hz v hv]
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Helper for Lotka-Volterra: zero entropy on the positive invariant compact set `Kp`. -/
private lemma lv_kp_zero_entropy
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Kp : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hKp_flow : IsCompactInvFlow V Kp Φ) (hlip : LipschitzOnWith Lip V Kp)
    (hz : ∀ v ∈ Kp, v 2 = 0)
    {k1 k2 k3 M δ : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3)
    (hδ_pos : 0 < δ)
    (hM : ∀ v ∈ Kp, ∀ i : Fin 3, |v i| ≤ M)
    (hVx' : ∀ w ∈ Kp, V w 0 = k2 * w 0 * (k1 / k2 - w 1))
    (hVy' : ∀ w ∈ Kp, V w 1 = k2 * w 1 * (w 0 - k3 / k2))
    (hKp_ge_δ : ∀ v ∈ Kp, δ ≤ v 0 ∧ δ ≤ v 1)
    (hH_const : ∀ v ∈ Kp, ∀ t : ℝ,
      k2 * (Φ t v 0 + Φ t v 1) - k3 * Real.log (Φ t v 0) - k1 * Real.log (Φ t v 1) =
      k2 * (v 0 + v 1) - k3 * Real.log (v 0) - k1 * Real.log (v 1)) :
    Dynamics.coverEntropy (Φ 1) Kp ≤ 0 := by
  let xs : ℝ := k3 / k2
  let ys : ℝ := k1 / k2
  have hxs : 0 < xs := div_pos hk3 hk2
  have hys : 0 < ys := div_pos hk1 hk2
  let H : (Fin 3 → ℝ) → ℝ := fun w => k2 * (w 0 + w 1) - k3 * Real.log (w 0) - k1 * Real.log (w 1)
  have hKp_pos : ∀ v ∈ Kp, 0 < v 0 ∧ 0 < v 1 := fun v hv =>
    ⟨lt_of_lt_of_le hδ_pos (hKp_ge_δ v hv).1, lt_of_lt_of_le hδ_pos (hKp_ge_δ v hv).2⟩
  rw [Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
  refine iSup₂_le fun ε hε => ?_
  set M1 := max (max M 1) (max xs ys)
  have hM1_pos : 0 < M1 := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) (le_max_left _ _)
  have hlog_quad : ∀ a t : ℝ, 0 < a → 0 < t → a ≤ M1 → t ≤ M1 →
      (t - a) ^ 2 / (2 * M1) ≤ t - a - a * Real.log (t / a) := by
    intro a t ha ht haM htM
    let f : ℝ → ℝ := fun s => s - a - a * Real.log (s / a) - (s - a) ^ 2 / (2 * M1)
    have hf_deriv : ∀ s > 0, HasDerivAt f ((s - a) * (1 / s - 1 / M1)) s := fun s hs => by
      have h1 : HasDerivAt (fun r => r - a) 1 s := (hasDerivAt_id s).sub_const a
      have h2 : HasDerivAt (fun r => a * Real.log (r / a)) (a / s) s := by
        have hl := (((hasDerivAt_id s).div_const a).log (div_pos hs ha).ne').const_mul a
        simp only [id_eq] at hl
        have hcalc : a * (1 / a / (s / a)) = a / s := by field_simp [ha.ne', hs.ne']
        rwa [hcalc] at hl
      have h3 : HasDerivAt (fun r => (r - a) ^ 2 / (2 * M1)) ((s - a) / M1) s := by
        have hp := (((hasDerivAt_id s).sub_const a).pow 2).div_const (2 * M1)
        simp only [id_eq] at hp
        have hcalc : ((2 : ℕ) : ℝ) * (s - a) ^ (2 - 1) * 1 / (2 * M1) = (s - a) / M1 := by
          norm_num; field_simp [hM1_pos.ne']
        rwa [hcalc] at hp
      have h123 := (h1.fun_sub h2).fun_sub h3
      have hcalc : 1 - a / s - (s - a) / M1 = (s - a) * (1 / s - 1 / M1) := by
        field_simp [hs.ne', hM1_pos.ne']
      rwa [hcalc] at h123
    have hfa : f a = 0 := by simp [f, div_self ha.ne']
    suffices 0 ≤ f t by simp only [f] at this; linarith
    rw [← hfa]
    rcases le_total a t with hat | hta
    · refine monotoneOn_of_deriv_nonneg (convex_Icc a M1)
        (fun s hs => (hf_deriv s (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => (hf_deriv s (lt_of_lt_of_le ha (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hsI := interior_subset hs
          rw [(hf_deriv s (lt_of_lt_of_le ha hsI.1)).deriv]
          exact mul_nonneg (sub_nonneg.mpr hsI.1) (sub_nonneg.mpr (one_div_le_one_div_of_le (lt_of_lt_of_le ha hsI.1) hsI.2)))
        ⟨le_refl a, haM⟩ ⟨hat, htM⟩ hat
    · refine antitoneOn_of_deriv_nonpos (convex_Icc t a)
        (fun s hs => (hf_deriv s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => (hf_deriv s (lt_of_lt_of_le ht (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hsI := interior_subset hs
          rw [(hf_deriv s (lt_of_lt_of_le ht hsI.1)).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsI.2)
            (sub_nonneg.mpr (one_div_le_one_div_of_le (lt_of_lt_of_le ht hsI.1) (hsI.2.trans haM))))
        ⟨le_refl t, hta⟩ ⟨hta, le_refl a⟩ hta
  let Hstar : ℝ := k2 * (xs + ys) - k3 * Real.log xs - k1 * Real.log ys
  have hH_quad : ∀ w ∈ Kp, (k2 / (2 * M1)) * ((w 0 - xs) ^ 2 + (w 1 - ys) ^ 2) ≤ H w - Hstar := by
    intro w hw
    have hpos := hKp_pos w hw
    have hxM : w 0 ≤ M1 := (((le_abs_self _).trans (hM w hw 0)).trans (le_max_left M 1)).trans (le_max_left _ _)
    have hyM : w 1 ≤ M1 := (((le_abs_self _).trans (hM w hw 1)).trans (le_max_left M 1)).trans (le_max_left _ _)
    have h1 := hlog_quad xs (w 0) hxs hpos.1 ((le_max_left xs ys).trans (le_max_right _ _)) hxM
    have h2 := hlog_quad ys (w 1) hys hpos.2 ((le_max_right xs ys).trans (le_max_right _ _)) hyM
    have hrew : H w - Hstar =
        k2 * ((w 0 - xs - xs * Real.log (w 0 / xs)) + (w 1 - ys - ys * Real.log (w 1 / ys))) := by
      simp only [H, Hstar, Real.log_div hpos.1.ne' hxs.ne', Real.log_div hpos.2.ne' hys.ne', xs, ys]
      field_simp; ring
    rw [hrew]
    have hsum := add_le_add h1 h2
    have := mul_le_mul_of_nonneg_left hsum (le_of_lt hk2)
    linarith [show (k2 / (2 * M1)) * ((w 0 - xs) ^ 2 + (w 1 - ys) ^ 2) =
      k2 * ((w 0 - xs) ^ 2 / (2 * M1) + (w 1 - ys) ^ 2 / (2 * M1)) by ring]
  let η : ℝ := (k2 / (2 * M1)) * (ε / 4) ^ 2
  have hη_pos : 0 < η := by positivity
  let K_near : Set (Fin 3 → ℝ) := {w ∈ Kp | H w - Hstar ≤ η}
  let K_far : Set (Fin 3 → ℝ) := {w ∈ Kp | η ≤ H w - Hstar}
  have hKp_eq : Kp = K_near ∪ K_far := by
    ext w; simp only [K_near, K_far, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hw => (le_total (H w - Hstar) η).imp (fun h => ⟨hw, h⟩) (fun h => ⟨hw, h⟩),
      fun h => h.elim And.left And.left⟩
  rw [hKp_eq, Dynamics.coverEntropyEntourage_union]
  refine max_le ?_ ?_
  · have hnear_close : ∀ u ∈ K_near, ∀ v ∈ K_near, ∀ k : ℕ, dist ((Φ 1)^[k] u) ((Φ 1)^[k] v) < ε := by
      intro u hu v hv k
      rw [flow_iterate hKp_flow hlip hu.1 k, flow_iterate hKp_flow hlip hv.1 k]
      have hbu : ∀ w ∈ K_near, ∀ t : ℝ, |Φ t w 0 - xs| ≤ ε / 4 ∧ |Φ t w 1 - ys| ≤ ε / 4 := by
        intro w hw t
        have hmem := hKp_flow.mem w hw.1 t
        have hq := hH_quad _ hmem
        have hHc : H (Φ t w) = H w := hH_const w hw.1 t
        rw [hHc] at hq
        have hle : (Φ t w 0 - xs) ^ 2 + (Φ t w 1 - ys) ^ 2 ≤ (ε / 4) ^ 2 := by
          have hk2M : 0 < k2 / (2 * M1) := by positivity
          have : (k2 / (2 * M1)) * ((Φ t w 0 - xs) ^ 2 + (Φ t w 1 - ys) ^ 2) ≤ (k2 / (2 * M1)) * (ε / 4) ^ 2 :=
            hq.trans hw.2
          exact le_of_mul_le_mul_left this hk2M
        constructor
        · exact (sq_le_sq.mp (by nlinarith [sq_nonneg (Φ t w 1 - ys)])).trans_eq (abs_of_pos (by positivity))
        · exact (sq_le_sq.mp (by nlinarith [sq_nonneg (Φ t w 0 - xs)])).trans_eq (abs_of_pos (by positivity))
      have hu' := hbu u hu (k : ℝ)
      have hv' := hbu v hv (k : ℝ)
      rw [dist_pi_lt_iff hε]
      intro i; rw [Real.dist_eq]
      fin_cases i
      · calc |Φ (k : ℝ) u 0 - Φ (k : ℝ) v 0|
            = |(Φ (k : ℝ) u 0 - xs) - (Φ (k : ℝ) v 0 - xs)| := by ring_nf
          _ ≤ |Φ (k : ℝ) u 0 - xs| + |Φ (k : ℝ) v 0 - xs| := abs_sub _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add hu'.1 hv'.1
          _ < ε := by linarith
      · calc |Φ (k : ℝ) u 1 - Φ (k : ℝ) v 1|
            = |(Φ (k : ℝ) u 1 - ys) - (Φ (k : ℝ) v 1 - ys)| := by ring_nf
          _ ≤ |Φ (k : ℝ) u 1 - ys| + |Φ (k : ℝ) v 1 - ys| := abs_sub _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add hu'.2 hv'.2
          _ < ε := by linarith
      · change |Φ (k : ℝ) u 2 - Φ (k : ℝ) v 2| < ε
        rw [hz _ (hKp_flow.mem u hu.1 _), hz _ (hKp_flow.mem v hv.1 _), sub_self, abs_zero]; exact hε
    have hcov1 : ∀ n : ℕ, Dynamics.coverMincard (Φ 1) K_near {p | dist p.1 p.2 < ε} n ≤ 1 := fun n => by
      simpa using coverMincard_le_of_coloring (ι := Unit) (T := Φ 1) (K := K_near) (ε := ε) (n := n)
        (fun _ => ()) (fun x hx y hy _ k _ => hnear_close x hx y hy k)
    rw [Dynamics.coverEntropyEntourage, ExpGrowth.expGrowthSup_le_iff]
    intro b hb
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      rw [EReal.top_mul_of_pos (by exact_mod_cast (show 0 < n by omega)), EReal.exp_top]; exact le_top
    have hb_ne_bot : b ≠ ⊥ := ne_of_gt (lt_trans (EReal.bot_lt_coe 0) hb)
    set r : ℝ := b.toReal
    have hr_pos : 0 < r := by
      have : (0 : EReal) < (r : EReal) := by rwa [EReal.coe_toReal hb_top hb_ne_bot]
      exact_mod_cast this
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbn : b * (n : EReal) = ((r * (n : ℝ) : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hb_top hb_ne_bot]; norm_cast
    rw [hbn, EReal.exp_coe]
    calc (Dynamics.coverMincard (Φ 1) K_near {p | dist p.1 p.2 < ε} n).toENNReal
        ≤ (1 : ENat).toENNReal := ENat.toENNReal_mono (hcov1 n)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (Real.exp (r * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  · have hHcont : ContinuousOn H Kp := by
      have hc0 : ContinuousOn (fun w : Fin 3 → ℝ => Real.log (w 0)) Kp :=
        fun w hw => (ContinuousAt.comp (g := Real.log) (f := fun p : Fin 3 → ℝ => p 0)
          (Real.continuousAt_log (hKp_pos w hw).1.ne') (continuous_apply 0).continuousAt).continuousWithinAt
      have hc1 : ContinuousOn (fun w : Fin 3 → ℝ => Real.log (w 1)) Kp :=
        fun w hw => (ContinuousAt.comp (g := Real.log) (f := fun p : Fin 3 → ℝ => p 1)
          (Real.continuousAt_log (hKp_pos w hw).2.ne') (continuous_apply 1).continuousAt).continuousWithinAt
      exact (((continuous_apply 0).add (continuous_apply 1)).continuousOn.const_mul k2 |>.sub
        (hc0.const_mul k3)).sub (hc1.const_mul k1)
    have hKfar_closed : IsClosed K_far := by
      have heq : K_far = {w ∈ Kp | Hstar + η ≤ H w} := by
        ext w; simp only [K_far, Set.mem_ofPred_eq]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
      rw [heq]
      exact hHcont.preimage_isClosed_of_isClosed hKp_flow.compact.isClosed isClosed_Ici
    have hKfar_flow : IsCompactInvFlow V K_far Φ := {
      compact := hKp_flow.compact.of_isClosed_subset hKfar_closed (fun _ hw => hw.1)
      nonneg := fun v hv => hKp_flow.nonneg v hv.1
      zero := fun v hv => hKp_flow.zero v hv.1
      mem := fun v hv t => ⟨hKp_flow.mem v hv.1 t, by have := hH_const v hv.1 t; dsimp only [H] at *; linarith [hv.2]⟩
      deriv := fun v hv => hKp_flow.deriv v hv.1
    }
    have hne_eq : ∀ v ∈ K_far, ∀ t : ℝ, 0 < (Φ t v 0 - xs) ^ 2 + (Φ t v 1 - ys) ^ 2 := by
      intro v hv t
      by_contra h0; push Not at h0
      have hu0 : Φ t v 0 = xs := by nlinarith [sq_nonneg (Φ t v 0 - xs), sq_nonneg (Φ t v 1 - ys)]
      have hw0 : Φ t v 1 = ys := by nlinarith [sq_nonneg (Φ t v 0 - xs), sq_nonneg (Φ t v 1 - ys)]
      have hHt : H (Φ t v) = Hstar := by simp [H, Hstar, hu0, hw0]
      have hHc : H (Φ t v) = H v := hH_const v hv.1 t
      linarith [hv.2]
    rcases K_far.eq_empty_or_nonempty with hKfemp | ⟨v0, hv0⟩
    · simp [hKfemp]
    let Tmin : ℝ := 2 * Real.pi / (k2 * M1)
    let Tmax : ℝ := 2 * Real.pi / (k2 * δ)
    have hTmin_pos : 0 < Tmin := by positivity
    have hδ_le_M1 : δ ≤ M1 :=
      (hKp_ge_δ v0 hv0.1).1.trans ((((le_abs_self _).trans (hM v0 hv0.1 0)).trans (le_max_left M 1)).trans (le_max_left _ _))
    have hper : ∀ v ∈ K_far, ∃ T : ℝ, Tmin ≤ T ∧ T ≤ Tmax ∧ Φ T v = v := fun v hv =>
      lv_orbit_periodic hKp_flow hlip hz hk1 hk2 hk3 hδ_pos hM1_pos hδ_le_M1 hVx' hVy' hv.1
        (fun t => by
          have hmem := hKp_flow.mem v hv.1 t
          have hδw := hKp_ge_δ _ hmem
          have hxM : Φ t v 0 ≤ M1 := (((le_abs_self _).trans (hM _ hmem 0)).trans (le_max_left M 1)).trans (le_max_left _ _)
          have hyM : Φ t v 1 ≤ M1 := (((le_abs_self _).trans (hM _ hmem 1)).trans (le_max_left M 1)).trans (le_max_left _ _)
          exact ⟨hδw.1, hδw.2, hxM, hyM⟩)
        (hne_eq v hv) (hH_const v hv.1)
    have hTle : Tmin ≤ Tmax := by
      simp only [Tmin, Tmax]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hk2 hδ_pos)
        (mul_le_mul_of_nonneg_left hδ_le_M1 (le_of_lt hk2))
    have hent := coverEntropy_le_zero_of_bounded_period hKfar_flow (hlip.mono fun _ hw => hw.1)
      hTmin_pos hTle hper
    exact (Dynamics.coverEntropyEntourage_le_coverEntropy (Φ 1) K_far
      (Metric.uniformity_basis_dist.mem_of_mem hε)).trans hent

/-- Lotka-Volterra (`x' = k1 x - k2 x y`, `y' = k2 x y - k3 y` on `{v 2 = 0}`) has zero entropy. -/
private lemma coverEntropy_le_zero_of_lotka_volterra
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0) {k1 k2 k3 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3)
    (hVx : ∀ w ∈ K, V w 0 = k1 * w 0 - k2 * w 0 * w 1)
    (hVy : ∀ w ∈ K, V w 1 = k2 * w 0 * w 1 - k3 * w 1) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  obtain ⟨M, hM0, hM⟩ := norm_le_of_compact hflow.compact
  set xs : ℝ := k3 / k2
  set ys : ℝ := k1 / k2
  have hxs : 0 < xs := div_pos hk3 hk2
  have hys : 0 < ys := div_pos hk1 hk2
  have hVx' : ∀ w ∈ K, V w 0 = k2 * w 0 * (ys - w 1) := fun w hw => by
    rw [hVx w hw]; simp only [ys]; field_simp
  have hVy' : ∀ w ∈ K, V w 1 = k2 * w 1 * (w 0 - xs) := fun w hw => by
    rw [hVy w hw]; simp only [xs]; field_simp
  -- Step 1: If `v ∈ K` has `v 0 = 0` or `v 1 = 0`, then `v = 0`!
  have haxis : ∀ v ∈ K, (v 0 = 0 ∨ v 1 = 0) → v = 0 := by
    intro v hv h0
    have hx_inv : ∀ t0 : ℝ, Φ t0 v 0 = 0 → ∀ t, Φ t v 0 = 0 := by
      intro t0 ht0 t
      let C : ℝ := k1 + k2 * M
      have hbd : ∀ τ, |V (Φ τ v) 0| ≤ C * |Φ τ v 0| := fun τ => by
        rw [hVx _ (hflow.mem v hv τ), show k1 * Φ τ v 0 - k2 * Φ τ v 0 * Φ τ v 1 =
          (k1 - k2 * Φ τ v 1) * Φ τ v 0 by ring, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        calc |k1 - k2 * Φ τ v 1| ≤ |k1| + |k2 * Φ τ v 1| := abs_sub _ _
          _ = k1 + k2 * |Φ τ v 1| := by rw [abs_of_pos hk1, abs_mul, abs_of_pos hk2]
          _ ≤ k1 + k2 * M := by gcongr; exact hM _ (hflow.mem v hv τ) 1
      by_cases hle : t0 ≤ t
      · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (f := fun τ => Φ τ v 0) (f' := fun τ => V (Φ τ v) 0) (K := C) (a := t0) (b := t)
          (fun τ _ => ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0).continuousAt.continuousWithinAt)
          (fun τ _ => ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0).hasDerivWithinAt)
          ht0 (fun τ _ => by simpa [Real.norm_eq_abs] using hbd τ) t ⟨hle, le_refl t⟩
      · push Not at hle
        have hr : ∀ τ, HasDerivAt (fun s => Φ (-s) v 0) (-V (Φ (-τ) v) 0) τ := fun τ => by
          simpa [Function.comp_def] using ((hasDerivAt_pi.mp (hflow.deriv v hv (-τ))) 0).comp τ (hasDerivAt_neg τ)
        simpa using eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (f := fun s => Φ (-s) v 0) (f' := fun τ => -V (Φ (-τ) v) 0) (K := C) (a := -t0) (b := -t)
          (fun τ _ => (hr τ).continuousAt.continuousWithinAt)
          (fun τ _ => (hr τ).hasDerivWithinAt)
          (by simp [ht0]) (fun τ _ => by simpa [Real.norm_eq_abs] using hbd (-τ)) (-t) ⟨by linarith, le_refl _⟩
    have hy_inv : ∀ t0 : ℝ, Φ t0 v 1 = 0 → ∀ t, Φ t v 1 = 0 := by
      intro t0 ht0 t
      let C : ℝ := k2 * M + k3
      have hbd : ∀ τ, |V (Φ τ v) 1| ≤ C * |Φ τ v 1| := fun τ => by
        rw [hVy _ (hflow.mem v hv τ), show k2 * Φ τ v 0 * Φ τ v 1 - k3 * Φ τ v 1 =
          (k2 * Φ τ v 0 - k3) * Φ τ v 1 by ring, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        calc |k2 * Φ τ v 0 - k3| ≤ |k2 * Φ τ v 0| + |k3| := abs_sub _ _
          _ = k2 * |Φ τ v 0| + k3 := by rw [abs_of_pos hk3, abs_mul, abs_of_pos hk2]
          _ ≤ k2 * M + k3 := by gcongr; exact hM _ (hflow.mem v hv τ) 0
      by_cases hle : t0 ≤ t
      · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (f := fun τ => Φ τ v 1) (f' := fun τ => V (Φ τ v) 1) (K := C) (a := t0) (b := t)
          (fun τ _ => ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 1).continuousAt.continuousWithinAt)
          (fun τ _ => ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 1).hasDerivWithinAt)
          ht0 (fun τ _ => by simpa [Real.norm_eq_abs] using hbd τ) t ⟨hle, le_refl t⟩
      · push Not at hle
        have hr : ∀ τ, HasDerivAt (fun s => Φ (-s) v 1) (-V (Φ (-τ) v) 1) τ := fun τ => by
          simpa [Function.comp_def] using ((hasDerivAt_pi.mp (hflow.deriv v hv (-τ))) 1).comp τ (hasDerivAt_neg τ)
        simpa using eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (f := fun s => Φ (-s) v 1) (f' := fun τ => -V (Φ (-τ) v) 1) (K := C) (a := -t0) (b := -t)
          (fun τ _ => (hr τ).continuousAt.continuousWithinAt)
          (fun τ _ => (hr τ).hasDerivWithinAt)
          (by simp [ht0]) (fun τ _ => by simpa [Real.norm_eq_abs] using hbd (-τ)) (-t) ⟨by linarith, le_refl _⟩
    rcases h0 with hx0 | hy0
    · have hxall : ∀ t, Φ t v 0 = 0 := hx_inv 0 (by rwa [hflow.zero v hv])
      have hy_exp : ∀ t, Φ t v 1 * Real.exp (k3 * t) = v 1 := by
        intro t
        have hd : ∀ τ, HasDerivAt (fun s => Φ s v 1 * Real.exp (k3 * s)) 0 τ := fun τ => by
          have h1 := (hasDerivAt_pi.mp (hflow.deriv v hv τ)) 1
          have h2 : HasDerivAt (fun s => Real.exp (k3 * s)) (k3 * Real.exp (k3 * τ)) τ := by
            simpa [mul_comm] using ((hasDerivAt_id τ).const_mul k3).exp
          have h12 := h1.fun_mul h2
          have h0 : V (Φ τ v) 1 * Real.exp (k3 * τ) + Φ τ v 1 * (k3 * Real.exp (k3 * τ)) = 0 := by
            rw [hVy _ (hflow.mem v hv τ), hxall τ]; ring
          rwa [h0] at h12
        have hconst := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt)
          (fun τ => (hd τ).deriv) t 0
        simpa [hflow.zero v hv] using hconst
      have hy0' : v 1 = 0 := by
        by_contra hne
        have hpos : 0 < v 1 := lt_of_le_of_ne (hflow.nonneg v hv 1) (Ne.symm hne)
        obtain ⟨t, ht⟩ := exists_nat_gt (Real.log ((M + 1) / v 1) / k3)
        have h1 : Φ (-(t : ℝ)) v 1 = v 1 * Real.exp (k3 * (t : ℝ)) := by
          have := hy_exp (-(t : ℝ))
          have hex : Real.exp (k3 * -(t : ℝ)) = (Real.exp (k3 * (t : ℝ)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hex, mul_inv_eq_iff_eq_mul₀ (Real.exp_pos _).ne'] at this
          exact this
        have h2 : (M + 1) / v 1 < Real.exp (k3 * (t : ℝ)) := by
          have : Real.log ((M + 1) / v 1) < (t : ℝ) * k3 := (div_lt_iff₀ hk3).mp ht
          exact (Real.log_lt_iff_lt_exp (by positivity)).mp (by linarith)
        have h3 : M + 1 < Φ (-(t : ℝ)) v 1 := by
          rw [h1]; exact (div_lt_iff₀ hpos).mp h2 |>.trans_eq (mul_comm _ _)
        have h4 : Φ (-(t : ℝ)) v 1 ≤ M := (le_abs_self _).trans (hM _ (hflow.mem v hv _) 1)
        linarith
      ext i; fin_cases i
      · exact hx0
      · exact hy0'
      · exact hz v hv
    · have hyall : ∀ t, Φ t v 1 = 0 := hy_inv 0 (by rwa [hflow.zero v hv])
      have hx_exp : ∀ t, Φ t v 0 * Real.exp (-k1 * t) = v 0 := by
        intro t
        have hd : ∀ τ, HasDerivAt (fun s => Φ s v 0 * Real.exp (-k1 * s)) 0 τ := fun τ => by
          have h1 := (hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0
          have h2 : HasDerivAt (fun s => Real.exp (-k1 * s)) (-k1 * Real.exp (-k1 * τ)) τ := by
            simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-k1)).exp
          have h12 := h1.fun_mul h2
          have h0 : V (Φ τ v) 0 * Real.exp (-k1 * τ) + Φ τ v 0 * (-k1 * Real.exp (-k1 * τ)) = 0 := by
            rw [hVx _ (hflow.mem v hv τ), hyall τ]; ring
          rwa [h0] at h12
        have hconst := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt)
          (fun τ => (hd τ).deriv) t 0
        simpa [hflow.zero v hv] using hconst
      have hx0' : v 0 = 0 := by
        by_contra hne
        have hpos : 0 < v 0 := lt_of_le_of_ne (hflow.nonneg v hv 0) (Ne.symm hne)
        obtain ⟨t, ht⟩ := exists_nat_gt (Real.log ((M + 1) / v 0) / k1)
        have h1 : Φ (t : ℝ) v 0 = v 0 * Real.exp (k1 * (t : ℝ)) := by
          have := hx_exp (t : ℝ)
          have hex : Real.exp (-k1 * (t : ℝ)) = (Real.exp (k1 * (t : ℝ)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hex, mul_inv_eq_iff_eq_mul₀ (Real.exp_pos _).ne'] at this
          exact this
        have h2 : (M + 1) / v 0 < Real.exp (k1 * (t : ℝ)) := by
          have : Real.log ((M + 1) / v 0) < (t : ℝ) * k1 := (div_lt_iff₀ hk1).mp ht
          exact (Real.log_lt_iff_lt_exp (by positivity)).mp (by linarith)
        have h3 : M + 1 < Φ (t : ℝ) v 0 := by
          rw [h1]; exact (div_lt_iff₀ hpos).mp h2 |>.trans_eq (mul_comm _ _)
        have h4 : Φ (t : ℝ) v 0 ≤ M := (le_abs_self _).trans (hM _ (hflow.mem v hv _) 0)
        linarith
      ext i; fin_cases i
      · exact hx0'
      · exact hy0
      · exact hz v hv
  -- Define `K⁺ = K \ {0}`; every `v ∈ K⁺` has `v 0 > 0 ∧ v 1 > 0` and stays in `K⁺`.
  let Kp : Set (Fin 3 → ℝ) := K \ {(0 : Fin 3 → ℝ)}
  have hKp_pos : ∀ v ∈ Kp, 0 < v 0 ∧ 0 < v 1 := fun v hv => by
    have hne : v ≠ 0 := hv.2
    exact ⟨lt_of_le_of_ne (hflow.nonneg v hv.1 0) (fun h => hne (haxis v hv.1 (Or.inl h.symm))),
      lt_of_le_of_ne (hflow.nonneg v hv.1 1) (fun h => hne (haxis v hv.1 (Or.inr h.symm)))⟩
  have hKp_mem : ∀ v ∈ Kp, ∀ t, Φ t v ∈ Kp := fun v hv t => by
    refine ⟨hflow.mem v hv.1 t, fun h0 => hv.2 ?_⟩
    have hback := flow_add hflow hlip hv.1 (-t) t
    rw [neg_add_cancel, hflow.zero v hv.1, h0] at hback
    -- Wait: `Φ (-t) 0 = 0` since `0 ∈ K` and `V 0 = 0`!
    have h0K : (0 : Fin 3 → ℝ) ∈ K := h0 ▸ hflow.mem v hv.1 t
    exact haxis v hv.1 (by
      -- Even simpler: if `Φ t v = 0`, then `Φ t v 0 = 0`, contradicting `haxis` at `Φ (-t)`?
      -- Wait: `haxis` only applied at `t=0`, so apply `haxis` to `Φ (-t) 0`?
      -- Just note `Φ t v = 0` implies `v = Φ (-t) 0` and `0` is an equilibrium!
      have hV0 : V 0 = 0 := by
        ext i; fin_cases i
        · simp [hVx 0 h0K]
        · simp [hVy 0 h0K]
        · have hd : HasDerivAt (fun τ => Φ τ 0 2) 0 0 := by
            have hEq : (fun τ => Φ τ 0 2) = fun _ => (0 : ℝ) := funext fun τ => hz _ (hflow.mem 0 h0K τ)
            rw [hEq]; exact hasDerivAt_const 0 0
          have hd' := (hasDerivAt_pi.mp (hflow.deriv 0 h0K 0)) 2
          rw [hflow.zero 0 h0K] at hd'
          exact hd'.unique hd
      have h0fix : Φ (-t) 0 = 0 := by
        have hderiv_c : ∀ s, HasDerivAt (fun _ : ℝ => (0 : Fin 3 → ℝ)) (V 0) s := fun s => by
          rw [hV0]; exact hasDerivAt_const s 0
        by_cases hnt : 0 ≤ -t
        · have h := dist_le_of_trajectories_ODE_of_mem
            (v := fun _ => V) (s := fun _ => K) (K := Lip)
            (f := fun s => Φ s 0) (g := fun _ => 0) (a := 0) (b := -t) (δ := 0)
            (fun _ _ => hlip)
            (fun s _ => (hflow.deriv 0 h0K s).continuousAt.continuousWithinAt)
            (fun s _ => (hflow.deriv 0 h0K s).hasDerivWithinAt)
            (fun s _ => hflow.mem 0 h0K s)
            continuousOn_const
            (fun s _ => (hderiv_c s).hasDerivWithinAt)
            (fun _ _ => h0K)
            (by simp [hflow.zero 0 h0K])
            (-t) ⟨hnt, le_refl _⟩
          simp only [zero_mul] at h; exact dist_le_zero.mp h
        · push Not at hnt
          have hlip_neg : LipschitzOnWith Lip (fun x => -V x) K := by
            rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
            intro x hx y hy; simpa [dist_neg_neg] using hlip x hx y hy
          have hdr : ∀ s, HasDerivAt (fun r => Φ (-r) 0) (-V (Φ (-s) 0)) s := fun s => by
            simpa [Function.comp_def] using (hflow.deriv 0 h0K (-s)).scomp s (hasDerivAt_neg s)
          have hdc : ∀ s, HasDerivAt (fun _ : ℝ => (0 : Fin 3 → ℝ)) (-V 0) s := fun s => by
            rw [hV0, neg_zero]; exact hasDerivAt_const s 0
          have h := dist_le_of_trajectories_ODE_of_mem
            (v := fun _ x => -V x) (s := fun _ => K) (K := Lip)
            (f := fun s => Φ (-s) 0) (g := fun _ => 0) (a := 0) (b := t) (δ := 0)
            (fun _ _ => hlip_neg)
            (fun s _ => (hdr s).continuousAt.continuousWithinAt)
            (fun s _ => (hdr s).hasDerivWithinAt)
            (fun s _ => hflow.mem 0 h0K (-s))
            continuousOn_const
            (fun s _ => (hdc s).hasDerivWithinAt)
            (fun _ _ => h0K)
            (by simp [hflow.zero 0 h0K])
            t ⟨by linarith, le_refl _⟩
          simp only [zero_mul] at h; exact dist_le_zero.mp h
      rw [h0fix] at hback; rw [hback]; left; rfl)
  -- Step 2: Conserved quantity `H(w) = k2*(w 0 + w 1) - k3*log(w 0) - k1*log(w 1)` on `Kp`!
  let H : (Fin 3 → ℝ) → ℝ := fun w => k2 * (w 0 + w 1) - k3 * Real.log (w 0) - k1 * Real.log (w 1)
  have hH_const : ∀ v ∈ Kp, ∀ t, H (Φ t v) = H v := by
    intro v hv t
    have hd : ∀ τ, HasDerivAt (fun s => H (Φ s v)) 0 τ := fun τ => by
      have hmem := hKp_mem v hv τ
      have hpos := hKp_pos _ hmem
      have hdx := (hasDerivAt_pi.mp (hflow.deriv v hv.1 τ)) 0
      have hdy := (hasDerivAt_pi.mp (hflow.deriv v hv.1 τ)) 1
      have h1 := (hdx.fun_add hdy).const_mul k2
      have h2 := (hdx.log hpos.1.ne').const_mul k3
      have h3 := (hdy.log hpos.2.ne').const_mul k1
      have h123 := (h1.fun_sub h2).fun_sub h3
      have h0 : k2 * (V (Φ τ v) 0 + V (Φ τ v) 1) - k3 * (V (Φ τ v) 0 / Φ τ v 0) -
          k1 * (V (Φ τ v) 1 / Φ τ v 1) = 0 := by
        rw [hVx _ hmem.1, hVy _ hmem.1]
        have hxne := hpos.1.ne'
        have hyne := hpos.2.ne'
        field_simp; ring
      rwa [h0] at h123
    have h0 := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) t 0
    simpa [hflow.zero v hv.1] using h0
  -- Step 3: Uniform upper bound `H v ≤ Hmax` on `Kp`, forcing `∃ δ > 0, ∀ v ∈ Kp, δ ≤ v 0 ∧ δ ≤ v 1`!
  let Hmax : ℝ := k2 * (M + ys) - k3 * Real.log xs - k1 * Real.log ys
  have hH_le : ∀ v ∈ Kp, H v ≤ Hmax := by
    intro v hv
    -- Show `∃ s, xs ≤ Φ s v 0 ∧ Φ s v 1 = ys` (or `v = ![xs, ys, 0]`)!
    -- Wait: if `∀ t, Φ t v 0 ≤ xs` and `∀ t, ys ≤ Φ t v 1`, then `x` is decreasing and `y` is decreasing,
    -- wait: if `x(0) ≤ xs`, either `x` eventually exceeds `xs`, OR `x(t) ≤ xs` for all `t ≥ 0`!
    have hex_ge : ∃ t1 : ℝ, xs ≤ Φ t1 v 0 := by
      by_contra hlt; push Not at hlt
      -- `Φ t v 0 < xs` for all `t`, so `y'(t) < 0` for all `t`!
      have hy_dec : Antitone (fun t => Φ t v 1) :=
        antitone_of_deriv_nonpos (fun t => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 t)) 1).differentiableAt)
          fun t => by
            rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 t)) 1).deriv, hVy' _ (hflow.mem v hv.1 t)]
            have hpos := (hKp_pos _ (hKp_mem v hv t)).2
            have hlt_t := hlt t
            have hprod : 0 < k2 * Φ t v 1 := mul_pos hk2 hpos
            nlinarith
      -- Look at `t ≥ 0`: `y` is antitone and bounded below by `0`, so `lim_{t→∞} y(t) = Ly` exists!
      -- Even simpler: if `∃ t0, Φ t0 v 1 ≤ ys / 2`, then for `t ≥ t0`, `x'(t) ≥ (k2 * ys / 2) * x(t)`, unbounded!
      by_cases hsmall : ∃ t0 : ℝ, Φ t0 v 1 ≤ ys / 2
      · obtain ⟨t0, ht0⟩ := hsmall
        have hx_grow : ∀ t ≥ t0, Φ t0 v 0 * Real.exp ((k2 * ys / 2) * (t - t0)) ≤ Φ t v 0 := by
          intro t ht
          have hmono : MonotoneOn (fun s => Φ s v 0 * Real.exp (-(k2 * ys / 2) * (s - t0))) (Ici t0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici t0)
              (fun s _ => ContinuousAt.continuousWithinAt (by
                exact ((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 0).continuousAt.mul (by fun_prop)))
              (fun s _ => DifferentiableAt.differentiableWithinAt (by
                exact ((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 0).differentiableAt.mul (by fun_prop)))
              fun s hs => ?_
            have hs0 : t0 ≤ s := le_of_lt (by simpa using hs)
            have hd : HasDerivAt (fun r => Φ r v 0 * Real.exp (-(k2 * ys / 2) * (r - t0)))
                (V (Φ s v) 0 * Real.exp (-(k2 * ys / 2) * (s - t0)) +
                  Φ s v 0 * (-(k2 * ys / 2) * Real.exp (-(k2 * ys / 2) * (s - t0)))) s := by
              have h1 := (hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 0
              have h2 : HasDerivAt (fun r => Real.exp (-(k2 * ys / 2) * (r - t0)))
                  (-(k2 * ys / 2) * Real.exp (-(k2 * ys / 2) * (s - t0))) s := by
                simpa [mul_comm] using (((hasDerivAt_id s).sub_const t0).const_mul (-(k2 * ys / 2))).exp
              exact h1.mul h2
            rw [hd.deriv, hVx' _ (hflow.mem v hv.1 s)]
            have hy_le : Φ s v 1 ≤ ys / 2 := (hy_dec hs0).trans ht0
            have hxp : 0 < Φ s v 0 := (hKp_pos _ (hKp_mem v hv s)).1
            have hexp : 0 < Real.exp (-(k2 * ys / 2) * (s - t0)) := Real.exp_pos _
            have hfac : k2 * Φ s v 0 * (ys - Φ s v 1) * Real.exp (-(k2 * ys / 2) * (s - t0)) +
                Φ s v 0 * (-(k2 * ys / 2) * Real.exp (-(k2 * ys / 2) * (s - t0))) =
                k2 * Φ s v 0 * (ys / 2 - Φ s v 1) * Real.exp (-(k2 * ys / 2) * (s - t0)) := by ring
            rw [hfac]; positivity
          have h1 := hmono (le_refl t0) ht ht
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h1
          have hex : Real.exp (-(k2 * ys / 2) * (t - t0)) =
              (Real.exp ((k2 * ys / 2) * (t - t0)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
          rw [hex] at h1
          exact (le_mul_inv_iff₀ (Real.exp_pos _)).mp h1
        have hxp0 : 0 < Φ t0 v 0 := (hKp_pos _ (hKp_mem v hv t0)).1
        obtain ⟨n, hn⟩ := exists_nat_gt (Real.log ((xs + 1) / Φ t0 v 0) / (k2 * ys / 2))
        have hgt := hx_grow (t0 + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h2 : (xs + 1) / Φ t0 v 0 < Real.exp ((k2 * ys / 2) * (n : ℝ)) := by
          have hk2ys : 0 < k2 * ys / 2 := by positivity
          have : Real.log ((xs + 1) / Φ t0 v 0) < (n : ℝ) * (k2 * ys / 2) := (div_lt_iff₀ hk2ys).mp hn
          exact (Real.log_lt_iff_lt_exp (by positivity)).mp (by linarith)
        have h3 : xs + 1 < Φ t0 v 0 * Real.exp ((k2 * ys / 2) * (n : ℝ)) := by
          exact ((div_lt_iff₀ hxp0).mp h2).trans_eq (mul_comm _ _)
        rw [add_sub_cancel_left] at hgt
        linarith [hlt (t0 + (n : ℝ))]
      · push Not at hsmall
        -- `ys / 2 < Φ t v 1` for all `t`, AND `x(t) < xs` for all `t`!
        -- Wait: look at `x'(t)` when `y(t) ≥ ys` vs `ys / 2 < y(t) < ys`!
        -- Actually, since `y(t)` is antitone and bounded below by `ys / 2`, look at `y'(t)` at `t → -∞`?
        -- No, even simpler: `x(t)` is bounded by `xs`, and if `∀ t, y(t) > ys / 2`,
        -- then for `t ≤ 0`, `y(t) ≥ y(0)`... wait: `y(t)` decreases from `y(-T)` to `y(0)`,
        -- so `M ≥ y(-T) - y(0) = ∫_{-T}^0 k2 y(s) (xs - x(s)) ds`, while `x(t) < xs`!
        -- Better: look at `x(t)` for `t ≥ 0` when `y(t) > ys/2`:
        -- Either `∃ t0, Φ t0 v 1 ≤ ys`, OR `∀ t, ys < Φ t v 1`!
        by_cases hge_ys : ∀ t : ℝ, ys < Φ t v 1
        · -- `x'(t) < 0` for ALL `t`, so `x(t)` is strictly decreasing on `ℝ`, hence for `t ≥ 0`,
          -- `x(t) ≤ x(0) < xs`, so `xs - x(t) ≥ xs - x(0) > 0`!
          -- Then `y'(t) ≤ -k2 * (ys / 2) * (xs - x(0))` for all `t ≥ 0`, so `y(t) → -∞`, contradiction!
          have hx_dec : Antitone (fun t => Φ t v 0) :=
            antitone_of_deriv_nonpos (fun t => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 t)) 0).differentiableAt)
              fun t => by
                rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 t)) 0).deriv, hVx' _ (hflow.mem v hv.1 t)]
                have hxp := (hKp_pos _ (hKp_mem v hv t)).1
                have hgt_t := hge_ys t
                have hprod : 0 < k2 * Φ t v 0 := mul_pos hk2 hxp
                nlinarith
          set gap : ℝ := k2 * (ys / 2) * (xs - v 0)
          have hgap : 0 < gap := by
            have : v 0 < xs := by simpa [hflow.zero v hv.1] using hlt 0
            positivity
          have hy_drop : ∀ t ≥ 0, Φ t v 1 ≤ v 1 - gap * t := by
            intro t ht
            have hanti : AntitoneOn (fun s => Φ s v 1 + gap * s) (Ici 0) :=
              antitoneOn_of_deriv_nonpos (convex_Ici 0)
                (fun s _ => ContinuousAt.continuousWithinAt
                  (((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1).continuousAt.add (by fun_prop)))
                (fun s _ => DifferentiableAt.differentiableWithinAt
                  (((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1).differentiableAt.add (by fun_prop)))
                fun s hs => by
                  have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
                  have hd : HasDerivAt (fun r => Φ r v 1 + gap * r) (V (Φ s v) 1 + gap) s := by
                    have h1 := ((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1).fun_add
                      ((hasDerivAt_id s).const_mul gap)
                    simpa using h1
                  rw [hd.deriv, hVy' _ (hflow.mem v hv.1 s)]
                  have hx_le : Φ s v 0 ≤ v 0 := by simpa [hflow.zero v hv.1] using hx_dec hs0
                  have hy_ge : ys / 2 < Φ s v 1 := hsmall s
                  have hdx : Φ s v 0 - xs ≤ v 0 - xs := by linarith
                  have hlt0 : v 0 < xs := by simpa [hflow.zero v hv.1] using hlt 0
                  have hk2y : k2 * (ys / 2) ≤ k2 * Φ s v 1 :=
                    mul_le_mul_of_nonneg_left (le_of_lt hy_ge) (le_of_lt hk2)
                  have h1 : k2 * Φ s v 1 * (Φ s v 0 - xs) ≤ k2 * Φ s v 1 * (v 0 - xs) :=
                    mul_le_mul_of_nonneg_left hdx (le_of_lt (mul_pos hk2 (lt_trans (by positivity) hy_ge)))
                  have h2 : k2 * Φ s v 1 * (v 0 - xs) ≤ k2 * (ys / 2) * (v 0 - xs) :=
                    mul_le_mul_of_nonpos_right hk2y (by linarith)
                  simp only [gap]; linarith
            have := hanti (Set.mem_Ici.mpr (le_refl 0)) ht ht
            dsimp only at this
            simp only [hflow.zero v hv.1, mul_zero, add_zero] at this
            linarith
          have := hy_drop ((v 1 + 1) / gap) (div_nonneg (by linarith [hflow.nonneg v hv.1 1]) (le_of_lt hgap))
          have hcalc : gap * ((v 1 + 1) / gap) = v 1 + 1 := mul_div_cancel₀ _ hgap.ne'
          rw [hcalc] at this
          linarith [hflow.nonneg _ (hflow.mem v hv.1 ((v 1 + 1) / gap)) 1]
        · push Not at hge_ys
          obtain ⟨t0, ht0⟩ := hge_ys
          -- For all `t ≥ t0`, `ys / 2 < Φ t v 1 ≤ ys`, so `x'(t) ≥ 0` on `[t0, ∞)`.
          -- Look at `t0 + 1`: since `Φ t0 v 0 < xs` and `Φ t0 v 1 > 0`, `y'(t0) < 0` so `Φ (t0+1) v 1 < Φ t0 v 1 ≤ ys`!
          have hy_lt_ys : Φ (t0 + 1) v 1 < ys := by
            have hstrict : StrictAntiOn (fun t => Φ t v 1) (Icc t0 (t0 + 1)) :=
              strictAntiOn_of_deriv_neg (convex_Icc t0 (t0 + 1))
                (continuous_iff_continuousAt.mpr fun t =>
                  ((hasDerivAt_pi.mp (hflow.deriv v hv.1 t)) 1).continuousAt).continuousOn
                fun t _ => by
                  rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 t)) 1).deriv, hVy' _ (hflow.mem v hv.1 t)]
                  have hyp := (hKp_pos _ (hKp_mem v hv t)).2
                  have hlt_t := hlt t
                  have hprod : 0 < k2 * Φ t v 1 := mul_pos hk2 hyp
                  nlinarith
            exact (hstrict ⟨le_refl t0, by linarith⟩ ⟨by linarith, le_refl (t0 + 1)⟩ (by linarith)).trans_le ht0
          set c_rate : ℝ := k2 * (ys - Φ (t0 + 1) v 1)
          have hc_pos : 0 < c_rate := by simp only [c_rate]; nlinarith
          have hx_grow : ∀ t ≥ t0 + 1, Φ (t0 + 1) v 0 * Real.exp (c_rate * (t - (t0 + 1))) ≤ Φ t v 0 := by
            intro t ht
            have hmono : MonotoneOn (fun s => Φ s v 0 * Real.exp (-c_rate * (s - (t0 + 1)))) (Ici (t0 + 1)) := by
              refine monotoneOn_of_deriv_nonneg (convex_Ici (t0 + 1))
                (fun s _ => ContinuousAt.continuousWithinAt
                  (((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 0).continuousAt.mul (by fun_prop)))
                (fun s _ => DifferentiableAt.differentiableWithinAt
                  (((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 0).differentiableAt.mul (by fun_prop)))
                fun s hs => ?_
              have hs0 : t0 + 1 ≤ s := le_of_lt (by simpa using hs)
              have hd : HasDerivAt (fun r => Φ r v 0 * Real.exp (-c_rate * (r - (t0 + 1))))
                  (V (Φ s v) 0 * Real.exp (-c_rate * (s - (t0 + 1))) +
                    Φ s v 0 * (-c_rate * Real.exp (-c_rate * (s - (t0 + 1))))) s := by
                have h1 := (hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 0
                have h2 : HasDerivAt (fun r => Real.exp (-c_rate * (r - (t0 + 1))))
                    (-c_rate * Real.exp (-c_rate * (s - (t0 + 1)))) s := by
                  simpa [mul_comm] using (((hasDerivAt_id s).sub_const (t0 + 1)).const_mul (-c_rate)).exp
                exact h1.mul h2
              rw [hd.deriv, hVx' _ (hflow.mem v hv.1 s)]
              have hy_le : Φ s v 1 ≤ Φ (t0 + 1) v 1 := hy_dec hs0
              have hxp : 0 < Φ s v 0 := (hKp_pos _ (hKp_mem v hv s)).1
              have hexp : 0 < Real.exp (-c_rate * (s - (t0 + 1))) := Real.exp_pos _
              simp only [c_rate]
              have hfac : k2 * Φ s v 0 * (ys - Φ s v 1) * Real.exp (-(k2 * (ys - Φ (t0 + 1) v 1)) * (s - (t0 + 1))) +
                  Φ s v 0 * (-(k2 * (ys - Φ (t0 + 1) v 1)) * Real.exp (-(k2 * (ys - Φ (t0 + 1) v 1)) * (s - (t0 + 1)))) =
                  k2 * Φ s v 0 * (Φ (t0 + 1) v 1 - Φ s v 1) * Real.exp (-(k2 * (ys - Φ (t0 + 1) v 1)) * (s - (t0 + 1))) := by ring
              rw [hfac]
              exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hk2) (le_of_lt hxp)) (sub_nonneg.mpr hy_le))
                (le_of_lt (Real.exp_pos _))
            have h1 := hmono (le_refl (t0 + 1)) ht ht
            simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h1
            have hex : Real.exp (-c_rate * (t - (t0 + 1))) = (Real.exp (c_rate * (t - (t0 + 1))))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
            rw [hex] at h1
            exact (le_mul_inv_iff₀ (Real.exp_pos _)).mp h1
          have hxp0 : 0 < Φ (t0 + 1) v 0 := (hKp_pos _ (hKp_mem v hv (t0 + 1))).1
          obtain ⟨n, hn⟩ := exists_nat_gt (Real.log ((xs + 1) / Φ (t0 + 1) v 0) / c_rate)
          have hgt := hx_grow (t0 + 1 + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have h2 : (xs + 1) / Φ (t0 + 1) v 0 < Real.exp (c_rate * (n : ℝ)) := by
            have : Real.log ((xs + 1) / Φ (t0 + 1) v 0) < (n : ℝ) * c_rate := (div_lt_iff₀ hc_pos).mp hn
            exact (Real.log_lt_iff_lt_exp (by positivity)).mp (by linarith)
          have h3 : xs + 1 < Φ (t0 + 1) v 0 * Real.exp (c_rate * (n : ℝ)) :=
            ((div_lt_iff₀ hxp0).mp h2).trans_eq (mul_comm _ _)
          rw [add_sub_cancel_left] at hgt
          linarith [hlt (t0 + 1 + (n : ℝ))]
    -- Now from `t1` with `xs ≤ Φ t1 v 0`, find `s` with `xs ≤ Φ s v 0 ∧ Φ s v 1 = ys`!
    obtain ⟨t1, ht1⟩ := hex_ge
    -- Case A: `Φ t1 v 1 = ys`: already done!
    -- Case B: `Φ t1 v 1 < ys`: going forward from `t1`, while `y < ys`, `x' > 0` so `x ≥ xs` (strictly `> xs` after `t1`),
    --         so `y` grows exponentially until `y(s) = ys` with `x(s) ≥ xs`!
    -- Case C: `Φ t1 v 1 > ys`: going BACKWARD from `t1`, `x` increases and `y` decreases until `y(s) = ys` with `x(s) ≥ xs`!
    have hex_hit : ∃ s : ℝ, xs ≤ Φ s v 0 ∧ Φ s v 1 = ys := by
      rcases lt_trichotomy (Φ t1 v 1) ys with hlt | heq | hgt
      · -- `Φ t1 v 1 < ys`: must hit `y = ys` at some `s > t1` while `x ≥ xs`!
        by_contra hno; push Not at hno
        -- First show `∀ t ≥ t1, Φ t v 1 < ys ∧ xs ≤ Φ t v 0`!
        have hstay : ∀ t ≥ t1, Φ t v 1 < ys ∧ xs ≤ Φ t v 0 := by
          intro t ht
          -- If `y` ever reached `≥ ys` at some `t ≥ t1`, let `s = sInf {r ≥ t1 | ys ≤ Φ r v 1}`!
          have hno_y : ∀ r ≥ t1, Φ r v 1 < ys := by
            by_contra hhit; push Not at hhit
            let Sh := {r : ℝ | t1 ≤ r ∧ ys ≤ Φ r v 1}
            have hSh_nemp : Sh.Nonempty := hhit
            have hSh_closed : IsClosed Sh := isClosed_Ici.inter (isClosed_Ici.preimage
              (continuous_iff_continuousAt.mpr fun r => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 1).continuousAt))
            have hSh_bdd : BddBelow Sh := ⟨t1, fun r hr => hr.1⟩
            set s0 := sInf Sh
            have hs0_mem : s0 ∈ Sh := hSh_closed.csInf_mem hSh_nemp hSh_bdd
            have hs0_gt : t1 < s0 := lt_of_le_of_ne hs0_mem.1 (fun h => by linarith [h ▸ hs0_mem.2])
            have hy_lt_before : ∀ r ∈ Ico t1 s0, Φ r v 1 < ys := fun r hr =>
              not_le.mp fun hge => not_lt.mpr (csInf_le hSh_bdd ⟨hr.1, hge⟩) hr.2
            have hy_s0 : Φ s0 v 1 = ys := by
              refine le_antisymm ?_ hs0_mem.2
              by_contra hgt'; push Not at hgt'
              have hcont := ((hasDerivAt_pi.mp (hflow.deriv v hv.1 s0)) 1).continuousAt
              obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (Φ s0 v 1 - ys) (by linarith)
              let r := max t1 (s0 - δ / 2)
              have hr_Ico : r ∈ Ico t1 s0 := ⟨le_max_left _ _, max_lt hs0_gt (by linarith)⟩
              have hdist : dist r s0 < δ := by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right t1 (s0 - δ / 2), hr_Ico.2]
              have h1 := hδ hdist
              rw [Real.dist_eq, abs_lt] at h1
              linarith [hy_lt_before r hr_Ico, h1.1]
            have hx_inc : MonotoneOn (fun r => Φ r v 0) (Icc t1 s0) :=
              monotoneOn_of_deriv_nonneg (convex_Icc t1 s0)
                (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).continuousAt.continuousWithinAt)
                (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).differentiableAt.differentiableWithinAt)
                fun r hr => by
                  rw [interior_Icc] at hr
                  rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).deriv, hVx' _ (hflow.mem v hv.1 r)]
                  have hxp := (hKp_pos _ (hKp_mem v hv r)).1
                  have hylt := hy_lt_before r ⟨le_of_lt hr.1, hr.2⟩
                  have hprod : 0 < k2 * Φ r v 0 := mul_pos hk2 hxp
                  nlinarith
            have hxs0 : xs ≤ Φ s0 v 0 := ht1.trans (hx_inc ⟨le_refl t1, le_of_lt hs0_gt⟩ ⟨le_of_lt hs0_gt, le_refl s0⟩ (le_of_lt hs0_gt))
            exact hno s0 hxs0 hy_s0
          have hx_inc : MonotoneOn (fun r => Φ r v 0) (Ici t1) :=
            monotoneOn_of_deriv_nonneg (convex_Ici t1)
              (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).continuousAt.continuousWithinAt)
              (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).differentiableAt.differentiableWithinAt)
              fun r hr => by
                rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).deriv, hVx' _ (hflow.mem v hv.1 r)]
                have hxp := (hKp_pos _ (hKp_mem v hv r)).1
                have hylt := hno_y r (le_of_lt (by simpa using hr))
                have hprod : 0 < k2 * Φ r v 0 := mul_pos hk2 hxp
                nlinarith
          exact ⟨hno_y t ht, ht1.trans (hx_inc (Set.mem_Ici.mpr (le_refl t1)) ht ht)⟩
        -- Since `Φ t1 v 1 < ys`, `x` strictly increases on `[t1, ∞)`, so `Φ (t1 + 1) v 0 > xs`,
        -- hence `y` grows exponentially on `[t1 + 1, ∞)` and exceeds `ys`, contradiction!
        have hx_gt : xs < Φ (t1 + 1) v 0 := by
          have hst : StrictMonoOn (fun r => Φ r v 0) (Ici t1) :=
            strictMonoOn_of_deriv_pos (convex_Ici t1)
              (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).continuousAt.continuousWithinAt)
              fun r hr => by
                rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).deriv, hVx' _ (hflow.mem v hv.1 r)]
                have hxp := (hKp_pos _ (hKp_mem v hv r)).1
                have hylt := (hstay r (le_of_lt (by simpa using hr))).1
                have hprod : 0 < k2 * Φ r v 0 := mul_pos hk2 hxp
                nlinarith
          exact lt_of_le_of_lt ht1 (hst (Set.mem_Ici.mpr (le_refl t1)) (Set.mem_Ici.mpr (by linarith)) (by linarith))
        set r_y : ℝ := k2 * (Φ (t1 + 1) v 0 - xs)
        have hry_pos : 0 < r_y := by simp only [r_y]; nlinarith
        have hy_grow : ∀ t ≥ t1 + 1, Φ (t1 + 1) v 1 * Real.exp (r_y * (t - (t1 + 1))) ≤ Φ t v 1 := by
          intro t ht
          have hmo : MonotoneOn (fun s => Φ s v 1 * Real.exp (-r_y * (s - (t1 + 1)))) (Ici (t1 + 1)) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici (t1 + 1))
              (fun s _ => ContinuousAt.continuousWithinAt
                (((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1).continuousAt.mul (by fun_prop)))
              (fun s _ => DifferentiableAt.differentiableWithinAt
                (((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1).differentiableAt.mul (by fun_prop)))
              fun s hs => ?_
            have hs1 : t1 + 1 ≤ s := le_of_lt (by simpa using hs)
            have hd : HasDerivAt (fun r => Φ r v 1 * Real.exp (-r_y * (r - (t1 + 1))))
                (V (Φ s v) 1 * Real.exp (-r_y * (s - (t1 + 1))) +
                  Φ s v 1 * (-r_y * Real.exp (-r_y * (s - (t1 + 1))))) s := by
              have h1 := (hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1
              have h2 : HasDerivAt (fun r => Real.exp (-r_y * (r - (t1 + 1))))
                  (-r_y * Real.exp (-r_y * (s - (t1 + 1)))) s := by
                simpa [mul_comm] using (((hasDerivAt_id s).sub_const (t1 + 1)).const_mul (-r_y)).exp
              exact h1.mul h2
            rw [hd.deriv, hVy' _ (hflow.mem v hv.1 s)]
            have hx_inc : Φ (t1 + 1) v 0 ≤ Φ s v 0 := by
              have hmono : MonotoneOn (fun r => Φ r v 0) (Ici t1) :=
                monotoneOn_of_deriv_nonneg (convex_Ici t1)
                  (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).continuousAt.continuousWithinAt)
                  (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).differentiableAt.differentiableWithinAt)
                  fun r hr => by
                    rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).deriv, hVx' _ (hflow.mem v hv.1 r)]
                    have hxp := (hKp_pos _ (hKp_mem v hv r)).1
                    have hylt := (hstay r (le_of_lt (by simpa using hr))).1
                    have hprod : 0 < k2 * Φ r v 0 := mul_pos hk2 hxp
                    nlinarith
              exact hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hs1
            have hyp := (hKp_pos _ (hKp_mem v hv s)).2
            have hexp := Real.exp_pos (-r_y * (s - (t1 + 1)))
            simp only [r_y]
            have hfac : k2 * Φ s v 1 * (Φ s v 0 - xs) * Real.exp (-(k2 * (Φ (t1 + 1) v 0 - xs)) * (s - (t1 + 1))) +
                Φ s v 1 * (-(k2 * (Φ (t1 + 1) v 0 - xs)) * Real.exp (-(k2 * (Φ (t1 + 1) v 0 - xs)) * (s - (t1 + 1)))) =
                k2 * Φ s v 1 * (Φ s v 0 - Φ (t1 + 1) v 0) * Real.exp (-(k2 * (Φ (t1 + 1) v 0 - xs)) * (s - (t1 + 1))) := by ring
            rw [hfac]
            exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hk2) (le_of_lt hyp)) (sub_nonneg.mpr hx_inc))
              (le_of_lt (Real.exp_pos _))
          have h1 := hmo (le_refl (t1 + 1)) ht ht
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h1
          have hex : Real.exp (-r_y * (t - (t1 + 1))) = (Real.exp (r_y * (t - (t1 + 1))))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [hex] at h1
          exact (le_mul_inv_iff₀ (Real.exp_pos _)).mp h1
        have hyp1 := (hKp_pos _ (hKp_mem v hv (t1 + 1))).2
        obtain ⟨n, hn⟩ := exists_nat_gt (Real.log ((ys + 1) / Φ (t1 + 1) v 1) / r_y)
        have hgt' := hy_grow (t1 + 1 + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h2 : (ys + 1) / Φ (t1 + 1) v 1 < Real.exp (r_y * (n : ℝ)) := by
          have : Real.log ((ys + 1) / Φ (t1 + 1) v 1) < (n : ℝ) * r_y := (div_lt_iff₀ hry_pos).mp hn
          exact (Real.log_lt_iff_lt_exp (by positivity)).mp (by linarith)
        have h3 : ys + 1 < Φ (t1 + 1) v 1 * Real.exp (r_y * (n : ℝ)) :=
          ((div_lt_iff₀ hyp1).mp h2).trans_eq (mul_comm _ _)
        rw [add_sub_cancel_left] at hgt'
        linarith [(hstay (t1 + 1 + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1]
      · exact ⟨t1, ht1, heq⟩
      · -- `Φ t1 v 1 > ys`: going BACKWARD from `t1`, `x` increases and `y` decreases to `ys`!
        by_contra hno; push Not at hno
        have hstay : ∀ t ≤ t1, ys < Φ t v 1 ∧ xs ≤ Φ t v 0 := by
          intro t ht
          have hno_y : ∀ r ≤ t1, ys < Φ r v 1 := by
            by_contra hhit; push Not at hhit
            let Sh := {r : ℝ | r ≤ t1 ∧ Φ r v 1 ≤ ys}
            have hSh_nemp : Sh.Nonempty := hhit
            have hSh_closed : IsClosed Sh := isClosed_Iic.inter (isClosed_Iic.preimage
              (continuous_iff_continuousAt.mpr fun r => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 1).continuousAt))
            have hSh_bdd : BddAbove Sh := ⟨t1, fun r hr => hr.1⟩
            set s0 := sSup Sh
            have hs0_mem : s0 ∈ Sh := hSh_closed.csSup_mem hSh_nemp hSh_bdd
            have hs0_lt : s0 < t1 := lt_of_le_of_ne hs0_mem.1 (fun h => by linarith [h ▸ hs0_mem.2])
            have hy_gt_after : ∀ r ∈ Ioc s0 t1, ys < Φ r v 1 := fun r hr =>
              not_le.mp fun hle => not_lt.mpr (le_csSup hSh_bdd ⟨hr.2, hle⟩) hr.1
            have hy_s0 : Φ s0 v 1 = ys := by
              refine le_antisymm hs0_mem.2 ?_
              by_contra hlt'; push Not at hlt'
              have hcont := ((hasDerivAt_pi.mp (hflow.deriv v hv.1 s0)) 1).continuousAt
              obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ys - Φ s0 v 1) (by linarith)
              let r := min t1 (s0 + δ / 2)
              have hr_Ioc : r ∈ Ioc s0 t1 := ⟨lt_min hs0_lt (by linarith), min_le_left _ _⟩
              have hdist : dist r s0 < δ := by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right t1 (s0 + δ / 2), hr_Ioc.1]
              have h1 := hδ hdist
              rw [Real.dist_eq, abs_lt] at h1
              linarith [hy_gt_after r hr_Ioc, h1.2]
            have hx_dec : AntitoneOn (fun r => Φ r v 0) (Icc s0 t1) :=
              antitoneOn_of_deriv_nonpos (convex_Icc s0 t1)
                (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).continuousAt.continuousWithinAt)
                (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).differentiableAt.differentiableWithinAt)
                fun r hr => by
                  rw [interior_Icc] at hr
                  rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).deriv, hVx' _ (hflow.mem v hv.1 r)]
                  have hxp := (hKp_pos _ (hKp_mem v hv r)).1
                  have hygt := hy_gt_after r ⟨hr.1, le_of_lt hr.2⟩
                  have hprod : 0 < k2 * Φ r v 0 := mul_pos hk2 hxp
                  nlinarith
            have hxs0 : xs ≤ Φ s0 v 0 := ht1.trans (hx_dec ⟨le_refl s0, le_of_lt hs0_lt⟩ ⟨le_of_lt hs0_lt, le_refl t1⟩ (le_of_lt hs0_lt))
            exact hno s0 hxs0 hy_s0
          have hx_dec : AntitoneOn (fun r => Φ r v 0) (Iic t1) :=
            antitoneOn_of_deriv_nonpos (convex_Iic t1)
              (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).continuousAt.continuousWithinAt)
              (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).differentiableAt.differentiableWithinAt)
              fun r hr => by
                rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).deriv, hVx' _ (hflow.mem v hv.1 r)]
                have hxp := (hKp_pos _ (hKp_mem v hv r)).1
                have hygt := hno_y r (le_of_lt (by simpa using hr))
                have hprod : 0 < k2 * Φ r v 0 := mul_pos hk2 hxp
                nlinarith
          exact ⟨hno_y t ht, ht1.trans (hx_dec ht (Set.mem_Iic.mpr (le_refl t1)) ht)⟩
        have hx_gt : xs < Φ (t1 - 1) v 0 := by
          have hst : StrictAntiOn (fun r => Φ r v 0) (Iic t1) :=
            strictAntiOn_of_deriv_neg (convex_Iic t1)
              (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).continuousAt.continuousWithinAt)
              fun r hr => by
                rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).deriv, hVx' _ (hflow.mem v hv.1 r)]
                have hxp := (hKp_pos _ (hKp_mem v hv r)).1
                have hygt := (hstay r (le_of_lt (by simpa using hr))).1
                have hprod : 0 < k2 * Φ r v 0 := mul_pos hk2 hxp
                nlinarith
          exact lt_of_le_of_lt ht1 (hst (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (le_refl t1)) (by linarith))
        set gap : ℝ := k2 * ys * (Φ (t1 - 1) v 0 - xs)
        have hgap : 0 < gap := by
          have hsub : 0 < Φ (t1 - 1) v 0 - xs := sub_pos.mpr hx_gt
          simp only [gap]; positivity
        have hy_drop : ∀ t ≤ t1 - 1, Φ t v 1 ≤ Φ (t1 - 1) v 1 - gap * ((t1 - 1) - t) := by
          intro t ht
          have hmo : MonotoneOn (fun s => Φ s v 1 - gap * s) (Iic (t1 - 1)) :=
            monotoneOn_of_deriv_nonneg (convex_Iic (t1 - 1))
              (fun s _ => ContinuousAt.continuousWithinAt
                (((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1).continuousAt.sub (by fun_prop)))
              (fun s _ => DifferentiableAt.differentiableWithinAt
                (((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1).differentiableAt.sub (by fun_prop)))
              fun s hs => by
                have hs1 : s ≤ t1 - 1 := le_of_lt (by simpa using hs)
                have hd : HasDerivAt (fun r => Φ r v 1 - gap * r) (V (Φ s v) 1 - gap) s := by
                  have h1 := ((hasDerivAt_pi.mp (hflow.deriv v hv.1 s)) 1).fun_sub
                    ((hasDerivAt_id s).const_mul gap)
                  simpa using h1
                rw [hd.deriv, hVy' _ (hflow.mem v hv.1 s)]
                have hx_ge : Φ (t1 - 1) v 0 ≤ Φ s v 0 := by
                  have hdec : AntitoneOn (fun r => Φ r v 0) (Iic t1) :=
                    antitoneOn_of_deriv_nonpos (convex_Iic t1)
                      (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).continuousAt.continuousWithinAt)
                      (fun r _ => ((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).differentiableAt.differentiableWithinAt)
                      fun r hr => by
                        rw [((hasDerivAt_pi.mp (hflow.deriv v hv.1 r)) 0).deriv, hVx' _ (hflow.mem v hv.1 r)]
                        have hxp := (hKp_pos _ (hKp_mem v hv r)).1
                        have hygt := (hstay r (le_of_lt (by simpa using hr))).1
                        have hprod : 0 < k2 * Φ r v 0 := mul_pos hk2 hxp
                        nlinarith
                  exact hdec (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (by linarith)) hs1
                have hygt := (hstay s (by linarith)).1
                have hpos1 : 0 < Φ (t1 - 1) v 0 - xs := sub_pos.mpr hx_gt
                have h1 : k2 * ys * (Φ (t1 - 1) v 0 - xs) ≤ k2 * Φ s v 1 * (Φ (t1 - 1) v 0 - xs) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hygt) (le_of_lt hk2)) (le_of_lt hpos1)
                have h2 : k2 * Φ s v 1 * (Φ (t1 - 1) v 0 - xs) ≤ k2 * Φ s v 1 * (Φ s v 0 - xs) :=
                  mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (mul_pos hk2 (lt_trans hys hygt)))
                simp only [gap]; linarith
          have := hmo ht (Set.mem_Iic.mpr (le_refl _)) ht
          dsimp only at this; linarith
        set t2 := (t1 - 1) - (Φ (t1 - 1) v 1 + 1) / gap
        have ht2_le : t2 ≤ t1 - 1 := by
          have : 0 ≤ (Φ (t1 - 1) v 1 + 1) / gap := div_nonneg (by linarith [hflow.nonneg _ (hflow.mem v hv.1 (t1 - 1)) 1]) (le_of_lt hgap)
          simp only [t2]; linarith
        have hdrop := hy_drop t2 ht2_le
        have hcalc : gap * ((t1 - 1) - t2) = Φ (t1 - 1) v 1 + 1 := by
          simp only [t2, sub_sub_cancel]; exact mul_div_cancel₀ _ hgap.ne'
        rw [hcalc] at hdrop
        linarith [hflow.nonneg _ (hflow.mem v hv.1 t2) 1]
    obtain ⟨s, hxs_le, hys_eq⟩ := hex_hit
    rw [← hH_const v hv s]
    simp only [H, Hmax, hys_eq]
    have hxM : Φ s v 0 ≤ M := (le_abs_self _).trans (hM _ (hflow.mem v hv.1 s) 0)
    have hlog : Real.log xs ≤ Real.log (Φ s v 0) := Real.log_le_log hxs hxs_le
    nlinarith
  -- From `H v ≤ Hmax` and `0 < v 0, v 1 ≤ M`, get a uniform lower bound `δ > 0` on `Kp`!
  let δ : ℝ := min (Real.exp ((k2 * (0 + 0) - k1 * Real.log (max M 1) - Hmax) / k3))
                   (Real.exp ((k2 * (0 + 0) - k3 * Real.log (max M 1) - Hmax) / k1))
  have hδ_pos : 0 < δ := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hKp_ge_δ : ∀ v ∈ Kp, δ ≤ v 0 ∧ δ ≤ v 1 := by
    intro v hv
    have hpos := hKp_pos v hv
    have hxM : v 0 ≤ max M 1 := ((le_abs_self _).trans (hM v hv.1 0)).trans (le_max_left _ _)
    have hyM : v 1 ≤ max M 1 := ((le_abs_self _).trans (hM v hv.1 1)).trans (le_max_left _ _)
    have hHv := hH_le v hv
    simp only [H] at hHv
    constructor
    · refine (min_le_left _ _).trans ?_
      rw [← Real.le_log_iff_exp_le hpos.1, div_le_iff₀ hk3]
      have hly : Real.log (v 1) ≤ Real.log (max M 1) := Real.log_le_log hpos.2 hyM
      nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [← Real.le_log_iff_exp_le hpos.2, div_le_iff₀ hk1]
      have hlx : Real.log (v 0) ≤ Real.log (max M 1) := Real.log_le_log hpos.1 hxM
      nlinarith
  have hKp_closed : IsClosed Kp := by
    have hKp_eq : Kp = K ∩ ((fun v : Fin 3 → ℝ => v 0) ⁻¹' Ici δ) ∩ ((fun v : Fin 3 → ℝ => v 1) ⁻¹' Ici δ) := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Kp, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hv; exact ⟨⟨hv.1, (hKp_ge_δ v hv).1⟩, (hKp_ge_δ v hv).2⟩
      · rintro ⟨⟨hvK, hx⟩, _⟩; exact ⟨hvK, fun h0 => by rw [h0] at hx; simp at hx; linarith⟩
    rw [hKp_eq]
    exact (hflow.compact.isClosed.inter (isClosed_Ici.preimage (continuous_apply 0))).inter
      (isClosed_Ici.preimage (continuous_apply 1))
  have hKp_flow : IsCompactInvFlow V Kp Φ := {
    compact := hflow.compact.of_isClosed_subset hKp_closed Set.sdiff_subset
    nonneg := fun v hv => hflow.nonneg v hv.1
    zero := fun v hv => hflow.zero v hv.1
    mem := hKp_mem
    deriv := fun v hv => hflow.deriv v hv.1
  }
  -- Now `K ⊆ {0} ∪ Kp`; since `coverEntropy (Φ 1) {0} ≤ 0`, it suffices to prove `coverEntropy (Φ 1) Kp ≤ 0`!
  suffices hKp_ent : Dynamics.coverEntropy (Φ 1) Kp ≤ 0 by
    have hsub : K ⊆ {(0 : Fin 3 → ℝ)} ∪ Kp := fun v hv => by
      by_cases h0 : v = 0
      · exact Or.inl h0
      · exact Or.inr ⟨hv, h0⟩
    have h0_ent : Dynamics.coverEntropy (Φ 1) {(0 : Fin 3 → ℝ)} ≤ 0 :=
      coverEntropy_le_zero_of_poly_cover fun ε hε => ⟨1, 0, fun n _ => by
        refine (coverMincard_le_of_coloring (ι := Unit) (fun _ => ()) fun x hx y hy _ k _ => ?_).trans (by simp)
        rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; simp [hε]⟩
    calc Dynamics.coverEntropy (Φ 1) K
        ≤ Dynamics.coverEntropy (Φ 1) ({(0 : Fin 3 → ℝ)} ∪ Kp) := Dynamics.coverEntropy_monotone _ hsub
      _ = max (Dynamics.coverEntropy (Φ 1) {(0 : Fin 3 → ℝ)}) (Dynamics.coverEntropy (Φ 1) Kp) :=
          Dynamics.coverEntropy_union
      _ ≤ 0 := max_le h0_ent hKp_ent
  -- Step 4: Delegate to `lv_kp_zero_entropy`!
  exact lv_kp_zero_entropy hKp_flow (hlip.mono Set.sdiff_subset) (fun v hv => hz v hv.1)
    hk1 hk2 hk3 hδ_pos (fun v hv => hM v hv.1) (fun w hw => hVx' w hw.1) (fun w hw => hVy' w hw.1)
    hKp_ge_δ hH_const

/-! ### Section 4: Axes, Separable Lyapunov Engine, Unified Saddle Engine, & X↔Y Swap -/

/-- Scalar Grönwall vanishing: if `|f'(s)| ≤ C |f(s)|` and `f(0) = 0`, then `f ≡ 0`. -/
private lemma scalar_gronwall_zero {f f' : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hd : ∀ s : ℝ, HasDerivAt f (f' s) s) (hbd : ∀ s : ℝ, |f' s| ≤ C * |f s|) (h0 : f 0 = 0) :
    ∀ s : ℝ, f s = 0 := by
  have hpos : ∀ s : ℝ, 0 ≤ s → f s = 0 := by
    intro s hs
    let g : ℝ → ℝ := fun τ => Real.exp (-2 * C * τ) * f τ ^ 2
    have hg_deriv : ∀ τ : ℝ, HasDerivAt g
        (Real.exp (-2 * C * τ) * (2 * f τ * f' τ - 2 * C * f τ ^ 2)) τ := fun τ => by
      have h1 : HasDerivAt (fun x => Real.exp (-2 * C * x)) (Real.exp (-2 * C * τ) * (-2 * C)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-2 * C)).exp
      have h2 : HasDerivAt (fun x => f x ^ 2) (2 * f τ * f' τ) τ := by
        have hm := (hd τ).fun_mul (hd τ)
        have hc : f' τ * f τ + f τ * f' τ = 2 * f τ * f' τ := by ring
        simpa [sq, hc] using hm
      have hprod := h1.fun_mul h2
      have hc : Real.exp (-2 * C * τ) * (-2 * C) * f τ ^ 2 + Real.exp (-2 * C * τ) * (2 * f τ * f' τ) =
          Real.exp (-2 * C * τ) * (2 * f τ * f' τ - 2 * C * f τ ^ 2) := by ring
      rwa [hc] at hprod
    have hant : Antitone g := antitone_of_deriv_nonpos (fun τ => (hg_deriv τ).differentiableAt) fun τ => by
      rw [(hg_deriv τ).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
      have h1 : f τ * f' τ ≤ |f τ| * |f' τ| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |f τ| * |f' τ| ≤ |f τ| * (C * |f τ|) :=
        mul_le_mul_of_nonneg_left (hbd τ) (abs_nonneg _)
      have h3 : |f τ| * (C * |f τ|) = C * f τ ^ 2 := by rw [← sq_abs (f τ)]; ring
      linarith
    have hle : g s ≤ g 0 := hant hs
    have hg0 : g 0 = 0 := by simp [g, h0]
    have hsq0 : f s ^ 2 = 0 := by
      have hnn : 0 ≤ f s ^ 2 := sq_nonneg _
      have hexp : 0 < Real.exp (-2 * C * s) := Real.exp_pos _
      have hmul : Real.exp (-2 * C * s) * f s ^ 2 ≤ 0 := by linarith
      nlinarith
    exact sq_eq_zero_iff.mp hsq0
  intro s
  rcases le_total 0 s with hs | hs
  · exact hpos s hs
  · let h : ℝ → ℝ := fun τ => f (-τ)
    let h' : ℝ → ℝ := fun τ => -f' (-τ)
    have hhd : ∀ τ : ℝ, HasDerivAt h (h' τ) τ := fun τ => by
      have h1 := (hd (-τ)).comp τ (hasDerivAt_neg τ)
      have hc : f' (-τ) * (-1) = h' τ := by simp [h']
      rw [hc] at h1
      exact h1
    have hhbd : ∀ τ : ℝ, |h' τ| ≤ C * |h τ| := fun τ => by
      simpa [h, h', abs_neg] using hbd (-τ)
    have hh0 : h 0 = 0 := by simp [h, h0]
    have hpos_neg : ∀ u : ℝ, 0 ≤ u → h u = 0 := by
      intro u hu
      let g : ℝ → ℝ := fun τ => Real.exp (-2 * C * τ) * h τ ^ 2
      have hg_deriv : ∀ τ : ℝ, HasDerivAt g
          (Real.exp (-2 * C * τ) * (2 * h τ * h' τ - 2 * C * h τ ^ 2)) τ := fun τ => by
        have h1 : HasDerivAt (fun x => Real.exp (-2 * C * x)) (Real.exp (-2 * C * τ) * (-2 * C)) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (-2 * C)).exp
        have h2 : HasDerivAt (fun x => h x ^ 2) (2 * h τ * h' τ) τ := by
          have hm := (hhd τ).fun_mul (hhd τ)
          have hc : h' τ * h τ + h τ * h' τ = 2 * h τ * h' τ := by ring
          simpa [sq, hc] using hm
        have hprod := h1.fun_mul h2
        have hc : Real.exp (-2 * C * τ) * (-2 * C) * h τ ^ 2 + Real.exp (-2 * C * τ) * (2 * h τ * h' τ) =
            Real.exp (-2 * C * τ) * (2 * h τ * h' τ - 2 * C * h τ ^ 2) := by ring
        rwa [hc] at hprod
      have hant : Antitone g := antitone_of_deriv_nonpos (fun τ => (hg_deriv τ).differentiableAt) fun τ => by
        rw [(hg_deriv τ).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
        have h1 : h τ * h' τ ≤ |h τ| * |h' τ| := by rw [← abs_mul]; exact le_abs_self _
        have h2 : |h τ| * |h' τ| ≤ |h τ| * (C * |h τ|) := mul_le_mul_of_nonneg_left (hhbd τ) (abs_nonneg _)
        have h3 : |h τ| * (C * |h τ|) = C * h τ ^ 2 := by rw [← sq_abs (h τ)]; ring
        linarith
      have hle : g u ≤ g 0 := hant hu
      have hg0 : g 0 = 0 := by simp [g, hh0]
      have hsq0 : h u ^ 2 = 0 := by
        have hnn : 0 ≤ h u ^ 2 := sq_nonneg _
        have hexp : 0 < Real.exp (-2 * C * u) := Real.exp_pos _
        nlinarith
      exact sq_eq_zero_iff.mp hsq0
    have := hpos_neg (-s) (by linarith)
    simpa [h] using this

/-- Any compact invariant subset of `{v 2 = 0, v 0 * v 1 = 0}` has zero entropy. -/
private lemma coverEntropy_le_zero_of_axes
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0) (hprod : ∀ v ∈ K, v 0 * v 1 = 0) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  let Kx0 : Set (Fin 3 → ℝ) := {v | v ∈ K ∧ ∀ t : ℝ, Φ t v 0 = 0}
  let Ky0 : Set (Fin 3 → ℝ) := {v | v ∈ K ∧ ∀ t : ℝ, Φ t v 1 = 0}
  have hΦ_cont : ∀ t : ℝ, ContinuousOn (Φ t) K := fun t =>
    (LipschitzOnWith.continuousOn (K := Real.toNNReal (Real.exp ((Lip : ℝ) * |t|)))
      (lipschitzOnWith_iff_dist_le_mul.mpr fun u hu w hw => by
        rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
        exact (dist_flow_le hflow hlip hu hw t).trans_eq (mul_comm _ _)))
  have hKx0_closed : IsClosed Kx0 := by
    have heq : Kx0 = K ∩ ⋂ t : ℝ, {v ∈ K | Φ t v 0 = 0} := by
      ext v; simp only [Kx0, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun t => ⟨h1, h2 t⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun t => (h2 t).2⟩⟩
    rw [heq]
    refine hflow.compact.isClosed.inter (isClosed_iInter fun t => ?_)
    exact ((continuous_apply 0).comp_continuousOn (hΦ_cont t)).preimage_isClosed_of_isClosed
      hflow.compact.isClosed isClosed_singleton
  have hKy0_closed : IsClosed Ky0 := by
    have heq : Ky0 = K ∩ ⋂ t : ℝ, {v ∈ K | Φ t v 1 = 0} := by
      ext v; simp only [Ky0, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun t => ⟨h1, h2 t⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun t => (h2 t).2⟩⟩
    rw [heq]
    refine hflow.compact.isClosed.inter (isClosed_iInter fun t => ?_)
    exact ((continuous_apply 1).comp_continuousOn (hΦ_cont t)).preimage_isClosed_of_isClosed
      hflow.compact.isClosed isClosed_singleton
  have hKx0_flow : IsCompactInvFlow V Kx0 Φ := {
    compact := hflow.compact.of_isClosed_subset hKx0_closed (fun _ hv => hv.1)
    nonneg := fun v hv => hflow.nonneg v hv.1
    zero := fun v hv => hflow.zero v hv.1
    mem := fun v hv t => ⟨hflow.mem v hv.1 t, fun s => by
      rw [← flow_add hflow hlip hv.1 s t]; exact hv.2 (s + t)⟩
    deriv := fun v hv => hflow.deriv v hv.1
  }
  have hKy0_flow : IsCompactInvFlow V Ky0 Φ := {
    compact := hflow.compact.of_isClosed_subset hKy0_closed (fun _ hv => hv.1)
    nonneg := fun v hv => hflow.nonneg v hv.1
    zero := fun v hv => hflow.zero v hv.1
    mem := fun v hv t => ⟨hflow.mem v hv.1 t, fun s => by
      rw [← flow_add hflow hlip hv.1 s t]; exact hv.2 (s + t)⟩
    deriv := fun v hv => hflow.deriv v hv.1
  }
  have hKeq : K = Kx0 ∪ Ky0 := by
    ext v; constructor
    · intro hv
      by_cases hhit : ∃ t0 : ℝ, Φ t0 v = 0
      · obtain ⟨t0, ht0⟩ := hhit
        have h0K : (0 : Fin 3 → ℝ) ∈ K := ht0 ▸ hflow.mem v hv t0
        have hV0 : V 0 = 0 := by
          ext i
          have hmin : IsLocalMin (fun τ => Φ τ v i) t0 :=
            Filter.Eventually.of_forall fun τ => by
              change Φ t0 v i ≤ Φ τ v i
              have h0i : Φ t0 v i = 0 := by simp [ht0]
              rw [h0i]; exact hflow.nonneg _ (hflow.mem v hv τ) i
          have hd := (hasDerivAt_pi.mp (hflow.deriv v hv t0)) i
          have h0d := hmin.hasDerivAt_eq_zero hd
          simpa [ht0] using h0d
        -- Show `∀ s, Φ s 0 = 0` via `scalar_gronwall_zero` on `g(s) = ∑ i, (Φ s 0 i)^2`.
        have hΦ0 : ∀ s : ℝ, Φ s 0 = 0 := by
          let g : ℝ → ℝ := fun s => ∑ i : Fin 3, (Φ s 0 i) ^ 2
          have hg_deriv : ∀ s : ℝ, HasDerivAt g (∑ i : Fin 3, 2 * Φ s 0 i * V (Φ s 0) i) s := fun s =>
            HasDerivAt.fun_sum fun i _ => by
              have hi := (hasDerivAt_pi.mp (hflow.deriv 0 h0K s)) i
              have h1 := hi.fun_mul hi
              have hcalc : V (Φ s 0) i * Φ s 0 i + Φ s 0 i * V (Φ s 0) i = 2 * Φ s 0 i * V (Φ s 0) i := by ring
              simpa [sq, hcalc] using h1
          have hg_bd : ∀ s : ℝ, |∑ i : Fin 3, 2 * Φ s 0 i * V (Φ s 0) i| ≤ (6 * (Lip : ℝ)) * |g s| := fun s => by
            have hlip_s : ‖V (Φ s 0)‖ ≤ (Lip : ℝ) * ‖Φ s 0‖ := by
              have hd := lipschitzOnWith_iff_dist_le_mul.mp hlip (Φ s 0) (hflow.mem 0 h0K s) 0 h0K
              simpa [dist_eq_norm, hV0] using hd
            have hnsq : ‖Φ s 0‖ ^ 2 ≤ g s := by
              have hex : ∃ i0 : Fin 3, ‖Φ s 0‖ = ‖Φ s 0 i0‖ := by
                have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
                obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖Φ s 0 i‖) hne
                refine ⟨i0, le_antisymm ?_ (norm_le_pi_norm (Φ s 0) i0)⟩
                rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
                exact fun j => hi0 j (Finset.mem_univ j)
              obtain ⟨i0, hi0⟩ := hex
              rw [hi0, Real.norm_eq_abs, sq_abs]
              exact Finset.single_le_sum (f := fun j : Fin 3 => (Φ s 0 j) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i0)
            have hg0 : 0 ≤ g s := Finset.sum_nonneg fun i _ => sq_nonneg _
            calc |∑ i : Fin 3, 2 * Φ s 0 i * V (Φ s 0) i|
                ≤ ∑ i : Fin 3, |2 * Φ s 0 i * V (Φ s 0) i| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : Fin 3, (2 * (Lip : ℝ)) * g s := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have h1 : |Φ s 0 i| ≤ ‖Φ s 0‖ := norm_le_pi_norm (Φ s 0) i
                  have h2 : |V (Φ s 0) i| ≤ ‖V (Φ s 0)‖ := norm_le_pi_norm (V (Φ s 0)) i
                  have h3 : |2 * Φ s 0 i * V (Φ s 0) i| = 2 * |Φ s 0 i| * |V (Φ s 0) i| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                  rw [h3]
                  have h4 : |Φ s 0 i| * |V (Φ s 0) i| ≤ ‖Φ s 0‖ * ((Lip : ℝ) * ‖Φ s 0‖) :=
                    mul_le_mul h1 (h2.trans hlip_s) (abs_nonneg _) (norm_nonneg _)
                  have h5 : ‖Φ s 0‖ * ((Lip : ℝ) * ‖Φ s 0‖) = (Lip : ℝ) * ‖Φ s 0‖ ^ 2 := by ring
                  have h6 : (Lip : ℝ) * ‖Φ s 0‖ ^ 2 ≤ (Lip : ℝ) * g s :=
                    mul_le_mul_of_nonneg_left hnsq Lip.coe_nonneg
                  linarith
              _ = 3 * ((2 * (Lip : ℝ)) * g s) := by simp
              _ = (6 * (Lip : ℝ)) * |g s| := by rw [abs_of_nonneg hg0]; ring
          have hg0_val : g 0 = 0 := by simp [g, hflow.zero 0 h0K]
          have hgz := scalar_gronwall_zero (by positivity : 0 ≤ 6 * (Lip : ℝ)) hg_deriv hg_bd hg0_val
          intro s
          have hgs := hgz s
          ext i
          have hle : (Φ s 0 i) ^ 2 ≤ g s :=
            Finset.single_le_sum (f := fun j : Fin 3 => (Φ s 0 j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          have hsq0 : (Φ s 0 i) ^ 2 = 0 := le_antisymm (hgs ▸ hle) (sq_nonneg _)
          simpa using sq_eq_zero_iff.mp hsq0
        left; refine ⟨hv, fun t => ?_⟩
        have hstep := flow_add hflow hlip hv (t - t0) t0
        rw [sub_add_cancel, ht0, hΦ0 (t - t0)] at hstep
        rw [hstep]; rfl
      · push Not at hhit
        let U0 : Set ℝ := {t | 0 < Φ t v 0}
        let U1 : Set ℝ := {t | 0 < Φ t v 1}
        have hU0 : IsOpen U0 := isOpen_Ioi.preimage
          (continuous_iff_continuousAt.mpr fun t => ((hasDerivAt_pi.mp (hflow.deriv v hv t)) 0).continuousAt)
        have hU1 : IsOpen U1 := isOpen_Ioi.preimage
          (continuous_iff_continuousAt.mpr fun t => ((hasDerivAt_pi.mp (hflow.deriv v hv t)) 1).continuousAt)
        have hcov : (Set.univ : Set ℝ) ⊆ U0 ∪ U1 := fun t _ => by
          by_contra hne
          simp only [Set.mem_union, U0, U1, Set.mem_ofPred_eq, not_or, not_lt] at hne
          have h0 : Φ t v 0 = 0 := le_antisymm hne.1 (hflow.nonneg _ (hflow.mem v hv t) 0)
          have h1 : Φ t v 1 = 0 := le_antisymm hne.2 (hflow.nonneg _ (hflow.mem v hv t) 1)
          have h2 : Φ t v 2 = 0 := hz _ (hflow.mem v hv t)
          apply hhit t; ext i; fin_cases i <;> assumption
        have hdisj : Disjoint U0 U1 := Set.disjoint_iff.mpr fun t ⟨h0, h1⟩ => by
          have hp := hprod _ (hflow.mem v hv t)
          exact ne_of_gt (mul_pos h0 h1) hp
        by_cases hne0 : (Set.univ ∩ U0).Nonempty
        · right; refine ⟨hv, fun t => ?_⟩
          by_contra h1ne
          have h1pos : 0 < Φ t v 1 := lt_of_le_of_ne (hflow.nonneg _ (hflow.mem v hv t) 1) (Ne.symm h1ne)
          obtain ⟨t', _, ht'0, ht'1⟩ := isPreconnected_univ U0 U1 hU0 hU1 hcov hne0 ⟨t, trivial, h1pos⟩
          exact Set.disjoint_left.mp hdisj ht'0 ht'1
        · left; refine ⟨hv, fun t => ?_⟩
          by_contra h0ne
          have h0pos : 0 < Φ t v 0 := lt_of_le_of_ne (hflow.nonneg _ (hflow.mem v hv t) 0) (Ne.symm h0ne)
          exact hne0 ⟨t, trivial, h0pos⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hKeq, Dynamics.coverEntropy_union]
  refine max_le ?_ ?_
  · exact coverEntropy_le_zero_of_2d_linear_conserved hKx0_flow (hlip.mono fun _ hv => hv.1)
      (fun v hv => hz v hv.1) 1 0 (Or.inl one_ne_zero) (fun v hv t => by
        have h1 := hv.2 t; have h0 := hv.2 0; rw [hflow.zero v hv.1] at h0; simp [h1, h0])
  · exact coverEntropy_le_zero_of_2d_linear_conserved hKy0_flow (hlip.mono fun _ hv => hv.1)
      (fun v hv => hz v hv.1) 0 1 (Or.inr one_ne_zero) (fun v hv t => by
        have h1 := hv.2 t; have h0 := hv.2 0; rw [hflow.zero v hv.1] at h0; simp [h1, h0])

/-- Degree-2 bivariate integer polynomial `(c00, c10, c01, c20, c11, c02)`. -/
private abbrev Poly2 := Int × Int × Int × Int × Int × Int

private def evalPoly2 (p : Poly2) (X Y : ℝ) : ℝ :=
  (p.1 : ℝ) + (p.2.1 : ℝ) * X + (p.2.2.1 : ℝ) * Y +
    (p.2.2.2.1 : ℝ) * X ^ 2 + (p.2.2.2.2.1 : ℝ) * X * Y + (p.2.2.2.2.2 : ℝ) * Y ^ 2

private lemma poly2_abs_le_of_x_div {p : Poly2} (h0 : p.1 = 0) (h01 : p.2.2.1 = 0) (h02 : p.2.2.2.2.2 = 0)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, |X| ≤ B → |Y| ≤ B → |evalPoly2 p X Y| ≤ C * |X| := by
  let C : ℝ := |(p.2.1 : ℝ)| + |(p.2.2.2.1 : ℝ)| * B + |(p.2.2.2.2.1 : ℝ)| * B
  refine ⟨C, by positivity, fun X Y hX hY => ?_⟩
  have heq : evalPoly2 p X Y =
      ((p.2.1 : ℝ) + (p.2.2.2.1 : ℝ) * X + (p.2.2.2.2.1 : ℝ) * Y) * X := by
    simp only [evalPoly2, h0, h01, h02, Int.cast_zero, zero_mul, zero_add, add_zero]; ring
  rw [heq, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg X)
  calc |(p.2.1 : ℝ) + (p.2.2.2.1 : ℝ) * X + (p.2.2.2.2.1 : ℝ) * Y|
      ≤ |(p.2.1 : ℝ) + (p.2.2.2.1 : ℝ) * X| + |(p.2.2.2.2.1 : ℝ) * Y| := abs_add_le _ _
    _ ≤ |(p.2.1 : ℝ)| + |(p.2.2.2.1 : ℝ) * X| + |(p.2.2.2.2.1 : ℝ) * Y| := by linarith [abs_add_le (p.2.1 : ℝ) ((p.2.2.2.1 : ℝ) * X)]
    _ = |(p.2.1 : ℝ)| + |(p.2.2.2.1 : ℝ)| * |X| + |(p.2.2.2.2.1 : ℝ)| * |Y| := by rw [abs_mul, abs_mul]
    _ ≤ C := by
        simp only [C]
        have h1 := mul_le_mul_of_nonneg_left hX (abs_nonneg (p.2.2.2.1 : ℝ))
        have h2 := mul_le_mul_of_nonneg_left hY (abs_nonneg (p.2.2.2.2.1 : ℝ))
        linarith

private lemma poly2_abs_le_of_y_div {p : Poly2} (h0 : p.1 = 0) (h10 : p.2.1 = 0) (h20 : p.2.2.2.1 = 0)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, |X| ≤ B → |Y| ≤ B → |evalPoly2 p X Y| ≤ C * |Y| := by
  let C : ℝ := |(p.2.2.1 : ℝ)| + |(p.2.2.2.2.1 : ℝ)| * B + |(p.2.2.2.2.2 : ℝ)| * B
  refine ⟨C, by positivity, fun X Y hX hY => ?_⟩
  have heq : evalPoly2 p X Y =
      ((p.2.2.1 : ℝ) + (p.2.2.2.2.1 : ℝ) * X + (p.2.2.2.2.2 : ℝ) * Y) * Y := by
    simp only [evalPoly2, h0, h10, h20, Int.cast_zero, zero_mul, zero_add, add_zero]; ring
  rw [heq, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg Y)
  calc |(p.2.2.1 : ℝ) + (p.2.2.2.2.1 : ℝ) * X + (p.2.2.2.2.2 : ℝ) * Y|
      ≤ |(p.2.2.1 : ℝ) + (p.2.2.2.2.1 : ℝ) * X| + |(p.2.2.2.2.2 : ℝ) * Y| := abs_add_le _ _
    _ ≤ |(p.2.2.1 : ℝ)| + |(p.2.2.2.2.1 : ℝ) * X| + |(p.2.2.2.2.2 : ℝ) * Y| := by linarith [abs_add_le (p.2.2.1 : ℝ) ((p.2.2.2.2.1 : ℝ) * X)]
    _ = |(p.2.2.1 : ℝ)| + |(p.2.2.2.2.1 : ℝ)| * |X| + |(p.2.2.2.2.2 : ℝ)| * |Y| := by rw [abs_mul, abs_mul]
    _ ≤ C := by
        simp only [C]
        have h1 := mul_le_mul_of_nonneg_left hX (abs_nonneg (p.2.2.2.2.1 : ℝ))
        have h2 := mul_le_mul_of_nonneg_left hY (abs_nonneg (p.2.2.2.2.2 : ℝ))
        linarith

/-- Kinds of 1D separable Lyapunov factors `m(u) = exp(-α f(u))`. -/
private inductive SepKind
  | vol | quad | inv | sqlog
  deriving DecidableEq

private noncomputable def sepM (k : SepKind) (α u : ℝ) : ℝ :=
  match k with
  | .vol   => if u ≤ 0 then 0 else u ^ α * Real.exp (-α * u)
  | .quad  => Real.exp (-α * (u - 1) ^ 2 / 2)
  | .inv   => if u ≤ 0 then 0 else Real.exp (-α * (u + 1 / u))
  | .sqlog => if u ≤ 0 then 0 else u ^ α * Real.exp (-α * u ^ 2 / 2)

private noncomputable def sepDF (k : SepKind) (u : ℝ) : ℝ :=
  match k with
  | .vol   => (u - 1) / u
  | .quad  => u - 1
  | .inv   => (u ^ 2 - 1) / u ^ 2
  | .sqlog => (u ^ 2 - 1) / u

private lemma sepM_nonneg {k : SepKind} {α u : ℝ} : 0 ≤ sepM k α u := by
  cases k with
  | vol =>
    simp only [sepM]; split_ifs with h
    · exact le_refl 0
    · push Not at h; exact mul_nonneg (Real.rpow_nonneg h.le α) (Real.exp_nonneg _)
  | quad => exact Real.exp_nonneg _
  | inv =>
    simp only [sepM]; split_ifs
    · exact le_refl 0
    · exact Real.exp_nonneg _
  | sqlog =>
    simp only [sepM]; split_ifs with h
    · exact le_refl 0
    · push Not at h; exact mul_nonneg (Real.rpow_nonneg h.le α) (Real.exp_nonneg _)

private lemma sepM_pos {k : SepKind} {α u : ℝ} (hu : k = .quad ∨ 0 < u) : 0 < sepM k α u := by
  cases k with
  | vol =>
    have h : 0 < u := hu.resolve_left (by decide)
    simp only [sepM, not_le.mpr h, ↓reduceIte]
    exact mul_pos (Real.rpow_pos_of_pos h α) (Real.exp_pos _)
  | quad => exact Real.exp_pos _
  | inv =>
    have h : 0 < u := hu.resolve_left (by decide)
    simp only [sepM, not_le.mpr h, ↓reduceIte]
    exact Real.exp_pos _
  | sqlog =>
    have h : 0 < u := hu.resolve_left (by decide)
    simp only [sepM, not_le.mpr h, ↓reduceIte]
    exact mul_pos (Real.rpow_pos_of_pos h α) (Real.exp_pos _)

private lemma sepM_eq_zero_iff {k : SepKind} {α u : ℝ} :
    sepM k α u = 0 ↔ k ≠ .quad ∧ u ≤ 0 := by
  cases k with
  | vol =>
    simp only [sepM, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    by_cases h : u ≤ 0
    · simp [h]
    · simp only [h, ↓reduceIte, iff_false]
      push Not at h
      exact (mul_pos (Real.rpow_pos_of_pos h α) (Real.exp_pos _)).ne'
  | quad =>
    simp only [sepM, ne_eq, not_true_eq_false, false_and, iff_false]
    exact (Real.exp_pos _).ne'
  | inv =>
    simp only [sepM, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    by_cases h : u ≤ 0
    · simp [h]
    · simp only [h, ↓reduceIte, iff_false]
      exact (Real.exp_pos _).ne'
  | sqlog =>
    simp only [sepM, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    by_cases h : u ≤ 0
    · simp [h]
    · simp only [h, ↓reduceIte, iff_false]
      push Not at h
      exact (mul_pos (Real.rpow_pos_of_pos h α) (Real.exp_pos _)).ne'

private lemma sepM_continuousOn {k : SepKind} {α : ℝ} (hα : 0 < α) :
    ContinuousOn (sepM k α) (Ici 0) := by
  cases k with
  | quad =>
    exact (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).const_mul (-α) |>.div_const 2)).continuousOn
  | vol =>
    have heq : Set.EqOn (sepM .vol α) (fun u => u ^ α * Real.exp (-α * u)) (Ici 0) := by
      intro u hu
      simp only [sepM]
      by_cases h : u ≤ 0
      · have hu0 : u = 0 := le_antisymm h hu
        simp [hu0, Real.zero_rpow hα.ne']
      · simp [h]
    exact (((Real.continuous_rpow_const hα.le).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn).congr heq
  | sqlog =>
    have heq : Set.EqOn (sepM .sqlog α) (fun u => u ^ α * Real.exp (-α * u ^ 2 / 2)) (Ici 0) := by
      intro u hu
      simp only [sepM]
      by_cases h : u ≤ 0
      · have hu0 : u = 0 := le_antisymm h hu
        simp [hu0, Real.zero_rpow hα.ne']
      · simp [h]
    exact (((Real.continuous_rpow_const hα.le).mul
      (Real.continuous_exp.comp
        (((continuous_id.pow 2).const_mul (-α)).div_const 2))).continuousOn).congr heq
  | inv =>
    intro u hu
    rcases lt_or_eq_of_le (Set.mem_Ici.mp hu) with hupos | hu0
    · have hev : sepM .inv α =ᶠ[nhds u] (fun x => Real.exp (-α * (x + 1 / x))) := by
        filter_upwards [isOpen_Ioi.mem_nhds hupos] with x hx
        simp only [sepM, not_le.mpr (Set.mem_Ioi.mp hx), ↓reduceIte]
      have hc : ContinuousAt (fun x => Real.exp (-α * (x + 1 / x))) u :=
        (Real.continuous_exp.continuousAt).comp
          (continuousAt_const.mul (continuousAt_id.add (continuousAt_const.div continuousAt_id hupos.ne')))
      exact (hc.congr hev.symm).continuousWithinAt
    · subst hu0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let B : ℝ := max (1 - Real.log ε) 1
      have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨α / B, div_pos hα hBpos, fun x hx hxd => ?_⟩
      simp only [sepM, le_refl, ↓reduceIte, Real.dist_eq, sub_zero] at hxd ⊢
      have hx0 : 0 ≤ x := hx
      rw [abs_of_nonneg hx0] at hxd
      by_cases hxle : x ≤ 0
      · simp [hxle, hε]
      · simp only [hxle, ↓reduceIte, abs_of_nonneg (Real.exp_nonneg _)]
        push Not at hxle
        have h1 : B < α / x := by
          rw [lt_div_iff₀ hxle]
          have := (lt_div_iff₀ hBpos).mp hxd
          linarith
        have h2 : -Real.log ε < α * (x + 1 / x) := by
          have h3 : 1 - Real.log ε ≤ B := le_max_left _ _
          have h4 : α / x < α * (x + 1 / x) := by
            have : α * (x + 1 / x) = α * x + α / x := by ring
            rw [this]; linarith [mul_pos hα hxle]
          linarith
        have h3 : -α * (x + 1 / x) < Real.log ε := by linarith
        calc Real.exp (-α * (x + 1 / x))
            < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr h3
          _ = ε := Real.exp_log hε

private lemma sepM_hasDerivAt {k : SepKind} {α u : ℝ} (hu : k = .quad ∨ 0 < u) :
    HasDerivAt (sepM k α) (-α * sepDF k u * sepM k α u) u := by
  cases k with
  | quad =>
    have h1 : HasDerivAt (fun x : ℝ => -α * (x - 1) ^ 2 / 2) (-α * (u - 1)) u := by
      have hsub := (hasDerivAt_id u).sub_const (1 : ℝ)
      have hsq : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (u - 1)) u := by
        have hm := hsub.fun_mul hsub
        simp only [id_eq] at hm
        have hc : 1 * (u - 1) + (u - 1) * 1 = 2 * (u - 1) := by ring
        rw [hc] at hm
        exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq (x - 1))
      have hm := (hsq.const_mul (-α)).div_const 2
      have hcalc : -α * (2 * (u - 1)) / 2 = -α * (u - 1) := by ring
      rwa [hcalc] at hm
    have he := h1.exp
    have hcalc : Real.exp (-α * (u - 1) ^ 2 / 2) * (-α * (u - 1)) =
        -α * sepDF .quad u * sepM .quad α u := by simp only [sepDF, sepM]; ring
    rwa [hcalc] at he
  | vol =>
    have hup : 0 < u := hu.resolve_left (by decide)
    have hev : sepM .vol α =ᶠ[nhds u] (fun x => x ^ α * Real.exp (-α * x)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hup] with x hx
      simp only [sepM, not_le.mpr (Set.mem_Ioi.mp hx), ↓reduceIte]
    have h1 : HasDerivAt (fun x : ℝ => x ^ α) (α * u ^ (α - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (Or.inl hup.ne')
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * u) * (-α)) u := by
      have hm := (hasDerivAt_id u).const_mul (-α)
      simpa using hm.exp
    have hprod := h1.fun_mul h2
    have hval : sepM .vol α u = u ^ α * Real.exp (-α * u) := by
      simp only [sepM, not_le.mpr hup, ↓reduceIte]
    have hcalc : α * u ^ (α - 1) * Real.exp (-α * u) + u ^ α * (Real.exp (-α * u) * (-α)) =
        -α * sepDF .vol u * sepM .vol α u := by
      rw [hval]; simp only [sepDF]
      rw [Real.rpow_sub_one hup.ne']
      field_simp [hup.ne']; ring
    rw [hcalc] at hprod
    exact hprod.congr_of_eventuallyEq hev
  | inv =>
    have hup : 0 < u := hu.resolve_left (by decide)
    have hev : sepM .inv α =ᶠ[nhds u] (fun x => Real.exp (-α * (x + 1 / x))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hup] with x hx
      simp only [sepM, not_le.mpr (Set.mem_Ioi.mp hx), ↓reduceIte]
    have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-1 / u ^ 2) u := by
      have h0 := (hasDerivAt_id u).inv hup.ne'
      simp only [id_eq] at h0
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => one_div x)
    have h1 : HasDerivAt (fun x : ℝ => -α * (x + 1 / x)) (-α * (1 + -1 / u ^ 2)) u :=
      ((hasDerivAt_id u).fun_add hinv).const_mul (-α)
    have he := h1.exp
    have hval : sepM .inv α u = Real.exp (-α * (u + 1 / u)) := by
      simp only [sepM, not_le.mpr hup, ↓reduceIte]
    have hcalc : Real.exp (-α * (u + 1 / u)) * (-α * (1 + -1 / u ^ 2)) =
        -α * sepDF .inv u * sepM .inv α u := by
      rw [hval]; simp only [sepDF]; field_simp [hup.ne']; ring
    rw [hcalc] at he
    exact he.congr_of_eventuallyEq hev
  | sqlog =>
    have hup : 0 < u := hu.resolve_left (by decide)
    have hev : sepM .sqlog α =ᶠ[nhds u] (fun x => x ^ α * Real.exp (-α * x ^ 2 / 2)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hup] with x hx
      simp only [sepM, not_le.mpr (Set.mem_Ioi.mp hx), ↓reduceIte]
    have h1 : HasDerivAt (fun x : ℝ => x ^ α) (α * u ^ (α - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (Or.inl hup.ne')
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x ^ 2 / 2))
        (Real.exp (-α * u ^ 2 / 2) * (-α * u)) u := by
      have hsq0 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        have hm := (hasDerivAt_id u).fun_mul (hasDerivAt_id u)
        simp only [id_eq] at hm
        have hc : 1 * u + u * 1 = 2 * u := by ring
        rw [hc] at hm
        exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq x)
      have hsq := (hsq0.const_mul (-α)).div_const 2
      have hcalc : -α * (2 * u) / 2 = -α * u := by ring
      rw [hcalc] at hsq
      exact hsq.exp
    have hprod := h1.fun_mul h2
    have hval : sepM .sqlog α u = u ^ α * Real.exp (-α * u ^ 2 / 2) := by
      simp only [sepM, not_le.mpr hup, ↓reduceIte]
    have hcalc : α * u ^ (α - 1) * Real.exp (-α * u ^ 2 / 2) +
          u ^ α * (Real.exp (-α * u ^ 2 / 2) * (-α * u)) =
        -α * sepDF .sqlog u * sepM .sqlog α u := by
      rw [hval]; simp only [sepDF]
      rw [Real.rpow_sub_one hup.ne']
      field_simp [hup.ne']; ring
    rw [hcalc] at hprod
    exact hprod.congr_of_eventuallyEq hev

/-- Universal separable Lyapunov zero-entropy engine for normalized 2D polynomial ODEs. -/
private lemma coverEntropy_le_zero_of_sep_lyap
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    {xs ys lam : ℝ} (hxs : 0 < xs) (hys : 0 < ys) (hlam : 0 < lam)
    (px py : Poly2)
    (hVx : ∀ w ∈ K, V w 0 = lam * evalPoly2 px (w 0 / xs) (w 1 / ys))
    (hVy : ∀ w ∈ K, V w 1 = lam * evalPoly2 py (w 0 / xs) (w 1 / ys))
    (tx ty : SepKind) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (la lb lc : ℝ) (hlab : la ≠ 0 ∨ lb ≠ 0)
    (hpos : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (tx ≠ .quad → 0 < X) → (ty ≠ .quad → 0 < Y) →
      0 ≤ -(A * sepDF tx X * evalPoly2 px X Y + B * sepDF ty Y * evalPoly2 py X Y))
    (hzero : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (tx ≠ .quad → 0 < X) → (ty ≠ .quad → 0 < Y) →
      -(A * sepDF tx X * evalPoly2 px X Y + B * sepDF ty Y * evalPoly2 py X Y) = 0 →
      la * X + lb * Y = lc ∨
        (X = 0 ∧ px.1 = 0 ∧ px.2.2.1 = 0 ∧ px.2.2.2.2.2 = 0) ∨
        (Y = 0 ∧ py.1 = 0 ∧ py.2.1 = 0 ∧ py.2.2.2.1 = 0)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  obtain ⟨R, hR0, hR⟩ := norm_le_of_compact hflow.compact
  let αx : ℝ := A * xs
  let βy : ℝ := B * ys
  have hαx : 0 < αx := mul_pos hA hxs
  have hβy : 0 < βy := mul_pos hB hys
  let M : (Fin 3 → ℝ) → ℝ := fun w => sepM tx αx (w 0 / xs) * sepM ty βy (w 1 / ys)
  have hM_nonneg : ∀ w, 0 ≤ M w := fun w => mul_nonneg sepM_nonneg sepM_nonneg
  have hM_cont : ContinuousOn M K := by
    have hx_cont : Continuous (fun w : Fin 3 → ℝ => w 0 / xs) :=
      (continuous_apply (0 : Fin 3) : Continuous fun w : Fin 3 → ℝ => w 0).div_const xs
    have hy_cont : Continuous (fun w : Fin 3 → ℝ => w 1 / ys) :=
      (continuous_apply (1 : Fin 3) : Continuous fun w : Fin 3 → ℝ => w 1).div_const ys
    have hcx : ContinuousOn (fun w : Fin 3 → ℝ => sepM tx αx (w 0 / xs)) K :=
      (sepM_continuousOn hαx).comp hx_cont.continuousOn
        (fun w hw => Set.mem_Ici.mpr (div_nonneg (hflow.nonneg w hw 0) hxs.le))
    have hcy : ContinuousOn (fun w : Fin 3 → ℝ => sepM ty βy (w 1 / ys)) K :=
      (sepM_continuousOn hβy).comp hy_cont.continuousOn
        (fun w hw => Set.mem_Ici.mpr (div_nonneg (hflow.nonneg w hw 1) hys.le))
    exact hcx.mul hcy
  have hM_deriv : ∀ v ∈ K, ∀ t : ℝ, 0 < M (Φ t v) →
      HasDerivAt (fun τ => M (Φ τ v))
        (M (Φ t v) * lam *
          (-(A * sepDF tx (Φ t v 0 / xs) * evalPoly2 px (Φ t v 0 / xs) (Φ t v 1 / ys) +
            B * sepDF ty (Φ t v 1 / ys) * evalPoly2 py (Φ t v 0 / xs) (Φ t v 1 / ys)))) t := by
    intro v hv t hMt
    have hmx_pos : 0 < sepM tx αx (Φ t v 0 / xs) := by
      by_contra h; push Not at h
      have h0 : sepM tx αx (Φ t v 0 / xs) = 0 := le_antisymm h sepM_nonneg
      simp only [M, h0, zero_mul] at hMt; exact lt_irrefl 0 hMt
    have hmy_pos : 0 < sepM ty βy (Φ t v 1 / ys) := by
      by_contra h; push Not at h
      have h0 : sepM ty βy (Φ t v 1 / ys) = 0 := le_antisymm h sepM_nonneg
      simp only [M, h0, mul_zero] at hMt; exact lt_irrefl 0 hMt
    have htx_ok : tx = .quad ∨ 0 < Φ t v 0 / xs := by
      by_cases hq : tx = .quad
      · exact Or.inl hq
      · right; by_contra hle; push Not at hle
        exact hmx_pos.ne' (sepM_eq_zero_iff.mpr ⟨hq, hle⟩)
    have hty_ok : ty = .quad ∨ 0 < Φ t v 1 / ys := by
      by_cases hq : ty = .quad
      · exact Or.inl hq
      · right; by_contra hle; push Not at hle
        exact hmy_pos.ne' (sepM_eq_zero_iff.mpr ⟨hq, hle⟩)
    have hdX : HasDerivAt (fun τ => Φ τ v 0 / xs) (lam * evalPoly2 px (Φ t v 0 / xs) (Φ t v 1 / ys) / xs) t := by
      have h := (((hasDerivAt_pi.mp (hflow.deriv v hv t)) 0).div_const xs)
      rwa [hVx _ (hflow.mem v hv t)] at h
    have hdY : HasDerivAt (fun τ => Φ τ v 1 / ys) (lam * evalPoly2 py (Φ t v 0 / xs) (Φ t v 1 / ys) / ys) t := by
      have h := (((hasDerivAt_pi.mp (hflow.deriv v hv t)) 1).div_const ys)
      rwa [hVy _ (hflow.mem v hv t)] at h
    have hdxM : HasDerivAt (fun τ => sepM tx αx (Φ τ v 0 / xs))
        (-αx * sepDF tx (Φ t v 0 / xs) * sepM tx αx (Φ t v 0 / xs) *
          (lam * evalPoly2 px (Φ t v 0 / xs) (Φ t v 1 / ys) / xs)) t := by
      simpa [Function.comp_def] using (sepM_hasDerivAt (k := tx) (α := αx) htx_ok).comp t hdX
    have hdyM : HasDerivAt (fun τ => sepM ty βy (Φ τ v 1 / ys))
        (-βy * sepDF ty (Φ t v 1 / ys) * sepM ty βy (Φ t v 1 / ys) *
          (lam * evalPoly2 py (Φ t v 0 / xs) (Φ t v 1 / ys) / ys)) t := by
      simpa [Function.comp_def] using (sepM_hasDerivAt (k := ty) (α := βy) hty_ok).comp t hdY
    have hprod := hdxM.fun_mul hdyM
    have hcalc :
        (-αx * sepDF tx (Φ t v 0 / xs) * sepM tx αx (Φ t v 0 / xs) *
            (lam * evalPoly2 px (Φ t v 0 / xs) (Φ t v 1 / ys) / xs)) *
          sepM ty βy (Φ t v 1 / ys) +
        sepM tx αx (Φ t v 0 / xs) *
          (-βy * sepDF ty (Φ t v 1 / ys) * sepM ty βy (Φ t v 1 / ys) *
            (lam * evalPoly2 py (Φ t v 0 / xs) (Φ t v 1 / ys) / ys)) =
        M (Φ t v) * lam *
          (-(A * sepDF tx (Φ t v 0 / xs) * evalPoly2 px (Φ t v 0 / xs) (Φ t v 1 / ys) +
            B * sepDF ty (Φ t v 1 / ys) * evalPoly2 py (Φ t v 0 / xs) (Φ t v 1 / ys))) := by
      simp only [M, αx, βy]; field_simp [hxs.ne', hys.ne']; ring
    rwa [hcalc] at hprod
  have hM_deriv_nonneg : ∀ v ∈ K, ∀ t : ℝ, 0 < M (Φ t v) →
      0 ≤ deriv (fun τ => M (Φ τ v)) t := by
    intro v hv t hMt
    rw [(hM_deriv v hv t hMt).deriv]
    have hX0 : 0 ≤ Φ t v 0 / xs := div_nonneg (hflow.nonneg _ (hflow.mem v hv t) 0) hxs.le
    have hY0 : 0 ≤ Φ t v 1 / ys := div_nonneg (hflow.nonneg _ (hflow.mem v hv t) 1) hys.le
    have hXpos : tx ≠ .quad → 0 < Φ t v 0 / xs := fun hq => by
      by_contra hle; push Not at hle
      have h0 := sepM_eq_zero_iff (α := αx).mpr ⟨hq, hle⟩
      simp only [M, h0, zero_mul] at hMt; exact lt_irrefl 0 hMt
    have hYpos : ty ≠ .quad → 0 < Φ t v 1 / ys := fun hq => by
      by_contra hle; push Not at hle
      have h0 := sepM_eq_zero_iff (α := βy).mpr ⟨hq, hle⟩
      simp only [M, h0, mul_zero] at hMt; exact lt_irrefl 0 hMt
    exact mul_nonneg (mul_nonneg hMt.le hlam.le) (hpos _ _ hX0 hY0 hXpos hYpos)
  -- Show `M` is nondecreasing along every orbit!
  have hM_mono : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → M v ≤ M (Φ t v) := by
    intro v hv t ht
    have hle0 : M (Φ 0 v) ≤ M (Φ t v) := by
      by_cases hM0 : M (Φ 0 v) = 0
      · rw [hM0]; exact hM_nonneg _
      · have hM0_pos : 0 < M (Φ 0 v) := lt_of_le_of_ne (hM_nonneg _) (Ne.symm hM0)
        have hΦc : Continuous (fun τ => Φ τ v) :=
          continuous_iff_continuousAt.mpr fun τ => (hflow.deriv v hv τ).continuousAt
        have hMc : Continuous (fun τ => M (Φ τ v)) :=
          hM_cont.comp_continuous hΦc (hflow.mem v hv)
        let S : Set ℝ := {τ ∈ Icc 0 t | M (Φ τ v) = 0}
        by_cases hS : S.Nonempty
        · have hS_closed : IsClosed S :=
            isClosed_Icc.inter (isClosed_singleton.preimage hMc)
          have hS_bdd : BddBelow S := ⟨0, fun τ hτ => hτ.1.1⟩
          let t1 := sInf S
          have ht1_mem : t1 ∈ S := hS_closed.csInf_mem hS hS_bdd
          have ht1_pos : 0 < t1 := lt_of_le_of_ne ht1_mem.1.1 (fun h => by
            have := ht1_mem.2; rw [← h] at this; exact hM0 this)
          have hpos_on : ∀ τ ∈ interior (Icc 0 t1), 0 < M (Φ τ v) := by
            intro τ hτ
            rw [interior_Icc] at hτ
            by_contra hle; push Not at hle
            have h0 : M (Φ τ v) = 0 := le_antisymm hle (hM_nonneg _)
            have hτS : τ ∈ S := ⟨⟨hτ.1.le, hτ.2.le.trans ht1_mem.1.2⟩, h0⟩
            exact not_lt_of_ge (csInf_le hS_bdd hτS) hτ.2
          have hmon := monotoneOn_of_deriv_nonneg (convex_Icc 0 t1) hMc.continuousOn
            (fun τ hτ => (hM_deriv v hv τ (hpos_on τ hτ)).differentiableAt.differentiableWithinAt)
            (fun τ hτ => hM_deriv_nonneg v hv τ (hpos_on τ hτ))
          have hle := hmon ⟨le_refl 0, ht1_pos.le⟩ ⟨ht1_pos.le, le_refl t1⟩ ht1_pos.le
          linarith [ht1_mem.2]
        · have hpos_on : ∀ τ ∈ interior (Icc 0 t), 0 < M (Φ τ v) := by
            intro τ hτ
            by_contra hle; push Not at hle
            have h0 : M (Φ τ v) = 0 := le_antisymm hle (hM_nonneg _)
            exact hS ⟨τ, interior_subset hτ, h0⟩
          have hmon := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hMc.continuousOn
            (fun τ hτ => (hM_deriv v hv τ (hpos_on τ hτ)).differentiableAt.differentiableWithinAt)
            (fun τ hτ => hM_deriv_nonneg v hv τ (hpos_on τ hτ))
          exact hmon ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    rwa [hflow.zero v hv] at hle0
  obtain ⟨hK0_flow, hK0_ent⟩ := coverEntropy_le_of_lyapunov hflow hlip hM_cont hM_mono
  let K0 : Set (Fin 3 → ℝ) := {v | v ∈ K ∧ ∀ t : ℝ, M (Φ t v) = M v}
  refine hK0_ent.trans ?_
  -- Split `K0 = K_axis ∪ K_line`, both closed and invariant!
  let K_axis : Set (Fin 3 → ℝ) := {v | v ∈ K0 ∧ ∀ t : ℝ, Φ t v 0 * Φ t v 1 = 0}
  let K_line : Set (Fin 3 → ℝ) := {v | v ∈ K0 ∧ ∀ t : ℝ, la * (Φ t v 0 / xs) + lb * (Φ t v 1 / ys) = lc}
  have hΦ_cont : ∀ t : ℝ, ContinuousOn (Φ t) K0 := fun t =>
    (LipschitzOnWith.continuousOn (K := Real.toNNReal (Real.exp ((Lip : ℝ) * |t|)))
      (lipschitzOnWith_iff_dist_le_mul.mpr fun u hu w hw => by
        rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
        exact (dist_flow_le hflow hlip hu.1 hw.1 t).trans_eq (mul_comm _ _)))
  have hKax_closed : IsClosed K_axis := by
    have heq : K_axis = K0 ∩ ⋂ t : ℝ, {v ∈ K0 | Φ t v 0 * Φ t v 1 = 0} := by
      ext v; simp only [K_axis, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun t => ⟨h1, h2 t⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun t => (h2 t).2⟩⟩
    rw [heq]
    refine hK0_flow.compact.isClosed.inter (isClosed_iInter fun t => ?_)
    have hc : ContinuousOn (fun v => Φ t v 0 * Φ t v 1) K0 :=
      ((continuous_apply 0).comp_continuousOn (hΦ_cont t)).mul
        ((continuous_apply 1).comp_continuousOn (hΦ_cont t))
    exact hc.preimage_isClosed_of_isClosed hK0_flow.compact.isClosed isClosed_singleton
  have hKln_closed : IsClosed K_line := by
    have heq : K_line = K0 ∩ ⋂ t : ℝ, {v ∈ K0 | la * (Φ t v 0 / xs) + lb * (Φ t v 1 / ys) = lc} := by
      ext v; simp only [K_line, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun t => ⟨h1, h2 t⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun t => (h2 t).2⟩⟩
    rw [heq]
    refine hK0_flow.compact.isClosed.inter (isClosed_iInter fun t => ?_)
    have hc : ContinuousOn (fun v => la * (Φ t v 0 / xs) + lb * (Φ t v 1 / ys)) K0 :=
      ((((continuous_apply 0).comp_continuousOn (hΦ_cont t)).div_const xs).const_mul la).add
        ((((continuous_apply 1).comp_continuousOn (hΦ_cont t)).div_const ys).const_mul lb)
    exact hc.preimage_isClosed_of_isClosed hK0_flow.compact.isClosed isClosed_singleton
  have hKax_flow : IsCompactInvFlow V K_axis Φ := {
    compact := hK0_flow.compact.of_isClosed_subset hKax_closed (fun _ hv => hv.1)
    nonneg := fun v hv => hflow.nonneg v hv.1.1
    zero := fun v hv => hflow.zero v hv.1.1
    mem := fun v hv t => ⟨hK0_flow.mem v hv.1 t, fun s => by
      rw [← flow_add hflow hlip hv.1.1 s t]; exact hv.2 (s + t)⟩
    deriv := fun v hv => hflow.deriv v hv.1.1
  }
  have hKln_flow : IsCompactInvFlow V K_line Φ := {
    compact := hK0_flow.compact.of_isClosed_subset hKln_closed (fun _ hv => hv.1)
    nonneg := fun v hv => hflow.nonneg v hv.1.1
    zero := fun v hv => hflow.zero v hv.1.1
    mem := fun v hv t => ⟨hK0_flow.mem v hv.1 t, fun s => by
      rw [← flow_add hflow hlip hv.1.1 s t]; exact hv.2 (s + t)⟩
    deriv := fun v hv => hflow.deriv v hv.1.1
  }
  have hK0_eq : K0 = K_axis ∪ K_line := by
    ext v; constructor
    · intro hv
      by_cases hMv : M v = 0
      · left; refine ⟨hv, fun t => ?_⟩
        have hMt : M (Φ t v) = 0 := by rw [hv.2 t, hMv]
        rcases mul_eq_zero.mp hMt with hx0 | hy0
        · have hxle := (sepM_eq_zero_iff.mp hx0).2
          have hxn := hflow.nonneg _ (hflow.mem v hv.1 t) 0
          have hle0 : Φ t v 0 ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hxle hxs.le
            rwa [div_mul_cancel₀ _ hxs.ne'] at this
          have hv0 : Φ t v 0 = 0 := le_antisymm hle0 hxn
          simp [hv0]
        · have hyle := (sepM_eq_zero_iff.mp hy0).2
          have hyn := hflow.nonneg _ (hflow.mem v hv.1 t) 1
          have hle1 : Φ t v 1 ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg hyle hys.le
            rwa [div_mul_cancel₀ _ hys.ne'] at this
          have hv1 : Φ t v 1 = 0 := le_antisymm hle1 hyn
          simp [hv1]
      · have hMv_pos : 0 < M v := lt_of_le_of_ne (hM_nonneg v) (Ne.symm hMv)
        have hdisj_t : ∀ t : ℝ,
            la * (Φ t v 0 / xs) + lb * (Φ t v 1 / ys) = lc ∨
              (Φ t v 0 / xs = 0 ∧ px.1 = 0 ∧ px.2.2.1 = 0 ∧ px.2.2.2.2.2 = 0) ∨
              (Φ t v 1 / ys = 0 ∧ py.1 = 0 ∧ py.2.1 = 0 ∧ py.2.2.2.1 = 0) := by
          intro t
          have hMt_pos : 0 < M (Φ t v) := by rw [hv.2 t]; exact hMv_pos
          have hd0 : deriv (fun τ => M (Φ τ v)) t = 0 := by
            have hconst : (fun τ => M (Φ τ v)) = fun _ => M v := funext hv.2
            rw [hconst]; simp
          rw [(hM_deriv v hv.1 t hMt_pos).deriv] at hd0
          have hexpr0 : -(A * sepDF tx (Φ t v 0 / xs) * evalPoly2 px (Φ t v 0 / xs) (Φ t v 1 / ys) +
              B * sepDF ty (Φ t v 1 / ys) * evalPoly2 py (Φ t v 0 / xs) (Φ t v 1 / ys)) = 0 :=
            (mul_eq_zero.mp hd0).resolve_left (mul_pos hMt_pos hlam).ne'
          have hX0 : 0 ≤ Φ t v 0 / xs := div_nonneg (hflow.nonneg _ (hflow.mem v hv.1 t) 0) hxs.le
          have hY0 : 0 ≤ Φ t v 1 / ys := div_nonneg (hflow.nonneg _ (hflow.mem v hv.1 t) 1) hys.le
          have hXp : tx ≠ .quad → 0 < Φ t v 0 / xs := fun hq => by
            by_contra hle; push Not at hle
            have h0 := sepM_eq_zero_iff (α := αx).mpr ⟨hq, hle⟩
            simp only [M, h0, zero_mul] at hMt_pos; exact lt_irrefl 0 hMt_pos
          have hYp : ty ≠ .quad → 0 < Φ t v 1 / ys := fun hq => by
            by_contra hle; push Not at hle
            have h0 := sepM_eq_zero_iff (α := βy).mpr ⟨hq, hle⟩
            simp only [M, h0, mul_zero] at hMt_pos; exact lt_irrefl 0 hMt_pos
          exact hzero _ _ hX0 hY0 hXp hYp hexpr0
        by_cases hhitx : ∃ t0 : ℝ, Φ t0 v 0 / xs = 0 ∧ px.1 = 0 ∧ px.2.2.1 = 0 ∧ px.2.2.2.2.2 = 0
        · obtain ⟨t0, ht0x, hp1, hp2, hp3⟩ := hhitx
          let Bnd : ℝ := max (R / xs) (R / ys)
          have hBnd0 : 0 ≤ Bnd := le_trans (div_nonneg hR0 hxs.le) (le_max_left _ _)
          obtain ⟨Cp, hCp0, hCp⟩ := poly2_abs_le_of_x_div hp1 hp2 hp3 hBnd0
          have h0_all : ∀ s : ℝ, Φ (t0 + s) v 0 = 0 := by
            refine scalar_gronwall_zero (by positivity : 0 ≤ lam * Cp / xs)
              (fun s => by
                have h := ((hasDerivAt_pi.mp (hflow.deriv v hv.1 (t0 + s))) 0).comp s
                  ((hasDerivAt_id s).const_add t0)
                simpa [Function.comp_def] using h)
              (fun s => by
                rw [hVx _ (hflow.mem v hv.1 (t0 + s))]
                have hxB : |Φ (t0 + s) v 0 / xs| ≤ Bnd := by
                  rw [abs_div, abs_of_pos hxs]
                  exact (div_le_div_of_nonneg_right (hR _ (hflow.mem v hv.1 (t0 + s)) 0) hxs.le).trans (le_max_left _ _)
                have hyB : |Φ (t0 + s) v 1 / ys| ≤ Bnd := by
                  rw [abs_div, abs_of_pos hys]
                  exact (div_le_div_of_nonneg_right (hR _ (hflow.mem v hv.1 (t0 + s)) 1) hys.le).trans (le_max_right _ _)
                have hb := hCp _ _ hxB hyB
                rw [abs_mul, abs_of_pos hlam]
                calc lam * |evalPoly2 px (Φ (t0 + s) v 0 / xs) (Φ (t0 + s) v 1 / ys)|
                    ≤ lam * (Cp * |Φ (t0 + s) v 0 / xs|) :=
                      mul_le_mul_of_nonneg_left hb hlam.le
                  _ = lam * Cp / xs * |Φ (t0 + s) v 0| := by
                      rw [abs_div, abs_of_pos hxs]; ring
              )
              (by simpa [div_eq_zero_iff, hxs.ne'] using ht0x)
          left; refine ⟨hv, fun t => ?_⟩
          have h := h0_all (t - t0); rw [add_sub_cancel] at h; simp [h]
        · by_cases hhity : ∃ t0 : ℝ, Φ t0 v 1 / ys = 0 ∧ py.1 = 0 ∧ py.2.1 = 0 ∧ py.2.2.2.1 = 0
          · obtain ⟨t0, ht0y, hp1, hp2, hp3⟩ := hhity
            let Bnd : ℝ := max (R / xs) (R / ys)
            have hBnd0 : 0 ≤ Bnd := le_trans (div_nonneg hR0 hxs.le) (le_max_left _ _)
            obtain ⟨Cp, hCp0, hCp⟩ := poly2_abs_le_of_y_div hp1 hp2 hp3 hBnd0
            have h0_all : ∀ s : ℝ, Φ (t0 + s) v 1 = 0 := by
              refine scalar_gronwall_zero (by positivity : 0 ≤ lam * Cp / ys)
                (fun s => by
                  have h := ((hasDerivAt_pi.mp (hflow.deriv v hv.1 (t0 + s))) 1).comp s
                    ((hasDerivAt_id s).const_add t0)
                  simpa [Function.comp_def] using h)
                (fun s => by
                  rw [hVy _ (hflow.mem v hv.1 (t0 + s))]
                  have hxB : |Φ (t0 + s) v 0 / xs| ≤ Bnd := by
                    rw [abs_div, abs_of_pos hxs]
                    exact (div_le_div_of_nonneg_right (hR _ (hflow.mem v hv.1 (t0 + s)) 0) hxs.le).trans (le_max_left _ _)
                  have hyB : |Φ (t0 + s) v 1 / ys| ≤ Bnd := by
                    rw [abs_div, abs_of_pos hys]
                    exact (div_le_div_of_nonneg_right (hR _ (hflow.mem v hv.1 (t0 + s)) 1) hys.le).trans (le_max_right _ _)
                  have hb := hCp _ _ hxB hyB
                  rw [abs_mul, abs_of_pos hlam]
                  calc lam * |evalPoly2 py (Φ (t0 + s) v 0 / xs) (Φ (t0 + s) v 1 / ys)|
                      ≤ lam * (Cp * |Φ (t0 + s) v 1 / ys|) :=
                        mul_le_mul_of_nonneg_left hb hlam.le
                    _ = lam * Cp / ys * |Φ (t0 + s) v 1| := by
                        rw [abs_div, abs_of_pos hys]; ring
                )
                (by simpa [div_eq_zero_iff, hys.ne'] using ht0y)
            left; refine ⟨hv, fun t => ?_⟩
            have h := h0_all (t - t0); rw [add_sub_cancel] at h; simp [h]
          · right; refine ⟨hv, fun t => ?_⟩
            rcases hdisj_t t with hln | hbx | hby
            · exact hln
            · exact absurd ⟨t, hbx⟩ hhitx
            · exact absurd ⟨t, hby⟩ hhity
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  change Dynamics.coverEntropy (Φ 1) K0 ≤ 0
  rw [hK0_eq, Dynamics.coverEntropy_union]
  refine max_le ?_ ?_
  · exact coverEntropy_le_zero_of_axes hKax_flow (hlip.mono fun _ hv => hv.1.1)
      (fun v hv => hz v hv.1.1) (fun v hv => by have := hv.2 0; rwa [hflow.zero v hv.1.1] at this)
  · have hlab' : la / xs ≠ 0 ∨ lb / ys ≠ 0 := by
      rcases hlab with ha | hb
      · exact Or.inl (div_ne_zero ha hxs.ne')
      · exact Or.inr (div_ne_zero hb hys.ne')
    exact coverEntropy_le_zero_of_2d_linear_conserved hKln_flow (hlip.mono fun _ hv => hv.1.1)
      (fun v hv => hz v hv.1.1) (la / xs) (lb / ys) hlab' (fun v hv t => by
        have ht := hv.2 t
        have h0 := hv.2 0; rw [hflow.zero v hv.1.1] at h0
        linarith [show la / xs * Φ t v 0 = la * (Φ t v 0 / xs) by ring,
          show lb / ys * Φ t v 1 = lb * (Φ t v 1 / ys) by ring,
          show la / xs * v 0 = la * (v 0 / xs) by ring,
          show lb / ys * v 1 = lb * (v 1 / ys) by ring])

/-- Unified Saddle engine for `#8` (`m = 1`: `fy = 2X - XY - Y`) and `#9` (`m = 2`: `fy = 2X - XY - Y^2`)
with `fx = X (Y - 1)`. -/
private lemma coverEntropy_le_zero_of_saddle
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    {xs ys lam : ℝ} (hxs : 0 < xs) (hys : 0 < ys) (hlam : 0 < lam)
    (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hVx : ∀ w ∈ K, V w 0 = lam * ((w 0 / xs) * (w 1 / ys - 1)))
    (hVy : ∀ w ∈ K, V w 1 = lam * (2 * (w 0 / xs) - (w 0 / xs) * (w 1 / ys) - (w 1 / ys) ^ m)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  let W : (Fin 3 → ℝ) → ℝ := fun w => 3 * w 0 + w 1
  let c0 : ℝ := min (xs / 4) (ys / 4)
  have hc0_pos : 0 < c0 := lt_min (by positivity) (by positivity)
  let L1 : (Fin 3 → ℝ) → ℝ := fun w => -min (W w) c0
  have hW_cont : Continuous W :=
    (Continuous.const_mul (continuous_apply (0 : Fin 3)) 3).add
      (continuous_apply (1 : Fin 3))
  have hL1_cont : ContinuousOn L1 K := (hW_cont.min continuous_const).neg.continuousOn
  have hW_deriv : ∀ v ∈ K, ∀ t : ℝ,
      HasDerivAt (fun τ => W (Φ τ v))
        (lam * (2 * (Φ t v 0 / xs) * (Φ t v 1 / ys) - (Φ t v 0 / xs) - (Φ t v 1 / ys) ^ m)) t := by
    intro v hv t
    have hdx := ((hasDerivAt_pi.mp (hflow.deriv v hv t)) 0).const_mul 3
    have hdy := (hasDerivAt_pi.mp (hflow.deriv v hv t)) 1
    have h := hdx.fun_add hdy
    rw [hVx _ (hflow.mem v hv t), hVy _ (hflow.mem v hv t)] at h
    have hcalc : 3 * (lam * (Φ t v 0 / xs * (Φ t v 1 / ys - 1))) +
        lam * (2 * (Φ t v 0 / xs) - Φ t v 0 / xs * (Φ t v 1 / ys) - (Φ t v 1 / ys) ^ m) =
        lam * (2 * (Φ t v 0 / xs) * (Φ t v 1 / ys) - (Φ t v 0 / xs) - (Φ t v 1 / ys) ^ m) := by ring
    rwa [hcalc] at h
  have hW_neg : ∀ w ∈ K, W w < c0 → w ≠ 0 →
      lam * (2 * (w 0 / xs) * (w 1 / ys) - (w 0 / xs) - (w 1 / ys) ^ m) < 0 := by
    intro w hw hWlt hne
    have hX0 : 0 ≤ w 0 / xs := div_nonneg (hflow.nonneg w hw 0) hxs.le
    have hY0 : 0 ≤ w 1 / ys := div_nonneg (hflow.nonneg w hw 1) hys.le
    have hw1_lt : w 1 < ys / 4 := by
      have : c0 ≤ ys / 4 := min_le_right _ _
      simp only [W] at hWlt; linarith [hflow.nonneg w hw 0]
    have hYlt : w 1 / ys < 1 / 4 := by
      rw [div_lt_iff₀ hys]; linarith
    have hYpow0 : 0 ≤ (w 1 / ys) ^ m := pow_nonneg hY0 m
    have hsum_pos : 0 < w 0 / xs + (w 1 / ys) ^ m := by
      by_contra hle; push Not at hle
      have hXeq : w 0 / xs = 0 := by linarith
      have hYeq : (w 1 / ys) ^ m = 0 := by linarith
      have hY0' : w 1 / ys = 0 := by
        rcases hm with rfl | rfl
        · simpa using hYeq
        · exact sq_eq_zero_iff.mp hYeq
      have h0 : w 0 = 0 := (div_eq_zero_iff.mp hXeq).resolve_right hxs.ne'
      have h1 : w 1 = 0 := (div_eq_zero_iff.mp hY0').resolve_right hys.ne'
      have h2 : w 2 = 0 := hz w hw
      apply hne; ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hneg : 2 * (w 0 / xs) * (w 1 / ys) - (w 0 / xs) - (w 1 / ys) ^ m < 0 := by
      have : 2 * (w 0 / xs) * (w 1 / ys) ≤ (1 / 2) * (w 0 / xs) := by nlinarith
      linarith
    exact mul_neg_of_pos_of_neg hlam hneg
  -- Step 1: `L1` is nondecreasing along orbits!
  have hL1_mono : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → L1 v ≤ L1 (Φ t v) := by
    intro v hv t ht
    simp only [L1, neg_le_neg_iff]
    by_cases hge : c0 ≤ W v
    · rw [min_eq_right hge]; exact min_le_right _ _
    · push Not at hge
      rw [min_eq_left hge.le]
      have hWle : W (Φ t v) ≤ W v := by
        by_contra hgt; push Not at hgt
        by_cases hv0 : v = 0
        · have h0K : (0 : Fin 3 → ℝ) ∈ K := hv0 ▸ hv
          have hV0 : V 0 = 0 := by
            have h0 : V 0 0 = 0 := by rw [hVx 0 h0K]; simp
            have h1 : V 0 1 = 0 := by rw [hVy 0 h0K]; rcases hm with rfl | rfl <;> simp
            have h2 : V 0 2 = 0 := by
              have hmin : IsLocalMin (fun τ => Φ τ 0 2) 0 :=
                Filter.Eventually.of_forall fun τ => by
                  change Φ 0 0 2 ≤ Φ τ 0 2
                  rw [hz _ (hflow.mem 0 h0K τ), hz _ (hflow.mem 0 h0K 0)]
              have := hmin.hasDerivAt_eq_zero ((hasDerivAt_pi.mp (hflow.deriv 0 h0K 0)) 2)
              simpa [hflow.zero 0 h0K] using this
            ext i; fin_cases i
            · exact h0
            · exact h1
            · exact h2
          have hΦ0 : Φ t 0 = 0 := by
            let g : ℝ → ℝ := fun s => ∑ i : Fin 3, (Φ s 0 i) ^ 2
            have hg_deriv : ∀ s, HasDerivAt g (∑ i : Fin 3, 2 * Φ s 0 i * V (Φ s 0) i) s := fun s =>
              HasDerivAt.fun_sum fun i _ => by
                have hi := (hasDerivAt_pi.mp (hflow.deriv 0 h0K s)) i
                have h1 := hi.fun_mul hi
                have hcalc : V (Φ s 0) i * Φ s 0 i + Φ s 0 i * V (Φ s 0) i = 2 * Φ s 0 i * V (Φ s 0) i := by ring
                simpa [sq, hcalc] using h1
            have hg_bd : ∀ s, |∑ i : Fin 3, 2 * Φ s 0 i * V (Φ s 0) i| ≤ (6 * (Lip : ℝ)) * |g s| := fun s => by
              have hlip_s : ‖V (Φ s 0)‖ ≤ (Lip : ℝ) * ‖Φ s 0‖ := by
                have hd := lipschitzOnWith_iff_dist_le_mul.mp hlip (Φ s 0) (hflow.mem 0 h0K s) 0 h0K
                simpa [dist_eq_norm, hV0] using hd
              have hnsq : ‖Φ s 0‖ ^ 2 ≤ g s := by
                obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
                  (fun i => ‖Φ s 0 i‖) Finset.univ_nonempty
                have hi0_eq : ‖Φ s 0‖ = ‖Φ s 0 i0‖ := le_antisymm
                  ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi0 j (Finset.mem_univ j))
                  (norm_le_pi_norm (Φ s 0) i0)
                rw [hi0_eq, Real.norm_eq_abs, sq_abs]
                exact Finset.single_le_sum (f := fun j : Fin 3 => (Φ s 0 j) ^ 2)
                  (fun j _ => sq_nonneg _) (Finset.mem_univ i0)
              have hg0 : 0 ≤ g s := Finset.sum_nonneg fun i _ => sq_nonneg _
              calc |∑ i : Fin 3, 2 * Φ s 0 i * V (Φ s 0) i|
                  ≤ ∑ i : Fin 3, |2 * Φ s 0 i * V (Φ s 0) i| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i : Fin 3, (2 * (Lip : ℝ)) * g s := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    have h1 : |Φ s 0 i| ≤ ‖Φ s 0‖ := norm_le_pi_norm (Φ s 0) i
                    have h2 : |V (Φ s 0) i| ≤ ‖V (Φ s 0)‖ := norm_le_pi_norm (V (Φ s 0)) i
                    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                    have h4 := mul_le_mul h1 (h2.trans hlip_s) (abs_nonneg _) (norm_nonneg _)
                    have h5 : ‖Φ s 0‖ * ((Lip : ℝ) * ‖Φ s 0‖) = (Lip : ℝ) * ‖Φ s 0‖ ^ 2 := by ring
                    have h6 := mul_le_mul_of_nonneg_left hnsq Lip.coe_nonneg
                    linarith
                _ = (6 * (Lip : ℝ)) * |g s| := by rw [abs_of_nonneg hg0]; simp; ring
            have hgz := scalar_gronwall_zero (by positivity : 0 ≤ 6 * (Lip : ℝ)) hg_deriv hg_bd
              (by simp [g, hflow.zero 0 h0K]) t
            ext i
            have hle : (Φ t 0 i) ^ 2 ≤ g t :=
              Finset.single_le_sum (f := fun j : Fin 3 => (Φ t 0 j) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            simpa using sq_eq_zero_iff.mp (le_antisymm (hgz ▸ hle) (sq_nonneg _))
          rw [hv0, hΦ0] at hgt; exact lt_irrefl _ hgt
        · have hWv_pos : 0 < W v := by
            by_contra hle; push Not at hle
            have hx0 : v 0 = 0 := by simp only [W] at hle; linarith [hflow.nonneg v hv 0, hflow.nonneg v hv 1]
            have hy0 : v 1 = 0 := by simp only [W] at hle; linarith [hflow.nonneg v hv 0, hflow.nonneg v hv 1]
            apply hv0; ext i; fin_cases i
            · exact hx0
            · exact hy0
            · exact hz v hv
          have hWc : Continuous (fun τ => W (Φ τ v)) :=
            hW_cont.comp (continuous_iff_continuousAt.mpr fun τ => (hflow.deriv v hv τ).continuousAt)
          let S : Set ℝ := {τ ∈ Icc 0 t | W (Φ τ v) ≤ W v}
          have hS_ne : S.Nonempty := ⟨0, ⟨le_refl 0, ht⟩, by rw [hflow.zero v hv]⟩
          have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hWc)
          have hS_bdd : BddAbove S := ⟨t, fun τ hτ => hτ.1.2⟩
          let t1 := sSup S
          have ht1_mem : t1 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
          have ht1_lt : t1 < t := lt_of_le_of_ne ht1_mem.1.2 (fun h => by
            have := ht1_mem.2; rw [h] at this; linarith)
          have ht1_eq : W (Φ t1 v) = W v := by
            by_contra hne
            have hlt : W (Φ t1 v) < W v := lt_of_le_of_ne ht1_mem.2 hne
            obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hWc.continuousAt (W v - W (Φ t1 v)) (by linarith)
            let s := min t (t1 + δ / 2)
            have hs_gt : t1 < s := lt_min ht1_lt (by linarith)
            have hsd : dist s t1 < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
              have : s ≤ t1 + δ / 2 := min_le_right _ _; linarith
            have hWs : W (Φ s v) ≤ W v := by
              have := hδ hsd; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
            have hsS : s ∈ S := ⟨⟨ht1_mem.1.1.trans hs_gt.le, min_le_left _ _⟩, hWs⟩
            exact not_lt_of_ge (le_csSup hS_bdd hsS) hs_gt
          have hne_t1 : Φ t1 v ≠ 0 := by
            intro h0; rw [h0] at ht1_eq; simp [W] at ht1_eq; linarith
          have hd_neg := hW_neg _ (hflow.mem v hv t1) (by rw [ht1_eq]; exact hge) hne_t1
          have hd := hW_deriv v hv t1
          have htend := hd.tendsto_slope_zero_right
          rw [Metric.tendsto_nhds] at htend
          have hev := htend (-lam * (2 * (Φ t1 v 0 / xs) * (Φ t1 v 1 / ys) - (Φ t1 v 0 / xs) - (Φ t1 v 1 / ys) ^ m))
            (by linarith)
          rw [Filter.eventually_iff_exists_mem] at hev
          obtain ⟨U, hU, hUsub⟩ := hev
          rw [Metric.mem_nhdsWithin_iff] at hU
          obtain ⟨b, hbpos, hbsub⟩ := hU
          let h_step : ℝ := min (b / 2) ((t - t1) / 2)
          have hh_pos : 0 < h_step := lt_min (by linarith) (by linarith)
          have hh_in : h_step ∈ U := hbsub ⟨by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
            exact (min_le_left _ _).trans_lt (by linarith), hh_pos⟩
          have hslope := hUsub h_step hh_in
          rw [Real.dist_eq] at hslope
          have hslope_neg : (W (Φ (t1 + h_step) v) - W (Φ t1 v)) / h_step < 0 := by
            have := (abs_lt.mp hslope).2
            simp only [smul_eq_mul, inv_mul_eq_div] at this
            linarith
          have hW_lt : W (Φ (t1 + h_step) v) < W v := by
            have hmul := mul_neg_of_neg_of_pos hslope_neg hh_pos
            rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
            linarith
          have hsS : t1 + h_step ∈ S :=
            ⟨⟨by linarith [ht1_mem.1.1], by linarith [min_le_right (b / 2) ((t - t1) / 2)]⟩, hW_lt.le⟩
          linarith [le_csSup hS_bdd hsS]
      exact (min_le_left _ _).trans hWle
  obtain ⟨hK1_flow, hK1_ent⟩ := coverEntropy_le_of_lyapunov hflow hlip hL1_cont hL1_mono
  let K1 : Set (Fin 3 → ℝ) := {v | v ∈ K ∧ ∀ t : ℝ, L1 (Φ t v) = L1 v}
  refine hK1_ent.trans ?_
  let K0pt : Set (Fin 3 → ℝ) := {v | v ∈ K1 ∧ v = 0}
  let K2 : Set (Fin 3 → ℝ) := {v | v ∈ K1 ∧ c0 ≤ W v}
  have hK1_eq : K1 = K0pt ∪ K2 := by
    ext v; constructor
    · intro hv
      by_cases hv0 : v = 0
      · exact Or.inl ⟨hv, hv0⟩
      · right; refine ⟨hv, ?_⟩
        by_contra hlt; push Not at hlt
        have hd_neg := hW_neg v hv.1 hlt hv0
        have hd := hW_deriv v hv.1 0
        rw [hflow.zero v hv.1] at hd
        have hconst : ∀ t : ℝ, min (W (Φ t v)) c0 = W v := fun t => by
          have h := hv.2 t; simp only [L1, min_eq_left hlt.le] at h; linarith
        have hWc : Continuous (fun τ => W (Φ τ v)) :=
          hW_cont.comp (continuous_iff_continuousAt.mpr fun τ => (hflow.deriv v hv.1 τ).continuousAt)
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hWc.continuousAt (x := 0)) (c0 - W v) (by linarith)
        have hev : (fun τ => W (Φ τ v)) =ᶠ[nhds 0] (fun _ => W v) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with τ hτ
          have hltτ : W (Φ τ v) < c0 := by
            have := hδ hτ; rw [hflow.zero v hv.1, Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
          have hc := hconst τ
          rwa [min_eq_left hltτ.le] at hc
        have hd0 : deriv (fun τ => W (Φ τ v)) 0 = 0 := by
          rw [hev.deriv_eq]; simp
        rw [hd.deriv] at hd0; linarith
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  change Dynamics.coverEntropy (Φ 1) K1 ≤ 0
  rw [hK1_eq, Dynamics.coverEntropy_union]
  refine max_le ?_ ?_
  · have h0_ent : Dynamics.coverEntropy (Φ 1) {(0 : Fin 3 → ℝ)} ≤ 0 :=
      coverEntropy_le_zero_of_poly_cover fun ε hε => ⟨1, 0, fun n _ => by
        refine (coverMincard_le_of_coloring (ι := Unit) (fun _ => ()) fun x hx y hy _ k _ => ?_).trans (by simp)
        rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; simp [hε]⟩
    exact (Dynamics.coverEntropy_monotone (Φ 1) (show K0pt ⊆ {0} from fun _ hv => hv.2)).trans h0_ent
  · have hK2_closed : IsClosed K2 := hK1_flow.compact.isClosed.inter (isClosed_Ici.preimage hW_cont)
    have hK2_flow : IsCompactInvFlow V K2 Φ := {
      compact := hK1_flow.compact.of_isClosed_subset hK2_closed (fun _ hv => hv.1)
      nonneg := fun v hv => hflow.nonneg v hv.1.1
      zero := fun v hv => hflow.zero v hv.1.1
      mem := fun v hv t => ⟨hK1_flow.mem v hv.1 t, by
        have h := hv.1.2 t; simp only [L1, min_eq_right hv.2] at h
        have hmin : min (W (Φ t v)) c0 = c0 := by linarith
        exact hmin ▸ min_le_left (W (Φ t v)) c0⟩
      deriv := fun v hv => hflow.deriv v hv.1.1
    }
    obtain ⟨R, hR0, hR⟩ := norm_le_of_compact hK2_flow.compact
    have hK2_pos : ∀ v ∈ K2, 0 < v 0 ∧ 0 < v 1 := by
      intro v hv
      have hx_pos : 0 < v 0 := by
        by_contra hle; push Not at hle
        have hx0 : v 0 = 0 := le_antisymm hle (hflow.nonneg v hv.1.1 0)
        have hx_all : ∀ t : ℝ, Φ t v 0 = 0 := by
          refine scalar_gronwall_zero (by positivity : 0 ≤ lam * (R / ys + 1) / xs)
            (fun t => (hasDerivAt_pi.mp (hflow.deriv v hv.1.1 t)) 0)
            (fun t => by
              rw [hVx _ (hflow.mem v hv.1.1 t)]
              have h1 : lam * (Φ t v 0 / xs * (Φ t v 1 / ys - 1)) =
                  lam * (Φ t v 1 / ys - 1) / xs * Φ t v 0 := by ring
              rw [h1, abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hxs]
              have hbd : |Φ t v 1 / ys - 1| ≤ R / ys + 1 := by
                calc |Φ t v 1 / ys - 1|
                    ≤ |Φ t v 1 / ys| + |1| := abs_sub _ _
                  _ = |Φ t v 1| / ys + 1 := by rw [abs_div, abs_of_pos hys, abs_one]
                  _ ≤ R / ys + 1 := by
                      linarith [div_le_div_of_nonneg_right (hR _ (hK2_flow.mem v hv t) 1) hys.le]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hlam.le) hxs.le) (abs_nonneg _))
            (by rw [hflow.zero v hv.1.1]; exact hx0)
        let c : ℝ := lam * (c0 / ys) ^ m
        have hc_pos : 0 < c := by positivity
        have hY_dec : ∀ t ≥ 0, Φ t v 1 ≤ v 1 - c * t := by
          intro t ht
          have hf_deriv : ∀ τ : ℝ, HasDerivAt (fun s => Φ s v 1 + c * s)
              (-lam * (Φ τ v 1 / ys) ^ m + c) τ := fun τ => by
            have hd1 := (hasDerivAt_pi.mp (hflow.deriv v hv.1.1 τ)) 1
            rw [hVy _ (hflow.mem v hv.1.1 τ), hx_all τ] at hd1
            have hd2 := (hasDerivAt_id τ).const_mul c
            have h := hd1.fun_add hd2
            have hcalc : lam * (2 * (0 / xs) - 0 / xs * (Φ τ v 1 / ys) - (Φ τ v 1 / ys) ^ m) + c * 1 =
                -lam * (Φ τ v 1 / ys) ^ m + c := by ring
            rwa [hcalc] at h
          have hant := antitone_of_deriv_nonpos (fun τ => (hf_deriv τ).differentiableAt) fun τ => by
            rw [(hf_deriv τ).deriv]
            have hWτ := (hK2_flow.mem v hv τ).2
            simp only [W, hx_all τ, mul_zero, zero_add] at hWτ
            have hYge : c0 / ys ≤ Φ τ v 1 / ys := div_le_div_of_nonneg_right hWτ hys.le
            have hpow : (c0 / ys) ^ m ≤ (Φ τ v 1 / ys) ^ m := pow_le_pow_left₀ (by positivity) hYge m
            have : lam * (c0 / ys) ^ m ≤ lam * (Φ τ v 1 / ys) ^ m :=
              mul_le_mul_of_nonneg_left hpow hlam.le
            simp only [c]; linarith
          have hle := hant ht
          dsimp only at hle
          rw [hflow.zero v hv.1.1] at hle
          linarith
        have hT := hY_dec ((v 1 + 1) / c) (div_nonneg (by linarith [hflow.nonneg v hv.1.1 1]) hc_pos.le)
        have hcalc : c * ((v 1 + 1) / c) = v 1 + 1 := by field_simp [hc_pos.ne']
        rw [hcalc] at hT
        linarith [hflow.nonneg _ (hflow.mem v hv.1.1 ((v 1 + 1) / c)) 1]
      refine ⟨hx_pos, ?_⟩
      by_contra hle; push Not at hle
      have hy0 : v 1 = 0 := le_antisymm hle (hflow.nonneg v hv.1.1 1)
      have hmin : IsLocalMin (fun τ => Φ τ v 1) 0 :=
        Filter.Eventually.of_forall fun τ => by
          dsimp only; rw [hflow.zero v hv.1.1, hy0]; exact hflow.nonneg _ (hflow.mem v hv.1.1 τ) 1
      have hd0 := hmin.hasDerivAt_eq_zero ((hasDerivAt_pi.mp (hflow.deriv v hv.1.1 0)) 1)
      rw [hflow.zero v hv.1.1, hVy v hv.1.1, hy0] at hd0
      have hpow0 : (0 / ys) ^ m = 0 := by rcases hm with rfl | rfl <;> simp
      rw [hpow0] at hd0
      have hpos_rhs : 0 < lam * (2 * (v 0 / xs) - (v 0 / xs) * (0 / ys) - 0) := by
        simp only [zero_div, mul_zero, sub_zero]
        have : 0 < v 0 / xs := div_pos hx_pos hxs
        positivity
      linarith
    -- Step 3: Volterra-difference Lyapunov `L2(w) = xs * (X - log X) - ys * (Y - log Y)` on `K2`!
    let L2 : (Fin 3 → ℝ) → ℝ := fun w =>
      xs * (w 0 / xs - Real.log (w 0 / xs)) - ys * (w 1 / ys - Real.log (w 1 / ys))
    have hL2_cont : ContinuousOn L2 K2 := by
      have hx_c : Continuous (fun p : Fin 3 → ℝ => p 0 / xs) :=
        (continuous_apply (0 : Fin 3) : Continuous fun p : Fin 3 → ℝ => p 0).div_const xs
      have hy_c : Continuous (fun p : Fin 3 → ℝ => p 1 / ys) :=
        (continuous_apply (1 : Fin 3) : Continuous fun p : Fin 3 → ℝ => p 1).div_const ys
      have hc0 : ContinuousOn (fun w : Fin 3 → ℝ => Real.log (w 0 / xs)) K2 :=
        fun w hw => (ContinuousAt.comp (g := Real.log) (f := fun p : Fin 3 → ℝ => p 0 / xs)
          (Real.continuousAt_log (div_pos (hK2_pos w hw).1 hxs).ne') hx_c.continuousAt).continuousWithinAt
      have hc1 : ContinuousOn (fun w : Fin 3 → ℝ => Real.log (w 1 / ys)) K2 :=
        fun w hw => (ContinuousAt.comp (g := Real.log) (f := fun p : Fin 3 → ℝ => p 1 / ys)
          (Real.continuousAt_log (div_pos (hK2_pos w hw).2 hys).ne') hy_c.continuousAt).continuousWithinAt
      exact ((hx_c.continuousOn.sub hc0).const_mul xs).sub ((hy_c.continuousOn.sub hc1).const_mul ys)
    have hL2_deriv : ∀ v ∈ K2, ∀ t : ℝ,
        HasDerivAt (fun τ => L2 (Φ τ v))
          (lam * (2 * (Φ t v 0 / xs) + ((m : ℝ) - 1) * (Φ t v 1 / ys)) *
            (Φ t v 1 / ys - 1) ^ 2 / (Φ t v 1 / ys)) t := by
      intro v hv t
      have hmem := hK2_flow.mem v hv t
      have hXp : 0 < Φ t v 0 / xs := div_pos (hK2_pos _ hmem).1 hxs
      have hYp : 0 < Φ t v 1 / ys := div_pos (hK2_pos _ hmem).2 hys
      have hdX : HasDerivAt (fun τ => Φ τ v 0 / xs)
          (lam * ((Φ t v 0 / xs) * (Φ t v 1 / ys - 1)) / xs) t := by
        have h := ((hasDerivAt_pi.mp (hflow.deriv v hv.1.1 t)) 0).div_const xs
        rwa [hVx _ hmem.1.1] at h
      have hdY : HasDerivAt (fun τ => Φ τ v 1 / ys)
          (lam * (2 * (Φ t v 0 / xs) - (Φ t v 0 / xs) * (Φ t v 1 / ys) - (Φ t v 1 / ys) ^ m) / ys) t := by
        have h := ((hasDerivAt_pi.mp (hflow.deriv v hv.1.1 t)) 1).div_const ys
        rwa [hVy _ hmem.1.1] at h
      have h1 := (hdX.fun_sub (hdX.log hXp.ne')).const_mul xs
      have h2 := (hdY.fun_sub (hdY.log hYp.ne')).const_mul ys
      have h3 := h1.fun_sub h2
      have halg : ∀ X Y : ℝ, X ≠ 0 → Y ≠ 0 →
          xs * (lam * (X * (Y - 1)) / xs - lam * (X * (Y - 1)) / xs / X) -
            ys * (lam * (2 * X - X * Y - Y ^ m) / ys - lam * (2 * X - X * Y - Y ^ m) / ys / Y) =
          lam * (2 * X + ((m : ℝ) - 1) * Y) * (Y - 1) ^ 2 / Y := by
        intro X Y hXn hYn
        rcases hm with rfl | rfl
        · push_cast; field_simp [hXn, hYn, hxs.ne', hys.ne']; ring
        · push_cast; field_simp [hXn, hYn, hxs.ne', hys.ne']; ring
      rwa [halg (Φ t v 0 / xs) (Φ t v 1 / ys) hXp.ne' hYp.ne'] at h3
    have hL2_mono : ∀ v ∈ K2, ∀ t : ℝ, 0 ≤ t → L2 v ≤ L2 (Φ t v) := by
      intro v hv t ht
      have hmon := monotone_of_deriv_nonneg (fun τ => (hL2_deriv v hv τ).differentiableAt) fun τ => by
        rw [(hL2_deriv v hv τ).deriv]
        have hmem := hK2_flow.mem v hv τ
        have hXp : 0 < Φ τ v 0 / xs := div_pos (hK2_pos _ hmem).1 hxs
        have hYp : 0 < Φ τ v 1 / ys := div_pos (hK2_pos _ hmem).2 hys
        have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by rcases hm with rfl | rfl <;> norm_num
        positivity
      have hle := hmon ht
      dsimp only at hle
      rwa [hflow.zero v hv.1.1] at hle
    obtain ⟨hK3_flow, hK3_ent⟩ := coverEntropy_le_of_lyapunov hK2_flow (hlip.mono fun _ hv => hv.1.1) hL2_cont hL2_mono
    refine hK3_ent.trans ?_
    exact coverEntropy_le_zero_of_2d_linear_conserved hK3_flow (hlip.mono fun _ hv => hv.1.1.1)
      (fun v hv => hz v hv.1.1.1) 0 1 (Or.inr one_ne_zero) fun v hv t => by
        have hvy_at : ∀ w ∈ ({w | w ∈ K2 ∧ ∀ s : ℝ, L2 (Φ s w) = L2 w} : Set (Fin 3 → ℝ)), w 1 = ys := by
          intro w hw
          have hd0 : deriv (fun τ => L2 (Φ τ w)) 0 = 0 := by
            have hc : (fun τ => L2 (Φ τ w)) = fun _ => L2 w := funext hw.2
            rw [hc]; simp
          rw [(hL2_deriv w hw.1 0).deriv, hflow.zero w hw.1.1.1] at hd0
          have hXp : 0 < w 0 / xs := div_pos (hK2_pos w hw.1).1 hxs
          have hYp : 0 < w 1 / ys := div_pos (hK2_pos w hw.1).2 hys
          have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by rcases hm with rfl | rfl <;> norm_num
          have hfac_pos : 0 < lam * (2 * (w 0 / xs) + ((m : ℝ) - 1) * (w 1 / ys)) := by positivity
          have hsq0 : (w 1 / ys - 1) ^ 2 = 0 := by
            have hnum := (div_eq_zero_iff.mp hd0).resolve_right hYp.ne'
            exact (mul_eq_zero.mp hnum).resolve_left hfac_pos.ne'
          have hy1 : w 1 / ys = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          rwa [div_eq_one_iff_eq hys.ne'] at hy1
        have h1 := hvy_at (Φ t v) (hK3_flow.mem v hv t)
        have h0 := hvy_at v hv
        simp [h1, h0]

/-- Swapping coordinates `0` and `1` is an isometry preserving `IsCompactInvFlow` and zero entropy. -/
private def swapXY (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => if i = 0 then w 1 else if i = 1 then w 0 else w 2

private lemma swapXY_invol (w : Fin 3 → ℝ) : swapXY (swapXY w) = w := by
  ext i; fin_cases i <;> simp [swapXY]

private lemma swapXY_isometry : Isometry swapXY := by
  rw [isometry_iff_dist_eq]
  intro u w
  simp only [dist_eq_norm, Pi.norm_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun j : Fin 3 => ‖(u - w) j‖₊) (Finset.mem_univ (1 : Fin 3))
    · exact Finset.le_sup (f := fun j : Fin 3 => ‖(u - w) j‖₊) (Finset.mem_univ (0 : Fin 3))
    · exact Finset.le_sup (f := fun j : Fin 3 => ‖(u - w) j‖₊) (Finset.mem_univ (2 : Fin 3))
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun j : Fin 3 => ‖(swapXY u - swapXY w) j‖₊) (Finset.mem_univ (1 : Fin 3))
    · exact Finset.le_sup (f := fun j : Fin 3 => ‖(swapXY u - swapXY w) j‖₊) (Finset.mem_univ (0 : Fin 3))
    · exact Finset.le_sup (f := fun j : Fin 3 => ‖(swapXY u - swapXY w) j‖₊) (Finset.mem_univ (2 : Fin 3))

private lemma coverEntropy_le_of_swapXY
    {K : Set (Fin 3 → ℝ)} {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (h : Dynamics.coverEntropy (fun w => swapXY (T (swapXY w))) (swapXY '' K) ≤ 0) :
    Dynamics.coverEntropy T K ≤ 0 := by
  have hsem : Function.Semiconj swapXY (fun w => swapXY (T (swapXY w))) T := fun w => by
    simp [swapXY_invol]
  have himg : swapXY '' (swapXY '' K) = K := by
    ext w; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [swapXY_invol],
      fun hw => ⟨swapXY w, ⟨w, hw, rfl⟩, swapXY_invol w⟩⟩
  have hle := Dynamics.coverEntropy_image_le_of_uniformContinuous hsem swapXY_isometry.uniformContinuous (swapXY '' K)
  rw [himg] at hle
  exact hle.trans h

private lemma isCompactInvFlow_swapXY
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hflow : IsCompactInvFlow V K Φ) :
    IsCompactInvFlow (fun w => swapXY (V (swapXY w))) (swapXY '' K) (fun t w => swapXY (Φ t (swapXY w))) := {
  compact := hflow.compact.image swapXY_isometry.continuous
  nonneg := fun w hw i => by
    obtain ⟨u, hu, rfl⟩ := hw
    fin_cases i
    · exact hflow.nonneg u hu 1
    · exact hflow.nonneg u hu 0
    · exact hflow.nonneg u hu 2
  zero := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := hw
    simp [swapXY_invol, hflow.zero u hu]
  mem := fun w hw t => by
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨Φ t u, hflow.mem u hu t, by simp [swapXY_invol]⟩
  deriv := fun w hw t => by
    obtain ⟨u, hu, rfl⟩ := hw
    rw [hasDerivAt_pi]
    intro i
    have hd := hasDerivAt_pi.mp (hflow.deriv u hu t)
    fin_cases i
    · simpa [swapXY, swapXY_invol] using hd 1
    · simpa [swapXY, swapXY_invol] using hd 0
    · simpa [swapXY, swapXY_invol] using hd 2
}

private lemma lipschitzOnWith_swapXY
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)} {Lip : NNReal}
    (hlip : LipschitzOnWith Lip V K) :
    LipschitzOnWith Lip (fun w => swapXY (V (swapXY w))) (swapXY '' K) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [swapXY_isometry.dist_eq, swapXY_invol, swapXY_invol, swapXY_isometry.dist_eq]
  exact hlip u hu w hw

/-! ### Section 4.5: All 32 Canonical Normalized 2D ODEs -/

/-- The 32 canonical normalized 2D ODEs (modulo `X ↔ Y` swap) for non-monotone, non-1D-factored
3-reaction bimolecular networks with strictly positive right kernel. -/
private def knownODE (i : Fin 32) : Poly2 × Poly2 :=
  match i.1 with
  | 0 => ((0, -3, 4, 0, -1, 0), (0, 3, -2, 0, -1, 0))
  | 1 => ((0, -2, 0, 0, -1, 3), (0, 4, 0, 0, -1, -3))
  | 2 => ((0, -2, 2, 0, 0, 0), (0, 2, -1, 0, -1, 0))
  | 3 => ((0, -2, 2, 0, 0, 0), (0, 4, -1, 0, -3, 0))
  | 4 => ((0, -1, 0, -2, 3, 0), (0, 2, 0, 1, -3, 0))
  | 5 => ((0, -1, 0, 0, -1, 2), (0, 2, 0, 0, 0, -2))
  | 6 => ((0, -1, 0, 0, 0, 1), (0, 2, 0, 0, -1, -1))
  | 7 => ((0, -1, 0, 0, 1, 0), (0, 0, 1, 0, -1, 0))
  | 8 => ((0, -1, 0, 0, 1, 0), (0, 2, -1, 0, -1, 0))
  | 9 => ((0, -1, 0, 0, 1, 0), (0, 2, 0, 0, -1, -1))
  | 10 => ((0, -1, 0, 0, 1, 0), (1, 0, 0, 0, -1, 0))
  | 11 => ((0, -1, 1, 0, 0, 0), (0, 2, -1, 0, -1, 0))
  | 12 => ((0, -1, 2, 0, -1, 0), (0, 2, -1, 0, -1, 0))
  | 13 => ((0, 0, 0, -2, 2, 0), (0, 0, 1, 1, -2, 0))
  | 14 => ((0, 0, 0, -2, 2, 0), (0, 1, 0, 1, -2, 0))
  | 15 => ((0, 0, 0, -2, 2, 0), (1, 0, 0, 1, -2, 0))
  | 16 => ((0, 0, 0, -1, 1, 0), (0, 0, 1, 0, -1, 0))
  | 17 => ((0, 0, 0, -1, 1, 0), (1, 0, 0, 0, -1, 0))
  | 18 => ((0, 0, 0, 0, -1, 1), (0, 0, 1, 0, 1, -2))
  | 19 => ((0, 0, 0, 0, -1, 1), (0, 0, 2, 0, -1, -1))
  | 20 => ((0, 0, 0, 0, -1, 1), (0, 0, 3, 0, -1, -2))
  | 21 => ((0, 0, 0, 0, -1, 1), (0, 1, 0, 0, 0, -1))
  | 22 => ((0, 0, 0, 0, -1, 1), (0, 1, 0, 0, 1, -2))
  | 23 => ((0, 0, 0, 0, -1, 1), (0, 2, 0, 0, -1, -1))
  | 24 => ((0, 0, 0, 0, -1, 1), (0, 2, 0, 0, 0, -2))
  | 25 => ((0, 0, 0, 0, -1, 1), (0, 3, 0, 0, -1, -2))
  | 26 => ((0, 0, 0, 0, -1, 1), (1, 0, 0, 0, 1, -2))
  | 27 => ((0, 0, 0, 0, -1, 1), (2, 0, 0, 0, -1, -1))
  | 28 => ((0, 0, 0, 0, -1, 1), (3, 0, 0, 0, -1, -2))
  | 29 => ((1, -2, 0, 0, 1, 0), (1, 0, 0, 0, -1, 0))
  | 30 => ((1, 0, 0, -4, 3, 0), (1, 0, 0, 2, -3, 0))
  | _ => ((1, 0, 0, -2, 1, 0), (1, 0, 0, 0, -1, 0))

private lemma quad_pos_and_zero {a b c v1 v2 q : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hdisc : 4 * a * c - b ^ 2 = q * (v2 - 1) ^ 2) :
    0 ≤ a * v1 ^ 2 + b * v1 + c ∧ (a * v1 ^ 2 + b * v1 + c = 0 → v2 = 1) := by
  have h4 : 4 * a * (a * v1 ^ 2 + b * v1 + c) = (2 * a * v1 + b) ^ 2 + q * (v2 - 1) ^ 2 := by
    nlinarith [hdisc]
  constructor
  · have hnn : 0 ≤ 4 * a * (a * v1 ^ 2 + b * v1 + c) := by
      rw [h4]; exact add_nonneg (sq_nonneg _) (mul_nonneg hq.le (sq_nonneg _))
    nlinarith
  · intro h0
    rw [h0, mul_zero] at h4
    have hsq : q * (v2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a * v1 + b), sq_nonneg (v2 - 1)]
    have h1 := (mul_eq_zero.mp hsq).resolve_left hq.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)

private lemma knownODE_0_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -3, 4, 0, -1, 0) X Y + (3 : ℝ) * sepDF .vol Y * evalPoly2 (0, 3, -2, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -3, 4, 0, -1, 0) X Y + (3 : ℝ) * sepDF .vol Y * evalPoly2 (0, 3, -2, 0, -1, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (4 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (3 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -3, 4, 0, -1, 0) X Y +
      (3 : ℝ) * sepDF .vol Y * evalPoly2 (0, 3, -2, 0, -1, 0) X Y) = ((4*X ^ 2 + X + 4) * Y ^ 2 + (-9*X ^ 2 - 9*X) * Y + (9*X ^ 2)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 4*X ^ 2 + X + 4) (b := -9*X ^ 2 - 9*X) (c := 9*X ^ 2) (v1 := Y) (v2 := X) (q := 63*X ^ 2) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_1_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.inv ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 0, 0, -1, 3) X Y + (1 : ℝ) * sepDF .inv Y * evalPoly2 (0, 4, 0, 0, -1, -3) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 0, 0, -1, 3) X Y + (1 : ℝ) * sepDF .inv Y * evalPoly2 (0, 4, 0, 0, -1, -3) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (3 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (4 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 0, 0, -1, 3) X Y +
      (1 : ℝ) * sepDF .inv Y * evalPoly2 (0, 4, 0, 0, -1, -3) X Y) = ((2*Y ^ 3 - 2*Y ^ 2 - Y + 4) * X ^ 2 + (-Y ^ 3 - 5*Y ^ 2) * X + (3*Y ^ 4)) / (X*Y ^ 2) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 2*Y ^ 3 - 2*Y ^ 2 - Y + 4) (b := -Y ^ 3 - 5*Y ^ 2) (c := 3*Y ^ 4) (v1 := X) (v2 := Y) (q := 24*Y ^ 5 + 23*Y ^ 4) (by nlinarith [mul_nonneg hYp.le (sq_nonneg (Y - 1)), sq_nonneg (4 * Y - 3)]) (by positivity) (by ring)
  have hden : 0 < (X*Y ^ 2) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_2_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 2, 0, 0, 0) X Y + (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 2, 0, 0, 0) X Y + (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 2, 0, 0, 0) X Y +
      (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) = ((2*X ^ 2 + 2) * Y ^ 2 + (-4*X ^ 2 - 4*X) * Y + (4*X ^ 2)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 2*X ^ 2 + 2) (b := -4*X ^ 2 - 4*X) (c := 4*X ^ 2) (v1 := Y) (v2 := X) (q := 16*X ^ 2) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_3_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 2, 0, 0, 0) X Y + (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 4, -1, 0, -3, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 2, 0, 0, 0) X Y + (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 4, -1, 0, -3, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (4 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -2, 2, 0, 0, 0) X Y +
      (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 4, -1, 0, -3, 0) X Y) = ((6*X ^ 2 + 2) * Y ^ 2 + (-12*X ^ 2 - 4*X) * Y + (8*X ^ 2)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 6*X ^ 2 + 2) (b := -12*X ^ 2 - 4*X) (c := 8*X ^ 2) (v1 := Y) (v2 := X) (q := 48*X ^ 2) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_4_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.quad ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, -1, 0, -2, 3, 0) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 2, 0, 1, -3, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, -1, 0, -2, 3, 0) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 2, 0, 1, -3, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (1 : ℤ) = 0)) := by
  intro X Y hX0 _hY0 _hXpos _hYpos
  have heq : -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, -1, 0, -2, 3, 0) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 2, 0, 1, -3, 0) X Y) = (3*X) * Y ^ 2 + (-4*X ^ 2 - 2*X) * Y + (2*X ^ 3 + X) := by
    simp only [sepDF, evalPoly2]; push_cast; ring
  rw [heq]
  rcases eq_or_lt_of_le hX0 with rfl | hXp
  · refine ⟨by norm_num, fun _ => Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  have hq := quad_pos_and_zero (a := 3*X) (b := -4*X ^ 2 - 2*X) (c := 2*X ^ 3 + X) (v1 := Y) (v2 := X) (q := 8*X ^ 2) (by positivity) (by positivity) (by ring)
  exact ⟨hq.1, fun h0 => Or.inl (by linarith [hq.2 h0])⟩

private lemma knownODE_5_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.quad ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((2 : ℝ)) * sepDF .quad X * evalPoly2 (0, -1, 0, 0, -1, 2) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 2, 0, 0, 0, -2) X Y) ∧
      (-(((2 : ℝ)) * sepDF .quad X * evalPoly2 (0, -1, 0, 0, -1, 2) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 2, 0, 0, 0, -2) X Y) = 0 →
        (1 : ℝ) * X + (-1 : ℝ) * Y = (0 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 hY0 _hXpos _hYpos
  have heq : -((2 : ℝ) * sepDF .quad X * evalPoly2 (0, -1, 0, 0, -1, 2) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 2, 0, 0, 0, -2) X Y) = 2 * (Y + 1) * (X - Y) ^ 2 := by
    simp only [sepDF, evalPoly2]; push_cast; ring
  rw [heq]; refine ⟨by positivity, fun h0 => Or.inl ?_⟩
  have hsq : (X - Y) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
  linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]

private lemma knownODE_6_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.inv ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 0, 0, 0, 1) X Y + (1 : ℝ) * sepDF .inv Y * evalPoly2 (0, 2, 0, 0, -1, -1) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 0, 0, 0, 1) X Y + (1 : ℝ) * sepDF .inv Y * evalPoly2 (0, 2, 0, 0, -1, -1) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 0, 0, 0, 1) X Y +
      (1 : ℝ) * sepDF .inv Y * evalPoly2 (0, 2, 0, 0, -1, -1) X Y) = ((Y ^ 3 - Y ^ 2 - Y + 2) * X ^ 2 + (-2*Y ^ 2) * X + (Y ^ 4)) / (X*Y ^ 2) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := Y ^ 3 - Y ^ 2 - Y + 2) (b := -2*Y ^ 2) (c := Y ^ 4) (v1 := X) (v2 := Y) (q := 4*Y ^ 5 + 4*Y ^ 4) (by nlinarith [mul_nonneg hYp.le (sq_nonneg (Y - 1)), sq_nonneg (Y - 1)]) (by positivity) (by ring)
  have hden : 0 < (X*Y ^ 2) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_10_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 0, 0, 1, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 0, 0, 1, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -((1 : ℝ) * sepDF .vol X * evalPoly2 (0, -1, 0, 0, 1, 0) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) = (Y - 1) ^ 2 / Y := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]; refine ⟨by positivity, fun h0 => Or.inl ?_⟩
  have hsq : (Y - 1) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hYp.ne'
  linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]

private lemma knownODE_11_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 1, 0, 0, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 1, 0, 0, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 1, 0, 0, 0) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) = ((X ^ 2 + 1) * Y ^ 2 + (-2*X ^ 2 - 2*X) * Y + (2*X ^ 2)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := X ^ 2 + 1) (b := -2*X ^ 2 - 2*X) (c := 2*X ^ 2) (v1 := Y) (v2 := X) (q := 4*X ^ 2) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_12_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 2, 0, -1, 0) X Y + (3 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 2, 0, -1, 0) X Y + (3 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, -1, 2, 0, -1, 0) X Y +
      (3 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, -1, 0, -1, 0) X Y) = ((4*X ^ 2 + 2) * Y ^ 2 + (-8*X ^ 2 - 4*X) * Y + (6*X ^ 2)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 4*X ^ 2 + 2) (b := -8*X ^ 2 - 4*X) (c := 6*X ^ 2) (v1 := Y) (v2 := X) (q := 32*X ^ 2) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_13_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 1, -2, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 1, -2, 0) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 1, -2, 0) X Y) = ((Y + 1) * X ^ 2 + (-4*Y) * X + (Y ^ 2 + Y)) / (Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := Y + 1) (b := -4*Y) (c := Y ^ 2 + Y) (v1 := X) (v2 := Y) (q := 4*Y) (by positivity) (by positivity) (by ring)
  have hden : 0 < (Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_14_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y + (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 1, -2, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y + (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 1, -2, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0 ∧ (1 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y +
      (2 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 1, -2, 0) X Y) = ((2*X + 2) * Y ^ 2 + (-8*X) * Y + (2*X ^ 2 + 2*X)) / (Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 2*X + 2) (b := -8*X) (c := 2*X ^ 2 + 2*X) (v1 := Y) (v2 := X) (q := 16*X) (by positivity) (by positivity) (by ring)
  have hden : 0 < (Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_15_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 1, -2, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 1, -2, 0) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -2, 2, 0) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 1, -2, 0) X Y) = ((Y + 1) * X ^ 2 + (-4*Y) * X + (2*Y ^ 2 - Y + 1)) / (Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := Y + 1) (b := -4*Y) (c := 2*Y ^ 2 - Y + 1) (v1 := X) (v2 := Y) (q := 8*Y + 4) (by positivity) (by positivity) (by ring)
  have hden : 0 < (Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_16_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -1, 1, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -1, 1, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 0, -1, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -((1 : ℝ) * sepDF .vol X * evalPoly2 (0, 0, 0, -1, 1, 0) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 0, -1, 0) X Y) = (X - 1) ^ 2 := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]; refine ⟨by positivity, fun h0 => Or.inl ?_⟩
  linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp h0)]

private lemma knownODE_17_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -1, 1, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -1, 1, 0) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, -1, 1, 0) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) = ((Y) * X ^ 2 + (-2*Y) * X + (Y ^ 2 - Y + 1)) / (Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := Y) (b := -2*Y) (c := Y ^ 2 - Y + 1) (v1 := X) (v2 := Y) (q := 4*Y) (by positivity) (by positivity) (by ring)
  have hden : 0 < (Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_18_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 0, 1, -2) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 0, 1, -2) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 0, 1, 0, 1, -2) X Y) = ((X + 1) * Y ^ 2 + (-4*X) * Y + (X ^ 2 + X)) / (X) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := X + 1) (b := -4*X) (c := X ^ 2 + X) (v1 := Y) (v2 := X) (q := 4*X) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_19_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.quad ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 0, 2, 0, -1, -1) X Y) ∧
      (-(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 0, 2, 0, -1, -1) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 hY0 _hXpos _hYpos
  have heq : -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 0, 2, 0, -1, -1) X Y) = (Y) * X ^ 2 + (-2*Y) * X + (Y ^ 3 - 2*Y ^ 2 + 2*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; ring
  rw [heq]
  rcases eq_or_lt_of_le hY0 with rfl | hYp
  · refine ⟨by norm_num, fun _ => Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  have hq := quad_pos_and_zero (a := Y) (b := -2*Y) (c := Y ^ 3 - 2*Y ^ 2 + 2*Y) (v1 := X) (v2 := Y) (q := 4*Y ^ 2) (by positivity) (by positivity) (by ring)
  exact ⟨hq.1, fun h0 => Or.inl (by linarith [hq.2 h0])⟩

private lemma knownODE_20_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.quad ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 0, 3, 0, -1, -2) X Y) ∧
      (-(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 0, 3, 0, -1, -2) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 hY0 _hXpos _hYpos
  have heq : -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (0, 0, 3, 0, -1, -2) X Y) = (Y) * X ^ 2 + (-2*Y) * X + (2*Y ^ 3 - 4*Y ^ 2 + 3*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; ring
  rw [heq]
  rcases eq_or_lt_of_le hY0 with rfl | hYp
  · refine ⟨by norm_num, fun _ => Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  have hq := quad_pos_and_zero (a := Y) (b := -2*Y) (c := 2*Y ^ 3 - 4*Y ^ 2 + 3*Y) (v1 := X) (v2 := Y) (q := 8*Y ^ 2) (by positivity) (by positivity) (by ring)
  exact ⟨hq.1, fun h0 => Or.inl (by linarith [hq.2 h0])⟩

private lemma knownODE_21_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 0, 0, -1) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 0, 0, -1) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 0, 0, -1) X Y) = ((Y ^ 2 - Y + 1) * X ^ 2 + (-2*Y ^ 2) * X + (Y ^ 3)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := Y ^ 2 - Y + 1) (b := -2*Y ^ 2) (c := Y ^ 3) (v1 := X) (v2 := Y) (q := 4*Y ^ 3) (by nlinarith [sq_nonneg (2 * Y - 1)]) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_22_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 0, 1, -2) X Y) ∧
      (-(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 0, 1, -2) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 1, 0, 0, 1, -2) X Y) = ((Y ^ 2 + 1) * X ^ 2 + (-4*Y ^ 2) * X + (2*Y ^ 3)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := Y ^ 2 + 1) (b := -4*Y ^ 2) (c := 2*Y ^ 3) (v1 := X) (v2 := Y) (q := 8*Y ^ 3) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_23_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, 0, 0, -1, -1) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, 0, 0, -1, -1) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, 0, 0, -1, -1) X Y) = ((2*Y ^ 2 - 3*Y + 2) * X ^ 2 + (-2*Y ^ 2) * X + (Y ^ 3)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 2*Y ^ 2 - 3*Y + 2) (b := -2*Y ^ 2) (c := Y ^ 3) (v1 := X) (v2 := Y) (q := 8*Y ^ 3) (by nlinarith [sq_nonneg (4 * Y - 3)]) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_24_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, 0, 0, 0, -2) X Y) ∧
      (-(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, 0, 0, 0, -2) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 2, 0, 0, 0, -2) X Y) = ((2*Y ^ 2 - 2*Y + 2) * X ^ 2 + (-4*Y ^ 2) * X + (2*Y ^ 3)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 2*Y ^ 2 - 2*Y + 2) (b := -4*Y ^ 2) (c := 2*Y ^ 3) (v1 := X) (v2 := Y) (q := 16*Y ^ 3) (by nlinarith [sq_nonneg (2 * Y - 1)]) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_25_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.vol ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 3, 0, 0, -1, -2) X Y) ∧
      (-(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 3, 0, 0, -1, -2) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (0 : ℤ) = 0 ∧ (3 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos hYpos
  have hXp : 0 < X := hXpos (by decide)
  have hYp : 0 < Y := hYpos (by decide)
  have heq : -(((2 : ℝ)) * sepDF .vol X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .vol Y * evalPoly2 (0, 3, 0, 0, -1, -2) X Y) = ((3*Y ^ 2 - 4*Y + 3) * X ^ 2 + (-4*Y ^ 2) * X + (2*Y ^ 3)) / (X*Y) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne', hYp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 3*Y ^ 2 - 4*Y + 3) (b := -4*Y ^ 2) (c := 2*Y ^ 3) (v1 := X) (v2 := Y) (q := 24*Y ^ 3) (by nlinarith [sq_nonneg (3 * Y - 2)]) (by positivity) (by ring)
  have hden : 0 < (X*Y) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_26_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.quad ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, 1, -2) X Y) ∧
      (-(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, 1, -2) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 hY0 _hXpos _hYpos
  have heq : -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, 1, -2) X Y) = (Y) * X ^ 2 + (-2*Y ^ 2) * X + (2*Y ^ 3 - Y ^ 2 - Y + 1) := by
    simp only [sepDF, evalPoly2]; push_cast; ring
  rw [heq]
  rcases eq_or_lt_of_le hY0 with rfl | hYp
  · norm_num
  have hq := quad_pos_and_zero (a := Y) (b := -2*Y ^ 2) (c := 2*Y ^ 3 - Y ^ 2 - Y + 1) (v1 := X) (v2 := Y) (q := 4*Y ^ 2 + 4*Y) (by positivity) (by positivity) (by ring)
  exact ⟨hq.1, fun h0 => Or.inl (by linarith [hq.2 h0])⟩

private lemma knownODE_27_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.quad ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (2, 0, 0, 0, -1, -1) X Y) ∧
      (-(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (2, 0, 0, 0, -1, -1) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (2 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 hY0 _hXpos _hYpos
  have heq : -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (2, 0, 0, 0, -1, -1) X Y) = (Y) * X ^ 2 + (-2*Y) * X + (Y ^ 3 - 2*Y + 2) := by
    simp only [sepDF, evalPoly2]; push_cast; ring
  rw [heq]
  rcases eq_or_lt_of_le hY0 with rfl | hYp
  · norm_num
  have hq := quad_pos_and_zero (a := Y) (b := -2*Y) (c := Y ^ 3 - 2*Y + 2) (v1 := X) (v2 := Y) (q := 4*Y ^ 2 + 8*Y) (by positivity) (by positivity) (by ring)
  exact ⟨hq.1, fun h0 => Or.inl (by linarith [hq.2 h0])⟩

private lemma knownODE_28_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.quad ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (3, 0, 0, 0, -1, -2) X Y) ∧
      (-(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (3, 0, 0, 0, -1, -2) X Y) = 0 →
        (0 : ℝ) * X + (1 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0) ∨
          (Y = 0 ∧ (3 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 hY0 _hXpos _hYpos
  have heq : -(((1 : ℝ)) * sepDF .quad X * evalPoly2 (0, 0, 0, 0, -1, 1) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (3, 0, 0, 0, -1, -2) X Y) = (Y) * X ^ 2 + (-2*Y) * X + (2*Y ^ 3 - Y ^ 2 - 3*Y + 3) := by
    simp only [sepDF, evalPoly2]; push_cast; ring
  rw [heq]
  rcases eq_or_lt_of_le hY0 with rfl | hYp
  · norm_num
  have hq := quad_pos_and_zero (a := Y) (b := -2*Y) (c := 2*Y ^ 3 - Y ^ 2 - 3*Y + 3) (v1 := X) (v2 := Y) (q := 8*Y ^ 2 + 12*Y) (by positivity) (by positivity) (by ring)
  exact ⟨hq.1, fun h0 => Or.inl (by linarith [hq.2 h0])⟩

private lemma knownODE_29_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (1, -2, 0, 0, 1, 0) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (1, -2, 0, 0, 1, 0) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos _hYpos
  have hXp : 0 < X := hXpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (1, -2, 0, 0, 1, 0) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) = ((X ^ 2) * Y ^ 2 + (-2*X ^ 2) * Y + (2*X ^ 2 - 2*X + 1)) / (X) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := X ^ 2) (b := -2*X ^ 2) (c := 2*X ^ 2 - 2*X + 1) (v1 := Y) (v2 := X) (q := 4*X ^ 2) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_30_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.sqlog ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .sqlog X * evalPoly2 (1, 0, 0, -4, 3, 0) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 2, -3, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .sqlog X * evalPoly2 (1, 0, 0, -4, 3, 0) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 2, -3, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos _hYpos
  have hXp : 0 < X := hXpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .sqlog X * evalPoly2 (1, 0, 0, -4, 3, 0) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 2, -3, 0) X Y) = ((3*X ^ 2) * Y ^ 2 + (-5*X ^ 3 - 3*X ^ 2 + 2*X) * Y + (4*X ^ 4 + 2*X ^ 3 - 5*X ^ 2 + X + 1)) / (X) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := 3*X ^ 2) (b := -5*X ^ 3 - 3*X ^ 2 + 2*X) (c := 4*X ^ 4 + 2*X ^ 3 - 5*X ^ 2 + X + 1) (v1 := Y) (v2 := X) (q := 23*X ^ 4 + 40*X ^ 3 + 8*X ^ 2) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma knownODE_31_cert :
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → (.vol ≠ SepKind.quad → 0 < X) → (.quad ≠ SepKind.quad → 0 < Y) →
      0 ≤ -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (1, 0, 0, -2, 1, 0) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) ∧
      (-(((1 : ℝ)) * sepDF .vol X * evalPoly2 (1, 0, 0, -2, 1, 0) X Y + (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) = 0 →
        (1 : ℝ) * X + (0 : ℝ) * Y = (1 : ℝ) ∨
          (X = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) ∨
          (Y = 0 ∧ (1 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0)) := by
  intro X Y _hX0 _hY0 hXpos _hYpos
  have hXp : 0 < X := hXpos (by decide)
  have heq : -(((1 : ℝ)) * sepDF .vol X * evalPoly2 (1, 0, 0, -2, 1, 0) X Y +
      (1 : ℝ) * sepDF .quad Y * evalPoly2 (1, 0, 0, 0, -1, 0) X Y) = ((X ^ 2) * Y ^ 2 + (-2*X ^ 2) * Y + (2*X ^ 3 - 2*X ^ 2 + 1)) / (X) := by
    simp only [sepDF, evalPoly2]; push_cast; field_simp [hXp.ne']; ring
  rw [heq]
  have hq := quad_pos_and_zero (a := X ^ 2) (b := -2*X ^ 2) (c := 2*X ^ 3 - 2*X ^ 2 + 1) (v1 := Y) (v2 := X) (q := 8*X ^ 3 + 4*X ^ 2) (by positivity) (by positivity) (by ring)
  have hden : 0 < (X) := by positivity
  refine ⟨div_nonneg hq.1 hden.le, fun h0 => Or.inl ?_⟩
  linarith [hq.2 ((div_eq_zero_iff.mp h0).resolve_right hden.ne')]

private lemma coverEntropy_le_zero_of_knownODE_0_7
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    {xs ys lam : ℝ} (hxs : 0 < xs) (hys : 0 < ys) (hlam : 0 < lam)
    (idx : Fin 32) (hlo : 0 ≤ idx.1) (hhi : idx.1 < 8)
    (hVx : ∀ w ∈ K, V w 0 = lam * evalPoly2 (knownODE idx).1 (w 0 / xs) (w 1 / ys))
    (hVy : ∀ w ∈ K, V w 1 = lam * evalPoly2 (knownODE idx).2 (w 0 / xs) (w 1 / ys)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  match h : idx.1 - 0 with
  | 0 =>
    have hEq : idx = ⟨0, by omega⟩ := Fin.ext (show idx.1 = 0 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 3
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_0_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_0_cert X Y h1 h2 h3 h4).2 h5)
  | 1 =>
    have hEq : idx = ⟨1, by omega⟩ := Fin.ext (show idx.1 = 1 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .inv 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_1_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_1_cert X Y h1 h2 h3 h4).2 h5)
  | 2 =>
    have hEq : idx = ⟨2, by omega⟩ := Fin.ext (show idx.1 = 2 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 2
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_2_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_2_cert X Y h1 h2 h3 h4).2 h5)
  | 3 =>
    have hEq : idx = ⟨3, by omega⟩ := Fin.ext (show idx.1 = 3 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 2
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_3_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_3_cert X Y h1 h2 h3 h4).2 h5)
  | 4 =>
    have hEq : idx = ⟨4, by omega⟩ := Fin.ext (show idx.1 = 4 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .quad .quad 1 1
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_4_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_4_cert X Y h1 h2 h3 h4).2 h5)
  | 5 =>
    have hEq : idx = ⟨5, by omega⟩ := Fin.ext (show idx.1 = 5 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .quad .quad 2 1
      (by norm_num) (by norm_num) (1) (-1) (0) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_5_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_5_cert X Y h1 h2 h3 h4).2 h5)
  | 6 =>
    have hEq : idx = ⟨6, by omega⟩ := Fin.ext (show idx.1 = 6 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .inv 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_6_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_6_cert X Y h1 h2 h3 h4).2 h5)
  | 7 =>
    have hEq : idx = ⟨7, by omega⟩ := Fin.ext (show idx.1 = 7 by omega)
    rw [hEq] at hVx hVy
    have hent := coverEntropy_le_zero_of_lotka_volterra (isCompactInvFlow_swapXY hflow)
      (lipschitzOnWith_swapXY hlip)
      (by rintro _ ⟨u, hu, rfl⟩; simp [swapXY, hz u hu])
      (div_pos hlam hys) (div_pos hlam (mul_pos hxs hys)) (div_pos hlam hxs)
      (by
        rintro _ ⟨u, hu, rfl⟩
        have h := hVy u hu
        simp only [knownODE, evalPoly2] at h; push_cast at h
        change V (swapXY (swapXY u)) 1 = _
        rw [swapXY_invol, h]
        simp only [swapXY, ↓reduceIte, Fin.isValue, one_ne_zero]
        field_simp [hxs.ne', hys.ne']; ring)
      (by
        rintro _ ⟨u, hu, rfl⟩
        have h := hVx u hu
        simp only [knownODE, evalPoly2] at h; push_cast at h
        change V (swapXY (swapXY u)) 0 = _
        rw [swapXY_invol, h]
        simp only [swapXY, ↓reduceIte, Fin.isValue, one_ne_zero]
        field_simp [hxs.ne', hys.ne']; ring)
    exact coverEntropy_le_of_swapXY hent
  | _ + 8 => omega

private lemma coverEntropy_le_zero_of_knownODE_8_15
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    {xs ys lam : ℝ} (hxs : 0 < xs) (hys : 0 < ys) (hlam : 0 < lam)
    (idx : Fin 32) (hlo : 8 ≤ idx.1) (hhi : idx.1 < 16)
    (hVx : ∀ w ∈ K, V w 0 = lam * evalPoly2 (knownODE idx).1 (w 0 / xs) (w 1 / ys))
    (hVy : ∀ w ∈ K, V w 1 = lam * evalPoly2 (knownODE idx).2 (w 0 / xs) (w 1 / ys)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  match h : idx.1 - 8 with
  | 0 =>
    have hEq : idx = ⟨8, by omega⟩ := Fin.ext (show idx.1 = 8 by omega)
    rw [hEq] at hVx hVy
    refine coverEntropy_le_zero_of_saddle hflow hlip hz hxs hys hlam 1 (Or.inl rfl) ?_ ?_
    · intro w hw; rw [hVx w hw]; simp only [knownODE, evalPoly2]; push_cast; ring
    · intro w hw; rw [hVy w hw]; simp only [knownODE, evalPoly2]; push_cast; ring
  | 1 =>
    have hEq : idx = ⟨9, by omega⟩ := Fin.ext (show idx.1 = 9 by omega)
    rw [hEq] at hVx hVy
    refine coverEntropy_le_zero_of_saddle hflow hlip hz hxs hys hlam 2 (Or.inr rfl) ?_ ?_
    · intro w hw; rw [hVx w hw]; simp only [knownODE, evalPoly2]; push_cast; ring
    · intro w hw; rw [hVy w hw]; simp only [knownODE, evalPoly2]; push_cast; ring
  | 2 =>
    have hEq : idx = ⟨10, by omega⟩ := Fin.ext (show idx.1 = 10 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_10_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_10_cert X Y h1 h2 h3 h4).2 h5)
  | 3 =>
    have hEq : idx = ⟨11, by omega⟩ := Fin.ext (show idx.1 = 11 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_11_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_11_cert X Y h1 h2 h3 h4).2 h5)
  | 4 =>
    have hEq : idx = ⟨12, by omega⟩ := Fin.ext (show idx.1 = 12 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 3
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_12_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_12_cert X Y h1 h2 h3 h4).2 h5)
  | 5 =>
    have hEq : idx = ⟨13, by omega⟩ := Fin.ext (show idx.1 = 13 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_13_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_13_cert X Y h1 h2 h3 h4).2 h5)
  | 6 =>
    have hEq : idx = ⟨14, by omega⟩ := Fin.ext (show idx.1 = 14 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 2
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_14_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_14_cert X Y h1 h2 h3 h4).2 h5)
  | 7 =>
    have hEq : idx = ⟨15, by omega⟩ := Fin.ext (show idx.1 = 15 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_15_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_15_cert X Y h1 h2 h3 h4).2 h5)
  | _ + 8 => omega

private lemma coverEntropy_le_zero_of_knownODE_16_23
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    {xs ys lam : ℝ} (hxs : 0 < xs) (hys : 0 < ys) (hlam : 0 < lam)
    (idx : Fin 32) (hlo : 16 ≤ idx.1) (hhi : idx.1 < 24)
    (hVx : ∀ w ∈ K, V w 0 = lam * evalPoly2 (knownODE idx).1 (w 0 / xs) (w 1 / ys))
    (hVy : ∀ w ∈ K, V w 1 = lam * evalPoly2 (knownODE idx).2 (w 0 / xs) (w 1 / ys)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  match h : idx.1 - 16 with
  | 0 =>
    have hEq : idx = ⟨16, by omega⟩ := Fin.ext (show idx.1 = 16 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_16_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_16_cert X Y h1 h2 h3 h4).2 h5)
  | 1 =>
    have hEq : idx = ⟨17, by omega⟩ := Fin.ext (show idx.1 = 17 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_17_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_17_cert X Y h1 h2 h3 h4).2 h5)
  | 2 =>
    have hEq : idx = ⟨18, by omega⟩ := Fin.ext (show idx.1 = 18 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_18_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_18_cert X Y h1 h2 h3 h4).2 h5)
  | 3 =>
    have hEq : idx = ⟨19, by omega⟩ := Fin.ext (show idx.1 = 19 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .quad .quad 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_19_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_19_cert X Y h1 h2 h3 h4).2 h5)
  | 4 =>
    have hEq : idx = ⟨20, by omega⟩ := Fin.ext (show idx.1 = 20 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .quad .quad 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_20_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_20_cert X Y h1 h2 h3 h4).2 h5)
  | 5 =>
    have hEq : idx = ⟨21, by omega⟩ := Fin.ext (show idx.1 = 21 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_21_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_21_cert X Y h1 h2 h3 h4).2 h5)
  | 6 =>
    have hEq : idx = ⟨22, by omega⟩ := Fin.ext (show idx.1 = 22 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 2 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_22_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_22_cert X Y h1 h2 h3 h4).2 h5)
  | 7 =>
    have hEq : idx = ⟨23, by omega⟩ := Fin.ext (show idx.1 = 23 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_23_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_23_cert X Y h1 h2 h3 h4).2 h5)
  | _ + 8 => omega

private lemma coverEntropy_le_zero_of_knownODE_24_31
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    {xs ys lam : ℝ} (hxs : 0 < xs) (hys : 0 < ys) (hlam : 0 < lam)
    (idx : Fin 32) (hlo : 24 ≤ idx.1) (_hhi : idx.1 < 32)
    (hVx : ∀ w ∈ K, V w 0 = lam * evalPoly2 (knownODE idx).1 (w 0 / xs) (w 1 / ys))
    (hVy : ∀ w ∈ K, V w 1 = lam * evalPoly2 (knownODE idx).2 (w 0 / xs) (w 1 / ys)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  match h : idx.1 - 24 with
  | 0 =>
    have hEq : idx = ⟨24, by omega⟩ := Fin.ext (show idx.1 = 24 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 2 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_24_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_24_cert X Y h1 h2 h3 h4).2 h5)
  | 1 =>
    have hEq : idx = ⟨25, by omega⟩ := Fin.ext (show idx.1 = 25 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .vol 2 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_25_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_25_cert X Y h1 h2 h3 h4).2 h5)
  | 2 =>
    have hEq : idx = ⟨26, by omega⟩ := Fin.ext (show idx.1 = 26 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .quad .quad 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_26_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_26_cert X Y h1 h2 h3 h4).2 h5)
  | 3 =>
    have hEq : idx = ⟨27, by omega⟩ := Fin.ext (show idx.1 = 27 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .quad .quad 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_27_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_27_cert X Y h1 h2 h3 h4).2 h5)
  | 4 =>
    have hEq : idx = ⟨28, by omega⟩ := Fin.ext (show idx.1 = 28 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .quad .quad 1 1
      (by norm_num) (by norm_num) (0) (1) (1) (Or.inr (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_28_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_28_cert X Y h1 h2 h3 h4).2 h5)
  | 5 =>
    have hEq : idx = ⟨29, by omega⟩ := Fin.ext (show idx.1 = 29 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .quad 1 1
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_29_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_29_cert X Y h1 h2 h3 h4).2 h5)
  | 6 =>
    have hEq : idx = ⟨30, by omega⟩ := Fin.ext (show idx.1 = 30 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .sqlog .quad 1 1
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_30_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_30_cert X Y h1 h2 h3 h4).2 h5)
  | 7 =>
    have hEq : idx = ⟨31, by omega⟩ := Fin.ext (show idx.1 = 31 by omega)
    rw [hEq] at hVx hVy
    exact coverEntropy_le_zero_of_sep_lyap hflow hlip hz hxs hys hlam _ _ hVx hVy .vol .quad 1 1
      (by norm_num) (by norm_num) (1) (0) (1) (Or.inl (by norm_num))
      (fun X Y h1 h2 h3 h4 => (knownODE_31_cert X Y h1 h2 h3 h4).1)
      (fun X Y h1 h2 h3 h4 h5 => (knownODE_31_cert X Y h1 h2 h3 h4).2 h5)
  | _ + 8 => omega

/-- Every one of the 32 canonical normalized 2D ODEs has zero topological entropy. -/
private lemma coverEntropy_le_zero_of_knownODE
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    {xs ys lam : ℝ} (hxs : 0 < xs) (hys : 0 < ys) (hlam : 0 < lam)
    (idx : Fin 32)
    (hVx : ∀ w ∈ K, V w 0 = lam * evalPoly2 (knownODE idx).1 (w 0 / xs) (w 1 / ys))
    (hVy : ∀ w ∈ K, V w 1 = lam * evalPoly2 (knownODE idx).2 (w 0 / xs) (w 1 / ys)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  by_cases h8 : idx.1 < 8
  · exact coverEntropy_le_zero_of_knownODE_0_7 hflow hlip hz hxs hys hlam idx (Nat.zero_le _) h8 hVx hVy
  · by_cases h16 : idx.1 < 16
    · exact coverEntropy_le_zero_of_knownODE_8_15 hflow hlip hz hxs hys hlam idx (by omega) h16 hVx hVy
    · by_cases h24 : idx.1 < 24
      · exact coverEntropy_le_zero_of_knownODE_16_23 hflow hlip hz hxs hys hlam idx (by omega) h24 hVx hVy
      · exact coverEntropy_le_zero_of_knownODE_24_31 hflow hlip hz hxs hys hlam idx (by omega) idx.2 hVx hVy

/-! ### Section 4.6: Exhaustive Computable Classification of Distinct-Reactant 3-Reaction Networks -/

private def cx2 (i : Fin 6) : Int :=
  match i.1 with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | _ => 0

private def cy2 (i : Fin 6) : Int :=
  match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | _ => 2

private def swapPoly2 (p : Poly2) : Poly2 :=
  (p.1, p.2.2.1, p.2.1, p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.1)

private def swapODE2 (o : Poly2 × Poly2) : Poly2 × Poly2 :=
  (swapPoly2 o.2, swapPoly2 o.1)

private lemma evalPoly2_swapPoly2 (p : Poly2) (X Y : ℝ) :
    evalPoly2 (swapPoly2 p) X Y = evalPoly2 p Y X := by
  simp only [swapPoly2, evalPoly2]; ring

private def scalePoly2 (s : Int) (p : Poly2) : Poly2 :=
  (s * p.1, s * p.2.1, s * p.2.2.1, s * p.2.2.2.1, s * p.2.2.2.2.1, s * p.2.2.2.2.2)

private lemma evalPoly2_scalePoly2 (s : Int) (p : Poly2) (X Y : ℝ) :
    evalPoly2 (scalePoly2 s p) X Y = (s : ℝ) * evalPoly2 p X Y := by
  simp only [scalePoly2, evalPoly2]; push_cast; ring

private def dx2 (r p : Fin 6) : Int := cx2 p - cx2 r
private def dy2 (r p : Fin 6) : Int := cy2 p - cy2 r

private def affDet2 (a0 a1 a2 : Fin 6) : Int :=
  (cx2 a1 - cx2 a0) * (cy2 a2 - cy2 a0) - (cy2 a1 - cy2 a0) * (cx2 a2 - cx2 a0)

private def rxnCoop2 (a p : Fin 6) : Bool :=
  (cy2 a == 0 || dx2 a p ≥ 0) && (cx2 a == 0 || dy2 a p ≥ 0)

private def rxnComp2 (a p : Fin 6) : Bool :=
  (cy2 a == 0 || dx2 a p ≤ 0) && (cx2 a == 0 || dy2 a p ≤ 0)

private def isCoop3 (a0 p0 a1 p1 a2 p2 : Fin 6) : Bool :=
  rxnCoop2 a0 p0 && rxnCoop2 a1 p1 && rxnCoop2 a2 p2

private def isComp3 (a0 p0 a1 p1 a2 p2 : Fin 6) : Bool :=
  rxnComp2 a0 p0 && rxnComp2 a1 p1 && rxnComp2 a2 p2

private def pairFactX2 (a p b q : Fin 6) : Bool :=
  dx2 a p == 0 || dx2 b q == 0 || cy2 a == cy2 b

private def pairFactY2 (a p b q : Fin 6) : Bool :=
  dy2 a p == 0 || dy2 b q == 0 || cx2 a == cx2 b

private def isFactX3 (a0 p0 a1 p1 a2 p2 : Fin 6) : Bool :=
  pairFactX2 a0 p0 a1 p1 && pairFactX2 a0 p0 a2 p2 && pairFactX2 a1 p1 a2 p2

private def isFactY3 (a0 p0 a1 p1 a2 p2 : Fin 6) : Bool :=
  pairFactY2 a0 p0 a1 p1 && pairFactY2 a0 p0 a2 p2 && pairFactY2 a1 p1 a2 p2

private def kerVec3 (a0 p0 a1 p1 a2 p2 : Fin 6) : Int × Int × Int :=
  let c0 := dx2 a1 p1 * dy2 a2 p2 - dy2 a1 p1 * dx2 a2 p2
  let c1 := dx2 a2 p2 * dy2 a0 p0 - dy2 a2 p2 * dx2 a0 p0
  let c2 := dx2 a0 p0 * dy2 a1 p1 - dy2 a0 p0 * dx2 a1 p1
  if c0 > 0 && c1 > 0 && c2 > 0 then (c0, c1, c2)
  else if c0 < 0 && c1 < 0 && c2 < 0 then (-c0, -c1, -c2)
  else (0, 0, 0)

private def hasPosKer3 (a0 p0 a1 p1 a2 p2 : Fin 6) : Bool :=
  let k := kerVec3 a0 p0 a1 p1 a2 p2
  k.1 > 0 && k.2.1 > 0 && k.2.2 > 0

private def addTerm2 (p : Poly2) (c : Fin 6) (v : Int) : Poly2 :=
  match c.1 with
  | 0 => (p.1 + v, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
  | 1 => (p.1, p.2.1 + v, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
  | 2 => (p.1, p.2.1, p.2.2.1 + v, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
  | 3 => (p.1, p.2.1, p.2.2.1, p.2.2.2.1 + v, p.2.2.2.2.1, p.2.2.2.2.2)
  | 4 => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1 + v, p.2.2.2.2.2)
  | _ => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2 + v)

private def rawODE3 (a0 p0 a1 p1 a2 p2 : Fin 6) : Poly2 × Poly2 :=
  let k := kerVec3 a0 p0 a1 p1 a2 p2
  let z : Poly2 := (0, 0, 0, 0, 0, 0)
  let px := addTerm2 (addTerm2 (addTerm2 z a0 (k.1 * dx2 a0 p0)) a1 (k.2.1 * dx2 a1 p1)) a2 (k.2.2 * dx2 a2 p2)
  let py := addTerm2 (addTerm2 (addTerm2 z a0 (k.1 * dy2 a0 p0)) a1 (k.2.1 * dy2 a1 p1)) a2 (k.2.2 * dy2 a2 p2)
  (px, py)

private lemma addTerm2_comm (p : Poly2) (c1 c2 : Fin 6) (v1 v2 : Int) :
    addTerm2 (addTerm2 p c1 v1) c2 v2 = addTerm2 (addTerm2 p c2 v2) c1 v1 := by
  fin_cases c1 <;> fin_cases c2 <;> simp [addTerm2, add_right_comm]

private def evalMon2 (c : Fin 6) (X Y : ℝ) : ℝ :=
  match c.1 with | 0 => 1 | 1 => X | 2 => Y | 3 => X ^ 2 | 4 => X * Y | _ => Y ^ 2

private lemma evalPoly2_addTerm2 (p : Poly2) (c : Fin 6) (v : Int) (X Y : ℝ) :
    evalPoly2 (addTerm2 p c v) X Y = evalPoly2 p X Y + (v : ℝ) * evalMon2 c X Y := by
  fin_cases c <;> simp only [addTerm2, evalPoly2, evalMon2] <;> push_cast <;> ring

private def matchesKnownODE (o : Poly2 × Poly2) : Bool :=
  (List.finRange 32).any fun idx =>
    let k := knownODE idx
    let sk := swapODE2 k
    ([1, 2, 3, 4] : List Int).any fun s =>
      (scalePoly2 s k.1 == o.1 && scalePoly2 s k.2 == o.2) ||
      (scalePoly2 s sk.1 == o.1 && scalePoly2 s sk.2 == o.2)

private lemma matchesKnownODE_spec {o : Poly2 × Poly2} (h : matchesKnownODE o = true) :
    ∃ (idx : Fin 32) (s : Int), 0 < s ∧
      ((o.1 = scalePoly2 s (knownODE idx).1 ∧ o.2 = scalePoly2 s (knownODE idx).2) ∨
       (o.1 = scalePoly2 s (swapODE2 (knownODE idx)).1 ∧ o.2 = scalePoly2 s (swapODE2 (knownODE idx)).2)) := by
  simp only [matchesKnownODE, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨idx, _, s, hs, hmatch⟩ := h
  have hspos : 0 < s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> omega
  refine ⟨idx, s, hspos, ?_⟩
  rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

private def checkTriple4 (p0 a1 p1 a2 p2 : Fin 6) : Bool :=
  if p0 == 4 || a1 == 4 || a2 == 4 || !(a1.1 < a2.1) || a1 == p1 || a2 == p2 then true
  else if !hasPosKer3 4 p0 a1 p1 a2 p2 || isCoop3 4 p0 a1 p1 a2 p2 || isComp3 4 p0 a1 p1 a2 p2 ||
      isFactX3 4 p0 a1 p1 a2 p2 || isFactY3 4 p0 a1 p1 a2 p2 then true
  else affDet2 4 a1 a2 != 0 && matchesKnownODE (rawODE3 4 p0 a1 p1 a2 p2)

private lemma rxnCoop2_of_ne_four : ∀ a p : Fin 6, a ≠ 4 → rxnCoop2 a p = true := by decide

private lemma checkTriple4_0 : ∀ a1 p1 a2 p2 : Fin 6, checkTriple4 0 a1 p1 a2 p2 = true := by decide
private lemma checkTriple4_1 : ∀ a1 p1 a2 p2 : Fin 6, checkTriple4 1 a1 p1 a2 p2 = true := by decide
private lemma checkTriple4_2 : ∀ a1 p1 a2 p2 : Fin 6, checkTriple4 2 a1 p1 a2 p2 = true := by decide
private lemma checkTriple4_3 : ∀ a1 p1 a2 p2 : Fin 6, checkTriple4 3 a1 p1 a2 p2 = true := by decide
private lemma checkTriple4_5 : ∀ a1 p1 a2 p2 : Fin 6, checkTriple4 5 a1 p1 a2 p2 = true := by decide

private lemma checkTriple4_all : ∀ p0 a1 p1 a2 p2 : Fin 6, checkTriple4 p0 a1 p1 a2 p2 = true := by
  intro p0 a1 p1 a2 p2
  fin_cases p0
  · exact checkTriple4_0 a1 p1 a2 p2
  · exact checkTriple4_1 a1 p1 a2 p2
  · exact checkTriple4_2 a1 p1 a2 p2
  · exact checkTriple4_3 a1 p1 a2 p2
  · simp [checkTriple4]
  · exact checkTriple4_5 a1 p1 a2 p2

-- Permutation invariance of `kerVec3`, `rawODE3`, `affDet2 ≠ 0`, `isCoop3`, `isComp3`, `isFactX3`, `isFactY3`.
private lemma pairFactX2_symm : ∀ a p b q : Fin 6, pairFactX2 a p b q = pairFactX2 b q a p := by decide
private lemma pairFactY2_symm : ∀ a p b q : Fin 6, pairFactY2 a p b q = pairFactY2 b q a p := by decide

private lemma kerVec3_swap12 (a0 p0 a1 p1 a2 p2 : Fin 6) :
    kerVec3 a0 p0 a2 p2 a1 p1 =
      ((kerVec3 a0 p0 a1 p1 a2 p2).1, (kerVec3 a0 p0 a1 p1 a2 p2).2.2, (kerVec3 a0 p0 a1 p1 a2 p2).2.1) := by
  have haux : ∀ c0 c1 c2 : Int,
      (if decide (-c0 > 0) && decide (-c2 > 0) && decide (-c1 > 0) then (-c0, -c2, -c1)
       else if decide (-c0 < 0) && decide (-c2 < 0) && decide (-c1 < 0) then (-(-c0), -(-c2), -(-c1))
       else (0, 0, 0)) =
      (let t := if decide (c0 > 0) && decide (c1 > 0) && decide (c2 > 0) then (c0, c1, c2)
        else if decide (c0 < 0) && decide (c1 < 0) && decide (c2 < 0) then (-c0, -c1, -c2)
        else (0, 0, 0)
       (t.1, t.2.2, t.2.1)) := fun c0 c1 c2 => by
    dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq, neg_neg]
    split_ifs <;> try rfl
    all_goals omega
  unfold kerVec3
  have h0 : dx2 a2 p2 * dy2 a1 p1 - dy2 a2 p2 * dx2 a1 p1 =
      -(dx2 a1 p1 * dy2 a2 p2 - dy2 a1 p1 * dx2 a2 p2) := by ring
  have h1 : dx2 a1 p1 * dy2 a0 p0 - dy2 a1 p1 * dx2 a0 p0 =
      -(dx2 a0 p0 * dy2 a1 p1 - dy2 a0 p0 * dx2 a1 p1) := by ring
  have h2 : dx2 a0 p0 * dy2 a2 p2 - dy2 a0 p0 * dx2 a2 p2 =
      -(dx2 a2 p2 * dy2 a0 p0 - dy2 a2 p2 * dx2 a0 p0) := by ring
  rw [h0, h1, h2]
  exact haux _ _ _

private lemma kerVec3_cyc (a0 p0 a1 p1 a2 p2 : Fin 6) :
    kerVec3 a1 p1 a2 p2 a0 p0 =
      ((kerVec3 a0 p0 a1 p1 a2 p2).2.1, (kerVec3 a0 p0 a1 p1 a2 p2).2.2, (kerVec3 a0 p0 a1 p1 a2 p2).1) := by
  unfold kerVec3
  set c0 := dx2 a1 p1 * dy2 a2 p2 - dy2 a1 p1 * dx2 a2 p2
  set c1 := dx2 a2 p2 * dy2 a0 p0 - dy2 a2 p2 * dx2 a0 p0
  set c2 := dx2 a0 p0 * dy2 a1 p1 - dy2 a0 p0 * dx2 a1 p1
  by_cases hp : c0 > 0 ∧ c1 > 0 ∧ c2 > 0
  · have hA : (decide (c0 > 0) && decide (c1 > 0) && decide (c2 > 0)) = true := by simp [hp.1, hp.2.1, hp.2.2]
    have hB : (decide (c1 > 0) && decide (c2 > 0) && decide (c0 > 0)) = true := by simp [hp.1, hp.2.1, hp.2.2]
    simp [hA, hB]
  · have hA : (decide (c0 > 0) && decide (c1 > 0) && decide (c2 > 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    have hB : (decide (c1 > 0) && decide (c2 > 0) && decide (c0 > 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    by_cases hn : c0 < 0 ∧ c1 < 0 ∧ c2 < 0
    · have hC : (decide (c0 < 0) && decide (c1 < 0) && decide (c2 < 0)) = true := by simp [hn.1, hn.2.1, hn.2.2]
      have hD : (decide (c1 < 0) && decide (c2 < 0) && decide (c0 < 0)) = true := by simp [hn.1, hn.2.1, hn.2.2]
      simp [hA, hB, hC, hD]
    · have hC : (decide (c0 < 0) && decide (c1 < 0) && decide (c2 < 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      have hD : (decide (c1 < 0) && decide (c2 < 0) && decide (c0 < 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp [hA, hB, hC, hD]

private lemma rawODE3_swap12 (a0 p0 a1 p1 a2 p2 : Fin 6) :
    rawODE3 a0 p0 a2 p2 a1 p1 = rawODE3 a0 p0 a1 p1 a2 p2 := by
  unfold rawODE3
  rw [kerVec3_swap12]
  dsimp only
  congr 1
  · exact addTerm2_comm _ a2 a1 _ _
  · exact addTerm2_comm _ a2 a1 _ _

private lemma rawODE3_cyc (a0 p0 a1 p1 a2 p2 : Fin 6) :
    rawODE3 a1 p1 a2 p2 a0 p0 = rawODE3 a0 p0 a1 p1 a2 p2 := by
  unfold rawODE3
  rw [kerVec3_cyc]
  dsimp only
  congr 1
  · rw [addTerm2_comm _ a2 a0, addTerm2_comm _ a1 a0]
  · rw [addTerm2_comm _ a2 a0, addTerm2_comm _ a1 a0]

private lemma affDet2_swap12 (a0 a1 a2 : Fin 6) : affDet2 a0 a2 a1 = -affDet2 a0 a1 a2 := by
  simp only [affDet2]; ring

private lemma affDet2_cyc (a0 a1 a2 : Fin 6) : affDet2 a1 a2 a0 = affDet2 a0 a1 a2 := by
  simp only [affDet2]; ring

private lemma hasPosKer3_swap12 {a0 p0 a1 p1 a2 p2 : Fin 6}
    (h : hasPosKer3 a0 p0 a1 p1 a2 p2 = true) : hasPosKer3 a0 p0 a2 p2 a1 p1 = true := by
  unfold hasPosKer3 at h ⊢
  rw [kerVec3_swap12]
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩

private lemma hasPosKer3_cyc {a0 p0 a1 p1 a2 p2 : Fin 6}
    (h : hasPosKer3 a0 p0 a1 p1 a2 p2 = true) : hasPosKer3 a1 p1 a2 p2 a0 p0 = true := by
  unfold hasPosKer3 at h ⊢
  rw [kerVec3_cyc]
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.2, h.2⟩, h.1.1⟩

private lemma checkTriple4_extract {q0 b1 q1 b2 q2 : Fin 6}
    (h41 : (4 : Fin 6) ≠ b1) (h42 : (4 : Fin 6) ≠ b2) (hlt : b1.1 < b2.1)
    (hq0 : (4 : Fin 6) ≠ q0) (hq1 : b1 ≠ q1) (hq2 : b2 ≠ q2)
    (hk : hasPosKer3 4 q0 b1 q1 b2 q2 = true)
    (hco : isCoop3 4 q0 b1 q1 b2 q2 = false)
    (hcm : isComp3 4 q0 b1 q1 b2 q2 = false)
    (hfx : isFactX3 4 q0 b1 q1 b2 q2 = false)
    (hfy : isFactY3 4 q0 b1 q1 b2 q2 = false) :
    affDet2 4 b1 b2 ≠ 0 ∧ matchesKnownODE (rawODE3 4 q0 b1 q1 b2 q2) = true := by
  have hchk := checkTriple4_all q0 b1 q1 b2 q2
  unfold checkTriple4 at hchk
  have hc1 : (q0 == 4 || b1 == 4 || b2 == 4 || !(decide (b1.1 < b2.1)) || b1 == q1 || b2 == q2) = false := by
    simp [hq0.symm, h41.symm, h42.symm, hlt, hq1, hq2]
  have hc2 : (!hasPosKer3 4 q0 b1 q1 b2 q2 || isCoop3 4 q0 b1 q1 b2 q2 || isComp3 4 q0 b1 q1 b2 q2 ||
      isFactX3 4 q0 b1 q1 b2 q2 || isFactY3 4 q0 b1 q1 b2 q2) = false := by
    simp [hk, hco, hcm, hfx, hfy]
  rw [hc1, hc2] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hchk
  exact hchk

/-- Master exhaustive classification lemma for all distinct-reactant 3-reaction bimolecular networks. -/
private lemma three_rxn_exhaustive (a0 p0 a1 p1 a2 p2 : Fin 6)
    (hdist01 : a0 ≠ a1) (hdist02 : a0 ≠ a2) (hdist12 : a1 ≠ a2)
    (hne0 : a0 ≠ p0) (hne1 : a1 ≠ p1) (hne2 : a2 ≠ p2)
    (hker : hasPosKer3 a0 p0 a1 p1 a2 p2 = true)
    (hncoop : isCoop3 a0 p0 a1 p1 a2 p2 = false)
    (hncomp : isComp3 a0 p0 a1 p1 a2 p2 = false)
    (hnfx : isFactX3 a0 p0 a1 p1 a2 p2 = false)
    (hnfy : isFactY3 a0 p0 a1 p1 a2 p2 = false) :
    affDet2 a0 a1 a2 ≠ 0 ∧ matchesKnownODE (rawODE3 a0 p0 a1 p1 a2 p2) = true := by
  have hbase : ∀ (q0 b1 q1 b2 q2 : Fin 6),
      (4 : Fin 6) ≠ b1 → (4 : Fin 6) ≠ b2 → b1 ≠ b2 →
      (4 : Fin 6) ≠ q0 → b1 ≠ q1 → b2 ≠ q2 →
      hasPosKer3 4 q0 b1 q1 b2 q2 = true →
      isCoop3 4 q0 b1 q1 b2 q2 = false →
      isComp3 4 q0 b1 q1 b2 q2 = false →
      isFactX3 4 q0 b1 q1 b2 q2 = false →
      isFactY3 4 q0 b1 q1 b2 q2 = false →
      affDet2 4 b1 b2 ≠ 0 ∧ matchesKnownODE (rawODE3 4 q0 b1 q1 b2 q2) = true := by
    intro q0 b1 q1 b2 q2 h41 h42 h12 hq0 hq1 hq2 hk hco hcm hfx hfy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h12) with hlt | hgt
    · exact checkTriple4_extract h41 h42 hlt hq0 hq1 hq2 hk hco hcm hfx hfy
    · have hres := checkTriple4_extract h42 h41 hgt hq0 hq2 hq1 (hasPosKer3_swap12 hk)
        (by simp only [isCoop3, Bool.and_eq_false_iff] at hco ⊢; tauto)
        (by simp only [isComp3, Bool.and_eq_false_iff] at hcm ⊢; tauto)
        (by simp only [isFactX3, pairFactX2_symm b2 q2 b1 q1, Bool.and_eq_false_iff] at hfx ⊢; tauto)
        (by simp only [isFactY3, pairFactY2_symm b2 q2 b1 q1, Bool.and_eq_false_iff] at hfy ⊢; tauto)
      rw [affDet2_swap12, neg_ne_zero] at hres
      rw [rawODE3_swap12] at hres
      exact hres
  have hhas4 : a0 = 4 ∨ a1 = 4 ∨ a2 = 4 := by
    by_contra hnone; push Not at hnone
    have h0 := rxnCoop2_of_ne_four a0 p0 hnone.1
    have h1 := rxnCoop2_of_ne_four a1 p1 hnone.2.1
    have h2 := rxnCoop2_of_ne_four a2 p2 hnone.2.2
    simp [isCoop3, h0, h1, h2] at hncoop
  rcases hhas4 with rfl | rfl | rfl
  · exact hbase p0 a1 p1 a2 p2 hdist01 hdist02 hdist12 hne0 hne1 hne2 hker hncoop hncomp hnfx hnfy
  · have hres := hbase p1 a2 p2 a0 p0 hdist12 hdist01.symm hdist02.symm hne1 hne2 hne0
      (hasPosKer3_cyc hker)
      (by simp only [isCoop3, Bool.and_eq_false_iff] at hncoop ⊢; tauto)
      (by simp only [isComp3, Bool.and_eq_false_iff] at hncomp ⊢; tauto)
      (by simp only [isFactX3, pairFactX2_symm a2 p2 a0 p0, pairFactX2_symm 4 p1 a0 p0, Bool.and_eq_false_iff] at hnfx ⊢; tauto)
      (by simp only [isFactY3, pairFactY2_symm a2 p2 a0 p0, pairFactY2_symm 4 p1 a0 p0, Bool.and_eq_false_iff] at hnfy ⊢; tauto)
    rw [affDet2_cyc, rawODE3_cyc] at hres
    exact hres
  · have hres := hbase p2 a0 p0 a1 p1 hdist02.symm hdist12.symm hdist01 hne2 hne0 hne1
      (hasPosKer3_cyc (hasPosKer3_cyc hker))
      (by simp only [isCoop3, Bool.and_eq_false_iff] at hncoop ⊢; tauto)
      (by simp only [isComp3, Bool.and_eq_false_iff] at hncomp ⊢; tauto)
      (by simp only [isFactX3, pairFactX2_symm 4 p2 a0 p0, pairFactX2_symm 4 p2 a1 p1, Bool.and_eq_false_iff] at hnfx ⊢; tauto)
      (by simp only [isFactY3, pairFactY2_symm 4 p2 a0 p0, pairFactY2_symm 4 p2 a1 p1, Bool.and_eq_false_iff] at hnfy ⊢; tauto)
    rw [affDet2_cyc, affDet2_cyc, rawODE3_cyc, rawODE3_cyc] at hres
    exact hres

/-! ### Section 5: 2D Stiemke-Gordan, Duplicate-Reactant Merge, 3D→2D Reduction, & `OMA.solution` -/

/-- Encode a bimolecular 2D species vector `(a, b)` with `a + b ≤ 2` as `Fin 6`. -/
private def encodeComplex2 (a b : ℕ) : Fin 6 :=
  if a = 0 ∧ b = 0 then 0
  else if a = 1 ∧ b = 0 then 1
  else if a = 0 ∧ b = 1 then 2
  else if a = 2 ∧ b = 0 then 3
  else if a = 1 ∧ b = 1 then 4
  else 5

private lemma cx2_encodeComplex2 {a b : ℕ} (h : a + b ≤ 2) :
    cx2 (encodeComplex2 a b) = (a : Int) := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | decide

private lemma cy2_encodeComplex2 {a b : ℕ} (h : a + b ≤ 2) :
    cy2 (encodeComplex2 a b) = (b : Int) := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | decide

private lemma evalMon2_encodeComplex2 {a b : ℕ} (h : a + b ≤ 2) (x y : ℝ) :
    evalMon2 (encodeComplex2 a b) x y = x ^ a * y ^ b := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | (simp [encodeComplex2, evalMon2]; try ring)

private lemma evalMon2_nonneg (c : Fin 6) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalMon2 c x y := by
  fin_cases c <;> simp only [evalMon2] <;> positivity

private def dMon2X (c : Fin 6) (x y : ℝ) : ℝ :=
  match c.1 with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 * x | 4 => y | _ => 0

private def dMon2Y (c : Fin 6) (x y : ℝ) : ℝ :=
  match c.1 with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => x | _ => 2 * y

private lemma evalMon2_hasDerivAt {x y : ℝ → ℝ} {x' y' t : ℝ} (c : Fin 6)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun τ => evalMon2 c (x τ) (y τ))
      (dMon2X c (x t) (y t) * x' + dMon2Y c (x t) (y t) * y') t := by
  fin_cases c
  · simpa [evalMon2, dMon2X, dMon2Y] using hasDerivAt_const t (1 : ℝ)
  · simpa [evalMon2, dMon2X, dMon2Y] using hx
  · simpa [evalMon2, dMon2X, dMon2Y] using hy
  · have hm := hx.fun_mul hx
    have hc : x' * x t + x t * x' = 2 * x t * x' + 0 * y' := by ring
    rw [hc] at hm
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => sq (x τ))
  · have hm := hx.fun_mul hy
    have hc : x' * y t + x t * y' = y t * x' + x t * y' := by ring
    rwa [hc] at hm
  · have hm := hy.fun_mul hy
    have hc : y' * y t + y t * y' = 0 * x' + 2 * y t * y' := by ring
    rw [hc] at hm
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => sq (y τ))

private lemma dMon2X_abs_le (c : Fin 6) {x y M : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |dMon2X c x y| ≤ 2 * M + 1 := by
  fin_cases c <;> simp only [dMon2X]
  · rw [abs_zero]; linarith
  · rw [abs_one]; linarith
  · rw [abs_zero]; linarith
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · linarith
  · rw [abs_zero]; linarith

private lemma dMon2Y_abs_le (c : Fin 6) {x y M : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |dMon2Y c x y| ≤ 2 * M + 1 := by
  fin_cases c <;> simp only [dMon2Y]
  · rw [abs_zero]; linarith
  · rw [abs_zero]; linarith
  · rw [abs_one]; linarith
  · rw [abs_zero]; linarith
  · linarith
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith

private lemma dMon2Y_eq_zero_of_cy0 {c : Fin 6} (h : cy2 c = 0) (x y : ℝ) : dMon2Y c x y = 0 := by
  fin_cases c <;> simp [cy2, dMon2Y] at h ⊢

private lemma dMon2X_eq_zero_of_cx0 {c : Fin 6} (h : cx2 c = 0) (x y : ℝ) : dMon2X c x y = 0 := by
  fin_cases c <;> simp [cx2, dMon2X] at h ⊢

private lemma dMon2X_nonneg (c : Fin 6) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ dMon2X c x y := by
  fin_cases c <;> simp only [dMon2X] <;> positivity

private lemma dMon2Y_nonneg (c : Fin 6) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ dMon2Y c x y := by
  fin_cases c <;> simp only [dMon2Y] <;> positivity

private lemma evalMon2_scale (c : Fin 6) {xs ys : ℝ} (hxs : 0 < xs) (hys : 0 < ys) (x y : ℝ) :
    evalMon2 c x y = xs ^ (cx2 c).toNat * ys ^ (cy2 c).toNat * evalMon2 c (x / xs) (y / ys) := by
  have h0 : (0 : Int).toNat = 0 := rfl
  have h1 : (1 : Int).toNat = 1 := rfl
  have h2 : (2 : Int).toNat = 2 := rfl
  fin_cases c <;> simp only [evalMon2, cx2, cy2, h0, h1, h2] <;> norm_num <;>
    field_simp [hxs.ne', hys.ne']

private lemma evalMon2_eq_zero_imp {c : Fin 6} {x y : ℝ} (hc : c ≠ 0) (h0 : evalMon2 c x y = 0) :
    x * y = 0 := by
  fin_cases c
  · exact absurd rfl hc
  · simp [evalMon2] at h0; simp [h0]
  · simp [evalMon2] at h0; simp [h0]
  · simp [evalMon2] at h0; simp [h0]
  · simpa [evalMon2] using h0
  · simp [evalMon2] at h0; simp [h0]

/-- If a single bimolecular monomial `evalMon2 c (v 0) (v 1)` vanishes on compact invariant `K ⊆ {v 2 = 0}`,
then `coverEntropy (Φ 1) K ≤ 0`. -/
private lemma coverEntropy_le_zero_of_mon2_vanish
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0) (c : Fin 6) (hvan : ∀ v ∈ K, evalMon2 c (v 0) (v 1) = 0) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  by_cases hc0 : c = 0
  · subst hc0
    have hemp : K = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv => by
      have := hvan v hv; simp [evalMon2] at this
    simp [hemp]
  · exact coverEntropy_le_zero_of_axes hflow hlip hz fun v hv => evalMon2_eq_zero_imp hc0 (hvan v hv)

/-- 2D linear Lyapunov on a finite list of bimolecular monomial terms `(c, vx, vy)`. -/
private lemma coverEntropy_le_zero_of_2d_terms_lyap
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (terms : List (Fin 6 × ℝ × ℝ))
    (hVx : ∀ w ∈ K, V w 0 = (terms.map fun t => t.2.1 * evalMon2 t.1 (w 0) (w 1)).sum)
    (hVy : ∀ w ∈ K, V w 1 = (terms.map fun t => t.2.2 * evalMon2 t.1 (w 0) (w 1)).sum)
    (wx wy : ℝ)
    (hnn : ∀ t ∈ terms, 0 ≤ wx * t.2.1 + wy * t.2.2)
    (hpos : ∃ t ∈ terms, 0 < wx * t.2.1 + wy * t.2.2) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  let L : (Fin 3 → ℝ) → ℝ := fun w => wx * w 0 + wy * w 1
  have hL_cont : ContinuousOn L K :=
    (((continuous_apply (0 : Fin 3) : Continuous fun w : Fin 3 → ℝ => w 0).const_mul wx).add
      ((continuous_apply (1 : Fin 3) : Continuous fun w : Fin 3 → ℝ => w 1).const_mul wy)).continuousOn
  have hlin_sum : ∀ (l : List (Fin 6 × ℝ × ℝ)) (x y : ℝ),
      wx * (l.map fun t => t.2.1 * evalMon2 t.1 x y).sum +
      wy * (l.map fun t => t.2.2 * evalMon2 t.1 x y).sum =
      (l.map fun t => (wx * t.2.1 + wy * t.2.2) * evalMon2 t.1 x y).sum := by
    intro l x y
    induction l with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons]; linarith
  have hL_deriv : ∀ v ∈ K, ∀ s : ℝ, HasDerivAt (fun τ => L (Φ τ v))
      ((terms.map fun t => (wx * t.2.1 + wy * t.2.2) * evalMon2 t.1 (Φ s v 0) (Φ s v 1)).sum) s := by
    intro v hv s
    have h1 := ((hasDerivAt_pi.mp (hflow.deriv v hv s)) 0).const_mul wx
    have h2 := ((hasDerivAt_pi.mp (hflow.deriv v hv s)) 1).const_mul wy
    have h := h1.fun_add h2
    rw [hVx _ (hflow.mem v hv s), hVy _ (hflow.mem v hv s), hlin_sum] at h
    exact h
  have hL_mono : ∀ v ∈ K, ∀ s : ℝ, 0 ≤ s → L v ≤ L (Φ s v) := by
    intro v hv s hs
    have hmon := monotone_of_deriv_nonneg (fun τ => (hL_deriv v hv τ).differentiableAt) fun τ => by
      rw [(hL_deriv v hv τ).deriv]
      refine List.sum_nonneg fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact mul_nonneg (hnn t ht) (evalMon2_nonneg t.1
        (hflow.nonneg _ (hflow.mem v hv τ) 0) (hflow.nonneg _ (hflow.mem v hv τ) 1))
    have hle := hmon hs
    dsimp only at hle
    rwa [hflow.zero v hv] at hle
  obtain ⟨hK0_flow, hK0_ent⟩ := coverEntropy_le_of_lyapunov hflow hlip hL_cont hL_mono
  obtain ⟨t0, ht0_mem, ht0_pos⟩ := hpos
  refine hK0_ent.trans (coverEntropy_le_zero_of_mon2_vanish hK0_flow (hlip.mono fun _ hv => hv.1)
    (fun v hv => hz v hv.1) t0.1 fun v hv => ?_)
  have hd0 : deriv (fun τ => L (Φ τ v)) 0 = 0 := by
    have hc : (fun τ => L (Φ τ v)) = fun _ => L v := funext hv.2
    rw [hc]; simp
  rw [(hL_deriv v hv.1 0).deriv, hflow.zero v hv.1] at hd0
  have hterm0 := list_mem_eq_zero_of_sum_eq_zero
    (fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact mul_nonneg (hnn t ht) (evalMon2_nonneg t.1 (hflow.nonneg v hv.1 0) (hflow.nonneg v hv.1 1)))
    hd0 _ (List.mem_map_of_mem ht0_mem)
  exact (mul_eq_zero.mp hterm0).resolve_left ht0_pos.ne'

/-- At most 2 bimolecular monomial terms on `{v 2 = 0}` always have zero topological entropy! -/
private lemma coverEntropy_le_zero_of_2d_le2_terms
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (terms : List (Fin 6 × ℝ × ℝ)) (hlen : terms.length ≤ 2)
    (hVx : ∀ w ∈ K, V w 0 = (terms.map fun t => t.2.1 * evalMon2 t.1 (w 0) (w 1)).sum)
    (hVy : ∀ w ∈ K, V w 1 = (terms.map fun t => t.2.2 * evalMon2 t.1 (w 0) (w 1)).sum) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  have hcons_of : ∀ (wx wy : ℝ), (wx ≠ 0 ∨ wy ≠ 0) →
      (∀ t ∈ terms, wx * t.2.1 + wy * t.2.2 = 0) → Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
    intro wx wy hne h0
    refine coverEntropy_le_zero_of_2d_linear_conserved hflow hlip hz wx wy hne fun v hv s => ?_
    have hsum_zero : ∀ (l : List (Fin 6 × ℝ × ℝ)) (x y : ℝ),
        (∀ t ∈ l, wx * t.2.1 + wy * t.2.2 = 0) →
        wx * (l.map fun t => t.2.1 * evalMon2 t.1 x y).sum +
        wy * (l.map fun t => t.2.2 * evalMon2 t.1 x y).sum = 0 := by
      intro l x y hl0
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hl0 a (List.mem_cons_self ..)
        have htl := ih fun t ht => hl0 t (List.mem_cons_of_mem _ ht)
        linear_combination evalMon2 a.1 x y * ha + htl
    have hd : ∀ τ, HasDerivAt (fun r => wx * Φ r v 0 + wy * Φ r v 1) 0 τ := fun τ => by
      have h1 := ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0).const_mul wx
      have h2 := ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 1).const_mul wy
      have h := h1.fun_add h2
      rw [hVx _ (hflow.mem v hv τ), hVy _ (hflow.mem v hv τ)] at h
      rwa [hsum_zero terms (Φ τ v 0) (Φ τ v 1) h0] at h
    have hconst := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) s 0
    simpa [hflow.zero v hv] using hconst
  match terms with
  | [] => exact hcons_of 1 0 (Or.inl one_ne_zero) (by simp)
  | [t0] =>
    by_cases h0 : t0.2.1 = 0 ∧ t0.2.2 = 0
    · exact hcons_of 1 0 (Or.inl one_ne_zero) (by simp [h0.1])
    · refine hcons_of (-t0.2.2) t0.2.1 ?_ (by intro t ht; simp at ht; subst ht; ring)
      by_contra hne; push Not at hne; exact h0 ⟨hne.2, by linarith⟩
  | [t0, t1] =>
    let D : ℝ := t0.2.1 * t1.2.2 - t0.2.2 * t1.2.1
    by_cases hD : D = 0
    · by_cases h0 : t0.2.1 = 0 ∧ t0.2.2 = 0
      · by_cases h1 : t1.2.1 = 0 ∧ t1.2.2 = 0
        · exact hcons_of 1 0 (Or.inl one_ne_zero) (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [h0.1, h0.2, h1.1, h1.2])
        · refine hcons_of (-t1.2.2) t1.2.1 (by by_contra h; push Not at h; exact h1 ⟨h.2, by linarith⟩) ?_
          intro t ht; simp at ht; rcases ht with rfl | rfl
          · simp [h0.1, h0.2]
          · ring
      · refine hcons_of (-t0.2.2) t0.2.1 (by by_contra h; push Not at h; exact h0 ⟨h.2, by linarith⟩) ?_
        intro t ht; simp at ht; rcases ht with rfl | rfl
        · ring
        · simp only [D] at hD; linarith
    · let wx : ℝ := (t1.2.2 - t0.2.2) / D
      let wy : ℝ := (t0.2.1 - t1.2.1) / D
      have hw0 : wx * t0.2.1 + wy * t0.2.2 = 1 := by
        have hnum : wx * t0.2.1 + wy * t0.2.2 = ((t1.2.2 - t0.2.2) * t0.2.1 + (t0.2.1 - t1.2.1) * t0.2.2) / D := by
          simp only [wx, wy]; ring
        rw [hnum, div_eq_iff hD]; simp only [D]; ring
      have hw1 : wx * t1.2.1 + wy * t1.2.2 = 1 := by
        have hnum : wx * t1.2.1 + wy * t1.2.2 = ((t1.2.2 - t0.2.2) * t1.2.1 + (t0.2.1 - t1.2.1) * t1.2.2) / D := by
          simp only [wx, wy]; ring
        rw [hnum, div_eq_iff hD]; simp only [D]; ring
      refine coverEntropy_le_zero_of_2d_terms_lyap hflow hlip hz [t0, t1] hVx hVy wx wy ?_ ⟨t0, by simp, by linarith⟩
      intro t ht; simp at ht; rcases ht with rfl | rfl <;> linarith
  | _ :: _ :: _ :: _ => simp at hlen

/-- Helper: positive scaling `(xs, ys, lam)` matching three affinely independent 2D monomials
to a positive right kernel `(ker0, ker1, ker2)`. -/
private lemma exists_pos_scaling_of_affDet_ne_zero
    {a0 a1 a2 : Fin 6} (hdet : affDet2 a0 a1 a2 ≠ 0)
    {k0 k1 k2 : ℝ} (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2)
    {c0 c1 c2 : Int} (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∃ xs ys lam : ℝ, 0 < xs ∧ 0 < ys ∧ 0 < lam ∧
      k0 * xs ^ (cx2 a0).toNat * ys ^ (cy2 a0).toNat = lam * (c0 : ℝ) ∧
      k1 * xs ^ (cx2 a1).toNat * ys ^ (cy2 a1).toNat = lam * (c1 : ℝ) ∧
      k2 * xs ^ (cx2 a2).toNat * ys ^ (cy2 a2).toNat = lam * (c2 : ℝ) := by
  have hc0R : (0 : ℝ) < (c0 : ℝ) := Int.cast_pos.mpr hc0
  have hc1R : (0 : ℝ) < (c1 : ℝ) := Int.cast_pos.mpr hc1
  have hc2R : (0 : ℝ) < (c2 : ℝ) := Int.cast_pos.mpr hc2
  let D : ℝ := (affDet2 a0 a1 a2 : ℝ)
  have hD : D ≠ 0 := Int.cast_ne_zero.mpr hdet
  let R1 : ℝ := Real.log ((c1 : ℝ) / k1 / ((c0 : ℝ) / k0))
  let R2 : ℝ := Real.log ((c2 : ℝ) / k2 / ((c0 : ℝ) / k0))
  let dx1 : ℝ := (cx2 a1 : ℝ) - (cx2 a0 : ℝ)
  let dy1 : ℝ := (cy2 a1 : ℝ) - (cy2 a0 : ℝ)
  let dx2' : ℝ := (cx2 a2 : ℝ) - (cx2 a0 : ℝ)
  let dy2' : ℝ := (cy2 a2 : ℝ) - (cy2 a0 : ℝ)
  have hD_eq : dx1 * dy2' - dy1 * dx2' = D := by
    simp only [D, affDet2, dx1, dy1, dx2', dy2']; push_cast; ring
  let u : ℝ := (dy2' * R1 - dy1 * R2) / D
  let v : ℝ := (-dx2' * R1 + dx1 * R2) / D
  have hu1 : dx1 * u + dy1 * v = R1 := by
    simp only [u, v]; field_simp [hD]; rw [← hD_eq]; ring
  have hu2 : dx2' * u + dy2' * v = R2 := by
    simp only [u, v]; field_simp [hD]; rw [← hD_eq]; ring
  let xs : ℝ := Real.exp u
  let ys : ℝ := Real.exp v
  have hxs : 0 < xs := Real.exp_pos u
  have hys : 0 < ys := Real.exp_pos v
  let lam : ℝ := k0 * xs ^ (cx2 a0).toNat * ys ^ (cy2 a0).toNat / (c0 : ℝ)
  have hlam : 0 < lam := by positivity
  have hpow_exp : ∀ (a : Fin 6), xs ^ (cx2 a).toNat * ys ^ (cy2 a).toNat =
      Real.exp ((cx2 a : ℝ) * u + (cy2 a : ℝ) * v) := fun a => by
    have h0 : (0 : Int).toNat = 0 := rfl
    have h1 : (1 : Int).toNat = 1 := rfl
    have h2 : (2 : Int).toNat = 2 := rfl
    fin_cases a
    · simp only [cx2, cy2, xs, ys, h0]; norm_num
    · simp only [cx2, cy2, xs, ys, h0, h1]; norm_num
    · simp only [cx2, cy2, xs, ys, h0, h1]; norm_num
    · simp only [cx2, cy2, xs, ys, h0, h2]; norm_num; rw [sq, ← Real.exp_add]; congr 1; ring
    · simp only [cx2, cy2, xs, ys, h1]; norm_num; rw [← Real.exp_add]
    · simp only [cx2, cy2, xs, ys, h0, h2]; norm_num; rw [sq, ← Real.exp_add]; congr 1; ring
  refine ⟨xs, ys, lam, hxs, hys, hlam, ?_, ?_, ?_⟩
  · simp only [lam]; field_simp [hc0R.ne']
  · have hdiv_exp : Real.exp ((cx2 a1 : ℝ) * u + (cy2 a1 : ℝ) * v) /
        Real.exp ((cx2 a0 : ℝ) * u + (cy2 a0 : ℝ) * v) = (c1 : ℝ) / k1 / ((c0 : ℝ) / k0) := by
      rw [← Real.exp_sub]
      have hsub : (cx2 a1 : ℝ) * u + (cy2 a1 : ℝ) * v - ((cx2 a0 : ℝ) * u + (cy2 a0 : ℝ) * v) = R1 := by
        rw [← hu1]; simp only [dx1, dy1]; ring
      rw [hsub, Real.exp_log (by positivity)]
    have hmul0 := hpow_exp a0
    have hmul1 := hpow_exp a1
    have hexp0 : 0 < Real.exp ((cx2 a0 : ℝ) * u + (cy2 a0 : ℝ) * v) := Real.exp_pos _
    rw [div_eq_iff hexp0.ne'] at hdiv_exp
    calc k1 * xs ^ (cx2 a1).toNat * ys ^ (cy2 a1).toNat
        = k1 * (xs ^ (cx2 a1).toNat * ys ^ (cy2 a1).toNat) := by ring
      _ = k1 * (((c1 : ℝ) / k1 / ((c0 : ℝ) / k0)) * (xs ^ (cx2 a0).toNat * ys ^ (cy2 a0).toNat)) := by
            rw [hmul1, hdiv_exp, ← hmul0]
      _ = lam * (c1 : ℝ) := by simp only [lam]; field_simp [hk0.ne', hk1.ne', hc0R.ne']
  · have hdiv_exp : Real.exp ((cx2 a2 : ℝ) * u + (cy2 a2 : ℝ) * v) /
        Real.exp ((cx2 a0 : ℝ) * u + (cy2 a0 : ℝ) * v) = (c2 : ℝ) / k2 / ((c0 : ℝ) / k0) := by
      rw [← Real.exp_sub]
      have hsub : (cx2 a2 : ℝ) * u + (cy2 a2 : ℝ) * v - ((cx2 a0 : ℝ) * u + (cy2 a0 : ℝ) * v) = R2 := by
        rw [← hu2]; simp only [dx2', dy2']; ring
      rw [hsub, Real.exp_log (by positivity)]
    have hmul0 := hpow_exp a0
    have hmul2 := hpow_exp a2
    have hexp0 : 0 < Real.exp ((cx2 a0 : ℝ) * u + (cy2 a0 : ℝ) * v) := Real.exp_pos _
    rw [div_eq_iff hexp0.ne'] at hdiv_exp
    calc k2 * xs ^ (cx2 a2).toNat * ys ^ (cy2 a2).toNat
        = k2 * (xs ^ (cx2 a2).toNat * ys ^ (cy2 a2).toNat) := by ring
      _ = k2 * (((c2 : ℝ) / k2 / ((c0 : ℝ) / k0)) * (xs ^ (cx2 a0).toNat * ys ^ (cy2 a0).toNat)) := by
            rw [hmul2, hdiv_exp, ← hmul0]
      _ = lam * (c2 : ℝ) := by simp only [lam]; field_simp [hk0.ne', hk2.ne', hc0R.ne']

/-- Shared Jacobian helper for cooperative/competitive 3-reaction 2D networks. -/
private lemma three_distinct_2d_monotone
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (a0 p0 a1 p1 a2 p2 : Fin 6) (k0 k1 k2 : ℝ)
    (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hVx : ∀ w ∈ K, V w 0 =
      k0 * (dx2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dx2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dx2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1))
    (hVy : ∀ w ∈ K, V w 1 =
      k0 * (dy2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dy2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dy2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1))
    (hmon : isCoop3 a0 p0 a1 p1 a2 p2 = true ∨ isComp3 a0 p0 a1 p1 a2 p2 = true) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  obtain ⟨M, hM0, hM⟩ := norm_le_of_compact hflow.compact
  let fx : (Fin 3 → ℝ) → ℝ := fun w =>
    k0 * (dx2 a0 p0 : ℝ) * dMon2X a0 (w 0) (w 1) +
    k1 * (dx2 a1 p1 : ℝ) * dMon2X a1 (w 0) (w 1) +
    k2 * (dx2 a2 p2 : ℝ) * dMon2X a2 (w 0) (w 1)
  let fy : (Fin 3 → ℝ) → ℝ := fun w =>
    k0 * (dx2 a0 p0 : ℝ) * dMon2Y a0 (w 0) (w 1) +
    k1 * (dx2 a1 p1 : ℝ) * dMon2Y a1 (w 0) (w 1) +
    k2 * (dx2 a2 p2 : ℝ) * dMon2Y a2 (w 0) (w 1)
  let gx : (Fin 3 → ℝ) → ℝ := fun w =>
    k0 * (dy2 a0 p0 : ℝ) * dMon2X a0 (w 0) (w 1) +
    k1 * (dy2 a1 p1 : ℝ) * dMon2X a1 (w 0) (w 1) +
    k2 * (dy2 a2 p2 : ℝ) * dMon2X a2 (w 0) (w 1)
  let gy : (Fin 3 → ℝ) → ℝ := fun w =>
    k0 * (dy2 a0 p0 : ℝ) * dMon2Y a0 (w 0) (w 1) +
    k1 * (dy2 a1 p1 : ℝ) * dMon2Y a1 (w 0) (w 1) +
    k2 * (dy2 a2 p2 : ℝ) * dMon2Y a2 (w 0) (w 1)
  refine coverEntropy_le_zero_of_monotone_2d hflow hlip hz fx fy gx gy ?_ ?_ ?_
  · intro v hv t
    have hdx := (hasDerivAt_pi.mp (hflow.deriv v hv t)) 0
    have hdy := (hasDerivAt_pi.mp (hflow.deriv v hv t)) 1
    have hm0 := evalMon2_hasDerivAt a0 hdx hdy
    have hm1 := evalMon2_hasDerivAt a1 hdx hdy
    have hm2 := evalMon2_hasDerivAt a2 hdx hdy
    constructor
    · have hsum := ((hm0.const_mul (k0 * (dx2 a0 p0 : ℝ))).fun_add
        (hm1.const_mul (k1 * (dx2 a1 p1 : ℝ)))).fun_add
        (hm2.const_mul (k2 * (dx2 a2 p2 : ℝ)))
      have heq : (fun τ => V (Φ τ v) 0) = fun τ =>
          k0 * (dx2 a0 p0 : ℝ) * evalMon2 a0 (Φ τ v 0) (Φ τ v 1) +
          k1 * (dx2 a1 p1 : ℝ) * evalMon2 a1 (Φ τ v 0) (Φ τ v 1) +
          k2 * (dx2 a2 p2 : ℝ) * evalMon2 a2 (Φ τ v 0) (Φ τ v 1) :=
        funext fun τ => hVx _ (hflow.mem v hv τ)
      rw [heq]
      have hc : k0 * (dx2 a0 p0 : ℝ) * (dMon2X a0 (Φ t v 0) (Φ t v 1) * V (Φ t v) 0 + dMon2Y a0 (Φ t v 0) (Φ t v 1) * V (Φ t v) 1) +
          k1 * (dx2 a1 p1 : ℝ) * (dMon2X a1 (Φ t v 0) (Φ t v 1) * V (Φ t v) 0 + dMon2Y a1 (Φ t v 0) (Φ t v 1) * V (Φ t v) 1) +
          k2 * (dx2 a2 p2 : ℝ) * (dMon2X a2 (Φ t v 0) (Φ t v 1) * V (Φ t v) 0 + dMon2Y a2 (Φ t v 0) (Φ t v 1) * V (Φ t v) 1) =
          fx (Φ t v) * V (Φ t v) 0 + fy (Φ t v) * V (Φ t v) 1 := by simp only [fx, fy]; ring
      rwa [hc] at hsum
    · have hsum := ((hm0.const_mul (k0 * (dy2 a0 p0 : ℝ))).fun_add
        (hm1.const_mul (k1 * (dy2 a1 p1 : ℝ)))).fun_add
        (hm2.const_mul (k2 * (dy2 a2 p2 : ℝ)))
      have heq : (fun τ => V (Φ τ v) 1) = fun τ =>
          k0 * (dy2 a0 p0 : ℝ) * evalMon2 a0 (Φ τ v 0) (Φ τ v 1) +
          k1 * (dy2 a1 p1 : ℝ) * evalMon2 a1 (Φ τ v 0) (Φ τ v 1) +
          k2 * (dy2 a2 p2 : ℝ) * evalMon2 a2 (Φ τ v 0) (Φ τ v 1) :=
        funext fun τ => hVy _ (hflow.mem v hv τ)
      rw [heq]
      have hc : k0 * (dy2 a0 p0 : ℝ) * (dMon2X a0 (Φ t v 0) (Φ t v 1) * V (Φ t v) 0 + dMon2Y a0 (Φ t v 0) (Φ t v 1) * V (Φ t v) 1) +
          k1 * (dy2 a1 p1 : ℝ) * (dMon2X a1 (Φ t v 0) (Φ t v 1) * V (Φ t v) 0 + dMon2Y a1 (Φ t v 0) (Φ t v 1) * V (Φ t v) 1) +
          k2 * (dy2 a2 p2 : ℝ) * (dMon2X a2 (Φ t v 0) (Φ t v 1) * V (Φ t v) 0 + dMon2Y a2 (Φ t v 0) (Φ t v 1) * V (Φ t v) 1) =
          gx (Φ t v) * V (Φ t v) 0 + gy (Φ t v) * V (Φ t v) 1 := by simp only [gx, gy]; ring
      rwa [hc] at hsum
  · let B : ℝ := (|k0 * (dx2 a0 p0 : ℝ)| + |k1 * (dx2 a1 p1 : ℝ)| + |k2 * (dx2 a2 p2 : ℝ)| +
      |k0 * (dy2 a0 p0 : ℝ)| + |k1 * (dy2 a1 p1 : ℝ)| + |k2 * (dy2 a2 p2 : ℝ)|) * (2 * M + 1)
    refine ⟨B, by positivity, fun w hw => ?_⟩
    have htri : ∀ (u0 u1 u2 v0 v1 v2 : ℝ), |v0| ≤ 2 * M + 1 → |v1| ≤ 2 * M + 1 → |v2| ≤ 2 * M + 1 →
        |u0 * v0 + u1 * v1 + u2 * v2| ≤ (|u0| + |u1| + |u2|) * (2 * M + 1) := fun u0 u1 u2 v0 v1 v2 h0 h1 h2 => by
      have ha := abs_add_le (u0 * v0 + u1 * v1) (u2 * v2)
      have hb := abs_add_le (u0 * v0) (u1 * v1)
      rw [abs_mul] at ha
      rw [abs_mul, abs_mul] at hb
      have h0' := mul_le_mul_of_nonneg_left h0 (abs_nonneg u0)
      have h1' := mul_le_mul_of_nonneg_left h1 (abs_nonneg u1)
      have h2' := mul_le_mul_of_nonneg_left h2 (abs_nonneg u2)
      linarith
    have h2M : 0 ≤ 2 * M + 1 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (htri _ _ _ _ _ _ (dMon2X_abs_le a0 hM0 (hM w hw 0) (hM w hw 1))
        (dMon2X_abs_le a1 hM0 (hM w hw 0) (hM w hw 1))
        (dMon2X_abs_le a2 hM0 (hM w hw 0) (hM w hw 1))).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (k0 * (dy2 a0 p0 : ℝ)), abs_nonneg (k1 * (dy2 a1 p1 : ℝ)), abs_nonneg (k2 * (dy2 a2 p2 : ℝ))]) h2M)
    · exact (htri _ _ _ _ _ _ (dMon2Y_abs_le a0 hM0 (hM w hw 0) (hM w hw 1))
        (dMon2Y_abs_le a1 hM0 (hM w hw 0) (hM w hw 1))
        (dMon2Y_abs_le a2 hM0 (hM w hw 0) (hM w hw 1))).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (k0 * (dy2 a0 p0 : ℝ)), abs_nonneg (k1 * (dy2 a1 p1 : ℝ)), abs_nonneg (k2 * (dy2 a2 p2 : ℝ))]) h2M)
    · exact (htri _ _ _ _ _ _ (dMon2X_abs_le a0 hM0 (hM w hw 0) (hM w hw 1))
        (dMon2X_abs_le a1 hM0 (hM w hw 0) (hM w hw 1))
        (dMon2X_abs_le a2 hM0 (hM w hw 0) (hM w hw 1))).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (k0 * (dx2 a0 p0 : ℝ)), abs_nonneg (k1 * (dx2 a1 p1 : ℝ)), abs_nonneg (k2 * (dx2 a2 p2 : ℝ))]) h2M)
    · exact (htri _ _ _ _ _ _ (dMon2Y_abs_le a0 hM0 (hM w hw 0) (hM w hw 1))
        (dMon2Y_abs_le a1 hM0 (hM w hw 0) (hM w hw 1))
        (dMon2Y_abs_le a2 hM0 (hM w hw 0) (hM w hw 1))).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (k0 * (dx2 a0 p0 : ℝ)), abs_nonneg (k1 * (dx2 a1 p1 : ℝ)), abs_nonneg (k2 * (dx2 a2 p2 : ℝ))]) h2M)
  · rcases hmon with hcoop | hcomp
    · left; intro w hw
      have hterm_fy : ∀ (a p : Fin 6) (k : ℝ), 0 < k → rxnCoop2 a p = true →
          0 ≤ k * (dx2 a p : ℝ) * dMon2Y a (w 0) (w 1) := fun a p k hk hok => by
        simp only [rxnCoop2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        rcases hok.1 with hcy0 | hdxnn
        · rw [dMon2Y_eq_zero_of_cy0 hcy0]; simp
        · exact mul_nonneg (mul_nonneg hk.le (by exact_mod_cast hdxnn))
            (dMon2Y_nonneg a (hflow.nonneg w hw 0) (hflow.nonneg w hw 1))
      have hterm_gx : ∀ (a p : Fin 6) (k : ℝ), 0 < k → rxnCoop2 a p = true →
          0 ≤ k * (dy2 a p : ℝ) * dMon2X a (w 0) (w 1) := fun a p k hk hok => by
        simp only [rxnCoop2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        rcases hok.2 with hcx0 | hdynn
        · rw [dMon2X_eq_zero_of_cx0 hcx0]; simp
        · exact mul_nonneg (mul_nonneg hk.le (by exact_mod_cast hdynn))
            (dMon2X_nonneg a (hflow.nonneg w hw 0) (hflow.nonneg w hw 1))
      simp only [isCoop3, Bool.and_eq_true] at hcoop
      exact ⟨add_nonneg (add_nonneg (hterm_fy a0 p0 k0 hk0 hcoop.1.1) (hterm_fy a1 p1 k1 hk1 hcoop.1.2))
          (hterm_fy a2 p2 k2 hk2 hcoop.2),
        add_nonneg (add_nonneg (hterm_gx a0 p0 k0 hk0 hcoop.1.1) (hterm_gx a1 p1 k1 hk1 hcoop.1.2))
          (hterm_gx a2 p2 k2 hk2 hcoop.2)⟩
    · right; intro w hw
      have hterm_fy : ∀ (a p : Fin 6) (k : ℝ), 0 < k → rxnComp2 a p = true →
          k * (dx2 a p : ℝ) * dMon2Y a (w 0) (w 1) ≤ 0 := fun a p k hk hok => by
        simp only [rxnComp2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        rcases hok.1 with hcy0 | hdxnp
        · rw [dMon2Y_eq_zero_of_cy0 hcy0]; simp
        · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le (by exact_mod_cast hdxnp))
            (dMon2Y_nonneg a (hflow.nonneg w hw 0) (hflow.nonneg w hw 1))
      have hterm_gx : ∀ (a p : Fin 6) (k : ℝ), 0 < k → rxnComp2 a p = true →
          k * (dy2 a p : ℝ) * dMon2X a (w 0) (w 1) ≤ 0 := fun a p k hk hok => by
        simp only [rxnComp2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        rcases hok.2 with hcx0 | hdynp
        · rw [dMon2X_eq_zero_of_cx0 hcx0]; simp
        · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le (by exact_mod_cast hdynp))
            (dMon2X_nonneg a (hflow.nonneg w hw 0) (hflow.nonneg w hw 1))
      simp only [isComp3, Bool.and_eq_true] at hcomp
      exact ⟨add_nonpos (add_nonpos (hterm_fy a0 p0 k0 hk0 hcomp.1.1) (hterm_fy a1 p1 k1 hk1 hcomp.1.2))
          (hterm_fy a2 p2 k2 hk2 hcomp.2),
        add_nonpos (add_nonpos (hterm_gx a0 p0 k0 hk0 hcomp.1.1) (hterm_gx a1 p1 k1 hk1 hcomp.1.2))
          (hterm_gx a2 p2 k2 hk2 hcomp.2)⟩

/-- Helper for X-factored 3-reaction 2D networks (`isFactX3 = true`). -/
private lemma three_distinct_2d_factX
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (a0 p0 a1 p1 a2 p2 : Fin 6) (k0 k1 k2 : ℝ)
    (hVx : ∀ w ∈ K, V w 0 =
      k0 * (dx2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dx2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dx2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1))
    (hfx : isFactX3 a0 p0 a1 p1 a2 p2 = true) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  have hfact_form : ∃ (a : ℕ) (q0 q1 q2 : ℝ),
      ∀ w ∈ K, V w 0 = w 1 ^ a * (q0 + q1 * w 0 + q2 * w 0 ^ 2) := by
    have hmon_split : ∀ (c : Fin 6) (x y : ℝ),
        evalMon2 c x y = y ^ (cy2 c).toNat * x ^ (cx2 c).toNat := fun c x y => by
      fin_cases c <;> (simp [evalMon2, cx2, cy2]; try ring)
    let ay : ℕ :=
      if dx2 a0 p0 ≠ 0 then (cy2 a0).toNat
      else if dx2 a1 p1 ≠ 0 then (cy2 a1).toNat
      else if dx2 a2 p2 ≠ 0 then (cy2 a2).toNat
      else 0
    have hsame : ∀ (a p : Fin 6), (a = a0 ∧ p = p0) ∨ (a = a1 ∧ p = p1) ∨ (a = a2 ∧ p = p2) →
        dx2 a p ≠ 0 → (cy2 a).toNat = ay := by
      simp only [isFactX3, pairFactX2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfx
      rintro a p (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hdx
      · simp [ay, hdx]
      · simp only [ay]; split_ifs with h0
        · rcases hfx.1.1 with (h | h) | h
          · exact absurd h h0
          · exact absurd h hdx
          · exact congrArg Int.toNat h.symm
        · rfl
      · simp only [ay]; split_ifs with h0 h1
        · rcases hfx.1.2 with (h | h) | h
          · exact absurd h h0
          · exact absurd h hdx
          · exact congrArg Int.toNat h.symm
        · rcases hfx.2 with (h | h) | h
          · exact absurd h h1
          · exact absurd h hdx
          · exact congrArg Int.toNat h.symm
        · rfl
    let coef (deg : ℕ) : ℝ :=
      (if (cx2 a0).toNat = deg then k0 * (dx2 a0 p0 : ℝ) else 0) +
      (if (cx2 a1).toNat = deg then k1 * (dx2 a1 p1 : ℝ) else 0) +
      (if (cx2 a2).toNat = deg then k2 * (dx2 a2 p2 : ℝ) else 0)
    refine ⟨ay, coef 0, coef 1, coef 2, fun w hw => ?_⟩
    rw [hVx w hw]
    have hterm : ∀ (a p : Fin 6) (k : ℝ),
        ((a = a0 ∧ p = p0) ∨ (a = a1 ∧ p = p1) ∨ (a = a2 ∧ p = p2)) →
        k * (dx2 a p : ℝ) * evalMon2 a (w 0) (w 1) =
        w 1 ^ ay * ((if (cx2 a).toNat = 0 then k * (dx2 a p : ℝ) else 0) +
          (if (cx2 a).toNat = 1 then k * (dx2 a p : ℝ) else 0) * w 0 +
          (if (cx2 a).toNat = 2 then k * (dx2 a p : ℝ) else 0) * w 0 ^ 2) := fun a p k hmem => by
      by_cases hdx : dx2 a p = 0
      · simp [hdx]
      · rw [hmon_split a (w 0) (w 1), hsame a p hmem hdx]
        fin_cases a <;> simp [cx2] <;> ring
    rw [hterm a0 p0 k0 (Or.inl ⟨rfl, rfl⟩), hterm a1 p1 k1 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hterm a2 p2 k2 (Or.inr (Or.inr ⟨rfl, rfl⟩))]
    simp only [coef]; ring
  obtain ⟨a, q0, q1, q2, hform⟩ := hfact_form
  by_cases hq : q0 ≠ 0 ∨ q1 ≠ 0 ∨ q2 ≠ 0
  · exact coverEntropy_le_zero_of_factored_1d hflow hlip hz a q0 q1 q2 hq hform
  · push Not at hq
    exact coverEntropy_le_zero_of_2d_linear_conserved hflow hlip hz 1 0 (Or.inl one_ne_zero) fun v hv s => by
      have hd : ∀ τ, HasDerivAt (fun r => Φ r v 0) 0 τ := fun τ => by
        have h := (hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0
        rw [hform _ (hflow.mem v hv τ), hq.1, hq.2.1, hq.2.2] at h
        simpa using h
      have hc := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) s 0
      simpa [hflow.zero v hv] using hc

/-- Helper for Y-factored 3-reaction 2D networks (`isFactY3 = true`). -/
private lemma three_distinct_2d_factY
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (a0 p0 a1 p1 a2 p2 : Fin 6) (k0 k1 k2 : ℝ)
    (hVy : ∀ w ∈ K, V w 1 =
      k0 * (dy2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dy2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dy2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1))
    (hfy : isFactY3 a0 p0 a1 p1 a2 p2 = true) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  have hfl_sw := isCompactInvFlow_swapXY hflow
  have hlp_sw := lipschitzOnWith_swapXY hlip
  have hz_sw : ∀ w ∈ swapXY '' K, w 2 = 0 := by rintro _ ⟨u, hu, rfl⟩; simp [swapXY, hz u hu]
  have hfact_form : ∃ (a : ℕ) (q0 q1 q2 : ℝ),
      ∀ w ∈ swapXY '' K, swapXY (V (swapXY w)) 0 = w 1 ^ a * (q0 + q1 * w 0 + q2 * w 0 ^ 2) := by
    have hmon_split : ∀ (c : Fin 6) (x y : ℝ),
        evalMon2 c x y = x ^ (cx2 c).toNat * y ^ (cy2 c).toNat := fun c x y => by
      fin_cases c <;> simp [evalMon2, cx2, cy2]
    let ax : ℕ :=
      if dy2 a0 p0 ≠ 0 then (cx2 a0).toNat
      else if dy2 a1 p1 ≠ 0 then (cx2 a1).toNat
      else if dy2 a2 p2 ≠ 0 then (cx2 a2).toNat
      else 0
    have hsame : ∀ (a p : Fin 6), (a = a0 ∧ p = p0) ∨ (a = a1 ∧ p = p1) ∨ (a = a2 ∧ p = p2) →
        dy2 a p ≠ 0 → (cx2 a).toNat = ax := by
      simp only [isFactY3, pairFactY2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfy
      rintro a p (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hdy
      · simp [ax, hdy]
      · simp only [ax]; split_ifs with h0
        · rcases hfy.1.1 with (h | h) | h
          · exact absurd h h0
          · exact absurd h hdy
          · exact congrArg Int.toNat h.symm
        · rfl
      · simp only [ax]; split_ifs with h0 h1
        · rcases hfy.1.2 with (h | h) | h
          · exact absurd h h0
          · exact absurd h hdy
          · exact congrArg Int.toNat h.symm
        · rcases hfy.2 with (h | h) | h
          · exact absurd h h1
          · exact absurd h hdy
          · exact congrArg Int.toNat h.symm
        · rfl
    let coef (deg : ℕ) : ℝ :=
      (if (cy2 a0).toNat = deg then k0 * (dy2 a0 p0 : ℝ) else 0) +
      (if (cy2 a1).toNat = deg then k1 * (dy2 a1 p1 : ℝ) else 0) +
      (if (cy2 a2).toNat = deg then k2 * (dy2 a2 p2 : ℝ) else 0)
    refine ⟨ax, coef 0, coef 1, coef 2, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change V (swapXY (swapXY u)) 1 = _
    rw [swapXY_invol, hVy u hu]
    have hterm : ∀ (a p : Fin 6) (k : ℝ),
        ((a = a0 ∧ p = p0) ∨ (a = a1 ∧ p = p1) ∨ (a = a2 ∧ p = p2)) →
        k * (dy2 a p : ℝ) * evalMon2 a (u 0) (u 1) =
        u 0 ^ ax * ((if (cy2 a).toNat = 0 then k * (dy2 a p : ℝ) else 0) +
          (if (cy2 a).toNat = 1 then k * (dy2 a p : ℝ) else 0) * u 1 +
          (if (cy2 a).toNat = 2 then k * (dy2 a p : ℝ) else 0) * u 1 ^ 2) := fun a p k hmem => by
      by_cases hdy : dy2 a p = 0
      · simp [hdy]
      · rw [hmon_split a (u 0) (u 1), hsame a p hmem hdy]
        fin_cases a <;> (simp [cy2]; try ring)
    rw [hterm a0 p0 k0 (Or.inl ⟨rfl, rfl⟩), hterm a1 p1 k1 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hterm a2 p2 k2 (Or.inr (Or.inr ⟨rfl, rfl⟩))]
    simp only [swapXY, ↓reduceIte, Fin.isValue, one_ne_zero, coef]; ring
  obtain ⟨a, q0, q1, q2, hform⟩ := hfact_form
  by_cases hq : q0 ≠ 0 ∨ q1 ≠ 0 ∨ q2 ≠ 0
  · have hent := coverEntropy_le_zero_of_factored_1d hfl_sw hlp_sw hz_sw a q0 q1 q2 hq hform
    exact coverEntropy_le_of_swapXY hent
  · push Not at hq
    have hent := coverEntropy_le_zero_of_2d_linear_conserved hfl_sw hlp_sw hz_sw 1 0 (Or.inl one_ne_zero) fun v hv s => by
      have hd : ∀ τ, HasDerivAt (fun r => swapXY (Φ r (swapXY v)) 0) 0 τ := fun τ => by
        have h := (hasDerivAt_pi.mp (hfl_sw.deriv v hv τ)) 0
        rw [hform _ (hfl_sw.mem v hv τ), hq.1, hq.2.1, hq.2.2] at h
        simpa using h
      have hc := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) s 0
      simpa [hfl_sw.zero v hv] using hc
    exact coverEntropy_le_of_swapXY hent

/-- Helper for the 101 remaining 3-reaction 2D networks via `three_rxn_exhaustive` → `knownODE`. -/
private lemma three_distinct_2d_knownODE
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (a0 p0 a1 p1 a2 p2 : Fin 6) (k0 k1 k2 : ℝ)
    (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hdist01 : a0 ≠ a1) (hdist02 : a0 ≠ a2) (hdist12 : a1 ≠ a2)
    (hne0 : a0 ≠ p0) (hne1 : a1 ≠ p1) (hne2 : a2 ≠ p2)
    (hker : hasPosKer3 a0 p0 a1 p1 a2 p2 = true)
    (hco_f : isCoop3 a0 p0 a1 p1 a2 p2 = false)
    (hcm_f : isComp3 a0 p0 a1 p1 a2 p2 = false)
    (hfx_f : isFactX3 a0 p0 a1 p1 a2 p2 = false)
    (hfy_f : isFactY3 a0 p0 a1 p1 a2 p2 = false)
    (hVx : ∀ w ∈ K, V w 0 =
      k0 * (dx2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dx2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dx2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1))
    (hVy : ∀ w ∈ K, V w 1 =
      k0 * (dy2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dy2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dy2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  obtain ⟨hdet, hmatch⟩ := three_rxn_exhaustive a0 p0 a1 p1 a2 p2
    hdist01 hdist02 hdist12 hne0 hne1 hne2 hker hco_f hcm_f hfx_f hfy_f
  obtain ⟨idx, s, hspos, hode⟩ := matchesKnownODE_spec hmatch
  have hker_pos : (kerVec3 a0 p0 a1 p1 a2 p2).1 > 0 ∧
      (kerVec3 a0 p0 a1 p1 a2 p2).2.1 > 0 ∧ (kerVec3 a0 p0 a1 p1 a2 p2).2.2 > 0 := by
    simp only [hasPosKer3, Bool.and_eq_true, decide_eq_true_eq] at hker
    exact ⟨hker.1.1, hker.1.2, hker.2⟩
  obtain ⟨xs, ys, lam, hxs, hys, hlam, hsc0, hsc1, hsc2⟩ :=
    exists_pos_scaling_of_affDet_ne_zero hdet hk0 hk1 hk2 hker_pos.1 hker_pos.2.1 hker_pos.2.2
  have hV_raw : ∀ w ∈ K,
      V w 0 = lam * evalPoly2 (rawODE3 a0 p0 a1 p1 a2 p2).1 (w 0 / xs) (w 1 / ys) ∧
      V w 1 = lam * evalPoly2 (rawODE3 a0 p0 a1 p1 a2 p2).2 (w 0 / xs) (w 1 / ys) := by
    intro w hw
    constructor
    · rw [hVx w hw, evalMon2_scale a0 hxs hys, evalMon2_scale a1 hxs hys, evalMon2_scale a2 hxs hys]
      have hraw : evalPoly2 (rawODE3 a0 p0 a1 p1 a2 p2).1 (w 0 / xs) (w 1 / ys) =
          ((kerVec3 a0 p0 a1 p1 a2 p2).1 : ℝ) * (dx2 a0 p0 : ℝ) * evalMon2 a0 (w 0 / xs) (w 1 / ys) +
          ((kerVec3 a0 p0 a1 p1 a2 p2).2.1 : ℝ) * (dx2 a1 p1 : ℝ) * evalMon2 a1 (w 0 / xs) (w 1 / ys) +
          ((kerVec3 a0 p0 a1 p1 a2 p2).2.2 : ℝ) * (dx2 a2 p2 : ℝ) * evalMon2 a2 (w 0 / xs) (w 1 / ys) := by
        dsimp only [rawODE3]
        rw [evalPoly2_addTerm2, evalPoly2_addTerm2, evalPoly2_addTerm2]
        simp only [evalPoly2]; push_cast; ring
      rw [hraw]
      calc k0 * (dx2 a0 p0 : ℝ) * (xs ^ (cx2 a0).toNat * ys ^ (cy2 a0).toNat * evalMon2 a0 (w 0 / xs) (w 1 / ys)) +
           k1 * (dx2 a1 p1 : ℝ) * (xs ^ (cx2 a1).toNat * ys ^ (cy2 a1).toNat * evalMon2 a1 (w 0 / xs) (w 1 / ys)) +
           k2 * (dx2 a2 p2 : ℝ) * (xs ^ (cx2 a2).toNat * ys ^ (cy2 a2).toNat * evalMon2 a2 (w 0 / xs) (w 1 / ys))
          = (k0 * xs ^ (cx2 a0).toNat * ys ^ (cy2 a0).toNat) * (dx2 a0 p0 : ℝ) * evalMon2 a0 (w 0 / xs) (w 1 / ys) +
            (k1 * xs ^ (cx2 a1).toNat * ys ^ (cy2 a1).toNat) * (dx2 a1 p1 : ℝ) * evalMon2 a1 (w 0 / xs) (w 1 / ys) +
            (k2 * xs ^ (cx2 a2).toNat * ys ^ (cy2 a2).toNat) * (dx2 a2 p2 : ℝ) * evalMon2 a2 (w 0 / xs) (w 1 / ys) := by ring
        _ = _ := by rw [hsc0, hsc1, hsc2]; ring
    · rw [hVy w hw, evalMon2_scale a0 hxs hys, evalMon2_scale a1 hxs hys, evalMon2_scale a2 hxs hys]
      have hraw : evalPoly2 (rawODE3 a0 p0 a1 p1 a2 p2).2 (w 0 / xs) (w 1 / ys) =
          ((kerVec3 a0 p0 a1 p1 a2 p2).1 : ℝ) * (dy2 a0 p0 : ℝ) * evalMon2 a0 (w 0 / xs) (w 1 / ys) +
          ((kerVec3 a0 p0 a1 p1 a2 p2).2.1 : ℝ) * (dy2 a1 p1 : ℝ) * evalMon2 a1 (w 0 / xs) (w 1 / ys) +
          ((kerVec3 a0 p0 a1 p1 a2 p2).2.2 : ℝ) * (dy2 a2 p2 : ℝ) * evalMon2 a2 (w 0 / xs) (w 1 / ys) := by
        dsimp only [rawODE3]
        rw [evalPoly2_addTerm2, evalPoly2_addTerm2, evalPoly2_addTerm2]
        simp only [evalPoly2]; push_cast; ring
      rw [hraw]
      calc k0 * (dy2 a0 p0 : ℝ) * (xs ^ (cx2 a0).toNat * ys ^ (cy2 a0).toNat * evalMon2 a0 (w 0 / xs) (w 1 / ys)) +
           k1 * (dy2 a1 p1 : ℝ) * (xs ^ (cx2 a1).toNat * ys ^ (cy2 a1).toNat * evalMon2 a1 (w 0 / xs) (w 1 / ys)) +
           k2 * (dy2 a2 p2 : ℝ) * (xs ^ (cx2 a2).toNat * ys ^ (cy2 a2).toNat * evalMon2 a2 (w 0 / xs) (w 1 / ys))
          = (k0 * xs ^ (cx2 a0).toNat * ys ^ (cy2 a0).toNat) * (dy2 a0 p0 : ℝ) * evalMon2 a0 (w 0 / xs) (w 1 / ys) +
            (k1 * xs ^ (cx2 a1).toNat * ys ^ (cy2 a1).toNat) * (dy2 a1 p1 : ℝ) * evalMon2 a1 (w 0 / xs) (w 1 / ys) +
            (k2 * xs ^ (cx2 a2).toNat * ys ^ (cy2 a2).toNat) * (dy2 a2 p2 : ℝ) * evalMon2 a2 (w 0 / xs) (w 1 / ys) := by ring
        _ = _ := by rw [hsc0, hsc1, hsc2]; ring
  have hsR : (0 : ℝ) < (s : ℝ) := Int.cast_pos.mpr hspos
  rcases hode with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine coverEntropy_le_zero_of_knownODE hflow hlip hz hxs hys (mul_pos hlam hsR) idx ?_ ?_
    · intro w hw; rw [(hV_raw w hw).1, h1, evalPoly2_scalePoly2]; ring
    · intro w hw; rw [(hV_raw w hw).2, h2, evalPoly2_scalePoly2]; ring
  · have hent := coverEntropy_le_zero_of_knownODE (isCompactInvFlow_swapXY hflow)
      (lipschitzOnWith_swapXY hlip) (by rintro _ ⟨u, hu, rfl⟩; simp [swapXY, hz u hu])
      hys hxs (mul_pos hlam hsR) idx
      (by
        rintro _ ⟨u, hu, rfl⟩
        change V (swapXY (swapXY u)) 1 = _
        rw [swapXY_invol, (hV_raw u hu).2, h2, evalPoly2_scalePoly2]
        simp only [swapODE2, evalPoly2_swapPoly2, swapXY, ↓reduceIte, Fin.isValue, one_ne_zero]; ring)
      (by
        rintro _ ⟨u, hu, rfl⟩
        change V (swapXY (swapXY u)) 0 = _
        rw [swapXY_invol, (hV_raw u hu).1, h1, evalPoly2_scalePoly2]
        simp only [swapODE2, evalPoly2_swapPoly2, swapXY, ↓reduceIte, Fin.isValue, one_ne_zero]; ring)
    exact coverEntropy_le_of_swapXY hent

/-- Helper for 3-reaction 2D networks with no strictly positive right kernel (2D Stiemke-Gordan). -/
private lemma three_distinct_2d_stiemke
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (a0 p0 a1 p1 a2 p2 : Fin 6) (k0 k1 k2 : ℝ)
    (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hne0 : a0 ≠ p0)
    (hker : hasPosKer3 a0 p0 a1 p1 a2 p2 ≠ true)
    (hVx : ∀ w ∈ K, V w 0 =
      k0 * (dx2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dx2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dx2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1))
    (hVy : ∀ w ∈ K, V w 1 =
      k0 * (dy2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dy2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dy2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  let c0 : Int := dx2 a1 p1 * dy2 a2 p2 - dy2 a1 p1 * dx2 a2 p2
  let c1 : Int := dx2 a2 p2 * dy2 a0 p0 - dy2 a2 p2 * dx2 a0 p0
  let c2 : Int := dx2 a0 p0 * dy2 a1 p1 - dy2 a0 p0 * dx2 a1 p1
  have hnot_all : ¬ (c0 > 0 ∧ c1 > 0 ∧ c2 > 0) ∧ ¬ (c0 < 0 ∧ c1 < 0 ∧ c2 < 0) := by
    have haux : ∀ x0 x1 x2 : Int,
        (let k := if decide (x0 > 0) && decide (x1 > 0) && decide (x2 > 0) then (x0, x1, x2)
          else if decide (x0 < 0) && decide (x1 < 0) && decide (x2 < 0) then (-x0, -x1, -x2)
          else (0, 0, 0)
         (decide (k.1 > 0) && decide (k.2.1 > 0) && decide (k.2.2 > 0)) ≠ true) →
        ¬ (x0 > 0 ∧ x1 > 0 ∧ x2 > 0) ∧ ¬ (x0 < 0 ∧ x1 < 0 ∧ x2 < 0) := by
      intro x0 x1 x2 hk
      constructor <;> intro ⟨h1, h2, h3⟩ <;> apply hk
      · have hpos : (decide (x0 > 0) && decide (x1 > 0) && decide (x2 > 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h1, h2⟩, h3⟩
        simp only [hpos, ↓reduceIte]
      · have hpos : (decide (x0 > 0) && decide (x1 > 0) && decide (x2 > 0)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have hneg : (decide (x0 < 0) && decide (x1 < 0) && decide (x2 < 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h1, h2⟩, h3⟩
        simp only [hpos, hneg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        omega
    exact haux c0 c1 c2 hker
  let terms : List (Fin 6 × ℝ × ℝ) :=
    [(a0, k0 * (dx2 a0 p0 : ℝ), k0 * (dy2 a0 p0 : ℝ)),
     (a1, k1 * (dx2 a1 p1 : ℝ), k1 * (dy2 a1 p1 : ℝ)),
     (a2, k2 * (dx2 a2 p2 : ℝ), k2 * (dy2 a2 p2 : ℝ))]
  have hVx_t : ∀ w ∈ K, V w 0 = (terms.map fun t => t.2.1 * evalMon2 t.1 (w 0) (w 1)).sum := fun w hw => by
    simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hVx w hw]; ring
  have hVy_t : ∀ w ∈ K, V w 1 = (terms.map fun t => t.2.2 * evalMon2 t.1 (w 0) (w 1)).sum := fun w hw => by
    simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hVy w hw]; ring
  by_cases hall0 : c0 = 0 ∧ c1 = 0 ∧ c2 = 0
  · have hne_d0 : (dx2 a0 p0 : ℝ) ≠ 0 ∨ (dy2 a0 p0 : ℝ) ≠ 0 := by
      have : dx2 a0 p0 ≠ 0 ∨ dy2 a0 p0 ≠ 0 := by
        by_contra h0; push Not at h0
        apply hne0
        fin_cases a0 <;> fin_cases p0 <;> simp [dx2, dy2, cx2, cy2] at h0 ⊢
      rcases this with h | h
      · exact Or.inl (Int.cast_ne_zero.mpr h)
      · exact Or.inr (Int.cast_ne_zero.mpr h)
    refine coverEntropy_le_zero_of_2d_linear_conserved hflow hlip hz (-(dy2 a0 p0 : ℝ)) (dx2 a0 p0 : ℝ)
      (hne_d0.elim Or.inr fun h => Or.inl (neg_ne_zero.mpr h)) fun v hv s => ?_
    have hd : ∀ τ, HasDerivAt (fun r => -(dy2 a0 p0 : ℝ) * Φ r v 0 + (dx2 a0 p0 : ℝ) * Φ r v 1) 0 τ := fun τ => by
      have h1 := ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 0).const_mul (-(dy2 a0 p0 : ℝ))
      have h2 := ((hasDerivAt_pi.mp (hflow.deriv v hv τ)) 1).const_mul (dx2 a0 p0 : ℝ)
      have h := h1.fun_add h2
      rw [hVx _ (hflow.mem v hv τ), hVy _ (hflow.mem v hv τ)] at h
      have hc1' : (dx2 a2 p2 : ℝ) * (dy2 a0 p0 : ℝ) - (dy2 a2 p2 : ℝ) * (dx2 a0 p0 : ℝ) = 0 := by
        exact_mod_cast hall0.2.1
      have hc2' : (dx2 a0 p0 : ℝ) * (dy2 a1 p1 : ℝ) - (dy2 a0 p0 : ℝ) * (dx2 a1 p1 : ℝ) = 0 := by
        exact_mod_cast hall0.2.2
      have hsum0 : -(dy2 a0 p0 : ℝ) * (k0 * (dx2 a0 p0 : ℝ) * evalMon2 a0 (Φ τ v 0) (Φ τ v 1) +
          k1 * (dx2 a1 p1 : ℝ) * evalMon2 a1 (Φ τ v 0) (Φ τ v 1) +
          k2 * (dx2 a2 p2 : ℝ) * evalMon2 a2 (Φ τ v 0) (Φ τ v 1)) +
          (dx2 a0 p0 : ℝ) * (k0 * (dy2 a0 p0 : ℝ) * evalMon2 a0 (Φ τ v 0) (Φ τ v 1) +
          k1 * (dy2 a1 p1 : ℝ) * evalMon2 a1 (Φ τ v 0) (Φ τ v 1) +
          k2 * (dy2 a2 p2 : ℝ) * evalMon2 a2 (Φ τ v 0) (Φ τ v 1)) = 0 := by
        linear_combination k1 * evalMon2 a1 (Φ τ v 0) (Φ τ v 1) * hc2' -
          k2 * evalMon2 a2 (Φ τ v 0) (Φ τ v 1) * hc1'
      rwa [hsum0] at h
    have hc := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) s 0
    simpa [hflow.zero v hv] using hc
  · have hlyap : ∃ wx wy : ℝ,
        (0 ≤ wx * (dx2 a0 p0 : ℝ) + wy * (dy2 a0 p0 : ℝ)) ∧
        (0 ≤ wx * (dx2 a1 p1 : ℝ) + wy * (dy2 a1 p1 : ℝ)) ∧
        (0 ≤ wx * (dx2 a2 p2 : ℝ) + wy * (dy2 a2 p2 : ℝ)) ∧
        (0 < wx * (dx2 a0 p0 : ℝ) + wy * (dy2 a0 p0 : ℝ) ∨
         0 < wx * (dx2 a1 p1 : ℝ) + wy * (dy2 a1 p1 : ℝ) ∨
         0 < wx * (dx2 a2 p2 : ℝ) + wy * (dy2 a2 p2 : ℝ)) := by
      have hc0R : (c0 : ℝ) = (dx2 a1 p1 : ℝ) * (dy2 a2 p2 : ℝ) - (dy2 a1 p1 : ℝ) * (dx2 a2 p2 : ℝ) := by
        simp only [c0]; push_cast; ring
      have hc1R : (c1 : ℝ) = (dx2 a2 p2 : ℝ) * (dy2 a0 p0 : ℝ) - (dy2 a2 p2 : ℝ) * (dx2 a0 p0 : ℝ) := by
        simp only [c1]; push_cast; ring
      have hc2R : (c2 : ℝ) = (dx2 a0 p0 : ℝ) * (dy2 a1 p1 : ℝ) - (dy2 a0 p0 : ℝ) * (dx2 a1 p1 : ℝ) := by
        simp only [c2]; push_cast; ring
      have hcases : (c2 ≥ 0 ∧ c1 ≤ 0 ∧ (c2 > 0 ∨ c1 < 0)) ∨
          (c2 ≤ 0 ∧ c1 ≥ 0 ∧ (c2 < 0 ∨ c1 > 0)) ∨
          (c0 ≥ 0 ∧ c2 ≤ 0 ∧ (c0 > 0 ∨ c2 < 0)) ∨
          (c0 ≤ 0 ∧ c2 ≥ 0 ∧ (c0 < 0 ∨ c2 > 0)) ∨
          (c1 ≥ 0 ∧ c0 ≤ 0 ∧ (c1 > 0 ∨ c0 < 0)) ∨
          (c1 ≤ 0 ∧ c0 ≥ 0 ∧ (c1 < 0 ∨ c0 > 0)) := by omega
      rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine ⟨-(dy2 a0 p0 : ℝ), (dx2 a0 p0 : ℝ), by linarith, by linarith [show (0 : ℝ) ≤ (c2 : ℝ) by exact_mod_cast h1],
          by linarith [show (c1 : ℝ) ≤ 0 by exact_mod_cast h2], ?_⟩
        rcases h3 with hp | hp
        · exact Or.inr (Or.inl (by linarith [show (0 : ℝ) < (c2 : ℝ) by exact_mod_cast hp]))
        · exact Or.inr (Or.inr (by linarith [show (c1 : ℝ) < 0 by exact_mod_cast hp]))
      · refine ⟨(dy2 a0 p0 : ℝ), -(dx2 a0 p0 : ℝ), by linarith, by linarith [show (c2 : ℝ) ≤ 0 by exact_mod_cast h1],
          by linarith [show (0 : ℝ) ≤ (c1 : ℝ) by exact_mod_cast h2], ?_⟩
        rcases h3 with hp | hp
        · exact Or.inr (Or.inl (by linarith [show (c2 : ℝ) < 0 by exact_mod_cast hp]))
        · exact Or.inr (Or.inr (by linarith [show (0 : ℝ) < (c1 : ℝ) by exact_mod_cast hp]))
      · refine ⟨-(dy2 a1 p1 : ℝ), (dx2 a1 p1 : ℝ), by linarith [show (c2 : ℝ) ≤ 0 by exact_mod_cast h2], by linarith,
          by linarith [show (0 : ℝ) ≤ (c0 : ℝ) by exact_mod_cast h1], ?_⟩
        rcases h3 with hp | hp
        · exact Or.inr (Or.inr (by linarith [show (0 : ℝ) < (c0 : ℝ) by exact_mod_cast hp]))
        · exact Or.inl (by linarith [show (c2 : ℝ) < 0 by exact_mod_cast hp])
      · refine ⟨(dy2 a1 p1 : ℝ), -(dx2 a1 p1 : ℝ), by linarith [show (0 : ℝ) ≤ (c2 : ℝ) by exact_mod_cast h2], by linarith,
          by linarith [show (c0 : ℝ) ≤ 0 by exact_mod_cast h1], ?_⟩
        rcases h3 with hp | hp
        · exact Or.inr (Or.inr (by linarith [show (c0 : ℝ) < 0 by exact_mod_cast hp]))
        · exact Or.inl (by linarith [show (0 : ℝ) < (c2 : ℝ) by exact_mod_cast hp])
      · refine ⟨-(dy2 a2 p2 : ℝ), (dx2 a2 p2 : ℝ), by linarith [show (0 : ℝ) ≤ (c1 : ℝ) by exact_mod_cast h1],
          by linarith [show (c0 : ℝ) ≤ 0 by exact_mod_cast h2], by linarith, ?_⟩
        rcases h3 with hp | hp
        · exact Or.inl (by linarith [show (0 : ℝ) < (c1 : ℝ) by exact_mod_cast hp])
        · exact Or.inr (Or.inl (by linarith [show (c0 : ℝ) < 0 by exact_mod_cast hp]))
      · refine ⟨(dy2 a2 p2 : ℝ), -(dx2 a2 p2 : ℝ), by linarith [show (c1 : ℝ) ≤ 0 by exact_mod_cast h1],
          by linarith [show (0 : ℝ) ≤ (c0 : ℝ) by exact_mod_cast h2], by linarith, ?_⟩
        rcases h3 with hp | hp
        · exact Or.inl (by linarith [show (c1 : ℝ) < 0 by exact_mod_cast hp])
        · exact Or.inr (Or.inl (by linarith [show (0 : ℝ) < (c0 : ℝ) by exact_mod_cast hp]))
    obtain ⟨wx, wy, h0, h1, h2, hpos⟩ := hlyap
    refine coverEntropy_le_zero_of_2d_terms_lyap hflow hlip hz terms hVx_t hVy_t wx wy ?_ ?_
    · intro t ht
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · have : wx * (k0 * (dx2 a0 p0 : ℝ)) + wy * (k0 * (dy2 a0 p0 : ℝ)) =
          k0 * (wx * (dx2 a0 p0 : ℝ) + wy * (dy2 a0 p0 : ℝ)) := by ring
        rw [this]; exact mul_nonneg hk0.le h0
      · have : wx * (k1 * (dx2 a1 p1 : ℝ)) + wy * (k1 * (dy2 a1 p1 : ℝ)) =
          k1 * (wx * (dx2 a1 p1 : ℝ) + wy * (dy2 a1 p1 : ℝ)) := by ring
        rw [this]; exact mul_nonneg hk1.le h1
      · have : wx * (k2 * (dx2 a2 p2 : ℝ)) + wy * (k2 * (dy2 a2 p2 : ℝ)) =
          k2 * (wx * (dx2 a2 p2 : ℝ) + wy * (dy2 a2 p2 : ℝ)) := by ring
        rw [this]; exact mul_nonneg hk2.le h2
    · rcases hpos with hp | hp | hp
      · exact ⟨(a0, k0 * (dx2 a0 p0 : ℝ), k0 * (dy2 a0 p0 : ℝ)), by simp [terms], by
          have : wx * (k0 * (dx2 a0 p0 : ℝ)) + wy * (k0 * (dy2 a0 p0 : ℝ)) =
            k0 * (wx * (dx2 a0 p0 : ℝ) + wy * (dy2 a0 p0 : ℝ)) := by ring
          rw [this]; exact mul_pos hk0 hp⟩
      · exact ⟨(a1, k1 * (dx2 a1 p1 : ℝ), k1 * (dy2 a1 p1 : ℝ)), by simp [terms], by
          have : wx * (k1 * (dx2 a1 p1 : ℝ)) + wy * (k1 * (dy2 a1 p1 : ℝ)) =
            k1 * (wx * (dx2 a1 p1 : ℝ) + wy * (dy2 a1 p1 : ℝ)) := by ring
          rw [this]; exact mul_pos hk1 hp⟩
      · exact ⟨(a2, k2 * (dx2 a2 p2 : ℝ), k2 * (dy2 a2 p2 : ℝ)), by simp [terms], by
          have : wx * (k2 * (dx2 a2 p2 : ℝ)) + wy * (k2 * (dy2 a2 p2 : ℝ)) =
            k2 * (wx * (dx2 a2 p2 : ℝ) + wy * (dy2 a2 p2 : ℝ)) := by ring
          rw [this]; exact mul_pos hk2 hp⟩

/-- Any 3 distinct-reactant nontrivial bimolecular 2D reactions on `K ⊆ {v 2 = 0}` have zero entropy! -/
private lemma coverEntropy_le_zero_of_three_distinct_2d
    {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Lip : NNReal}
    (hflow : IsCompactInvFlow V K Φ) (hlip : LipschitzOnWith Lip V K)
    (hz : ∀ v ∈ K, v 2 = 0)
    (a0 p0 a1 p1 a2 p2 : Fin 6) (k0 k1 k2 : ℝ)
    (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hdist01 : a0 ≠ a1) (hdist02 : a0 ≠ a2) (hdist12 : a1 ≠ a2)
    (hne0 : a0 ≠ p0) (hne1 : a1 ≠ p1) (hne2 : a2 ≠ p2)
    (hVx : ∀ w ∈ K, V w 0 =
      k0 * (dx2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dx2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dx2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1))
    (hVy : ∀ w ∈ K, V w 1 =
      k0 * (dy2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
      k1 * (dy2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
      k2 * (dy2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1)) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  by_cases hker : hasPosKer3 a0 p0 a1 p1 a2 p2 = true
  · by_cases hcoop : isCoop3 a0 p0 a1 p1 a2 p2 = true
    · exact three_distinct_2d_monotone hflow hlip hz a0 p0 a1 p1 a2 p2 k0 k1 k2 hk0 hk1 hk2 hVx hVy (Or.inl hcoop)
    · by_cases hcomp : isComp3 a0 p0 a1 p1 a2 p2 = true
      · exact three_distinct_2d_monotone hflow hlip hz a0 p0 a1 p1 a2 p2 k0 k1 k2 hk0 hk1 hk2 hVx hVy (Or.inr hcomp)
      · by_cases hfx : isFactX3 a0 p0 a1 p1 a2 p2 = true
        · exact three_distinct_2d_factX hflow hlip hz a0 p0 a1 p1 a2 p2 k0 k1 k2 hVx hfx
        · by_cases hfy : isFactY3 a0 p0 a1 p1 a2 p2 = true
          · exact three_distinct_2d_factY hflow hlip hz a0 p0 a1 p1 a2 p2 k0 k1 k2 hVy hfy
          · exact three_distinct_2d_knownODE hflow hlip hz a0 p0 a1 p1 a2 p2 k0 k1 k2 hk0 hk1 hk2
              hdist01 hdist02 hdist12 hne0 hne1 hne2 hker
              (Bool.eq_false_iff.mpr hcoop) (Bool.eq_false_iff.mpr hcomp)
              (Bool.eq_false_iff.mpr hfx) (Bool.eq_false_iff.mpr hfy) hVx hVy
  · exact three_distinct_2d_stiemke hflow hlip hz a0 p0 a1 p1 a2 p2 k0 k1 k2 hk0 hk1 hk2 hne0 hker hVx hVy

/-- Any bimolecular network `N` on `K ⊆ {v 2 = 0}` with at most 3 reactions having `reac 2 = 0`
has zero topological entropy! -/
private lemma coverEntropy_le_zero_of_z0_plane
    {N : List Reaction} {K : Set (Fin 3 → ℝ)}
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hflow : IsCompactInvFlow (field N) K Φ)
    (hr : ∀ r ∈ N, 0 < r.k ∧ ∑ j, r.reac j ≤ 2 ∧ ∑ j, r.prod j ≤ 2)
    (hz : ∀ v ∈ K, v 2 = 0)
    (hact_len : (N.filter fun r => decide (r.reac 2 = 0)).length ≤ 3) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  obtain ⟨Lip, hlip⟩ := field_lipschitzOn N hflow.compact
  let N0 : List Reaction := N.filter fun r => decide (r.reac 2 = 0)
  have hN0_sub : ∀ r ∈ N0, r ∈ N ∧ r.reac 2 = 0 := fun r h => by
    simpa [N0] using h
  -- On `{v 2 = 0}`, reactions with `r.reac 2 > 0` contribute 0 to `field N`!
  have hfield_N0 : ∀ w ∈ K, ∀ i : Fin 3,
      field N w i = (N0.map fun r => r.k * ((r.prod i : ℝ) - r.reac i) *
        evalMon2 (encodeComplex2 (r.reac 0) (r.reac 1)) (w 0) (w 1)).sum := by
    intro w hw i
    have haux : ∀ (l : List Reaction), (∀ r ∈ l, ∑ j, r.reac j ≤ 2) →
        (l.map fun r => r.k * ((r.prod i : ℝ) - r.reac i) * ∏ j : Fin 3, w j ^ r.reac j).sum =
        ((l.filter fun r => decide (r.reac 2 = 0)).map fun r =>
          r.k * ((r.prod i : ℝ) - r.reac i) *
            evalMon2 (encodeComplex2 (r.reac 0) (r.reac 1)) (w 0) (w 1)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons r tl ih =>
        have hr2 : r.reac 0 + r.reac 1 + r.reac 2 ≤ 2 := by
          simpa [Fin.sum_univ_three] using hl r (List.mem_cons_self ..)
        have htl := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases h0 : r.reac 2 = 0
        · simp only [h0, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [htl, evalMon2_encodeComplex2 (by omega), Fin.prod_univ_three, h0, pow_zero, mul_one]
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [htl, Fin.prod_univ_three, hz w hw, zero_pow h0, mul_zero, mul_zero, zero_add]
    exact haux N fun r h => (hr r h).2.1
  -- Check if any `r ∈ N0` has `r.prod 2 > 0`: since `z ≡ 0` on `K`, `field N w 2 = 0` forces `evalMon2 = 0`!
  by_cases hex_p2 : ∃ r ∈ N0, 0 < r.prod 2
  · obtain ⟨r0, hr0_mem, hr0_p2⟩ := hex_p2
    have hV2_zero : ∀ w ∈ K, field N w 2 = 0 := fun w hw => by
      have hd : HasDerivAt (fun τ => Φ τ w 2) (field N w 2) 0 := by
        simpa [hflow.zero w hw] using (hasDerivAt_pi.mp (hflow.deriv w hw 0)) 2
      have hconst : (fun τ => Φ τ w 2) = fun _ => 0 := funext fun τ => hz _ (hflow.mem w hw τ)
      rw [hconst] at hd
      exact hd.unique (hasDerivAt_const 0 0)
    refine coverEntropy_le_zero_of_mon2_vanish hflow hlip hz
      (encodeComplex2 (r0.reac 0) (r0.reac 1)) fun w hw => ?_
    have hsum0 := hV2_zero w hw
    rw [hfield_N0 w hw 2] at hsum0
    have hnn : ∀ x ∈ (N0.map fun r => r.k * ((r.prod 2 : ℝ) - r.reac 2) *
        evalMon2 (encodeComplex2 (r.reac 0) (r.reac 1)) (w 0) (w 1)), 0 ≤ x := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr_m, rfl⟩ := hx
      obtain ⟨hrN, hr20⟩ := hN0_sub r hr_m
      rw [hr20]; simp only [Nat.cast_zero, sub_zero]
      exact mul_nonneg (mul_nonneg (hr r hrN).1.le (Nat.cast_nonneg _))
        (evalMon2_nonneg _ (hflow.nonneg w hw 0) (hflow.nonneg w hw 1))
    have hterm0 := list_mem_eq_zero_of_sum_eq_zero hnn hsum0 _ (List.mem_map_of_mem hr0_mem)
    obtain ⟨hr0N, hr0_20⟩ := hN0_sub r0 hr0_mem
    rw [hr0_20] at hterm0; simp only [Nat.cast_zero, sub_zero] at hterm0
    have hcoef_pos : 0 < r0.k * (r0.prod 2 : ℝ) := mul_pos (hr r0 hr0N).1 (Nat.cast_pos.mpr hr0_p2)
    exact (mul_eq_zero.mp hterm0).resolve_left hcoef_pos.ne'
  -- Otherwise, every `r ∈ N0` has `r.reac 2 = 0` AND `r.prod 2 = 0` (purely 2D bimolecular network of length ≤ 3)!
  · push Not at hex_p2
    let toTerm (r : Reaction) : Fin 6 × ℝ × ℝ :=
      (encodeComplex2 (r.reac 0) (r.reac 1),
       r.k * ((r.prod 0 : ℝ) - r.reac 0),
       r.k * ((r.prod 1 : ℝ) - r.reac 1))
    have hVx_all : ∀ w ∈ K, field N w 0 = ((N0.map toTerm).map fun t => t.2.1 * evalMon2 t.1 (w 0) (w 1)).sum := by
      intro w hw; rw [hfield_N0 w hw 0, List.map_map]; rfl
    have hVy_all : ∀ w ∈ K, field N w 1 = ((N0.map toTerm).map fun t => t.2.2 * evalMon2 t.1 (w 0) (w 1)).sum := by
      intro w hw; rw [hfield_N0 w hw 1, List.map_map]; rfl
    by_cases hle2 : N0.length ≤ 2
    · exact coverEntropy_le_zero_of_2d_le2_terms hflow hlip hz (N0.map toTerm) (by simpa using hle2) hVx_all hVy_all
    · have hlen3 : N0.length = 3 := by dsimp only [N0] at hle2 ⊢; omega
      match hN0_eq : N0 with
      | [r0, r1, r2] =>
        have hr0N : r0 ∈ N := (hN0_sub r0 (by simp [hN0_eq])).1
        have hr1N : r1 ∈ N := (hN0_sub r1 (by simp [hN0_eq])).1
        have hr2N : r2 ∈ N := (hN0_sub r2 (by simp [hN0_eq])).1
        have hr0_2 : r0.reac 2 = 0 := (hN0_sub r0 (by simp [hN0_eq])).2
        have hr1_2 : r1.reac 2 = 0 := (hN0_sub r1 (by simp [hN0_eq])).2
        have hr2_2 : r2.reac 2 = 0 := (hN0_sub r2 (by simp [hN0_eq])).2
        have hp0_2 : r0.prod 2 = 0 := Nat.eq_zero_of_le_zero (hex_p2 r0 (by simp [hN0_eq]))
        have hp1_2 : r1.prod 2 = 0 := Nat.eq_zero_of_le_zero (hex_p2 r1 (by simp [hN0_eq]))
        have hp2_2 : r2.prod 2 = 0 := Nat.eq_zero_of_le_zero (hex_p2 r2 (by simp [hN0_eq]))
        have hrb0 : r0.reac 0 + r0.reac 1 ≤ 2 := by have := (hr r0 hr0N).2.1; simp [Fin.sum_univ_three] at this; omega
        have hrb1 : r1.reac 0 + r1.reac 1 ≤ 2 := by have := (hr r1 hr1N).2.1; simp [Fin.sum_univ_three] at this; omega
        have hrb2 : r2.reac 0 + r2.reac 1 ≤ 2 := by have := (hr r2 hr2N).2.1; simp [Fin.sum_univ_three] at this; omega
        have hpb0 : r0.prod 0 + r0.prod 1 ≤ 2 := by have := (hr r0 hr0N).2.2; simp [Fin.sum_univ_three] at this; omega
        have hpb1 : r1.prod 0 + r1.prod 1 ≤ 2 := by have := (hr r1 hr1N).2.2; simp [Fin.sum_univ_three] at this; omega
        have hpb2 : r2.prod 0 + r2.prod 1 ≤ 2 := by have := (hr r2 hr2N).2.2; simp [Fin.sum_univ_three] at this; omega
        let a0 := encodeComplex2 (r0.reac 0) (r0.reac 1)
        let p0 := encodeComplex2 (r0.prod 0) (r0.prod 1)
        let a1 := encodeComplex2 (r1.reac 0) (r1.reac 1)
        let p1 := encodeComplex2 (r1.prod 0) (r1.prod 1)
        let a2 := encodeComplex2 (r2.reac 0) (r2.reac 1)
        let p2 := encodeComplex2 (r2.prod 0) (r2.prod 1)
        have hdx0 : (dx2 a0 p0 : ℝ) = (r0.prod 0 : ℝ) - r0.reac 0 := by
          simp only [dx2, a0, p0, cx2_encodeComplex2 hrb0, cx2_encodeComplex2 hpb0]; push_cast; ring
        have hdy0 : (dy2 a0 p0 : ℝ) = (r0.prod 1 : ℝ) - r0.reac 1 := by
          simp only [dy2, a0, p0, cy2_encodeComplex2 hrb0, cy2_encodeComplex2 hpb0]; push_cast; ring
        have hdx1 : (dx2 a1 p1 : ℝ) = (r1.prod 0 : ℝ) - r1.reac 0 := by
          simp only [dx2, a1, p1, cx2_encodeComplex2 hrb1, cx2_encodeComplex2 hpb1]; push_cast; ring
        have hdy1 : (dy2 a1 p1 : ℝ) = (r1.prod 1 : ℝ) - r1.reac 1 := by
          simp only [dy2, a1, p1, cy2_encodeComplex2 hrb1, cy2_encodeComplex2 hpb1]; push_cast; ring
        have hdx2' : (dx2 a2 p2 : ℝ) = (r2.prod 0 : ℝ) - r2.reac 0 := by
          simp only [dx2, a2, p2, cx2_encodeComplex2 hrb2, cx2_encodeComplex2 hpb2]; push_cast; ring
        have hdy2' : (dy2 a2 p2 : ℝ) = (r2.prod 1 : ℝ) - r2.reac 1 := by
          simp only [dy2, a2, p2, cy2_encodeComplex2 hrb2, cy2_encodeComplex2 hpb2]; push_cast; ring
        have hVx3 : ∀ w ∈ K, field N w 0 =
            r0.k * (dx2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
            r1.k * (dx2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
            r2.k * (dx2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1) := fun w hw => by
          rw [hfield_N0 w hw 0, hN0_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [hdx0, hdx1, hdx2']; simp only [a0, a1, a2]; ring
        have hVy3 : ∀ w ∈ K, field N w 1 =
            r0.k * (dy2 a0 p0 : ℝ) * evalMon2 a0 (w 0) (w 1) +
            r1.k * (dy2 a1 p1 : ℝ) * evalMon2 a1 (w 0) (w 1) +
            r2.k * (dy2 a2 p2 : ℝ) * evalMon2 a2 (w 0) (w 1) := fun w hw => by
          rw [hfield_N0 w hw 1, hN0_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [hdy0, hdy1, hdy2']; simp only [a0, a1, a2]; ring
        -- Merge duplicate reactants OR drop trivial reactions (`a_i = p_i`) → `≤ 2` terms!
        by_cases h01 : a0 = a1
        · refine coverEntropy_le_zero_of_2d_le2_terms hflow hlip hz
            [(a0, r0.k * (dx2 a0 p0 : ℝ) + r1.k * (dx2 a1 p1 : ℝ), r0.k * (dy2 a0 p0 : ℝ) + r1.k * (dy2 a1 p1 : ℝ)),
             (a2, r2.k * (dx2 a2 p2 : ℝ), r2.k * (dy2 a2 p2 : ℝ))] (by simp)
            (fun w hw => by rw [hVx3 w hw, ← h01]; simp; ring)
            (fun w hw => by rw [hVy3 w hw, ← h01]; simp; ring)
        · by_cases h02 : a0 = a2
          · refine coverEntropy_le_zero_of_2d_le2_terms hflow hlip hz
              [(a0, r0.k * (dx2 a0 p0 : ℝ) + r2.k * (dx2 a2 p2 : ℝ), r0.k * (dy2 a0 p0 : ℝ) + r2.k * (dy2 a2 p2 : ℝ)),
               (a1, r1.k * (dx2 a1 p1 : ℝ), r1.k * (dy2 a1 p1 : ℝ))] (by simp)
              (fun w hw => by rw [hVx3 w hw, ← h02]; simp; ring)
              (fun w hw => by rw [hVy3 w hw, ← h02]; simp; ring)
          · by_cases h12 : a1 = a2
            · refine coverEntropy_le_zero_of_2d_le2_terms hflow hlip hz
                [(a0, r0.k * (dx2 a0 p0 : ℝ), r0.k * (dy2 a0 p0 : ℝ)),
                 (a1, r1.k * (dx2 a1 p1 : ℝ) + r2.k * (dx2 a2 p2 : ℝ), r1.k * (dy2 a1 p1 : ℝ) + r2.k * (dy2 a2 p2 : ℝ))] (by simp)
                (fun w hw => by rw [hVx3 w hw, ← h12]; simp; ring)
                (fun w hw => by rw [hVy3 w hw, ← h12]; simp; ring)
            · by_cases ht0 : a0 = p0
              · refine coverEntropy_le_zero_of_2d_le2_terms hflow hlip hz
                  [(a1, r1.k * (dx2 a1 p1 : ℝ), r1.k * (dy2 a1 p1 : ℝ)),
                   (a2, r2.k * (dx2 a2 p2 : ℝ), r2.k * (dy2 a2 p2 : ℝ))] (by simp)
                  (fun w hw => by rw [hVx3 w hw, ht0]; simp [dx2])
                  (fun w hw => by rw [hVy3 w hw, ht0]; simp [dy2])
              · by_cases ht1 : a1 = p1
                · refine coverEntropy_le_zero_of_2d_le2_terms hflow hlip hz
                    [(a0, r0.k * (dx2 a0 p0 : ℝ), r0.k * (dy2 a0 p0 : ℝ)),
                     (a2, r2.k * (dx2 a2 p2 : ℝ), r2.k * (dy2 a2 p2 : ℝ))] (by simp)
                    (fun w hw => by rw [hVx3 w hw, ht1]; simp [dx2])
                    (fun w hw => by rw [hVy3 w hw, ht1]; simp [dy2])
                · by_cases ht2 : a2 = p2
                  · refine coverEntropy_le_zero_of_2d_le2_terms hflow hlip hz
                      [(a0, r0.k * (dx2 a0 p0 : ℝ), r0.k * (dy2 a0 p0 : ℝ)),
                       (a1, r1.k * (dx2 a1 p1 : ℝ), r1.k * (dy2 a1 p1 : ℝ))] (by simp)
                      (fun w hw => by rw [hVx3 w hw, ht2]; simp [dx2])
                      (fun w hw => by rw [hVy3 w hw, ht2]; simp [dy2])
                  · exact coverEntropy_le_zero_of_three_distinct_2d hflow hlip hz
                      a0 p0 a1 p1 a2 p2 r0.k r1.k r2.k (hr r0 hr0N).1 (hr r1 hr1N).1 (hr r2 hr2N).1
                      h01 h02 h12 ht0 ht1 ht2 hVx3 hVy3
      | [] => simp [hN0_eq] at hlen3
      | [_] => simp [hN0_eq] at hlen3
      | [_, _] => simp [hN0_eq] at hlen3
      | _ :: _ :: _ :: _ :: _ => simp [hN0_eq] at hlen3

/-- Coordinate permutation on `Fin 3` reducing any coordinate boundary plane `K ⊆ {v j0 = 0}`
with an inactive reaction `r* ∈ N` (`0 < r*.reac j0`) to `coverEntropy_le_zero_of_z0_plane`. -/
private def permVec (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => w (σ i)

private def permRxn (σ : Equiv.Perm (Fin 3)) (r : Reaction) : Reaction :=
  ⟨fun i => r.reac (σ i), fun i => r.prod (σ i), r.k⟩

private lemma permVec_isometry (σ : Equiv.Perm (Fin 3)) : Isometry (permVec σ) := by
  rw [isometry_iff_dist_eq]
  intro u w
  simp only [dist_eq_norm, Pi.norm_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ => ?_
    exact Finset.le_sup (f := fun j : Fin 3 => ‖(u - w) j‖₊) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    have h := Finset.le_sup (f := fun i : Fin 3 => ‖(permVec σ u - permVec σ w) i‖₊)
      (Finset.mem_univ (σ.symm j))
    simpa [permVec] using h

private lemma field_permRxn (σ : Equiv.Perm (Fin 3)) (N : List Reaction) (w : Fin 3 → ℝ) :
    field (N.map (permRxn σ)) (permVec σ w) = permVec σ (field N w) := by
  ext i
  simp only [field, permVec, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, permRxn]
  congr 1
  exact Equiv.prod_comp σ fun j => w j ^ r.reac j

private lemma coverEntropy_le_zero_of_coord_zero
    {N : List Reaction} (hlen : N.length ≤ 4)
    (hr : ∀ r ∈ N, 0 < r.k ∧ ∑ j, r.reac j ≤ 2 ∧ ∑ j, r.prod j ≤ 2)
    {K : Set (Fin 3 → ℝ)} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hflow : IsCompactInvFlow (field N) K Φ)
    (j0 : Fin 3) (hplane : ∀ v ∈ K, v j0 = 0)
    (hdrop : ∃ r ∈ N, 0 < r.reac j0) :
    Dynamics.coverEntropy (Φ 1) K ≤ 0 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j0 2
  have hσ_inv : ∀ w, permVec σ (permVec σ w) = w := fun w => by
    ext i; simp [permVec, σ]
  let N' : List Reaction := N.map (permRxn σ)
  let K' : Set (Fin 3 → ℝ) := permVec σ '' K
  let Φ' : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t w => permVec σ (Φ t (permVec σ w))
  have hfl' : IsCompactInvFlow (field N') K' Φ' := {
    compact := hflow.compact.image (permVec_isometry σ).continuous
    nonneg := fun w hw i => by obtain ⟨u, hu, rfl⟩ := hw; exact hflow.nonneg u hu (σ i)
    zero := fun w hw => by obtain ⟨u, hu, rfl⟩ := hw; simp [Φ', hσ_inv, hflow.zero u hu]
    mem := fun w hw t => by obtain ⟨u, hu, rfl⟩ := hw; exact ⟨Φ t u, hflow.mem u hu t, by simp [Φ', hσ_inv]⟩
    deriv := fun w hw t => by
      obtain ⟨u, hu, rfl⟩ := hw
      rw [hasDerivAt_pi]
      intro i
      have hd := (hasDerivAt_pi.mp (hflow.deriv u hu t)) (σ i)
      have hVeq : field N' (permVec σ (Φ t u)) i = field N (Φ t u) (σ i) := by
        simp only [N']
        exact congrFun (field_permRxn σ N (Φ t u)) i
      simpa [Φ', hσ_inv, permVec, hVeq] using hd
  }
  have hr' : ∀ r ∈ N', 0 < r.k ∧ ∑ j, r.reac j ≤ 2 ∧ ∑ j, r.prod j ≤ 2 := by
    intro r hr'
    rw [List.mem_map] at hr'
    obtain ⟨r0, hr0, rfl⟩ := hr'
    refine ⟨(hr r0 hr0).1, ?_, ?_⟩
    · simpa [permRxn, Equiv.sum_comp σ r0.reac] using (hr r0 hr0).2.1
    · simpa [permRxn, Equiv.sum_comp σ r0.prod] using (hr r0 hr0).2.2
  have hz' : ∀ w ∈ K', w 2 = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    simp [permVec, σ, hplane u hu]
  have hact_len : (N'.filter fun r => decide (r.reac 2 = 0)).length ≤ 3 := by
    obtain ⟨r0, hr0, hr0_pos⟩ := hdrop
    have hr0' : permRxn σ r0 ∈ N' := List.mem_map_of_mem hr0
    have hnot : decide ((permRxn σ r0).reac 2 = 0) = false := by
      simp [permRxn, σ]; omega
    have hlt_aux : ∀ (l : List Reaction),
        (∃ x ∈ l, decide (x.reac 2 = 0) = false) →
        (l.filter fun r => decide (r.reac 2 = 0)).length < l.length := by
      intro l
      induction l with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons a tl ih =>
        rintro ⟨x, hx, hxf⟩
        simp only [List.filter_cons, List.length_cons]
        rcases List.mem_cons.mp hx with rfl | hxtl
        · simp only [hxf, Bool.false_eq_true, ↓reduceIte]
          have hle := List.length_filter_le (fun r : Reaction => decide (r.reac 2 = 0)) tl
          omega
        · have htl := ih ⟨x, hxtl, hxf⟩
          by_cases ha : decide (a.reac 2 = 0) = true
          · simp only [ha, ↓reduceIte, List.length_cons]; omega
          · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte]; omega
    have hlt : (N'.filter fun r => decide (r.reac 2 = 0)).length < N'.length :=
      hlt_aux N' ⟨permRxn σ r0, hr0', hnot⟩
    have hN'_len : N'.length ≤ 4 := by simpa [N'] using hlen
    omega
  have hent' : Dynamics.coverEntropy (Φ' 1) K' ≤ 0 :=
    coverEntropy_le_zero_of_z0_plane hfl' hr' hz' hact_len
  have hsem : Function.Semiconj (permVec σ) (Φ' 1) (Φ 1) := fun w => by simp [Φ', hσ_inv]
  have himg : permVec σ '' K' = K := by
    ext w; simp only [K', Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hσ_inv],
      fun hw => ⟨permVec σ w, ⟨w, hw, rfl⟩, hσ_inv w⟩⟩
  have hle := Dynamics.coverEntropy_image_le_of_uniformContinuous hsem (permVec_isometry σ).uniformContinuous K'
  rw [himg] at hle
  exact hle.trans hent'

end OMA.P_chem_chaos_four_reactions_two_molecules_R1_H2

open OMA.S_chem_chaos_four_reactions_two_molecules in
open OMA.P_chem_chaos_four_reactions_two_molecules_R1_H2 in
theorem OMA.solution :
    OMA.R_chem_chaos_four_reactions_two_molecules_R1.H2 := by
  intro N hlen hr ⟨w, hw_nn, ⟨rstar, hrstar_mem, hrstar_pos⟩⟩ ⟨K, Φ, hKcomp, hKnn, hΦ, hent_pos⟩
  have hflow : IsCompactInvFlow (field N) K Φ := {
    compact := hKcomp
    nonneg := hKnn
    zero := fun v hv => (hΦ v hv).1
    mem := fun v hv t => ((hΦ v hv).2 t).1
    deriv := fun v hv t => ((hΦ v hv).2 t).2
  }
  obtain ⟨Lip, hlip⟩ := field_lipschitzOn N hKcomp
  -- Step 1: Apply the linear Lyapunov function `L(v) = ∑ i, w i * v i`!
  let L : (Fin 3 → ℝ) → ℝ := fun v => ∑ i : Fin 3, w i * v i
  have hL_cont : ContinuousOn L K :=
    (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i : Continuous fun v : Fin 3 → ℝ => v i).const_mul (w i)).continuousOn
  have hL_deriv : ∀ v ∈ K, ∀ t : ℝ, HasDerivAt (fun τ => L (Φ τ v))
      ((N.map fun r => r.k * (∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i)) *
        ∏ j : Fin 3, Φ t v j ^ r.reac j).sum) t := by
    intro v hv t
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      ((hasDerivAt_pi.mp (hflow.deriv v hv t)) i).const_mul (w i)
    have hcalc : ∀ (l : List Reaction),
        (∑ i : Fin 3, w i * field l (Φ t v) i) =
        (l.map fun r => r.k * (∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i)) *
          ∏ j : Fin 3, Φ t v j ^ r.reac j).sum := by
      intro l
      simp only [field]
      induction l with
      | nil => simp
      | cons r tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
        rw [ih]
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    rwa [hcalc N] at hsum
  have hL_mono : ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → L v ≤ L (Φ t v) := by
    intro v hv t ht
    have hmon := monotone_of_deriv_nonneg (fun τ => (hL_deriv v hv τ).differentiableAt) fun τ => by
      rw [(hL_deriv v hv τ).deriv]
      refine List.sum_nonneg fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hrN, rfl⟩ := hx
      exact mul_nonneg (mul_nonneg (hr r hrN).1.le (hw_nn r hrN))
        (Finset.prod_nonneg fun j _ => pow_nonneg (hflow.nonneg _ (hflow.mem v hv τ) j) _)
    have hle := hmon ht
    dsimp only at hle
    rwa [hflow.zero v hv] at hle
  obtain ⟨hK0_flow, hK0_ent⟩ := coverEntropy_le_of_lyapunov hflow hlip hL_cont hL_mono
  -- On `K0`, the strictly positive reaction `rstar` must have rate `0` everywhere!
  let K0 : Set (Fin 3 → ℝ) := {v | v ∈ K ∧ ∀ t : ℝ, L (Φ t v) = L v}
  have hrstar_zero : ∀ v ∈ K0, ∏ j : Fin 3, v j ^ rstar.reac j = 0 := by
    intro v hv
    have hd0 : deriv (fun τ => L (Φ τ v)) 0 = 0 := by
      have hc : (fun τ => L (Φ τ v)) = fun _ => L v := funext hv.2
      rw [hc]; simp
    rw [(hL_deriv v hv.1 0).deriv, hflow.zero v hv.1] at hd0
    have hnn : ∀ x ∈ (N.map fun r => r.k * (∑ i : Fin 3, w i * ((r.prod i : ℝ) - r.reac i)) *
        ∏ j : Fin 3, v j ^ r.reac j), 0 ≤ x := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hrN, rfl⟩ := hx
      exact mul_nonneg (mul_nonneg (hr r hrN).1.le (hw_nn r hrN))
        (Finset.prod_nonneg fun j _ => pow_nonneg (hflow.nonneg v hv.1 j) _)
    have hterm0 := list_mem_eq_zero_of_sum_eq_zero hnn hd0 _ (List.mem_map_of_mem hrstar_mem)
    exact (mul_eq_zero.mp hterm0).resolve_left (mul_pos (hr rstar hrstar_mem).1 hrstar_pos).ne'
  -- Step 2: Case-split on the support of `rstar.reac` (at most 2 species since `∑ j, rstar.reac j ≤ 2`)!
  have hK0_le : Dynamics.coverEntropy (Φ 1) K0 ≤ 0 := by
    have hsum_le : rstar.reac 0 + rstar.reac 1 + rstar.reac 2 ≤ 2 := by
      simpa [Fin.sum_univ_three] using (hr rstar hrstar_mem).2.1
    by_cases h0 : rstar.reac 0 = 0 ∧ rstar.reac 1 = 0 ∧ rstar.reac 2 = 0
    · have hemp : K0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv => by
        have := hrstar_zero v hv
        simp [Fin.prod_univ_three, h0.1, h0.2.1, h0.2.2] at this
      simp [hemp]
    · by_cases hone : ∃ j0 : Fin 3, ∀ j : Fin 3, j ≠ j0 → rstar.reac j = 0
      · obtain ⟨j0, hj0⟩ := hone
        have hj0_pos : 0 < rstar.reac j0 := by
          by_contra hle; push Not at hle
          have h0j : rstar.reac j0 = 0 := Nat.eq_zero_of_le_zero hle
          apply h0
          refine ⟨?_, ?_, ?_⟩
          · by_cases h : (0 : Fin 3) = j0
            · rwa [h]
            · exact hj0 0 h
          · by_cases h : (1 : Fin 3) = j0
            · rwa [h]
            · exact hj0 1 h
          · by_cases h : (2 : Fin 3) = j0
            · rwa [h]
            · exact hj0 2 h
        refine coverEntropy_le_zero_of_coord_zero hlen hr hK0_flow j0 ?_ ⟨rstar, hrstar_mem, hj0_pos⟩
        intro v hv
        have hp := hrstar_zero v hv
        have hprod_eq : (∏ j : Fin 3, v j ^ rstar.reac j) = v j0 ^ rstar.reac j0 := by
          rw [Finset.prod_eq_single j0]
          · intro j _ hne; simp [hj0 j hne]
          · intro h; exact absurd (Finset.mem_univ j0) h
        rw [hprod_eq] at hp
        exact eq_zero_of_pow_eq_zero hp
      · -- Exactly two distinct species `j0 ≠ j1` have `rstar.reac j0 = 1` and `rstar.reac j1 = 1`!
        have htwo : ∃ j0 j1 : Fin 3, j0 ≠ j1 ∧ 0 < rstar.reac j0 ∧ 0 < rstar.reac j1 ∧
            ∀ v ∈ K0, v j0 * v j1 = 0 := by
          have hex2 : ∃ j0 j1 : Fin 3, j0 ≠ j1 ∧ 0 < rstar.reac j0 ∧ 0 < rstar.reac j1 := by
            by_contra hnone; push Not at hnone
            by_cases ha : 0 < rstar.reac 0
            · exact hone ⟨0, fun j hj => Nat.eq_zero_of_le_zero (hnone 0 j hj.symm ha)⟩
            · by_cases hb : 0 < rstar.reac 1
              · exact hone ⟨1, fun j hj => Nat.eq_zero_of_le_zero (hnone 1 j hj.symm hb)⟩
              · by_cases hc : 0 < rstar.reac 2
                · exact hone ⟨2, fun j hj => Nat.eq_zero_of_le_zero (hnone 2 j hj.symm hc)⟩
                · exact h0 ⟨by omega, by omega, by omega⟩
          obtain ⟨j0, j1, hne, hp0, hp1⟩ := hex2
          refine ⟨j0, j1, hne, hp0, hp1, fun v hv => ?_⟩
          have hp := hrstar_zero v hv
          rw [Fin.prod_univ_three] at hp
          have hprod_of : ∀ (a b c : ℕ) (x y z : ℝ), a + b + c ≤ 2 → 0 < a → 0 < b →
              x ^ a * y ^ b * z ^ c = 0 → x * y = 0 := fun a b c x y z hs ha hb hp0 => by
            have ha1 : a = 1 := by omega
            have hb1 : b = 1 := by omega
            have hc0 : c = 0 := by omega
            subst ha1; subst hb1; subst hc0
            simpa using hp0
          fin_cases j0 <;> fin_cases j1
          · exact absurd rfl hne
          · exact hprod_of (rstar.reac 0) (rstar.reac 1) (rstar.reac 2) (v 0) (v 1) (v 2) hsum_le hp0 hp1 hp
          · exact hprod_of (rstar.reac 0) (rstar.reac 2) (rstar.reac 1) (v 0) (v 2) (v 1) (by omega) hp0 hp1 (by linear_combination hp)
          · rw [mul_comm]; exact hprod_of (rstar.reac 0) (rstar.reac 1) (rstar.reac 2) (v 0) (v 1) (v 2) hsum_le hp1 hp0 hp
          · exact absurd rfl hne
          · exact hprod_of (rstar.reac 1) (rstar.reac 2) (rstar.reac 0) (v 1) (v 2) (v 0) (by omega) hp0 hp1 (by linear_combination hp)
          · rw [mul_comm]; exact hprod_of (rstar.reac 0) (rstar.reac 2) (rstar.reac 1) (v 0) (v 2) (v 1) (by omega) hp1 hp0 (by linear_combination hp)
          · rw [mul_comm]; exact hprod_of (rstar.reac 1) (rstar.reac 2) (rstar.reac 0) (v 1) (v 2) (v 0) (by omega) hp1 hp0 (by linear_combination hp)
          · exact absurd rfl hne
        obtain ⟨j0, j1, hne, hp0, hp1, hprod⟩ := htwo
        -- By `bimolecular_vanish_split`, `K0 = A ∪ B` where `A ⊆ {v j0 = 0}` and `B ⊆ {v j1 = 0}`!
        let A : Set (Fin 3 → ℝ) := {v | v ∈ K0 ∧ ∀ t : ℝ, Φ t v j0 = 0}
        let B : Set (Fin 3 → ℝ) := {v | v ∈ K0 ∧ ∀ t : ℝ, Φ t v j1 = 0}
        have hΦ_cont : ∀ t : ℝ, ContinuousOn (Φ t) K0 := fun t =>
          (LipschitzOnWith.continuousOn (K := Real.toNNReal (Real.exp ((Lip : ℝ) * |t|)))
            (lipschitzOnWith_iff_dist_le_mul.mpr fun u hu w hw => by
              rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
              exact (dist_flow_le hflow hlip hu.1 hw.1 t).trans_eq (mul_comm _ _)))
        have hA_closed : IsClosed A := by
          have heq : A = K0 ∩ ⋂ t : ℝ, {v ∈ K0 | Φ t v j0 = 0} := by
            ext v; simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun t => ⟨h1, h2 t⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun t => (h2 t).2⟩⟩
          rw [heq]
          refine hK0_flow.compact.isClosed.inter (isClosed_iInter fun t => ?_)
          exact ((continuous_apply j0).comp_continuousOn (hΦ_cont t)).preimage_isClosed_of_isClosed
            hK0_flow.compact.isClosed isClosed_singleton
        have hB_closed : IsClosed B := by
          have heq : B = K0 ∩ ⋂ t : ℝ, {v ∈ K0 | Φ t v j1 = 0} := by
            ext v; simp only [B, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun t => ⟨h1, h2 t⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun t => (h2 t).2⟩⟩
          rw [heq]
          refine hK0_flow.compact.isClosed.inter (isClosed_iInter fun t => ?_)
          exact ((continuous_apply j1).comp_continuousOn (hΦ_cont t)).preimage_isClosed_of_isClosed
            hK0_flow.compact.isClosed isClosed_singleton
        have hA_flow : IsCompactInvFlow (field N) A Φ := {
          compact := hK0_flow.compact.of_isClosed_subset hA_closed (fun _ hv => hv.1)
          nonneg := fun v hv => hflow.nonneg v hv.1.1
          zero := fun v hv => hflow.zero v hv.1.1
          mem := fun v hv t => ⟨hK0_flow.mem v hv.1 t, fun s => by
            rw [← flow_add hflow hlip hv.1.1 s t]; exact hv.2 (s + t)⟩
          deriv := fun v hv => hflow.deriv v hv.1.1
        }
        have hB_flow : IsCompactInvFlow (field N) B Φ := {
          compact := hK0_flow.compact.of_isClosed_subset hB_closed (fun _ hv => hv.1)
          nonneg := fun v hv => hflow.nonneg v hv.1.1
          zero := fun v hv => hflow.zero v hv.1.1
          mem := fun v hv t => ⟨hK0_flow.mem v hv.1 t, fun s => by
            rw [← flow_add hflow hlip hv.1.1 s t]; exact hv.2 (s + t)⟩
          deriv := fun v hv => hflow.deriv v hv.1.1
        }
        have hK0_eq : K0 = A ∪ B := by
          ext v; constructor
          · intro hv
            rcases bimolecular_vanish_split (fun r hrN => (hr r hrN).1) hK0_flow hne hv
              (fun t => hprod _ (hK0_flow.mem v hv t)) with h0v | h1v
            · exact Or.inl ⟨hv, h0v⟩
            · exact Or.inr ⟨hv, h1v⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        rw [hK0_eq, Dynamics.coverEntropy_union]
        refine max_le ?_ ?_
        · exact coverEntropy_le_zero_of_coord_zero hlen hr hA_flow j0
            (fun v hv => by have := hv.2 0; rwa [hflow.zero v hv.1.1] at this) ⟨rstar, hrstar_mem, hp0⟩
        · exact coverEntropy_le_zero_of_coord_zero hlen hr hB_flow j1
            (fun v hv => by have := hv.2 0; rwa [hflow.zero v hv.1.1] at this) ⟨rstar, hrstar_mem, hp1⟩
  have hle : Dynamics.coverEntropy (Φ 1) K ≤ 0 := hK0_ent.trans hK0_le
  exact not_lt_of_ge hle hent_pos

