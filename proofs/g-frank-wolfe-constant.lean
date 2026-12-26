import OMAStatements.S_g_frank_wolfe_constant

open OMA.S_g_frank_wolfe_constant Finset
open scoped RealInnerProductSpace

namespace FWQuad

/- Upper bound: average the atoms and query the gradient at the average. -/

noncomputable def avg {d : ℕ} (h : History d) : Space d := ((h.length : ℝ))⁻¹ • (h.map Prod.snd).sum

noncomputable def fw (d : ℕ) : Method d where
  point := avg
  direction := fun _ g => g
  output := avg

theorem upper {d : ℕ} (C : Set (Space d)) (L D : ℝ) (f : Space d → ℝ) (grad lmo : Space d → Space d)
    (hconv : Convex ℝ C) (hcomp : IsCompact C) (hdiam : Metric.diam C ≤ D) (hL : 0 ≤ L)
    (hq : Quadratic C L f grad) (hl : IsLMO C lmo) (N : ℕ) (hN : 1 ≤ N) :
    (fw d).run grad lmo N ∈ C ∧ ∀ y ∈ C, f ((fw d).run grad lmo N) - f y ≤ (1 + 1 / (N:ℝ)) / 4 * (L * D ^ 2 / N) := by
  obtain ⟨a, g, z, A, hz, horth, hsym, hpos, hub, hf, hg⟩ := hq.form
  set K := L * D ^ 2 with hK
  have dist_le : ∀ x ∈ C, ∀ y ∈ C, ⟪A (x - y), x - y⟫ ≤ K := by
    intro x hx y hy
    refine le_trans (hub _) (mul_le_mul_of_nonneg_left ?_ hL)
    have : ‖x - y‖ ≤ D := by
      rw [← dist_eq_norm]
      exact le_trans (Metric.dist_le_diam_of_mem hcomp.isBounded hx hy) hdiam
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  set v : ℕ → Space d := fun k =>
    lmo ((fw d).direction ((fw d).history grad lmo k) (grad ((fw d).point ((fw d).history grad lmo k)))) with hv
  have hist : ∀ k, (fw d).history grad lmo (k+1) =
      (fw d).history grad lmo k ++ [(grad ((fw d).point ((fw d).history grad lmo k)), v k)] := fun k => rfl
  have atoms : ∀ k : ℕ, ((fw d).history grad lmo k).length = k ∧
      (((fw d).history grad lmo k).map Prod.snd).sum = ∑ s ∈ range k, v s := by
    intro k
    induction k with
    | zero => simp [Method.history]
    | succ k ih =>
      rw [hist]
      constructor
      · rw [List.length_append, ih.1]
        rfl
      · rw [List.map_append, List.sum_append, ih.2, sum_range_succ]
        simp
  have vmem : ∀ k, v k ∈ C := fun k => (hl _).1
  set w : ℕ → Space d := fun k => v k - z with hw
  set W : ℕ → Space d := fun k => ∑ s ∈ range k, w s with hW
  have pt : ∀ k : ℕ, 0 < k → (fw d).point ((fw d).history grad lmo k) - z = (k:ℝ)⁻¹ • W k := by
    intro k hk
    have hk' : (k:ℝ) ≠ 0 := by positivity
    have e : W k = (∑ s ∈ range k, v s) - (k:ℝ) • z := by
      simp only [hW, hw, sum_sub_distrib, sum_const, card_range]
      rw [Nat.cast_smul_eq_nsmul]
    show avg _ - z = _
    unfold avg
    rw [(atoms k).1, (atoms k).2, e, smul_sub, smul_smul, inv_mul_cancel₀ hk', one_smul]
  have neg : ∀ k : ℕ, 0 < k → ⟪A (W k), w k⟫ ≤ 0 := by
    intro k hk
    have h := (hl (grad ((fw d).point ((fw d).history grad lmo k)))).2 z hz
    have e : lmo (grad ((fw d).point ((fw d).history grad lmo k))) = v k := rfl
    rw [e, hg, pt k hk] at h
    have h' : ⟪g + A ((k:ℝ)⁻¹ • W k), w k⟫ ≤ 0 := by
      simp only [hw]
      rw [inner_sub_right]
      linarith
    rw [inner_add_left, map_smul, real_inner_smul_left] at h'
    have o : ⟪g, w k⟫ = 0 := horth _ (vmem k)
    rw [o, zero_add] at h'
    have hk' : (0:ℝ) < (k:ℝ)⁻¹ := by
      have : (0:ℝ) < k := by exact_mod_cast hk
      positivity
    by_contra hc
    exact absurd h' (not_le.2 (mul_pos hk' (not_le.1 hc)))
  set q : ℕ → ℝ := fun k => ⟪A (w k), w k⟫ with hqd
  set S : ℕ → ℝ := fun k => ∑ s ∈ range k, q s with hS
  have expand : ∀ x y : Space d, ⟪A (x - y), x - y⟫ = ⟪A x, x⟫ + ⟪A y, y⟫ - 2 * ⟪A x, y⟫ := by
    intro x y
    have s : ⟪A y, x⟫ = ⟪A x, y⟫ := by
      rw [hsym, real_inner_comm]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, s]
    ring
  have step : ∀ k : ℕ, 0 < k → (k:ℝ) * q k ≤ k * K - S k := by
    intro k hk
    have h1 : ∑ s ∈ range k, ⟪A (w s - w k), w s - w k⟫ ≤ ∑ _s ∈ range k, K := by
      refine sum_le_sum fun s _ => ?_
      have e : w s - w k = v s - v k := by simp [hw]
      rw [e]
      exact dist_le _ (vmem s) _ (vmem k)
    have h2 : ∑ s ∈ range k, ⟪A (w s - w k), w s - w k⟫ = S k + k * q k - 2 * ⟪A (W k), w k⟫ := by
      simp only [expand]
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      congr 2
      simp only [hW, map_sum, sum_inner]
    rw [h2, sum_const, card_range, nsmul_eq_mul] at h1
    have := neg k hk
    linarith
  have first : q 0 ≤ K := dist_le _ (vmem 0) _ hz
  have bound : ∀ k : ℕ, 0 < k → S k ≤ K * (k+1) / 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have e : S (k+1) = S k + q k := sum_range_succ _ _
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have : S 0 = 0 := by simp [hS]
        rw [e, this]
        push_cast
        linarith
      have i := ih h0
      have s := step k h0
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast h0
      have hK0 : 0 ≤ K := le_trans (hpos _) first
      have key : (k:ℝ) * S (k+1) ≤ k * (K * (k+1+1) / 2) := by
        rw [e]
        have m := mul_le_mul_of_nonneg_left i (by linarith : (0:ℝ) ≤ k - 1)
        nlinarith
      push_cast
      exact le_of_mul_le_mul_left key (by linarith)
  have sq : ∀ k : ℕ, 0 < k → ⟪A (W k), W k⟫ ≤ S k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _
      have e : W (k+1) = W k + w k := sum_range_succ _ _
      have eS : S (k+1) = S k + q k := sum_range_succ _ _
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have a0 : W 0 = 0 := by simp [hW]
        have b0 : S 0 = 0 := by simp [hS]
        rw [e, eS, a0, b0, zero_add, zero_add]
      have s : ⟪A (w k), W k⟫ = ⟪A (W k), w k⟫ := by rw [hsym, real_inner_comm]
      have := ih h0
      have := neg k h0
      rw [e, eS, map_add, inner_add_left, inner_add_right, inner_add_right, s]
      simp only [hqd]
      linarith
  have hN0 : 0 < N := hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  have run : (fw d).run grad lmo N = (fw d).point ((fw d).history grad lmo N) := rfl
  have mem : (fw d).run grad lmo N ∈ C := by
    show avg _ ∈ C
    unfold avg
    rw [(atoms N).1, (atoms N).2, smul_sum]
    refine hconv.sum_mem (fun _ _ => by positivity) ?_ (fun s _ => vmem s)
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hNr.ne']
  refine ⟨mem, fun y hy => ?_⟩
  have hx : (fw d).run grad lmo N - z = (N:ℝ)⁻¹ • W N := by rw [run]; exact pt N hN0
  have o1 : ⟪g, (fw d).run grad lmo N - z⟫ = 0 := horth _ mem
  have val : f ((fw d).run grad lmo N) = a + ⟪A (W N), W N⟫ / (2 * (N:ℝ)^2) := by
    rw [hf, o1, hx, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  have low : a ≤ f y := by
    rw [hf, horth y hy]
    have := hpos (y - z)
    linarith
  have h1 := sq N hN0
  have h2 := bound N hN0
  have h3 : ⟪A (W N), W N⟫ / (2 * (N:ℝ)^2) ≤ (K * (N+1) / 2) / (2 * (N:ℝ)^2) :=
    div_le_div_of_nonneg_right (le_trans h1 h2) (by positivity)
  have h4 : (K * (N+1) / 2) / (2 * (N:ℝ)^2) = (1 + 1 / (N:ℝ)) / 4 * (K / N) := by
    field_simp
    ring
  rw [val]
  linarith

/- Lower bound: a simplex whose vertices are chosen while the method runs. -/

section lower

variable {d : ℕ} (M : Method d) (L R : ℝ) (N : ℕ)

/-- An answered round: the direction asked and the unit vector of the returned vertex. -/
abbrev Log (d : ℕ) := List (Space d × Space d)

noncomputable def grad0 (L : ℝ) : Space d → Space d := fun x => L • x

noncomputable def hist (L R : ℝ) (M : Method d) (l : Log d) : History d :=
  l.foldl (fun h e => h ++ [(grad0 L (M.point h), R • e.2)]) []

noncomputable def ask (L R : ℝ) (M : Method d) (l : Log d) : Space d :=
  M.direction (hist L R M l) (grad0 L (M.point (hist L R M l)))

def Good (l : Log d) : Prop :=
  (∀ e ∈ l, ‖e.2‖ = 1) ∧ (∀ e ∈ l, ∀ e' ∈ l, e.2 ≠ e'.2 → ⟪e.2, e'.2⟫ = 0) ∧
    (∀ e ∈ l, ⟪e.1, e.2⟫ ≤ 0 ∧ ∀ e' ∈ l, ⟪e.1, e.2⟫ ≤ ⟪e.1, e'.2⟫) ∧
    (∀ e ∈ l, ∀ e' ∈ l, e.1 = e'.1 → e.2 = e'.2)

theorem fresh (s : Finset (Space d)) (h : s.card < d) : ∃ u : Space d, ‖u‖ = 1 ∧ ∀ x ∈ s, ⟪x, u⟫ = 0 := by
  set V := Submodule.span ℝ (s : Set (Space d)) with hV
  have h1 : Module.finrank ℝ V ≤ s.card := finrank_span_finset_le_card s
  have h2 := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : Vᗮ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h2
    omega
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  refine ⟨‖u‖⁻¹ • u, ?_, fun x hx => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 u0)]
  · rw [real_inner_smul_right, Submodule.mem_orthogonal V u |>.1 hu x (Submodule.subset_span hx), mul_zero]

/-- The next answer keeps the log consistent. -/
theorem extend (l : Log d) (hl : Good l) (g : Space d) (hd : 2 * l.length + 1 < d) :
    ∃ u, Good (l ++ [(g, u)]) := by
  classical
  obtain ⟨n1, n2, n3, n4⟩ := hl
  have add : ∀ u : Space d, ‖u‖ = 1 → (∀ e ∈ l, u ≠ e.2 → ⟪e.2, u⟫ = 0) → ⟪g, u⟫ ≤ 0 →
      (∀ e ∈ l, ⟪g, u⟫ ≤ ⟪g, e.2⟫) → (∀ e ∈ l, ⟪e.1, e.2⟫ ≤ ⟪e.1, u⟫) → (∀ e ∈ l, e.1 = g → e.2 = u) →
      Good (l ++ [(g, u)]) := by
    intro u a b c dd ee ff
    have m : ∀ e ∈ l ++ [(g, u)], e ∈ l ∨ e = (g, u) := by simp
    refine ⟨fun e he => ?_, fun e he e' he' hne => ?_, fun e he => ?_, fun e he e' he' h => ?_⟩
    · rcases m e he with h | rfl
      exacts [n1 e h, a]
    · rcases m e he with h | rfl <;> rcases m e' he' with h' | rfl
      · exact n2 e h e' h' hne
      · exact b e h (Ne.symm hne)
      · rw [real_inner_comm]
        exact b e' h' hne
      · exact absurd rfl hne
    · rcases m e he with h | rfl
      · refine ⟨(n3 e h).1, fun e' he' => ?_⟩
        rcases m e' he' with h' | rfl
        exacts [(n3 e h).2 e' h', ee e h]
      · refine ⟨c, fun e' he' => ?_⟩
        rcases m e' he' with h' | rfl
        exacts [dd e' h', le_rfl]
    · rcases m e he with a1 | rfl <;> rcases m e' he' with a2 | rfl
      · exact n4 e a1 e' a2 h
      · exact ff e a1 h
      · exact (ff e' a2 h.symm).symm
      · rfl
  by_cases rep : ∃ e ∈ l, e.1 = g
  · obtain ⟨e, he, rfl⟩ := rep
    refine ⟨e.2, add e.2 (n1 e he) (fun e' he' h => n2 e' he' e he (Ne.symm h)) (n3 e he).1 (n3 e he).2
      (fun e' he' => (n3 e' he').2 e he) (fun e' he' h => n4 e' he' e he h)⟩
  have rep' : ∀ e ∈ l, e.1 ≠ g := fun e he h => rep ⟨e, he, h⟩
  by_cases neg : ∃ e ∈ l, ⟪g, e.2⟫ < 0
  · obtain ⟨e0, he0, h0⟩ := neg
    obtain ⟨e, he, hmin⟩ := (l.toFinset).exists_min_image (fun e => ⟪g, e.2⟫) ⟨e0, List.mem_toFinset.2 he0⟩
    rw [List.mem_toFinset] at he
    have hneg : ⟪g, e.2⟫ < 0 := lt_of_le_of_lt (hmin e0 (List.mem_toFinset.2 he0)) h0
    exact ⟨e.2, add e.2 (n1 e he) (fun e' he' h => n2 e' he' e he (Ne.symm h)) hneg.le
      (fun e' he' => hmin e' (List.mem_toFinset.2 he')) (fun e' he' => (n3 e' he').2 e he)
      (fun e' he' h => absurd h (rep' e' he'))⟩
  have pos : ∀ e ∈ l, 0 ≤ ⟪g, e.2⟫ := fun e he => not_lt.1 fun h => neg ⟨e, he, h⟩
  set s : Finset (Space d) := (l.map Prod.fst).toFinset ∪ (l.map Prod.snd).toFinset ∪ {g} with hs
  have card : s.card < d := by
    have a := card_union_le ((l.map Prod.fst).toFinset ∪ (l.map Prod.snd).toFinset) {g}
    have b := card_union_le (l.map Prod.fst).toFinset (l.map Prod.snd).toFinset
    have c := List.toFinset_card_le (l.map Prod.fst)
    have c' := List.toFinset_card_le (l.map Prod.snd)
    rw [List.length_map] at c c'
    rw [card_singleton, ← hs] at a
    omega
  obtain ⟨u, u1, u0⟩ := fresh s card
  have o1 : ∀ e ∈ l, ⟪e.1, u⟫ = 0 := fun e he => u0 _ (by
    simp only [hs, mem_union, List.mem_toFinset, List.mem_map]
    exact Or.inl (Or.inl ⟨e, he, rfl⟩))
  have o2 : ∀ e ∈ l, ⟪e.2, u⟫ = 0 := fun e he => u0 _ (by
    simp only [hs, mem_union, List.mem_toFinset, List.mem_map]
    exact Or.inl (Or.inr ⟨e, he, rfl⟩))
  have o3 : ⟪g, u⟫ = 0 := u0 _ (by simp [hs])
  exact ⟨u, add u u1 (fun e he _ => o2 e he) o3.le (fun e he => by rw [o3]; exact pos e he)
    (fun e he => by rw [o1 e he]; exact (n3 e he).1) (fun e he h => absurd h (rep' e he))⟩

theorem hist_snoc (l : Log d) (e : Space d × Space d) :
    hist L R M (l ++ [e]) = hist L R M l ++ [(grad0 L (M.point (hist L R M l)), R • e.2)] := by
  simp [hist, List.foldl_append]

/-- The logs of all runs: entry i records the direction asked after the first i rounds. -/
def Follows (l : Log d) : Prop := ∀ i (h : i < l.length), l[i].1 = ask L R M (l.take i)

theorem exists_log (hd : 2 * N + 1 < d) : ∀ k ≤ N, ∃ l : Log d, l.length = k ∧ Good l ∧ Follows M L R l := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], rfl, ⟨by simp, by simp, by simp, by simp⟩, fun i h => ?_⟩
    simp at h
  | succ k ih =>
    intro hk
    obtain ⟨l, len, good, fol⟩ := ih (by omega)
    obtain ⟨u, hu⟩ := extend l good (ask L R M l) (by omega)
    refine ⟨l ++ [(ask L R M l, u)], by simp [len], hu, fun i h => ?_⟩
    rw [List.length_append, List.length_singleton] at h
    rcases Nat.lt_or_ge i l.length with hi | hi
    · rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le]
      exact fol i hi
    · have : i = l.length := by omega
      subst this
      simp

end lower

theorem lower (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 0 < L) (D : ℝ) (hD : 0 < D) :
    ∃ d : ℕ, ∀ M : Method d,
      ∃ (C : Set (Space d)) (f : Space d → ℝ) (grad lmo : Space d → Space d),
        IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧ Metric.diam C ≤ D ∧ Quadratic C L f grad ∧ IsLMO C lmo ∧
        (M.run grad lmo N ∈ C → ∃ y ∈ C, (1/4 - ε) * (L * D ^ 2 / N) ≤ f (M.run grad lmo N) - f y) := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨m, hm⟩ := exists_nat_gt ((N:ℝ) / (4 * ε) + N + 1)
  have hNε : 0 ≤ (N:ℝ) / (4 * ε) := by positivity
  have hmN : N < m := by
    have : (N:ℝ) < m := by linarith
    exact_mod_cast this
  have hm0 : 0 < m := by omega
  have hmr : (0:ℝ) < m := by exact_mod_cast hm0
  obtain ⟨d, hd⟩ : ∃ d, d = m + 3 * N + 3 := ⟨_, rfl⟩
  refine ⟨d, fun M => ?_⟩
  set R := D / √2 with hR
  have hR0 : 0 < R := by positivity
  have hR2 : 2 * R ^ 2 = D ^ 2 := by
    rw [hR, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  obtain ⟨l, len, ⟨n1, n2, n3, n4⟩, fol⟩ := exists_log M L R N (d := d) (by omega) N le_rfl
  set x := M.output (hist L R M l) with hx
  classical
  set U : Finset (Space d) := (l.map Prod.snd).toFinset with hU
  have Ucard : U.card ≤ N := by
    have := List.toFinset_card_le (l.map Prod.snd)
    rw [List.length_map, len] at this
    exact this
  have Umem : ∀ u ∈ U, ∃ e ∈ l, e.2 = u := by
    intro u hu
    rw [hU, List.mem_toFinset, List.mem_map] at hu
    exact hu
  -- add hidden vertices orthogonal to everything seen
  have more : ∀ k ≤ m, ∃ H : Finset (Space d), H.card = k ∧ Disjoint U H ∧ (∀ h ∈ H, ‖h‖ = 1) ∧
      (∀ h ∈ H, ∀ u ∈ U ∪ H, h ≠ u → ⟪u, h⟫ = 0) ∧ (∀ h ∈ H, ∀ e ∈ l, ⟪e.1, h⟫ = 0) ∧ (∀ h ∈ H, ⟪x, h⟫ = 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨∅, rfl, by simp, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨H, hc, hdis, h1, h2, h3, h4⟩ := ih (by omega)
      set s : Finset (Space d) := U ∪ H ∪ (l.map Prod.fst).toFinset ∪ {x} with hs
      have card : s.card < d := by
        have a := card_union_le (U ∪ H ∪ (l.map Prod.fst).toFinset) {x}
        have b := card_union_le (U ∪ H) (l.map Prod.fst).toFinset
        have c := card_union_le U H
        have c' := List.toFinset_card_le (l.map Prod.fst)
        rw [List.length_map, len] at c'
        rw [card_singleton, ← hs] at a
        omega
      obtain ⟨u, u1, u0⟩ := fresh s card
      have um : u ∉ U ∪ H := by
        intro hu
        have := u0 u (by
          simp only [hs, mem_union] at hu ⊢
          exact Or.inl (Or.inl hu))
        rw [real_inner_self_eq_norm_sq, u1] at this
        norm_num at this
      rw [mem_union, not_or] at um
      have su : ∀ v ∈ U ∪ H, ⟪v, u⟫ = 0 := fun v hv => u0 v (by
        simp only [hs, mem_union] at hv ⊢
        exact Or.inl (Or.inl hv))
      refine ⟨insert u H, by rw [card_insert_of_notMem um.2, hc], ?_, ?_, ?_, ?_, ?_⟩
      · exact disjoint_insert_right.2 ⟨um.1, hdis⟩
      · intro h hh
        rcases mem_insert.1 hh with rfl | hh
        exacts [u1, h1 h hh]
      · intro h hh v hv hne
        rw [mem_union, mem_insert] at hv
        rcases mem_insert.1 hh with rfl | hH
        · rcases hv with hv | rfl | hv
          · exact su v (mem_union_left _ hv)
          · exact absurd rfl hne
          · exact su v (mem_union_right _ hv)
        · rcases hv with hv | rfl | hv
          · exact h2 h hH v (mem_union_left _ hv) hne
          · rw [real_inner_comm]
            exact su h (mem_union_right _ hH)
          · exact h2 h hH v (mem_union_right _ hv) hne
      · intro h hh e he
        rcases mem_insert.1 hh with rfl | hh
        · exact u0 _ (by
            simp only [hs, mem_union, List.mem_toFinset, List.mem_map]
            exact Or.inl (Or.inr ⟨e, he, rfl⟩))
        · exact h3 h hh e he
      · intro h hh
        rcases mem_insert.1 hh with rfl | hh
        · exact u0 _ (by simp [hs])
        · exact h4 h hh
  obtain ⟨H, Hc, hdis, h1, h2, h3, h4⟩ := more (m - U.card) (by omega)
  set V := U ∪ H with hV
  have Vc : V.card = m := by
    rw [hV, card_union_of_disjoint hdis, Hc]
    omega
  have unit : ∀ v ∈ V, ‖v‖ = 1 := by
    intro v hv
    rcases mem_union.1 hv with h | h
    · obtain ⟨e, he, rfl⟩ := Umem v h
      exact n1 e he
    · exact h1 v h
  have orth : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ⟪v, v'⟫ = 0 := by
    intro v hv v' hv' hne
    rcases mem_union.1 hv' with h' | h'
    · rcases mem_union.1 hv with h | h
      · obtain ⟨e, he, rfl⟩ := Umem v h
        obtain ⟨e', he', rfl⟩ := Umem v' h'
        exact n2 e he e' he' hne
      · rw [real_inner_comm]
        exact h2 v h v' (mem_union_left _ h') hne
    · exact h2 v' h' v hv (Ne.symm hne)
  set P : Set (Space d) := (fun v => R • v) '' (V : Set (Space d)) with hP
  set C : Set (Space d) := convexHull ℝ P with hC
  have Pfin : P.Finite := V.finite_toSet.image _
  set z : Space d := ∑ v ∈ V, (m:ℝ)⁻¹ • (R • v) with hz
  have wsum : ∑ _v ∈ V, (m:ℝ)⁻¹ = 1 := by
    rw [sum_const, Vc, nsmul_eq_mul, mul_inv_cancel₀ hmr.ne']
  have vert : ∀ v ∈ V, R • v ∈ C := fun v hv => subset_convexHull ℝ P ⟨v, hv, rfl⟩
  have zmem : z ∈ C :=
    (convex_convexHull ℝ P).sum_mem (fun _ _ => by positivity) wsum vert
  have ipsum : ∀ (c : Space d → ℝ) (v : Space d), v ∈ V → ⟪∑ u ∈ V, c u • u, v⟫ = c v := by
    intro c v hv
    rw [sum_inner, sum_eq_single v]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, unit v hv]
      ring
    · intro u hu hne
      rw [real_inner_smul_left, orth u hu v hv hne, mul_zero]
    · exact fun h => absurd hv h
  have zform : z = ∑ u ∈ V, ((m:ℝ)⁻¹ * R) • u := by
    rw [hz]
    exact sum_congr rfl fun u _ => by rw [smul_smul]
  have zv : ∀ v ∈ V, ⟪z, R • v⟫ = R ^ 2 / m := by
    intro v hv
    rw [real_inner_smul_right, zform, ipsum _ v hv]
    ring
  have hull : ∀ (g : Space d) (c : ℝ), (∀ v ∈ V, c ≤ ⟪g, R • v⟫) → ∀ y ∈ C, c ≤ ⟪g, y⟫ := by
    intro g c h y hy
    have sub : C ⊆ {y | c ≤ ⟪g, y⟫} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact h v hv
      · exact convex_halfSpace_ge (innerₛₗ ℝ g).isLinear c
    exact sub hy
  have zz : ∀ y ∈ C, ⟪z, y⟫ = R ^ 2 / m := by
    intro y hy
    have a := hull z (R^2/m) (fun v hv => (zv v hv).ge) y hy
    have b := hull (-z) (-(R^2/m)) (fun v hv => by rw [inner_neg_left, zv v hv]) y hy
    rw [inner_neg_left] at b
    linarith
  have orthz : ∀ y ∈ C, ⟪L • z, y - z⟫ = 0 := by
    intro y hy
    rw [real_inner_smul_left, inner_sub_right, zz y hy, zz z zmem, sub_self, mul_zero]
  -- the oracle returns the logged answers
  have exmin : ∀ g : Space d, ∃ y ∈ C, ∀ y' ∈ C, ⟪g, y⟫ ≤ ⟪g, y'⟫ := by
    intro g
    have comp : IsCompact C := Pfin.isCompact_convexHull ℝ
    obtain ⟨y, hy, hmin⟩ := comp.exists_isMinOn ⟨z, zmem⟩
      (show ContinuousOn (fun y => ⟪g, y⟫) C from (continuous_const.inner continuous_id).continuousOn)
    exact ⟨y, hy, fun y' hy' => hmin hy'⟩
  set lmo : Space d → Space d := fun g =>
    if h : ∃ e ∈ l, e.1 = g then R • h.choose.2 else (exmin g).choose with hlmo
  have inU : ∀ e ∈ l, e.2 ∈ V := fun e he => mem_union_left _ (by
    rw [hU, List.mem_toFinset, List.mem_map]
    exact ⟨e, he, rfl⟩)
  have isl : IsLMO C lmo := by
    intro g
    by_cases h : ∃ e ∈ l, e.1 = g
    · have c := h.choose_spec
      have e : lmo g = R • h.choose.2 := by simp only [hlmo, dif_pos h]
      rw [e]
      refine ⟨vert _ (inU _ c.1), hull g _ fun v hv => ?_⟩
      rw [real_inner_smul_right, real_inner_smul_right]
      refine mul_le_mul_of_nonneg_left ?_ hR0.le
      have m3 := n3 _ c.1
      rw [c.2] at m3
      rcases mem_union.1 hv with hv' | hv'
      · obtain ⟨e', he', rfl⟩ := Umem v hv'
        exact m3.2 e' he'
      · have o := h3 v hv' _ c.1
        rw [c.2] at o
        rw [o]
        exact m3.1
    · have e : lmo g = (exmin g).choose := by simp only [hlmo, dif_neg h]
      rw [e]
      exact (exmin g).choose_spec
  have ans : ∀ e ∈ l, lmo e.1 = R • e.2 := by
    intro e he
    have h : ∃ e' ∈ l, e'.1 = e.1 := ⟨e, he, rfl⟩
    have e1 : lmo e.1 = R • h.choose.2 := by simp only [hlmo, dif_pos h]
    rw [e1, n4 _ h.choose_spec.1 e he h.choose_spec.2]
  have sim : ∀ k ≤ N, M.history (grad0 L) lmo k = hist L R M (l.take k) := by
    intro k
    induction k with
    | zero => intro _; simp [Method.history, hist]
    | succ k ih =>
      intro hk
      have hkl : k < l.length := by omega
      rw [List.take_succ_eq_append_getElem hkl, hist_snoc]
      show _ ++ _ = _
      rw [ih (by omega)]
      have q : M.direction (hist L R M (l.take k)) (grad0 L (M.point (hist L R M (l.take k)))) = l[k].1 :=
        (fol k hkl).symm
      rw [q, ans _ (List.getElem_mem hkl)]
  have run : M.run (grad0 L) lmo N = x := by
    unfold Method.run
    rw [sim N le_rfl, List.take_of_length_le (by omega)]
  refine ⟨C, fun y => L / 2 * ‖y‖^2, grad0 L, lmo, Pfin.isCompact_convexHull ℝ, convex_convexHull ℝ P,
    ⟨z, zmem⟩, ?_, ?_, isl, ?_⟩
  · rw [hC, convexHull_diam]
    refine Metric.diam_le_of_forall_dist_le hD.le ?_
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR0.le]
    by_cases h : v = v'
    · subst h
      simpa using hD.le
    have n : ‖v - v'‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, unit v hv, unit v' hv', orth v hv v' hv' h]
      norm_num
    have : (R * ‖v - v'‖) ^ 2 = D ^ 2 := by
      rw [mul_pow, n, ← hR2]
      ring
    exact le_of_eq ((pow_left_inj₀ (by positivity) hD.le two_ne_zero).1 this)
  · refine ⟨L / 2 * ‖z‖^2, L • z, z, L • LinearMap.id, zmem, orthz, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      simp [real_inner_smul_left, real_inner_smul_right]
    · intro u
      simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity
    · intro u
      simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact le_rfl
    · intro y
      have e : ‖y‖^2 = ‖z‖^2 + 2 * ⟪z, y - z⟫ + ‖y - z‖^2 := by
        have := norm_add_sq_real z (y - z)
        rwa [add_sub_cancel] at this
      simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [e]
      ring
    · intro y
      simp only [grad0, LinearMap.smul_apply, LinearMap.id_apply, smul_sub]
      abel
  · rw [run]
    intro xC
    refine ⟨z, zmem, ?_⟩
    -- x uses only revealed vertices
    obtain ⟨w, w0, w1, wx⟩ : ∃ w : Space d → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ ∑ v ∈ V, w v = 1 ∧
        ∑ v ∈ V, w v • (R • v) = x := by
      have e : C = convexHull ℝ ((V.image fun v => R • v : Finset (Space d)) : Set (Space d)) := by
        rw [hC, hP, coe_image]
      rw [e, Finset.mem_convexHull'] at xC
      obtain ⟨w, w0, w1, wx⟩ := xC
      have inj : Set.InjOn (fun v : Space d => R • v) V := fun a _ b _ h => smul_right_injective _ hR0.ne' h
      rw [sum_image inj] at w1 wx
      exact ⟨fun v => w (R • v), fun v hv => w0 _ (mem_image_of_mem _ hv), w1, wx⟩
    have xform : x = ∑ u ∈ V, (w u * R) • u := by
      rw [← wx]
      exact sum_congr rfl fun u _ => by rw [smul_smul]
    have coef : ∀ v ∈ V, ⟪x, v⟫ = w v * R := by
      intro v hv
      rw [xform]
      exact ipsum _ v hv
    have hid : ∀ v ∈ H, w v = 0 := by
      intro v hv
      have a := coef v (mem_union_right _ hv)
      rw [h4 v hv] at a
      exact (mul_eq_zero.1 a.symm).resolve_right hR0.ne'
    have sU : ∑ v ∈ U, w v = 1 := by
      rw [hV, sum_union hdis, sum_eq_zero hid, add_zero] at w1
      exact w1
    have xU : x = ∑ u ∈ U, (w u * R) • u := by
      rw [xform, hV, sum_union hdis]
      have : ∑ u ∈ H, (w u * R) • u = 0 := sum_eq_zero fun u hu => by rw [hid u hu, zero_mul, zero_smul]
      rw [this, add_zero]
    have nx : ‖x‖^2 = R^2 * ∑ u ∈ U, (w u)^2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => arg 2; rw [xU]
      rw [sum_inner, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [real_inner_smul_left, real_inner_comm, coef u (mem_union_left _ hu)]
      ring
    have cs : 1 ≤ (N:ℝ) * ∑ u ∈ U, (w u)^2 := by
      have := sq_sum_le_card_mul_sum_sq (s := U) (f := w)
      rw [sU, one_pow] at this
      refine le_trans this (mul_le_mul_of_nonneg_right (by exact_mod_cast Ucard) ?_)
      exact sum_nonneg fun _ _ => sq_nonneg _
    have nz : ‖z‖^2 = R^2 / m := by
      rw [← real_inner_self_eq_norm_sq, zz z zmem]
    show (1/4 - ε) * (L * D ^ 2 / N) ≤ L / 2 * ‖x‖^2 - L / 2 * ‖z‖^2
    rw [nx, nz, ← hR2]
    have hN0 : (0:ℝ) < N := by linarith
    have a : 1 / (N:ℝ) ≤ ∑ u ∈ U, (w u)^2 := by
      rw [div_le_iff₀ hN0, mul_comm]
      exact cs
    have b : 1 / (m:ℝ) ≤ 4 * ε / N := by
      rw [div_le_div_iff₀ hmr hN0]
      have : (N:ℝ) / (4 * ε) < m := by linarith
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    have key : (1/4 - ε) * (L * (2 * R^2) / N) = L / 2 * R^2 * (1 / (N:ℝ) - 4 * ε / N) := by
      field_simp
      ring
    rw [key]
    have : L / 2 * (R ^ 2 * ∑ u ∈ U, w u ^ 2) - L / 2 * (R ^ 2 / m)
        = L / 2 * R^2 * ((∑ u ∈ U, w u ^ 2) - 1 / (m:ℝ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end FWQuad

theorem OMA.solution : type_of% @OMA.S_g_frank_wolfe_constant.main := by
  refine ⟨fun d N hN => ⟨FWQuad.fw d, ?_⟩, FWQuad.lower⟩
  intro C L D f grad lmo comp conv _ diam hL hq hl
  exact FWQuad.upper C L D f grad lmo conv comp diam hL hq hl N hN
