import OMAStatements.S_mo_359751
import Mathlib

open OMA.S_mo_359751

private structure FiberSpace where
  n : ℕ
  x : AddCircle (1 : ℝ)

private noncomputable def fiberDist (p q : FiberSpace) : ℝ :=
  if p.n = q.n then dist p.x q.x else 1

private lemma addCircle_one_dist_le_one (x y : AddCircle (1 : ℝ)) : dist x y ≤ 1 := by
  have h1 : ‖x - y‖ ≤ |(1 : ℝ)| / 2 := AddCircle.norm_le_half_period (p := (1 : ℝ)) (by norm_num)
  rw [dist_eq_norm]
  norm_num at h1
  linarith

private noncomputable def fiberMetric : MetricSpace FiberSpace where
  dist := fiberDist
  dist_self p := by simp [fiberDist]
  dist_comm p q := by
    unfold fiberDist
    by_cases h : p.n = q.n
    · rw [if_pos h, if_pos h.symm, dist_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  dist_triangle p q r := by
    unfold fiberDist
    by_cases hpq : p.n = q.n
    · by_cases hqr : q.n = r.n
      · rw [if_pos hpq, if_pos hqr, if_pos (hpq.trans hqr)]
        exact dist_triangle p.x q.x r.x
      · have hpr : p.n ≠ r.n := fun h => hqr (hpq.symm.trans h)
        rw [if_pos hpq, if_neg hpr, if_neg hqr]
        linarith [dist_nonneg (x := p.x) (y := q.x)]
    · by_cases hpr : p.n = r.n
      · rw [if_pos hpr, if_neg hpq]
        by_cases hqr : q.n = r.n
        · exact absurd (hpr.trans hqr.symm) hpq
        · rw [if_neg hqr]
          linarith [addCircle_one_dist_le_one p.x r.x]
      · rw [if_neg hpr, if_neg hpq]
        by_cases hqr : q.n = r.n
        · rw [if_pos hqr]
          linarith [dist_nonneg (x := q.x) (y := r.x)]
        · rw [if_neg hqr]; norm_num
  eq_of_dist_eq_zero {p q} h := by
    unfold fiberDist at h
    by_cases hpq : p.n = q.n
    · rw [if_pos hpq] at h
      cases p; cases q
      dsimp only at hpq h
      subst hpq
      congr 1
      exact eq_of_dist_eq_zero h
    · rw [if_neg hpq] at h
      norm_num at h

private lemma inv_nat_add_two_norm (n : ℕ) :
    ‖(((1 : ℝ) / ((n : ℝ) + 2)) : AddCircle (1 : ℝ))‖ = (1 : ℝ) / ((n : ℝ) + 2) := by
  have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ (1 : ℝ) / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hiff := AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ))
    (x := (1 : ℝ) / ((n : ℝ) + 2)) (by norm_num)
  rw [hiff.mpr (by rw [abs_of_pos hpos]; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]; exact hle),
      abs_of_pos hpos]

theorem OMA.solution : type_of% @OMA.S_mo_359751.main := by
  refine ⟨?_, ?_⟩
  · intro G X _ _ _ _ hiso
    have hbdd : ∀ g : G, BddBelow { r : ℝ | ∃ x : X, r = dist x (g • x) } := fun g =>
      ⟨0, fun _ ⟨x, hr⟩ => hr ▸ dist_nonneg⟩
    have hnon : ∀ g : G, { r : ℝ | ∃ x : X, r = dist x (g • x) }.Nonempty := fun g =>
      let ⟨x⟩ := ‹Nonempty X›
      ⟨dist x (g • x), x, rfl⟩
    have hnn : ∀ g : G, 0 ≤ transDist (X := X) g := fun g =>
      le_csInf (hnon g) (fun _ ⟨x, hr⟩ => hr ▸ dist_nonneg)
    have hle : ∀ (g : G) (x : X), transDist (X := X) g ≤ dist x (g • x) := fun g x =>
      csInf_le (hbdd g) ⟨x, rfl⟩
    have hone : transDist (G := G) (X := X) 1 = 0 := by
      let ⟨x⟩ := ‹Nonempty X›
      apply le_antisymm
      · calc transDist (X := X) (1 : G) ≤ dist x ((1 : G) • x) := hle 1 x
          _ = 0 := by simp
      · exact hnn 1
    have hconj : ∀ g h : G, transDist (X := X) (h * g * h⁻¹) = transDist (X := X) g := by
      intro g h
      have hset : { r : ℝ | ∃ x : X, r = dist x ((h * g * h⁻¹) • x) } =
          { r : ℝ | ∃ x : X, r = dist x (g • x) } := by
        ext r; constructor
        · rintro ⟨x, rfl⟩
          refine ⟨h⁻¹ • x, ?_⟩
          have := hiso h (h⁻¹ • x) (g • (h⁻¹ • x))
          simp only [mul_smul, smul_inv_smul] at this ⊢
          exact this
        · rintro ⟨x, rfl⟩
          refine ⟨h • x, ?_⟩
          have := hiso h x (g • x)
          simp only [mul_smul, inv_smul_smul] at this ⊢
          exact this.symm
      unfold transDist; rw [hset]
    have hinv : ∀ g : G, transDist (X := X) g⁻¹ = transDist (X := X) g := by
      intro g
      have hset : { r : ℝ | ∃ x : X, r = dist x (g⁻¹ • x) } =
          { r : ℝ | ∃ x : X, r = dist x (g • x) } := by
        ext r; constructor
        · rintro ⟨x, rfl⟩
          refine ⟨g⁻¹ • x, ?_⟩
          rw [smul_inv_smul, dist_comm]
        · rintro ⟨x, rfl⟩
          refine ⟨g • x, ?_⟩
          rw [inv_smul_smul, dist_comm]
      unfold transDist; rw [hset]
    have hpow : ∀ (g : G) (n : ℕ), transDist (X := X) (g ^ n) ≤ (n : ℝ) * transDist (X := X) g := by
      intro g n
      cases n with
      | zero => simp [hone]
      | succ n =>
        have hstep : ∀ (k : ℕ) (x : X), dist x ((g ^ k) • x) ≤ (k : ℝ) * dist x (g • x) := by
          intro k x
          induction k with
          | zero => simp
          | succ k ih =>
            calc dist x ((g ^ (k + 1)) • x)
                = dist x (g • ((g ^ k) • x)) := by rw [pow_succ', mul_smul]
              _ ≤ dist x (g • x) + dist (g • x) (g • ((g ^ k) • x)) := dist_triangle _ _ _
              _ = dist x (g • x) + dist x ((g ^ k) • x) := by rw [hiso]
              _ ≤ dist x (g • x) + (k : ℝ) * dist x (g • x) := by linarith
              _ = ((k + 1 : ℕ) : ℝ) * dist x (g • x) := by push_cast; ring
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hdiv : transDist (X := X) (g ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) ≤ transDist (X := X) g := by
          apply le_csInf (hnon g)
          rintro r ⟨x, rfl⟩
          exact (div_le_iff₀ hpos).mpr ((hle (g ^ (n + 1)) x).trans (by linarith [hstep (n + 1) x]))
        exact (div_le_iff₀ hpos).mp hdiv |> fun h => by linarith
    have hfix : ∀ g : G,
        (transDist (X := X) g = 0 ∧ ∃ x : X, dist x (g • x) = transDist (X := X) g) ↔
        ∃ x : X, g • x = x := by
      intro g; constructor
      · rintro ⟨hz, x, hx⟩
        rw [hz] at hx
        exact ⟨x, (eq_of_dist_eq_zero hx).symm⟩
      · rintro ⟨x, hx⟩
        have hz : transDist (X := X) g = 0 :=
          le_antisymm (calc transDist (X := X) g ≤ dist x (g • x) := hle g x
            _ = 0 := by rw [hx, dist_self]) (hnn g)
        exact ⟨hz, x, by rw [hx, dist_self, hz]⟩
    have hlox : ∀ (g : G) (γ : ℝ → X) (L : ℝ), 0 < L →
        (∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) →
        (∀ t : ℝ, g • γ t = γ (t + L)) →
        (∀ x : X, L ≤ dist x (g • x)) →
        transDist (X := X) g = L ∧
        (∀ m : ℕ, dist (γ 0) ((g ^ m) • γ 0) = (m : ℝ) * L) ∧
        (∀ m : ℕ, 0 < m → g ^ m ≠ 1) ∧
        (∀ m : ℕ, (∀ x : X, (m : ℝ) * L ≤ dist x ((g ^ m) • x)) →
          transDist (X := X) (g ^ m) = (m : ℝ) * L) := by
      intro g γ L hL hγ hg hlow
      have hpow_γ : ∀ (m : ℕ) (t : ℝ), (g ^ m) • γ t = γ (t + (m : ℝ) * L) := by
        intro m
        induction m with
        | zero => intro t; simp
        | succ m ih =>
          intro t
          rw [pow_succ', mul_smul, ih, hg]
          congr 1; push_cast; ring
      have hdist_m : ∀ m : ℕ, dist (γ 0) ((g ^ m) • γ 0) = (m : ℝ) * L := by
        intro m
        rw [hpow_γ, zero_add, hγ, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hD : transDist (X := X) g = L := by
        apply le_antisymm
        · calc transDist (X := X) g ≤ dist (γ 0) (g • γ 0) := hle g (γ 0)
            _ = L := by rw [hg, zero_add, hγ, zero_sub, abs_neg, abs_of_pos hL]
        · exact le_csInf (hnon g) (fun _ ⟨x, hr⟩ => hr ▸ hlow x)
      refine ⟨hD, hdist_m, ?_, ?_⟩
      · intro m hm hEq
        have hd := hdist_m m
        rw [hEq, one_smul, dist_self] at hd
        have : (0 : ℝ) < (m : ℝ) * L := by positivity
        linarith
      · intro m hlowm
        apply le_antisymm
        · calc transDist (X := X) (g ^ m) ≤ dist (γ 0) ((g ^ m) • γ 0) := hle (g ^ m) (γ 0)
            _ = (m : ℝ) * L := hdist_m m
        · exact le_csInf (hnon (g ^ m)) (fun _ ⟨x, hr⟩ => hr ▸ hlowm x)
    exact ⟨fun g => ⟨hnn g, hle g⟩, hone, fun g h => ⟨hconj g h, hinv g⟩, hpow, hfix, hlox⟩
  · -- (6) Unattained zero translation distance witness on FiberSpace = N x AddCircle 1
    let ms : MetricSpace FiberSpace := fiberMetric
    let ma : MulAction (Multiplicative ℤ) FiberSpace := {
      smul := fun k p => ⟨p.n, p.x + (((Multiplicative.toAdd k : ℤ) : ℝ) / ((p.n : ℝ) + 2) : ℝ)⟩
      one_smul := fun p => by
        cases p with
        | mk n x =>
          change (⟨n, x + (((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) /
            ((n : ℝ) + 2) : ℝ)⟩ : FiberSpace) = ⟨n, x⟩
          simp
      mul_smul := fun j k p => by
        cases p with
        | mk n x =>
          change (⟨n, x + (((Multiplicative.toAdd (j * k) : ℤ) : ℝ) /
            ((n : ℝ) + 2) : ℝ)⟩ : FiberSpace) =
            ⟨n, (x + (((Multiplicative.toAdd k : ℤ) : ℝ) / ((n : ℝ) + 2) : ℝ)) +
            (((Multiplicative.toAdd j : ℤ) : ℝ) / ((n : ℝ) + 2) : ℝ)⟩
          apply congrArg (FiberSpace.mk n)
          rw [toAdd_mul]
          have hsum : ((Multiplicative.toAdd j + Multiplicative.toAdd k : ℤ) : ℝ) / ((n : ℝ) + 2) =
              ((Multiplicative.toAdd j : ℤ) : ℝ) / ((n : ℝ) + 2) +
              ((Multiplicative.toAdd k : ℤ) : ℝ) / ((n : ℝ) + 2) := by
            push_cast; ring
          rw [hsum, QuotientAddGroup.mk_add]
          abel
    }
    let g : Multiplicative ℤ := Multiplicative.ofAdd 1
    refine ⟨FiberSpace, ms, ⟨⟨0, 0⟩⟩, ma, g, ?_, ?_, ?_⟩
    · intro h p q
      change fiberDist ⟨p.n, _⟩ ⟨q.n, _⟩ = fiberDist p q
      unfold fiberDist
      dsimp only
      by_cases hpq : p.n = q.n
      · rw [if_pos hpq, if_pos hpq, hpq]
        exact dist_add_right _ _ _
      · rw [if_neg hpq, if_neg hpq]
    · have hdist_p : ∀ p : FiberSpace, ms.dist p (ma.smul g p) = (1 : ℝ) / ((p.n : ℝ) + 2) := by
        intro p
        change fiberDist p ⟨p.n, p.x + (((1 : ℤ) : ℝ) / ((p.n : ℝ) + 2) : ℝ)⟩ = _
        unfold fiberDist
        rw [if_pos rfl, dist_eq_norm]
        simp only [sub_add_cancel_left, norm_neg, Int.cast_one]
        exact inv_nat_add_two_norm p.n
      letI : MetricSpace FiberSpace := ms
      letI : MulAction (Multiplicative ℤ) FiberSpace := ma
      apply le_antisymm
      · apply le_of_forall_pos_le_add
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have hle1 : transDist (X := FiberSpace) g ≤
            ms.dist ⟨n, 0⟩ (ma.smul g ⟨n, 0⟩) :=
          csInf_le ⟨0, fun _ ⟨x, hr⟩ => hr ▸ dist_nonneg⟩ ⟨⟨n, 0⟩, rfl⟩
        rw [hdist_p ⟨n, 0⟩] at hle1
        have hlt : (1 : ℝ) / ((n : ℝ) + 2) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : 1 < ε * (n : ℝ) := (div_lt_iff₀ hε).mp hn |> fun h => by linarith
          linarith
        linarith
      · exact le_csInf ⟨ms.dist ⟨0, 0⟩ (ma.smul g ⟨0, 0⟩), ⟨0, 0⟩, rfl⟩
          (fun _ ⟨x, hr⟩ => hr ▸ dist_nonneg)
    · intro p
      change fiberDist p ⟨p.n, p.x + (((1 : ℤ) : ℝ) / ((p.n : ℝ) + 2) : ℝ)⟩ ≠ 0
      unfold fiberDist
      rw [if_pos rfl, dist_eq_norm]
      simp only [sub_add_cancel_left, norm_neg, Int.cast_one]
      rw [inv_nat_add_two_norm p.n]
      positivity
