import OMAStatements.S_mo_252916

open Finset OMA.S_mo_252916

private lemma sum_equiv_smul {G S : Type*} [Group G] [MulAction G S] [Fintype S]
    (x : G) (h : S → ℝ) :
    ∑ s : S, h (x • s) = ∑ s : S, h s :=
  Fintype.sum_equiv (MulAction.toPerm x) _ _ fun _ => rfl

private lemma markov_self_adjoint {G S : Type*} [Group G] [MulAction G S] [Fintype S]
    (X : Finset G) (f g : S → ℝ) (hX : IsSymmSet X) :
    innerL2 f (markov X g) = innerL2 (markov X f) g := by
  simp only [innerL2, markov, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
  · intro x hx; exact hX x hx
  · intro x1 _ x2 _ h; exact inv_injective h
  · intro x hx; exact ⟨x⁻¹, hX x hx, inv_inv x⟩
  · intro x _
    refine Fintype.sum_equiv (MulAction.toPerm x) _ _ fun s => ?_
    simp only [MulAction.toPerm_apply, inv_smul_smul]
    ring

private lemma dirichlet_eq_laplacian {G S : Type*} [Group G] [MulAction G S] [Fintype S]
    (X : Finset G) (f : S → ℝ) (hX : IsSymmSet X) (hXne : X.Nonempty) :
    dirichlet X f = normSqL2 f - innerL2 f (markov X f) := by
  have hXc : (X.card : ℝ) ≠ 0 := by
    have := Finset.card_pos.mpr hXne; positivity
  simp only [dirichlet, normSqL2, innerL2, markov]
  have hsum : ∑ x ∈ X, ∑ s : S, (f (x • s) - f s) ^ 2 =
      2 * (X.card : ℝ) * ∑ s : S, (f s) ^ 2 -
      2 * ∑ s : S, f s * ∑ x ∈ X, f (x • s) := by
    have hexp : ∀ x ∈ X, ∑ s : S, (f (x • s) - f s) ^ 2 =
        2 * ∑ s : S, (f s) ^ 2 - 2 * ∑ s : S, f s * f (x • s) := by
      intro x _
      have hsq : ∑ s : S, (f (x • s)) ^ 2 = ∑ s : S, (f s) ^ 2 :=
        sum_equiv_smul x (fun s => (f s) ^ 2)
      have h1 : ∑ s : S, (f (x • s) - f s) ^ 2 =
          (∑ s : S, (f (x • s)) ^ 2) - 2 * (∑ s : S, f s * f (x • s)) +
          ∑ s : S, (f s) ^ 2 := by
        simp_rw [sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [h1, hsq]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
  rw [hsum]
  have hinner : ∑ s : S, f s * ((X.card : ℝ)⁻¹ * ∑ x ∈ X, f (x • s)) =
      (X.card : ℝ)⁻¹ * ∑ s : S, f s * ∑ x ∈ X, f (x • s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hinner]
  field_simp [hXc]

private lemma dirichlet_bounds {G S : Type*} [Group G] [MulAction G S] [Fintype S]
    (X : Finset G) (f : S → ℝ) :
    0 ≤ dirichlet X f ∧ dirichlet X f ≤ 2 * normSqL2 f := by
  constructor
  · unfold dirichlet
    refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · by_cases hne : X.card = 0
    · have he : X = ∅ := Finset.card_eq_zero.mp hne
      subst he
      simp [dirichlet, normSqL2]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hXc : (0 : ℝ) < (X.card : ℝ) := by positivity
      unfold dirichlet normSqL2
      have hterm : ∀ x ∈ X, ∑ s : S, (f (x • s) - f s) ^ 2 ≤ 4 * ∑ s : S, (f s) ^ 2 := by
        intro x _
        have hsq : ∑ s : S, (f (x • s)) ^ 2 = ∑ s : S, (f s) ^ 2 :=
          sum_equiv_smul x (fun s => (f s) ^ 2)
        calc
          ∑ s : S, (f (x • s) - f s) ^ 2
              ≤ ∑ s : S, (2 * (f (x • s)) ^ 2 + 2 * (f s) ^ 2) := by
                refine Finset.sum_le_sum fun s _ => ?_
                nlinarith [sq_nonneg (f (x • s) + f s)]
          _ = 2 * (∑ s : S, (f (x • s)) ^ 2) + 2 * ∑ s : S, (f s) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ = 4 * ∑ s : S, (f s) ^ 2 := by rw [hsq]; ring
      calc
        (2 * (X.card : ℝ))⁻¹ * ∑ x ∈ X, ∑ s : S, (f (x • s) - f s) ^ 2
            ≤ (2 * (X.card : ℝ))⁻¹ * ∑ _x ∈ X, (4 * ∑ s : S, (f s) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) ?_
              positivity
        _ = (2 * (X.card : ℝ))⁻¹ * ((X.card : ℝ) * (4 * ∑ s : S, (f s) ^ 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * ∑ s : S, (f s) ^ 2 := by
              field_simp [ne_of_gt hXc]; ring

private lemma cover_sum {G S1 S2 : Type*} [Group G] [MulAction G S1] [MulAction G S2]
    [Fintype S1] [Fintype S2] [DecidableEq S2]
    (d : ℕ) (cov : RegularCover (G := G) (S1 := S1) (S2 := S2) d)
    (h : S2 → ℝ) :
    ∑ s : S1, h (cov.π s) = (d : ℝ) * ∑ t : S2, h t := by
  have hpart : ∑ s : S1, h (cov.π s) =
      ∑ t : S2, ∑ s ∈ Finset.univ.filter (fun s : S1 => cov.π s = t), h (cov.π s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cov.π) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hconst : ∑ s ∈ Finset.univ.filter (fun s : S1 => cov.π s = t), h (cov.π s) =
      ∑ _s ∈ Finset.univ.filter (fun s : S1 => cov.π s = t), h t := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, cov.fiber_card t, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_252916.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G S _ _ _ X f g hX
    exact markov_self_adjoint X f g hX
  · intro G S _ _ _ X f hX hXne
    exact dirichlet_eq_laplacian X f hX hXne
  · intro G S _ _ _ X f
    exact dirichlet_bounds X f
  · intro G S1 S2 _ _ _ _ _ _ d cov X f
    refine ⟨cover_sum d cov f, ?_, ?_⟩
    · simpa [normSqL2] using cover_sum d cov (fun t => (f t) ^ 2)
    · unfold dirichlet
      have hinner : ∀ x ∈ X, ∑ s : S1, (f (cov.π (x • s)) - f (cov.π s)) ^ 2 =
          (d : ℝ) * ∑ t : S2, (f (x • t) - f t) ^ 2 := by
        intro x _
        have heq : (fun s : S1 => (f (cov.π (x • s)) - f (cov.π s)) ^ 2) =
            (fun s : S1 => (f (x • cov.π s) - f (cov.π s)) ^ 2) := by
          ext s; rw [cov.equivar]
        rw [heq]
        exact cover_sum d cov (fun t => (f (x • t) - f t) ^ 2)
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      ring
  · intro G S1 S2 _ _ _ _ _ _ d cov X γ hd hgap
    refine ⟨hgap.1, ?_⟩
    intro f hf
    have hf1 : ∑ s : S1, f (cov.π s) = 0 := by
      rw [cover_sum d cov f, hf, mul_zero]
    have hspec := hgap.2 (fun s => f (cov.π s)) hf1
    have hn : normSqL2 (fun s => f (cov.π s)) = (d : ℝ) * normSqL2 f := by
      simpa [normSqL2] using cover_sum d cov (fun t => (f t) ^ 2)
    have hdir : dirichlet X (fun s => f (cov.π s)) = (d : ℝ) * dirichlet X f := by
      unfold dirichlet
      have hinner : ∀ x ∈ X, ∑ s : S1, (f (cov.π (x • s)) - f (cov.π s)) ^ 2 =
          (d : ℝ) * ∑ t : S2, (f (x • t) - f t) ^ 2 := by
        intro x _
        have heq : (fun s : S1 => (f (cov.π (x • s)) - f (cov.π s)) ^ 2) =
            (fun s : S1 => (f (x • cov.π s) - f (cov.π s)) ^ 2) := by
          ext s; rw [cov.equivar]
        rw [heq]
        exact cover_sum d cov (fun t => (f (x • t) - f t) ^ 2)
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      ring
    rw [hn, hdir] at hspec
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    nlinarith
  · intro G S _ _ _ _ X γ A hX hXne hgap
    by_cases hS : Fintype.card S = 0
    · have hA : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s _
        exact (Fintype.card_eq_zero_iff.mp hS).elim s
      subst hA
      simp [edgeBoundary, hS]
    · have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) := by positivity
      have hXc : (0 : ℝ) < (X.card : ℝ) := by
        have := Finset.card_pos.mpr hXne; positivity
      let f : S → ℝ := fun s => (if s ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / (Fintype.card S : ℝ)
      have hmean : ∑ s : S, f s = 0 := by
        simp only [f, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
        field_simp [ne_of_gt hSpos]
        ring
      have hnorm : normSqL2 f =
          (A.card : ℝ) * ((Fintype.card S - A.card : ℕ) : ℝ) / (Fintype.card S : ℝ) := by
        have hAle : A.card ≤ Fintype.card S := Finset.card_le_univ A
        have hcomp : ((Finset.univ \ A).card : ℝ) = ((Fintype.card S - A.card : ℕ) : ℝ) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hsplit : normSqL2 f =
            (∑ s ∈ A, (1 - (A.card : ℝ) / (Fintype.card S : ℝ)) ^ 2) +
            (∑ s ∈ Finset.univ \ A, (0 - (A.card : ℝ) / (Fintype.card S : ℝ)) ^ 2) := by
          unfold normSqL2
          rw [← Finset.sum_sdiff (Finset.subset_univ A)]
          rw [add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun s hs => by simp [f, hs]
          · refine Finset.sum_congr rfl fun s hs => by
              have hnot : s ∉ A := (Finset.mem_sdiff.mp hs).2
              simp [f, hnot]
        rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcomp,
          Nat.cast_sub hAle]
        field_simp [ne_of_gt hSpos]
        ring
      have hdir : dirichlet X f = edgeBoundary X A / (X.card : ℝ) := by
        unfold dirichlet edgeBoundary
        have hterm : ∀ x ∈ X, ∑ s : S, (f (x • s) - f s) ^ 2 =
            2 * ((A.filter (fun s => x • s ∉ A)).card : ℝ) := by
          intro x _
          have hdiff : ∀ s : S, (f (x • s) - f s) ^ 2 =
              (if s ∈ A ∧ x • s ∉ A then (1 : ℝ) else 0) +
              (if s ∉ A ∧ x • s ∈ A then (1 : ℝ) else 0) := by
            intro s
            simp only [f]
            by_cases h1 : s ∈ A <;> by_cases h2 : x • s ∈ A <;>
              simp [h1, h2] <;> ring_nf <;> norm_num
          simp_rw [hdiff, Finset.sum_add_distrib]
          have hc1 : ∑ s : S, (if s ∈ A ∧ x • s ∉ A then (1 : ℝ) else 0) =
              ((A.filter (fun s => x • s ∉ A)).card : ℝ) := by
            rw [Finset.sum_boole]
            congr 1
            congr 1
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hc2 : ∑ s : S, (if s ∉ A ∧ x • s ∈ A then (1 : ℝ) else 0) =
              ((A.filter (fun s => x⁻¹ • s ∉ A)).card : ℝ) := by
            calc
              ∑ s : S, (if s ∉ A ∧ x • s ∈ A then (1 : ℝ) else 0)
                  = ∑ s : S, (if x⁻¹ • s ∉ A ∧ s ∈ A then (1 : ℝ) else 0) := by
                    refine Fintype.sum_equiv (MulAction.toPerm x) _ _ fun s => ?_
                    simp [inv_smul_smul]
              _ = ((A.filter (fun s => x⁻¹ • s ∉ A)).card : ℝ) := by
                    rw [Finset.sum_boole]
                    congr 1
                    congr 1
                    ext s
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
          rw [hc1, hc2]
          have heq_card : (A.filter (fun s => x⁻¹ • s ∉ A)).card =
              (A.filter (fun s => x • s ∉ A)).card := by
            have hbi : (A.filter (fun s => x⁻¹ • s ∈ A)).card =
                (A.filter (fun s => x • s ∈ A)).card := by
              have hcard_map : (A.filter (fun s => x⁻¹ • s ∈ A)).card =
                  ((A.filter (fun s => x⁻¹ • s ∈ A)).image (fun s => x⁻¹ • s)).card :=
                (Finset.card_image_of_injective _ (MulAction.injective x⁻¹)).symm
              rw [hcard_map]
              congr 1
              ext t
              simp only [Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨s, ⟨hs, hst⟩, rfl⟩
                exact ⟨hst, by simpa [smul_inv_smul] using hs⟩
              · rintro ⟨ht, htx⟩
                exact ⟨x • t, ⟨htx, by rw [inv_smul_smul]; exact ht⟩, by rw [inv_smul_smul]⟩
            have htot1 := Finset.card_filter_add_card_filter_not (s := A) (p := fun s => x⁻¹ • s ∈ A)
            have htot2 := Finset.card_filter_add_card_filter_not (s := A) (p := fun s => x • s ∈ A)
            omega
          rw [heq_card]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        ring
      have hspec := hgap.2 f hmean
      rwa [hnorm, hdir] at hspec
