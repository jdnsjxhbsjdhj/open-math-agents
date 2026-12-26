import OMAStatements.S_mo_404179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404179.main := by
  constructor
  · intro R D _ _ _ p φ N hrel
    have hpowL : ∀ k : ℕ, N ^ k * φ = p ^ k • (φ * N ^ k) := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        calc N ^ (m + 1) * φ = N * (N ^ m * φ) := by rw [pow_succ', mul_assoc]
          _ = N * (p ^ m • (φ * N ^ m)) := by rw [ih]
          _ = p ^ m • ((N * φ) * N ^ m) := by rw [mul_smul_comm, mul_assoc]
          _ = p ^ m • ((p • (φ * N)) * N ^ m) := by rw [hrel]
          _ = (p ^ m * p) • (φ * (N * N ^ m)) := by rw [smul_mul_assoc, smul_smul, mul_assoc]
          _ = p ^ (m + 1) • (φ * N ^ (m + 1)) := by rw [← pow_succ, ← pow_succ']
    have hpowR : ∀ k : ℕ, N * φ ^ k = p ^ k • (φ ^ k * N) := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        calc N * φ ^ (m + 1) = (N * φ ^ m) * φ := by rw [pow_succ, mul_assoc]
          _ = (p ^ m • (φ ^ m * N)) * φ := by rw [ih]
          _ = p ^ m • (φ ^ m * (N * φ)) := by rw [smul_mul_assoc, mul_assoc]
          _ = p ^ m • (φ ^ m * (p • (φ * N))) := by rw [hrel]
          _ = (p ^ m * p) • ((φ ^ m * φ) * N) := by rw [mul_smul_comm, smul_smul, mul_assoc]
          _ = p ^ (m + 1) • (φ ^ (m + 1) * N) := by rw [← pow_succ, ← pow_succ]
    refine ⟨fun k ↦ ⟨hpowL k, hpowR k⟩, ?_, ?_⟩
    · intro v hv
      have := congrArg (fun f : Module.End R D ↦ f v) hrel
      simpa [Module.End.mul_apply, hv] using this
    · intro hpinj v hv
      have := congrArg (fun f : Module.End R D ↦ f v) hrel
      simp only [Module.End.mul_apply, LinearMap.smul_apply, hv, map_zero] at this
      exact hpinj _ this.symm
  · intro K D _ _ _ _ p φ N hp hrel
    have heig : ∀ (lam : K) (v : D), φ v = lam • v → φ (N v) = (lam / p) • N v := by
      intro lam v hv
      have h := congrArg (fun f : Module.End K D ↦ f v) hrel
      simp only [Module.End.mul_apply, LinearMap.smul_apply, hv, map_smul] at h
      have : p • φ (N v) = lam • N v := h.symm
      calc φ (N v) = p⁻¹ • (p • φ (N v)) := by rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
        _ = p⁻¹ • (lam • N v) := by rw [this]
        _ = (lam / p) • N v := by rw [smul_smul, div_eq_inv_mul]
    refine ⟨heig, fun hnoroot lam v hlam hv ↦ ?_⟩
    have heig_pow : ∀ k : ℕ, φ ((N ^ k) v) = (lam / p ^ k) • (N ^ k) v := by
      intro k; induction k with
      | zero => simpa using hv
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, heig _ _ ih, div_div, ← pow_succ]
    by_contra hall
    push Not at hall
    have hdist : Function.Injective (fun k : ℕ ↦ lam / p ^ k) := by
      intro i j hij
      have hi : p ^ i ≠ 0 := pow_ne_zero i hp
      have hj : p ^ j ≠ 0 := pow_ne_zero j hp
      rw [div_eq_div_iff hi hj] at hij
      have hpij : p ^ j = p ^ i := mul_left_cancel₀ hlam hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : p ^ (j - i) = 1 := by
          have : p ^ i * p ^ (j - i) = p ^ i * 1 := by
            rw [← pow_add, show i + (j - i) = j by omega, hpij, mul_one]
          exact mul_left_cancel₀ hi this
        exact hnoroot (j - i) (by omega) h1
      · have h1 : p ^ (i - j) = 1 := by
          have : p ^ j * p ^ (i - j) = p ^ j * 1 := by
            rw [← pow_add, show j + (i - j) = i by omega, ← hpij, mul_one]
          exact mul_left_cancel₀ hj this
        exact hnoroot (i - j) (by omega) h1
    have hli_f : ∀ s : Finset ℕ, LinearIndependent K (fun k : s ↦ (N ^ (k : ℕ)) v) := by
        intro s
        induction s using Finset.strongInduction with
        | H s ih =>
          rw [Fintype.linearIndependent_iff]
          intro g hg
          by_cases hne_s : s.Nonempty
          · obtain ⟨i₀, hi₀⟩ := hne_s
            have hlin : (∑ k : s, g k • (lam / p ^ (k : ℕ)) • (N ^ (k : ℕ)) v) = 0 := by
              have hφ := congrArg φ hg
              rw [map_sum, map_zero] at hφ
              convert hφ using 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [map_smul, heig_pow]
            have hdiff : (∑ k : s, (g k * (lam / p ^ (k : ℕ) - lam / p ^ i₀)) • (N ^ (k : ℕ)) v) = 0 := by
              calc (∑ k : s, (g k * (lam / p ^ (k : ℕ) - lam / p ^ i₀)) • (N ^ (k : ℕ)) v)
                  = (∑ k : s, g k • (lam / p ^ (k : ℕ)) • (N ^ (k : ℕ)) v) -
                    (lam / p ^ i₀) • (∑ k : s, g k • (N ^ (k : ℕ)) v) := by
                      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl fun k _ ↦ ?_
                      rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring
                _ = 0 := by rw [hlin, hg, smul_zero, sub_self]
            let s' := s.erase i₀
            have hs'_sub : s' ⊂ s := Finset.erase_ssubset hi₀
            have hli' := Fintype.linearIndependent_iff.mp (ih s' hs'_sub)
            have hsum' : (∑ k : s', (g ⟨k.1, Finset.mem_of_mem_erase k.2⟩ *
                (lam / p ^ k.1 - lam / p ^ i₀)) • (N ^ k.1) v) = 0 := by
              have := hdiff
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨i₀, hi₀⟩)] at this
              simp only [sub_self, mul_zero, zero_smul, zero_add] at this
              rw [← this]
              refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_of_mem_erase k.2⟩) ?_ ?_ ?_ ?_
              · intro k _
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                intro heq
                exact (Finset.ne_of_mem_erase k.2) (congrArg Subtype.val heq)
              · intro a _ b _ hab
                exact Subtype.ext (congrArg (Subtype.val : s → ℕ) hab)
              · intro b hb
                have hne' : b.1 ≠ i₀ := fun heq ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext heq)
                exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hne', b.2⟩⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            have hg_other : ∀ k : s, k.1 ≠ i₀ → g k = 0 := by
              intro ⟨k, hk⟩ hk_ne
              have hk' : k ∈ s' := Finset.mem_erase.mpr ⟨hk_ne, hk⟩
              have hz := hli' (fun j : s' ↦ g ⟨j.1, Finset.mem_of_mem_erase j.2⟩ *
                (lam / p ^ j.1 - lam / p ^ i₀)) hsum' ⟨k, hk'⟩
              have hne_eig : lam / p ^ k - lam / p ^ i₀ ≠ 0 :=
                sub_ne_zero.mpr (fun heq ↦ hk_ne (hdist heq))
              exact (mul_eq_zero.mp hz).resolve_right hne_eig
            have hg_i0 : g ⟨i₀, hi₀⟩ = 0 := by
              have := hg
              rw [Finset.sum_eq_single ⟨i₀, hi₀⟩] at this
              · exact (smul_eq_zero.mp this).resolve_right (hall i₀)
              · intro k _ hk_ne
                have hk_val : k.1 ≠ i₀ := fun heq ↦ hk_ne (Subtype.ext heq)
                rw [hg_other k hk_val, zero_smul]
              · intro habs; exact absurd (Finset.mem_univ _) habs
            intro k
            by_cases h : k.1 = i₀
            · have : k = ⟨i₀, hi₀⟩ := Subtype.ext h
              rw [this]; exact hg_i0
            · exact hg_other k h
          · intro k; exact absurd ⟨k.1, k.2⟩ hne_s
    have hcard := (hli_f (Finset.range (Module.finrank K D + 1))).fintype_card_le_finrank
    rw [Fintype.card_coe, Finset.card_range] at hcard
    omega
