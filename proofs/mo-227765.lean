import OMAStatements.S_mo_227765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227765.main := by
  intro n H V hH hV
  have hA : 0 < H ^ n := pow_pos hH n
  refine ⟨?_, ?_⟩
  · intro M _ v h hv hh hle hent hinf
    have ha : ∀ g, h g ^ n ≤ H ^ n := fun g => pow_le_pow_left₀ (hh g) (hle g) n
    have hVv : ∀ g, V ≤ v g := by
      intro g
      have h1 := mul_le_mul_of_nonneg_right (ha g) (hv g)
      exact le_of_mul_le_mul_left ((hent g).trans h1) hA
    have hs : sInf (Set.range v) = V := by
      refine le_antisymm hinf (le_csInf (Set.range_nonempty v) ?_)
      rintro _ ⟨g, rfl⟩
      exact hVv g
    have hdef : ∀ g, (H ^ n - h g ^ n) * V ≤ H ^ n * (v g - V) := by
      intro g
      have h1 := mul_nonneg (sub_nonneg.2 (ha g)) (sub_nonneg.2 (hVv g))
      have h2 := hent g
      linarith
    refine ⟨hs, hdef, ?_, ?_⟩
    · intro ε hε
      have hδ : 0 < min ε (ε * V / H ^ n) := lt_min hε (by positivity)
      obtain ⟨_, ⟨g, rfl⟩, hg⟩ := exists_lt_of_csInf_lt (Set.range_nonempty v)
        (show sInf (Set.range v) < V + min ε (ε * V / H ^ n) by linarith)
      refine ⟨g, by linarith [min_le_left ε (ε * V / H ^ n)], ?_⟩
      have h1 : v g - V < ε * V / H ^ n := by
        linarith [min_le_right ε (ε * V / H ^ n)]
      rw [lt_div_iff₀ hA] at h1
      have h2 := hdef g
      have h3 : (H ^ n - h g ^ n) * V < ε * V := by linarith
      have h4 := lt_of_mul_lt_mul_right h3 hV.le
      linarith
    · intro hr g
      rw [hs]
      refine lt_of_le_of_ne (hVv g) ?_
      intro he
      have h2 := hent g
      rw [← he] at h2
      exact hr g (le_antisymm (ha g) (le_of_mul_le_mul_right h2 hV)) he.symm
  · refine ⟨fun t => V + t.1, ?_, ?_⟩
    · have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
      refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.range_nonempty _) ?_ ?_
      · rintro _ ⟨t, rfl⟩
        have := t.2
        dsimp only
        linarith
      · intro w hw
        refine ⟨_, ⟨⟨(w - V) / 2, by linarith⟩, rfl⟩, ?_⟩
        dsimp only
        linarith
    · intro t
      have := t.2
      exact mul_lt_mul_of_pos_left (by linarith) hA
