import OMAStatements.S_oeis_a167509

namespace OMA.P_oeis_a167509
open OMA.S_oeis_a167509

theorem small_ok : ∀ k < 1000, 0 < k → (french k).Nodup → (french k).length ≤ 9 := by
  decide +kernel

theorem big (k : ℕ) (hk : 1000 ≤ k) : ¬ (french k).Nodup := by
  intro h
  have hm : ¬ mille.Nodup := by decide
  apply hm
  have h0 : k / 1000 ≠ 0 := by omega
  unfold french at h
  rw [if_neg h0] at h
  split_ifs at h
  · exact (List.nodup_append.mp h).1
  · exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

end OMA.P_oeis_a167509

open OMA.P_oeis_a167509 in
open OMA.S_oeis_a167509 in
theorem OMA.solution : type_of% @OMA.S_oeis_a167509.main := by
  intro n hn k ⟨⟨hk0, _, hc⟩, _⟩
  unfold numLetters at hc
  by_cases hnd : (french k).Nodup
  · exfalso
    rcases lt_or_ge k 1000 with h | h
    · have := small_ok k h hk0 hnd
      rw [List.toFinset_card_of_nodup hnd] at hc
      omega
    · exact big k h hnd
  · have hcard := (french k).toFinset_card_le.lt_of_ne (fun e =>
      hnd ((Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦french k⟧)).1 e))
    omega

-- The statement statements/oeis-a167509.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
