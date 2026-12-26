import OMAStatements.S_mo_208318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208318.main := by
  intro S hprime heven
  dsimp only
  have hsqf : Squarefree (∏ p ∈ S, p) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hpS : p ∈ S := by
      have hd : p ∣ ∏ q ∈ S, q := dvd_trans (dvd_mul_left p p) hdvd
      rw [hp.prime.dvd_finsetProd_iff] at hd
      obtain ⟨q, hqS, hq⟩ := hd
      have heq := ((hprime q hqS).eq_one_or_self_of_dvd p hq).resolve_left hp.ne_one
      exact heq ▸ hqS
    rw [← Finset.mul_prod_erase S _ hpS] at hdvd
    have hrem : p ∣ ∏ q ∈ S.erase p, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    rw [hp.prime.dvd_finsetProd_iff] at hrem
    obtain ⟨q, hqE, hq⟩ := hrem
    have hqS := Finset.mem_of_mem_erase hqE
    have heq := ((hprime q hqS).eq_one_or_self_of_dvd p hq).resolve_left hp.ne_one
    exact (Finset.notMem_erase p S) (heq ▸ hqE)
  refine ⟨hsqf, ?_, ?_⟩
  · constructor
    · intro h1
      by_contra hne
      obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hpS
      rw [h1] at hd
      have := (hprime p hpS).two_le
      have := Nat.le_of_dvd Nat.zero_lt_one hd
      omega
    · rintro rfl; simp
  · intro hne
    obtain ⟨k, hk⟩ := heven
    have hpos : 0 < S.card := hne.card_pos
    have h2 : 1 < S.card := by omega
    obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp h2
    have hpair : p * q ∣ ∏ r ∈ S, r := by
      rw [← Finset.mul_prod_erase S _ hpS,
        ← Finset.mul_prod_erase (S.erase p) _ (Finset.mem_erase.mpr ⟨hpq.symm, hqS⟩)]
      exact ⟨∏ r ∈ (S.erase p).erase q, r, by ring⟩
    have hD_pos : 0 < ∏ r ∈ S, r := Finset.prod_pos fun r hr ↦ (hprime r hr).pos
    have h6 : 6 ≤ p * q := by
      have hp2 := (hprime p hpS).two_le
      have hq2 := (hprime q hqS).two_le
      rcases lt_or_gt_of_ne hpq with h | h <;> nlinarith
    exact le_trans h6 (Nat.le_of_dvd hD_pos hpair)
