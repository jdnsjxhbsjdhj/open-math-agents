import OMAReductions.R_oeis_a280745_R1
import Mathlib

open OMA.S_oeis_a280745

theorem OMA.solution : OMA.R_oeis_a280745_R1.H1 := by
  intro a ha k hk hprime hc
  have hright : ¬ a k ∣ a (k + 1) := hprime.coprime_iff_not_dvd.mp hc
  have hnext : a (k + 1) ≠ 0 := fun h => hright (h ▸ dvd_zero (a k))
  let cs : Set ℕ := {v | ∃ f, Valid f ∧ (∀ i, 1 ≤ i → i < k + 1 → f i = a i) ∧ f (k + 1) = v}
  have hmin : a (k + 1) = sInf cs := ha (k + 1) (by omega)
  have hne : cs.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hnext (by simpa [h] using hmin)
  obtain ⟨f, ⟨hpos, hinj, hrun⟩, hpre, hfn⟩ := hmin.symm ▸ Nat.sInf_mem hne
  have hprev : f (k - 1) = a (k - 1) := hpre _ (by omega) (by omega)
  have hk' : f k = a k := hpre _ (by omega) (by omega)
  have hdiv : a k ∣ a (k - 1) := by
    have h := hrun k (by omega) (a k) hprime (hk'.symm ▸ dvd_refl _)
    rw [if_neg (by omega), hprev, hfn] at h
    exact (Xor.or h).resolve_right hright
  have hpos' : 0 < a (k - 1) := hprev ▸ hpos _ (by omega)
  have hd : a (k - 1) ≠ a k := by
    intro e
    have he := hinj (k - 1) k (by omega) (by omega) (by rw [hprev, hk', e])
    omega
  obtain ⟨j, hj⟩ := hdiv
  have hj0 : j ≠ 0 := by
    intro e
    exact (ne_of_gt hpos') (by simpa [e] using hj)
  have hj1 : j ≠ 1 := by
    intro e
    exact hd (by simpa [e] using hj)
  exact ⟨j, by omega, hj.trans (Nat.mul_comm _ _)⟩
