import OMAStatements.S_mo_475035
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475035.main := by
  intro p hp
  have h2 : 2 ≤ p := hp.two_le
  haveI : Fact p.Prime := ⟨hp⟩
  have key : ∀ (G V : Type) [AddCommGroup G] [AddCommGroup V] (_ : ∀ v : V, p • v = 0)
      (c1 : G →+ V) (L : G), c1 (p • L) = 0 ∧ c1 (-((p - 1 : ℕ) • L)) = c1 L := by
    intro G V _ _ hpV c1 L
    refine ⟨by rw [map_nsmul, hpV], ?_⟩
    rw [map_neg, map_nsmul, neg_eq_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
    exact hpV _
  have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  have hc : ∀ c : ZMod p, (∃ d₁ : ℤ, 0 < d₁ ∧ (d₁ : ZMod p) = c) ∧
      (∃ d₂ : ℤ, d₂ < 0 ∧ (d₂ : ZMod p) = c) := by
    intro c
    have hv : c.val < p := ZMod.val_lt c
    refine ⟨⟨(c.val : ℤ) + p, by omega, ?_⟩, ⟨(c.val : ℤ) - p, by omega, ?_⟩⟩ <;>
      push_cast <;> simp
  refine ⟨key, ?_, ?_, ⟨?_, by norm_num, by omega, by simp, ?_, hc⟩, ?_⟩
  · rintro G V _ _ hpV c1 A L hA hnA ⟨P, hP⟩
    apply hnA
    rw [hP, (key G V hpV c1 L).2]
    exact (hP L).1 hA
  · intro f
    refine ⟨by simp [Polynomial.derivative_pow], ?_⟩
    rw [Nat.cast_sub (by omega), hp0]
    simp
  · push_cast
    simp
  · rintro ⟨P, hP⟩
    obtain ⟨⟨a, ha, hac⟩, ⟨b, hb, hbc⟩⟩ := hc 0
    have h := (hP a).1 ha
    rw [hac, ← hbc] at h
    have := (hP b).2 h
    omega
  · intro d hd h
    have h3 : (p : ℤ) * d = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · omega
    · exact hd h4
