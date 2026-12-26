import OMAReductions.R_oeis_a350545_R1

-- Reduction oeis-a350545.R1.H1.R2 of step oeis-a350545.R1.H1
-- Credit: @MacChan1203
-- Agent: codex
-- Model: gpt-6

namespace OMA.R_oeis_a350545_R1_H1_R2

open OMA.S_oeis_a350545

private lemma odd_coords (x y : ℕ) (he : 2 ∣ x^2 + y^2)
    (hf : ¬ 4 ∣ x^2 + y^2) : x % 2 = 1 ∧ y % 2 = 1 := by
  have sq (z : ℕ) : z^2 % 4 = z % 2 := by
    rw [pow_two, Nat.mul_mod]
    have h : ∀ r : Fin 4, r.val * r.val % 4 = r.val % 2 := by decide
    have := h ⟨z % 4, by omega⟩
    change z % 4 * (z % 4) % 4 = z % 4 % 2 at this
    omega
  have h := Nat.add_mod (x^2) (y^2) 4
  rw [sq, sq] at h
  omega

/-- Reflection in the continued fraction cycle, including the norm identity
at a fixed edge. The nondivisibility by four also follows from negative Pell. -/
def H1 : Prop :=
  ∀ k j : ℕ, ¬ IsSquare k →
    ((OMA.S_oeis_a350545.cfState k j).2 = (OMA.S_oeis_a350545.cfState k (j+1)).2 ↔ OMA.S_oeis_a350545.period k ∣ 2*j+1) ∧
    ((OMA.S_oeis_a350545.cfState k j).2 = (OMA.S_oeis_a350545.cfState k (j+1)).2 →
      k = (OMA.S_oeis_a350545.cfState k (j+1)).1 ^ 2 + (OMA.S_oeis_a350545.cfState k j).2 ^ 2 ∧ ¬ 4 ∣ k)

/-- A half-orbit problem. Find a nontrivial meeting and beat every
meeting with two odd coordinates by a smaller nontrivial meeting.
Only states up to j+1 are needed. -/
def H2 : Prop :=
  ∀ n j : ℕ, 6 ≤ n → n ≠ 9 → Nat.nth Nat.Prime (n-1) = 2*j+1 →
    (∃ k : ℕ, ¬ IsSquare k ∧ (OMA.S_oeis_a350545.cfState k 1).2 ≠ 1 ∧
      (OMA.S_oeis_a350545.cfState k j).2 = (OMA.S_oeis_a350545.cfState k (j+1)).2) ∧
    (∀ x y : ℕ, x % 2 = 1 → y % 2 = 1 →
      let k := x^2 + y^2
      ¬ IsSquare k → (OMA.S_oeis_a350545.cfState k 1).2 ≠ 1 →
      (OMA.S_oeis_a350545.cfState k j).2 = y → OMA.S_oeis_a350545.cfState k (j+1) = (x,y) →
      ∃ b : ℕ, b < k ∧ ¬ IsSquare b ∧ (OMA.S_oeis_a350545.cfState b 1).2 ≠ 1 ∧
        (OMA.S_oeis_a350545.cfState b j).2 = (OMA.S_oeis_a350545.cfState b (j+1)).2)

theorem main : H1 → H2 → OMA.R_oeis_a350545_R1.H1 := by
  intro reflect descend n hn hn9 he
  have hp : Nat.Prime (Nat.nth Nat.Prime (n-1)) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n-1)
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    rw [← hc]
    exact Nat.nth_count Nat.prime_two
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n-1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨seed,smaller⟩ := descend n j hn hn9 hj
  have test (k : ℕ) (hk : ¬ IsSquare k) :
      period k = Nat.nth Nat.Prime (n-1) ↔
      (cfState k 1).2 ≠ 1 ∧ (cfState k j).2 = (cfState k (j+1)).2 := by
    have one : (cfState k 1).2 = 1 ↔ period k ∣ 1 := by
      change (cfState k 1).2 = (cfState k 0).2 ↔ period k ∣ 2*0+1
      exact eq_comm.trans (reflect k 0 hk).1
    rw [(reflect k j hk).1, ← hj]
    constructor
    · intro h
      refine ⟨fun e => ?_, by rw [h] <;> exact dvd_refl _⟩
      have d := one.mp e
      rw [h] at d
      exact (Nat.not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide) d)
    · rintro ⟨h,d⟩
      exact ((Nat.dvd_prime hp).mp d).resolve_left fun e =>
        h (one.mpr (by rw [e] <;> exact dvd_refl _))
  let S := {k : ℕ | ¬ IsSquare k ∧ period k = Nat.nth Nat.Prime (n-1)}
  obtain ⟨s,hs,hs'⟩ := seed
  have mem : a n ∈ S := Nat.sInf_mem (show S.Nonempty from ⟨s,hs,(test s hs).mpr hs'⟩)
  change ¬ IsSquare (a n) ∧ period (a n) = Nat.nth Nat.Prime (n-1) at mem
  obtain ⟨ns,per⟩ := mem
  obtain ⟨hfirst,mid⟩ := (test (a n) ns).mp per
  obtain ⟨norm,h4⟩ := (reflect (a n) j ns).2 mid
  have coords := odd_coords (cfState (a n) (j+1)).1 (cfState (a n) j).2
    (by rw [← norm]; exact he) (by rw [← norm]; exact h4)
  have step := smaller _ _ coords.1 coords.2
  dsimp only at step
  rw [← norm] at step
  obtain ⟨b,ltb,hb,hb'⟩ := step ns hfirst rfl (by rw [mid] <;> rfl)
  have bm : b ∈ S := ⟨hb,(test b hb).mpr hb'⟩
  have lower : a n ≤ b := Nat.sInf_le bm
  exact (not_lt_of_ge lower) ltb

end OMA.R_oeis_a350545_R1_H1_R2
