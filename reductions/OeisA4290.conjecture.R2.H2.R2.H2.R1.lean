import OMAReductions.R_OeisA4290_conjecture_R2_H2_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

-- Reduction OeisA4290.conjecture.R2.H2.R2.H2.R1 of step OeisA4290.conjecture.R2.H2.R2.H2
-- Credit: @albertpotter2300

namespace OMA.R_OeisA4290_conjecture_R2_H2_R2_H2_R1

/-- `Set.InjOn` of `i ↦ (10 : ZMod c)^i` on `range (9*k - e)` forces `9*k - e < c`
because `c ≥ 2` and `10^i ≠ 0` in `ZMod c` under `Nat.Coprime c 10`. -/
private lemma card_lt_c {k c e : ℕ} (hk : 0 < k) (hc : 0 < c) (hcop : Nat.Coprime c 10)
    (he : e ≤ 3)
    (hinj : Set.InjOn (fun i : ℕ => (10 : ZMod c) ^ i) (Finset.range (9 * k - e) : Set ℕ)) :
    9 * k - e < c := by
  have : NeZero c := ⟨hc.ne'⟩
  have hD_card : (Finset.range (9 * k - e)).card = 9 * k - e := Finset.card_range _
  have hD_ge6 : 6 ≤ 9 * k - e := by omega
  have h_le_c : 9 * k - e ≤ c := by
    have hcard := Finset.card_le_card_of_injOn
      (f := fun i : ℕ => (10 : ZMod c) ^ i)
      (s := Finset.range (9 * k - e))
      (t := (Finset.univ : Finset (ZMod c)))
      (fun _ _ => Finset.mem_univ _)
      (by simpa using hinj)
    simpa [hD_card, ZMod.card c] using hcard
  have hc2 : 2 ≤ c := by omega
  have hne_zero : ∀ i : ℕ, (10 : ZMod c) ^ i ≠ 0 := by
    intro i hi
    have hcast : ((10 ^ i : ℕ) : ZMod c) = 0 := by simpa using hi
    have hdvd : c ∣ 10 ^ i := (ZMod.natCast_eq_zero_iff (10 ^ i) c).mp hcast
    have hcop_pow : Nat.Coprime c (10 ^ i) := hcop.pow_right i
    have hc1 : c ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl c) hdvd
      rwa [hcop_pow.gcd_eq_one] at this
    have : c ≤ 1 := Nat.le_of_dvd (by decide) hc1
    omega
  have hcard_lt : (Finset.range (9 * k - e)).card ≤
      ((Finset.univ : Finset (ZMod c)).erase 0).card :=
    Finset.card_le_card_of_injOn
      (f := fun i : ℕ => (10 : ZMod c) ^ i)
      (fun i _ => Finset.mem_erase.mpr ⟨hne_zero i, Finset.mem_univ _⟩)
      (by simpa using hinj)
  have herase : ((Finset.univ : Finset (ZMod c)).erase 0).card = c - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card c]
  omega

/-- Eliminates `k = 1` for all `e ≤ 3` and `(k, e) = (2, 3)`. -/
private lemma two_le_k {k c e : ℕ} (hk : 0 < k) (he : e ≤ 3)
    (hbound : 2 ^ e * c < 10 ^ k - 1) (hcard : 9 * k - e < c) :
    2 ≤ k ∧ (e = 3 → 3 ≤ k) := by
  constructor
  · by_contra h
    have hk1 : k = 1 := by omega
    subst hk1
    interval_cases e <;> norm_num at hbound hcard <;> omega
  · intro he3
    subst he3
    by_contra h
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl <;> norm_num at hbound hcard <;> omega

/-- Case `e = 0`, with `2 ≤ k` and `9 * k < c` unconditionally established. -/
def H1 : Prop := by
  classical
  exact ∀ k c : ℕ, 2 ≤ k → 9 * k < c → Nat.Coprime c 10 →
    c < 10 ^ k - 1 →
    (∀ t : ℕ, 0 < t → t < 9 * k → ¬ 9 * c ∣ 10 ^ t - 1) →
    let D := Finset.range (9 * k)
    let R := fun S : Finset ℕ => ((∑ i ∈ S, (10 : ℕ) ^ i : ℕ) : ZMod c)
    (∀ A B : Finset ℕ, A ⊆ D → B ⊆ D → Disjoint A B →
      (((A.powerset.filter fun S => S.Nonempty ∧ S ⊂ A).image R).card +
        (B.powerset.image fun T => -R T).card ≤ c)) →
    Set.InjOn (fun i : ℕ => (10 : ZMod c) ^ i) (D : Set ℕ) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊂ D ∧ c ∣ ∑ i ∈ S, 10 ^ i

/-- Case `1 ≤ e ≤ 3`, with `2 ≤ k`, `e = 3 → 3 ≤ k`, and `9 * k - e < c` unconditionally
established, and all `e = 0 → S ⊂ ...` proper-subset restrictions removed. -/
def H2 : Prop := by
  classical
  exact ∀ k c e : ℕ, 2 ≤ k → 1 ≤ e → e ≤ 3 → (e = 3 → 3 ≤ k) →
    9 * k - e < c → Nat.Coprime c 10 →
    2 ^ e * c < 10 ^ k - 1 →
    (∀ t : ℕ, 0 < t → t + e ≤ 9 * k → ¬ 9 * c ∣ 10 ^ t - 1) →
    let D := Finset.range (9 * k - e)
    let R := fun S : Finset ℕ => ((∑ i ∈ S, (10 : ℕ) ^ i : ℕ) : ZMod c)
    (∀ A B : Finset ℕ, A ⊆ D → B ⊆ D → Disjoint A B →
      (((A.powerset.filter fun S => S.Nonempty).image R).card +
        (B.powerset.image fun T => -R T).card ≤ c)) →
    Set.InjOn (fun i : ℕ => (10 : ZMod c) ^ i) (D : Set ℕ) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ D ∧ c ∣ ∑ i ∈ S, 10 ^ i

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R2_H2_R2.H2 := by
  classical
  intro h1 h2 k c e hk hc hcop he hbound hord D R hsum hinj
  dsimp only [D, R] at hsum hinj ⊢
  have hcard : 9 * k - e < c := card_lt_c hk hc hcop he hinj
  have ⟨hk2, hk3⟩ := two_le_k hk he hbound hcard
  by_cases he0 : e = 0
  · subst he0
    have hres := h1 k c hk2 (by simpa using hcard) hcop (by simpa using hbound)
      (fun t ht htlt => hord t ht (by omega) (fun _ => htlt))
      (fun A B hA hB hdisj => by
        simpa using hsum A B (by simpa using hA) (by simpa using hB) hdisj)
      (by simpa using hinj)
    rcases hres with ⟨S, hSne, hSss, hdvd⟩
    exact ⟨S, hSne, by simpa using hSss.subset, fun _ => by simpa using hSss, hdvd⟩
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
    have hres := h2 k c e hk2 he1 he hk3 hcard hcop hbound
      (fun t ht htle => hord t ht htle (fun h => (he0 h).elim))
      (fun A B hA hB hdisj => by
        have := hsum A B hA hB hdisj
        simpa [he0] using this)
      hinj
    rcases hres with ⟨S, hSne, hSsub, hdvd⟩
    exact ⟨S, hSne, hSsub, fun h => (he0 h).elim, hdvd⟩

end OMA.R_OeisA4290_conjecture_R2_H2_R2_H2_R1
