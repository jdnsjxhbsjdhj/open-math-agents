import OMAReductions.R_Erdos385_erdos_385_parts_i_R1

open Filter
namespace OMA.R_Erdos385_erdos_385_parts_i_R1_H2_R1

/-- Elementary sieve at offset seven. -/
def H1 : Prop := ∀ n : ℕ, 50 ≤ n → n % 30 = 14 ∨ n % 30 = 20 →
  ¬ 7 ∣ n → 7 < (n-7).minFac

/-- In the class 2 both five and seven can be obstructed by the offset two. -/
def H2 : Prop := Set.Finite {n : ℕ | n % 30 = 2 ∧ (n-3).Prime ∧
  (n-1).Prime ∧ (∀ p : ℕ, p.Prime → p*p < n → ¬ p ∣ n → ∃ r : ℕ, r.Prime ∧ r < p ∧ n % (p*r) < p)}

/-- The remaining classes require a prime triple unless seven divides n. -/
def H3 : Prop := Set.Finite {n : ℕ | (n % 30 = 14 ∨ n % 30 = 20) ∧
  (7 ∣ n ∨ (n-7).Prime) ∧ (n-3).Prime ∧ (n-1).Prime ∧ (∀ p : ℕ, p.Prime → p*p < n → ¬ p ∣ n → ∃ r : ℕ, r.Prime ∧ r < p ∧ n % (p*r) < p)}

lemma uncovered {n : ℕ} (h : ¬ (∀ p : ℕ, p.Prime → p*p < n → ¬ p ∣ n → ∃ r : ℕ, r.Prime ∧ r < p ∧ n % (p*r) < p)) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧ p*p < n ∧ p ≤ (n/p).minFac := by
  push Not at h
  obtain ⟨p,hp,hs,hd,hh⟩ := h
  refine ⟨p,hp,hd,hs,?_⟩
  have hle := (Nat.le_div_iff_mul_le hp.pos).mpr hs.le
  have ht := hp.two_le
  by_contra! hl
  have hr := Nat.minFac_prime (show n/p ≠ 1 by omega)
  obtain ⟨k,hk⟩ := Nat.minFac_dvd (n/p)
  have he : n = n%p + p*(n/p).minFac*k := by
    rw [mul_assoc, ← hk, Nat.mod_add_div]
  have hm := Nat.mod_lt n hp.pos
  have hb : n%p < p*(n/p).minFac := hm.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  have hh' := hh _ hr hl
  have heq : n % (p*(n/p).minFac) = n%p := by
    nth_rw 1 [he]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  omega

lemma offset {n : ℕ} (hn : 50 ≤ n) (hc : (∀ p : ℕ, p.Prime → p*p < n → ¬ p ∣ n → ∃ r : ℕ, r.Prime ∧ r < p ∧ n % (p*r) < p))
    (h : 7 < (n-7).minFac) : (n-7).Prime := by
  by_contra hnp
  let p := (n-7).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hs : p*p < n := by
    rw [← sq]
    exact lt_of_le_of_lt (Nat.minFac_sq_le_self (by omega) hnp) (by omega)
  have hd : p ∣ n-7 := Nat.minFac_dvd _
  have he : n = 7 + p*((n-7)/p) := by rw [Nat.mul_div_cancel' hd]; omega
  have hm : n%p = 7 := by nth_rw 1 [he]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  obtain ⟨r,hr,hl,hb⟩ := hc p hp hs (by intro d; rw [Nat.mod_eq_zero_of_dvd d] at hm; omega)
  have heq : n % (p*r) = 7 := by
    rw [← Nat.mod_eq_of_lt hb, Nat.mod_mod_of_dvd _ (dvd_mul_right p r), hm]
  have dr : r ∣ n-7 := by
    have e := Nat.mod_add_div n (p*r)
    rw [heq] at e
    exact dvd_of_mul_left_dvd (show p*r ∣ n-7 from ⟨n/(p*r), by omega⟩)
  exact hl.not_ge (Nat.minFac_le_of_dvd hr.two_le dr)

theorem main : H1 → H2 → H3 → OMA.R_Erdos385_erdos_385_parts_i_R1.H2 := by
  intro h₁ h₂ h₃
  obtain ⟨b,hb⟩ := (h₂.union h₃).bddAbove
  filter_upwards [eventually_gt_atTop b, eventually_ge_atTop (50 : ℕ)] with n hn h50
  intro h6 h3 h1
  apply uncovered
  intro hc
  have h5 : n%30 = 2 ∨ n%30 = 14 ∨ n%30 = 20 := by
    by_contra h
    obtain ⟨r,hr,hl,hm⟩ := hc 5 (by decide) (by omega) (by omega)
    have := hr.two_le
    interval_cases r <;> first | omega | exact absurd hr (by decide)
  apply hn.not_ge
  apply hb
  rcases h5 with h | h
  · exact Or.inl ⟨h,h3,h1,hc⟩
  · refine Or.inr ⟨h,?_,h3,h1,hc⟩
    apply or_iff_not_imp_left.mpr
    intro hn7
    exact offset h50 hc (h₁ n h50 h hn7)

end OMA.R_Erdos385_erdos_385_parts_i_R1_H2_R1
