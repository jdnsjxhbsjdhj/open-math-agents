import OMAReductions.R_mse_2615963_R3_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1

open Finset

private theorem top_conditions {b l r : ℕ} {d m : ℤ}
    (hl : 5 ≤ l) (lr : l < r) (hb : 0 < b) (hr : r.Prime) (hp : l.Prime)
    (hB : (b : ℤ) = d * l + m * ((r : ℤ) - 1))
    (hQ : d * (l : ℤ) ^ 2 - 1 = m * ((r : ℤ) - 1) * ((r : ℤ) - l))
    (hL : ((l-1) ∣ ((b*l*r)-1) ∧ ¬ ((l+1) ∣ ((b*l*r)-1)) ∧ Int.ModEq (l : ℤ) (((b*l*r)/l : ℕ) : ℤ) 1) ∨
      ((l+1) ∣ ((b*l*r)-1) ∧ ¬ ((l-1) ∣ ((b*l*r)-1)) ∧ Int.ModEq (l : ℤ) (((b*l*r)/l : ℕ) : ℤ) (-1))) (hR : ((r-1) ∣ ((b*l*r)-1) ∧ ¬ ((r+1) ∣ ((b*l*r)-1)) ∧ Int.ModEq (r : ℤ) (((b*l*r)/r : ℕ) : ℤ) 1) ∨
      ((r+1) ∣ ((b*l*r)-1) ∧ ¬ ((r-1) ∣ ((b*l*r)-1)) ∧ Int.ModEq (r : ℤ) (((b*l*r)/r : ℕ) : ℤ) (-1))) :
    (r * (r - 1)) ∣ (b * l - 1) ∧ (l*(l+1)) ∣ (b*r+1) ∧
      ¬ ((l - 1) ∣ (b*l*r - 1)) ∧ ¬ ((r + 1) ∣ (b*l*r - 1)) := by
  have hlz : (5 : ℤ) ≤ l := by exact_mod_cast hl
  have hlrz : (l : ℤ) < r := by exact_mod_cast lr
  have hlp := hp.pos
  have hrp := hr.pos
  have hbl : 1 ≤ b*l := Nat.succ_le_of_lt (Nat.mul_pos hb hlp)
  have hn : 1 ≤ b*l*r := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hb hlp) hrp)
  have heR : (b : ℤ)*l-1 = (r : ℤ)*((r : ℤ)-1)*m := by
    linear_combination (l : ℤ) * hB + hQ
  have heL : (b : ℤ)*r+1 = (l : ℤ)*((b : ℤ)+d*r) := by
    linear_combination ((r : ℤ)-l) * hB - hQ
  have rdiv : (r*(r-1)) ∣ (b*l-1) := by
    apply Int.natCast_dvd_natCast.mp
    push_cast [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub hbl]
    exact ⟨m, heR⟩
  have hquoL : b*l*r/l = b*r := by
    rw [show b*l*r = l*(b*r) by ring, Nat.mul_div_cancel_left _ hlp]
  have hquoR : b*l*r/r = b*l := Nat.mul_div_cancel _ hrp
  have hLp : (l+1) ∣ (b*l*r-1) ∧ ¬ ((l-1) ∣ (b*l*r-1)) := by
    rcases hL with ⟨_, _, h⟩ | ⟨a, b, _⟩
    · rw [hquoL] at h
      have h' := h.symm.dvd
      push_cast at h'
      obtain ⟨k,hk⟩ := h'
      have hd : (l : ℤ) ∣ 2 :=
        ⟨(b : ℤ)+d*r-k, by linear_combination heL - hk⟩
      have := Int.le_of_dvd (by norm_num) hd
      omega
    · exact ⟨a,b⟩
  have hRn : ¬ ((r+1) ∣ (b*l*r-1)) := by
    rcases hR with ⟨_, h, _⟩ | ⟨_, _, h⟩
    · exact h
    · rw [hquoR] at h
      have h' := h.symm.dvd
      push_cast at h'
      obtain ⟨k,hk⟩ := h'
      have hd : (r : ℤ) ∣ 2 :=
        ⟨k-((r : ℤ)-1)*m, by linear_combination hk - heR⟩
      have := Int.le_of_dvd (by norm_num) hd
      omega
  have leftPeriod : ((l : ℤ)+1) ∣ (b : ℤ)*r+1 := by
    have hz := Int.natCast_dvd_natCast.mpr hLp.1
    push_cast [Nat.cast_sub hn] at hz
    obtain ⟨k,hk⟩ := hz
    exact ⟨(b : ℤ)*r-k, by linear_combination -hk⟩
  have together : ((l : ℤ)*((l : ℤ)+1)) ∣ (b : ℤ)*r+1 := by
    have hc : IsCoprime (l : ℤ) ((l : ℤ)+1) := ⟨-1, 1, by ring⟩
    exact hc.mul_dvd ⟨(b : ℤ)+d*r, heL⟩ leftPeriod
  have ldiv : (l*(l+1)) ∣ (b*r+1) := by exact_mod_cast together
  exact ⟨rdiv, ldiv, hLp.2, hRn⟩

private theorem coprime_period {n t : ℕ} (hn : 0 < n) (h : t ∣ (n-1)) :
    n.Coprime t := by
  apply Nat.Coprime.of_dvd_right h
  simpa using Nat.coprime_self_sub_right (n := n) (m := 1) hn

private theorem odd_of_odd_dvd {n p : ℕ} (ho : Odd n) (hp : p ∣ n) : Odd p := by
  rw [Nat.odd_iff] at ho ⊢
  by_contra h
  have ht : 2 ∣ p := by omega
  have := ht.trans hp
  omega

def H1 : Prop :=
  ∀ (s : Finset ℕ) (left right : ℕ), 
    let b := ∏ p ∈ s, p
    (left.Prime ∧ 5 ≤ left ∧ 3 ≤ s.card ∧ (∀ p ∈ s, p.Prime ∧ Odd p ∧ p < left) ∧
    b.Coprime (left*(left+1)) ∧
    (∀ p ∈ s, (b*left).Coprime (p-1) ∨ (b*left).Coprime (p+1))) → left ≤ 37 → left < right →
    (right * (right - 1)) ∣ (b * left - 1) →
    (left * (left + 1)) ∣ (b * right + 1) →
    let n := b*left*right
    (∀ p ∈ s, Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) 1 ∨
      Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) (-1)) → False

def H2 : Prop :=
  ∀ n : ℕ, 100 ≤ n → Squarefree n → Odd n → 3 ∈ n.primeFactors →
    (∀ p ∈ n.primeFactors, ((p-1) ∣ (n-1) ∧ ¬ ((p+1) ∣ (n-1)) ∧ Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) 1) ∨
      ((p+1) ∣ (n-1) ∧ ¬ ((p-1) ∣ (n-1)) ∧ Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) (-1))) →
    101 ≤ n.primeFactors.card ∧
      (∀ p ∈ n.primeFactors, (p-1) ∣ n-1 → p = 3 ∨ p%12=11) ∧
      (∀ p ∈ n.primeFactors, ¬ ((p-1) ∣ n-1) → p%12=1)

def H3 : Prop :=
  ∀ (s : Finset ℕ) (left right : ℕ) (d : ℤ), 
    let b := ∏ p ∈ s, p
    (left.Prime ∧ 5 ≤ left ∧ 3 ≤ s.card ∧ (∀ p ∈ s, p.Prime ∧ Odd p ∧ p < left) ∧
    b.Coprime (left*(left+1)) ∧
    (∀ p ∈ s, (b*left).Coprime (p-1) ∨ (b*left).Coprime (p+1))) → 37 < left → left < right →
    s.card = 3 → 5 ∈ s → (∀ p ∈ s, 5 ≤ p) →
    0 < d → d * left < (b : ℤ) →
    d * (left : ℤ) * right - (b : ℤ) * ((right : ℤ) - left) = 1 →
    (right*(right-1)) ∣ (b*left-1) →
    (left*(left+1)) ∣ (b*right+1) →
    let n := b*left*right
    (∀ p ∈ s, Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) 1 ∨
      Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) (-1)) → False

def H4 : Prop :=
  ∀ (s : Finset ℕ) (left : ℕ), 
    let b := ∏ p ∈ s, p
    (left.Prime ∧ 5 ≤ left ∧ 3 ≤ s.card ∧ (∀ p ∈ s, p.Prime ∧ Odd p ∧ p < left) ∧
    b.Coprime (left*(left+1)) ∧
    (∀ p ∈ s, (b*left).Coprime (p-1) ∨ (b*left).Coprime (p+1))) → 37 < left →
    ∀ right ∈ (b * left - 1).primeFactors,
      left < right →
      (right * (right - 1)) ∣ (b * left - 1) →
      (left * (left + 1)) ∣ (b * right + 1) →
      let n := b * left * right
      ¬ ((left - 1) ∣ (n - 1)) → ¬ ((right + 1) ∣ (n - 1)) →
      (s.card = 3 → 5 ∉ s) →
      (3 ∈ s → 101 ≤ s.card + 2 ∧ left % 12 = 1 ∧ right % 12 = 11 ∧
        ∀ p ∈ s, p = 3 ∨ p % 12 = 1 ∨ p % 12 = 11) →
      (∀ p ∈ s, ((p-1) ∣ (n-1) ∧ ¬ ((p+1) ∣ (n-1)) ∧ Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) 1) ∨
      ((p+1) ∣ (n-1) ∧ ¬ ((p-1) ∣ (n-1)) ∧ Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) (-1))) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_2615963_R3_H2_R2_H2_R1.H2 := by
  intro small three five large b l r d m lp rp hl lr smaller hd hm hB hQ
  dsimp only
  intro sq odd many good
  let n := b*l*r
  have hn : 0 < n := Nat.pos_of_ne_zero sq.ne_zero
  have hbp : 0 < b := by
    by_contra! h
    have bz : b = 0 := by omega
    simp [n,bz] at hn
  have hbl : 0 < b*l := Nat.mul_pos hbp lp.pos
  have hbsq : Squarefree b := sq.squarefree_of_dvd ⟨l*r, by ring⟩
  let s := b.primeFactors
  have hs : (∏ p ∈ s, p) = b := Nat.prod_primeFactors_of_squarefree hbsq
  have nFactors : n.primeFactors = insert r (insert l s) := by
    rw [show n = b*l*r from rfl, Nat.primeFactors_mul hbl.ne' rp.ne_zero,
      Nat.primeFactors_mul hbp.ne' lp.ne_zero, lp.primeFactors, rp.primeFactors]
    ext p
    simp [s, or_left_comm]
  have hsize : 3 ≤ s.card := by
    have h := card_insert_le r (insert l s)
    have h' := card_insert_le l s
    rw [← nFactors] at h
    change 5 ≤ n.primeFactors.card at many
    omega
  let Good (n p : ℕ) : Prop :=
    ((p-1) ∣ (n-1) ∧ ¬ ((p+1) ∣ (n-1)) ∧ Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) 1) ∨
      ((p+1) ∣ (n-1) ∧ ¬ ((p-1) ∣ (n-1)) ∧ Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) (-1))
  have hL : Good n l := good l (by rw [nFactors]; simp)
  have hR : Good n r := good r (by rw [nFactors]; simp)
  obtain ⟨rdiv, ldiv, lex, rex⟩ := top_conditions hl lr hbp rp lp hB hQ hL hR
  have hsmall : ∀ p ∈ s, Good n p := by
    intro p hp
    exact good p (by rw [nFactors]; exact mem_insert_of_mem (mem_insert_of_mem hp))
  have hbCop : b.Coprime (l*(l+1)) := by
    apply Nat.Coprime.of_dvd_right ldiv
    simp
  have hpref : l.Prime ∧ 5 ≤ l ∧ 3 ≤ s.card ∧ (∀ p ∈ s, p.Prime ∧ Odd p ∧ p < l) ∧
    (∏ p ∈ s, p).Coprime (l*(l+1)) ∧
    (∀ p ∈ s, ((∏ p ∈ s, p)*l).Coprime (p-1) ∨ ((∏ p ∈ s, p)*l).Coprime (p+1)) := by
    refine ⟨lp,hl,hsize,?_, by simpa only [hs] using hbCop,?_⟩
    · intro p hp
      exact ⟨Nat.prime_of_mem_primeFactors hp,
        odd_of_odd_dvd odd ((Nat.dvd_of_mem_primeFactors hp).trans
          ⟨l*r, by ring⟩), smaller p hp⟩
    · intro p hp
      have h := hsmall p hp
      have hleft : b*l ∣ n := ⟨r,rfl⟩
      rw [hs]
      rcases h with ⟨a,_,_⟩ | ⟨a,_,_⟩
      · exact Or.inl ((coprime_period hn a).of_dvd_left hleft)
      · exact Or.inr ((coprime_period hn a).of_dvd_left hleft)
  have locals : ∀ p ∈ s, Int.ModEq (p : ℤ) ((((∏ p ∈ s, p)*l*r)/p : ℕ) : ℤ) 1 ∨
      Int.ModEq (p : ℤ) ((((∏ p ∈ s, p)*l*r)/p : ℕ) : ℤ) (-1) := by
    rw [hs]
    intro p hp
    rcases hsmall p hp with ⟨_,_,h⟩ | ⟨_,_,h⟩
    · exact Or.inl h
    · exact Or.inr h
  by_cases hbnd : l ≤ 37
  · exact small s l r hpref hbnd lr (by simpa only [hs] using rdiv)
      (by simpa only [hs] using ldiv) locals
  · have threeData : 3 ∈ s → 101 ≤ s.card + 2 ∧ l % 12 = 1 ∧ r % 12 = 11 ∧
        ∀ p ∈ s, p = 3 ∨ p % 12 = 1 ∨ p % 12 = 11 := by
      intro h3s
      have h3n : 3 ∈ n.primeFactors := by rw [nFactors]; exact mem_insert_of_mem (mem_insert_of_mem h3s)
      have hbound : 100 ≤ n := by
        have := Nat.mul_le_mul (Nat.mul_le_mul hbp (show 38 ≤ l by omega)) (show 39 ≤ r by omega)
        dsimp [n]
        omega
      obtain ⟨hcard,plus,minus⟩ := three n hbound sq odd h3n good
      have dl : l ∈ n.primeFactors := by rw [nFactors]; simp
      have dr : r ∈ n.primeFactors := by rw [nFactors]; simp
      have pr : (r-1) ∣ n-1 := by
        rcases hR with ⟨per,_,_⟩ | ⟨per,_,_⟩
        · exact per
        · exact (rex per).elim
      refine ⟨?_,minus l dl lex,(plus r dr pr).resolve_left (by omega),?_⟩
      · rw [nFactors] at hcard
        have h := card_insert_le r (insert l s)
        have h' := card_insert_le l s
        omega
      · intro p hp
        have mem : p ∈ n.primeFactors := by
          rw [nFactors]
          exact mem_insert_of_mem (mem_insert_of_mem hp)
        by_cases per : (p-1) ∣ n-1
        · exact (plus p mem per).imp_right Or.inr
        · exact Or.inr (Or.inl (minus p mem per))
    by_cases exceptional : s.card = 3 ∧ 5 ∈ s
    · have hn3 : 3 ∉ s := fun mem => by
        have := (threeData mem).1
        have := exceptional.1
        omega
      have all5 : ∀ p ∈ s, 5 ≤ p := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp2 := hpr.two_le
        have hpn : p ∣ n := (Nat.dvd_of_mem_primeFactors hp).trans ⟨l*r, by ring⟩
        have hpO := Nat.odd_iff.mp (odd_of_odd_dvd odd hpn)
        have hp3 : p ≠ 3 := fun h => hn3 (h ▸ hp)
        omega
      have dBd : d*(l : ℤ) < (b : ℤ) := by
        rw [hB]
        have hrz : (1 : ℤ) < r := by omega
        linarith only [mul_pos hm (sub_pos.mpr hrz)]
      have eqn : d*(l : ℤ)*r-(b : ℤ)*((r : ℤ)-l) = 1 := by
        linear_combination hQ - ((r : ℤ)-l)*hB
      exact five s l r d hpref (by omega) lr exceptional.1 exceptional.2 all5 hd
        (by simpa only [hs] using dBd) (by simpa only [hs] using eqn)
        (by simpa only [hs] using rdiv) (by simpa only [hs] using ldiv) locals
    · have hmR : r ∈ ((∏ p ∈ s, p)*l-1).primeFactors := by
        rw [hs]
        exact rp.mem_primeFactors ((dvd_mul_right r (r-1)).trans rdiv) (by
          have := Nat.mul_le_mul_right l hbp
          omega)
      apply large s l hpref (by omega) r hmR lr (by simpa only [hs] using rdiv)
        (by simpa only [hs] using ldiv)
      · simpa only [hs] using lex
      · simpa only [hs] using rex
      · exact fun h hs5 => exceptional ⟨h, hs5⟩
      · exact threeData
      · simpa only [hs] using hsmall

end OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1
