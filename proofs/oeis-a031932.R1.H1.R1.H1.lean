import OMAReductions.R_oeis_a031932_R1_H1_R1
import Mathlib

namespace GapFourteen
open Finset

theorem allowed {p : ℕ} (r : p%30030 ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903])
    {q : ℕ} (side : q=p ∨ q=p+14) :
    (q%5 = 3 ∨ q%5 = 2) ∧ Nat.Coprime q 30030 ∧
    (∀ x : ℕ, x^2 ≠ q) ∧ (∀ x : ℕ, x^3 ≠ q) ∧ (∀ x : ℕ, x^5 ≠ q) := by
  have tests : ∀ a ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903], ∀ b ∈ [a,a+14],
      (b%5=3 ∨ b%5=2) ∧ Nat.Coprime b 30030 ∧
      (∀ x ∈ List.range 5, x^2%5 ≠ b%5) ∧ (∀ x ∈ List.range 13, x^3%13 ≠ b%13) ∧
      (∀ x ∈ List.range 11, x^5%11 ≠ b%11) := by decide +kernel
  obtain ⟨b,hb,h⟩ : ∃ b ∈ [p%30030,p%30030+14], q ≡ b [MOD 30030] := by
    rcases side with rfl|rfl
    · exact ⟨_,List.mem_cons_self,(Nat.mod_modEq _ _).symm⟩
    exact ⟨p%30030+14,by simp,(Nat.mod_modEq _ _).symm.add_right 14⟩
  obtain ⟨m,c,two,three,five⟩ := tests _ r _ hb
  have eq (d : ℕ) (hd : d ∣ 30030) : q%d=b%d := h.of_dvd hd
  refine ⟨by rwa [eq 5 (by decide)],?_,?_,?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec 30030 q,
      show q%30030=b%30030 from h,← Nat.gcd_rec 30030 b,Nat.gcd_comm]
    exact c
  · intro x ex
    apply two (x%5) (List.mem_range.mpr (by omega))
    rw [← Nat.pow_mod,ex,eq 5 (by decide)]
  · intro x ex
    apply three (x%13) (List.mem_range.mpr (by omega))
    rw [← Nat.pow_mod,ex,eq 13 (by decide)]
  · intro x ex
    apply five (x%11) (List.mem_range.mpr (by omega))
    rw [← Nat.pow_mod,ex,eq 11 (by decide)]

theorem power_witness {X p q : ℕ} (hi : p+14 < 2*X)
    (r : p%30030 ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903]) (side : q=p ∨ q=p+14)
    (pp : IsPrimePow q) (comp : ¬q.Prime) :
    ∃ d ∈ ((range (2*X)).filter (fun d => d.Prime ∧ Nat.Coprime d 30030 ∧ d^7 < 2*X)), ∃ e : ℕ, d^e=p ∨ d^e=p+14 := by
  obtain ⟨_,cop,two,three,five⟩ := allowed r side
  obtain ⟨d,e,pr,pos,eq⟩ := (isPrimePow_nat_iff q).mp pp
  have large : 7 ≤ e := by
    by_contra! h
    interval_cases e
    · rw [pow_one] at eq
      exact comp (eq ▸ pr)
    · exact two d eq
    · exact three d eq
    · exact two (d^2) (by rw [← pow_mul]; exact eq)
    · exact five d eq
    · exact two (d^3) (by rw [← pow_mul]; exact eq)
  have ddiv : d ∣ q := eq ▸ dvd_pow_self d pos.ne'
  have top : d^7 < 2*X := by
    have := Nat.pow_le_pow_right pr.pos large
    omega
  have sm := Nat.le_self_pow (by decide : 7 ≠ 0) d
  exact ⟨d,mem_filter.mpr ⟨mem_range.mpr (by omega),pr,cop.of_dvd_left ddiv,top⟩,
    e,by omega⟩

theorem single (X d e f : ℕ) (pr : d.Prime)
    (l : X ≤ d^e) (u : d^f < 2*X) : f ≤ e := by
  by_contra! h
  have b := Nat.pow_le_pow_right pr.pos h
  rw [pow_succ] at b
  have := Nat.mul_le_mul l pr.two_le
  omega

theorem bound (X : ℕ) (T : Finset ℕ)
    (bad : ∀ p ∈ T, X ≤ p ∧ p+14 < 2*X ∧ p%30030 ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903] ∧
      IsPrimePow p ∧ IsPrimePow (p+14) ∧ (¬p.Prime ∨ ¬(p+14).Prime)) :
    T.card ≤ ((range (2*X)).filter (fun d => d.Prime ∧ Nat.Coprime d 30030 ∧ d^7 < 2*X)).card := by
  have chooseD (p : ℕ) (hp : p ∈ T) :
      ∃ d ∈ ((range (2*X)).filter (fun d => d.Prime ∧ Nat.Coprime d 30030 ∧ d^7 < 2*X)), ∃ e : ℕ, d^e=p ∨ d^e=p+14 := by
    obtain ⟨l,u,r,a,b,c⟩ := bad p hp
    rcases c with h|h
    · exact power_witness u r (Or.inl rfl) a h
    · exact power_witness u r (Or.inr rfl) b h
  choose! base hb he using chooseD
  apply card_le_card_of_injOn base hb
  intro p hp q hq same
  obtain ⟨e,ep⟩ := he p hp
  obtain ⟨f,fq⟩ := he q hq
  rw [← same] at fq
  obtain ⟨lp,up,rp,_⟩ := bad p hp
  obtain ⟨lq,uq,rq,_⟩ := bad q hq
  have pr := (mem_filter.mp (hb p hp)).2.1
  have ef := le_antisymm (single X _ f e pr (by omega) (by omega))
    (single X _ e f pr (by omega) (by omega))
  have mod5 (x : ℕ) (h : x%30030 ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903]) : x%5=3 := by
    have t : ∀ r ∈ [113,7043,9353,11423,11663,18353,18593,20663,22973,29903], r%5=3 := by decide
    rw [← Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30030)]
    exact t _ h
  have := mod5 p rp
  have := mod5 q rq
  subst f
  omega

end GapFourteen

theorem OMA.solution : OMA.R_oeis_a031932_R1_H1_R1.H1 := by
  exact GapFourteen.bound

