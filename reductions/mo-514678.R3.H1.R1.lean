import OMAReductions.R_mo_514678_R3

/-!
# Completing the rows via a matching

Credit: @GTXFerrari
Source: https://mathoverflow.net/questions/514678
Source: https://github.com/lefttosolve2/open-math-agents/pull/327127
Credit: @Qwert-ly (the preceding rows and incoming pair)

The remaining length is exactly 3k. Choose k ordered pairs, prefixed by
the two incoming labels. Leave a vacancy between each consecutive pair.

    p₀ q₀ _ p₁ q₁ _ p₂ q₂ ... _ pₖ qₖ

Every triple meets exactly one vacancy. Its possible labels are determined
by two adjacent pairs alone. For x in that vacancy, make three factor
tests on the five labels pⱼ qⱼ x pⱼ₊₁ qⱼ₊₁. The test for a,b,c asks
for factors of ac with sum or difference b. These give the two possible
square witnesses by subtraction or addition, respectively.

Consequently the last k choices need no ordering search. A single
bipartite matching suffices. H2 uses the union inequalities from Hall's
theorem and requires at most k omitted labels. The proof below also
shows that the factor test loses no square witnesses over the integers.

H1 isolates the range with 2m at most 504 for direct certificates.
-/

namespace OMA.R_mo_514678_R3_H1_R1

def H1 : Prop := ∀ m : ℕ, 129 < m → m ≤ 252 → 3 ∣ m →
  ∃ r : ℕ, m ≤ 12*r ∧ 3*r ≤ m ∧
    let t := (m:ℤ)-3*r
    let l := 2*m-3*r
    ∃ c : ℕ → ℤ, c 0 = t+1 ∧ c 1 = t+2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (x ≤ 2*t ∨ ¬ 6 ∣ x) → (x ≤ t ∨ (m:ℤ) < x ∨ 3 ∣ x) →
        ∃ i < l, c (i+2) = x) ∧
      ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
               IsSquare (c (i+1)^2 + 4*c i*c (i+2))

open scoped Classical in
def H2 : Prop := ∀ m : ℕ, 252 < m → 3 ∣ m →
  ∃ r : ℕ, m ≤ 12*r ∧ 3*r ≤ m ∧
    let t := (m:ℤ)-3*r
    let k := (2*m-3*r)/3
    ∃ p q : ℕ → ℤ, p 0 = t+1 ∧ q 0 = t+2 ∧
      let missing := (Finset.Icc 1 (2*(m:ℤ))).filter fun x =>
        (x ≤ 2*t ∨ ¬ 6 ∣ x) ∧ (x ≤ t ∨ (m:ℤ) < x ∨ 3 ∣ x) ∧
        ∀ j : Fin k, p (j.val+1) ≠ x ∧ q (j.val+1) ≠ x
      let fits := fun a b c : ℤ => ∃ u v : ℤ, u*v = a*c ∧ (u+v = b ∨ u-v = b)
      let options := fun j : Fin k => missing.filter fun x =>
        fits (p j) (q j) x ∧ fits (q j) x (p (j.val+1)) ∧ fits x (p (j.val+1)) (q (j.val+1))
      missing.card ≤ k ∧ ∀ s : Finset (Fin k), s.card ≤ (s.biUnion options).card

private theorem split_product (b d z : ℤ) (h : b^2-d^2 = 4*z) :
    ∃ u v : ℤ, u*v = z ∧ u+v = b ∧ u-v = d := by
  have parity : 2 ∣ b-d := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    exact ⟨d*d+2*z-b*d, by linear_combination h⟩
  refine ⟨(b+d)/2,(b-d)/2,?_,by omega,by omega⟩
  have e : 2*((b+d)/2) = b+d := by omega
  have g : 2*((b-d)/2) = b-d := by omega
  nlinarith [congrArg₂ (· * ·) e g]

theorem factor_iff (a b c : ℤ) :
    (∃ u v : ℤ, u*v = a*c ∧ (u+v = b ∨ u-v = b)) ↔
    IsSquare (b^2 - 4*a*c) ∨ IsSquare (b^2 + 4*a*c) := by
  constructor
  · rintro ⟨u,v,h,e|e⟩ <;> subst b
    · left
      exact ⟨u-v, by linear_combination 4*h⟩
    · right
      exact ⟨u+v, by linear_combination -4*h⟩
  · rintro (⟨d,hd⟩|⟨d,hd⟩)
    · obtain ⟨u,v,prod,sum,_⟩ := split_product b d (a*c) (by linear_combination hd)
      exact ⟨u,v,prod,Or.inl sum⟩
    · obtain ⟨u,v,prod,_,diff⟩ := split_product d b (a*c) (by linear_combination -hd)
      exact ⟨u,v,prod,Or.inr diff⟩

theorem main : H1 → H2 → OMA.R_mo_514678_R3.H1 := by
  classical
  intro small large m hm h3
  by_cases low : m ≤ 252
  · exact small m hm low h3
  obtain ⟨r,lo,hi,p,q,hp,hq,card,hall⟩ := large m (by omega) h3
  let k := (2*m-3*r)/3
  have length : 2*m-3*r = 3*k := by dsimp [k]; omega
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  let t := (m:ℤ)-3*r
  let missing := (Finset.Icc 1 (2*(m:ℤ))).filter fun x =>
    (x ≤ 2*t ∨ ¬ 6 ∣ x) ∧ (x ≤ t ∨ (m:ℤ) < x ∨ 3 ∣ x) ∧
    ∀ j : Fin k, p (j.val+1) ≠ x ∧ q (j.val+1) ≠ x
  have onto : Set.SurjOn f ↑(Finset.univ : Finset (Fin k)) ↑missing := by
    apply Finset.surjOn_of_injOn_of_card_le f _ inj.injOn
    · simpa using card
    · exact fun j _ => (Finset.mem_filter.mp (hf j)).1
  let c (i : ℕ) := if i%3 = 0 then p (i/3) else if i%3 = 1 then q (i/3)
    else if h : i/3 < k then f ⟨i/3,h⟩ else 0
  have row (j : ℕ) : c (3*j) = p j ∧ c (3*j+1) = q j := by
    simp [c,show 3*j/3 = j by omega, show (3*j+1)/3 = j by omega,
      show (3*j+1)%3 = 1 by omega]
  have gap (j : Fin k) : c (3*j.val+2) = f j := by
    simp only [c,show (3*j.val+2)%3 = 2 by omega, show (3*j.val+2)/3 = j.val by omega]
    simp [j.isLt]
  refine ⟨r,lo,hi,c, hp, hq,?_,?_⟩
  · intro x hx hu h6 h3x
    by_cases e : ∀ j : Fin k, p (j.val+1) ≠ x ∧ q (j.val+1) ≠ x
    · obtain ⟨j,_,hit⟩ := onto (show x ∈ missing from
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,hu⟩,h6,h3x,e⟩)
      exact ⟨3*j.val,by omega,(gap j).trans hit⟩
    push Not at e
    obtain ⟨j,hit⟩ := e
    by_cases h : p (j.val+1) = x
    · refine ⟨3*j.val+1,by omega,?_⟩
      rw [show 3*j.val+1+2 = 3*(j.val+1) by omega,(row _).1,h]
    · refine ⟨3*j.val+2,by omega,?_⟩
      rw [show 3*j.val+2+2 = 3*(j.val+1)+1 by omega,(row _).2,hit h]
  · intro i hi'
    let j : Fin k := ⟨i/3,by omega⟩
    obtain ⟨a,b,d⟩ := (Finset.mem_filter.mp (hf j)).2
    have p1 : c (3*j.val+3) = p (j.val+1) := by
      rw [show 3*j.val+3 = 3*(j.val+1) by omega,(row _).1]
    have q1 : c (3*j.val+4) = q (j.val+1) := by
      rw [show 3*j.val+4 = 3*(j.val+1)+1 by omega,(row _).2]
    rcases (show i = 3*j.val ∨ i = 3*j.val+1 ∨ i = 3*j.val+2 by dsimp [j]; omega) with e|e|e
    · rw [e,(row _).1,(row _).2,gap]
      exact (factor_iff _ _ _).mp a
    · rw [e,(row _).2,gap,p1]
      exact (factor_iff _ _ _).mp b
    · rw [e,gap,p1,q1]
      exact (factor_iff _ _ _).mp d

end OMA.R_mo_514678_R3_H1_R1
