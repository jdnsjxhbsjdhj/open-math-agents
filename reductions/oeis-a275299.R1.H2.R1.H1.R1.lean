import OMAReductions.R_oeis_a275299_R1_H2_R1

-- Reduction oeis-a275299.R1.H2.R1.H1.R1 of step oeis-a275299.R1.H2.R1.H1
-- Credit: @billylubanski

namespace OMA.R_oeis_a275299_R1_H2_R1_H1_R1
/- Count distinct (x,d), forgetting multiplicities of the represented
residual. A square absorbs even valuations. This separates the
classical prime norm theorem from a sieve problem in only x and d.
Our local prime-form proof uses a root of -2 and pigeonholing.
Independent enumeration supports the stronger shift condition for
10001 through 10000000. That computation is not used in this proof. -/

/-- The split primes for the norm form of discriminant -8. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) →
  ∃ u w : ℕ, u^2 + 2*w^2 = p

/-- Four distinct shifts with all inert valuations even. The equation
also admits residual zero by taking z = 0 and m = 1. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n →
  4 ≤ ({t : ℕ × ℕ | IsSquare ((t.1 : ℤ) - t.2) ∧
    ∃ z m : ℕ, 2*t.1^3 + t.2^2 + z^2*m = 2*n ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3} : Set (ℕ × ℕ)).ncard


theorem plusNorm (A B c b : ℕ) : ∃ w : ℕ,
    (A*c+2*B*b)^2+2*w^2 = (A^2+2*B^2)*(c^2+2*b^2) := by
  rcases le_total (A*b) (B*c) with h|h
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h
    exact ⟨w, by nlinarith only [congrArg (fun z : ℕ => z^2) hw, congrArg (fun z : ℕ => z*(A*b)) hw]⟩
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h
    exact ⟨w, by nlinarith only [congrArg (fun z : ℕ => z^2) hw, congrArg (fun z : ℕ => z*(B*c)) hw]⟩


theorem repMul {m n : ℕ} (h : (∃ u w : ℕ, u^2 + 2*w^2 = m)) (k : (∃ u w : ℕ, u^2 + 2*w^2 = n)) : (∃ u w : ℕ, u^2 + 2*w^2 = m*n) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨c,d,rfl⟩ := k
  obtain ⟨w, hw⟩ := plusNorm a b c d
  exact ⟨_,w,hw⟩

theorem splitRep (hs : H1) (m : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) : (∃ u w : ℕ, u^2 + 2*w^2 = m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · subst m
      exact ⟨0,0,rfl⟩
    by_cases ho : m = 1
    · subst m
      exact ⟨1,0,rfl⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ho
    have hv : (∃ u w : ℕ, u^2 + 2*w^2 = p) := by
      rcases h p hp hd with rfl|hk
      · exact ⟨0,1,rfl⟩
      · exact hs p hp hk
    have hw := ih (m/p) (Nat.div_lt_self (by omega) hp.one_lt)
      (fun q hq hqm => h q hq (hqm.trans (Nat.div_dvd_of_dvd hd)))
    simpa only [Nat.mul_div_cancel' hd] using repMul hv hw



theorem main : H1 → H2 → OMA.R_oeis_a275299_R1_H2_R1.H1 := by
  intro hs ht n hn
  let R : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t | IsSquare ((t.1 : ℤ) - t.2.1) ∧
      2 * t.1^3 + t.2.1^2 + t.2.2.1^2 + 2 * t.2.2.2^2 = 2*n}
  have hfin : R.Finite := by
    refine (Set.finite_Iic ((2*n,2*n,2*n,2*n) : ℕ × ℕ × ℕ × ℕ)).subset ?_
    rintro ⟨x,d,u,w⟩ ⟨_,he⟩
    change 2*x^3 + d^2 + u^2 + 2*w^2 = 2*n at he
    have hx := Nat.le_self_pow (by decide : 3 ≠ 0) x
    have hd := Nat.le_self_pow (by decide : 2 ≠ 0) d
    have hu := Nat.le_self_pow (by decide : 2 ≠ 0) u
    have hw := Nat.le_self_pow (by decide : 2 ≠ 0) w
    exact ⟨show x ≤ 2*n by omega, show d ≤ 2*n by omega,
           show u ≤ 2*n by omega, show w ≤ 2*n by omega⟩
  let f : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ := fun t => (t.1,t.2.1)
  change 4 ≤ R.ncard
  refine (ht n hn).trans (le_trans ?_ (Set.ncard_image_le (s := R) (f := f) hfin))
  refine Set.ncard_le_ncard ?_ (hfin.image f)
  rintro ⟨x,d⟩ ⟨hx,z,m,he,hm⟩
  obtain ⟨u,w,hw⟩ := repMul (show (∃ u w : ℕ, u^2 + 2*w^2 = z^2) from ⟨z,0,by simp⟩) (splitRep hs m hm)
  refine ⟨(x,d,u,w),⟨hx,?_⟩,rfl⟩
  change 2*x^3+d^2+u^2+2*w^2 = 2*n
  rw [add_assoc,hw]
  exact he

end OMA.R_oeis_a275299_R1_H2_R1_H1_R1
