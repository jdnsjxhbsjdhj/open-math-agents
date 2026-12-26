import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3
import Mathlib

/-!
For a simple seed r, discard roots whose descendants use up a prime of the
fixed odd core. The least descendant of each remaining root is a distinct
Mersenne prime. Its exponent m locates the relative deficit of r from the
next power of two in the interval [2^(-m), 4·2^(-m)). These intervals are
disjoint for odd prime exponents. The residual question counts the occupied
intervals without a reachability relation.
-/
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier terminal injection and Mersenne exponent analysis: Kimi K3.1 Pro (OpenCode).
-- Uses: @Rexarrior, notes #539426, #541104 and #542132.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3_H4_R1
open scoped Classical

def H1 : Prop :=
  ∀ (c a : ℕ) (S I : Finset ℕ), Odd c → 0 < a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) * (∏ p ∈ S, (1+p)) =
      (2*(2^a*c)) * (∏ p ∈ S, p) →
    I ⊆ S → (∀ r ∈ I, r ∣ 2^a+1) →
    ∃ J ⊆ I, I.card ≤ J.card + ∑ p ∈ c.primeFactors, c.factorization p ∧
      ∃ q : ℕ → ℕ, Set.InjOn q (J : Set ℕ) ∧ ∀ r ∈ J,
        q r ∈ S ∧ ∃ (T : Finset ℕ) (m W : ℕ),
          q r ∈ T ∧ (∀ t ∈ T, q r ≤ t) ∧ q r + 1 = 2^m ∧
          (∀ t ∈ T, t.Prime ∧ t ≠ 2) ∧
          (∀ t ∈ T, ∀ v, v.Prime → v ≠ 2 → v ∣ t+1 → v ∈ T) ∧
          (∀ v ∈ T, ∀ t ∈ T, ∀ z ∈ T, v ∣ t+1 → v ∣ z+1 → t = z) ∧
          r < 2^W ∧ 2^W < 2*r ∧
          (∏ t ∈ T, (1+1/(t:ℚ))) = (2:ℚ)^W / r

def H2 : Prop :=
  ∀ (T : Finset ℕ) (q r m W : ℕ),
    q ∈ T → (∀ t ∈ T, q ≤ t) → q + 1 = 2^m →
    (∀ t ∈ T, t.Prime ∧ t ≠ 2) →
    (∀ t ∈ T, ∀ v, v.Prime → v ≠ 2 → v ∣ t+1 → v ∈ T) →
    (∀ v ∈ T, ∀ t ∈ T, ∀ z ∈ T, v ∣ t+1 → v ∣ z+1 → t = z) →
    r < 2^W → 2^W < 2*r →
    (∏ t ∈ T, (1+1/(t:ℚ))) = (2:ℚ)^W / r →
    m.Prime ∧ 2^W ≤ (2^W-r)*2^m ∧ (2^W-r)*2^m < 4*2^W

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 16 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card ≤ a + 1 →
      2 ^ a + 1 ∣ c * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      (S.filter fun q => ∃ m : ℕ, m.Prime ∧ q+1 = 2^m ∧
        ∃ r ∈ S, r ∣ 2^a+1 ∧ orderOf (2 : ZMod r) < 2*a ∧
        2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
        (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1) ∧
        ∃ W : ℕ, r < 2^W ∧ 2^W < 2*r ∧
          2^W ≤ (2^W-r)*2^m ∧ (2^W-r)*2^m < 4*2^W).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3.H4 := by
  intro extract gap bins c hc hp
  obtain ⟨K,bound⟩ := bins c hc hp
  refine ⟨K + ∑ p ∈ c.primeFactors, c.factorization p, ?_⟩
  intro a S b u ha h16 hsize hI hS bal hs hdiv hmod reaches
  let I := (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
        (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r))
  have sub : I ⊆ S := Finset.filter_subset _ _
  have dvd : ∀ r ∈ I, r ∣ 2^a+1 := fun r hr => (Finset.mem_filter.mp hr).2.1
  obtain ⟨J,subJ,ct,q,inj,hq⟩ := extract c a S I hc (by omega) hS bal sub dvd
  refine ct.trans (Nat.add_le_add_right ((Finset.card_le_card_of_injOn q ?_ inj).trans
    (bound a S ha h16 hsize hI hS bal hs hdiv hmod)) _)
  intro r hr
  obtain ⟨hrS,d,_,_,ord,dv,wit,_⟩ := Finset.mem_filter.mp (subJ hr)
  obtain ⟨hqr,T,m',W,mem,least,pm,pr,cl,uniq,lo,hi,e⟩ := hq r hr
  obtain ⟨prime,lower,upper⟩ := gap T (q r) r m' W mem least pm pr cl uniq lo hi e
  exact Finset.mem_filter.mpr ⟨hqr,m',prime,pm,r,hrS,d,ord,dv,wit,W,lo,hi,lower,upper⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R3_H4_R1
