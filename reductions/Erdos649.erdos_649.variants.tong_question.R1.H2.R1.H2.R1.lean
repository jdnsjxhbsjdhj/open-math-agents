import OMAReductions.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
Count successors m instead of Pell parameters. Up to 2^t their prime
exponents fit in a box of side t+1. Above this cutoff we only need a
bound on the number of simultaneous smooth pairs along a subsequence.
-/

namespace OMA.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R1_H2_R1

/-- A consequence of the Chebyshev lower bound for the prime counting
function, since the upper endpoint has two spare powers of t. -/
def H1 : Prop := ∀ q : ℕ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
  ∃ P : Finset ℕ, 2 * (t+1)^(q+1) < P.card ∧
    ∀ p ∈ P, Nat.Prime p ∧ t < p ∧ p ≤ t^(q+3)

/-- Sparse large solutions of the consecutive smooth numbers problem.
This counts integers with multiplicity across equal largest factors,
and requires no prime lower bound on the predecessor side. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → Odd q → ∀ N : ℕ,
  ∃ t : ℕ, N ≤ t ∧ ∃ T : Finset ℕ, T.card ≤ (t+1)^(q+1) ∧
    ∀ m : ℕ, 2^t < m → m.maxPrimeFac = q →
      (m-1).maxPrimeFac ≤ t^(q+3) → m ∈ T

section Proof

private theorem small_count (q t : ℕ) (hq : q.Prime) :
    ∃ S : Finset ℕ, S.card ≤ (t+1)^(q+1) ∧
      ∀ m : ℕ, m ≤ 2^t → m.maxPrimeFac = q → m ∈ S := by
  classical
  let S := (Finset.range (2^t+1)).filter (fun m => m.maxPrimeFac = q)
  refine ⟨S, ?_, fun m hm he => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), he⟩⟩
  have info (m : ℕ) (hm : m ∈ S) :
      m ≠ 0 ∧ m ≤ 2^t ∧ m.maxPrimeFac = q := by
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hm
    have hlt := Finset.mem_range.mp h
    have hpos := (Nat.one_lt_maxPrimeFac_iff m).mp (e ▸ hq.one_lt)
    exact ⟨by omega, by omega, e⟩
  let code (m : ℕ) (i : Fin (q+1)) : Fin (t+1) :=
    ⟨min (m.factorization i.val) t, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have bound (m : ℕ) (hm : m ∈ S) (r : ℕ) : m.factorization r ≤ t := by
    by_cases hr : r.Prime
    · exact Nat.factorization_le_of_le_pow
        ((info m hm).2.1.trans (Nat.pow_le_pow_left hr.two_le t))
    · simp [Nat.factorization_eq_zero_of_not_prime m hr]
  have vanish (m : ℕ) (hm : m ∈ S) (r : ℕ) (hr : q < r) :
      m.factorization r = 0 := by
    by_cases hp : r.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hr.not_ge ((Nat.le_maxPrimeFac (info m hm).1 hp hd).trans_eq
        (info m hm).2.2)
    · exact Nat.factorization_eq_zero_of_not_prime m hp
  have inj : Set.InjOn code (S : Set ℕ) := by
    intro a ha b hb he
    apply Nat.eq_of_factorization_eq (info a ha).1 (info b hb).1
    intro r
    by_cases hr : r ≤ q
    · have e := congrArg Fin.val (congrFun he ⟨r, Nat.lt_succ_of_le hr⟩)
      simpa only [code, min_eq_left (bound a ha r), min_eq_left (bound b hb r)] using e
    · rw [vanish a ha r (by omega), vanish b hb r (by omega)]
  have h := Finset.card_le_card_of_injOn code
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) inj
  simpa [Fintype.card_fun] using h

theorem main : H1 → H2 →
    OMA.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R1.H2 := by
  intro primes tail q hq ho
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN⟩ := primes q
  obtain ⟨t, ht, T, hT, large⟩ := tail q hq ho (max N (max B q))
  obtain ⟨P, hP, good⟩ := hN t (by omega)
  obtain ⟨S, hS, small⟩ := small_count q t hq
  let f (m : ℕ) := (m-1).maxPrimeFac
  have hc : ((S ∪ T).image f).card < P.card := by
    apply lt_of_le_of_lt Finset.card_image_le
    exact lt_of_le_of_lt (Finset.card_union_le S T) (by omega)
  obtain ⟨p, hp, miss⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hprime, htp, hupper⟩ := good p hp
  refine ⟨p, ⟨hprime, by omega, ?_⟩, by omega⟩
  intro D _ u _ k _ _
  dsimp only
  generalize (u^k).x.natAbs = x
  rintro ⟨a, ha⟩
  by_cases he : ((x+1)/2).maxPrimeFac = q
  · left
    intro bad
    have hf : f ((x+1)/2) = p := by
      unfold f
      rw [show (x+1)/2-1 = (x-1)/2 by omega, bad]
    apply miss
    refine Finset.mem_image.mpr ⟨_, Finset.mem_union.mpr ?_, hf⟩
    rcases le_or_gt ((x+1)/2) (2^t) with h | h
    · exact Or.inl (small _ h he)
    · exact Or.inr (large _ h he (hf.le.trans hupper))
  · exact Or.inr he

end Proof

end OMA.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R1_H2_R1
