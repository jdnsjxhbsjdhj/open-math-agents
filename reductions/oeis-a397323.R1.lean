import OMAStatements.S_oeis_a397323
import Mathlib

/-! The greedy spiral exists. To prove it covers every positive integer,
it suffices to propagate recurring prime multiples to whole neighborhoods. -/
namespace OMA.R_oeis_a397323_R1
open OMA.S_oeis_a397323

private theorem greedy_exists : ∃ a : ℕ → ℕ, a 0 = 1 ∧
    ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n) := by
  classical
  let build (n : ℕ) (prev : (j : ℕ) → j < n → ℕ) : ℕ :=
    if n = 0 then 1 else sInf {v | Eligible (fun j => if h : j < n then prev j h else 0) n v}
  let a : ℕ → ℕ := fun n => Nat.strongRecOn n build
  have eqn (n : ℕ) : a n = build n (fun j _ => a j) := Nat.strongRecOn_eq _ _
  have first : a 0 = 1 := by rw [eqn]; simp [build]
  refine ⟨a,first,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let B := (Finset.range n).sup a
    have bound {j} (hj : j < n) : a j ≤ B := Finset.le_sup (Finset.mem_range.mpr hj)
    have old {j} (hj : j < n) (hp : 0 < j) : 1 < a j := by
      obtain ⟨pos,unused,_⟩ := (ih j hj hp).1
      have ne := unused 0 hp
      omega
    have ex : {v | Eligible a n v}.Nonempty := by
      refine ⟨(B+1).factorial, Nat.factorial_pos _, ?_, ?_⟩
      · intro j hj
        have := bound hj
        have := Nat.self_le_factorial (B+1)
        omega
      · intro j hp hj _
        have hj' := old hj hp
        have dv := Nat.dvd_factorial (by omega : 0 < a j) (by have := bound hj; omega : a j ≤ B+1)
        simpa [Nat.gcd_eq_right dv] using hj'
    have same : {v | Eligible (fun j => if j < n then a j else 0) n v} =
        {v | Eligible a n v} := by
      ext v
      simp only [Set.mem_ofPred_eq,Eligible]
      constructor <;> rintro ⟨p,f,g⟩ <;> refine ⟨p,?_,?_⟩
      all_goals first
        | intro j hj; simpa only [if_pos hj] using f j hj
        | intro j hpos hj adj; simpa only [if_pos hj] using g j hpos hj adj
    rw [eqn n,show build n (fun j _ => a j) =
        sInf {v | Eligible a n v} by simp [build, hn.ne',same]]
    exact ⟨Nat.sInf_mem ex,fun _ hv => Nat.sInf_le hv⟩

/-- Every prime divides terms arbitrarily late in the sequence. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 1 →
  (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
  ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n, B < n ∧ p ∣ a n

/-- Recurrence of prime multiples forces unboundedly many cells whose
earlier noncentral neighbors are all multiples of that prime. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 1 →
  (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
  ∀ p : ℕ, p.Prime → (∀ B : ℕ, ∃ n, B < n ∧ p ∣ a n) →
  ∀ B : ℕ, ∃ n, B < n ∧ ∀ j, 0 < j → j < n →
    Adjacent (position j) (position n) → p ∣ a j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397323.main := by
  intro recur allNeighbors
  obtain ⟨a,first,greedy⟩ := greedy_exists
  refine ⟨a,first,greedy,?_⟩
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact ((greedy j (by omega)).1.2.1 i lt e).elim
    · exact eq
    · exact ((greedy i (by omega)).1.2.1 j gt e.symm).elim
  intro v hv
  by_cases one : v = 1
  · exact ⟨0,first.trans one.symm⟩
  obtain ⟨p,hp,hpv⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1
    (inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop v))
  obtain ⟨n,hn,near⟩ := allNeighbors a first greedy p hp (recur a first greedy p hp) B
  by_contra! absent
  have ok : Eligible a n v := ⟨hv,fun j _ => absent j, fun j hpos hj adj =>
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv)
      (Nat.dvd_gcd hpv (near j hpos hj adj)))⟩
  exact (hB n hn.le).not_ge ((greedy n (by omega)).2 ok)

end OMA.R_oeis_a397323_R1
