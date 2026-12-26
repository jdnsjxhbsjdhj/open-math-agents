import OMAStatements.S_oeis_a332603

/-!
# A fixed cut condition for OEIS A332603

Credit for this reduction: OpenAI Codex, GPT-6.3 Astra.
Source: https://oeis.org/A332603
The insertion process is due to Grytczuk, Kordulewski and Niewiadomski.
Original Lean statement by Sudharsan Rajendiran.

The rightmost rule first exhausts all cuts after a nonempty prefix.
It suffices for this part of the list to contain one legal trial.
To get convergence we separate a statement about arbitrary positive
insertions through an explicit seed. In that statement a bounded
local potential makes each fixed position eventually stable.

Compare the counting conditions in PR #331080 for A332603.R1 and
the forbidden factors in PR #333472 for the related survival question
A332604.R1. We use neither premise.
-/

namespace OMA.R_oeis_a332603_R2

open OMA.S_oeis_a332603

/-- Every ternary square-free insertion chain passing through the
twentieth word converges if it avoids prepending from then on.
No priority on letters or cuts is imposed here. -/
def H1 : Prop :=
  ∀ (w : ℕ → List ℕ) (k : ℕ → ℕ),
    (∀ n, (w n).length = n+1) →
    (∀ n, ∀ b ∈ w n, b ∈ [1,2,3]) →
    (∀ n, SqFree (w n)) →
    (∀ n, k n ≤ (w n).length ∧ ∃ b ∈ [1,2,3],
      w (n+1) = (w n).take (k n) ++ [b] ++ (w n).drop (k n)) →
    w 19 = [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3] →
    (∀ n ≥ 19, 1 ≤ k n) →
    ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop, (w n)[i]? = some (x i)

/-- Each word that the given process reaches has a legal insertion
after at least one letter, possibly at the right endpoint. -/
def H2 : Prop :=
  ∀ n w, run n = some w →
    ∃ i, 1 ≤ i ∧ i ≤ w.length ∧
      ∃ b ∈ [1,2,3], SqFree (w.take i ++ [b] ++ w.drop i)

lemma chosen {n : ℕ} {w : List ℕ} (pos : H2) (reached : run n = some w) :
    ∃ v, step w = some v ∧ SqFree v ∧
      ∃ i, 1 ≤ i ∧ i ≤ w.length ∧ ∃ b ∈ [1,2,3], v = w.take i ++ [b] ++ w.drop i := by
  let trial := fun d => [1,2,3].map fun b =>
    w.take (w.length-d) ++ [b] ++ w.drop (w.length-d)
  let preferred := (List.range w.length).flatMap trial
  let p (u : List ℕ) := decide (SqFree u)
  obtain ⟨i,lo,hi,b,hb,ok⟩ := pos n w reached
  have hit : w.take i ++ [b] ++ w.drop i ∈ preferred := by
    refine List.mem_flatMap.mpr ⟨w.length-i, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_map.mpr ⟨b,hb,?_⟩
    rw [Nat.sub_sub_self hi]
  have split : cands w = preferred ++ trial w.length := by
    unfold cands
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  cases h : preferred.find? p with
  | none =>
    have e := List.find?_eq_none.mp h _ hit
    exact False.elim (e (decide_eq_true ok))
  | some v =>
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨d,hd,hmem⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hd
    have selected := List.find?_some h
    change decide (SqFree v) = true at selected
    refine ⟨v,?_,of_decide_eq_true selected,w.length-d,by omega,by omega,
      x,hx,he.symm⟩
    change (cands w).find? p = some v
    rw [split, List.find?_append, h]
    rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma twentieth : run 19 = some [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3] := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332603.main := by
  intro stable pos
  have alive (n : ℕ) : ∃ u, run n = some u := by
    induction n with
    | zero => exact ⟨[1],rfl⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv,_⟩ := chosen pos hu
      exact ⟨v,by rw [run,hu,Option.bind_some,hv]⟩
  choose w hw using alive
  have facts (n : ℕ) : SqFree (w (n+1)) ∧
      ∃ i, 1 ≤ i ∧ i ≤ (w n).length ∧ ∃ b ∈ [1,2,3],
        w (n+1) = (w n).take i ++ [b] ++ (w n).drop i := by
    obtain ⟨v,hv,h⟩ := chosen pos (hw n)
    have eq := hw (n+1)
    rw [run,hw,Option.bind_some,hv] at eq
    exact Option.some.inj eq ▸ h
  choose k hk using fun n => (facts n).2
  have init : w 0 = [1] := Option.some.inj (hw 0).symm
  have size (n : ℕ) : (w n).length = n+1 := by
    induction n with
    | zero => rw [init]; rfl
    | succ n ih =>
      obtain ⟨_,le,b,_,e⟩ := hk n
      rw [e,List.length_append,List.length_append,List.length_drop,List.length_take,
        min_eq_left le,List.length_cons,List.length_nil]
      omega
  have letters (n : ℕ) : ∀ b ∈ w n, b ∈ [1,2,3] := by
    induction n with
    | zero => rw [init]; simp
    | succ n ih =>
      obtain ⟨_,_,b,hb,e⟩ := hk n
      rw [e]
      intro x hx
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with (ht|rfl)|hd
      · exact ih x (List.mem_of_mem_take ht)
      · exact hb
      · exact ih x (List.mem_of_mem_drop hd)
  have free (n : ℕ) : SqFree (w n) := by
    cases n with
    | zero => rw [init]; decide
    | succ n => exact (facts n).1
  obtain ⟨x,hx⟩ := stable w k size letters free (fun n => (hk n).2)
    (Option.some.inj ((hw 19).symm.trans twentieth)) (fun n _ => (hk n).1)
  refine ⟨fun n _ => ?_,x,fun i => ?_⟩
  · simp [a,hw]
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hx i)
    apply Filter.eventually_atTop.mpr
    refine ⟨N+1,fun n hn => ?_⟩
    rw [a,hw,Option.bind_some]
    exact hN (n-1) (by omega)

end OMA.R_oeis_a332603_R2
