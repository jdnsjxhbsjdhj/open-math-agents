import FormalConjectures.ErdosProblems.«902»

-- Problem: Erdős Problem 902 — f two
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/902.lean:130 (declaration Erdos902.erdos_902.variants.f_two)
/-! Tournament counting: shortened adaptation of @luciusacarr’s merged proof, using the double-counting method in Wilder’s Erdos902Counting.lean. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75bd84314b597e6617a438cfe53f1d9016529a01/proofs/Erdos902.erdos_902.variants.f_two.lean
-- Credit: @jaredwilder; original merged proof @luciusacarr
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.f_two := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · exact ⟨by norm_num, ⟨fun a b => b - a ∈ ({1, 2, 4} : Finset (Fin 7))⟩,
      ⟨by decide, by decide⟩, by unfold Erdos902.HasPropertyS; decide +kernel⟩
  · rintro m ⟨hm, G, hG, hS⟩
    classical
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
    have noLoop {a b} (h : G.Adj a b) : a ≠ b := fun e => hG.1 a (e ▸ h)
    let edge (x y : Fin m) : ℕ := if G.Adj x y then 1 else 0
    have indeg (v) : 3 ≤ ∑ x, edge x v := by
      simp only [edge, ← card_filter]
      have common (u) (hu : u ≠ v) : ∃ a, G.Adj a v ∧ G.Adj a u := by
        obtain ⟨a, -, ha⟩ := hS {v, u} (card_pair hu.symm)
        exact ⟨a, ha v (by simp), ha u (by simp)⟩
      obtain ⟨a, ha, _⟩ := common _ (exists_ne v).choose_spec
      obtain ⟨b, hb, hba⟩ := common a (noLoop ha)
      obtain ⟨c, hc, hcb⟩ := common b (noLoop hb)
      refine two_lt_card_iff.2 ⟨a, b, c, ?_⟩
      have := hG.2 b a (noLoop hba)
      simp [ha, hb, hc, (noLoop hba).symm, (noLoop hcb).symm]
      grind
    have h (x y : Fin m) : edge x y + edge y x + (if x = y then 1 else 0) = 1 := by
      unfold edge
      split_ifs <;> grind [Digraph.IsTournament]
    have total := congrArg (fun f : Fin m → Fin m → ℕ => ∑ y, ∑ x, f x y) (funext fun x => funext (h x))
    simp [sum_add_distrib, sum_comm (f := fun y x => edge y x)] at total
    have lower := sum_le_sum (s := univ) fun v _ => indeg v
    simp at lower
    exact Nat.le_of_mul_le_mul_left (by nlinarith : m * 7 ≤ m * m) (by omega)
