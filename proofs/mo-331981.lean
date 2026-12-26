import OMAStatements.S_mo_331981

-- Problem: Mahowald uncertainty outside of homotopy theory
-- Upstream: formal-conjectures statements/mo-331981.lean:0 (declaration OMA.S_mo_331981.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/331981 (user138661)
-- Uses Mathlib's bounded evaluator, completeness and the halting theorem.

open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln evaln_bound evaln_complete evaln_mono evaln_sound primrec_evaln)
open OMA.S_mo_331981

namespace OMA.P_mo_331981

private def hit (r : ℕ) (c : Code) := ∃ x, x ∈ evaln r c 0

private theorem mono {r s : ℕ} {c : Code} (h : r ≤ s) : hit r c → hit s c :=
  fun ⟨x, hx⟩ => ⟨x, evaln_mono h hx⟩

private theorem effective : PrimrecRel hit := by
  have t : Primrec fun a : ℕ × Code => (evaln a.1 a.2 0).isSome :=
    Primrec.option_isSome.comp (primrec_evaln.comp (Primrec.id.pair (Primrec.const 0)))
  apply (Primrec.eq.comp t (Primrec.const true)).of_eq
  rintro ⟨r,c⟩
  change (evaln r c 0).isSome = true ↔ ∃ x, x ∈ evaln r c 0
  cases evaln r c 0 <;> simp

-- Crux: on the first successful bounded test, cancel two copies of ℤ by
-- the identity. All other terms on that page survive unchanged.
private def left (r : ℕ) (c : Code) := ¬hit r c
private def fire (r : ℕ) (c : Code) := left r c ∧ hit (r+1) c
private def right (r p : ℕ) (c : Code) := ¬(p < r ∧ fire p c)

private theorem active : PrimrecRel fire :=
  PrimrecPred.and effective.not (effective.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)

private theorem laws : pageLaw left right fire := by
  intro r c
  have t : right r r c := by simp [right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [term, t]
  · intro x
    have m : hit r c → hit (r+1) c := mono (Nat.le_succ r)
    by_cases h : hit r c
    · simp [term, arrow, fire, left, h, m h]
    · by_cases k : hit (r+1) c <;> simp [term, arrow, fire, left, h, k]
  · by_cases h : fire r c
    · refine ⟨0, ?_, ?_⟩
      · simp [term, right, h, eq_comm]
      · simp [term, arrow, h, h.1]
    · refine ⟨AddMonoidHom.id ℤ, ?_, ?_⟩
      · simp [term, right, h]
      · intro z _
        simp only [arrow, if_neg h, AddMonoidHom.zero_apply]
        exact ⟨fun hz => ⟨0, (term (left r c)).zero_mem, hz.symm⟩,
          fun ⟨_, _, hz⟩ => hz.symm⟩
  · intro p hp
    have e : p < r+1 ↔ p < r := by omega
    simp [right, e]

private theorem reaches (c : Code) : (eval c 0).Dom ↔ ∃ r, hit r c := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨r, hr⟩ := evaln_complete.mp hx
    exact ⟨r, x, hr⟩
  · rintro ⟨_, x, hx⟩
    exact ⟨x, evaln_sound hx⟩

end OMA.P_mo_331981

open OMA.P_mo_331981 in
theorem OMA.solution : type_of% @OMA.S_mo_331981.main := by
  refine ⟨left, right, fire, (fun c => term (¬(eval c 0).Dom)),
    (fun p c => term (¬fire p c)), ?_, ?_, effective.not, ?_, active, laws, ?_, ?_, ?_⟩
  · rintro c ⟨_, hx⟩
    exact Nat.not_lt_zero 0 (evaln_bound hx)
  · intro p c
    simp [right]
  · exact PrimrecPred.not (PrimrecPred.and
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (active.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  · intro c
    by_cases h : (eval c 0).Dom
    · obtain ⟨n,hn⟩ := (reaches c).mp h
      exact ⟨n, fun _ hr => by simp [left, mono hr hn, h]⟩
    · have h' : ∀ r, ¬hit r c := fun r hr => h ((reaches c).mpr ⟨r, hr⟩)
      exact ⟨0, fun r _ => by simp [left, h' r, h]⟩
  · intro p c
    exact ⟨p+1, fun r hr => by simp [right, show p < r from hr]⟩
  · intro dec
    apply ComputablePred.halting_problem 0
    apply dec.of_eq
    intro c
    by_cases h : (eval c 0).Dom <;> simp [term,h]
