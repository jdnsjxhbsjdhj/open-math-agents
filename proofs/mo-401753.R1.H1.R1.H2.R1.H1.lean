import OMAReductions.R_mo_401753_R1_H1_R1_H2_R1

-- Credit: @remuonageru
-- Source: https://mathoverflow.net/a/518491
-- Source: https://github.com/zianyan233/mo-open-problems-notes/blob/main/mo-401753/report.md
-- Credit: Yuanhongde Wang for the finite-window approach to eventual periodicity.
-- Credit: @qixingyiguan for the locality formulation in the parent reduction.

open OMA.S_mo_401753 Multiset

namespace GameWindow

private lemma decreases {p q : Multiset ℕ} (move : Move p q) :
    q.sum < p.sum ∧ q.card ≤ p.card := by
  obtain ⟨a,b,hab,hb,hba,rfl⟩ := move
  have ha : a ∈ p := mem_of_le hab (by simp)
  have hs := congrArg Multiset.sum (cons_erase ha)
  rw [sum_cons] at hs
  have hc := congrArg Multiset.card (cons_erase ha)
  rw [card_cons] at hc
  split
  · constructor <;> omega
  · rw [sum_cons, card_cons]
    constructor <;> omega

private lemma agree {L K : Set (Multiset ℕ)} (hL : IsPSet L) (hK : IsPSet K)
    (p : Multiset ℕ) : p ∈ L ↔ p ∈ K := by
  induction p using WellFounded.induction (measure (fun p : Multiset ℕ => p.sum)).wf with
  | h p ih =>
    rw [hL, hK]
    exact forall_congr' fun q => forall_congr' fun m =>
      not_congr (ih q (decreases m).1)

private def outcome (p : Multiset ℕ) (x : ℕ) := ∀ L, IsPSet L → x ::ₘ p ∈ L

private lemma readout {L : Set (Multiset ℕ)} (hL : IsPSet L) (p : Multiset ℕ) (x : ℕ) :
    outcome p x ↔ x ::ₘ p ∈ L :=
  ⟨fun h => h L hL, fun h _ hK => (agree hL hK _).mp h⟩

-- Bounding cardinality as well as sum lets the family include zero entries.
private lemma family (B k : ℕ) :
    ∃ S : Finset (Multiset ℕ), ∀ p, p ∈ S ↔ p.sum < B ∧ p.card ≤ k := by
  let pool : Multiset ℕ := k • (Finset.range B).val
  refine ⟨pool.powerset.toFinset.filter fun p => p.sum < B ∧ p.card ≤ k, ?_⟩
  intro p
  rw [Finset.mem_filter, Multiset.mem_toFinset, mem_powerset]
  refine ⟨And.right, fun hp => ⟨?_,hp⟩⟩
  apply le_iff_count.mpr
  intro a
  by_cases ha : a ∈ p
  · have ha' : a ∈ (Finset.range B).val := Finset.mem_range.mpr
      (lt_of_le_of_lt (le_sum_of_mem ha) hp.1)
    unfold pool
    rw [count_nsmul]
    exact (count_le_card a p).trans (hp.2.trans (Nat.le_mul_of_pos_right _ (count_pos.mpr ha')))
  · simp [ha]

private lemma forward {S : Finset (Multiset ℕ)} {B k : ℕ}
    (spec : ∀ p, p ∈ S ↔ p.sum < B ∧ p.card ≤ k)
    {p : Multiset ℕ} (hp : p ∈ S) (u v : ℕ)
    (prev : ∀ i : Fin B, outcome p (u+i.val) ↔ outcome p (v+i.val))
    (lower : ∀ q ∈ S, q.sum < p.sum → (outcome q (u+B) ↔ outcome q (v+B))) :
    outcome p (u+B) → outcome p (v+B) := by
  intro hu L hL
  obtain ⟨hs,hc⟩ := (spec p).mp hp
  have avoid := (hL _).mp (hu L hL)
  apply (hL _).mpr
  rintro q ⟨a,b,hab,hb,hba,rfl⟩ hq
  by_cases ha : a = v+B
  · subst a
    have hbp := (cons_le_cons_iff _).mp hab
    have bm : b ∈ p := mem_of_le hbp (by simp)
    have bl := le_sum_of_mem bm
    have bv : v+B ≠ b := by omega
    have bu : u+B ≠ b := by omega
    rw [if_neg bv, erase_cons_head, show v+B-b = v+(B-b) by omega] at hq
    apply avoid ((u+(B-b)) ::ₘ p)
    · refine ⟨u+B,b,cons_le_cons _ hbp,hb,by omega,?_⟩
      rw [if_neg bu, erase_cons_head, show u+B-b = u+(B-b) by omega]
    · exact (readout hL _ _).mp ((prev ⟨B-b,by omega⟩).mpr ((readout hL _ _).mpr hq))
  · have am : a ∈ (v+B) ::ₘ p := mem_of_le hab (by simp)
    have al := le_sum_of_mem ((mem_cons.mp am).resolve_left ha)
    have absent : v+B ∉ a ::ₘ b ::ₘ (0 : Multiset ℕ) := by simp; omega
    have pair := (le_cons_of_notMem absent).mp hab
    let r := if a = b then p.erase a else (a-b) ::ₘ p.erase a
    have mr : Move p r := ⟨a,b,pair,hb,hba,rfl⟩
    obtain ⟨lt,le⟩ := decreases mr
    have hr := (spec r).mpr ⟨lt.trans hs,le.trans hc⟩
    have lift (x : ℕ) (hx : x ≠ a) :
        (if a = b then (x ::ₘ p).erase a else (a-b) ::ₘ (x ::ₘ p).erase a) = x ::ₘ r := by
      rw [erase_cons_tail p hx]
      unfold r
      split
      · rfl
      · exact cons_swap _ _ _
    rw [lift _ (Ne.symm ha)] at hq
    apply avoid ((u+B) ::ₘ r)
    · exact ⟨a,b,pair.trans (le_cons_self _ _),hb,hba,(lift _ (by omega)).symm⟩
    · exact (readout hL _ _).mp ((lower r hr lt).mpr ((readout hL _ _).mpr hq))

end GameWindow

open GameWindow

theorem OMA.solution : OMA.R_mo_401753_R1_H1_R1_H2_R1.H1 := by
  intro T _
  let B := T.val.sum + 1
  obtain ⟨S,spec⟩ := family B T.val.card
  refine ⟨S, (spec _).mpr ⟨Nat.lt_succ_self _,le_rfl⟩, B, Nat.succ_pos _, ?_⟩
  intro p hp u v prev lower
  exact ⟨forward spec hp u v prev lower,
    forward spec hp v u (fun i => (prev i).symm) (fun q hq h => (lower q hq h).symm)⟩
