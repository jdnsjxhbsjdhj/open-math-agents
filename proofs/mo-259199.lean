import OMAStatements.S_mo_259199

open OMA.S_mo_259199

theorem OMA.solution : type_of% @OMA.S_mo_259199.main := by
  intro f hf β
  let u : ℕ → Ordinal := fun n => f^[n] β
  have step (n : ℕ) : u (n + 1) = f (u n) :=
    Function.iterate_succ_apply' f n β
  have hb : BddAbove (Set.range u) := Ordinal.bddAbove_range u
  have hu (n : ℕ) : u n ≤ ⨆ k, u k := le_ciSup hb n
  have hbase : β ≤ f β := hf.strictMono.le_apply
  have hm : Monotone u := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => simpa [step, u] using hbase
    | succ n ih => simpa only [step] using hf.strictMono.monotone ih
  change β ≤ (⨆ n, u n) ∧ f (⨆ n, u n) = (⨆ n, u n) ∧ _ ∧ _
  refine ⟨hu 0, ?_, ?_, ?_⟩
  · rw [hf.map_iSup hb]
    apply le_antisymm
    · exact ciSup_le fun n => step n ▸ hu (n + 1)
    · exact ciSup_le fun n => (hm (Nat.le_succ n)).trans (step n ▸
        le_ciSup (Ordinal.bddAbove_range (fun k => f (u k))) n)
  · intro γ hβ hγ
    apply ciSup_le
    intro n
    induction n with
    | zero => exact hβ
    | succ n ih => exact (step n).le.trans ((hf.strictMono.monotone ih).trans hγ)
  · intro h
    have hs : StrictMono u := strictMono_nat_of_lt_succ fun n => by
      induction n with
      | zero => simpa [step, u] using h
      | succ n ih => simpa only [step] using hf.strictMono ih
    refine ⟨h.trans_le (hu 1), ?_⟩
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨ne_of_gt ((bot_le : (0 : Ordinal) ≤ β).trans_lt (h.trans_le (hu 1))), ?_⟩
    intro a ha
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp ha
    exact (Order.succ_le_of_lt hn).trans_lt ((hs (Nat.lt_succ_self n)).trans_le (hu (n + 1)))
