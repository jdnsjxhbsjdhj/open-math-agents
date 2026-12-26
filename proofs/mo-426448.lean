import OMAStatements.S_mo_426448
import Mathlib

open OMA.S_mo_426448

namespace OMA_Helpers

noncomputable def T : Machine :=
  ⟨0, fun p => (0, xor p.2.1 p.2.2.2, false, .stay, .stay, .right)⟩

theorem run_zero (M : Machine) (O : Set Ordinal.{0}) : run M O 0 = start M.1 := by
  unfold run; exact Ordinal.limitRecOn_zero ..

theorem run_succ (M : Machine) (O : Set Ordinal.{0}) (t : Ordinal.{0}) :
    run M O (t + 1) = next M O (run M O t) := by
  unfold run; exact Ordinal.limitRecOn_add_one ..

theorem run_limit (M : Machine) (O : Set Ordinal.{0}) (t : Ordinal.{0}) (ht : Order.IsSuccLimit t) :
    run M O t = ⟨limState t fun r _ => (run M O r).state,
      fun x => limBit t fun r _ => (run M O r).out x,
      fun x => limBit t fun r _ => (run M O r).work x,
      limHead t (fun r _ => (run M O r).state) fun r _ => (run M O r).headOut,
      limHead t (fun r _ => (run M O r).state) fun r _ => (run M O r).headWork,
      limHead t (fun r _ => (run M O r).state) fun r _ => (run M O r).headOracle⟩ := by
  conv_lhs => unfold run
  rw [Ordinal.limitRecOn_limit _ _ _ _ ht]
  rfl

instance : Countable Move :=
  Function.Injective.countable (f := fun m : Move => match m with
    | .left => (0 : ℕ) | .stay => 1 | .right => 2) (by
      intro a b h; cases a <;> cases b <;> simp_all)

instance : Countable Machine := by unfold Machine; infer_instance

theorem bdd (O : Set Ordinal.{0}) : BddAbove (Set.range fun M : Machine => stabTime M O) :=
  Ordinal.bddAbove_of_small

theorem heads (O : Set Ordinal.{0}) (t : Ordinal.{0}) :
    (run T O t).headOut = 0 ∧ (run T O t).headOracle = t := by
  induction t using Ordinal.limitRecOn with
  | zero => rw [run_zero]; exact ⟨rfl, rfl⟩
  | add_one t ih =>
    rw [run_succ]
    refine ⟨ih.1, ?_⟩
    change (run T O t).headOracle + 1 = _
    rw [ih.2]
  | limit t ht ih =>
    have hs : ∀ (r : Ordinal.{0}), (run T O r).state = limState t (fun r _ => (run T O r).state) :=
      fun r => Subsingleton.elim (α := Fin 1) _ _
    rw [run_limit _ _ _ ht]
    constructor
    · refine le_antisymm (Ordinal.iSup_le fun s => ?_) zero_le
      exact csInf_le' ⟨s.1, s.2, le_rfl, hs _, (ih s.1 s.2).1.symm⟩
    · have key : ∀ s : Set.Iio t, sInf {x | ∃ r, ∃ _ : r < t, s.1 ≤ r ∧
          (run T O r).state = limState t (fun r _ => (run T O r).state) ∧
          x = (run T O r).headOracle} = s.1 := by
        intro s
        apply le_antisymm
        · exact csInf_le' ⟨s.1, s.2, le_rfl, hs _, (ih s.1 s.2).2.symm⟩
        · refine le_csInf ⟨s.1, s.1, s.2, le_rfl, hs _, (ih s.1 s.2).2.symm⟩ ?_
          rintro x ⟨r, hr, hsr, -, rfl⟩
          rw [(ih r hr).2]; exact hsr
      change (⨆ s : Set.Iio t, _) = t
      refine (iSup_congr key).trans ?_
      apply le_antisymm (Ordinal.iSup_le fun s => s.2.le)
      refine le_of_forall_lt fun c hc => ?_
      have h2 := ht.succ_lt hc
      exact (Order.lt_succ c).trans_le
        (Ordinal.le_iSup (fun s : Set.Iio t => s.1) ⟨Order.succ c, h2⟩)

theorem out_succ (O : Set Ordinal.{0}) (t : Ordinal.{0}) :
    (run T O (t + 1)).out = Function.update (run T O t).out 0
      (xor ((run T O t).out 0) (@decide (t ∈ O) (Classical.propDecidable _))) := by
  rw [run_succ]
  change Function.update (run T O t).out (run T O t).headOut
      (xor ((run T O t).out (run T O t).headOut)
        (@decide ((run T O t).headOracle ∈ O) (Classical.propDecidable _))) = _
  rw [(heads O t).1, (heads O t).2]

theorem out_const (O : Set Ordinal.{0}) (B : Ordinal.{0}) (hB : ∀ x ∈ O, x < B)
    (t : Ordinal.{0}) (h : B ≤ t) : (run T O t).out = (run T O B).out := by
  induction t using Ordinal.limitRecOn with
  | zero => rw [le_antisymm h zero_le]
  | add_one t ih =>
    rcases h.eq_or_lt with h | h
    · rw [h]
    · have h' : B ≤ t := Order.lt_add_one_iff.1 h
      have : t ∉ O := fun hh => absurd (hB t hh) h'.not_gt
      rw [out_succ, ← ih h']
      simp [this]
  | limit t ht ih =>
    rcases h.eq_or_lt with h | h
    · rw [h]
    · rw [run_limit _ _ _ ht]
      funext x
      change limBit t _ = _
      unfold limBit
      cases hx : (run T O B).out x with
      | true =>
        simp only [decide_eq_true_eq]
        exact ⟨B, h, fun r hr hs => by rw [ih r hr hs, hx]⟩
      | false =>
        simp only [decide_eq_false_iff_not]
        rintro ⟨s, hs, H⟩
        have := H (max s B) (max_lt hs h) (le_max_left _ _)
        rw [ih _ (max_lt hs h) (le_max_right _ _), hx] at this
        cases this

theorem lt_supStab (O : Set Ordinal.{0}) (hO : BddAbove O) (x : Ordinal.{0}) (hx : x ∈ O) :
    x < supStab O := by
  obtain ⟨B, hB⟩ := hO
  have hst : ∃ a, Stable T O a := ⟨B + 1, fun b hb m => by
    rw [out_const O (B + 1) (fun x hx => Order.lt_add_one_iff.2 (hB hx)) b hb]⟩
  refine lt_of_lt_of_le ?_ (le_ciSup (bdd O) T)
  change x < stabTime T O
  unfold stabTime
  rw [if_pos hst, Order.lt_add_one_iff]
  by_contra hlt
  have hlt := (not_le.1 hlt).le
  have hS : Stable T O (sInf {a | Stable T O a}) := csInf_mem hst
  have h1 := hS x hlt 0
  have h2 := hS (x + 1) (hlt.trans (Order.le_succ x)) 0
  rw [← h1, out_succ] at h2
  simp [hx] at h2

theorem codes_unique {x : ℕ → Bool} {a b : Ordinal.{0}} (ha : Codes x a) (hb : Codes x b) :
    a = b := by
  obtain ⟨g, hg⟩ := ha
  obtain ⟨g', hg'⟩ := hb
  have e : Set.Iio a ≃o Set.Iio b := ⟨g.symm.trans g', by
    intro p q
    have h1 := hg (g.symm p) (g.symm q)
    have h2 := hg' (g.symm p) (g.symm q)
    simp only [Equiv.apply_symm_apply] at h1
    exact h2.symm.trans h1⟩
  have := (Ordinal.type_eq (r := ((· < ·) : Set.Iio a → Set.Iio a → Prop))
    (s := ((· < ·) : Set.Iio b → Set.Iio b → Prop))).2 ⟨e.toRelIsoLT⟩
  simpa using this

theorem ew_countable (O : Set Ordinal.{0}) : {a | EventuallyWritable O a}.Countable := by
  choose M b hs hc using fun a : {a | EventuallyWritable O a} => a.2
  refine Set.countable_coe_iff.1 (Function.Injective.countable (f := M) ?_)
  intro p q h
  apply Subtype.ext
  refine codes_unique (hc p) ?_
  have h1 := hs p (max (b p) (b q)) (le_max_left _ _)
  have h2 := hs q (max (b p) (b q)) (le_max_right _ _)
  have h3 := hc q
  convert h3 using 1
  funext m
  rw [← h1, ← h2, h]

noncomputable def sig (b : Ordinal.{0}) : Ordinal.{0} :=
  supStab (Set.range fun c : Set.Iio b => sig c.1)
termination_by b
decreasing_by exact c.2

theorem sup_lt (s : Set Ordinal.{0}) (hs : s.Countable) (h : ∀ a ∈ s, a < Ordinal.omega 1) :
    sSup s < Ordinal.omega 1 := by
  have := hs.to_subtype
  rw [sSup_eq_iSup']
  exact Ordinal.iSup_lt_omega_one fun i => h i.1 i.2

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_426448.main := by
  refine ⟨⟨sig, ?_, ?_⟩, fun O hO x hx => lt_supStab O hO x hx, ?_⟩
  · intro b
    rw [sig, Set.image_eq_range]
  · intro τ hτ
    funext b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      rw [hτ b, sig, Set.image_eq_range]
      congr 1
      congr 1
      funext c
      exact ih c.1 c.2
  · intro σ hσ
    have hm : StrictMono σ := by
      intro c b h
      rw [hσ b]
      exact lt_supStab _ Ordinal.bddAbove_of_small _ ⟨c, h, rfl⟩
    refine ⟨hm, ?_, ?_⟩
    · rintro ⟨B, hB⟩
      have h1 := hB ⟨B + 1, rfl⟩
      exact absurd ((hm.le_apply (x := B + 1)).trans h1) (not_le.2 (Order.lt_succ B))
    · exact sup_lt _ ((ew_countable _).mono fun a h => h.2) fun a h => h.1
