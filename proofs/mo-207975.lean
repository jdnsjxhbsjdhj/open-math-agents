import OMAStatements.S_mo_207975
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Archimedean
-- Credit: @NotAnonymous33

open OMA.S_mo_207975 Set in
theorem OMA.solution : type_of% @OMA.S_mo_207975.main := by
  intro H _ _ _ _
  refine ⟨isQuotientMap_quot_mk.secondCountableTopology fun S hs => ?_,
    fun p => ⟨_, Quot.sound ⟨-⌊p.1⌋, rfl⟩, by simp [deck, ← sub_eq_add_neg, (Int.fract_lt_one _).le]⟩,
    fun k => ⟨fun p q => ?_, fun c => ⟨fun ⟨u, hx, he, hg, hn⟩ =>
      ⟨of_not_not fun hk => ?_, ?_⟩, ?_⟩⟩⟩
  · have e : Quot.mk related ⁻¹' (Quot.mk related '' S) = ⋃ n, deck n ⁻¹' S :=
      Set.ext fun p => ⟨fun ⟨q, hq, h⟩ => mem_iUnion.2 ((congrArg (Quot.lift (fun p => ∃ n, deck n p ∈ S) (by
        rintro p _ ⟨m, rfl⟩
        simp only [show ∀ n, deck n (deck m p) = deck (m + n) p from fun n => by
          by_cases hm : Even m <;> by_cases hn : Even n <;> simp [deck, Int.even_add, hm, hn, add_assoc]]
        exact propext (add_left_surjective m).exists)) h).mp ⟨0, by simpa [deck]⟩),
        fun h => let ⟨n, h⟩ := mem_iUnion.1 h; ⟨_, h, (Quot.sound ⟨n, rfl⟩).symm⟩⟩
    exact isOpen_coinduced.2 (e ▸ isOpen_iUnion fun n => hs.preimage (by unfold deck; split_ifs <;> fun_prop))
  · have N := fun u v : H => (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u).norm_sq
    by_cases hk : Even k <;> simpa [E, G, pair, hk, mul_add, mul_assoc] using
      (((((hasDerivAt_mul_const (G k q).2.1).const_add (G k p).2.1).fun_pow 2).const_add (k^2 : ℝ)).fun_add
        (N p.2.2.1 q.2.2.1)).fun_add (N p.2.2.2 q.2.2.2)
  · simp [G, hk, Function.comp_def] at hg
    have ⟨a, _, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq hx
    exact hn ⟨φ, _, hφ, (continuous_quot_mk.tendsto _).comp (hl.prodMk_nhds (hg.snd_nhds.comp hφ.tendsto_atTop))⟩
  · simpa using tendsto_nhds_unique he (((by fun_prop : Continuous fun x : Lift H => k^2 + x.2.1^2 + ‖x.2.2.1‖^2 + ‖x.2.2.2‖^2).tendsto 0).comp hg)
  · rintro ⟨hk, rfl⟩
    refine ⟨fun n => (0, n, 0, 0), ?_, ?_, ?_, fun ⟨φ, q, hφ, ht⟩ => not_tendsto_atTop_of_tendsto_nhds
      (((continuous_quot_lift (f := fun p : Lift H => |p.2.1|)
      (by rintro p _ ⟨m, rfl⟩; unfold deck; split_ifs <;> simp) (by fun_prop)).tendsto q).comp ht)
      (by simpa [Function.comp_def, project] using tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)⟩ <;>
      simp [Function.comp_def, E, G, hk]
