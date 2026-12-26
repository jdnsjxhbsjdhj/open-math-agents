import OMAStatements.S_mo_355424

/-!
Source: https://mathoverflow.net/questions/355424
Credit: @Kay0k1

Obstruction for strong chains in the functions from omega_1 to omega_1 ordered modulo finite:
restrictions to any infinite set stay pairwise distinct, so the length is at most the continuum.
A chain of length omega_3 therefore needs continuum at least aleph_3. Consistency is not decided.
-/

open Cardinal Ordinal OMA.S_mo_355424

theorem OMA.solution : type_of% @OMA.S_mo_355424.main := by
  have hW : Cardinal.mk W = aleph 1 := by simp [W]
  have key : ∀ (ι : Type) [LinearOrder ι] (f : ι → W → W), StrongChain f →
      (∀ A : Set W, A.Infinite → Function.Injective (fun (i : ι) (a : A) => f i a)) ∧
      Cardinal.mk ι ≤ continuum := by
    intro ι _ f hf
    have inj : ∀ A : Set W, A.Infinite →
        Function.Injective (fun (i : ι) (a : A) => f i a) := by
      intro A hA i j hij
      rcases lt_trichotomy i j with h | h | h
      · exfalso
        refine hA ((hf i j h).subset fun x hx => ?_)
        have e : f i x = f j x := congrFun hij ⟨x, hx⟩
        simp [e]
      · exact h
      · exfalso
        refine hA ((hf j i h).subset fun x hx => ?_)
        have e : f i x = f j x := congrFun hij ⟨x, hx⟩
        simp [e]
    refine ⟨inj, ?_⟩
    have : Infinite W := by
      rw [Cardinal.infinite_iff, hW]
      exact aleph0_le_aleph 1
    let e := Infinite.natEmbedding W
    have hA : (Set.range e).Infinite := Set.infinite_range_of_injective e.injective
    have h1 := Cardinal.mk_le_of_injective (inj _ hA)
    have h2 : Cardinal.mk (Set.range e) = aleph0 := by
      rw [Cardinal.mk_range_eq e e.injective, Cardinal.mk_nat]
    rw [← Cardinal.power_def, h2, hW] at h1
    refine h1.trans ?_
    have h3 : (aleph 1 : Cardinal.{0}) ≤ continuum := aleph_one_le_continuum
    exact (Cardinal.power_le_power_right h3).trans_eq continuum_power_aleph0
  refine ⟨key, ?_, ?_⟩
  · intro f hf
    have h := (key _ f hf).2
    simpa using h
  · refine ⟨fun i _ => i, fun i j h => ?_⟩
    simp [h]
