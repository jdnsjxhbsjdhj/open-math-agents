import OMAStatements.S_mo_395421

open OMA.S_mo_395421

theorem OMA.solution : type_of% @OMA.S_mo_395421.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z _ E1 E2 h
    let q := QuotientAddGroup.lift E1 (QuotientAddGroup.mk' E2) (by
      intro z hz
      exact (QuotientAddGroup.eq_zero_iff z).mpr (h hz))
    have hq (z : Z) : q (QuotientAddGroup.mk z) = QuotientAddGroup.mk z := rfl
    have hs : Function.Surjective q := by
      intro x
      induction x using QuotientAddGroup.induction_on with
      | _ z => exact ⟨QuotientAddGroup.mk z, hq z⟩
    have hk : q.ker = E2.map (QuotientAddGroup.mk' E1) := by
      ext x
      induction x using QuotientAddGroup.induction_on with
      | _ z =>
        constructor
        · intro hz
          exact ⟨z, (QuotientAddGroup.eq_zero_iff z).mp hz, rfl⟩
        · rintro ⟨y, hy, he⟩
          change q (QuotientAddGroup.mk z) = 0
          change QuotientAddGroup.mk y = QuotientAddGroup.mk z at he
          rw [← he, hq]
          exact (QuotientAddGroup.eq_zero_iff y).mpr hy
    refine ⟨q, hs, hq, hk, ⟨QuotientAddGroup.quotientKerEquivOfSurjective q hs⟩, ?_⟩
    let i := (QuotientAddGroup.mk' E1).comp E2.subtype
    have hir : i.range = q.ker := by
      rw [hk]
      ext x
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z, z.property, hz⟩
      · rintro ⟨z, hz, he⟩
        exact ⟨⟨z, hz⟩, he⟩
    have hik : i.ker = E1.comap E2.subtype := by
      ext z
      exact QuotientAddGroup.eq_zero_iff (z : Z)
    change i.range = q.ker ∧ i.ker = E1.comap E2.subtype ∧ _
    refine ⟨hir, hik, ?_⟩
    rw [← hir, ← hik]
    exact ⟨QuotientAddGroup.quotientKerEquivRange i⟩
  · intro Z W _ _ pair
    refine ⟨⟨QuotientAddGroup.lift (numKer pair) pair le_rfl, fun _ => rfl, ?_⟩, ?_⟩
    · intro x
      induction x using QuotientAddGroup.induction_on with
      | _ z => exact fun hz => (QuotientAddGroup.eq_zero_iff z).mpr hz
    · intro E h z hz
      exact h z hz
  · let pair : (ℤ × ℤ) →+ (ℤ →+ ℤ) :=
      { toFun := fun p =>
          { toFun := fun c => p.1 * c
            map_zero' := Int.mul_zero _
            map_add' := fun _ _ => Int.mul_add _ _ _ }
        map_zero' := by
          apply AddMonoidHom.ext
          intro c
          exact Int.zero_mul c
        map_add' := by
          intro p q
          apply AddMonoidHom.ext
          intro c
          exact Int.add_mul p.1 q.1 c }
    let E : AddSubgroup (ℤ × ℤ) :=
      { carrier := {p | p.1 = 0 ∧ ∃ k : ℤ, p.2 = 2 * k}
        zero_mem' := ⟨rfl, 0, by norm_num⟩
        add_mem' := by
          rintro p q ⟨hp, k, hk⟩ ⟨hq, l, hl⟩
          change p.1 + q.1 = 0 ∧ ∃ m : ℤ, p.2 + q.2 = 2 * m
          exact ⟨by omega, k + l, by omega⟩
        neg_mem' := by
          rintro p ⟨hp, k, hk⟩
          change -p.1 = 0 ∧ ∃ m : ℤ, -p.2 = 2 * m
          exact ⟨by omega, -k, by omega⟩ }
    have hzero (p : ℤ × ℤ) (hp : p.1 = 0) : pair p = 0 := by
      apply AddMonoidHom.ext
      intro c
      change p.1 * c = 0
      rw [hp, zero_mul]
    have hE : E ≤ numKer pair := fun p hp => hzero p hp.1
    refine ⟨⊥, E, pair, lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne hE ?_, ?_, hE⟩
    · intro he
      have hw : ((0, 2) : ℤ × ℤ) ∈ E := ⟨rfl, 1, by norm_num⟩
      rw [← he] at hw
      have hz := (AddSubgroup.mem_bot.mp hw)
      have htwo := congrArg Prod.snd hz
      norm_num at htwo
    · intro he
      have hw : ((0, 1) : ℤ × ℤ) ∈ numKer pair := hzero _ rfl
      rw [← he] at hw
      obtain ⟨_, k, hk⟩ := hw
      change (1 : ℤ) = 2 * k at hk
      omega
    · intro p hp
      have hz := AddSubgroup.mem_bot.mp hp
      exact hzero p (congrArg Prod.fst hz)
