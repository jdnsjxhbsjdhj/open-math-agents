import OMAStatements.S_mo_77444

open OMA.S_mo_77444

namespace OMA.P77444

theorem unip {l : ℕ} [Fact l.Prime] {n : ℕ} (g : GL (Fin n) (ZMod l))
    (hg : IsNilpotent ((g : Matrix (Fin n) (Fin n) (ZMod l)) - 1)) : ∃ k : ℕ, g ^ l ^ k = 1 := by
  cases n with
  | zero => exact ⟨0, Units.ext (by ext i; exact i.elim0)⟩
  | succ n =>
    obtain ⟨m, hm⟩ := hg
    refine ⟨m, Units.ext ?_⟩
    have hle : m ≤ l ^ m := (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have h1 : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod l)) =
        1 + ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod l)) - 1) := by abel
    rw [h1, add_pow_char_pow_of_commute l m (Commute.one_left _), one_pow, pow_eq_zero_of_le hle hm,
      add_zero]

theorem gen {l : ℕ} [Fact l.Prime] {n : ℕ} (S : Set (GL (Fin n) (ZMod l)))
    (hS : ∀ g ∈ S, IsNilpotent ((g : Matrix (Fin n) (Fin n) (ZMod l)) - 1)) :
    ⨆ P : Sylow l (Subgroup.closure S), (P : Subgroup (Subgroup.closure S)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← Subgroup.closure_closure_coe_preimage (k := S), Subgroup.closure_le]
  intro x hx
  obtain ⟨k, hk⟩ := unip (x : GL (Fin n) (ZMod l)) (hS _ hx)
  have hk' : x ^ l ^ k = 1 := Subtype.ext (by simp [hk])
  have hp : IsPGroup l (Subgroup.zpowers x) :=
    IsPGroup.of_card_dvd_pow (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hk')
  obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
  exact le_iSup (fun P : Sylow l (Subgroup.closure S) => (P : Subgroup (Subgroup.closure S))) Q
    (hQ (Subgroup.mem_zpowers x))

end OMA.P77444

theorem OMA.solution : type_of% @OMA.S_mo_77444.main := by
  intro l _ n
  exact ⟨fun g hg => OMA.P77444.unip g hg, fun S hS => OMA.P77444.gen S hS⟩
