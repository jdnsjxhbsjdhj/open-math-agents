import OMAStatements.S_mo_515011

open OMA.S_mo_515011

private lemma shier_zero {U : Type*} (S_step : Set U → Set U) :
    SHier S_step 0 = ∅ := by
  simp [SHier, Ordinal.limitRecOn_zero]

private lemma shier_succ {U : Type*} (S_step : Set U → Set U) (a : Ordinal.{0}) :
    SHier S_step (a + 1) = S_step (SHier S_step a) :=
  Ordinal.limitRecOn_add_one a _ _ _

private lemma shier_limit {U : Type*} (S_step : Set U → Set U) {l : Ordinal.{0}}
    (hl : Order.IsSuccLimit l) :
    SHier S_step l = ⋃ a : {x : Ordinal.{0} // x < l}, SHier S_step a.val := by
  simp [SHier, Ordinal.limitRecOn_limit _ _ _ _ hl]

private lemma shier_trans {U : Type*} (mem : U → U → Prop) (S_step : Set U → Set U)
    (htrans : ∀ X : Set U, IsTransSet mem X → IsTransSet mem (S_step X)) :
    ∀ a : Ordinal.{0}, IsTransSet mem (SHier S_step a) := by
  intro a
  refine Ordinal.limitRecOn a ?_ ?_ ?_
  · rw [shier_zero]
    intro y hy
    exact False.elim hy
  · intro b ih
    rw [shier_succ]
    exact htrans _ ih
  · intro l hl ih
    rw [shier_limit S_step hl]
    intro y hy z hz
    rcases Set.mem_iUnion.mp hy with ⟨⟨b, hb⟩, hby⟩
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, ih b hb y hby z hz⟩

private lemma shier_mono {U : Type*} (mem : U → U → Prop) (S_step : Set U → Set U)
    (htrans : ∀ X : Set U, IsTransSet mem X → IsTransSet mem (S_step X))
    (hsub : ∀ X : Set U, IsTransSet mem X → X ⊆ S_step X) :
    ∀ a b : Ordinal.{0}, a ≤ b → SHier S_step a ⊆ SHier S_step b := by
  intro a b hab
  revert a
  refine Ordinal.limitRecOn b ?_ ?_ ?_
  · intro a ha
    have : a = 0 := le_antisymm ha (zero_le (a := a))
    subst this
    exact Set.Subset.rfl
  · intro c ih a ha
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact Set.Subset.rfl
    · have hle : a ≤ c := Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])
      rw [shier_succ]
      exact (ih a hle).trans (hsub _ (shier_trans mem S_step htrans c))
  · intro l hl ih a ha
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact Set.Subset.rfl
    · rw [shier_limit S_step hl]
      intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨a, hlt⟩, hy⟩

private lemma shier_add_nat {U : Type*} (S_step : Set U → Set U) (a : Ordinal.{0}) :
    ∀ n : ℕ, SHier S_step (a + (n : Ordinal.{0})) = S_step^[n] (SHier S_step a) := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsucc : a + ((n + 1 : ℕ) : Ordinal.{0}) = (a + (n : Ordinal.{0})) + 1 := by
      rw [Nat.cast_succ, ← add_assoc]
    rw [hsucc, shier_succ, ih, Function.iterate_succ_apply']

private lemma shier_add_omega {U : Type*} (mem : U → U → Prop) (S_step : Set U → Set U)
    (htrans : ∀ X : Set U, IsTransSet mem X → IsTransSet mem (S_step X))
    (hsub : ∀ X : Set U, IsTransSet mem X → X ⊆ S_step X)
    (a : Ordinal.{0}) :
    SHier S_step (a + Ordinal.omega0) = Rud S_step (SHier S_step a) := by
  have hl : Order.IsSuccLimit (a + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add a Ordinal.isSuccLimit_omega0
  rw [shier_limit S_step hl]
  ext x
  simp only [Set.mem_iUnion, Rud]
  constructor
  · rintro ⟨⟨b, hb⟩, hbx⟩
    have hex : ∃ n : ℕ, b < a + (n : Ordinal.{0}) := by
      by_cases hba : b < a
      · refine ⟨0, by simpa using hba⟩
      · push Not at hba
        have hsub_lt : b - a < Ordinal.omega0 := by
          have : a + (b - a) < a + Ordinal.omega0 := by
            rw [Ordinal.add_sub_cancel_of_le hba]; exact hb
          exact (add_lt_add_iff_left a).mp this
        rcases Ordinal.lt_omega0.mp hsub_lt with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        rw [← Ordinal.add_sub_cancel_of_le hba, hn]
        exact (add_lt_add_iff_left a).mpr (by exact_mod_cast Nat.lt_succ_self n)
    rcases hex with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← shier_add_nat S_step a n]
    exact shier_mono mem S_step htrans hsub b (a + (n : Ordinal.{0})) (le_of_lt hn) hbx
  · rintro ⟨n, hnx⟩
    have hn_lt : a + (n : Ordinal.{0}) < a + Ordinal.omega0 :=
      (add_lt_add_iff_left a).mpr (Ordinal.natCast_lt_omega0 n)
    refine ⟨⟨a + (n : Ordinal.{0}), hn_lt⟩, ?_⟩
    rw [shier_add_nat S_step a n]
    exact hnx

theorem OMA.solution : type_of% @OMA.S_mo_515011.main := by
  intro U mem S_step htrans hsub hmem
  have ht : ∀ a : Ordinal.{0}, IsTransSet mem (SHier S_step a) :=
    shier_trans mem S_step htrans
  have hm : ∀ a b : Ordinal.{0}, a ≤ b → SHier S_step a ⊆ SHier S_step b :=
    shier_mono mem S_step htrans hsub
  have hmem_lt : ∀ a b : Ordinal.{0}, a < b → MemSet mem (SHier S_step a) (SHier S_step b) := by
    intro a b hab
    have hsucc_le : a + 1 ≤ b := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt hab
    have h1 : MemSet mem (SHier S_step a) (SHier S_step (a + 1)) := by
      rw [shier_succ]
      exact hmem _ (ht a)
    rcases h1 with ⟨s, hs, hiff⟩
    exact ⟨s, hm (a + 1) b hsucc_le hs, hiff⟩
  have hnat : ∀ n : ℕ, SHier S_step (n : Ordinal.{0}) = S_step^[n] ∅ := by
    intro n
    have h := shier_add_nat S_step 0 n
    rwa [zero_add, shier_zero] at h
  have homega : SHier S_step Ordinal.omega0 = Rud S_step ∅ := by
    have h := shier_add_omega mem S_step htrans hsub 0
    rwa [zero_add, shier_zero] at h
  have hadd_omega : ∀ a : Ordinal.{0}, SHier S_step (a + Ordinal.omega0) = Rud S_step (SHier S_step a) :=
    shier_add_omega mem S_step htrans hsub
  have hinj : (∀ X : Set U, ¬ MemSet mem X X) → Function.Injective (SHier S_step) := by
    intro hno a b heq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have h1 := hmem_lt a b hlt
      rw [heq] at h1
      exact False.elim (hno _ h1)
    · rfl
    · have h1 := hmem_lt b a hgt
      rw [heq] at h1
      exact False.elim (hno _ h1)
  exact ⟨ht, hm, hmem_lt, hnat, homega, hadd_omega, hinj⟩
