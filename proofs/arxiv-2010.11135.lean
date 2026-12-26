import OMAStatements.S_arxiv_2010_11135

open OMA.S_arxiv_2010_11135
open Relation

namespace OMA.P_arxiv_2010_11135

variable {n p : ℕ}

def total {k : ℕ} (f : Fin k → ℕ) : ℕ := ∑ i, f i

def Balance (A B : ShadowParams n p) : Prop :=
  A.g + total B.m = B.g + total A.m ∧
  A.b + (total B.c + total B.v) = B.b + (total A.c + total A.v)

def Coords (A B : ShadowParams n p) : Prop :=
  (∀ i, A.m i ≤ B.m i) ∧ (∀ i, A.c i ≤ B.c i) ∧ (∀ i, A.v i ≤ B.v i)

theorem balance_iff (A B : ShadowParams n p) :
    Balance A B ↔ ambientInvariant A = ambientInvariant B ∧ surfaceEuler A = surfaceEuler B := by
  simp only [Balance, ambientInvariant, surfaceEuler, ← Nat.cast_sum, total, Fin.sum_univ_three]
  omega

theorem balance_trans {A B C : ShadowParams n p} (h : Balance A B) (k : Balance B C) :
    Balance A C := by
  unfold Balance at *
  constructor <;> omega

theorem balance_symm {A B : ShadowParams n p} (h : Balance A B) : Balance B A :=
  ⟨h.1.symm, h.2.symm⟩

theorem total_mono {k : ℕ} {f g : Fin k → ℕ} (h : ∀ i, f i ≤ g i) : total f ≤ total g :=
  Finset.sum_le_sum fun i _ ↦ h i

theorem inc_bound {k : ℕ} {f : Fin k → ℕ} (i : Fin k) (p g : ℕ)
    (h : ∀ j, f j + p ≤ g) (j : Fin k) :
    Function.update f i (f i + 1) j + p ≤ g + 1 := by
  by_cases e : j = i
  · subst j
    have := h i
    simp
    omega
  · have := h j
    rw [Function.update_of_ne e]
    omega

theorem inc_mono {k : ℕ} {f g : Fin k → ℕ} (h : ∀ j, f j ≤ g j) {i : Fin k}
    (hi : f i < g i) (j : Fin k) : Function.update f i (f i + 1) j ≤ g j := by
  by_cases e : j = i <;> simp [Function.update_apply, e, h, hi]

theorem le_inc {k : ℕ} (f : Fin k → ℕ) (i j : Fin k) :
    f j ≤ Function.update f i (f i + 1) j := by
  by_cases e : j = i <;> simp [Function.update_apply, e]

theorem total_inc {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    total (Function.update f i (f i + 1)) = total f + 1 := by
  unfold total
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  omega

theorem step_props {A B : ShadowParams n p} (h : ForwardMove A B) :
    Balance A B ∧ Coords A B := by
  cases h <;> rename_i i hg hm hb hc hv <;>
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    try simp only [Coords, hg, hm, hb, hc, hv, total_inc]
  all_goals first | omega | exact ⟨fun _ ↦ le_inc _ _ _, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ |
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_inc _ _ _, fun _ ↦ le_rfl⟩ |
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_inc _ _ _⟩

theorem param_le {A B : ShadowParams n p} (h : Balance A B) (k : Coords A B) : ParamLe A B := by
  have hm := total_mono k.1
  have hc := total_mono k.2.1
  have hv := total_mono k.2.2
  exact ⟨by have := h.1; omega, k.1, by have := h.2; omega, k.2⟩

theorem forward_props {A B : ShadowParams n p} (h : ReflTransGen ForwardMove A B) :
    Balance A B ∧ Coords A B := by
  induction h with
  | refl => exact ⟨⟨rfl, rfl⟩, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | tail _ h ih =>
    obtain ⟨k, m, c, v⟩ := step_props h
    exact ⟨balance_trans ih.1 k, fun i ↦ (ih.2.1 i).trans (m i),
      fun i ↦ (ih.2.2.1 i).trans (c i), fun i ↦ (ih.2.2.2 i).trans (v i)⟩

theorem reach {A B : ShadowParams n p} (h : Balance A B) (l : Coords A B) :
    ReflTransGen ForwardMove A B := by
  classical
  generalize he : B.g + B.b - (A.g + A.b) = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    have bound := param_le h l
    have step (E : ShadowParams n p) (f : ForwardMove A E) (le : Coords E B) :
        ReflTransGen ForwardMove A B := by
      have be := balance_trans (balance_symm (step_props f).1) h
      have ⟨eg, _, eb, _⟩ := param_le be le
      have dec : B.g + B.b - (E.g + E.b) < k := by
        cases f <;> omega
      exact (ih _ dec be le rfl).head f
    by_cases hm : ∃ i, A.m i < B.m i
    · obtain ⟨i, hi⟩ := hm
      let E : ShadowParams n p :=
        { A with g := A.g + 1, m := Function.update A.m i (A.m i + 1)
                 hm := inc_bound i p A.g A.hm }
      exact step E (.coreStab A i E rfl rfl rfl rfl rfl) ⟨inc_mono l.1 hi, l.2⟩
    by_cases hc : ∃ i, A.c i < B.c i
    · obtain ⟨i, hi⟩ := hc
      let E : ShadowParams n p :=
        { A with b := A.b + 1, c := Function.update A.c i (A.c i + 1)
                 hc := inc_bound i 0 A.b (by simpa using A.hc) }
      exact step E (.interiorPert A i E rfl rfl rfl rfl rfl)
        ⟨l.1, inc_mono l.2.1 hi, l.2.2⟩
    by_cases hv : ∃ j, A.v j < B.v j
    · obtain ⟨j, hj⟩ := hv
      let E : ShadowParams n p :=
        { A with b := A.b + 1, v := Function.update A.v j (A.v j + 1)
                 hc := fun i ↦ (A.hc i).trans (Nat.le_succ _) }
      exact step E (.markovPert A j E rfl rfl rfl rfl rfl)
        ⟨l.1, l.2.1, inc_mono l.2.2 hj⟩
    have em : A.m = B.m := funext fun i ↦ (l.1 i).antisymm (le_of_not_gt fun hi ↦ hm ⟨i, hi⟩)
    have ec : A.c = B.c := funext fun i ↦ (l.2.1 i).antisymm (le_of_not_gt fun hi ↦ hc ⟨i, hi⟩)
    have ev : A.v = B.v := funext fun j ↦ (l.2.2 j).antisymm (le_of_not_gt fun hj ↦ hv ⟨j, hj⟩)
    have eg := h.1
    have eb := h.2
    rw [em] at eg
    rw [ec, ev] at eb
    have e : A = B := by
      have : A.g = B.g := by omega
      have : A.b = B.b := by omega
      cases A
      cases B
      simp_all
    subst B
    exact .refl

theorem common {A B : ShadowParams n p} (h : Balance A B) :
    ∃ D : ShadowParams n p, ReflTransGen ForwardMove A D ∧ ReflTransGen ForwardMove B D ∧
      ∀ R : ShadowParams n p, ReflTransGen ForwardMove A R →
        ReflTransGen ForwardMove B R → ParamLe D R := by
  let m i := max (A.m i) (B.m i)
  let c i := max (A.c i) (B.c i)
  let v j := max (A.v j) (B.v j)
  let g := A.g + total m - total A.m
  let b := A.b + (total c + total v) - (total A.c + total A.v)
  have am : ∀ i, A.m i ≤ m i := fun _ ↦ le_max_left _ _
  have bm : ∀ i, B.m i ≤ m i := fun _ ↦ le_max_right _ _
  have ac : ∀ i, A.c i ≤ c i := fun _ ↦ le_max_left _ _
  have bc : ∀ i, B.c i ≤ c i := fun _ ↦ le_max_right _ _
  have av : ∀ j, A.v j ≤ v j := fun _ ↦ le_max_left _ _
  have bv : ∀ j, B.v j ≤ v j := fun _ ↦ le_max_right _ _
  have hg : A.g + total m = g + total A.m := by
    have := total_mono am
    dsimp [g]
    omega
  have hb : A.b + (total c + total v) = b + (total A.c + total A.v) := by
    have := total_mono ac
    have := total_mono av
    dsimp [b]
    omega
  have ag : A.g ≤ g := by have := total_mono am; omega
  have bg : B.g ≤ g := by have := total_mono bm; have := h.1; omega
  have ab : A.b ≤ b := by have := total_mono ac; have := total_mono av; omega
  have bb : B.b ≤ b := by have := total_mono bc; have := total_mono bv; have := h.2; omega
  let D : ShadowParams n p :=
    ⟨g, m, b, c, v, fun i ↦ by
      change max (A.m i) (B.m i) + p ≤ g
      rw [← max_add_add_right]
      exact max_le (le_trans (A.hm i) ag) (le_trans (B.hm i) bg),
    fun i ↦ max_le ((A.hc i).trans ab) ((B.hc i).trans bb)⟩
  have ad : Balance A D := ⟨hg, hb⟩
  refine ⟨D, reach ad ⟨am, ac, av⟩, reach (balance_trans (balance_symm h) ad) ⟨bm, bc, bv⟩,
    fun R ar br ↦ ?_⟩
  obtain ⟨ar, ma, ca, va⟩ := forward_props ar
  obtain ⟨_, mb, cb, vb⟩ := forward_props br
  exact param_le (balance_trans (balance_symm ad) ar)
    ⟨fun i ↦ max_le (ma i) (mb i), fun i ↦ max_le (ca i) (cb i), fun j ↦ max_le (va j) (vb j)⟩

theorem move_balance {A B : ShadowParams n p} (h : MoveEquiv A B) : Balance A B := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ h ih =>
    exact balance_trans ih (h.elim (fun f ↦ (step_props f).1) (fun f ↦ balance_symm (step_props f).1))

theorem forward_equiv {A B : ShadowParams n p} (h : ReflTransGen ForwardMove A B) :
    MoveEquiv A B ∧ MoveEquiv B A := by
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ h ih => exact ⟨ih.1.tail (Or.inl h), ih.2.head (Or.inr h)⟩

end OMA.P_arxiv_2010_11135

open OMA.P_arxiv_2010_11135

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_11135.main := by
  intro n p A B
  have join_equiv (D : ShadowParams n p) (a : ReflTransGen ForwardMove A D)
      (b : ReflTransGen ForwardMove B D) : MoveEquiv A B :=
    (forward_equiv a).1.trans (forward_equiv b).2
  refine ⟨⟨fun h ↦ (balance_iff A B).mp (move_balance h), fun h ↦ ?_⟩,
    ⟨fun h ↦ common (move_balance h), ?_⟩⟩
  · obtain ⟨D, a, b, _⟩ := common ((balance_iff A B).mpr h)
    exact join_equiv D a b
  · rintro ⟨D, a, b, _⟩
    exact join_equiv D a b
