import OMAStatements.S_mo_487779
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_487779

lemma cont_fin (n : ℕ) (F : R → ℕ) (h : ∀ y y' : R, (∀ i < n, y i = y' i) → F y = F y') :
    Continuous F := by
  have e : F = (fun v : Fin n → ℕ => F (fun i => if h : i < n then v ⟨i, h⟩ else 0)) ∘
      (fun y : R => fun i : Fin n => y i) := by
    funext y
    apply h
    intro i hi
    simp [hi]
  rw [e]
  exact continuous_of_discreteTopology.comp (by fun_prop)

lemma hist_congr (n : ℕ) (y y' : R) (h : ∀ i < n, y i = y' i) :
    (List.range n).map y = (List.range n).map y' :=
  List.map_congr_left (fun i hi => h i (List.mem_range.1 hi))

lemma join_even (x y : R) (n : ℕ) : join x y (2 * n) = x n := by
  simp [join]

lemma join_odd (x y : R) (n : ℕ) : join x y (2 * n + 1) = y n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [join, h1, h2]

section pc
variable {G : Set (Set R)} (hG : Pointclass G)
include hG

lemma pc_iUnion {ι : Type} [Countable ι] [Nonempty ι] (X : ι → Set R) (h : ∀ i, X i ∈ G) :
    (⋃ i, X i) ∈ G := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iUnion_comp]
  exact hG.iUnion _ (fun n => h _)

lemma pc_iInter {ι : Type} [Countable ι] [Nonempty ι] (X : ι → Set R) (h : ∀ i, X i ∈ G) :
    (⋂ i, X i) ∈ G := by
  have := hG.compl _ (pc_iUnion hG (fun i => (X i)ᶜ) (fun i => hG.compl _ (h i)))
  simpa [Set.compl_iUnion] using this

lemma pc_union (X Y : Set R) (hX : X ∈ G) (hY : Y ∈ G) : X ∪ Y ∈ G := by
  rw [Set.union_eq_iUnion]
  exact pc_iUnion hG _ (fun b => by cases b <;> simpa)

lemma pc_inter (X Y : Set R) (hX : X ∈ G) (hY : Y ∈ G) : X ∩ Y ∈ G := by
  rw [Set.inter_eq_iInter]
  exact pc_iInter hG _ (fun b => by cases b <;> simpa)

end pc

/-- partial sums -/
def sg (z : R) (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), (z i + 1)

lemma sg_succ (z : R) (k : ℕ) : sg z (k + 1) = sg z k + (z (k + 1) + 1) := by
  unfold sg; rw [Finset.sum_range_succ]

lemma sg_zero (z : R) : sg z 0 = z 0 + 1 := by simp [sg]

lemma sg_mono (z : R) : StrictMono (sg z) :=
  strictMono_nat_of_lt_succ (fun k => by rw [sg_succ]; omega)

noncomputable def ch (S : Set ℕ) : R := by
  classical exact fun n => if n ∈ S then 1 else 0

lemma ch_congr (S T : Set ℕ) (n : ℕ) (h : n ∈ S ↔ n ∈ T) : ch S n = ch T n := by
  unfold ch
  by_cases h1 : n ∈ T
  · rw [if_pos (h.2 h1), if_pos h1]
  · rw [if_neg (fun h2 => h1 (h.1 h2)), if_neg h1]

lemma ch_inj : Function.Injective ch := by
  intro S T h
  ext n
  have := congrFun h n
  by_cases h1 : n ∈ S <;> by_cases h2 : n ∈ T <;> simp_all [ch]

def ps (z : R) : Set ℕ := Set.range (sg z)

lemma ps_congr (n : ℕ) (y y' : R) (h : ∀ i < n + 1, y i = y' i) (hn : n ∈ ps y) : n ∈ ps y' := by
  obtain ⟨k, hk⟩ := hn
  have hkn : k ≤ n := hk ▸ (sg_mono y).le_apply
  refine ⟨k, ?_⟩
  rw [← hk]
  unfold sg
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [h i (by have := Finset.mem_range.1 hi; omega)]

lemma cont_ch (F : Finset ℕ) : Continuous (fun z => ch (symmDiff (ps z) (F : Set ℕ))) := by
  refine continuous_pi (fun n => cont_fin (n + 1) _ (fun y y' h => ?_))
  have : n ∈ ps y ↔ n ∈ ps y' :=
    ⟨ps_congr n y y' h, ps_congr n y' y (fun i hi => (h i hi).symm)⟩
  exact ch_congr _ _ _ (by rw [Set.mem_symmDiff, Set.mem_symmDiff, this])

lemma cont_join {f g : R → R} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => join (f z) (g z)) := by
  refine continuous_pi (fun n => ?_)
  unfold join
  by_cases h : n % 2 = 0
  · simp only [h, if_true]; exact (continuous_apply _).comp hf
  · simp only [h, if_false]; exact (continuous_apply _).comp hg

def Good (r : R → R → Prop) (F : Finset ℕ) (S : Set ℕ) : Prop :=
  ∀ F' : Finset ℕ, ¬ r (ch (symmDiff S (F' : Set ℕ))) (ch (symmDiff S (F : Set ℕ)))

lemma good_exists (r : R → R → Prop) (hr : IsWellOrder R r) (S : Set ℕ) : ∃ F, Good r F S := by
  have wf : WellFounded r := IsWellFounded.wf
  obtain ⟨m, ⟨F, rfl⟩, hm⟩ := wf.has_min
    (Set.range (fun F : Finset ℕ => ch (symmDiff S (F : Set ℕ)))) ⟨_, ⟨∅, rfl⟩⟩
  exact ⟨F, fun F' => hm _ ⟨F', rfl⟩⟩

lemma good_unique (r : R → R → Prop) (hr : IsWellOrder R r) (S : Set ℕ) (F F' : Finset ℕ)
    (h : Good r F S) (h' : Good r F' S) : F = F' := by
  have h1 := h F'
  have h2 := h' F
  rcases trichotomous_of r (ch (symmDiff S (F : Set ℕ))) (ch (symmDiff S (F' : Set ℕ))) with h | h | h
  · exact absurd h h2
  · exact Finset.coe_injective (symmDiff_right_injective S (ch_inj h))
  · exact absurd h h1

lemma good_shift (r : R → R → Prop) (S : Set ℕ) (F : Finset ℕ) (a : ℕ)
    (h : Good r F (symmDiff S {a})) : Good r (symmDiff {a} F) S := by
  intro F'
  have := h (symmDiff {a} F')
  simpa [Finset.coe_symmDiff, symmDiff_assoc, symmDiff_symmDiff_cancel_left] using this

lemma card_flip (F : Finset ℕ) (a : ℕ) : Even (symmDiff {a} F).card ↔ ¬ Even F.card := by
  by_cases h : a ∈ F
  · have e : symmDiff {a} F = F.erase a := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]; grind
    rw [e, ← Finset.card_erase_add_one h, Nat.even_add_one, not_not]
  · have e : symmDiff {a} F = insert a F := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; grind
    rw [e, Finset.card_insert_of_notMem h, Nat.even_add_one]

def P (r : R → R → Prop) (S : Set ℕ) : Prop := ∃ F : Finset ℕ, Even F.card ∧ Good r F S

lemma P_flip (r : R → R → Prop) (hr : IsWellOrder R r) (S : Set ℕ) (a : ℕ) :
    P r (symmDiff S {a}) ↔ ¬ P r S := by
  obtain ⟨F, hF⟩ := good_exists r hr (symmDiff S {a})
  have hF' := good_shift r S F a hF
  have h1 : P r (symmDiff S {a}) ↔ Even F.card :=
    ⟨fun ⟨F1, h, h'⟩ => good_unique r hr _ _ _ h' hF ▸ h, fun h => ⟨F, h, hF⟩⟩
  have h2 : P r S ↔ Even (symmDiff {a} F).card :=
    ⟨fun ⟨F1, h, h'⟩ => good_unique r hr _ _ _ h' hF' ▸ h, fun h => ⟨_, h, hF'⟩⟩
  rw [h1, h2, card_flip, not_not]

lemma payoff_mem {G : Set (Set R)} (hG : Pointclass G) (r : R → R → Prop) (h : code r ∈ G) :
    {z | P r (ps z)} ∈ G := by
  have e : {z | P r (ps z)} = ⋃ F : Finset ℕ, ({z | Even F.card} ∩ ⋂ F' : Finset ℕ,
      ((fun z => join (ch (symmDiff (ps z) (F' : Set ℕ))) (ch (symmDiff (ps z) (F : Set ℕ)))) ⁻¹'
        code r)ᶜ) := by
    ext z
    simp [P, Good, code, join_even, join_odd]
  rw [e]
  refine pc_iUnion hG _ (fun F => pc_inter hG _ _ (hG.isOpen_mem _ isOpen_const)
    (pc_iInter hG _ (fun F' => hG.compl _ (hG.preimage _ ?_ _ h))))
  exact cont_join (cont_ch F') (cont_ch F)

lemma ps_step (z z' : R) (m : ℕ) (h0 : ∀ i < m, z' i = z i) (h1 : z m = 0)
    (h2 : z' m = z (m + 1) + 1) (h3 : ∀ i, m < i → z' i = z (i + 1)) :
    ps z' = symmDiff (ps z) {sg z m} := by
  have a1 : ∀ k < m, sg z' k = sg z k := fun k hk =>
    Finset.sum_congr rfl (fun i hi => by rw [h0 i (by have := Finset.mem_range.1 hi; omega)])
  have a2 : ∀ d, sg z' (m + d) = sg z (m + d + 1) := by
    intro d
    induction d with
    | zero =>
      rcases m with _ | m
      · simp only [Nat.add_zero, sg_succ, sg_zero] at *; omega
      · have := a1 m (by omega)
        simp only [Nat.add_zero, sg_succ] at *; omega
    | succ d ih =>
      rw [← Nat.add_assoc, sg_succ, ih, sg_succ z (m + d + 1), h3 _ (by omega)]
  have inj := (sg_mono z).injective
  ext n
  simp only [Set.mem_symmDiff, Set.mem_singleton_iff, ps, Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    left
    rcases lt_or_ge k m with hk | hk
    · rw [a1 k hk]
      exact ⟨⟨k, rfl⟩, fun h => by have := inj h; omega⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [a2]
      exact ⟨⟨_, rfl⟩, fun h => by have := inj h; omega⟩
  · rintro (⟨⟨k, rfl⟩, h⟩ | ⟨rfl, h⟩)
    · rcases lt_trichotomy k m with hk | hk | hk
      · exact ⟨k, a1 k hk⟩
      · exact absurd (by rw [hk]) h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
        exact ⟨m + d, a2 d⟩
    · exact absurd ⟨m, rfl⟩ h

def st (s : List ℕ → ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([0], [s [0] + 1])
  | n + 1 => ((st s n).1 ++ [s (st s n).2], (st s n).2 ++ [s ((st s n).1 ++ [s (st s n).2])])

lemma steal (s : List ℕ → ℕ) : ∃ y y' : R, y 0 = 0 ∧ y' 0 = s ((List.range 1).map y) + 1 ∧
    (∀ n, y (n + 1) = s ((List.range (n + 1)).map y')) ∧
    (∀ n, y' (n + 1) = s ((List.range (n + 2)).map y)) := by
  let y : R := fun n => Nat.casesOn n 0 (fun n => s (st s n).2)
  let y' : R := fun n => Nat.casesOn n (s [0] + 1) (fun n => s (st s (n + 1)).1)
  have H : ∀ n, (List.range (n + 1)).map y = (st s n).1 ∧
      (List.range (n + 1)).map y' = (st s n).2 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  refine ⟨y, y', rfl, rfl, fun n => ?_, fun n => ?_⟩
  · rw [(H n).2]
  · rw [(H (n + 1)).1]

lemma undet (r : R → R → Prop) (hr : IsWellOrder R r) : ¬ Determined {z | P r (ps z)} := by
  rintro (⟨s, hs⟩ | ⟨s, hs⟩)
  · obtain ⟨y, y', h0, h1, h2, h3⟩ := steal s
    have a := hs y
    have b := hs y'
    simp only [Set.mem_setOf_eq] at a b
    rw [ps_step (join (fun n => s ((List.range n).map y)) y) _ 1 ?_ ?_ ?_ ?_, P_flip r hr] at b
    · exact b a
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [join]
    · exact h0
    · exact h1
    · intro i hi
      obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * (k + 1) ∨ i = 2 * (k + 1) + 1 := ⟨i / 2 - 1, by omega⟩
      · rw [join_even, join_odd, h2]
      · rw [join_odd, show 2 * (k + 1) + 1 + 1 = 2 * (k + 2) by ring, join_even, h3]
  · obtain ⟨y, y', h0, h1, h2, h3⟩ := steal s
    have a := hs y
    have b := hs y'
    simp only [Set.mem_setOf_eq] at a b
    rw [ps_step (join y (fun n => s ((List.range (n + 1)).map y))) _ 0 ?_ ?_ ?_ ?_,
      P_flip r hr] at b
    · exact b a
    · intro i hi; omega
    · exact h0
    · exact h1
    · intro i hi
      obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k + 1 ∨ i = 2 * (k + 1) := ⟨(i - 1) / 2, by omega⟩
      · rw [join_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, join_even, h2]
      · rw [join_even, join_odd, h3]

lemma part3 (G : Set (Set R)) (hG : Pointclass G) (h : ∃ r, IsWellOrder R r ∧ code r ∈ G) :
    ∃ X ∈ G, ¬ Determined X := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, payoff_mem hG r h, undet r hr⟩

lemma part1 (M N : Set (Set R)) (hM : Pointclass M) (hN : Pointclass N) (A B : Set R)
    (hA : A ∈ M) (hA' : A ∉ N) (hB : B ∈ N) (hB' : B ∉ M) (G : Set (Set R)) (hG : Pointclass G)
    (hAG : A ∈ G) (hBG : B ∈ G) : ∃ X ∈ G, ¬ Determined X := by
  have ce : Continuous (fun z : R => (fun n => z (2 * n) : R)) := by fun_prop
  have co : Continuous (fun z : R => (fun n => z (2 * n + 1) : R)) := by fun_prop
  have a := hG.preimage _ ce _ hAG
  have b := hG.preimage _ co _ hBG
  refine ⟨_, pc_union hG _ _ (pc_inter hG _ _ a (hG.compl _ b))
    (pc_inter hG _ _ (hG.compl _ a) b), ?_⟩
  rintro (⟨s, hs⟩ | ⟨s, hs⟩)
  · apply hB'
    have c : Continuous (fun y : R => (fun n => s ((List.range n).map y) : R)) :=
      continuous_pi (fun n => cont_fin n _ (fun y y' h => by rw [hist_congr n y y' h]))
    convert hM.compl _ (hM.preimage _ c _ hA) using 1
    ext y
    have := hs y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, join_even,
      join_odd] at this ⊢
    tauto
  · apply hA'
    have c : Continuous (fun y : R => (fun n => s ((List.range (n + 1)).map y) : R)) :=
      continuous_pi (fun n => cont_fin (n + 1) _ (fun y y' h => by rw [hist_congr (n + 1) y y' h]))
    convert hN.preimage _ c _ hB using 1
    ext y
    have := hs y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, join_even,
      join_odd] at this ⊢
    tauto

lemma key (G : Set (Set R)) (hG : Pointclass G) (dG : AD G) (r : R → R → Prop)
    (hr : IsWellOrder R r) : code r ∉ G := by
  intro h
  obtain ⟨X, hX, hd⟩ := part3 G hG ⟨r, hr, h⟩
  exact hd (dG X hX)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_487779.main := by
  intro M N hM hN dM dN A B hA hA' hB hB'
  refine ⟨OMA_Helpers.part1 M N hM hN A B hA hA' hB hB',
    fun r hr => ⟨OMA_Helpers.key M hM dM r hr, OMA_Helpers.key N hN dN r hr, ?_⟩,
    OMA_Helpers.part3⟩
  rintro X (hX | hX) ⟨f, hf, e⟩
  · exact OMA_Helpers.key M hM dM r hr (e ▸ hM.preimage f hf X hX)
  · exact OMA_Helpers.key N hN dN r hr (e ▸ hN.preimage f hf X hX)
