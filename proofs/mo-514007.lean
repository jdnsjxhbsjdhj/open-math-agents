import OMAStatements.S_mo_514007
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_514007

lemma range_map_succ (f : ℕ → ℕ) (n : ℕ) :
    (List.range (n+1)).map f = f 0 :: (List.range n).map (fun k => f (k+1)) := by
  rw [List.range_succ_eq_map]
  simp [Function.comp_def]

lemma child_wf {T : Set (List ℕ)} (h : IsWfTree T) {a : ℕ} (ha : [a] ∈ T) :
    IsWfTree (child T a) := by
  refine ⟨ha, fun σ b hb => h.2.1 (a :: σ) b hb, ?_⟩
  rintro ⟨f, hf⟩
  refine h.2.2 ⟨fun n => Nat.casesOn n a f, fun n => ?_⟩
  cases n with
  | zero => simpa using h.1
  | succ n => rw [range_map_succ]; exact hf n

def rel (S T : Set (List ℕ)) : Prop := IsWfTree T ∧ ∃ a, [a] ∈ T ∧ S = child T a

lemma chain_mem (g : ℕ → Set (List ℕ)) (f : ℕ → ℕ) (h0 : ∀ n, [] ∈ g n)
    (hg : ∀ n, g (n+1) = child (g n) (f n)) :
    ∀ n k, (List.range n).map (fun i => f (k + i)) ∈ g k := by
  intro n
  induction n with
  | zero => intro k; simpa using h0 k
  | succ n ih =>
    intro k
    rw [range_map_succ]
    have := ih (k+1)
    rw [hg k] at this
    have e : (fun i => f (k + 1 + i)) = (fun i => f (k + (i + 1))) := by
      funext i; congr 1; omega
    rw [e] at this
    exact this

lemma rel_wf : WellFounded rel := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨g, hg⟩ => ?_⟩
  choose hw f hf hc using hg
  refine (hw 0).2.2 ⟨f, fun n => ?_⟩
  simpa using chain_mem g f (fun n => (hw n).1) hc n 0

lemma tree_ind {P : Set (List ℕ) → Prop}
    (h : ∀ T, IsWfTree T → (∀ a, [a] ∈ T → P (child T a)) → P T) :
    ∀ T, IsWfTree T → P T := by
  intro T
  induction T using rel_wf.induction with
  | _ T ih => exact fun hT => h T hT fun a ha => ih _ ⟨hT, a, ha, rfl⟩ (child_wf hT ha)

lemma exists_coding : ∃ v, IsCoding v := by
  refine ⟨rel_wf.fix fun T v => ZFSet.range
    (fun a : {a : ℕ // IsWfTree T ∧ [a] ∈ T} => v (child T a.1) ⟨a.2.1, a.1, a.2.2, rfl⟩), ?_⟩
  intro T hT y
  rw [WellFounded.fix_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a, h1, h2⟩, rfl⟩
    exact ⟨a, h2, rfl⟩
  · rintro ⟨a, h2, rfl⟩
    exact ⟨⟨a, hT, h2⟩, rfl⟩

lemma coding_unique {v w} (hv : IsCoding v) (hw : IsCoding w) :
    ∀ T, IsWfTree T → v T = w T := by
  refine tree_ind fun T hT ih => ?_
  ext y
  rw [hv T hT, hw T hT]
  exact exists_congr fun a => and_congr_right fun ha => by rw [ih a ha]

def glue (P : Set ℕ) (U : ℕ → Set (List ℕ)) : Set (List ℕ) :=
  {σ | σ = [] ∨ ∃ a ∈ P, ∃ τ ∈ U a, σ = a :: τ}

lemma cons_mem_glue {P U a τ} : a :: τ ∈ glue P U ↔ a ∈ P ∧ τ ∈ U a := by
  simp [glue]

lemma glue_wf {P : Set ℕ} {U : ℕ → Set (List ℕ)} (h : ∀ a ∈ P, IsWfTree (U a)) :
    IsWfTree (glue P U) := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro σ b hb
    cases σ with
    | nil => exact Or.inl rfl
    | cons a σ =>
      rw [List.cons_append, cons_mem_glue] at hb
      exact cons_mem_glue.2 ⟨hb.1, (h a hb.1).2.1 σ b hb.2⟩
  · rintro ⟨f, hf⟩
    have h1 : ∀ n, f 0 ∈ P ∧ (List.range n).map (fun k => f (k+1)) ∈ U (f 0) := by
      intro n
      have := hf (n+1)
      rwa [range_map_succ, cons_mem_glue] at this
    exact (h _ (h1 0).1).2.2 ⟨_, fun n => (h1 n).2⟩

lemma child_glue {P : Set ℕ} {U : ℕ → Set (List ℕ)} {a} (ha : a ∈ P) :
    child (glue P U) a = U a := by
  ext σ
  exact cons_mem_glue.trans (and_iff_right ha)

lemma hc_of_tree {v} (hv : IsCoding v) {T} (hT : IsWfTree T) :
    HereditarilyCountable (v T) := by
  intro y hy
  have : ∃ S, IsWfTree S ∧ v S = y := by
    induction hy using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨T, hT, rfl⟩
    | head hab _ ih =>
      obtain ⟨S, hS, rfl⟩ := ih
      obtain ⟨a, ha, rfl⟩ := (hv S hS _).1 hab
      exact ⟨_, child_wf hS ha, rfl⟩
  obtain ⟨S, hS, rfl⟩ := this
  refine (Set.countable_range fun a => v (child S a)).mono ?_
  intro z hz
  obtain ⟨a, _, rfl⟩ := (hv S hS _).1 hz
  exact ⟨a, rfl⟩

lemma tree_of_hc {v} (hv : IsCoding v) (x : ZFSet.{0}) :
    HereditarilyCountable x → ∃ T, IsWfTree T ∧ v T = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    have h1 : ∀ y ∈ x, ∃ T, IsWfTree T ∧ v T = y := fun y hy =>
      ih y hy fun z hz => hx z (hz.tail hy)
    choose! t ht htv using h1
    obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 (hx x .refl)
    let P : Set ℕ := e '' {z | z ∈ x}
    let g : ℕ → ZFSet.{0} := Function.invFunOn e {z | z ∈ x}
    have hg : ∀ a ∈ P, g a ∈ x := fun a ha => Function.invFunOn_mem ha
    have hw : IsWfTree (glue P fun a => t (g a)) := glue_wf fun a ha => ht _ (hg a ha)
    refine ⟨_, hw, ?_⟩
    ext y
    rw [hv _ hw]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' := (cons_mem_glue.1 ha).1
      rw [child_glue ha', htv _ (hg a ha')]
      exact hg a ha'
    · intro hy
      have ha : e y ∈ P := ⟨y, hy, rfl⟩
      have hgy : g (e y) = y := he (hg _ ha) hy (Function.invFunOn_eq ha)
      refine ⟨e y, cons_mem_glue.2 ⟨ha, (ht _ (hg _ ha)).1⟩, ?_⟩
      rw [child_glue ha, htv _ (hg _ ha), hgy]

def sub (T : Set (List ℕ)) (σ : List ℕ) : Set (List ℕ) := {ρ | σ ++ ρ ∈ T}

lemma child_sub (T σ a) : child (sub T σ) a = sub T (σ ++ [a]) := by
  ext ρ
  simp [child, sub]

lemma sub_wf {T} (hT : IsWfTree T) (σ : List ℕ) : σ ∈ T → IsWfTree (sub T σ) := by
  induction σ using List.reverseRecOn with
  | nil => exact fun _ => hT
  | append_singleton σ a ih =>
    intro h
    rw [← child_sub]
    exact child_wf (ih (hT.2.1 _ _ h)) h

lemma bisim_of_eq {v} (hv : IsCoding v) {T S} (hT : IsWfTree T) (hS : IsWfTree S)
    (h : v T = v S) : Bisimilar T S := by
  refine ⟨fun σ τ => σ ∈ T ∧ τ ∈ S ∧ v (sub T σ) = v (sub S τ), ⟨hT.1, hS.1, h⟩, ?_⟩
  rintro σ τ ⟨h1, h2, h3⟩
  constructor
  · intro a ha
    have := (hv _ (sub_wf hT σ h1) (v (sub T (σ ++ [a])))).2 ⟨a, ha, by rw [child_sub]⟩
    rw [h3, hv _ (sub_wf hS τ h2)] at this
    obtain ⟨b, hb, e⟩ := this
    exact ⟨b, hb, ha, hb, by rw [← e, child_sub]⟩
  · intro b hb
    have := (hv _ (sub_wf hS τ h2) (v (sub S (τ ++ [b])))).2 ⟨b, hb, by rw [child_sub]⟩
    rw [← h3, hv _ (sub_wf hT σ h1)] at this
    obtain ⟨a, ha, e⟩ := this
    exact ⟨a, ha, ha, hb, by rw [← e, child_sub]⟩

lemma eq_of_bisim {v} (hv : IsCoding v) :
    ∀ T, IsWfTree T → ∀ S, IsWfTree S → Bisimilar T S → v T = v S := by
  refine tree_ind fun T hT ih S hS => ?_
  rintro ⟨R, h0, hR⟩
  have key : ∀ a b, [a] ∈ T → [b] ∈ S → R [a] [b] → v (child T a) = v (child S b) :=
    fun a b ha hb hab => ih a ha _ (child_wf hS hb)
      ⟨fun σ τ => R (a :: σ) (b :: τ), hab, fun σ τ h => hR _ _ h⟩
  ext y
  rw [hv T hT, hv S hS]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := (hR _ _ h0).1 a ha
    exact ⟨b, hb, (key a b ha hb hab).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := (hR _ _ h0).2 b hb
    exact ⟨a, ha, key a b ha hb hab⟩

end OMA_Helpers

open OMA.S_mo_514007 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_514007.main := by
  refine ⟨?_, exists_coding, fun v w hv hw => coding_unique hv hw, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨v, hv⟩
    have h := hv ∅ (fun ⟨f, hf⟩ => hf 0)
    have h2 : v (child ∅ 0) ∈ ZFSet.range (fun a : ℕ => v (child ∅ a)) :=
      ZFSet.mem_range.2 ⟨0, rfl⟩
    rw [← h] at h2
    exact ZFSet.mem_irrefl _ h2
  · exact fun x => ⟨tree_of_hc hv x, fun ⟨T, hT, e⟩ => e ▸ hc_of_tree hv hT⟩
  · exact fun T S hT hS => ⟨bisim_of_eq hv hT hS, eq_of_bisim hv T hT S hS⟩
  · rintro A hA hc _ ⟨T, hT, rfl⟩ y hy
    obtain ⟨a, ha, rfl⟩ := (hv T (hA T hT) y).1 hy
    exact ⟨_, hc T hT a ha, rfl⟩
