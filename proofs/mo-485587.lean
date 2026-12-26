import OMAStatements.S_mo_485587
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_485587

deriving instance Countable for NTerm
deriving instance Countable for Form

lemma tail (t : NTerm) : ∃ B : ℕ, ∀ e e' : ℕ → ℕ, (∀ i < B, e i = e' i) → t.val e = t.val e' := by
  induction t with
  | var i => exact ⟨i + 1, fun e e' h => h i (Nat.lt_succ_self i)⟩
  | zero => exact ⟨0, fun _ _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨B, h⟩ := ih
    exact ⟨B, fun e e' h' => by simp only [NTerm.val]; rw [h e e' h']⟩
  | add s t ih1 ih2 =>
    obtain ⟨B, h⟩ := ih1
    obtain ⟨C, g⟩ := ih2
    refine ⟨max B C, fun e e' h' => ?_⟩
    simp only [NTerm.val]
    rw [h e e' (fun i hi => h' i (lt_max_of_lt_left hi)),
      g e e' (fun i hi => h' i (lt_max_of_lt_right hi))]
  | mul s t ih1 ih2 =>
    obtain ⟨B, h⟩ := ih1
    obtain ⟨C, g⟩ := ih2
    refine ⟨max B C, fun e e' h' => ?_⟩
    simp only [NTerm.val]
    rw [h e e' (fun i hi => h' i (lt_max_of_lt_left hi)),
      g e e' (fun i hi => h' i (lt_max_of_lt_right hi))]

lemma upd {α : Type*} {B : ℕ} {e e' : ℕ → α} (h : ∀ i < B, e i = e' i) (j : ℕ) (a : α) :
    ∀ i < B, Function.update e j a i = Function.update e' j a i := by
  intro i hi
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, h i hi]

lemma supp (φ : Form) : ∃ B : ℕ, ∀ (N : Set (Set ℕ)) (e e' : ℕ → ℕ) (E E' : ℕ → Set ℕ),
    (∀ i < B, e i = e' i) → (∀ i < B, E i = E' i) → (Sat N φ e E ↔ Sat N φ e' E') := by
  induction φ with
  | eq s t =>
    obtain ⟨B, h⟩ := tail s
    obtain ⟨C, g⟩ := tail t
    refine ⟨max B C, fun N e e' E E' h' _ => ?_⟩
    simp only [Sat]
    rw [h e e' (fun i hi => h' i (lt_max_of_lt_left hi)),
      g e e' (fun i hi => h' i (lt_max_of_lt_right hi))]
  | mem t j =>
    obtain ⟨B, h⟩ := tail t
    refine ⟨max B (j + 1), fun N e e' E E' h' g' => ?_⟩
    simp only [Sat]
    rw [h e e' (fun i hi => h' i (lt_max_of_lt_left hi)),
      g' j (lt_max_of_lt_right (Nat.lt_succ_self j))]
  | neg φ ih =>
    obtain ⟨B, h⟩ := ih
    exact ⟨B, fun N e e' E E' h1 h2 => not_congr (h N e e' E E' h1 h2)⟩
  | and φ ψ ih1 ih2 =>
    obtain ⟨B, h⟩ := ih1
    obtain ⟨C, g⟩ := ih2
    exact ⟨max B C, fun N e e' E E' h1 h2 => and_congr
      (h N e e' E E' (fun i hi => h1 i (lt_max_of_lt_left hi))
        (fun i hi => h2 i (lt_max_of_lt_left hi)))
      (g N e e' E E' (fun i hi => h1 i (lt_max_of_lt_right hi))
        (fun i hi => h2 i (lt_max_of_lt_right hi)))⟩
  | allN i φ ih =>
    obtain ⟨B, h⟩ := ih
    exact ⟨B, fun N e e' E E' h1 h2 => forall_congr' fun n =>
      h N _ _ E E' (upd h1 i n) h2⟩
  | exR j φ ih =>
    obtain ⟨B, h⟩ := ih
    exact ⟨B, fun N e e' E E' h1 h2 => exists_congr fun X => and_congr_right fun _ =>
      h N e e' _ _ h1 (upd h2 j X)⟩

/-- Tarski-Vaught closure. -/
def Clos (k : ℕ) (N : Set (Set ℕ)) : Prop :=
  ∀ (φ : Form) (j : ℕ) (e : ℕ → ℕ) (E : ℕ → Set ℕ), IsSigma k φ → (∀ i, E i ∈ N) →
    (DefSet φ j e E).Nonempty → (DefSet φ j e E ∩ N).Nonempty

lemma updmem {N : Set (Set ℕ)} {E : ℕ → Set ℕ} (hE : ∀ i, E i ∈ N) (j : ℕ) {X : Set ℕ}
    (hX : X ∈ N) : ∀ i, Function.update E j X i ∈ N := by
  intro i
  by_cases hij : i = j
  · subst hij; simpa using hX
  · simpa [hij] using hE i

lemma clos_of_elem {k : ℕ} (hk : 1 ≤ k) {N : Set (Set ℕ)} (h : Elem k N) : Clos k N := by
  intro φ j e E hφ hE hne
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨X, hX⟩ := hne
  have h1 : Sat Set.univ (.exR j φ) e E := ⟨X, trivial, hX⟩
  obtain ⟨Y, hY, hs⟩ := (h.2 _ (IsSigma.ex hφ) e E hE).2 h1
  exact ⟨Y, (h.2 φ hφ e _ (updmem hE j hY)).1 hs, hY⟩

lemma mono {a b : ℕ} (h : a ≤ b) {φ : Form} (hφ : IsSigma a φ) : IsSigma b φ := by
  induction h with
  | refl => exact hφ
  | step _ ih => exact ih.up

lemma arith_abs (N : Set (Set ℕ)) (φ : Form) (h : Arith φ) :
    ∀ e E, Sat N φ e E ↔ Sat Set.univ φ e E := by
  induction φ with
  | eq s t => intro e E; exact Iff.rfl
  | mem t j => intro e E; exact Iff.rfl
  | neg φ ih => intro e E; exact not_congr (ih h e E)
  | and φ ψ ih1 ih2 => intro e E; exact and_congr (ih1 h.1 e E) (ih2 h.2 e E)
  | allN i φ ih => intro e E; exact forall_congr' fun n => ih h _ E
  | exR j φ ih => exact h.elim

lemma elem_of_clos {k : ℕ} {N : Set (Set ℕ)} (h0 : N.Nonempty) (h : Clos k N) : Elem k N := by
  refine ⟨h0, fun φ hφ => ?_⟩
  have key : ∀ (a : ℕ) (φ : Form), IsSigma a φ → a ≤ k → ∀ (e : ℕ → ℕ) (E : ℕ → Set ℕ),
      (∀ j, E j ∈ N) → (Sat N φ e E ↔ Sat Set.univ φ e E) := by
    intro a φ hφ
    induction hφ with
    | arith ha => intro _ e E _; exact arith_abs N _ ha e E
    | up _ ih => intro hk; exact ih (by omega)
    | neg _ ih => intro hk e E hE; exact not_congr (ih (by omega) e E hE)
    | @ex b j ψ hψ ih =>
      intro hk e E hE
      constructor
      · rintro ⟨X, hX, hs⟩
        exact ⟨X, trivial, (ih hk e _ (updmem hE j hX)).1 hs⟩
      · rintro ⟨X, _, hs⟩
        obtain ⟨Y, hY, hYN⟩ := h ψ j e E (mono hk hψ) hE ⟨X, hs⟩
        exact ⟨Y, hYN, (ih hk e _ (updmem hE j hYN)).2 hY⟩
  exact key k φ hφ le_rfl

lemma empty_mem {k : ℕ} (hk : 1 ≤ k) {N : Set (Set ℕ)} (h : Elem k N) : (∅ : Set ℕ) ∈ N := by
  obtain ⟨Z, hZ⟩ := h.1
  have hd : DefSet (.allN 0 (.neg (.mem (.var 0) 0))) 0 (fun _ => 0) (fun _ => Z) = {∅} := by
    ext X
    simp [DefSet, Sat, NTerm.val, Set.eq_empty_iff_forall_notMem]
  have := clos_of_elem hk h (.allN 0 (.neg (.mem (.var 0) 0))) 0 (fun _ => 0) (fun _ => Z)
    (IsSigma.arith trivial) (fun _ => hZ) (by rw [hd]; exact ⟨∅, rfl⟩)
  rw [hd] at this
  obtain ⟨Y, hY, hYN⟩ := this
  rw [Set.mem_singleton_iff] at hY
  exact hY ▸ hYN

lemma getD_mem' {N : Set (Set ℕ)} (h0 : ∅ ∈ N) {l : List (Set ℕ)} (hl : ∀ Y ∈ l, Y ∈ N) (i : ℕ) :
    realEnv l i ∈ N := by
  unfold realEnv
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

lemma sound {k : ℕ} (hk : 1 ≤ k) {x : Set ℕ} {s : List (Set ℕ)} (h : Forced k x s)
    {N : Set (Set ℕ)} (hN : Elem k N) : (∀ Y ∈ s, Y ∈ N) → x ∈ N := by
  induction h with
  | hit hx => intro hs; exact hs _ hx
  | step φ j m l hφ hl hne _ ih =>
    intro hs
    obtain ⟨X, hX, hXN⟩ := clos_of_elem hk hN φ j (numEnv m) (realEnv l) hφ
      (getD_mem' (empty_mem hk hN) (fun Y hY => hs Y (hl Y hY))) hne
    refine ih X hX (fun Y hY => ?_)
    rcases List.mem_cons.1 hY with rfl | hY
    · exact hXN
    · exact hs Y hY

abbrev Task := Form × ℕ × List ℕ × List ℕ

def look (s : List (Set ℕ)) (idx : List ℕ) : List (Set ℕ) :=
  idx.map (fun i => s.reverse.getD i ∅)

lemma next {k : ℕ} {x : Set ℕ} (s : {s : List (Set ℕ) // ¬ Forced k x s}) (t : Task) :
    ∃ s' : {s : List (Set ℕ) // ¬ Forced k x s}, s.1 <:+ s'.1 ∧
      (IsSigma k t.1 → (∀ Y ∈ look s.1 t.2.2.2, Y ∈ s.1) →
        (DefSet t.1 t.2.1 (numEnv t.2.2.1) (realEnv (look s.1 t.2.2.2))).Nonempty →
        ∃ X ∈ s'.1, X ∈ DefSet t.1 t.2.1 (numEnv t.2.2.1) (realEnv (look s.1 t.2.2.2))) := by
  by_cases h : IsSigma k t.1 ∧ (∀ Y ∈ look s.1 t.2.2.2, Y ∈ s.1) ∧
        (DefSet t.1 t.2.1 (numEnv t.2.2.1) (realEnv (look s.1 t.2.2.2))).Nonempty
  · obtain ⟨h1, h2, h3⟩ := h
    have : ∃ X ∈ DefSet t.1 t.2.1 (numEnv t.2.2.1) (realEnv (look s.1 t.2.2.2)),
        ¬ Forced k x (X :: s.1) := by
      by_contra hc
      push Not at hc
      exact s.2 (Forced.step _ _ _ _ h1 h2 h3 hc)
    obtain ⟨X, hX, hf⟩ := this
    exact ⟨⟨X :: s.1, hf⟩, List.suffix_cons _ _, fun _ _ _ => ⟨X, List.mem_cons_self, hX⟩⟩
  · exact ⟨s, List.suffix_rfl, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩

lemma look_exists (s : List (Set ℕ)) (l : List (Set ℕ)) (hl : ∀ Y ∈ l, Y ∈ s) :
    ∃ idx : List ℕ, ∀ s', s <:+ s' → look s' idx = l := by
  induction l with
  | nil => exact ⟨[], fun _ _ => rfl⟩
  | cons Y l ih =>
    obtain ⟨idx, h⟩ := ih (fun Z hZ => hl Z (List.mem_cons_of_mem _ hZ))
    obtain ⟨i, hi, hY⟩ := List.getElem_of_mem (List.mem_reverse.2 (hl Y List.mem_cons_self))
    refine ⟨i :: idx, fun s' hs' => ?_⟩
    have h1 := h s' hs'
    unfold look at h1 ⊢
    rw [List.map_cons, h1]
    congr 1
    obtain ⟨r, rfl⟩ := hs'
    rw [List.reverse_append, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi, hY]

lemma complete {k : ℕ} {x : Set ℕ} (h : ¬ Forced k x []) :
    ∃ N : Set (Set ℕ), N.Countable ∧ Elem k N ∧ x ∉ N := by
  classical
  haveI : Nonempty Task := ⟨(.eq .zero .zero, 0, [], [])⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat Task
  choose nx hnx1 hnx2 using @next k x
  let st : ℕ → {s : List (Set ℕ) // ¬ Forced k x s} :=
    fun n => Nat.rec ⟨[], h⟩ (fun n s => nx s (g (Nat.unpair n).1)) n
  have st_succ : ∀ n, st (n + 1) = nx (st n) (g (Nat.unpair n).1) := fun _ => rfl
  have hmono : ∀ a b, a ≤ b → (st a).1 <:+ (st b).1 := by
    intro a b hab
    induction hab with
    | refl => exact List.suffix_rfl
    | step _ ih => exact ih.trans (hnx1 _ _)
  let N : Set (Set ℕ) := ⋃ n, {Y | Y ∈ (st n).1}
  have hbd : ∀ l : List (Set ℕ), (∀ Y ∈ l, Y ∈ N) → ∃ n, ∀ Y ∈ l, Y ∈ (st n).1 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons Z l ih =>
      intro hl
      obtain ⟨a, ha⟩ := ih (fun Y hY => hl Y (List.mem_cons_of_mem _ hY))
      obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (hl Z List.mem_cons_self)
      refine ⟨max a b, fun Y hY => ?_⟩
      rcases List.mem_cons.1 hY with rfl | hY
      · exact (hmono _ _ (le_max_right a b)).subset hb
      · exact (hmono _ _ (le_max_left a b)).subset (ha Y hY)
  have hcl : ∀ (φ : Form) (j : ℕ) (m : List ℕ) (l : List (Set ℕ)), IsSigma k φ →
      (∀ Y ∈ l, Y ∈ N) → (DefSet φ j (numEnv m) (realEnv l)).Nonempty →
      (DefSet φ j (numEnv m) (realEnv l) ∩ N).Nonempty := by
    intro φ j m l hφ hl hne
    obtain ⟨n, hn⟩ := hbd l hl
    obtain ⟨idx, hidx⟩ := look_exists _ l hn
    obtain ⟨c, hc⟩ := hg (φ, j, m, idx)
    have hle : n ≤ Nat.pair c n := Nat.right_le_pair c n
    have hlk := hidx _ (hmono _ _ hle)
    have h2 := hnx2 (st (Nat.pair c n)) (φ, j, m, idx)
    simp only [hlk] at h2
    obtain ⟨X, hX, hXD⟩ := h2 hφ (fun Y hY => (hmono _ _ hle).subset (hn Y hY)) hne
    refine ⟨X, hXD, Set.mem_iUnion.2 ⟨Nat.pair c n + 1, ?_⟩⟩
    rw [st_succ, Nat.unpair_pair, hc]
    exact hX
  refine ⟨N, Set.countable_iUnion fun n => (List.finite_toSet (st n).1).countable, ?_, ?_⟩
  · apply elem_of_clos
    · obtain ⟨X, _, hX⟩ := hcl (.eq .zero .zero) 0 [] [] (IsSigma.arith trivial) (by simp)
        ⟨∅, rfl⟩
      exact ⟨X, hX⟩
    · intro φ j e E hφ hE hne
      obtain ⟨B, hB⟩ := supp φ
      have hD : DefSet φ j e E =
          DefSet φ j (numEnv ((List.range B).map e)) (realEnv ((List.range B).map E)) := by
        ext X
        refine hB _ _ _ _ _ (fun i hi => ?_) (upd (fun i hi => ?_) j X)
        · simp [numEnv, hi]
        · simp [realEnv, hi]
      rw [hD] at hne ⊢
      refine hcl _ _ _ _ hφ (fun Y hY => ?_) hne
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hY
      exact hE i
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact (st n).2 (Forced.hit hn)

end OMA_Helpers

open OMA.S_mo_485587 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_485587.main := by
  intro k hk
  refine ⟨fun x => ⟨fun hx => ?_, fun hf N hN => sound hk hf hN (by simp)⟩,
    fun x => ⟨fun hx => ?_, fun hf N _ hN => sound hk hf hN (by simp)⟩, ?_, ?_⟩
  · by_contra hf
    obtain ⟨N, _, hN, hxN⟩ := complete hf
    exact hxN (hx N hN)
  · by_contra hf
    obtain ⟨N, hc, hN, hxN⟩ := complete hf
    exact hxN (hx N hc hN)
  · intro x φ j e hφ hd N hN
    obtain ⟨Y, hY, hYN⟩ := clos_of_elem hk hN φ j e (fun _ => ∅) hφ
      (fun _ => empty_mem hk hN) (by rw [hd]; exact ⟨x, rfl⟩)
    rw [hd, Set.mem_singleton_iff] at hY
    exact hY ▸ hYN
  · exact ⟨fun h => clos_of_elem hk h,
      fun h => elem_of_clos ⟨∅, fun N hN => empty_mem hk hN⟩ h⟩
