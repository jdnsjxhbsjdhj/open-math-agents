import OMAStatements.S_mo_480603
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_480603

inductive Cd : Type
  | zero | succ | left | right | oracle
  | pair (a b : Cd) | comp (a b : Cd) | prec (a b : Cd) | rfind (a : Cd)
  deriving Countable

noncomputable def ev (g : ℕ →. ℕ) : Cd → (ℕ →. ℕ)
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => (Nat.unpair n).1
  | .right => fun n => (Nat.unpair n).2
  | .oracle => g
  | .pair a b => fun n => (Nat.pair <$> ev g a n <*> ev g b n)
  | .comp a b => fun n => ev g b n >>= ev g a
  | .prec a b => fun p =>
        let (a', n) := Nat.unpair p
        n.rec (ev g a a') fun y IH => do
          let i ← IH
          ev g b (Nat.pair a' (Nat.pair y i))
  | .rfind a => fun a' =>
        Nat.rfind fun n => (fun m => m = 0) <$> ev g a (Nat.pair a' n)

theorem ev_surj {g f : ℕ →. ℕ} (h : Nat.RecursiveIn {g} f) : ∃ c, ev g c = f := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle k hk => exact ⟨.oracle, (Set.mem_singleton_iff.1 hk).symm⟩
  | pair _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2; exact ⟨.pair a b, rfl⟩
  | comp _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2; exact ⟨.comp a b, rfl⟩
  | prec _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2; exact ⟨.prec a b, rfl⟩
  | rfind _ h1 => obtain ⟨a, rfl⟩ := h1; exact ⟨.rfind a, rfl⟩

theorem red_iff {x y : ℕ → ℕ} : Red x y ↔
    Nat.RecursiveIn {fun n => Part.some (y n)} (fun n => Part.some (x n)) :=
  RecursiveIn.iff_nat

theorem countable_red (s : ℕ → ℕ) : {y | Red y s}.Countable := by
  have h : (Set.range (ev fun n => Part.some (s n))).Countable := Set.countable_range _
  refine (h.preimage (f := fun (y : ℕ → ℕ) (n : ℕ) => Part.some (y n)) ?_).mono ?_
  · intro a b hab
    funext n
    exact Part.some_injective (congrFun hab n)
  · intro y hy
    exact ev_surj (red_iff.1 hy)

theorem rfl' (x : ℕ → ℕ) : Red x x := TuringReducible.refl _

theorem trans' {x y z : ℕ → ℕ} (h : Red x y) (h' : Red y z) : Red x z :=
  TuringReducible.trans h h'

theorem join_red {x y z : ℕ → ℕ} (h : Red x z) (h' : Red y z) : Red (join x y) z := by
  rw [red_iff] at *
  refine (h.pair h').of_eq fun n => ?_
  simp [join, Seq.seq]

theorem row_red (s : ℕ → ℕ) (i : ℕ) : Red (row s i) s := by
  rw [red_iff]
  have h1 : Nat.Primrec (fun n => Nat.pair i n) := (Nat.Primrec.const i).pair Nat.Primrec.id
  refine ((Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).comp h1.recursiveIn).of_eq fun n => ?_
  simp [row]

variable {F : (ℕ → ℕ) → (ℕ → ℕ)}

theorem iter_mono (ho : OrderPreserving F) {x y} (h : Red x y) (i : ℕ) :
    Red (F^[i] x) (F^[i] y) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ho _ _ ih

theorem iter_le (hi : Increasing F) (r) {i j : ℕ} (h : i ≤ j) : Red (F^[i] r) (F^[j] r) := by
  induction h with
  | refl => exact rfl' _
  | step _ ih => rw [Function.iterate_succ_apply']; exact trans' ih (hi _).1

theorem not_succ (hi : Increasing F) (r) (j : ℕ) : ¬ Red (F^[j+1] r) (F^[j] r) := by
  rw [Function.iterate_succ_apply']; exact (hi _).2

theorem limit_mono (ho : OrderPreserving F) {r r'} (h : Red r r') : Limit F r ⊆ Limit F r' :=
  fun _ ⟨i, hy⟩ => ⟨i, trans' hy (iter_mono ho h i)⟩

end OMA_Helpers

open OMA.S_mo_480603 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_480603.main := by
  intro F hi ho
  refine ⟨fun r => ⟨⟨⟨?_, ?_, ?_⟩, 0, rfl' _⟩, ?_, ?_, ?_, ⟨fun i => ⟨i, rfl' _⟩, ?_⟩, ?_⟩,
    fun r r' h => limit_mono ho h,
    fun r r' h h' => (limit_mono ho h).antisymm (limit_mono ho h'), ?_, ?_⟩
  · rintro x ⟨i, hx⟩ y hy
    exact ⟨i, trans' hy hx⟩
  · rintro x ⟨i, hx⟩ y ⟨j, hy⟩
    exact ⟨max i j, join_red (trans' hx (iter_le hi r (le_max_left i j)))
      (trans' hy (iter_le hi r (le_max_right i j)))⟩
  · rintro x ⟨i, hx⟩
    refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact ho _ _ hx
  · rintro I ⟨h1, _, h3⟩ hr y ⟨i, hy⟩
    refine h1 _ ?_ y hy
    clear hy
    induction i with
    | zero => exact hr
    | succ i ih => rw [Function.iterate_succ_apply']; exact h3 _ ih
  · have : Limit F r = ⋃ i, {y | Red y (F^[i] r)} := by ext y; simp [Limit]
    rw [this]
    exact Set.countable_iUnion fun i => countable_red _
  · rintro s ⟨i, hs⟩
    exact ⟨F^[i+1] r, ⟨i + 1, rfl' _⟩, fun h => not_succ hi r i (trans' h hs)⟩
  · rintro ⟨s, ⟨j, hs⟩, h⟩
    refine not_succ hi r j (trans' ?_ hs)
    rw [← h (j + 1)]
    exact row_red _ _
  · rintro t - hrt ⟨s, ⟨j, hs⟩, h0, h⟩
    have key : ∀ i, row s i = F^[i] t := by
      intro i
      induction i with
      | zero => exact h0
      | succ i ih => rw [h, ih, Function.iterate_succ_apply']
    refine not_succ hi r j (trans' (trans' (iter_mono ho hrt (j + 1)) ?_) hs)
    rw [← key]
    exact row_red _ _
  · intro r r' i h h'
    refine Set.Subset.antisymm ?_ (limit_mono ho h)
    rintro y ⟨k, hy⟩
    refine ⟨k + i, trans' hy ?_⟩
    rw [Function.iterate_add_apply]
    exact iter_mono ho h' k
  · rintro G hG z hz r hr y ⟨i, hy⟩
    refine ⟨i, trans' hy ?_⟩
    clear hy
    induction i with
    | zero => exact rfl' _
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact trans' (hz _ (trans' hr (iter_le hG r (Nat.zero_le i)))) (ho _ _ ih)
