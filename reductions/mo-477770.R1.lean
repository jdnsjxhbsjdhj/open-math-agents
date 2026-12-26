import OMAStatements.S_mo_477770
import Mathlib

/-!
# Ranking alternating sign matrices by first differences

A query word is the unary total width, a separator, and a prefix.
Only an extension counter for the registered encoding, not a general
six-vertex partition function, is needed. The second hypothesis is a
machine-model closure property independent of alternating sign matrices.
-/

-- Credit: @erubboli
namespace OMA.R_mo_477770_R1
open OMA.S_mo_477770 Finset
open scoped Classical

/-- Count valid completions given the total encoded length and a prefix. -/
def H1 : Prop := ∃ f : List Bool → ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime id encodeRank f) ∧
    ∀ (n : ℕ) (p : List Bool),
      f (List.replicate (n+1+n*n*2) true ++ [false] ++ p) =
        Nat.card {M : ASM n // p <+: encodeInput ⟨n,M⟩}

/-- Polynomial-time summation of the zero-branch queries at one bits.
There are at most as many queries as input bits, each of length ≤ 2n+1. -/
def H2 : Prop := ∀ f : List Bool → ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime id encodeRank f) →
    Nonempty (Turing.TM2ComputableInPolyTime id encodeRank (fun x =>
      1 + ∑ i ∈ range x.length, if x[i]? = some true then
        f (List.replicate x.length true ++ [false] ++ (x.take i ++ [false])) else 0))

section Codes
variable {α : Type}

lemma block_length (L : List (List α)) (w : ℕ) (hw : ∀ b ∈ L, b.length = w) :
    L.flatten.length = L.length * w := by
  induction L with
  | nil => simp
  | cons b l ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons, hw b (by simp),
      ih (fun c hc => hw c (by simp [hc]))]
    ring

lemma block_inj (L R : List (List α)) (w : ℕ) (len : L.length = R.length)
    (hl : ∀ b ∈ L, b.length = w) (hr : ∀ b ∈ R, b.length = w)
    (eq : L.flatten = R.flatten) : L = R := by
  induction L generalizing R with
  | nil => simpa using len.symm
  | cons a l ih =>
    cases R with
    | nil => simp at len
    | cons b r =>
      rw [List.flatten_cons, List.flatten_cons] at eq
      obtain ⟨head, tail⟩ := List.append_inj eq ((hl a (by simp)).trans (hr b (by simp)).symm)
      exact congrArg₂ List.cons head (ih r (by simpa using len)
        (fun _ h => hl _ (List.mem_cons_of_mem _ h)) (fun _ h => hr _ (List.mem_cons_of_mem _ h)) tail)

lemma first_difference (x y : List Bool) (same : y.length = x.length) :
    (∑ i ∈ range x.length,
      if x[i]? = some true ∧ (x.take i ++ [false]) <+: y then 1 else 0 : ℕ) =
      if y < x then 1 else 0 := by
  induction x generalizing y with
  | nil => simp at same; simp [same]
  | cons a x ih =>
    cases y with
    | nil => simp at same
    | cons b y =>
      have tail := ih y (by simpa using same)
      rw [List.length_cons, Finset.sum_range_succ']
      cases a <;> cases b <;>
        simp [List.cons_lt_cons_iff, List.take_succ_cons, List.cons_prefix_cons, tail]

lemma rank_sum [Fintype α] (code : α → List Bool) (width : ℕ)
    (fixed : ∀ a, (code a).length = width) (f : List Bool → ℕ)
    (counts : ∀ p, f p = Nat.card {b // p <+: code b}) (a : α) :
    (∑ i ∈ range (code a).length, if (code a)[i]? = some true then
      f ((code a).take i ++ [false]) else 0) = (univ.filter fun b => code b < code a).card := by
  have count (p : List Bool) : f p = ∑ b : α, if p <+: code b then 1 else 0 := by
    rw [counts, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
  calc
    _ = ∑ i ∈ range (code a).length, ∑ b : α,
        if (code a)[i]? = some true ∧ ((code a).take i ++ [false]) <+: code b then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [count]
      by_cases h : (code a)[i]? = some true <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      have h (b : α) := first_difference (code a) (code b) ((fixed b).trans (fixed a).symm)
      simp_rw [h]
      rw [sum_boole, Nat.cast_id]

lemma ordinal_bijection [Fintype α] (code : α → List Bool) (inj : Function.Injective code)
    (rank : α → ℕ) (eq : ∀ a, rank a = 1 + (univ.filter fun b => code b < code a).card) :
    (∀ a, 1 ≤ rank a ∧ rank a ≤ Nat.card α) ∧ Function.Injective rank ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Nat.card α → ∃ a, rank a = k := by
  let below (a : α) := univ.filter fun b => code b < code a
  have bound (a : α) : (below a).card < Fintype.card α :=
    card_lt_univ_of_notMem (x := a) (by simp [below])
  have increasing (a b : α) (h : code a < code b) : (below a).card < (below b).card := by
    apply card_lt_card
    constructor
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hx).2 h⟩
    · intro sub
      have hmem : a ∈ below b := mem_filter.mpr ⟨mem_univ _, h⟩
      exact lt_irrefl _ (mem_filter.mp (sub hmem)).2
  let label : α → Fin (Fintype.card α) := fun a => ⟨(below a).card, bound a⟩
  have unique : Function.Injective label := by
    intro a b h
    have same : (below a).card = (below b).card := congrArg Fin.val h
    rcases lt_trichotomy (code a) (code b) with h | h | h
    · exact ((increasing a b h).ne same).elim
    · exact inj h
    · exact ((increasing b a h).ne same.symm).elim
  have onto := ((Fintype.bijective_iff_injective_and_card label).mpr
    ⟨unique, (Fintype.card_fin _).symm⟩).2
  simp only [Nat.card_eq_fintype_card]
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [eq]
    have h := bound a
    unfold below at h
    omega
  · intro a b h
    rw [eq,eq] at h
    exact unique (Fin.ext (Nat.add_left_cancel h))
  · intro k h1 h2
    obtain ⟨a,ha⟩ := onto ⟨k-1,by omega⟩
    have n : (below a).card = k-1 := congrArg Fin.val ha
    exact ⟨a, by rw [eq]; unfold below at n; omega⟩
end Codes

lemma body_length (n : ℕ) (M : ASM n) : (encodeInput ⟨n,M⟩).length = n+1+n*n*2 := by
  let rows := List.ofFn fun i : Fin n =>
    List.ofFn fun j : Fin n => [M.val i j == -1, M.val i j == 1]
  have row : ∀ t ∈ rows, t.length = n := by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact List.length_ofFn
  have bits : ∀ t ∈ rows.flatten, t.length = 2 := by
    intro t ht
    obtain ⟨l,hl,h⟩ := List.mem_flatten.mp ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    rfl
  change (List.replicate n true ++ [false] ++ rows.flatten.flatten).length = _
  rw [List.length_append,List.length_append,List.length_replicate,block_length _ _ bits,
    block_length _ _ row]
  simp [rows]

lemma code_injective (n : ℕ) : Function.Injective (fun M : ASM n => encodeInput ⟨n,M⟩) := by
  let rows := fun M : ASM n => List.ofFn fun i : Fin n =>
    List.ofFn fun j : Fin n => [M.val i j == -1, M.val i j == 1]
  have row (M : ASM n) : ∀ t ∈ rows M, t.length = n := by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact List.length_ofFn
  have bits (M : ASM n) : ∀ t ∈ (rows M).flatten, t.length = 2 := by
    intro t ht
    obtain ⟨l,hl,h⟩ := List.mem_flatten.mp ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    rfl
  intro M N h
  have eq : (rows M).flatten.flatten = (rows N).flatten.flatten := List.append_inj_right h rfl
  have flat := block_inj _ _ _ (by rw [block_length _ _ (row M),block_length _ _ (row N)]; simp [rows])
    (bits M) (bits N) eq
  have matrix := block_inj _ _ _ (by simp [rows]) (row M) (row N) flat
  apply Subtype.ext
  ext i j
  unfold rows at matrix
  have b := congrFun (List.ofFn_inj.mp (congrFun (List.ofFn_inj.mp matrix) i)) j
  rcases M.prop.1 i j with h1|h1|h1 <;> rcases N.prop.1 i j with h2|h2|h2 <;>
    simp [h1,h2] at b ⊢

theorem main : H1 → H2 → type_of% @OMA.S_mo_477770.main := by
  rintro ⟨f,hf,count⟩ accumulate
  let score := fun x : List Bool => 1 + ∑ i ∈ range x.length, if x[i]? = some true then
    f (List.replicate x.length true ++ [false] ++ (x.take i ++ [false])) else 0
  obtain ⟨machine⟩ := accumulate f hf
  refine ⟨score ∘ encodeInput, ⟨⟨machine.toTM2ComputableAux, machine.time,
    fun x => machine.outputsFun (encodeInput x)⟩⟩, ?_⟩
  intro n
  let code := fun M : ASM n => encodeInput ⟨n,M⟩
  let width := n+1+n*n*2
  let vec := fun M : ASM n => (⟨code M,body_length n M⟩ : List.Vector Bool width)
  let _ : Fintype (ASM n) := Fintype.ofInjective (β := List.Vector Bool width) vec fun M N h =>
    code_injective n (congrArg Subtype.val h)
  apply ordinal_bijection code (code_injective n)
  intro M
  change score (code M) = _
  unfold score
  have h := rank_sum code width (body_length n)
    (fun p => f (List.replicate width true ++ [false] ++ p)) (count n) M
  have eq : (code M).length = width := body_length n M
  rw [eq] at h ⊢
  exact congrArg (1 + ·) h

end OMA.R_mo_477770_R1
