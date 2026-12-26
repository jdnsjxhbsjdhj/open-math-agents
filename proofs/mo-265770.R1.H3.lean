-- Credit: @longvvy
import OMAReductions.R_mo_265770_R1

namespace MO265770H3

open OMA.S_mo_265770

/-! ### Section 1: Core Definitions, Words, Walks, and Counterexample Structure -/

noncomputable abbrev abℕ : FreeGroup ℕ →* Multiplicative (FreeAbelianGroup ℕ) :=
  FreeGroup.lift fun x => Multiplicative.ofAdd (FreeAbelianGroup.of x)

noncomputable abbrev abMap (R : Set (FreeGroup ℕ)) :
    FreeAbelianGroup R →+ FreeAbelianGroup ℕ :=
  FreeAbelianGroup.lift fun r : R => (abℕ r.1).toAdd

abbrev BalancedTrivialHyp : Prop :=
  ∀ (R : Set (FreeGroup ℕ)),
    Subgroup.normalClosure R = ⊤ →
    Function.Injective (abMap R) →
    ∀ (F : Finset (FreeGroup ℕ)) (E : Finset ℕ),
      (F : Set (FreeGroup ℕ)) ⊆ R → F.card = E.card →
      ∀ (r : F → FreeGroup E), (∀ x : F, FreeGroup.map Subtype.val (r x) = x.1) →
        Subsingleton (PresentedGroup (Set.range r))

abbrev SimulSTHyp : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (G : Fin n → SimpleGraph V),
    (∀ (i j : Fin n), i ≤ j → G j ≤ G i) →
    (∀ (d : Fin n) (u v w : V),
      (G d).Reachable u v → (G d).Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        ((G d).induce {x : V | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩) →
    ∃ ord : V ≃ Fin (Fintype.card V),
      ∀ (d : Fin n) (u : V),
        ((∃ v : V, (G d).Reachable u v ∧ ord v < ord u) →
          ∃ v : V, (G d).Adj u v ∧ ord v < ord u) ∧
        ((∃ v : V, (G d).Reachable u v ∧ ord u < ord v) →
          ∃ v : V, (G d).Adj u v ∧ ord u < ord v)

structure AmbientPres where
  R : Set (FreeGroup ℕ)
  hR_top : Subgroup.normalClosure R = ⊤
  hR_ab : Function.Injective (abMap R)

lemma AmbientPres.one_not_mem (amb : AmbientPres) : (1 : FreeGroup ℕ) ∉ amb.R := by
  intro h1
  have h0 : abMap amb.R (FreeAbelianGroup.of ⟨1, h1⟩) = abMap amb.R 0 := by
    simp [abMap, abℕ]
  have hne : (FreeAbelianGroup.of ⟨1, h1⟩ : FreeAbelianGroup amb.R) ≠ 0 := by
    intro heq
    have := congrArg (fun z => (FreeAbelianGroup.equivFinsupp amb.R z) ⟨1, h1⟩) heq
    simp at this
  exact hne (amb.hR_ab h0)

def exitDart (p : ℕ × Bool) : ℕ × Bool := p

def enterDart (p : ℕ × Bool) : ℕ × Bool := (p.1, !p.2)

def stepStart {VX EX : Type} (src tgt : EX → VX) (p : EX × Bool) : VX :=
  if p.2 then src p.1 else tgt p.1

def stepEnd {VX EX : Type} (src tgt : EX → VX) (p : EX × Bool) : VX :=
  if p.2 then tgt p.1 else src p.1

def IsClosedWalk {VX EX : Type} (src tgt : EX → VX) (w : List (EX × Bool)) : Prop :=
  ∃ h : 0 < w.length,
    ∀ i : Fin w.length,
      stepEnd src tgt (w[i]) =
        stepStart src tgt (w[(i.1 + 1) % w.length]'(Nat.mod_lt _ h))

def walkInc {EX : Type} [DecidableEq EX] (w : List (EX × Bool)) (e : EX) : ℤ :=
  (w.map fun p => if p.1 = e then (if p.2 then (1 : ℤ) else -1) else 0).sum

lemma walkInc_nil {EX : Type} [DecidableEq EX] (e : EX) :
    walkInc ([] : List (EX × Bool)) e = 0 := rfl

lemma walkInc_cons {EX : Type} [DecidableEq EX] (p : EX × Bool) (w : List (EX × Bool)) (e : EX) :
    walkInc (p :: w) e = (if p.1 = e then (if p.2 then (1 : ℤ) else -1) else 0) + walkInc w e := rfl

lemma walkInc_append {EX : Type} [DecidableEq EX] (w₁ w₂ : List (EX × Bool)) (e : EX) :
    walkInc (w₁ ++ w₂) e = walkInc w₁ e + walkInc w₂ e := by
  simp [walkInc]

def wordLetters (w : List (ℕ × Bool)) : Finset ℕ :=
  (w.map Prod.fst).toFinset

lemma mem_wordLetters {w : List (ℕ × Bool)} {a : ℕ} :
    a ∈ wordLetters w ↔ ∃ b : Bool, (a, b) ∈ w := by
  simp only [wordLetters, List.mem_toFinset, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨x, b, hx, rfl⟩; exact ⟨b, hx⟩
  · rintro ⟨b, hb⟩; exact ⟨a, b, hb, rfl⟩

lemma card_wordLetters_le_length (w : List (ℕ × Bool)) :
    (wordLetters w).card ≤ w.length := by
  calc (wordLetters w).card = (w.map Prod.fst).toFinset.card := rfl
    _ ≤ (w.map Prod.fst).length := List.toFinset_card_le _
    _ = w.length := List.length_map _

structure Counterexample where
  amb : AmbientPres
  FY : Type
  [finFY : Fintype FY]
  [decFY : DecidableEq FY]
  word : FY → List (ℕ × Bool)
  word_ne : ∀ ψ, 0 < (word ψ).length
  rel : FY → amb.R
  rel_inj : Function.Injective rel
  word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1
  VX : Type
  [finVX : Fintype VX]
  [decVX : DecidableEq VX]
  EX : Type
  [finEX : Fintype EX]
  [decEX : DecidableEq EX]
  FX : Type
  [finFX : Fintype FX]
  [decFX : DecidableEq FX]
  src : EX → VX
  tgt : EX → VX
  fE : EX → ℕ
  fF : FX → FY
  walk : FX → List (EX × Bool)
  walk_closed : ∀ φ, IsClosedWalk src tgt (walk φ)
  walk_map : ∀ φ, (walk φ).map (fun p => (fE p.1, p.2)) = word (fF φ)
  h1_zero : ∀ z : EX → ℚ,
    (∀ v : VX, ∑ e : EX, z e * ((if tgt e = v then (1 : ℚ) else 0) - (if src e = v then 1 else 0)) = 0) →
    ∃ u : FX → ℚ, ∀ e : EX, ∑ φ : FX, u φ * (walkInc (walk φ) e : ℚ) = z e
  coeff : FX → ℤ
  coeff_cycle : ∀ e : EX, ∑ φ : FX, coeff φ * walkInc (walk φ) e = 0
  pot : VX → PresentedGroup (Set.range (fun ψ : FY => (rel ψ).1))
  pot_edge : ∀ e : EX, pot (tgt e) = pot (src e) * PresentedGroup.of (fE e)
  essential :
    (∑ φ : FX, coeff φ •
      FreeAbelianGroup.of (pot (stepStart src tgt ((walk φ)[0]'(walk_closed φ).1)), fF φ)) ≠ 0

local instance (C : Counterexample) : Fintype C.FY := C.finFY
local instance (C : Counterexample) : DecidableEq C.FY := C.decFY
local instance (C : Counterexample) : Fintype C.VX := C.finVX
local instance (C : Counterexample) : DecidableEq C.VX := C.decVX
local instance (C : Counterexample) : Fintype C.EX := C.finEX
local instance (C : Counterexample) : DecidableEq C.EX := C.decEX
local instance (C : Counterexample) : Fintype C.FX := C.finFX
local instance (C : Counterexample) : DecidableEq C.FX := C.decFX

/-! ### Section 2: Level Statistics, Complexity Order, and Minimal Counterexample -/

def mult (C : Counterexample) (ψ : C.FY) : ℕ :=
  (Finset.univ.filter fun φ : C.FX => C.fF φ = ψ).card

def facesAt (C : Counterexample) (d : ℕ) : Finset C.FY :=
  Finset.univ.filter fun ψ : C.FY => d ≤ mult C ψ

def lengthAt (C : Counterexample) (d : ℕ) : ℕ :=
  ∑ ψ ∈ facesAt C d, (C.word ψ).length

def lettersAt (C : Counterexample) (d : ℕ) : Finset ℕ :=
  (facesAt C d).biUnion fun ψ => wordLetters (C.word ψ)

def numLettersAt (C : Counterexample) (d : ℕ) : ℕ :=
  (lettersAt C d).card

def maxLevel (C : Counterexample) : ℕ :=
  Finset.univ.sup (mult C)

lemma FX_nonempty (C : Counterexample) : Nonempty C.FX := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact C.essential (by simp)

lemma maxLevel_pos (C : Counterexample) : 0 < maxLevel C := by
  obtain ⟨φ₀⟩ := FX_nonempty C
  have h1 : 1 ≤ mult C (C.fF φ₀) :=
    Finset.card_pos.mpr ⟨φ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (Finset.le_sup (f := mult C) (Finset.mem_univ _)))

lemma facesAt_eq_empty_of_gt_maxLevel (C : Counterexample) {d : ℕ} (hd : maxLevel C < d) :
    facesAt C d = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ψ hψ
  have hle : mult C ψ ≤ maxLevel C := Finset.le_sup (f := mult C) (Finset.mem_univ ψ)
  have hge : d ≤ mult C ψ := (Finset.mem_filter.mp hψ).2
  omega

lemma lengthAt_eq_zero_iff (C : Counterexample) (d : ℕ) :
    lengthAt C d = 0 ↔ facesAt C d = ∅ := by
  rw [lengthAt, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ψ hψ
    have h0 := h ψ hψ
    have hpos := C.word_ne ψ
    omega
  · intro h ψ hψ
    rw [h] at hψ
    exact (Finset.notMem_empty _ hψ).elim

lemma numLettersAt_le_lengthAt (C : Counterexample) (d : ℕ) :
    numLettersAt C d ≤ lengthAt C d := by
  calc numLettersAt C d = ((facesAt C d).biUnion fun ψ => wordLetters (C.word ψ)).card := rfl
    _ ≤ ∑ ψ ∈ facesAt C d, (wordLetters (C.word ψ)).card := Finset.card_biUnion_le
    _ ≤ ∑ ψ ∈ facesAt C d, (C.word ψ).length :=
      Finset.sum_le_sum fun ψ _ => card_wordLetters_le_length (C.word ψ)

lemma facesAt_antitone (C : Counterexample) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    facesAt C d₂ ⊆ facesAt C d₁ := by
  intro ψ hψ
  rw [facesAt, Finset.mem_filter] at hψ ⊢
  exact ⟨Finset.mem_univ _, le_trans h hψ.2⟩

lemma lettersAt_antitone (C : Counterexample) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    lettersAt C d₂ ⊆ lettersAt C d₁ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (facesAt_antitone C h)

def levelStat (C : Counterexample) (d : ℕ) : ℕ × ℕ :=
  (lengthAt C d, lengthAt C d - numLettersAt C d)

def pairLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

lemma wf_pairLt : WellFounded pairLt := by
  refine Subrelation.wf (r := Prod.Lex (· < ·) (· < ·)) ?_
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ (h | ⟨rfl, h⟩)
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ h

def listKeyLt (l₁ l₂ : List (ℕ × ℕ)) : Prop :=
  l₁.length < l₂.length ∨ (l₁.length = l₂.length ∧ List.Lex pairLt l₁ l₂)

lemma wf_fixedLen_listLex : ∀ n : ℕ,
    WellFounded (fun a b : {l : List (ℕ × ℕ) // l.length = n} => List.Lex pairLt a.1 b.1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun ⟨l, hl⟩ => Acc.intro _ fun ⟨l', hl'⟩ hlex => ?_⟩
    have h1 : l = [] := List.eq_nil_of_length_eq_zero hl
    subst h1
    cases hlex
  | succ n ih =>
    let split : {l : List (ℕ × ℕ) // l.length = n + 1} → (ℕ × ℕ) × {l : List (ℕ × ℕ) // l.length = n} :=
      fun ⟨l, hl⟩ =>
        match l, hl with
        | x :: xs, hl => (x, ⟨xs, Nat.succ.inj hl⟩)
    refine Subrelation.wf (r := InvImage (Prod.Lex pairLt (fun a b => List.Lex pairLt a.1 b.1)) split)
      ?_ (InvImage.wf split (WellFounded.prod_lex wf_pairLt ih))
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hlex
    cases l₁ with
    | nil => simp at hl₁
    | cons x₁ xs₁ =>
      cases l₂ with
      | nil => simp at hl₂
      | cons x₂ xs₂ =>
        cases hlex with
        | rel h => exact Prod.Lex.left _ _ h
        | cons h => exact Prod.Lex.right _ h

lemma wf_listKeyLt : WellFounded listKeyLt := by
  refine ⟨fun l => ?_⟩
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | h n ih_len =>
    have hsub : ∀ a : {l : List (ℕ × ℕ) // l.length = n}, Acc listKeyLt a.1 := by
      intro a
      induction (wf_fixedLen_listLex n).apply a with
      | intro a _ ih_lex =>
        refine Acc.intro a.1 fun b hb => ?_
        rcases hb with hblen | ⟨hbeq, hblex⟩
        · exact ih_len b.length (a.2 ▸ hblen) b rfl
        · exact ih_lex ⟨b, hbeq.trans a.2⟩ hblex
    exact hsub ⟨l, hlen⟩

def complexityKey (C : Counterexample) : List (ℕ × ℕ) :=
  (List.finRange (maxLevel C)).map fun i => levelStat C (maxLevel C - i.1)

def Simpler (C' C : Counterexample) : Prop :=
  listKeyLt (complexityKey C') (complexityKey C)

lemma wf_Simpler : WellFounded Simpler :=
  InvImage.wf complexityKey wf_listKeyLt

lemma exists_minimal_counterexample (C₀ : Counterexample) :
    ∃ C : Counterexample, ∀ C' : Counterexample, ¬ Simpler C' C := by
  obtain ⟨C, -, hmin⟩ := wf_Simpler.has_min Set.univ ⟨C₀, Set.mem_univ _⟩
  exact ⟨C, fun C' hlt => hmin C' (Set.mem_univ _) hlt⟩

lemma list_lex_of_first_diff {α : Type*} {r : α → α → Prop}
    {l₁ l₂ : List α} (hlen : l₁.length = l₂.length)
    (k : ℕ) (hk : k < l₁.length)
    (hpre : ∀ j, (hj : j < k) → l₁[j]'(lt_trans hj hk) = l₂[j]'(hlen ▸ lt_trans hj hk))
    (hlt : r (l₁[k]'hk) (l₂[k]'(hlen ▸ hk))) :
    List.Lex r l₁ l₂ := by
  induction l₁ generalizing l₂ k with
  | nil => simp at hk
  | cons a₁ t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      cases k with
      | zero => exact List.Lex.rel hlt
      | succ k =>
        have ha : a₁ = a₂ := hpre 0 (Nat.zero_lt_succ k)
        subst ha
        refine List.Lex.cons (ih (Nat.succ.inj hlen) k (Nat.lt_of_succ_lt_succ hk) ?_ hlt)
        intro j hj
        exact hpre (j + 1) (Nat.succ_lt_succ hj)

lemma simpler_of_level {C' C : Counterexample} {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ maxLevel C)
    (hge : ∀ h, d ≤ h →
      lengthAt C' h ≤ lengthAt C h ∧
      (lengthAt C' h = lengthAt C h → numLettersAt C h ≤ numLettersAt C' h))
    (hlt : lengthAt C' d < lengthAt C d ∨
      (lengthAt C' d = lengthAt C d ∧ numLettersAt C d < numLettersAt C' d)) :
    Simpler C' C := by
  have hmax_le : maxLevel C' ≤ maxLevel C := by
    by_contra hgt
    have hgt' : maxLevel C < maxLevel C' := Nat.lt_of_not_ge hgt
    have hne : (facesAt C' (maxLevel C')).Nonempty := by
      have hFYne : (Finset.univ : Finset C'.FY).Nonempty := by
        obtain ⟨φ⟩ := FX_nonempty C'
        exact ⟨C'.fF φ, Finset.mem_univ _⟩
      obtain ⟨ψ, -, hψ⟩ := Finset.exists_mem_eq_sup Finset.univ hFYne (mult C')
      exact ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hψ⟩⟩
    have hlen_pos : 0 < lengthAt C' (maxLevel C') := by
      by_contra h0
      have h0' : lengthAt C' (maxLevel C') = 0 := by omega
      rw [lengthAt_eq_zero_iff] at h0'
      exact hne.ne_empty h0'
    have hlen_C : lengthAt C (maxLevel C') = 0 := by
      rw [lengthAt_eq_zero_iff]
      exact facesAt_eq_empty_of_gt_maxLevel C hgt'
    have hle := (hge (maxLevel C') (by omega)).1
    omega
  unfold Simpler listKeyLt complexityKey
  simp only [List.length_map, List.length_finRange]
  by_cases hmlt : maxLevel C' < maxLevel C
  · exact Or.inl hmlt
  · have hmeq : maxLevel C' = maxLevel C := by omega
    refine Or.inr ⟨hmeq, ?_⟩
    have hpair_le : ∀ h, d ≤ h → levelStat C' h = levelStat C h ∨ pairLt (levelStat C' h) (levelStat C h) := by
      intro h hh
      obtain ⟨hl, hn⟩ := hge h hh
      by_cases hleq : lengthAt C' h = lengthAt C h
      · have hnl := hn hleq
        have hle1 := numLettersAt_le_lengthAt C h
        have hle2 := numLettersAt_le_lengthAt C' h
        by_cases hneq : numLettersAt C' h = numLettersAt C h
        · left; simp [levelStat, hleq, hneq]
        · right
          exact Or.inr ⟨hleq, by dsimp [levelStat]; omega⟩
      · right
        exact Or.inl (lt_of_le_of_ne hl hleq)
    have hpair_lt_d : pairLt (levelStat C' d) (levelStat C d) := by
      rcases hlt with hl | ⟨hleq, hnl⟩
      · exact Or.inl hl
      · have hle1 := numLettersAt_le_lengthAt C d
        have hle2 := numLettersAt_le_lengthAt C' d
        exact Or.inr ⟨hleq, by dsimp [levelStat]; omega⟩
    let S : Finset (Fin (maxLevel C)) :=
      Finset.univ.filter fun i => levelStat C' (maxLevel C - i.1) ≠ levelStat C (maxLevel C - i.1)
    have hd_mem : (⟨maxLevel C - d, by omega⟩ : Fin (maxLevel C)) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsub : maxLevel C - (maxLevel C - d) = d := by omega
      rw [hsub]
      intro heq
      rw [heq] at hpair_lt_d
      rcases hpair_lt_d with h | ⟨_, h⟩ <;> omega
    let i₀ : Fin (maxLevel C) := S.min' ⟨_, hd_mem⟩
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S ⟨_, hd_mem⟩
    have hi₀_le : i₀.1 ≤ maxLevel C - d := Finset.min'_le S ⟨maxLevel C - d, by omega⟩ hd_mem
    have hd_le_h : d ≤ maxLevel C - i₀.1 := by omega
    apply list_lex_of_first_diff (by simp [hmeq]) i₀.1 (by simp [hmeq, i₀.2])
    · intro j hj
      have hjlt : j < maxLevel C := lt_trans hj i₀.2
      have hj_not : (⟨j, hjlt⟩ : Fin (maxLevel C)) ∉ S :=
        fun hmem => not_lt_of_ge (Finset.min'_le S ⟨j, hjlt⟩ hmem) hj
      have hEq : levelStat C' (maxLevel C - j) = levelStat C (maxLevel C - j) := by
        by_contra hne
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [hmeq, hEq]
    · have hne : levelStat C' (maxLevel C - i₀.1) ≠ levelStat C (maxLevel C - i₀.1) :=
        (Finset.mem_filter.mp hi₀_mem).2
      have hlt_i₀ := (hpair_le (maxLevel C - i₀.1) hd_le_h).resolve_left hne
      simpa [hmeq] using hlt_i₀

/-! ### Section 3: Initial Counterexample from Non-Injectivity of `relationMap S` -/

private def prodConjList {S : Finset (FreeGroup ℕ)} (L : List (FreeGroup ℕ × S × Bool)) :
    FreeGroup ℕ :=
  (L.map fun t => t.1 * (if t.2.2 then t.2.1.1 else t.2.1.1⁻¹) * t.1⁻¹).prod

private def sumRelMod {S : Finset (FreeGroup ℕ)} (L : List (FreeGroup ℕ × S × Bool)) :
    FreeAbelianGroup (PresentedGroup (S : Set (FreeGroup ℕ)) × (S : Set (FreeGroup ℕ))) :=
  (L.map fun t =>
    (if t.2.2 then (1 : ℤ) else -1) •
      FreeAbelianGroup.of (PresentedGroup.mk (S : Set (FreeGroup ℕ)) t.1, ⟨t.2.1.1, t.2.1.2⟩)).sum

private lemma prodConjList_append {S : Finset (FreeGroup ℕ)} (L₁ L₂ : List (FreeGroup ℕ × S × Bool)) :
    prodConjList (L₁ ++ L₂) = prodConjList L₁ * prodConjList L₂ := by
  simp [prodConjList]

private lemma sumRelMod_append {S : Finset (FreeGroup ℕ)} (L₁ L₂ : List (FreeGroup ℕ × S × Bool)) :
    sumRelMod (L₁ ++ L₂) = sumRelMod L₁ + sumRelMod L₂ := by
  simp [sumRelMod]

private def invConjList {S : Finset (FreeGroup ℕ)} (L : List (FreeGroup ℕ × S × Bool)) :
    List (FreeGroup ℕ × S × Bool) :=
  L.reverse.map fun t => (t.1, t.2.1, !t.2.2)

private lemma prodConjList_inv {S : Finset (FreeGroup ℕ)} (L : List (FreeGroup ℕ × S × Bool)) :
    prodConjList (invConjList L) = (prodConjList L)⁻¹ := by
  induction L with
  | nil => simp [invConjList, prodConjList]
  | cons t tl ih =>
    rw [invConjList, List.reverse_cons, List.map_append, prodConjList_append]
    change prodConjList (invConjList tl) * prodConjList [(t.1, t.2.1, !t.2.2)] = _
    rw [ih]
    simp only [prodConjList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
    congr 1
    cases t.2.2 <;> simp [mul_assoc]

private lemma sumRelMod_inv {S : Finset (FreeGroup ℕ)} (L : List (FreeGroup ℕ × S × Bool)) :
    sumRelMod (invConjList L) = -sumRelMod L := by
  induction L with
  | nil => simp [invConjList, sumRelMod]
  | cons t tl ih =>
    rw [invConjList, List.reverse_cons, List.map_append, sumRelMod_append]
    change sumRelMod (invConjList tl) + sumRelMod [(t.1, t.2.1, !t.2.2)] = _
    rw [ih]
    simp only [sumRelMod, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_add]
    rw [add_comm]
    congr 1
    cases t.2.2 <;> simp

private def conjConjList {S : Finset (FreeGroup ℕ)} (v : FreeGroup ℕ)
    (L : List (FreeGroup ℕ × S × Bool)) : List (FreeGroup ℕ × S × Bool) :=
  L.map fun t => (v * t.1, t.2.1, t.2.2)

private lemma prodConjList_conj {S : Finset (FreeGroup ℕ)} (v : FreeGroup ℕ)
    (L : List (FreeGroup ℕ × S × Bool)) :
    prodConjList (conjConjList v L) = v * prodConjList L * v⁻¹ := by
  induction L with
  | nil => simp [conjConjList, prodConjList]
  | cons t tl ih =>
    simp only [conjConjList, prodConjList, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    group

private lemma sumRelMod_conj {S : Finset (FreeGroup ℕ)} {v : FreeGroup ℕ}
    (hv : v ∈ Subgroup.normalClosure (S : Set (FreeGroup ℕ)))
    (L : List (FreeGroup ℕ × S × Bool)) :
    sumRelMod (conjConjList v L) = sumRelMod L := by
  have hv1 : PresentedGroup.mk (S : Set (FreeGroup ℕ)) v = 1 :=
    (PresentedGroup.mk_eq_one_iff).mpr hv
  induction L with
  | nil => simp [conjConjList, sumRelMod]
  | cons t tl ih =>
    simp only [conjConjList, sumRelMod, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, map_mul, hv1, one_mul]

private lemma exists_conjList_of_mem_normalClosure {S : Finset (FreeGroup ℕ)} {x : FreeGroup ℕ}
    (hx : x ∈ Subgroup.normalClosure (S : Set (FreeGroup ℕ))) :
    ∃ L : List (FreeGroup ℕ × S × Bool), prodConjList L = x := by
  rw [Subgroup.normalClosure] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, hr, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
    exact ⟨[(u, ⟨r, hr⟩, true)], by simp [prodConjList]⟩
  | one => exact ⟨[], by simp [prodConjList]⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨La, rfl⟩ := iha
    obtain ⟨Lb, rfl⟩ := ihb
    exact ⟨La ++ Lb, prodConjList_append La Lb⟩
  | inv a _ iha =>
    obtain ⟨La, rfl⟩ := iha
    exact ⟨invConjList La, prodConjList_inv La⟩

private lemma exists_conjList_of_mem_commutator {S : Finset (FreeGroup ℕ)}
    {x : ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ)))}
    (hx : x ∈ commutator ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ)))) :
    ∃ L : List (FreeGroup ℕ × S × Bool), prodConjList L = x.1 ∧ sumRelMod L = 0 := by
  rw [commutator_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨La, ha⟩ := exists_conjList_of_mem_normalClosure a.2
    obtain ⟨Lb, hb⟩ := exists_conjList_of_mem_normalClosure b.2
    refine ⟨La ++ Lb ++ invConjList La ++ invConjList Lb, ?_, ?_⟩
    · simp only [prodConjList_append, prodConjList_inv, ha, hb]
      rfl
    · simp only [sumRelMod_append, sumRelMod_inv]
      abel
  | one => exact ⟨[], by simp [prodConjList], by simp [sumRelMod]⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨La, ha1, ha2⟩ := iha
    obtain ⟨Lb, hb1, hb2⟩ := ihb
    exact ⟨La ++ Lb, by rw [prodConjList_append, ha1, hb1]; rfl, by rw [sumRelMod_append, ha2, hb2, add_zero]⟩
  | inv a _ iha =>
    obtain ⟨La, ha1, ha2⟩ := iha
    exact ⟨invConjList La, by rw [prodConjList_inv, ha1]; rfl, by rw [sumRelMod_inv, ha2, neg_zero]⟩

private lemma exists_identity_sequence {S : Finset (FreeGroup ℕ)}
    (hnot : ¬ Function.Injective (relationMap (S : Set (FreeGroup ℕ)))) :
    ∃ L : List (FreeGroup ℕ × S × Bool), prodConjList L = 1 ∧ sumRelMod L ≠ 0 := by
  classical
  have hker : ∃ c : FreeAbelianGroup (PresentedGroup (S : Set (FreeGroup ℕ)) × (S : Set (FreeGroup ℕ))),
      c ≠ 0 ∧ relationMap (S : Set (FreeGroup ℕ)) c = 0 := by
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨c₁, c₂, heq, hne⟩ := hnot
    exact ⟨c₁ - c₂, sub_ne_zero.mpr hne, by rw [map_sub, heq, sub_self]⟩
  obtain ⟨c, hc_ne, hc_zero⟩ := hker
  let fsupp := FreeAbelianGroup.equivFinsupp _ c
  let uRep : PresentedGroup (S : Set (FreeGroup ℕ)) → FreeGroup ℕ := fun g =>
    Classical.choose (PresentedGroup.mk_surjective (S : Set (FreeGroup ℕ)) g)
  have huRep : ∀ g, PresentedGroup.mk (S : Set (FreeGroup ℕ)) (uRep g) = g := fun g =>
    Classical.choose_spec (PresentedGroup.mk_surjective (S : Set (FreeGroup ℕ)) g)
  let repList : PresentedGroup (S : Set (FreeGroup ℕ)) × (S : Set (FreeGroup ℕ)) →
      List (FreeGroup ℕ × S × Bool) := fun p =>
    List.replicate (fsupp p).natAbs (uRep p.1, ⟨p.2.1, p.2.2⟩, decide (0 ≤ fsupp p))
  have hrep_sum : ∀ p, sumRelMod (repList p) = fsupp p • FreeAbelianGroup.of p := by
    intro p
    simp only [repList, sumRelMod, List.map_replicate, List.sum_replicate, huRep]
    rw [← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
    congr 1
    by_cases h0 : 0 ≤ fsupp p
    · simp only [decide_eq_true_eq.mpr h0, ↓reduceIte, mul_one, Int.natAbs_of_nonneg h0]
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
      omega
  have hrep_prod : ∀ p,
      prodConjList (repList p) =
        (uRep p.1 * p.2.1 * (uRep p.1)⁻¹) ^ fsupp p := by
    intro p
    simp only [repList, prodConjList, List.map_replicate, List.prod_replicate]
    by_cases h0 : 0 ≤ fsupp p
    · simp only [decide_eq_true_eq.mpr h0, ↓reduceIte]
      conv_rhs => rw [← Int.natAbs_of_nonneg h0]
      rw [zpow_natCast]
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      have hinv : uRep p.1 * p.2.1⁻¹ * (uRep p.1)⁻¹ = (uRep p.1 * p.2.1 * (uRep p.1)⁻¹)⁻¹ := by group
      rw [hinv, inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1
      omega
  let L₀ : List (FreeGroup ℕ × S × Bool) := (fsupp.support.toList.map repList).flatten
  have hL₀_sum : sumRelMod L₀ = c := by
    have hflat : ∀ l : List (List (FreeGroup ℕ × S × Bool)),
        sumRelMod l.flatten = (l.map sumRelMod).sum := by
      intro l
      induction l with
      | nil => simp [sumRelMod]
      | cons a t ih => simp [sumRelMod_append, ih]
    rw [hflat, List.map_map]
    have hmap : (fsupp.support.toList.map (sumRelMod ∘ repList)).sum =
        ∑ p ∈ fsupp.support, fsupp p • FreeAbelianGroup.of p := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      change ∑ p ∈ fsupp.support, sumRelMod (repList p) = _
      exact Finset.sum_congr rfl fun p _ => hrep_sum p
    rw [hmap]
    apply (FreeAbelianGroup.equivFinsupp _).injective
    change (FreeAbelianGroup.equivFinsupp _) (∑ p ∈ fsupp.support, fsupp p • FreeAbelianGroup.of p) = fsupp
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single fsupp]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_zsmul, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of]
    simp [Finsupp.smul_single]
  have hL₀_mem : prodConjList L₀ ∈ Subgroup.normalClosure (S : Set (FreeGroup ℕ)) := by
    have hmem : ∀ L : List (FreeGroup ℕ × S × Bool),
        prodConjList L ∈ Subgroup.normalClosure (S : Set (FreeGroup ℕ)) := by
      intro L
      induction L with
      | nil => exact Subgroup.one_mem _
      | cons t tl ih =>
        simp only [prodConjList, List.map_cons, List.prod_cons]
        refine Subgroup.mul_mem _ ?_ ih
        apply Subgroup.normalClosure_normal.conj_mem
        cases t.2.2
        · exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure t.2.1.2)
        · exact Subgroup.subset_normalClosure t.2.1.2
    exact hmem L₀
  have hL₀_comm : (⟨prodConjList L₀, hL₀_mem⟩ : ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ)))) ∈
      commutator ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ))) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    have hab : ∀ L : List (FreeGroup ℕ × S × Bool), ∀ hL : prodConjList L ∈ Subgroup.normalClosure (S : Set (FreeGroup ℕ)),
        Additive.ofMul (Abelianization.of (⟨prodConjList L, hL⟩ : ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ))))) =
        relationMap (S : Set (FreeGroup ℕ)) (sumRelMod L) := by
      intro L
      induction L with
      | nil => intro _; simp [prodConjList, sumRelMod]; rfl
      | cons t tl ih =>
        intro hL
        have htl : prodConjList tl ∈ Subgroup.normalClosure (S : Set (FreeGroup ℕ)) := by
          clear ih hL
          induction tl with
          | nil => exact Subgroup.one_mem _
          | cons s sl ih2 =>
            simp only [prodConjList, List.map_cons, List.prod_cons]
            refine Subgroup.mul_mem _ (Subgroup.normalClosure_normal.conj_mem _ ?_ _) ih2
            cases s.2.2
            · exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure s.2.1.2)
            · exact Subgroup.subset_normalClosure s.2.1.2
        have ht : t.1 * (if t.2.2 then t.2.1.1 else t.2.1.1⁻¹) * t.1⁻¹ ∈
            Subgroup.normalClosure (S : Set (FreeGroup ℕ)) := by
          apply Subgroup.normalClosure_normal.conj_mem
          cases t.2.2
          · exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure t.2.1.2)
          · exact Subgroup.subset_normalClosure t.2.1.2
        have hmul : (⟨prodConjList (t :: tl), hL⟩ : ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ)))) =
            ⟨_, ht⟩ * ⟨prodConjList tl, htl⟩ := by
          ext; simp [prodConjList]
        rw [hmul, map_mul, ofMul_mul, ih htl]
        simp only [sumRelMod, List.map_cons, List.sum_cons, map_add]
        congr 1
        have hmk : relationMap (S : Set (FreeGroup ℕ))
            (FreeAbelianGroup.of (PresentedGroup.mk (S : Set (FreeGroup ℕ)) t.1, ⟨t.2.1.1, t.2.1.2⟩)) =
            Additive.ofMul (Abelianization.of (⟨t.1 * t.2.1.1 * t.1⁻¹,
              Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure t.2.1.2) _⟩ :
              ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ))))) := by
          simp only [relationMap, FreeAbelianGroup.lift_apply_of]
          set w := Classical.choose (PresentedGroup.mk_surjective (S : Set (FreeGroup ℕ))
            (PresentedGroup.mk (S : Set (FreeGroup ℕ)) t.1))
          have hw : PresentedGroup.mk (S : Set (FreeGroup ℕ)) w =
              PresentedGroup.mk (S : Set (FreeGroup ℕ)) t.1 :=
            Classical.choose_spec (PresentedGroup.mk_surjective _ _)
          have hwu : w * t.1⁻¹ ∈ Subgroup.normalClosure (S : Set (FreeGroup ℕ)) := by
            rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hw, mul_inv_cancel]
          set n : ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ))) := ⟨w * t.1⁻¹, hwu⟩
          set y : ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ))) :=
            ⟨t.1 * t.2.1.1 * t.1⁻¹, Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure t.2.1.2) _⟩
          have hconj : (⟨w * t.2.1.1 * w⁻¹,
              Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure t.2.1.2) w⟩ :
              ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ)))) = n * y * n⁻¹ := by
            ext; simp [n, y, mul_assoc]
          rw [hconj]; congr 1
          simp only [map_mul, map_inv]
          rw [mul_comm (Abelianization.of n) (Abelianization.of y), mul_assoc, mul_inv_cancel, mul_one]
        rcases t with ⟨tu, tr, tb⟩
        cases tb
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, map_neg, hmk]
          have hsub : (⟨tu * tr.1⁻¹ * tu⁻¹, ht⟩ :
              ↥(Subgroup.normalClosure (S : Set (FreeGroup ℕ)))) =
              (⟨tu * tr.1 * tu⁻¹, Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure tr.2) _⟩)⁻¹ := by
            ext; simp [mul_assoc]
          rw [hsub, map_inv]; rfl
        · simp only [↓reduceIte, one_smul, hmk]
    apply Additive.ofMul.injective
    rw [hab L₀ hL₀_mem, hL₀_sum, hc_zero]
    rfl
  obtain ⟨L_comm, hLc_prod, hLc_sum⟩ := exists_conjList_of_mem_commutator hL₀_comm
  refine ⟨L₀ ++ invConjList L_comm, ?_, ?_⟩
  · rw [prodConjList_append, prodConjList_inv, hLc_prod, mul_inv_cancel]
  · rw [sumRelMod_append, sumRelMod_inv, hL₀_sum, hLc_sum, neg_zero, add_zero]
    exact hc_ne

/-! #### PreComplex and Folding along `FreeGroup.Red` -/

structure PreComplex (amb : AmbientPres) (FY : Type) [Fintype FY] [DecidableEq FY]
    (word : FY → List (ℕ × Bool)) (word_ne : ∀ ψ, 0 < (word ψ).length)
    (rel : FY → amb.R) (rel_inj : Function.Injective rel)
    (word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1) where
  VX : Type
  [finVX : Fintype VX]
  [decVX : DecidableEq VX]
  EX : Type
  [finEX : Fintype EX]
  [decEX : DecidableEq EX]
  FX : Type
  [finFX : Fintype FX]
  [decFX : DecidableEq FX]
  src : EX → VX
  tgt : EX → VX
  fE : EX → ℕ
  fF : FX → FY
  walk : FX → List (EX × Bool)
  walk_closed : ∀ φ, IsClosedWalk src tgt (walk φ)
  walk_map : ∀ φ, (walk φ).map (fun p => (fE p.1, p.2)) = word (fF φ)
  h1_zero : ∀ z : EX → ℚ,
    (∀ v : VX, ∑ e : EX, z e * ((if tgt e = v then (1 : ℚ) else 0) - (if src e = v then 1 else 0)) = 0) →
    ∃ u : FX → ℚ, ∀ e : EX, ∑ φ : FX, u φ * (walkInc (walk φ) e : ℚ) = z e
  coeff : FX → ℤ
  pot : VX → PresentedGroup (Set.range (fun ψ : FY => (rel ψ).1))
  pot_edge : ∀ e : EX, pot (tgt e) = pot (src e) * PresentedGroup.of (fE e)
  essential :
    (∑ φ : FX, coeff φ •
      FreeAbelianGroup.of (pot (stepStart src tgt ((walk φ)[0]'(walk_closed φ).1)), fF φ)) ≠ 0
  W : List (EX × Bool)
  W_chain : ∀ e : EX, ∑ φ : FX, coeff φ * walkInc (walk φ) e = walkInc W e
  W_walk : ∀ i : ℕ, (hi : i + 1 < W.length) →
    stepEnd src tgt (W[i]'(by omega)) = stepStart src tgt (W[i + 1]'hi)

local instance {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {word_ne : ∀ ψ, 0 < (word ψ).length}
    {rel : FY → amb.R} {rel_inj : Function.Injective rel}
    {word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1}
    (P : PreComplex amb FY word word_ne rel rel_inj word_eval) : Fintype P.VX := P.finVX
local instance {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {word_ne : ∀ ψ, 0 < (word ψ).length}
    {rel : FY → amb.R} {rel_inj : Function.Injective rel}
    {word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1}
    (P : PreComplex amb FY word word_ne rel rel_inj word_eval) : DecidableEq P.VX := P.decVX
local instance {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {word_ne : ∀ ψ, 0 < (word ψ).length}
    {rel : FY → amb.R} {rel_inj : Function.Injective rel}
    {word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1}
    (P : PreComplex amb FY word word_ne rel rel_inj word_eval) : Fintype P.EX := P.finEX
local instance {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {word_ne : ∀ ψ, 0 < (word ψ).length}
    {rel : FY → amb.R} {rel_inj : Function.Injective rel}
    {word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1}
    (P : PreComplex amb FY word word_ne rel rel_inj word_eval) : DecidableEq P.EX := P.decEX
local instance {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {word_ne : ∀ ψ, 0 < (word ψ).length}
    {rel : FY → amb.R} {rel_inj : Function.Injective rel}
    {word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1}
    (P : PreComplex amb FY word word_ne rel rel_inj word_eval) : Fintype P.FX := P.finFX
local instance {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {word_ne : ∀ ψ, 0 < (word ψ).length}
    {rel : FY → amb.R} {rel_inj : Function.Injective rel}
    {word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1}
    (P : PreComplex amb FY word word_ne rel rel_inj word_eval) : DecidableEq P.FX := P.decFX

private def pairSetoid {α : Type*} (a b : α) : Setoid α where
  r u v := u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by rintro u v (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      trans := by
        rintro u v w (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          simp_all }

private lemma pot_stepEnd {VX EX : Type} {rels : Set (FreeGroup ℕ)}
    {src tgt : EX → VX} {fE : EX → ℕ} {pot : VX → PresentedGroup rels}
    (hpot : ∀ e, pot (tgt e) = pot (src e) * PresentedGroup.of (fE e))
    (p : EX × Bool) :
    pot (stepEnd src tgt p) =
      pot (stepStart src tgt p) *
        (if p.2 then PresentedGroup.of (fE p.1) else (PresentedGroup.of (fE p.1))⁻¹) := by
  rcases p with ⟨e, b⟩
  cases b
  · simp only [stepEnd, stepStart, Bool.false_eq_true, ↓reduceIte, hpot e, mul_inv_cancel_right]
  · simp only [stepEnd, stepStart, ↓reduceIte, hpot e]

private lemma walkInc_map_quot {EX EX' : Type} [DecidableEq EX] [DecidableEq EX']
    [Fintype EX] (q : EX → EX') (w : List (EX × Bool)) (e' : EX') :
    walkInc (w.map fun p => (q p.1, p.2)) e' =
      ∑ e ∈ Finset.univ.filter (fun e => q e = e'), walkInc w e := by
  induction w with
  | nil => simp [walkInc]
  | cons p tl ih =>
    simp only [List.map_cons, walkInc_cons, ih, Finset.sum_add_distrib]
    congr 1
    by_cases hq : q p.1 = e'
    · rw [if_pos hq]
      have hmem : p.1 ∈ Finset.univ.filter (fun e => q e = e') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro e _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
    · rw [if_neg hq]
      symm
      refine Finset.sum_eq_zero fun e he => ?_
      have hne : p.1 ≠ e := fun h => hq (h ▸ (Finset.mem_filter.mp he).2)
      simp [hne]

private lemma precomplex_fold_step {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {word_ne : ∀ ψ, 0 < (word ψ).length}
    {rel : FY → amb.R} {rel_inj : Function.Injective rel}
    {word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1}
    (P : PreComplex amb FY word word_ne rel rel_inj word_eval)
    {L' : List (ℕ × Bool)}
    (hstep : FreeGroup.Red.Step (P.W.map fun p => (P.fE p.1, p.2)) L') :
    ∃ P' : PreComplex amb FY word word_ne rel rel_inj word_eval,
      P'.W.map (fun p => (P'.fE p.1, p.2)) = L' := by
  classical
  generalize hWmap : (P.W.map fun p => (P.fE p.1, p.2)) = L₀ at hstep
  cases hstep with
  | @not A B x b =>
    have heq : P.W.map (fun p => (P.fE p.1, p.2)) = A ++ (x, b) :: (x, !b) :: B := hWmap
    have hlen : P.W.length = A.length + 2 + B.length := by
      have := congrArg List.length heq
      simp only [List.length_map, List.length_append, List.length_cons] at this
      omega
    let k := A.length
    have hk1 : k < P.W.length := by omega
    have hk2 : k + 1 < P.W.length := by omega
    let step1 := P.W[k]'hk1
    let step2 := P.W[k + 1]'hk2
    have hstep1_lab : (P.fE step1.1, step1.2) = (x, b) := by
      have h1 : (P.W.map fun p => (P.fE p.1, p.2))[k]'(by simp [hk1]) =
          (A ++ (x, b) :: (x, !b) :: B)[k]'(by simp [k]) := by
        simp [heq]
      rw [List.getElem_map] at h1
      simpa [k] using h1
    have hstep2_lab : (P.fE step2.1, step2.2) = (x, !b) := by
      have h2 : (P.W.map fun p => (P.fE p.1, p.2))[k + 1]'(by simp [hk2]) =
          (A ++ (x, b) :: (x, !b) :: B)[k + 1]'(by simp [k]) := by
        simp [heq]
      rw [List.getElem_map] at h2
      simpa [k] using h2
    have hfE_eq : P.fE step1.1 = P.fE step2.1 := by
      rw [(Prod.mk.inj hstep1_lab).1, (Prod.mk.inj hstep2_lab).1]
    have hb1 : step1.2 = b := (Prod.mk.inj hstep1_lab).2
    have hb2 : step2.2 = !b := (Prod.mk.inj hstep2_lab).2
    have hmid : stepEnd P.src P.tgt step1 = stepStart P.src P.tgt step2 := P.W_walk k hk2
    let p : P.VX := stepStart P.src P.tgt step1
    let p' : P.VX := stepEnd P.src P.tgt step2
    let e₁ : P.EX := step1.1
    let e₂ : P.EX := step2.1
    have hsrc_rel : (pairSetoid p p').r (P.src e₁) (P.src e₂) := by
      cases hb : b
      · have hs1 : stepEnd P.src P.tgt step1 = P.src e₁ := by simp [stepEnd, hb1, hb, e₁]
        have hs2 : stepStart P.src P.tgt step2 = P.src e₂ := by simp [stepStart, hb2, hb, e₂]
        exact Or.inl (hs1.symm.trans (hmid.trans hs2))
      · have hs1 : p = P.src e₁ := by simp [p, stepStart, hb1, hb, e₁]
        have hs2 : p' = P.src e₂ := by simp [p', stepEnd, hb2, hb, e₂]
        exact Or.inr (Or.inl ⟨hs1.symm, hs2.symm⟩)
    have htgt_rel : (pairSetoid p p').r (P.tgt e₁) (P.tgt e₂) := by
      cases hb : b
      · have hs1 : p = P.tgt e₁ := by simp [p, stepStart, hb1, hb, e₁]
        have hs2 : p' = P.tgt e₂ := by simp [p', stepEnd, hb2, hb, e₂]
        exact Or.inr (Or.inl ⟨hs1.symm, hs2.symm⟩)
      · have hs1 : stepEnd P.src P.tgt step1 = P.tgt e₁ := by simp [stepEnd, hb1, hb, e₁]
        have hs2 : stepStart P.src P.tgt step2 = P.tgt e₂ := by simp [stepStart, hb2, hb, e₂]
        exact Or.inl (hs1.symm.trans (hmid.trans hs2))
    have hpot_eq : P.pot p = P.pot p' := by
      have h1 := pot_stepEnd P.pot_edge step1
      have h2 := pot_stepEnd P.pot_edge step2
      rw [hmid] at h1
      dsimp only [p, p']
      rw [h2, h1, hfE_eq, hb1, hb2]
      cases b <;> simp [mul_assoc]
    let sv : Setoid P.VX := pairSetoid p p'
    let se : Setoid P.EX := pairSetoid e₁ e₂
    let qV : P.VX → Quotient sv := Quotient.mk sv
    let qE : P.EX → Quotient se := Quotient.mk se
    let src' : Quotient se → Quotient sv :=
      Quotient.lift (fun e => qV (P.src e)) (by
        rintro a₁ a₂ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact Quotient.sound hsrc_rel
        · exact Quotient.sound (sv.symm hsrc_rel))
    let tgt' : Quotient se → Quotient sv :=
      Quotient.lift (fun e => qV (P.tgt e)) (by
        rintro a₁ a₂ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact Quotient.sound htgt_rel
        · exact Quotient.sound (sv.symm htgt_rel))
    let fE' : Quotient se → ℕ :=
      Quotient.lift P.fE (by
        rintro a₁ a₂ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact hfE_eq
        · exact hfE_eq.symm)
    let pot' : Quotient sv → PresentedGroup (Set.range (fun ψ : FY => (rel ψ).1)) :=
      Quotient.lift P.pot (by
        rintro u₁ u₂ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact hpot_eq
        · exact hpot_eq.symm)
    have hstepStart' : ∀ s : P.EX × Bool, stepStart src' tgt' (qE s.1, s.2) = qV (stepStart P.src P.tgt s) := by
      rintro ⟨e, c⟩; cases c <;> rfl
    have hstepEnd' : ∀ s : P.EX × Bool, stepEnd src' tgt' (qE s.1, s.2) = qV (stepEnd P.src P.tgt s) := by
      rintro ⟨e, c⟩; cases c <;> rfl
    let W₁ : List (P.EX × Bool) := P.W.take k
    let W₂ : List (P.EX × Bool) := P.W.drop (k + 2)
    have hW_split : P.W = W₁ ++ step1 :: step2 :: W₂ := by
      have h1 : P.W = P.W.take k ++ P.W.drop k := (List.take_append_drop k P.W).symm
      have h2 : P.W.drop k = step1 :: P.W.drop (k + 1) := List.drop_eq_getElem_cons hk1
      have h3 : P.W.drop (k + 1) = step2 :: P.W.drop (k + 2) := List.drop_eq_getElem_cons hk2
      rw [h1, h2, h3]
    let W' : List (Quotient se × Bool) := (W₁ ++ W₂).map fun s => (qE s.1, s.2)
    have hW'_map : W'.map (fun s => (fE' s.1, s.2)) = A ++ B := by
      have h1 : W₁.map (fun s => (P.fE s.1, s.2)) = A := by
        have := congrArg (List.take k) heq
        rw [← List.map_take] at this
        simpa [W₁, k] using this
      have h2 : W₂.map (fun s => (P.fE s.1, s.2)) = B := by
        have := congrArg (List.drop (k + 2)) heq
        rw [← List.map_drop] at this
        have hdrop : (A ++ (x, b) :: (x, !b) :: B).drop (k + 2) = B := by
          rw [List.drop_append]
          have hA : A.drop (k + 2) = [] := List.drop_eq_nil_of_le (by omega)
          have hsub : k + 2 - A.length = 2 := by omega
          rw [hA, hsub]; rfl
        simpa [W₂, hdrop] using this
      simp only [W', List.map_map, Function.comp_def, List.map_append]
      exact congrArg₂ (· ++ ·) h1 h2
    refine ⟨{
      VX := Quotient sv
      EX := Quotient se
      FX := P.FX
      src := src'
      tgt := tgt'
      fE := fE'
      fF := P.fF
      walk := fun φ => (P.walk φ).map fun s => (qE s.1, s.2)
      walk_closed := fun φ => by
        obtain ⟨hpos, hcl⟩ := P.walk_closed φ
        refine ⟨by simpa using hpos, fun i => ?_⟩
        simp only [Fin.getElem_fin, List.getElem_map, List.length_map]
        rw [hstepEnd', hstepStart']
        exact congrArg qV (hcl ⟨i.1, by simpa using i.2⟩)
      walk_map := fun φ => by
        simp only [List.map_map, Function.comp_def]
        exact P.walk_map φ
      h1_zero := fun z' hz' => by
        -- Lift z' to z : P.EX → ℚ
        let z : P.EX → ℚ := fun e => if e₁ ≠ e₂ ∧ e = e₂ then 0 else z' (qE e)
        have hz_sum : ∀ e' : Quotient se, ∑ e ∈ Finset.univ.filter (fun e => qE e = e'), z e = z' e' := by
          intro e'
          refine Quotient.inductionOn e' fun a => ?_
          change ∑ e ∈ Finset.univ.filter (fun e => qE e = qE a), z e = z' (qE a)
          by_cases h12 : e₁ = e₂
          · have hfilt : Finset.univ.filter (fun e : P.EX => qE e = qE a) = {a} := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro h
                rcases Quotient.exact h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h12]
              · rintro rfl; rfl
            rw [hfilt, Finset.sum_singleton]
            simp [z, h12]
          · by_cases ha : a = e₁ ∨ a = e₂
            · have hfilt : Finset.univ.filter (fun e : P.EX => qE e = qE a) = {e₁, e₂} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                constructor
                · intro h
                  rcases Quotient.exact h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ha
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl) <;> rcases ha with rfl | rfl
                  · rfl
                  · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
                  · exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
                  · rfl
              rw [hfilt, Finset.sum_pair h12]
              have hq12 : qE e₁ = qE e₂ := Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
              have hqa : qE e₁ = qE a := ha.elim (fun h => h ▸ rfl) (fun h => h ▸ hq12)
              simp [z, h12, hqa]
            · push Not at ha
              have hfilt : Finset.univ.filter (fun e : P.EX => qE e = qE a) = {a} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro h
                  rcases Quotient.exact h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact (ha.2 rfl).elim
                  · exact (ha.1 rfl).elim
                · rintro rfl; rfl
              rw [hfilt, Finset.sum_singleton]
              simp [z, ha.2]
        let bdry : P.VX → ℚ := fun v =>
          ∑ e : P.EX, z e * ((if P.tgt e = v then (1 : ℚ) else 0) - (if P.src e = v then 1 else 0))
        have hbdry_sum : ∀ v' : Quotient sv,
            ∑ v ∈ Finset.univ.filter (fun v => qV v = v'), bdry v = 0 := by
          intro v'
          have h1 : ∑ v ∈ Finset.univ.filter (fun v => qV v = v'), bdry v =
              ∑ e : P.EX, z e * ((if tgt' (qE e) = v' then (1 : ℚ) else 0) -
                (if src' (qE e) = v' then 1 else 0)) := by
            simp only [bdry]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_sub_distrib]
            congr 1
            · by_cases h : qV (P.tgt e) = v'
              · rw [show tgt' (qE e) = qV (P.tgt e) from rfl, if_pos h]
                rw [Finset.sum_eq_single (P.tgt e)]
                · simp
                · intro v _ hne; simp [Ne.symm hne]
                · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
              · rw [show tgt' (qE e) = qV (P.tgt e) from rfl, if_neg h]
                refine Finset.sum_eq_zero fun v hv => ?_
                have hne : P.tgt e ≠ v := fun heqv => h (heqv ▸ (Finset.mem_filter.mp hv).2)
                simp [hne]
            · by_cases h : qV (P.src e) = v'
              · rw [show src' (qE e) = qV (P.src e) from rfl, if_pos h]
                rw [Finset.sum_eq_single (P.src e)]
                · simp
                · intro v _ hne; simp [Ne.symm hne]
                · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
              · rw [show src' (qE e) = qV (P.src e) from rfl, if_neg h]
                refine Finset.sum_eq_zero fun v hv => ?_
                have hne : P.src e ≠ v := fun heqv => h (heqv ▸ (Finset.mem_filter.mp hv).2)
                simp [hne]
          rw [h1]
          have h2 : ∑ e : P.EX, z e * ((if tgt' (qE e) = v' then (1 : ℚ) else 0) -
                (if src' (qE e) = v' then 1 else 0)) =
              ∑ e' : Quotient se,
                (∑ e ∈ Finset.univ.filter (fun e => qE e = e'), z e) *
                ((if tgt' e' = v' then (1 : ℚ) else 0) - (if src' e' = v' then 1 else 0)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := qE) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun e' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun e he => ?_
            rw [(Finset.mem_filter.mp he).2]
          rw [h2]
          simp_rw [hz_sum]
          exact hz' v'
        let lam : ℚ := if p = p' then 0 else if b then bdry p else -bdry p
        let ztilde : P.EX → ℚ := fun e =>
          z e + lam * ((if e = e₁ then (1 : ℚ) else 0) - (if e = e₂ then 1 else 0))
        have hztilde_cycle : ∀ v : P.VX,
            ∑ e : P.EX, ztilde e * ((if P.tgt e = v then (1 : ℚ) else 0) - (if P.src e = v then 1 else 0)) = 0 := by
          intro v
          have hexp : (∑ e : P.EX, ztilde e * ((if P.tgt e = v then (1 : ℚ) else 0) - (if P.src e = v then 1 else 0))) =
              bdry v + lam *
                (((if P.tgt e₁ = v then (1 : ℚ) else 0) - (if P.src e₁ = v then 1 else 0)) -
                 ((if P.tgt e₂ = v then (1 : ℚ) else 0) - (if P.src e₂ = v then 1 else 0))) := by
            simp only [ztilde, add_mul, Finset.sum_add_distrib, bdry]
            congr 1
            simp only [mul_assoc, ← Finset.mul_sum]
            congr 1
            simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hexp]
          by_cases hpp : p = p'
          · have hfilt : Finset.univ.filter (fun u : P.VX => qV u = qV v) = {v} := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro h
                rcases Quotient.exact h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hpp]
              · rintro rfl; rfl
            have hbv : bdry v = 0 := by
              have := hbdry_sum (qV v)
              rwa [hfilt, Finset.sum_singleton] at this
            simp [lam, hpp, hbv]
          · have hdiff_eq :
                ((if P.tgt e₁ = v then (1 : ℚ) else 0) - (if P.src e₁ = v then 1 else 0)) -
                ((if P.tgt e₂ = v then (1 : ℚ) else 0) - (if P.src e₂ = v then 1 else 0)) =
                if b then ((if p' = v then (1 : ℚ) else 0) - (if p = v then 1 else 0))
                else ((if p = v then (1 : ℚ) else 0) - (if p' = v then 1 else 0)) := by
              cases hb : b
              · have hs1 : P.src e₁ = P.src e₂ := by
                  have h1 : stepEnd P.src P.tgt step1 = P.src e₁ := by simp [stepEnd, hb1, hb, e₁]
                  have h2 : stepStart P.src P.tgt step2 = P.src e₂ := by simp [stepStart, hb2, hb, e₂]
                  exact h1.symm.trans (hmid.trans h2)
                have ht1 : P.tgt e₁ = p := by simp [p, stepStart, hb1, hb, e₁]
                have ht2 : P.tgt e₂ = p' := by simp [p', stepEnd, hb2, hb, e₂]
                rw [hs1, ht1, ht2]; simp
              · have ht1 : P.tgt e₁ = P.tgt e₂ := by
                  have h1 : stepEnd P.src P.tgt step1 = P.tgt e₁ := by simp [stepEnd, hb1, hb, e₁]
                  have h2 : stepStart P.src P.tgt step2 = P.tgt e₂ := by simp [stepStart, hb2, hb, e₂]
                  exact h1.symm.trans (hmid.trans h2)
                have hs1 : P.src e₁ = p := by simp [p, stepStart, hb1, hb, e₁]
                have hs2 : P.src e₂ = p' := by simp [p', stepEnd, hb2, hb, e₂]
                rw [ht1, hs1, hs2]; simp
            rw [hdiff_eq]
            by_cases hv : v = p ∨ v = p'
            · have hfilt : Finset.univ.filter (fun u : P.VX => qV u = qV p) = {p, p'} := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro h
                  rcases Quotient.exact h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact Or.inl rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · rfl
                  · exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
              have hsum0 : bdry p + bdry p' = 0 := by
                have := hbdry_sum (qV p)
                rwa [hfilt, Finset.sum_pair hpp] at this
              rcases hv with rfl | rfl <;> cases b <;> simp [lam, hpp, Ne.symm hpp] <;> linarith
            · push Not at hv
              have hfilt : Finset.univ.filter (fun u : P.VX => qV u = qV v) = {v} := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro h
                  rcases Quotient.exact h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact (hv.2 rfl).elim
                  · exact (hv.1 rfl).elim
                · rintro rfl; rfl
              have hbv : bdry v = 0 := by
                have := hbdry_sum (qV v)
                rwa [hfilt, Finset.sum_singleton] at this
              cases b <;> simp [hbv, Ne.symm hv.1, Ne.symm hv.2]
        obtain ⟨u, hu⟩ := P.h1_zero ztilde hztilde_cycle
        refine ⟨u, fun e' => ?_⟩
        have h1 : (∑ φ : P.FX, u φ * (walkInc ((P.walk φ).map fun s => (qE s.1, s.2)) e' : ℚ)) =
            ∑ e ∈ Finset.univ.filter (fun e => qE e = e'), ztilde e := by
          simp_rw [walkInc_map_quot, Int.cast_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => hu e
        rw [h1]
        have h2 : ∑ e ∈ Finset.univ.filter (fun e => qE e = e'),
            ((if e = e₁ then (1 : ℚ) else 0) - (if e = e₂ then 1 else 0)) = 0 := by
          rw [Finset.sum_sub_distrib]
          have hq12 : qE e₁ = qE e₂ := Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
          by_cases hmem : qE e₁ = e'
          · have hmem2 : qE e₂ = e' := hq12.symm.trans hmem
            rw [Finset.sum_eq_single e₁ (fun e _ hne => if_neg hne)
                  (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).elim),
                Finset.sum_eq_single e₂ (fun e _ hne => if_neg hne)
                  (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem2⟩)).elim)]
            simp
          · have hmem2 : qE e₂ ≠ e' := fun h => hmem (hq12.trans h)
            rw [Finset.sum_eq_zero (fun e he => if_neg (fun h : e = e₁ => hmem (h ▸ (Finset.mem_filter.mp he).2))),
                Finset.sum_eq_zero (fun e he => if_neg (fun h : e = e₂ => hmem2 (h ▸ (Finset.mem_filter.mp he).2)))]
            simp
        simp only [ztilde, Finset.sum_add_distrib, ← Finset.mul_sum, h2, mul_zero, add_zero]
        exact hz_sum e'
      coeff := P.coeff
      pot := pot'
      pot_edge := fun e' => Quotient.inductionOn e' fun e => P.pot_edge e
      essential := by
        have heq_es : ∀ φ : P.FX,
            pot' (stepStart src' tgt' (((P.walk φ).map fun s => (qE s.1, s.2))[0]'(by
              simpa using (P.walk_closed φ).1))) =
            P.pot (stepStart P.src P.tgt ((P.walk φ)[0]'(P.walk_closed φ).1)) := by
          intro φ
          simp only [List.getElem_map]
          rw [hstepStart']
          rfl
        simp_rw [heq_es]
        exact P.essential
      W := W'
      W_chain := fun e' => by
        simp_rw [walkInc_map_quot, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsum_P : (∑ e ∈ Finset.univ.filter (fun e => qE e = e'),
            ∑ φ : P.FX, P.coeff φ * walkInc (P.walk φ) e) =
            ∑ e ∈ Finset.univ.filter (fun e => qE e = e'), walkInc P.W e :=
          Finset.sum_congr rfl fun e _ => P.W_chain e
        rw [hsum_P, ← walkInc_map_quot qE P.W e']
        rw [hW_split]
        simp only [List.map_append, List.map_cons, walkInc_append, walkInc_cons, W']
        have hq12 : qE e₁ = qE e₂ := Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hcancel : (if qE step1.1 = e' then (if step1.2 then (1 : ℤ) else -1) else 0) +
            (if qE step2.1 = e' then (if step2.2 then (1 : ℤ) else -1) else 0) = 0 := by
          change (if qE e₁ = e' then (if step1.2 then (1 : ℤ) else -1) else 0) +
            (if qE e₂ = e' then (if step2.2 then (1 : ℤ) else -1) else 0) = 0
          rw [hq12, hb1, hb2]
          by_cases h : qE e₂ = e'
          · cases b <;> simp [h]
          · simp [h]
        omega
      W_walk := fun i hi => by
        have hlenW₁ : W₁.length = k := List.length_take_of_le (by omega)
        have hlenW₂ : W₂.length = P.W.length - (k + 2) := List.length_drop
        have hlenW' : W'.length = W₁.length + W₂.length := by simp [W']
        simp only [W', List.getElem_map]
        rw [hstepEnd', hstepStart']
        by_cases hi1 : i + 1 < k
        · have hi0 : i < W₁.length := by omega
          have hi1' : i + 1 < W₁.length := by omega
          rw [List.getElem_append_left hi0, List.getElem_append_left hi1']
          simp only [W₁, List.getElem_take]
          exact congrArg qV (P.W_walk i (by omega))
        · by_cases hi_eq : i + 1 = k
          · have hi0 : i < W₁.length := by omega
            rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
            have hidx2 : i + 1 - W₁.length = 0 := by omega
            simp only [W₁, W₂, List.getElem_take, List.getElem_drop, hidx2, add_zero]
            have hstep_l : stepEnd P.src P.tgt (P.W[i]'(by omega)) = p := by
              have := P.W_walk i (by omega)
              simpa [p, step1, hi_eq] using this
            have hstep_r : p' = stepStart P.src P.tgt (P.W[k + 2]'(by omega)) := by
              have := P.W_walk (k + 1) (by omega)
              simpa [p', step2] using this
            rw [hstep_l, ← hstep_r]
            exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · have hi0_ge : W₁.length ≤ i := by omega
            have hi1_ge : W₁.length ≤ i + 1 := by omega
            rw [List.getElem_append_right hi0_ge, List.getElem_append_right hi1_ge]
            simp only [W₂, List.getElem_drop]
            have h1 : k + 2 + (i - W₁.length) = i + 2 := by omega
            have h2 : k + 2 + (i + 1 - W₁.length) = i + 2 + 1 := by omega
            simp only [h1, h2]
            exact congrArg qV (P.W_walk (i + 2) (by omega))
    }, hW'_map⟩

private lemma precomplex_fold_red {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {word_ne : ∀ ψ, 0 < (word ψ).length}
    {rel : FY → amb.R} {rel_inj : Function.Injective rel}
    {word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1}
    {L₁ L₂ : List (ℕ × Bool)} (hred : FreeGroup.Red L₁ L₂) :
    ∀ P : PreComplex amb FY word word_ne rel rel_inj word_eval,
      P.W.map (fun p => (P.fE p.1, p.2)) = L₁ →
      ∃ P' : PreComplex amb FY word word_ne rel rel_inj word_eval,
        P'.W.map (fun p => (P'.fE p.1, p.2)) = L₂ := by
  induction hred with
  | refl => intro P hP; exact ⟨P, hP⟩
  | tail _ hstep ih =>
    intro P hP
    obtain ⟨P₁, hP₁⟩ := ih P hP
    rw [← hP₁] at hstep
    exact precomplex_fold_step P₁ hstep

/-! #### Path Helpers and Lollipop Bouquet Construction -/

private def IsPathFT {VX EX : Type} (src tgt : EX → VX) (v₀ v₁ : VX) (w : List (EX × Bool)) : Prop :=
  (w = [] ∧ v₀ = v₁) ∨
    ∃ h : 0 < w.length,
      stepStart src tgt (w[0]'h) = v₀ ∧
      stepEnd src tgt (w[w.length - 1]'(by omega)) = v₁ ∧
      ∀ i : ℕ, (hi : i + 1 < w.length) →
        stepEnd src tgt (w[i]'(by omega)) = stepStart src tgt (w[i + 1]'hi)

private lemma IsPathFT.append {VX EX : Type} {src tgt : EX → VX} {v₀ v₁ v₂ : VX}
    {w₁ w₂ : List (EX × Bool)}
    (h₁ : IsPathFT src tgt v₀ v₁ w₁) (h₂ : IsPathFT src tgt v₁ v₂ w₂) :
    IsPathFT src tgt v₀ v₂ (w₁ ++ w₂) := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨hpos1, hs1, he1, hw1⟩
  · simpa using h₂
  · rcases h₂ with ⟨rfl, rfl⟩ | ⟨hpos2, hs2, he2, hw2⟩
    · rw [List.append_nil]; exact Or.inr ⟨hpos1, hs1, he1, hw1⟩
    · right
      have hlen_app : (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hpos1]; exact hs1
      · rw [List.getElem_append_right (by omega)]
        have hidx : (w₁ ++ w₂).length - 1 - w₁.length = w₂.length - 1 := by omega
        simp only [hidx]; exact he2
      · intro i hi
        by_cases h1 : i + 1 < w₁.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          exact hw1 i h1
        · by_cases h2 : i + 1 = w₁.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hidx1 : i = w₁.length - 1 := by omega
            simp only [hidx1]
            have hidx2 : w₁.length - 1 + 1 - w₁.length = 0 := by omega
            simp only [hidx2]
            exact he1.trans hs2.symm
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hidx : i + 1 - w₁.length = (i - w₁.length) + 1 := by omega
            simp only [hidx]
            exact hw2 (i - w₁.length) (by omega)

private def revWalk {EX : Type} (w : List (EX × Bool)) : List (EX × Bool) :=
  w.reverse.map fun p => (p.1, !p.2)

private lemma walkInc_revWalk {EX : Type} [DecidableEq EX] (w : List (EX × Bool)) (e : EX) :
    walkInc (revWalk w) e = -walkInc w e := by
  induction w with
  | nil => simp [revWalk, walkInc]
  | cons p tl ih =>
    rw [revWalk, List.reverse_cons, List.map_append, walkInc_append]
    change walkInc (revWalk tl) e + walkInc [(p.1, !p.2)] e = _
    rw [ih, walkInc_cons]
    simp only [walkInc_cons, walkInc_nil, add_zero]
    by_cases h : p.1 = e
    · cases p.2 <;> simp [h]
    · simp [h]

private lemma IsPathFT.reverse {VX EX : Type} {src tgt : EX → VX} {v₀ v₁ : VX}
    {w : List (EX × Bool)} (h : IsPathFT src tgt v₀ v₁ w) :
    IsPathFT src tgt v₁ v₀ (revWalk w) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hpos, hs, he, hw⟩
  · left; simp [revWalk]
  · right
    have hlen : (revWalk w).length = w.length := by simp [revWalk]
    have hss : ∀ p : EX × Bool, stepStart src tgt (p.1, !p.2) = stepEnd src tgt p := by
      rintro ⟨e, b⟩; cases b <;> rfl
    have hse : ∀ p : EX × Bool, stepEnd src tgt (p.1, !p.2) = stepStart src tgt p := by
      rintro ⟨e, b⟩; cases b <;> rfl
    refine ⟨by omega, ?_, ?_, ?_⟩
    · simp only [revWalk, List.getElem_map, List.getElem_reverse, hss]
      have hidx : w.length - 1 - 0 = w.length - 1 := by omega
      simp only [hidx]; exact he
    · simp only [revWalk, List.getElem_map, List.getElem_reverse, hse, List.length_map, List.length_reverse]
      have hidx : w.length - 1 - (w.length - 1) = 0 := by omega
      simp only [hidx]; exact hs
    · intro i hi
      simp only [revWalk, List.getElem_map, List.getElem_reverse, hse, hss]
      have hlen' : i + 1 < w.length := by omega
      have hidx : w.length - 1 - i = (w.length - 1 - (i + 1)) + 1 := by omega
      simp only [hidx]
      exact (hw (w.length - 1 - (i + 1)) (by omega)).symm

private lemma IsPathFT.flatten {VX EX : Type} {src tgt : EX → VX} {v₀ : VX}
    {ls : List (List (EX × Bool))} (h : ∀ w ∈ ls, IsPathFT src tgt v₀ v₀ w) :
    IsPathFT src tgt v₀ v₀ ls.flatten := by
  induction ls with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons w tl ih =>
    simp only [List.flatten_cons]
    exact (h w (List.mem_cons_self ..)).append (ih fun u hu => h u (List.mem_cons_of_mem _ hu))


/-! #### Modular Lollipop Bouquet Construction -/

section Lollipop

variable {n : ℕ} (uW rW : Fin n → List (ℕ × Bool)) (hrW : ∀ k, 0 < (rW k).length)

private abbrev LVX (uW rW : Fin n → List (ℕ × Bool)) : Type :=
  Option (Σ k : Fin n, Fin (uW k).length ⊕ Fin ((rW k).length - 1))

private abbrev LEX (uW rW : Fin n → List (ℕ × Bool)) : Type :=
  Σ k : Fin n, Fin (uW k).length ⊕ Fin (rW k).length

private def stemV (k : Fin n) (i : ℕ) (hi : i ≤ (uW k).length) : LVX uW rW :=
  if h0 : i = 0 then none else some ⟨k, Sum.inl ⟨i - 1, by omega⟩⟩

private def cycV (k : Fin n) (j : ℕ) (hj : j < (rW k).length) : LVX uW rW :=
  if h0 : j = 0 then stemV uW rW k (uW k).length le_rfl
  else some ⟨k, Sum.inr ⟨j - 1, by omega⟩⟩

private def lSrc (e : LEX uW rW) : LVX uW rW :=
  match e with
  | ⟨k, Sum.inl j⟩ =>
    if ((uW k)[j]).2 then stemV uW rW k j.1 (by omega) else stemV uW rW k (j.1 + 1) (by omega)
  | ⟨k, Sum.inr j⟩ =>
    if ((rW k)[j]).2 then cycV uW rW k j.1 j.2
    else cycV uW rW k ((j.1 + 1) % (rW k).length) (Nat.mod_lt _ (hrW k))

private def lTgt (e : LEX uW rW) : LVX uW rW :=
  match e with
  | ⟨k, Sum.inl j⟩ =>
    if ((uW k)[j]).2 then stemV uW rW k (j.1 + 1) (by omega) else stemV uW rW k j.1 (by omega)
  | ⟨k, Sum.inr j⟩ =>
    if ((rW k)[j]).2 then cycV uW rW k ((j.1 + 1) % (rW k).length) (Nat.mod_lt _ (hrW k))
    else cycV uW rW k j.1 j.2

private def lFE (e : LEX uW rW) : ℕ :=
  match e with
  | ⟨k, Sum.inl j⟩ => ((uW k)[j]).1
  | ⟨k, Sum.inr j⟩ => ((rW k)[j]).1

private def lWalk (k : Fin n) : List (LEX uW rW × Bool) :=
  (List.finRange (rW k).length).map fun j => (⟨k, Sum.inr j⟩, ((rW k)[j]).2)

private lemma lStepStart_stem (k : Fin n) (j : Fin (uW k).length) :
    stepStart (lSrc uW rW hrW) (lTgt uW rW hrW) (⟨k, Sum.inl j⟩, ((uW k)[j]).2) =
      stemV uW rW k j.1 (by omega) := by
  dsimp only [stepStart, lSrc, lTgt]; cases ((uW k)[j]).2 <;> rfl

private lemma lStepEnd_stem (k : Fin n) (j : Fin (uW k).length) :
    stepEnd (lSrc uW rW hrW) (lTgt uW rW hrW) (⟨k, Sum.inl j⟩, ((uW k)[j]).2) =
      stemV uW rW k (j.1 + 1) (by omega) := by
  dsimp only [stepEnd, lSrc, lTgt]; cases ((uW k)[j]).2 <;> rfl

private lemma lStepStart_cyc (k : Fin n) (j : Fin (rW k).length) :
    stepStart (lSrc uW rW hrW) (lTgt uW rW hrW) (⟨k, Sum.inr j⟩, ((rW k)[j]).2) =
      cycV uW rW k j.1 j.2 := by
  dsimp only [stepStart, lSrc, lTgt]; cases ((rW k)[j]).2 <;> rfl

private lemma lStepEnd_cyc (k : Fin n) (j : Fin (rW k).length) :
    stepEnd (lSrc uW rW hrW) (lTgt uW rW hrW) (⟨k, Sum.inr j⟩, ((rW k)[j]).2) =
      cycV uW rW k ((j.1 + 1) % (rW k).length) (Nat.mod_lt _ (hrW k)) := by
  dsimp only [stepEnd, lSrc, lTgt]; cases ((rW k)[j]).2 <;> rfl

private lemma lWalk_closed (k : Fin n) :
    IsClosedWalk (lSrc uW rW hrW) (lTgt uW rW hrW) (lWalk uW rW k) := by
  refine ⟨by simp [lWalk, hrW k], fun i => ?_⟩
  have hi : i.1 < (rW k).length := by simpa [lWalk] using i.2
  rw [Fin.getElem_fin]
  have h1 : (lWalk uW rW k)[i.1]'i.2 = (⟨k, Sum.inr ⟨i.1, hi⟩⟩, ((rW k)[(⟨i.1, hi⟩ : Fin (rW k).length)]).2) := by
    simp [lWalk]
  have h2 : (lWalk uW rW k)[(i.1 + 1) % (lWalk uW rW k).length]'(Nat.mod_lt _ (by simp [lWalk, hrW k])) =
      (⟨k, Sum.inr ⟨(i.1 + 1) % (rW k).length, Nat.mod_lt _ (hrW k)⟩⟩,
       ((rW k)[(⟨(i.1 + 1) % (rW k).length, Nat.mod_lt _ (hrW k)⟩ : Fin (rW k).length)]).2) := by
    simp [lWalk]
  rw [h1, h2, lStepEnd_cyc, lStepStart_cyc]

private lemma lWalk_map (k : Fin n) :
    (lWalk uW rW k).map (fun p => (lFE uW rW p.1, p.2)) = rW k := by
  apply List.ext_getElem (by simp [lWalk])
  intro j hj1 hj2
  simp [lWalk, lFE]

private lemma lWalk_inc (k : Fin n) (e : LEX uW rW) :
    walkInc (lWalk uW rW k) e =
      match e with
      | ⟨_, Sum.inl _⟩ => 0
      | ⟨k', Sum.inr j⟩ => if k' = k then (if ((rW k')[j]).2 then 1 else -1) else 0 := by
  have hsum_fin : walkInc (lWalk uW rW k) e =
      ∑ j : Fin (rW k).length,
        (if (⟨k, Sum.inr j⟩ : LEX uW rW) = e then (if ((rW k)[j]).2 then (1 : ℤ) else -1) else 0) := by
    simp only [walkInc, lWalk, List.map_map, Function.comp_def, ← Fin.sum_univ_def]
  rw [hsum_fin]
  rcases e with ⟨k', j | j⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (⟨k, Sum.inr i⟩ : LEX uW rW) ≠ ⟨k', Sum.inl j⟩ := by
      intro h; have hk := (Sigma.mk.inj h).1; subst hk; cases eq_of_heq (Sigma.mk.inj h).2
    simp [hne]
  · dsimp only
    by_cases hk : k' = k
    · subst hk
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        have : (⟨k', Sum.inr i⟩ : LEX uW rW) ≠ ⟨k', Sum.inr j⟩ := fun h =>
          hne (Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2))
        simp [this]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (⟨k, Sum.inr i⟩ : LEX uW rW) ≠ ⟨k', Sum.inr j⟩ := fun h => hk (Sigma.mk.inj h).1.symm
      simp [this]

private def sgnQ (b : Bool) : ℚ := if b then 1 else -1

private lemma sgnQ_mul_self (b : Bool) : sgnQ b * sgnQ b = 1 := by
  cases b <;> simp [sgnQ]

private lemma lBdry_eq_sum_steps (z : LEX uW rW → ℚ) (v : LVX uW rW) :
    (∑ e : LEX uW rW, z e *
      ((if lTgt uW rW hrW e = v then (1 : ℚ) else 0) - (if lSrc uW rW hrW e = v then 1 else 0))) =
    (∑ k : Fin n, ∑ j : Fin (uW k).length,
      (sgnQ ((uW k)[j]).2 * z ⟨k, Sum.inl j⟩) *
        ((if stemV uW rW k (j.1 + 1) (by omega) = v then (1 : ℚ) else 0) -
         (if stemV uW rW k j.1 (by omega) = v then 1 else 0))) +
    (∑ k : Fin n, ∑ j : Fin (rW k).length,
      (sgnQ ((rW k)[j]).2 * z ⟨k, Sum.inr j⟩) *
        ((if cycV uW rW k ((j.1 + 1) % (rW k).length) (Nat.mod_lt _ (hrW k)) = v then (1 : ℚ) else 0) -
         (if cycV uW rW k j.1 j.2 = v then 1 else 0))) := by
  rw [Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [lTgt, lSrc, sgnQ]
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [lTgt, lSrc, sgnQ]
    split_ifs <;> ring

private lemma lH1_zero (z : LEX uW rW → ℚ)
    (hz : ∀ v : LVX uW rW, ∑ e : LEX uW rW, z e *
      ((if lTgt uW rW hrW e = v then (1 : ℚ) else 0) - (if lSrc uW rW hrW e = v then 1 else 0)) = 0) :
    ∃ u : Fin n → ℚ, ∀ e : LEX uW rW, ∑ k : Fin n, u k * (walkInc (lWalk uW rW k) e : ℚ) = z e := by
  let zS (k : Fin n) (j : Fin (uW k).length) : ℚ := sgnQ ((uW k)[j]).2 * z ⟨k, Sum.inl j⟩
  let zC (k : Fin n) (j : Fin (rW k).length) : ℚ := sgnQ ((rW k)[j]).2 * z ⟨k, Sum.inr j⟩
  let c (k : Fin n) : ℚ := zC k ⟨0, hrW k⟩
  have hcyc_const : ∀ (k : Fin n) (j : ℕ) (hj : j < (rW k).length), zC k ⟨j, hj⟩ = c k := by
    intro k j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      let v : LVX uW rW := some ⟨k, Sum.inr ⟨j, by omega⟩⟩
      have hzv := hz v
      rw [lBdry_eq_sum_steps] at hzv
      have hstem0 : ∀ (k' : Fin n) (i : ℕ) (hi : i ≤ (uW k').length), stemV uW rW k' i hi ≠ v := by
        intro k' i hi
        dsimp only [stemV, v]; split_ifs
        · simp
        · intro h
          have hk' := (Sigma.mk.inj (Option.some.inj h)).1
          subst hk'
          cases eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
      have hS0 : (∑ k' : Fin n, ∑ i : Fin (uW k').length,
          zS k' i * ((if stemV uW rW k' (i.1 + 1) (by omega) = v then (1 : ℚ) else 0) -
            (if stemV uW rW k' i.1 (by omega) = v then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun i _ => by
          rw [if_neg (hstem0 k' (i.1 + 1) _), if_neg (hstem0 k' i.1 _)]; simp
      have hC_other : ∀ k' : Fin n, k' ≠ k →
          (∑ i : Fin (rW k').length,
            zC k' i * ((if cycV uW rW k' ((i.1 + 1) % (rW k').length) (Nat.mod_lt _ (hrW k')) = v then (1 : ℚ) else 0) -
              (if cycV uW rW k' i.1 i.2 = v then 1 else 0))) = 0 := by
        intro k' hk'
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : cycV uW rW k' ((i.1 + 1) % (rW k').length) (Nat.mod_lt _ (hrW k')) ≠ v := by
          dsimp only [cycV, v]; split_ifs
          · exact hstem0 _ _ _
          · intro h; exact hk' (Sigma.mk.inj (Option.some.inj h)).1
        have h2 : cycV uW rW k' i.1 i.2 ≠ v := by
          dsimp only [cycV, v]; split_ifs
          · exact hstem0 _ _ _
          · intro h; exact hk' (Sigma.mk.inj (Option.some.inj h)).1
        rw [if_neg h1, if_neg h2]; simp
      have hC_k : (∑ i : Fin (rW k).length,
          zC k i * ((if cycV uW rW k ((i.1 + 1) % (rW k).length) (Nat.mod_lt _ (hrW k)) = v then (1 : ℚ) else 0) -
            (if cycV uW rW k i.1 i.2 = v then 1 else 0))) =
          zC k ⟨j, by omega⟩ - zC k ⟨j + 1, hj⟩ := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨j, by omega⟩]
          · have hmod : (j + 1) % (rW k).length = j + 1 := Nat.mod_eq_of_lt hj
            have hveq : cycV uW rW k ((j + 1) % (rW k).length) (Nat.mod_lt _ (hrW k)) = v := by
              simp [cycV, hmod, v]
            rw [if_pos hveq, mul_one]
          · intro i _ hne
            have hne_v : cycV uW rW k ((i.1 + 1) % (rW k).length) (Nat.mod_lt _ (hrW k)) ≠ v := by
              dsimp only [cycV, v]; split_ifs with h0
              · exact hstem0 _ _ _
              · intro h
                have hi : (i.1 + 1) % (rW k).length - 1 = j :=
                  Fin.mk.inj (Sum.inr.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2))
                have hlt : i.1 + 1 < (rW k).length := by
                  have := i.2
                  by_contra hge
                  have heq : i.1 + 1 = (rW k).length := by omega
                  rw [heq, Nat.mod_self] at h0; exact h0 rfl
                rw [Nat.mod_eq_of_lt hlt] at hi
                apply hne; ext; dsimp only; omega
            rw [if_neg hne_v, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
          · have hveq : cycV uW rW k (j + 1) hj = v := by simp [cycV, v]
            rw [if_pos hveq, mul_one]
          · intro i _ hne
            have hne_v : cycV uW rW k i.1 i.2 ≠ v := by
              dsimp only [cycV, v]; split_ifs with h0
              · exact hstem0 _ _ _
              · intro h
                have hi : i.1 - 1 = j :=
                  Fin.mk.inj (Sum.inr.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2))
                apply hne; ext; dsimp only; have := i.2; omega
            rw [if_neg hne_v, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hC_sum : (∑ k' : Fin n, ∑ i : Fin (rW k').length,
          zC k' i * ((if cycV uW rW k' ((i.1 + 1) % (rW k').length) (Nat.mod_lt _ (hrW k')) = v then (1 : ℚ) else 0) -
            (if cycV uW rW k' i.1 i.2 = v then 1 else 0))) =
          zC k ⟨j, by omega⟩ - zC k ⟨j + 1, hj⟩ := by
        rw [Finset.sum_eq_single k (fun k' _ hne => hC_other k' hne)
          (fun hnot => (hnot (Finset.mem_univ _)).elim)]
        exact hC_k
      change (∑ k' : Fin n, ∑ i : Fin (uW k').length,
          zS k' i * ((if stemV uW rW k' (i.1 + 1) (by omega) = v then (1 : ℚ) else 0) -
            (if stemV uW rW k' i.1 (by omega) = v then 1 else 0))) +
        (∑ k' : Fin n, ∑ i : Fin (rW k').length,
          zC k' i * ((if cycV uW rW k' ((i.1 + 1) % (rW k').length) (Nat.mod_lt _ (hrW k')) = v then (1 : ℚ) else 0) -
            (if cycV uW rW k' i.1 i.2 = v then 1 else 0))) = 0 at hzv
      rw [hS0, hC_sum, zero_add] at hzv
      linarith
  have hcyc_bdry0 : ∀ (k' : Fin n) (v : LVX uW rW),
      (∑ i : Fin (rW k').length,
        zC k' i * ((if cycV uW rW k' ((i.1 + 1) % (rW k').length) (Nat.mod_lt _ (hrW k')) = v then (1 : ℚ) else 0) -
          (if cycV uW rW k' i.1 i.2 = v then 1 else 0))) = 0 := by
    intro k' v
    have hconst : ∀ i : Fin (rW k').length, zC k' i = c k' := fun i => hcyc_const k' i.1 i.2
    simp_rw [hconst, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hbij : (∑ i : Fin (rW k').length,
        if cycV uW rW k' ((i.1 + 1) % (rW k').length) (Nat.mod_lt _ (hrW k')) = v then (1 : ℚ) else 0) =
        ∑ i : Fin (rW k').length, if cycV uW rW k' i.1 i.2 = v then (1 : ℚ) else 0 := by
      let shift : Fin (rW k').length ≃ Fin (rW k').length :=
        { toFun := fun i => ⟨(i.1 + 1) % (rW k').length, Nat.mod_lt _ (hrW k')⟩
          invFun := fun i => ⟨(i.1 + (rW k').length - 1) % (rW k').length, Nat.mod_lt _ (hrW k')⟩
          left_inv := fun i => by
            ext; dsimp only
            by_cases h : i.1 + 1 < (rW k').length
            · rw [Nat.mod_eq_of_lt h]
              have : i.1 + 1 + (rW k').length - 1 = i.1 + (rW k').length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
            · have heq : i.1 + 1 = (rW k').length := by omega
              rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          right_inv := fun i => by
            ext; dsimp only
            have hpos := hrW k'
            have hi := i.2
            by_cases h : i.1 = 0
            · have h0 : (i.1 + (rW k').length - 1) % (rW k').length = (rW k').length - 1 := by
                rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
              rw [h0, h]
              have h1 : (rW k').length - 1 + 1 = (rW k').length := by omega
              rw [h1, Nat.mod_self]
            · have h1 : (i.1 + (rW k').length - 1) % (rW k').length = i.1 - 1 := by
                have heq : i.1 + (rW k').length - 1 = (i.1 - 1) + (rW k').length := by omega
                rw [heq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
              rw [h1]
              have h2 : i.1 - 1 + 1 = i.1 := by omega
              rw [h2, Nat.mod_eq_of_lt hi] }
      exact Fintype.sum_equiv shift _ _ (fun _ => rfl)
    rw [hbij, sub_self, mul_zero]
  have hstem_zero : ∀ (k : Fin n) (m : ℕ) (hm : m < (uW k).length),
      zS k ⟨(uW k).length - 1 - m, by omega⟩ = 0 := by
    intro k m
    induction m with
    | zero =>
      intro hm
      let idx := (uW k).length - 1
      let v : LVX uW rW := some ⟨k, Sum.inl ⟨idx, by omega⟩⟩
      have hzv := hz v
      rw [lBdry_eq_sum_steps] at hzv
      change (∑ k' : Fin n, ∑ i : Fin (uW k').length,
          zS k' i * ((if stemV uW rW k' (i.1 + 1) (by omega) = v then (1 : ℚ) else 0) -
            (if stemV uW rW k' i.1 (by omega) = v then 1 else 0))) +
        (∑ k' : Fin n, ∑ i : Fin (rW k').length,
          zC k' i * ((if cycV uW rW k' ((i.1 + 1) % (rW k').length) (Nat.mod_lt _ (hrW k')) = v then (1 : ℚ) else 0) -
            (if cycV uW rW k' i.1 i.2 = v then 1 else 0))) = 0 at hzv
      simp_rw [hcyc_bdry0, Finset.sum_const_zero, add_zero] at hzv
      rw [Finset.sum_eq_single k] at hzv
      · rw [Finset.sum_eq_single ⟨idx, by omega⟩] at hzv
        · have h1 : stemV uW rW k (idx + 1) (by omega) = v := by
            have hne0 : idx + 1 ≠ 0 := by omega
            simp only [stemV, dif_neg hne0, v, Nat.add_sub_cancel]
          have h2 : stemV uW rW k idx (by omega) ≠ v := by
            dsimp only [stemV, v]; split_ifs with h0
            · simp
            · intro h
              have hi : idx - 1 = idx := Fin.mk.inj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2))
              omega
          rw [if_pos h1, if_neg h2, sub_zero, mul_one] at hzv
          simpa [idx] using hzv
        · intro i _ hne
          have hi2 := i.2
          have h1 : stemV uW rW k (i.1 + 1) (by omega) ≠ v := by
            have hne0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [stemV, dif_neg hne0, v]
            intro h
            have hi : i.1 + 1 - 1 = idx := Fin.mk.inj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2))
            apply hne; ext; dsimp only [idx] at hi ⊢; omega
          have h2 : stemV uW rW k i.1 (by omega) ≠ v := by
            dsimp only [stemV, v]; split_ifs with h0
            · simp
            · intro h
              have hi : i.1 - 1 = idx := Fin.mk.inj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2))
              dsimp only [idx] at hi; omega
          rw [if_neg h1, if_neg h2, sub_self, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi2 := i.2
        have h1 : stemV uW rW k' (i.1 + 1) (by omega) ≠ v := by
          have hne0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [stemV, dif_neg hne0, v]
          intro h; exact hk' (Sigma.mk.inj (Option.some.inj h)).1
        have h2 : stemV uW rW k' i.1 (by omega) ≠ v := by
          dsimp only [stemV, v]; split_ifs
          · simp
          · intro h; exact hk' (Sigma.mk.inj (Option.some.inj h)).1
        rw [if_neg h1, if_neg h2, sub_self, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    | succ m ih =>
      intro hm
      have hnext := ih (by omega)
      let idx := (uW k).length - 1 - (m + 1)
      let v : LVX uW rW := some ⟨k, Sum.inl ⟨idx, by omega⟩⟩
      have hzv := hz v
      rw [lBdry_eq_sum_steps] at hzv
      change (∑ k' : Fin n, ∑ i : Fin (uW k').length,
          zS k' i * ((if stemV uW rW k' (i.1 + 1) (by omega) = v then (1 : ℚ) else 0) -
            (if stemV uW rW k' i.1 (by omega) = v then 1 else 0))) +
        (∑ k' : Fin n, ∑ i : Fin (rW k').length,
          zC k' i * ((if cycV uW rW k' ((i.1 + 1) % (rW k').length) (Nat.mod_lt _ (hrW k')) = v then (1 : ℚ) else 0) -
            (if cycV uW rW k' i.1 i.2 = v then 1 else 0))) = 0 at hzv
      simp_rw [hcyc_bdry0, Finset.sum_const_zero, add_zero] at hzv
      rw [Finset.sum_eq_single k] at hzv
      · simp only [mul_sub, Finset.sum_sub_distrib] at hzv
        have hsum1 : (∑ i : Fin (uW k).length,
            zS k i * if stemV uW rW k (i.1 + 1) (by omega) = v then (1 : ℚ) else 0) =
            zS k ⟨idx, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨idx, by omega⟩]
          · have hveq : stemV uW rW k (idx + 1) (by omega) = v := by
              have hne0 : idx + 1 ≠ 0 := by omega
              simp only [stemV, dif_neg hne0, v, Nat.add_sub_cancel]
            rw [if_pos hveq, mul_one]
          · intro i _ hne
            have hi2 := i.2
            have h1 : stemV uW rW k (i.1 + 1) (by omega) ≠ v := by
              have hne0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
              simp only [stemV, dif_neg hne0, v]
              intro h
              have hi : i.1 + 1 - 1 = idx := Fin.mk.inj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2))
              apply hne; ext; dsimp only [idx] at hi ⊢; omega
            rw [if_neg h1, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hsum2 : (∑ i : Fin (uW k).length,
            zS k i * if stemV uW rW k i.1 (by omega) = v then (1 : ℚ) else 0) =
            zS k ⟨idx + 1, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨idx + 1, by omega⟩]
          · have hveq : stemV uW rW k (idx + 1) (by omega) = v := by
              have hne0 : idx + 1 ≠ 0 := by omega
              simp only [stemV, dif_neg hne0, v, Nat.add_sub_cancel]
            rw [if_pos hveq, mul_one]
          · intro i _ hne
            have hi2 := i.2
            have h1 : stemV uW rW k i.1 (by omega) ≠ v := by
              dsimp only [stemV, v]; split_ifs with h0
              · simp
              · intro h
                have hi : i.1 - 1 = idx := Fin.mk.inj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2))
                apply hne; ext; dsimp only [idx] at hi ⊢; omega
            rw [if_neg h1, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [hsum1, hsum2] at hzv
        have hznext : zS k ⟨idx + 1, by omega⟩ = 0 := by
          convert hnext using 2; ext; dsimp only [idx]; omega
        rw [hznext, sub_zero] at hzv
        exact hzv
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi2 := i.2
        have h1 : stemV uW rW k' (i.1 + 1) (by omega) ≠ v := by
          have hne0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [stemV, dif_neg hne0, v]
          intro h; exact hk' (Sigma.mk.inj (Option.some.inj h)).1
        have h2 : stemV uW rW k' i.1 (by omega) ≠ v := by
          dsimp only [stemV, v]; split_ifs
          · simp
          · intro h; exact hk' (Sigma.mk.inj (Option.some.inj h)).1
        rw [if_neg h1, if_neg h2, sub_self, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine ⟨c, fun e => ?_⟩
  rcases e with ⟨k, j | j⟩
  · simp only [lWalk_inc, Int.cast_zero, mul_zero, Finset.sum_const_zero]
    have h0 : zS k j = 0 := by
      have hj2 := j.2
      have := hstem_zero k ((uW k).length - 1 - j.1) (by omega)
      convert this using 2; ext; dsimp only; omega
    have hmul := congrArg (sgnQ ((uW k)[j]).2 * ·) h0
    simp only [zS, ← mul_assoc, sgnQ_mul_self, one_mul, mul_zero] at hmul
    exact hmul.symm
  · simp_rw [lWalk_inc]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hcast : ((if ((rW k)[j]).2 then (1 : ℤ) else (-1 : ℤ) : ℤ) : ℚ) = sgnQ ((rW k)[j]).2 := by
        by_cases hb : ((rW k)[j.1]'j.2).2 = true <;> simp [Fin.getElem_fin, hb, sgnQ]
      rw [hcast, ← hcyc_const k j.1 j.2]
      dsimp only [zC]
      rw [mul_comm (sgnQ _), mul_assoc, sgnQ_mul_self, mul_one]
    · intro k' _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ k)).elim

end Lollipop

private lemma exists_initial_counterexample (amb : AmbientPres) (S : Finset (FreeGroup ℕ))
    (hSR : (S : Set (FreeGroup ℕ)) ⊆ amb.R)
    (hnot : ¬ Function.Injective (relationMap (S : Set (FreeGroup ℕ)))) :
    Nonempty Counterexample := by
  classical
  obtain ⟨L, hL_prod, hL_sum⟩ := exists_identity_sequence hnot
  let FY := S
  let word : FY → List (ℕ × Bool) := fun ψ => ψ.1.toWord
  have word_ne : ∀ ψ : FY, 0 < (word ψ).length := by
    intro ψ
    by_contra h0
    have hlen0 : ψ.1.toWord.length = 0 := by dsimp [word] at h0; omega
    have hnil : ψ.1.toWord = [] := List.eq_nil_of_length_eq_zero hlen0
    have h1 : ψ.1 = 1 := by rw [← FreeGroup.mk_toWord (x := ψ.1), hnil]; rfl
    exact amb.one_not_mem (h1 ▸ hSR ψ.2)
  let rel : FY → amb.R := fun ψ => ⟨ψ.1, hSR ψ.2⟩
  have rel_inj : Function.Injective rel := fun _ _ h => Subtype.ext (congrArg (fun x : amb.R => x.1) h)
  have word_eval : ∀ ψ : FY, FreeGroup.mk (word ψ) = (rel ψ).1 := fun _ => FreeGroup.mk_toWord
  have hrange : Set.range (fun ψ : FY => (rel ψ).1) = (S : Set (FreeGroup ℕ)) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, rel]
    exact ⟨fun ⟨ψ, hψ⟩ => hψ ▸ ψ.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let n : ℕ := L.length
  let uW : Fin n → List (ℕ × Bool) := fun k => (L[k]).1.toWord
  let rS : Fin n → FY := fun k => (L[k]).2.1
  let rW : Fin n → List (ℕ × Bool) := fun k => word (rS k)
  let sgn : Fin n → Bool := fun k => (L[k]).2.2
  have hrW : ∀ k : Fin n, 0 < (rW k).length := fun k => word_ne (rS k)
  let coeff : Fin n → ℤ := fun k => if sgn k then 1 else -1
  let stemFwd (k : Fin n) : List (LEX uW rW × Bool) :=
    (List.finRange (uW k).length).map fun j => (⟨k, Sum.inl j⟩, ((uW k)[j]).2)
  let cycWalk (k : Fin n) : List (LEX uW rW × Bool) :=
    if sgn k then lWalk uW rW k else revWalk (lWalk uW rW k)
  let loop (k : Fin n) : List (LEX uW rW × Bool) :=
    stemFwd k ++ cycWalk k ++ revWalk (stemFwd k)
  let W : List (LEX uW rW × Bool) := ((List.finRange n).map loop).flatten
  have hstemFwd_path : ∀ k : Fin n,
      IsPathFT (lSrc uW rW hrW) (lTgt uW rW hrW) none (stemV uW rW k (uW k).length le_rfl) (stemFwd k) := by
    intro k
    by_cases h0 : (uW k).length = 0
    · left; exact ⟨by simp [stemFwd, h0], by simp [stemV, h0]⟩
    · right
      have hpos_u : 0 < (uW k).length := Nat.pos_of_ne_zero h0
      refine ⟨by simp [stemFwd, hpos_u], ?_, ?_, ?_⟩
      · have h0s : (stemFwd k)[0]'(by simp [stemFwd, hpos_u]) =
            (⟨k, Sum.inl ⟨0, hpos_u⟩⟩, ((uW k)[(⟨0, hpos_u⟩ : Fin (uW k).length)]).2) := by
          simp [stemFwd]
        rw [h0s, lStepStart_stem]; simp [stemV]
      · have hlast : (stemFwd k)[(stemFwd k).length - 1]'(by simp [stemFwd]; omega) =
            (⟨k, Sum.inl ⟨(uW k).length - 1, by omega⟩⟩,
             ((uW k)[(⟨(uW k).length - 1, by omega⟩ : Fin (uW k).length)]).2) := by
          simp [stemFwd]
        rw [hlast, lStepEnd_stem]
        have heq : (uW k).length - 1 + 1 = (uW k).length := by omega
        simp only [heq]
      · intro i hi
        have hi_lt : i + 1 < (uW k).length := by simpa [stemFwd] using hi
        have ha : (stemFwd k)[i]'(by omega) =
            (⟨k, Sum.inl ⟨i, by omega⟩⟩, ((uW k)[(⟨i, by omega⟩ : Fin (uW k).length)]).2) := by
          simp [stemFwd]
        have hb : (stemFwd k)[i + 1]'hi =
            (⟨k, Sum.inl ⟨i + 1, hi_lt⟩⟩, ((uW k)[(⟨i + 1, hi_lt⟩ : Fin (uW k).length)]).2) := by
          simp [stemFwd]
        rw [ha, hb, lStepEnd_stem, lStepStart_stem]
  have hwalk_path : ∀ k : Fin n,
      IsPathFT (lSrc uW rW hrW) (lTgt uW rW hrW)
        (stemV uW rW k (uW k).length le_rfl) (stemV uW rW k (uW k).length le_rfl) (lWalk uW rW k) := by
    intro k
    right
    have hpos : 0 < (lWalk uW rW k).length := by simp [lWalk, hrW k]
    refine ⟨hpos, ?_, ?_, ?_⟩
    · have h0s : (lWalk uW rW k)[0]'hpos =
          (⟨k, Sum.inr ⟨0, hrW k⟩⟩, ((rW k)[(⟨0, hrW k⟩ : Fin (rW k).length)]).2) := by
        simp [lWalk]
      rw [h0s, lStepStart_cyc]; simp [cycV]
    · have hlast : (lWalk uW rW k)[(lWalk uW rW k).length - 1]'(by omega) =
          (⟨k, Sum.inr ⟨(rW k).length - 1, by have := hrW k; omega⟩⟩,
           ((rW k)[(⟨(rW k).length - 1, by have := hrW k; omega⟩ : Fin (rW k).length)]).2) := by
        simp [lWalk]
      rw [hlast, lStepEnd_cyc]
      have hmod : ((rW k).length - 1 + 1) % (rW k).length = 0 := by
        have : (rW k).length - 1 + 1 = (rW k).length := by have := hrW k; omega
        rw [this, Nat.mod_self]
      simp [cycV, hmod]
    · intro i hi
      have hcl := (lWalk_closed uW rW hrW k).2 ⟨i, by omega⟩
      have hmod : (i + 1) % (lWalk uW rW k).length = i + 1 := Nat.mod_eq_of_lt hi
      simpa [hmod] using hcl
  have hW_path : IsPathFT (lSrc uW rW hrW) (lTgt uW rW hrW) none none W := by
    apply IsPathFT.flatten
    intro w hw
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
    have hcyc : IsPathFT (lSrc uW rW hrW) (lTgt uW rW hrW)
        (stemV uW rW k (uW k).length le_rfl) (stemV uW rW k (uW k).length le_rfl) (cycWalk k) := by
      dsimp only [cycWalk]
      cases sgn k
      · exact (hwalk_path k).reverse
      · exact hwalk_path k
    exact ((hstemFwd_path k).append hcyc).append (hstemFwd_path k).reverse
  have hW_chain : ∀ e : LEX uW rW, ∑ k : Fin n, coeff k * walkInc (lWalk uW rW k) e = walkInc W e := by
    intro e
    have hflat : ∀ ls : List (List (LEX uW rW × Bool)),
        walkInc ls.flatten e = (ls.map fun w => walkInc w e).sum := by
      intro ls; induction ls with | nil => simp [walkInc] | cons a t ih => simp [walkInc_append, ih]
    rw [hflat, List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp_def, loop, walkInc_append, walkInc_revWalk]
    have hcancel : walkInc (stemFwd k) e + walkInc (cycWalk k) e + -walkInc (stemFwd k) e =
        walkInc (cycWalk k) e := by omega
    rw [hcancel]
    dsimp only [cycWalk, coeff]
    cases sgn k <;> simp [walkInc_revWalk]
  let relSet : Set (FreeGroup ℕ) := Set.range (fun ψ : FY => (rel ψ).1)
  let pot : LVX uW rW → PresentedGroup relSet := fun v =>
    match v with
    | none => 1
    | some ⟨k, Sum.inl j⟩ => PresentedGroup.mk relSet (FreeGroup.mk ((uW k).take (j.1 + 1)))
    | some ⟨k, Sum.inr j⟩ =>
      PresentedGroup.mk relSet (FreeGroup.mk (uW k) * FreeGroup.mk ((rW k).take (j.1 + 1)))
  have hpot_stemV : ∀ (k : Fin n) (i : ℕ) (hi : i ≤ (uW k).length),
      pot (stemV uW rW k i hi) = PresentedGroup.mk relSet (FreeGroup.mk ((uW k).take i)) := by
    intro k i hi
    by_cases h0 : i = 0
    · subst h0; simp [stemV, pot]; rfl
    · simp only [stemV, dif_neg h0, pot]
      have hsub : i - 1 + 1 = i := by omega
      rw [hsub]
  have hpot_cycV : ∀ (k : Fin n) (j : ℕ) (hj : j < (rW k).length),
      pot (cycV uW rW k j hj) =
        PresentedGroup.mk relSet (FreeGroup.mk (uW k) * FreeGroup.mk ((rW k).take j)) := by
    intro k j hj
    by_cases h0 : j = 0
    · subst h0
      have hc0 : cycV uW rW k 0 hj = stemV uW rW k (uW k).length le_rfl := dif_pos rfl
      rw [hc0, hpot_stemV]
      have htake : (uW k).take (uW k).length = uW k := List.take_of_length_le le_rfl
      have hnil : FreeGroup.mk ((rW k).take 0) = 1 := rfl
      rw [htake, hnil, mul_one]
    · simp only [cycV, dif_neg h0, pot]
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub]
  have hmk_step : ∀ (w : List (ℕ × Bool)) (i : ℕ) (hi : i < w.length),
      PresentedGroup.mk relSet (FreeGroup.mk (w.take (i + 1))) =
        PresentedGroup.mk relSet (FreeGroup.mk (w.take i)) *
          (if (w[i]'hi).2 then PresentedGroup.of (w[i]'hi).1 else (PresentedGroup.of (w[i]'hi).1)⁻¹) := by
    intro w i hi
    have htake : w.take (i + 1) = w.take i ++ [w[i]'hi] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    rw [htake]
    have hmul : FreeGroup.mk (w.take i ++ [w[i]'hi]) = FreeGroup.mk (w.take i) * FreeGroup.mk [w[i]'hi] := rfl
    rw [hmul, map_mul]; congr 1
    rcases hwi : w[i]'hi with ⟨a, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [hinv, map_inv]; rfl
    · simp only [↓reduceIte]; rfl
  have hpot_edge : ∀ e : LEX uW rW, pot (lTgt uW rW hrW e) = pot (lSrc uW rW hrW e) * PresentedGroup.of (lFE uW rW e) := by
    rintro ⟨k, j | j⟩
    · have h1 := hmk_step (uW k) j.1 j.2
      dsimp only [lTgt, lSrc, lFE]
      rcases hb : ((uW k)[j.1]'j.2).2 with _ | _
      · simp only [Fin.getElem_fin, hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [hpot_stemV, hpot_stemV, h1, inv_mul_cancel_right]
      · simp only [Fin.getElem_fin, hb, ↓reduceIte] at h1 ⊢
        rw [hpot_stemV, hpot_stemV, h1]
    · have h1 := hmk_step (rW k) j.1 j.2
      have hmod : pot (cycV uW rW k ((j.1 + 1) % (rW k).length) (Nat.mod_lt _ (hrW k))) =
          PresentedGroup.mk relSet (FreeGroup.mk (uW k) * FreeGroup.mk ((rW k).take (j.1 + 1))) := by
        rw [hpot_cycV]
        by_cases hlast : j.1 + 1 < (rW k).length
        · rw [Nat.mod_eq_of_lt hlast]
        · have heq : j.1 + 1 = (rW k).length := by omega
          rw [heq, Nat.mod_self]
          have htake : (rW k).take (rW k).length = rW k := List.take_of_length_le le_rfl
          have hnil : FreeGroup.mk ((rW k).take 0) = 1 := rfl
          rw [htake, hnil, mul_one, map_mul]
          have hrel1 : PresentedGroup.mk relSet (FreeGroup.mk (rW k)) = 1 := by
            rw [PresentedGroup.mk_eq_one_iff]
            apply Subgroup.subset_normalClosure
            exact ⟨rS k, (word_eval (rS k)).symm⟩
          rw [hrel1, mul_one]
      dsimp only [lTgt, lSrc, lFE]
      rcases hb : ((rW k)[j.1]'j.2).2 with _ | _
      · simp only [Fin.getElem_fin, hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [hmod, hpot_cycV, map_mul, map_mul, h1, mul_assoc, inv_mul_cancel_right]
      · simp only [Fin.getElem_fin, hb, ↓reduceIte] at h1 ⊢
        rw [hmod, hpot_cycV, map_mul, map_mul, h1, mul_assoc]
  have hess : (∑ k : Fin n, coeff k •
      FreeAbelianGroup.of (pot (stepStart (lSrc uW rW hrW) (lTgt uW rW hrW)
        ((lWalk uW rW k)[0]'(lWalk_closed uW rW hrW k).1)), rS k)) ≠ 0 := by
    let eqG : PresentedGroup relSet ≃* PresentedGroup (S : Set (FreeGroup ℕ)) :=
      QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure hrange)
    let eqPair : (PresentedGroup relSet × FY) ≃
        (PresentedGroup (S : Set (FreeGroup ℕ)) × (S : Set (FreeGroup ℕ))) :=
      Equiv.prodCongr eqG.toEquiv (Equiv.refl _)
    intro h0
    apply hL_sum
    have hmap0 : FreeAbelianGroup.map eqPair
        (∑ k : Fin n, coeff k •
          FreeAbelianGroup.of (pot (stepStart (lSrc uW rW hrW) (lTgt uW rW hrW)
            ((lWalk uW rW k)[0]'(lWalk_closed uW rW hrW k).1)), rS k)) = 0 := by
      rw [h0, map_zero]
    rw [← hmap0]
    have hsum_eq : sumRelMod L =
        ∑ k : Fin n, (if sgn k then (1 : ℤ) else -1) •
          FreeAbelianGroup.of (PresentedGroup.mk (S : Set (FreeGroup ℕ)) (L[k]).1, ⟨(rS k).1, (rS k).2⟩) := by
      have hL : L = (List.finRange n).map (fun k => L[k]) := by
        apply List.ext_getElem (by simp [n]); intro i hi1 hi2; simp
      conv_lhs => rw [hL]
      simp only [sumRelMod, List.map_map, Function.comp_def, ← Fin.sum_univ_def, sgn, rS]
    rw [hsum_eq, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, FreeAbelianGroup.map_of_apply]; congr 1
    dsimp only [eqPair, Equiv.prodCongr_apply, Prod.map]
    congr 1
    refine Prod.ext ?_ rfl
    have h0step : (lWalk uW rW k)[0]'(lWalk_closed uW rW hrW k).1 =
        (⟨k, Sum.inr ⟨0, hrW k⟩⟩, ((rW k)[(⟨0, hrW k⟩ : Fin (rW k).length)]).2) := by simp [lWalk]
    rw [h0step, lStepStart_cyc, hpot_cycV]
    have hmk_u : FreeGroup.mk (uW k) * FreeGroup.mk ((rW k).take 0) = (L[k]).1 := by
      have hnil : FreeGroup.mk ((rW k).take 0) = 1 := rfl
      rw [hnil, mul_one]; exact FreeGroup.mk_toWord
    rw [hmk_u]
    rfl
  let P₀ : PreComplex amb FY word word_ne rel rel_inj word_eval :=
    { VX := LVX uW rW
      EX := LEX uW rW
      FX := Fin n
      src := lSrc uW rW hrW
      tgt := lTgt uW rW hrW
      fE := lFE uW rW
      fF := rS
      walk := lWalk uW rW
      walk_closed := lWalk_closed uW rW hrW
      walk_map := lWalk_map uW rW
      h1_zero := lH1_zero uW rW hrW
      coeff := coeff
      pot := pot
      pot_edge := hpot_edge
      essential := hess
      W := W
      W_chain := hW_chain
      W_walk := fun i hi => by
        rcases hW_path with ⟨hWnil, _⟩ | ⟨_, _, _, hwalkW⟩
        · simp [hWnil] at hi
        · exact hwalkW i hi }
  have hW_mk : FreeGroup.mk (P₀.W.map fun p => (P₀.fE p.1, p.2)) = 1 := by
    have hrev_mk : ∀ (w : List (LEX uW rW × Bool)),
        FreeGroup.mk ((revWalk w).map fun p => (lFE uW rW p.1, p.2)) =
          (FreeGroup.mk (w.map fun p => (lFE uW rW p.1, p.2)))⁻¹ := by
      intro w
      have h1 : (revWalk w).map (fun p => (lFE uW rW p.1, p.2)) =
          FreeGroup.invRev (w.map fun p => (lFE uW rW p.1, p.2)) := by
        simp [revWalk, FreeGroup.invRev, List.map_reverse, List.map_map, Function.comp_def]
      rw [h1, FreeGroup.inv_mk]
    have hstem_mk : ∀ k : Fin n,
        FreeGroup.mk ((stemFwd k).map fun p => (lFE uW rW p.1, p.2)) = (L[k]).1 := by
      intro k
      have heq : (stemFwd k).map (fun p => (lFE uW rW p.1, p.2)) = uW k := by
        apply List.ext_getElem (by simp [stemFwd])
        intro j hj1 hj2; simp [stemFwd, lFE]
      rw [heq]; exact FreeGroup.mk_toWord
    have hloop_mk : ∀ k : Fin n,
        FreeGroup.mk ((loop k).map fun p => (lFE uW rW p.1, p.2)) =
          (L[k]).1 * (if (L[k]).2.2 then (L[k]).2.1.1 else (L[k]).2.1.1⁻¹) * (L[k]).1⁻¹ := by
      intro k
      simp only [loop, List.map_append]
      change FreeGroup.mk ((stemFwd k).map fun p => (lFE uW rW p.1, p.2)) *
          FreeGroup.mk ((cycWalk k).map fun p => (lFE uW rW p.1, p.2)) *
          FreeGroup.mk ((revWalk (stemFwd k)).map fun p => (lFE uW rW p.1, p.2)) = _
      rw [hrev_mk, hstem_mk]; congr 2
      dsimp only [cycWalk, sgn]
      split_ifs
      · rw [lWalk_map]; exact word_eval (rS k)
      · rw [hrev_mk, lWalk_map]; exact congrArg Inv.inv (word_eval (rS k))
    have hflat_mk : ∀ ls : List (List (LEX uW rW × Bool)),
        FreeGroup.mk (ls.flatten.map fun p => (lFE uW rW p.1, p.2)) =
          (ls.map fun w => FreeGroup.mk (w.map fun p => (lFE uW rW p.1, p.2))).prod := by
      intro ls
      induction ls with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatten_cons, List.map_append, List.map_cons, List.prod_cons]
        change FreeGroup.mk (a.map fun p => (lFE uW rW p.1, p.2)) *
            FreeGroup.mk (t.flatten.map fun p => (lFE uW rW p.1, p.2)) = _
        rw [ih]
    change FreeGroup.mk (W.map fun p => (lFE uW rW p.1, p.2)) = 1
    rw [hflat_mk, List.map_map]
    have hprod_eq : ((List.finRange n).map ((fun w => FreeGroup.mk (w.map fun p => (lFE uW rW p.1, p.2))) ∘ loop)).prod =
        prodConjList L := by
      have hL : L = (List.finRange n).map (fun k => L[k]) := by
        apply List.ext_getElem (by simp [n]); intro i hi1 hi2; simp
      conv_rhs => rw [hL]
      simp only [prodConjList, List.map_map, Function.comp_def]
      congr 1
      exact List.map_congr_left fun k _ => hloop_mk k
    rw [hprod_eq, hL_prod]
  have hred : FreeGroup.Red (P₀.W.map fun p => (P₀.fE p.1, p.2)) [] := by
    have h1 : FreeGroup.reduce (P₀.W.map fun p => (P₀.fE p.1, p.2)) = [] :=
      FreeGroup.reduce.sound hW_mk
    rw [← h1]
    exact FreeGroup.reduce.red
  obtain ⟨P_fin, hP_fin⟩ := precomplex_fold_red hred P₀ rfl
  have hW_nil : P_fin.W = [] := List.map_eq_nil_iff.mp hP_fin
  exact ⟨{
    amb := amb
    FY := FY
    word := word
    word_ne := word_ne
    rel := rel
    rel_inj := rel_inj
    word_eval := word_eval
    VX := P_fin.VX
    EX := P_fin.EX
    FX := P_fin.FX
    src := P_fin.src
    tgt := P_fin.tgt
    fE := P_fin.fE
    fF := P_fin.fF
    walk := P_fin.walk
    walk_closed := P_fin.walk_closed
    walk_map := P_fin.walk_map
    h1_zero := P_fin.h1_zero
    coeff := P_fin.coeff
    coeff_cycle := fun e => by rw [P_fin.W_chain e, hW_nil, walkInc_nil]
    pot := P_fin.pot
    pot_edge := P_fin.pot_edge
    essential := P_fin.essential
  }⟩

/-! ### Section 4: Move 1 — Collapsing a Balanced Subcomplex (Lemma 4.1) -/

private lemma fag_map_injective' {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeAbelianGroup.map f) := by
  classical
  let g : FreeAbelianGroup β →+ FreeAbelianGroup α :=
    FreeAbelianGroup.lift fun b =>
      if h : ∃ a, f a = b then FreeAbelianGroup.of (Classical.choose h) else 0
  have hcomp : g.comp (FreeAbelianGroup.map f) = AddMonoidHom.id _ := by
    ext a
    have ha : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply, g,
      FreeAbelianGroup.lift_apply_of, dif_pos ha, AddMonoidHom.id_apply]
    congr 1
    exact hf (Classical.choose_spec ha)
  intro x y hxy
  have h1 := DFunLike.congr_fun hcomp x
  have h2 := DFunLike.congr_fun hcomp y
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h1 h2
  rw [← h1, ← h2, hxy]

private lemma abℕ_mk_support {w : List (ℕ × Bool)} {EA : Finset ℕ}
    (hw : wordLetters w ⊆ EA) {k : ℕ} (hk : k ∉ EA) :
    (FreeAbelianGroup.equivFinsupp ℕ (abℕ (FreeGroup.mk w)).toAdd) k = 0 := by
  induction w with
  | nil => simp [abℕ]
  | cons p tl ih =>
    have hcons : FreeGroup.mk (p :: tl) = FreeGroup.mk [p] * FreeGroup.mk tl := rfl
    rw [hcons, map_mul, toAdd_mul, map_add, Finsupp.coe_add, Pi.add_apply]
    have htl : wordLetters tl ⊆ EA := by
      intro a ha
      apply hw
      rw [mem_wordLetters] at ha ⊢
      obtain ⟨b, hb⟩ := ha
      exact ⟨b, List.mem_cons_of_mem _ hb⟩
    rw [ih htl, add_zero]
    have hp : p.1 ∈ EA := hw (mem_wordLetters.mpr ⟨p.2, List.mem_cons_self ..⟩)
    have hne : p.1 ≠ k := fun h => hk (h ▸ hp)
    rcases p with ⟨a, b⟩
    cases b
    · have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [hinv, map_inv, toAdd_inv, map_neg, Finsupp.coe_neg, Pi.neg_apply]
      simp [abℕ, hne]
    · have hof : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
      rw [hof]
      simp [abℕ, hne]

private lemma ab_lin_indep_card_and_span {amb : AmbientPres} {FY : Type} [Fintype FY] [DecidableEq FY]
    {word : FY → List (ℕ × Bool)} {rel : FY → amb.R} (rel_inj : Function.Injective rel)
    (word_eval : ∀ ψ, FreeGroup.mk (word ψ) = (rel ψ).1)
    (FA : Finset FY) :
    let EA : Finset ℕ := FA.biUnion fun ψ => wordLetters (word ψ)
    FA.card ≤ EA.card ∧
    (FA.card = EA.card →
      ∀ v : FreeAbelianGroup ℕ,
        (∀ k, k ∉ EA → (FreeAbelianGroup.equivFinsupp ℕ v) k = 0) →
        ∃ (D : ℕ) (q : FA → ℤ), 0 < D ∧
          (D : ℤ) • v = ∑ ψ : FA, q ψ • (abℕ (rel ψ.1).1).toAdd) := by
  classical
  intro EA
  let Lℚ : (FA → ℚ) →ₗ[ℚ] (EA → ℚ) :=
    { toFun := fun v e =>
        ∑ ψ : FA, v ψ * ((FreeAbelianGroup.equivFinsupp ℕ (abℕ (rel ψ.1).1).toAdd e.1 : ℤ) : ℚ)
      map_add' := fun u v => by ext e; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun k v => by ext e; simp [mul_assoc, Finset.mul_sum] }
  have hLℚ_inj : Function.Injective Lℚ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let D : ℕ := ∏ ψ : FA, (v ψ).den
    have hD_pos : 0 < D := Finset.prod_pos fun ψ _ => (v ψ).pos
    let vℤ : FA → ℤ := fun ψ => (v ψ).num * ((D / (v ψ).den : ℕ) : ℤ)
    have hvℤ : ∀ ψ : FA, (vℤ ψ : ℚ) = (D : ℚ) * v ψ := by
      intro ψ
      have hdvd : (v ψ).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ ψ)
      have hmul : ((D / (v ψ).den : ℕ) : ℚ) * ((v ψ).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((v ψ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v ψ).den_nz
      calc (vℤ ψ : ℚ) = ((v ψ).num : ℚ) * ((D / (v ψ).den : ℕ) : ℚ) := by
            simp only [vℤ, Int.cast_mul, Int.cast_natCast]
        _ = ((v ψ).num : ℚ) / ((v ψ).den : ℚ) * (((D / (v ψ).den : ℕ) : ℚ) * ((v ψ).den : ℚ)) := by
            field_simp [hden_ne]
        _ = v ψ * (D : ℚ) := by rw [hmul, Rat.num_div_den]
        _ = (D : ℚ) * v ψ := mul_comm _ _
    let elem : FreeAbelianGroup amb.R := ∑ ψ : FA, vℤ ψ • FreeAbelianGroup.of (rel ψ.1)
    have helem_zero : abMap amb.R elem = 0 := by
      apply (FreeAbelianGroup.equivFinsupp ℕ).injective
      rw [map_zero]; ext k
      simp only [elem, map_sum, map_zsmul, abMap, FreeAbelianGroup.lift_apply_of,
        Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hk : k ∈ EA
      · have hq : ((∑ ψ : FA, vℤ ψ * (FreeAbelianGroup.equivFinsupp ℕ (abℕ (rel ψ.1).1).toAdd) k : ℤ) : ℚ) = 0 := by
          push_cast
          have hsum_eq : ∑ ψ : FA, (vℤ ψ : ℚ) * ((FreeAbelianGroup.equivFinsupp ℕ (abℕ (rel ψ.1).1).toAdd k : ℤ) : ℚ) =
              (D : ℚ) * Lℚ v ⟨k, hk⟩ := by
            simp only [Lℚ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ψ _ => by rw [hvℤ ψ, mul_assoc]
          rw [hsum_eq, hv, Pi.zero_apply, mul_zero]
        exact Int.cast_eq_zero.mp hq
      · refine Finset.sum_eq_zero fun ψ _ => ?_
        have hsub : wordLetters (word ψ.1) ⊆ EA :=
          Finset.subset_biUnion_of_mem (fun ψ => wordLetters (word ψ)) ψ.2
        have h0 : (FreeAbelianGroup.equivFinsupp ℕ (abℕ (rel ψ.1).1).toAdd) k = 0 := by
          rw [← word_eval ψ.1]; exact abℕ_mk_support hsub hk
        rw [h0, mul_zero]
    have helem_0 : elem = 0 := amb.hR_ab (helem_zero.trans (map_zero _).symm)
    funext ψ
    have hcoef := congrArg (fun z => (FreeAbelianGroup.equivFinsupp amb.R z) (rel ψ.1)) helem_0
    simp only [elem, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, map_zsmul,
      FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hcoef
    have hterm : ∀ ψ' : FA,
        vℤ ψ' * (if rel ψ'.1 = rel ψ.1 then (1 : ℤ) else 0) = if ψ' = ψ then vℤ ψ else 0 := by
      intro ψ'
      by_cases h : ψ' = ψ
      · subst h; simp
      · rw [if_neg h, if_neg (fun hr => h (Subtype.ext (rel_inj hr))), mul_zero]
    rw [Finset.sum_congr rfl (fun ψ' _ => hterm ψ'), Finset.sum_ite_eq'] at hcoef
    simp only [Finset.mem_univ, ↓reduceIte] at hcoef
    have hq : (D : ℚ) * v ψ = 0 := by rw [← hvℤ ψ, hcoef, Int.cast_zero]
    exact (mul_eq_zero.mp hq).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  refine ⟨?_, ?_⟩
  · have hle := LinearMap.finrank_le_finrank_of_injective hLℚ_inj
    simpa using hle
  · intro hcard v hv_supp
    have hdim : Module.finrank ℚ (FA → ℚ) = Module.finrank ℚ (EA → ℚ) := by simp [hcard]
    have hLℚ_surj : Function.Surjective Lℚ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLℚ_inj
    obtain ⟨w, hw⟩ := hLℚ_surj fun e => ((FreeAbelianGroup.equivFinsupp ℕ v e.1 : ℤ) : ℚ)
    let D : ℕ := ∏ ψ : FA, (w ψ).den
    have hD_pos : 0 < D := Finset.prod_pos fun ψ _ => (w ψ).pos
    let q : FA → ℤ := fun ψ => (w ψ).num * ((D / (w ψ).den : ℕ) : ℤ)
    have hq : ∀ ψ : FA, (q ψ : ℚ) = (D : ℚ) * w ψ := by
      intro ψ
      have hdvd : (w ψ).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ ψ)
      have hmul : ((D / (w ψ).den : ℕ) : ℚ) * ((w ψ).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((w ψ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w ψ).den_nz
      calc (q ψ : ℚ) = ((w ψ).num : ℚ) * ((D / (w ψ).den : ℕ) : ℚ) := by
            simp only [q, Int.cast_mul, Int.cast_natCast]
        _ = ((w ψ).num : ℚ) / ((w ψ).den : ℚ) * (((D / (w ψ).den : ℕ) : ℚ) * ((w ψ).den : ℚ)) := by
            field_simp [hden_ne]
        _ = w ψ * (D : ℚ) := by rw [hmul, Rat.num_div_den]
        _ = (D : ℚ) * w ψ := mul_comm _ _
    refine ⟨D, q, hD_pos, ?_⟩
    apply (FreeAbelianGroup.equivFinsupp ℕ).injective
    ext k
    simp only [map_zsmul, map_sum, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    by_cases hk : k ∈ EA
    · apply Int.cast_injective (α := ℚ)
      push_cast
      have hsum_eq : ∑ ψ : FA, (q ψ : ℚ) * ((FreeAbelianGroup.equivFinsupp ℕ (abℕ (rel ψ.1).1).toAdd k : ℤ) : ℚ) =
          (D : ℚ) * Lℚ w ⟨k, hk⟩ := by
        simp only [Lℚ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ => by rw [hq ψ, mul_assoc]
      rw [hsum_eq, hw]
    · rw [hv_supp k hk, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ψ _ => ?_
      have hsub : wordLetters (word ψ.1) ⊆ EA :=
        Finset.subset_biUnion_of_mem (fun ψ => wordLetters (word ψ)) ψ.2
      have h0 : (FreeAbelianGroup.equivFinsupp ℕ (abℕ (rel ψ.1).1).toAdd) k = 0 := by
        rw [← word_eval ψ.1]; exact abℕ_mk_support hsub hk
      rw [h0, mul_zero]

open scoped Classical in
private lemma graph_component_bdry {VX EX : Type} [Fintype VX] [DecidableEq VX]
    [Fintype EX] [DecidableEq EX] (src tgt : EX → VX) (Esub : EX → Prop) [DecidablePred Esub]
    (b : VX → ℚ) :
    let sv : Setoid VX :=
      { r := Relation.EqvGen fun u v => ∃ e : EX, Esub e ∧ src e = u ∧ tgt e = v
        iseqv := Relation.EqvGen.is_equivalence _ }
    (∀ v' : Quotient sv, (∑ v : VX, if Quotient.mk sv v = v' then b v else 0) = 0) →
    ∃ z : EX → ℚ, (∀ e, ¬ Esub e → z e = 0) ∧
      ∀ v : VX, ∑ e : EX, z e * ((if tgt e = v then (1 : ℚ) else 0) - (if src e = v then 1 else 0)) = b v := by
  intro sv hb
  let B : ({e : EX // Esub e} → ℚ) →ₗ[ℚ] (VX → ℚ) :=
    { toFun := fun z v => ∑ e : {e : EX // Esub e},
        z e * ((if tgt e.1 = v then (1 : ℚ) else 0) - (if src e.1 = v then 1 else 0))
      map_add' := fun z₁ z₂ => by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c z => by ext v; simp [mul_assoc, Finset.mul_sum] }
  let M : Submodule ℚ (VX → ℚ) := LinearMap.range B
  have hdiff_mem : ∀ u v : VX, sv.r u v →
      Pi.single (M := fun _ => ℚ) v (1 : ℚ) - Pi.single (M := fun _ => ℚ) u (1 : ℚ) ∈ M := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨e, he, rfl, rfl⟩ := h
      refine ⟨Pi.single (M := fun _ => ℚ) ⟨e, he⟩ (1 : ℚ), ?_⟩
      ext w
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
      rw [Finset.sum_eq_single ⟨e, he⟩]
      · simp [Pi.single_apply, eq_comm]
      · intro e' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    | refl u => simp
    | symm u v _ ih =>
      have hneg : Pi.single (M := fun _ => ℚ) u (1 : ℚ) - Pi.single (M := fun _ => ℚ) v (1 : ℚ) =
          -(Pi.single (M := fun _ => ℚ) v (1 : ℚ) - Pi.single (M := fun _ => ℚ) u (1 : ℚ)) := by abel
      rw [hneg]; exact M.neg_mem ih
    | trans u v w _ _ ih1 ih2 =>
      have hadd : Pi.single (M := fun _ => ℚ) w (1 : ℚ) - Pi.single (M := fun _ => ℚ) u (1 : ℚ) =
          (Pi.single (M := fun _ => ℚ) w (1 : ℚ) - Pi.single (M := fun _ => ℚ) v (1 : ℚ)) +
          (Pi.single (M := fun _ => ℚ) v (1 : ℚ) - Pi.single (M := fun _ => ℚ) u (1 : ℚ)) := by abel
      rw [hadd]; exact M.add_mem ih2 ih1
  let rep : Quotient sv → VX := fun q => Quotient.out q
  have hrep_rel : ∀ v : VX, sv.r (rep (Quotient.mk sv v)) v := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk sv v))
  have hb_eq : b = ∑ v : VX, b v •
      (Pi.single (M := fun _ => ℚ) v (1 : ℚ) - Pi.single (M := fun _ => ℚ) (rep (Quotient.mk sv v)) (1 : ℚ)) := by
    ext u
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ u b, if_pos (Finset.mem_univ u)]
    have h2 : ∑ v : VX, (if u = rep (Quotient.mk sv v) then b v else 0) = 0 := by
      by_cases hu : u = rep (Quotient.mk sv u)
      · have hfilt : ∀ v : VX, (u = rep (Quotient.mk sv v)) ↔ Quotient.mk sv v = Quotient.mk sv u := by
          intro v; constructor
          · intro h
            have hq : Quotient.mk sv (rep (Quotient.mk sv v)) = Quotient.mk sv v := Quotient.out_eq _
            rw [← hq, ← h]
          · intro h; rw [h, ← hu]
        simp_rw [hfilt]
        exact hb (Quotient.mk sv u)
      · refine Finset.sum_eq_zero fun v _ => ?_
        rw [if_neg]
        intro h
        apply hu
        have hq : Quotient.mk sv u = Quotient.mk sv v := by rw [h, Quotient.out_eq]
        rw [hq, ← h]
    rw [h2, sub_zero]
  have hb_mem : b ∈ M := by
    rw [hb_eq]
    exact M.sum_mem fun v _ => M.smul_mem (b v) (hdiff_mem _ _ (hrep_rel v))
  obtain ⟨zsub, hzsub⟩ := hb_mem
  refine ⟨fun e => if he : Esub e then zsub ⟨e, he⟩ else 0, fun e hne => dif_neg hne, fun v => ?_⟩
  have hv := congrFun hzsub v
  rw [← hv]
  dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter Esub) (Finset.subset_univ _)]
  · rw [← Finset.sum_coe_sort (Finset.univ.filter Esub)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by simp) _ _ fun e => ?_
    have he : Esub e.1 := (Finset.mem_filter.mp e.2).2
    simp only [dif_pos he, Equiv.subtypeEquivRight_apply]
    rfl
  · intro e _ hnot
    have hne : ¬ Esub e := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [dif_neg hne]

private def filterWalk {EX : Type} (Ekeep : EX → Bool) :
    List (EX × Bool) → List ({e : EX // Ekeep e = true} × Bool)
  | [] => []
  | a :: t =>
    if h : Ekeep a.1 = true then (⟨a.1, h⟩, a.2) :: filterWalk Ekeep t
    else filterWalk Ekeep t

private lemma filterWalk_length {EX : Type} (Ekeep : EX → Bool) (l : List (EX × Bool)) :
    (filterWalk Ekeep l).length = (l.filter fun p => Ekeep p.1).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [filterWalk, List.filter_cons]
    by_cases ha : Ekeep a.1 = true
    · simp [ha, ih]
    · simp [ha, ih]

private lemma filterWalk_map {EX : Type} (Ekeep : EX → Bool) (f : EX → ℕ) (P : ℕ → Bool)
    (hP : ∀ e, P (f e) = Ekeep e) (l : List (EX × Bool)) :
    (filterWalk Ekeep l).map (fun p => (f p.1.1, p.2)) =
    (l.map fun p => (f p.1, p.2)).filter fun p => P p.1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [filterWalk, List.map_cons, List.filter_cons, hP]
    by_cases ha : Ekeep a.1 = true
    · simp only [ha, ↓reduceIte]
      exact congrArg ((f a.1, a.2) :: ·) ih
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ih

private lemma filterWalk_inc {EX : Type} [DecidableEq EX] (Ekeep : EX → Bool)
    (l : List (EX × Bool)) (e : {e : EX // Ekeep e = true}) :
    walkInc (filterWalk Ekeep l) e = walkInc l e.1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [filterWalk, walkInc_cons]
    by_cases ha : Ekeep a.1 = true
    · simp only [dif_pos ha, walkInc_cons, ih]
      congr 1
      by_cases he : a.1 = e.1
      · have : (⟨a.1, ha⟩ : {e : EX // Ekeep e = true}) = e := Subtype.ext he
        simp [he]
      · have : (⟨a.1, ha⟩ : {e : EX // Ekeep e = true}) ≠ e := fun h => he (congrArg Subtype.val h)
        simp [he, this]
    · simp only [dif_neg ha, ih]
      have hne : a.1 ≠ e.1 := fun h => ha (h ▸ e.2)
      simp [hne]

private lemma filter_closedWalk {VX EX : Type} (src tgt : EX → VX)
    (Ekeep : EX → Bool)
    (sv : Setoid VX)
    (hdel : ∀ e : EX, Ekeep e = false → sv.r (src e) (tgt e))
    (w : List (EX × Bool)) (hw : IsClosedWalk src tgt w)
    (hnonempty : 0 < (w.filter fun p => Ekeep p.1).length) :
    let qV : VX → Quotient sv := Quotient.mk sv
    let src' : {e : EX // Ekeep e = true} → Quotient sv := fun e => qV (src e.1)
    let tgt' : {e : EX // Ekeep e = true} → Quotient sv := fun e => qV (tgt e.1)
    let w' : List ({e : EX // Ekeep e = true} × Bool) := filterWalk Ekeep w
    IsClosedWalk src' tgt' w' ∧
    qV (stepStart src tgt (w[0]'hw.1)) = stepStart src' tgt' (w'[0]'(by
      rw [filterWalk_length]; exact hnonempty)) := by
  intro qV src' tgt' w'
  have hdel_step : ∀ p : EX × Bool, Ekeep p.1 = false →
      sv.r (stepStart src tgt p) (stepEnd src tgt p) := by
    rintro ⟨e, b⟩ h
    cases b
    · exact sv.symm (hdel e h)
    · exact hdel e h
  have hstepStart' : ∀ (e : {e : EX // Ekeep e = true}) (b : Bool),
      stepStart src' tgt' (e, b) = qV (stepStart src tgt (e.1, b)) := by
    intro e b; cases b <;> rfl
  have hstepEnd' : ∀ (e : {e : EX // Ekeep e = true}) (b : Bool),
      stepEnd src' tgt' (e, b) = qV (stepEnd src tgt (e.1, b)) := by
    intro e b; cases b <;> rfl
  have haux : ∀ (l : List (EX × Bool)),
      (∀ i : ℕ, (hi : i + 1 < l.length) → stepEnd src tgt (l[i]'(by omega)) = stepStart src tgt (l[i + 1]'hi)) →
      (∀ i : ℕ, (hi : i + 1 < (filterWalk Ekeep l).length) →
        stepEnd src' tgt' ((filterWalk Ekeep l)[i]'(by omega)) = stepStart src' tgt' ((filterWalk Ekeep l)[i + 1]'hi)) ∧
      (∀ (hpos : 0 < l.length),
        (filterWalk Ekeep l = [] → sv.r (stepStart src tgt (l[0]'hpos)) (stepEnd src tgt (l[l.length - 1]'(by omega)))) ∧
        (∀ (hpos' : 0 < (filterWalk Ekeep l).length),
          qV (stepStart src tgt (l[0]'hpos)) = stepStart src' tgt' ((filterWalk Ekeep l)[0]'hpos') ∧
          qV (stepEnd src tgt (l[l.length - 1]'(by omega))) = stepEnd src' tgt' ((filterWalk Ekeep l)[(filterWalk Ekeep l).length - 1]'(by omega)))) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨fun i hi => by simp [filterWalk] at hi, fun hpos => by simp at hpos⟩
    | cons a t ih =>
      intro hwalk
      have hwalk_t : ∀ i : ℕ, (hi : i + 1 < t.length) →
          stepEnd src tgt (t[i]'(by omega)) = stepStart src tgt (t[i + 1]'hi) := fun i hi =>
        hwalk (i + 1) (by simpa using Nat.succ_lt_succ hi)
      obtain ⟨ih_walk, ih_ends⟩ := ih hwalk_t
      by_cases ha : Ekeep a.1 = true
      · simp only [filterWalk, dif_pos ha]
        refine ⟨?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            have ht'_pos : 0 < (filterWalk Ekeep t).length := by simp at hi; omega
            have ht_pos : 0 < t.length := by
              by_contra h0; have htnil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst htnil; simp [filterWalk] at ht'_pos
            have hstep0 : stepEnd src tgt a = stepStart src tgt (t[0]'ht_pos) :=
              hwalk 0 (by simp; omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hstepEnd']
            rw [hstep0, ((ih_ends ht_pos).2 ht'_pos).1]
          | succ i =>
            exact ih_walk i (by simpa using Nat.lt_of_succ_lt_succ hi)
        · intro _
          refine ⟨fun hnil => by simp at hnil, fun _ => ?_⟩
          refine ⟨by simp [hstepStart'], ?_⟩
          by_cases ht : t = []
          · subst ht; simp [filterWalk, hstepEnd']
          · have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht
            by_cases ht' : filterWalk Ekeep t = []
            · have hrel := (ih_ends ht_pos).1 ht'
              have hstep0 : stepEnd src tgt a = stepStart src tgt (t[0]'ht_pos) :=
                hwalk 0 (by simp; omega)
              have hlast : (a :: t)[(a :: t).length - 1]'(by simp) = t[t.length - 1]'(by omega) := by
                have : (a :: t).length - 1 = (t.length - 1) + 1 := by simp; omega
                simp only [this, List.getElem_cons_succ]
              rw [hlast]
              simp only [ht', List.length_cons, List.length_nil, Nat.add_sub_cancel,
                List.getElem_cons_zero, hstepEnd']
              exact Quotient.sound (sv.symm (hstep0 ▸ hrel))
            · have ht'_pos : 0 < (filterWalk Ekeep t).length := List.length_pos_of_ne_nil ht'
              have hlast1 : (a :: t)[(a :: t).length - 1]'(by simp) = t[t.length - 1]'(by omega) := by
                have : (a :: t).length - 1 = (t.length - 1) + 1 := by simp; omega
                simp only [this, List.getElem_cons_succ]
              have hlast2 : ((⟨a.1, ha⟩, a.2) :: filterWalk Ekeep t)[((⟨a.1, ha⟩, a.2) :: filterWalk Ekeep t).length - 1]'(by simp) =
                  (filterWalk Ekeep t)[(filterWalk Ekeep t).length - 1]'(by omega) := by
                have : ((⟨a.1, ha⟩, a.2) :: filterWalk Ekeep t).length - 1 = ((filterWalk Ekeep t).length - 1) + 1 := by simp; omega
                simp only [this, List.getElem_cons_succ]
              rw [hlast1, hlast2]
              exact ((ih_ends ht_pos).2 ht'_pos).2
      · have ha_f : Ekeep a.1 = false := Bool.eq_false_iff.mpr ha
        simp only [filterWalk, dif_neg ha]
        refine ⟨ih_walk, fun _ => ?_⟩
        refine ⟨fun ht' => ?_, fun ht'_pos => ?_⟩
        · by_cases ht : t = []
          · subst ht; simpa using hdel_step a ha_f
          · have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht
            have hstep0 : stepEnd src tgt a = stepStart src tgt (t[0]'ht_pos) :=
              hwalk 0 (by simp; omega)
            have hlast : (a :: t)[(a :: t).length - 1]'(by simp) = t[t.length - 1]'(by omega) := by
              have : (a :: t).length - 1 = (t.length - 1) + 1 := by simp; omega
              simp only [this, List.getElem_cons_succ]
            rw [hlast]
            exact sv.trans (hdel_step a ha_f) (hstep0.symm ▸ (ih_ends ht_pos).1 ht')
        · have ht_pos : 0 < t.length := by
            by_contra h0; have htnil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst htnil; simp [filterWalk] at ht'_pos
          have hstep0 : stepEnd src tgt a = stepStart src tgt (t[0]'ht_pos) :=
            hwalk 0 (by simp; omega)
          have hlast : (a :: t)[(a :: t).length - 1]'(by simp) = t[t.length - 1]'(by omega) := by
            have : (a :: t).length - 1 = (t.length - 1) + 1 := by simp; omega
            simp only [this, List.getElem_cons_succ]
          refine ⟨?_, ?_⟩
          · simp only [List.getElem_cons_zero]
            have hq : qV (stepStart src tgt a) = qV (stepEnd src tgt a) :=
              Quotient.sound (hdel_step a ha_f)
            rw [hq, hstep0, ((ih_ends ht_pos).2 ht'_pos).1]
          · rw [hlast]; exact ((ih_ends ht_pos).2 ht'_pos).2
  have hwalk_w : ∀ i : ℕ, (hi : i + 1 < w.length) →
      stepEnd src tgt (w[i]'(by omega)) = stepStart src tgt (w[i + 1]'hi) := by
    intro i hi
    have hcl := hw.2 ⟨i, by omega⟩
    have hmod : (i + 1) % w.length = i + 1 := Nat.mod_eq_of_lt hi
    simpa [hmod] using hcl
  obtain ⟨hw'_walk, hw'_ends⟩ := haux w hwalk_w
  have hw'_pos : 0 < w'.length := by rw [filterWalk_length]; exact hnonempty
  have ⟨h0_eq, hlast_eq⟩ := (hw'_ends hw.1).2 hw'_pos
  refine ⟨⟨hw'_pos, fun i => ?_⟩, h0_eq⟩
  by_cases hlast : i.1 + 1 < w'.length
  · have hmod : (i.1 + 1) % w'.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
    simp only [Fin.getElem_fin, hmod]
    exact hw'_walk i.1 hlast
  · have hi_eq : i.1 = w'.length - 1 := by omega
    have hmod : (w'.length - 1 + 1) % w'.length = 0 := by
      have : w'.length - 1 + 1 = w'.length := by omega
      rw [this, Nat.mod_self]
    simp only [Fin.getElem_fin, hi_eq, hmod]
    have hcl := hw.2 ⟨w.length - 1, by have := hw.1; omega⟩
    have hmod_w : (w.length - 1 + 1) % w.length = 0 := by
      have : w.length - 1 + 1 = w.length := by have := hw.1; omega
      rw [this, Nat.mod_self]
    have hcl_q : qV (stepEnd src tgt (w[w.length - 1]'(by have := hw.1; omega))) =
        qV (stepStart src tgt (w[0]'hw.1)) :=
      congrArg qV (by simpa [hmod_w] using hcl)
    rw [← hlast_eq, ← h0_eq]
    exact hcl_q

private lemma collapse_ambient (C : Counterexample) (FA : Finset C.FY)
    (hcard : FA.card = (FA.biUnion fun ψ => wordLetters (C.word ψ)).card) :
    let EA : Finset ℕ := FA.biUnion fun ψ => wordLetters (C.word ψ)
    let πA : FreeGroup ℕ →* FreeGroup ℕ :=
      FreeGroup.lift fun n => if n ∈ EA then 1 else FreeGroup.of n
    let Fset : Finset (FreeGroup ℕ) := FA.image fun ψ => (C.rel ψ).1
    ∃ amb' : AmbientPres,
      amb'.R = (πA '' (C.amb.R \ (Fset : Set (FreeGroup ℕ)))) ∪ {w | ∃ a ∈ EA, w = FreeGroup.of a} ∧
      (∀ w : List (ℕ × Bool), πA (FreeGroup.mk w) = FreeGroup.mk (w.filter fun p => decide (p.1 ∉ EA))) ∧
      (∀ x ∈ Fset, πA x = 1) ∧
      (∀ r₁ r₂ : FreeGroup ℕ,
        r₁ ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)) →
        r₂ ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)) →
        πA r₁ = πA r₂ → r₁ = r₂) := by
  classical
  intro EA πA Fset
  obtain ⟨_, hspan⟩ := ab_lin_indep_card_and_span C.rel_inj C.word_eval FA
  have hπA_mk : ∀ w : List (ℕ × Bool),
      πA (FreeGroup.mk w) = FreeGroup.mk (w.filter fun p => decide (p.1 ∉ EA)) := by
    intro w
    induction w with
    | nil => rfl
    | cons p tl ih =>
      have hcons : FreeGroup.mk (p :: tl) = FreeGroup.mk [p] * FreeGroup.mk tl := rfl
      rw [hcons, map_mul, ih, List.filter_cons]
      rcases p with ⟨a, b⟩
      by_cases ha : a ∈ EA
      · simp only [ha, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : πA (FreeGroup.mk [(a, b)]) = 1 := by
          cases b
          · have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
              simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
            rw [hinv, map_inv]; simp [πA, ha]
          · change πA (FreeGroup.of a) = 1; simp [πA, ha]
        rw [h1, one_mul]
      · simp only [ha, not_false_eq_true, decide_true, ↓reduceIte]
        have hcons' : FreeGroup.mk ((a, b) :: tl.filter fun p => decide (p.1 ∉ EA)) =
            FreeGroup.mk [(a, b)] * FreeGroup.mk (tl.filter fun p => decide (p.1 ∉ EA)) := rfl
        rw [hcons']; congr 1
        cases b
        · have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
            simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
          rw [hinv, map_inv]; simp [πA, ha]
        · change πA (FreeGroup.of a) = FreeGroup.of a; simp [πA, ha]
  have hπA_F : ∀ x ∈ Fset, πA x = 1 := by
    intro x hx
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hx
    rw [← C.word_eval ψ, hπA_mk]
    have hfilt : (C.word ψ).filter (fun p => decide (p.1 ∉ EA)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hmem : p.1 ∈ EA :=
        Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ (mem_wordLetters.mpr ⟨p.2, hp⟩)
      simp [hmem]
    rw [hfilt]; rfl
  let R' : Set (FreeGroup ℕ) :=
    (πA '' (C.amb.R \ (Fset : Set (FreeGroup ℕ)))) ∪ {w | ∃ a ∈ EA, w = FreeGroup.of a}
  have hR'_top : Subgroup.normalClosure R' = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hgen : ∀ n : ℕ, FreeGroup.of n ∈ Subgroup.normalClosure R' := by
      intro n
      by_cases hn : n ∈ EA
      · exact Subgroup.subset_normalClosure (Or.inr ⟨n, hn, rfl⟩)
      · have hle : Subgroup.normalClosure C.amb.R ≤ (Subgroup.normalClosure R').comap πA := by
          apply Subgroup.normalClosure_le_normal
          intro r hr
          by_cases hrF : r ∈ Fset
          · change πA r ∈ Subgroup.normalClosure R'
            rw [hπA_F r hrF]; exact Subgroup.one_mem _
          · exact Subgroup.subset_normalClosure (Or.inl ⟨r, ⟨hr, hrF⟩, rfl⟩)
        have hmem : FreeGroup.of n ∈ Subgroup.normalClosure C.amb.R := by rw [C.amb.hR_top]; trivial
        simpa [πA, hn] using hle hmem
    clear ‹w ∈ ⊤›
    induction w using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of n => exact hgen n
    | inv_of n => exact Subgroup.inv_mem _ (hgen n)
    | mul a b ha hb => exact Subgroup.mul_mem _ ha hb
  have hab_πA : ∀ w : FreeGroup ℕ, ∀ k : ℕ,
      (FreeAbelianGroup.equivFinsupp ℕ (abℕ (πA w)).toAdd) k =
      if k ∈ EA then 0 else (FreeAbelianGroup.equivFinsupp ℕ (abℕ w).toAdd) k := by
    have hof_k : ∀ n k : ℕ, (FreeAbelianGroup.equivFinsupp ℕ (abℕ (FreeGroup.of n)).toAdd) k =
        if n = k then 1 else 0 := fun n k => by
      simp [abℕ, Finsupp.single_apply]
    intro w k
    induction w using FreeGroup.induction_on with
    | C1 => simp [abℕ]
    | of n =>
      have hπ : πA (FreeGroup.of n) = if n ∈ EA then 1 else FreeGroup.of n := by simp [πA]
      rw [hπ, hof_k]
      by_cases hn : n ∈ EA
      · rw [if_pos hn]; simp only [map_one, toAdd_one, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hk : k ∈ EA
        · simp [hk]
        · have hne : n ≠ k := fun h => hk (h ▸ hn)
          simp [hk, hne]
      · rw [if_neg hn, hof_k]
        by_cases hk : k ∈ EA
        · have hne : n ≠ k := fun h => hn (h.symm ▸ hk)
          simp [hk, hne]
        · simp [hk]
    | inv_of n =>
      have hπ : πA (FreeGroup.of n)⁻¹ = (if n ∈ EA then 1 else FreeGroup.of n)⁻¹ := by
        rw [map_inv, FreeGroup.lift_apply_of]
      rw [hπ]
      simp only [map_inv, toAdd_inv, map_neg, Finsupp.coe_neg, Pi.neg_apply, hof_k]
      by_cases hn : n ∈ EA
      · rw [if_pos hn]; simp only [map_one, toAdd_one, map_zero, Finsupp.coe_zero, Pi.zero_apply, neg_zero]
        by_cases hk : k ∈ EA
        · simp [hk]
        · have hne : n ≠ k := fun h => hk (h ▸ hn)
          simp [hk, hne]
      · rw [if_neg hn, hof_k]
        by_cases hk : k ∈ EA
        · have hne : n ≠ k := fun h => hn (h.symm ▸ hk)
          simp [hk, hne]
        · simp [hk]
    | mul a b ha hb =>
      simp only [map_mul, toAdd_mul, map_add, Finsupp.coe_add, Pi.add_apply, ha, hb]
      split_ifs <;> simp
  have hπA_inj_out : ∀ r₁ r₂ : FreeGroup ℕ,
      r₁ ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)) →
      r₂ ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)) →
      πA r₁ = πA r₂ → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ heq
    let v : FreeAbelianGroup ℕ := (abℕ r₁).toAdd - (abℕ r₂).toAdd
    have hv_supp : ∀ k, k ∉ EA → (FreeAbelianGroup.equivFinsupp ℕ v) k = 0 := by
      intro k hk
      simp only [v, map_sub, Finsupp.coe_sub, Pi.sub_apply]
      have h1 := hab_πA r₁ k; have h2 := hab_πA r₂ k
      rw [if_neg hk] at h1 h2
      rw [← h1, ← h2, heq, sub_self]
    obtain ⟨D, q, hD_pos, hDq⟩ := hspan hcard v hv_supp
    let elem : FreeAbelianGroup C.amb.R :=
      (D : ℤ) • FreeAbelianGroup.of ⟨r₁, hr₁.1⟩ - (D : ℤ) • FreeAbelianGroup.of ⟨r₂, hr₂.1⟩ -
      ∑ ψ : FA, q ψ • FreeAbelianGroup.of (C.rel ψ.1)
    have helem0 : abMap C.amb.R elem = 0 := by
      simp only [elem, map_sub, map_zsmul, map_sum, abMap, FreeAbelianGroup.lift_apply_of]
      rw [← smul_sub, ← hDq]; simp [v]
    have h0 := C.amb.hR_ab (helem0.trans (map_zero _).symm)
    by_contra hne
    have hcoef := congrArg (fun z => (FreeAbelianGroup.equivFinsupp C.amb.R z) ⟨r₁, hr₁.1⟩) h0
    simp only [elem, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sub, map_zsmul, map_sum,
      FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, Finsupp.coe_sub,
      Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Finsupp.single_apply] at hcoef
    have hne12 : (⟨r₂, hr₂.1⟩ : C.amb.R) ≠ ⟨r₁, hr₁.1⟩ := fun h => hne (congrArg Subtype.val h).symm
    have hsum0 : ∑ ψ : FA, q ψ * (if C.rel ψ.1 = ⟨r₁, hr₁.1⟩ then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun ψ _ => ?_
      rw [if_neg]
      · simp
      · intro h; apply hr₁.2
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ψ.1, ψ.2, congrArg Subtype.val h⟩)
    simp only [↓reduceIte, if_neg hne12, hsum0] at hcoef
    omega
  have hR'_ab : Function.Injective (abMap R') := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    let df := FreeAbelianGroup.equivFinsupp R' d
    have hd_eq : d = ∑ x ∈ df.support, df x • FreeAbelianGroup.of x := by
      apply (FreeAbelianGroup.equivFinsupp R').injective
      change df = (FreeAbelianGroup.equivFinsupp R') (∑ x ∈ df.support, df x • FreeAbelianGroup.of x)
      rw [map_sum]; conv_lhs => rw [← Finsupp.sum_single df]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_zsmul, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of]
      simp [Finsupp.smul_single]
    let S1 : Finset R' := df.support.filter fun x => ∃ r ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)), πA r = x.1
    have hpre : ∀ x ∈ S1, ∃ r ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)), πA r = x.1 := fun x hx =>
      (Finset.mem_filter.mp hx).2
    let liftR : ∀ x ∈ S1, FreeGroup ℕ := fun x hx => Classical.choose (hpre x hx)
    have hliftR_mem : ∀ x (hx : x ∈ S1), liftR x hx ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)) :=
      fun x hx => (Classical.choose_spec (hpre x hx)).1
    have hliftR_eq : ∀ x (hx : x ∈ S1), πA (liftR x hx) = x.1 :=
      fun x hx => (Classical.choose_spec (hpre x hx)).2
    let v : FreeAbelianGroup ℕ := ∑ x ∈ S1.attach, df x.1 • (abℕ (liftR x.1 x.2)).toAdd
    have hv_supp : ∀ k, k ∉ EA → (FreeAbelianGroup.equivFinsupp ℕ v) k = 0 := by
      intro k hk
      have h0 : (FreeAbelianGroup.equivFinsupp ℕ (abMap R' d)) k = 0 := by rw [hd]; simp
      rw [hd_eq] at h0
      simp only [map_sum, map_zsmul, abMap, FreeAbelianGroup.lift_apply_of,
        Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      have hsplit : ∑ x ∈ df.support, df x * (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k =
          ∑ x ∈ S1, df x * (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hnot
        rcases x.2 with h1 | ⟨a, ha, haeq⟩
        · exact (hnot (Finset.mem_filter.mpr ⟨hx, h1⟩)).elim
        · have hne : a ≠ k := fun h => hk (h ▸ ha)
          rw [haeq]; simp [abℕ, hne]
      rw [hsplit] at h0
      simp only [v, map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← h0, ← Finset.sum_attach S1 (fun x => df x * (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) k)]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      have h1 := hab_πA (liftR x.1 x.2) k
      rw [if_neg hk, hliftR_eq x.1 x.2] at h1
      exact h1.symm
    obtain ⟨D, q, hD_pos, hDq⟩ := hspan hcard v hv_supp
    let elem : FreeAbelianGroup C.amb.R :=
      (∑ x ∈ S1.attach, ((D : ℤ) * df x.1) • FreeAbelianGroup.of ⟨liftR x.1 x.2, (hliftR_mem x.1 x.2).1⟩) -
      ∑ ψ : FA, q ψ • FreeAbelianGroup.of (C.rel ψ.1)
    have helem0 : abMap C.amb.R elem = 0 := by
      simp only [elem, map_sub, map_sum, map_zsmul, abMap, FreeAbelianGroup.lift_apply_of]
      have h1 : (∑ x ∈ S1.attach, ((D : ℤ) * df x.1) • (abℕ (liftR x.1 x.2)).toAdd) = (D : ℤ) • v := by
        simp only [v, Finset.smul_sum, mul_smul]
      rw [h1, hDq, sub_self]
    have h0 := C.amb.hR_ab (helem0.trans (map_zero _).symm)
    have hS1_zero : ∀ x ∈ S1, df x = 0 := by
      intro x hx
      have hcoef := congrArg (fun z => (FreeAbelianGroup.equivFinsupp C.amb.R z) ⟨liftR x hx, (hliftR_mem x hx).1⟩) h0
      simp only [elem, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sub, map_sum, map_zsmul,
        FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, Finsupp.coe_sub,
        Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finsupp.single_apply] at hcoef
      have hsum2 : ∑ ψ : FA, q ψ * (if C.rel ψ.1 = ⟨liftR x hx, (hliftR_mem x hx).1⟩ then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ψ _ => ?_
        rw [if_neg]
        · simp
        · intro h; apply (hliftR_mem x hx).2
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ψ.1, ψ.2, congrArg Subtype.val h⟩)
      have hterm1 : ∀ y ∈ S1.attach,
          ((D : ℤ) * df y.1) * (if (⟨liftR y.1 y.2, (hliftR_mem y.1 y.2).1⟩ : C.amb.R) =
            ⟨liftR x hx, (hliftR_mem x hx).1⟩ then (1 : ℤ) else 0) =
          if y = ⟨x, hx⟩ then (D : ℤ) * df x else 0 := by
        intro y _
        by_cases hy : y = ⟨x, hx⟩
        · subst hy; simp
        · rw [if_neg hy, if_neg]
          · simp
          · intro h
            have hreq : liftR y.1 y.2 = liftR x hx := congrArg Subtype.val h
            have hxeq : y.1 = x := Subtype.ext ((hliftR_eq y.1 y.2).symm.trans (hreq ▸ hliftR_eq x hx))
            exact hy (Subtype.ext hxeq)
      rw [hsum2, sub_zero, Finset.sum_congr rfl hterm1, Finset.sum_ite_eq'] at hcoef
      simp only [Finset.mem_attach, ↓reduceIte] at hcoef
      exact (mul_eq_zero.mp hcoef).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    apply (FreeAbelianGroup.equivFinsupp R').injective
    rw [map_zero]; ext x
    change df x = 0
    by_cases hx : x ∈ df.support
    · by_cases hx1 : x ∈ S1
      · exact hS1_zero x hx1
      · rcases x.2 with h1 | ⟨a, ha, haeq⟩
        · exact (hx1 (Finset.mem_filter.mpr ⟨hx, h1⟩)).elim
        · have h0a : (FreeAbelianGroup.equivFinsupp ℕ (abMap R' d)) a = 0 := by rw [hd]; simp
          rw [hd_eq] at h0a
          simp only [map_sum, map_zsmul, abMap, FreeAbelianGroup.lift_apply_of,
            Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0a
          have hterm : ∀ y ∈ df.support,
              df y * (FreeAbelianGroup.equivFinsupp ℕ (abℕ y.1).toAdd) a = if y = x then df x else 0 := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; rw [if_pos rfl, haeq]; simp [abℕ]
            · rw [if_neg hyx]
              by_cases hy1 : y ∈ S1
              · rw [hS1_zero y hy1, zero_mul]
              · rcases y.2 with h1 | ⟨a', ha', ha'eq⟩
                · exact (hy1 (Finset.mem_filter.mpr ⟨hy, h1⟩)).elim
                · have hne : a' ≠ a := fun h => hyx (Subtype.ext (ha'eq.trans (h ▸ haeq.symm)))
                  rw [ha'eq]; simp [abℕ, hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0a
          rw [if_pos hx] at h0a
          exact h0a
    · exact Finsupp.notMem_support_iff.mp hx
  exact ⟨⟨R', hR'_top, hR'_ab⟩, rfl, hπA_mk, hπA_F, hπA_inj_out⟩

private lemma collapse_essential_aux (C : Counterexample) (FA : Finset C.FY)
    (hEA_one_G : ∀ a ∈ FA.biUnion (fun ψ => wordLetters (C.word ψ)),
      (PresentedGroup.of a : PresentedGroup (Set.range fun ψ : C.FY => (C.rel ψ).1)) = 1) :
    (∑ φ : {φ : C.FX // C.fF φ ∉ FA}, C.coeff φ.1 •
      FreeAbelianGroup.of (C.pot (stepStart C.src C.tgt ((C.walk φ.1)[0]'(C.walk_closed φ.1).1)),
        (⟨C.fF φ.1, φ.2⟩ : {ψ : C.FY // ψ ∉ FA}))) ≠ 0 := by
  classical
  intro hω_rest0
  let EA : Finset ℕ := FA.biUnion fun ψ => wordLetters (C.word ψ)
  let relSet : Set (FreeGroup ℕ) := Set.range fun ψ : C.FY => (C.rel ψ).1
  let G := PresentedGroup relSet
  let wordBdry : G → List (ℕ × Bool) → FreeAbelianGroup (G × ℕ) := fun g w =>
    ∑ i : Fin w.length,
      let pref := PresentedGroup.mk relSet (FreeGroup.mk (w.take i.1))
      if (w[i]).2 then FreeAbelianGroup.of (g * pref, (w[i]).1)
      else -FreeAbelianGroup.of (g * pref * (PresentedGroup.of (w[i]).1)⁻¹, (w[i]).1)
  have hlist_sum : ∀ (xs : List (FreeAbelianGroup (G × ℕ))),
      xs.sum = ∑ i : Fin xs.length, xs[i] := by
    intro xs
    have hxs : xs = (List.finRange xs.length).map (fun i => xs[i]) := by
      apply List.ext_getElem (by simp); intro i hi1 hi2; simp
    conv_lhs => rw [hxs]
    rw [Fin.sum_univ_def]
  have hwordBdry_walk : ∀ (φ : C.FX),
      wordBdry (C.pot (stepStart C.src C.tgt ((C.walk φ)[0]'(C.walk_closed φ).1))) (C.word (C.fF φ)) =
      ((C.walk φ).map fun p =>
        if p.2 then FreeAbelianGroup.of (C.pot (C.src p.1), C.fE p.1)
        else -FreeAbelianGroup.of (C.pot (C.src p.1), C.fE p.1)).sum := by
    intro φ
    let l := C.walk φ
    have hl_len : (C.walk φ).length = l.length := rfl
    have hmap := C.walk_map φ
    have hlen : (C.word (C.fF φ)).length = l.length := by rw [← hmap, List.length_map]
    have hwalk_l : ∀ i : ℕ, (hi : i + 1 < l.length) →
        stepEnd C.src C.tgt (l[i]'(by omega)) = stepStart C.src C.tgt (l[i + 1]'hi) := by
      intro i hi
      have hcl := (C.walk_closed φ).2 ⟨i, by omega⟩
      simpa [l, Nat.mod_eq_of_lt hi] using hcl
    have hpot_pref : ∀ (i : ℕ) (hi : i < l.length),
        C.pot (stepStart C.src C.tgt (l[i]'hi)) =
        C.pot (stepStart C.src C.tgt (l[0]'(C.walk_closed φ).1)) *
          PresentedGroup.mk relSet (FreeGroup.mk ((C.word (C.fF φ)).take i)) := by
      intro i
      induction i with
      | zero => intro _; simp; rfl
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have hstep := hwalk_l i hi
        rw [← hstep, pot_stepEnd C.pot_edge, h1, mul_assoc]
        congr 1
        have hlt_w : i < (C.word (C.fF φ)).length := by omega
        have htake : (C.word (C.fF φ)).take (i + 1) =
            (C.word (C.fF φ)).take i ++ [(C.fE (l[i]'(by omega)).1, (l[i]'(by omega)).2)] := by
          rw [← hmap, List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
          rfl
        rw [htake]
        have hmul : FreeGroup.mk ((C.word (C.fF φ)).take i ++ [(C.fE (l[i]'(by omega)).1, (l[i]'(by omega)).2)]) =
            FreeGroup.mk ((C.word (C.fF φ)).take i) * FreeGroup.mk [(C.fE (l[i]'(by omega)).1, (l[i]'(by omega)).2)] := rfl
        rw [hmul, map_mul]; congr 1
        rcases hb : (l[i]'(by omega)).2 with _ | _
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hinv : FreeGroup.mk [(C.fE (l[i]'(by omega)).1, false)] = (FreeGroup.of (C.fE (l[i]'(by omega)).1))⁻¹ := by
            simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
          rw [hinv, map_inv]; rfl
        · simp only [↓reduceIte]; rfl
    rw [hlist_sum]
    have hlen_eq : (C.word (C.fF φ)).length =
        (l.map fun p => if p.2 then FreeAbelianGroup.of (C.pot (C.src p.1), C.fE p.1)
          else -FreeAbelianGroup.of (C.pot (C.src p.1), C.fE p.1)).length := by
      simp [hlen]
    refine Fintype.sum_equiv (finCongr hlen_eq) _ _ fun i => ?_
    have hi_l : i.1 < l.length := by omega
    have hget : (C.word (C.fF φ))[i.1]'i.2 = (C.fE (l[i.1]'hi_l).1, (l[i.1]'hi_l).2) := by
      have := congrArg (fun w => w[i.1]?) hmap
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem i.2, List.getElem_map] at this
      exact (Option.some.inj this).symm
    simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, List.getElem_map, hget]
    have hp := hpot_pref i.1 hi_l
    rcases hli : l[i.1]'hi_l with ⟨e, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp' : C.pot (C.tgt e) = C.pot (stepStart C.src C.tgt (l[0]'(C.walk_closed φ).1)) *
          PresentedGroup.mk relSet (FreeGroup.mk ((C.word (C.fF φ)).take i.1)) := by
        simpa [stepStart, hli] using hp
      rw [← hp', C.pot_edge e, mul_inv_cancel_right]
    · simp only [↓reduceIte]
      have hp' : C.pot (C.src e) = C.pot (stepStart C.src C.tgt (l[0]'(C.walk_closed φ).1)) *
          PresentedGroup.mk relSet (FreeGroup.mk ((C.word (C.fF φ)).take i.1)) := by
        simpa [stepStart, hli] using hp
      rw [← hp']
  let bdry2G : FreeAbelianGroup (G × C.FY) →+ FreeAbelianGroup (G × ℕ) :=
    FreeAbelianGroup.lift fun p => wordBdry p.1 (C.word p.2)
  let ω : FreeAbelianGroup (G × C.FY) :=
    ∑ φ : C.FX, C.coeff φ •
      FreeAbelianGroup.of (C.pot (stepStart C.src C.tgt ((C.walk φ)[0]'(C.walk_closed φ).1)), C.fF φ)
  have hω_bdry : bdry2G ω = 0 := by
    simp only [ω, map_sum, map_zsmul, bdry2G, FreeAbelianGroup.lift_apply_of]
    simp_rw [hwordBdry_walk]
    have hwalk_sum : ∀ φ : C.FX,
        ((C.walk φ).map fun p =>
          if p.2 then FreeAbelianGroup.of (C.pot (C.src p.1), C.fE p.1)
          else -FreeAbelianGroup.of (C.pot (C.src p.1), C.fE p.1)).sum =
        ∑ e : C.EX, walkInc (C.walk φ) e • FreeAbelianGroup.of (C.pot (C.src e), C.fE e) := by
      intro φ
      generalize C.walk φ = l
      induction l with
      | nil => simp [walkInc]
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih, walkInc_cons, add_smul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single a.1]
        · cases a.2 <;> simp
        · intro e _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simp_rw [hwalk_sum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.sum_smul, C.coeff_cycle e, zero_smul]
  let ω_A : FreeAbelianGroup (G × C.FY) :=
    ∑ φ ∈ Finset.univ.filter (fun φ : C.FX => C.fF φ ∈ FA), C.coeff φ •
      FreeAbelianGroup.of (C.pot (stepStart C.src C.tgt ((C.walk φ)[0]'(C.walk_closed φ).1)), C.fF φ)
  have hω_eq_A : ω = ω_A := by
    let incl : G × {ψ : C.FY // ψ ∉ FA} → G × C.FY := fun p => (p.1, p.2.1)
    have hmap0 : FreeAbelianGroup.map incl
        (∑ φ : {φ : C.FX // C.fF φ ∉ FA}, C.coeff φ.1 •
          FreeAbelianGroup.of (C.pot (stepStart C.src C.tgt ((C.walk φ.1)[0]'(C.walk_closed φ.1).1)),
            (⟨C.fF φ.1, φ.2⟩ : {ψ : C.FY // ψ ∉ FA}))) = 0 := by
      rw [hω_rest0, map_zero]
    have hsplit : ω = ω_A + FreeAbelianGroup.map incl
        (∑ φ : {φ : C.FX // C.fF φ ∉ FA}, C.coeff φ.1 •
          FreeAbelianGroup.of (C.pot (stepStart C.src C.tgt ((C.walk φ.1)[0]'(C.walk_closed φ.1).1)),
            (⟨C.fF φ.1, φ.2⟩ : {ψ : C.FY // ψ ∉ FA}))) := by
      dsimp only [ω, ω_A]
      rw [map_sum]
      simp only [map_zsmul, FreeAbelianGroup.map_of_apply, incl]
      have hsub_sum : ∑ φ : {φ : C.FX // C.fF φ ∉ FA}, C.coeff φ.1 •
          FreeAbelianGroup.of (C.pot (stepStart C.src C.tgt ((C.walk φ.1)[0]'(C.walk_closed φ.1).1)), C.fF φ.1) =
          ∑ φ ∈ Finset.univ.filter (fun φ : C.FX => C.fF φ ∉ FA), C.coeff φ •
            FreeAbelianGroup.of (C.pot (stepStart C.src C.tgt ((C.walk φ)[0]'(C.walk_closed φ).1)), C.fF φ) := by
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun φ : C.FX => C.fF φ ∉ FA)]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun φ => by simp) _ _ fun _ => rfl
      rw [hsub_sum]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun φ : C.FX => C.fF φ ∈ FA) _).symm
    rw [hsplit, hmap0, add_zero]
  have hwordBdry_FA : ∀ (g : G) (ψ : C.FY), ψ ∈ FA →
      wordBdry g (C.word ψ) =
      FreeAbelianGroup.map (fun a : ℕ => (g, a)) (abℕ (C.rel ψ).1).toAdd := by
    intro g ψ hψ
    have hsub : wordLetters (C.word ψ) ⊆ EA :=
      Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ
    have hpref1 : ∀ i : ℕ, PresentedGroup.mk relSet (FreeGroup.mk ((C.word ψ).take i)) = 1 := by
      intro i
      have htake_sub : ∀ p ∈ (C.word ψ).take i, p.1 ∈ EA := fun p hp =>
        hsub (mem_wordLetters.mpr ⟨p.2, List.mem_of_mem_take hp⟩)
      generalize (C.word ψ).take i = t at htake_sub ⊢
      induction t with
      | nil => rfl
      | cons a tl ih =>
        have hcons : FreeGroup.mk (a :: tl) = FreeGroup.mk [a] * FreeGroup.mk tl := rfl
        rw [hcons, map_mul, ih (fun p hp => htake_sub p (List.mem_cons_of_mem _ hp)), mul_one]
        have ha : a.1 ∈ EA := htake_sub a (List.mem_cons_self ..)
        rcases a with ⟨an, ab⟩
        cases ab
        · have hinv : FreeGroup.mk [(an, false)] = (FreeGroup.of an)⁻¹ := by
            simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
          rw [hinv, map_inv]; exact (congrArg Inv.inv (hEA_one_G an ha)).trans inv_one
        · exact hEA_one_G an ha
    dsimp only [wordBdry]
    rw [← C.word_eval ψ]
    have hstep_eq : ∀ (l : List (ℕ × Bool)),
        (l.map fun p => if p.2 then FreeAbelianGroup.of (g, p.1) else -FreeAbelianGroup.of (g, p.1)).sum =
        FreeAbelianGroup.map (fun a : ℕ => (g, a)) (abℕ (FreeGroup.mk l)).toAdd := by
      intro l
      induction l with
      | nil => simp [abℕ]
      | cons a tl ih =>
        have hcons : FreeGroup.mk (a :: tl) = FreeGroup.mk [a] * FreeGroup.mk tl := rfl
        rw [hcons, map_mul, toAdd_mul, map_add, List.map_cons, List.sum_cons, ih]
        congr 1
        rcases a with ⟨an, ab⟩
        cases ab
        · have hinv : FreeGroup.mk [(an, false)] = (FreeGroup.of an)⁻¹ := by
            simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
          rw [hinv, map_inv, toAdd_inv, map_neg]; simp [abℕ]
        · have hof : FreeGroup.mk [(an, true)] = FreeGroup.of an := rfl
          rw [hof]; simp [abℕ]
    rw [← hstep_eq (C.word ψ), hlist_sum]
    refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
    simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, List.getElem_map, hpref1, mul_one]
    have ha : ((C.word ψ)[i.1]'i.2).1 ∈ EA :=
      hsub (mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩)
    rw [hEA_one_G _ ha, inv_one, mul_one]
  apply C.essential
  change ω = 0
  rw [hω_eq_A]
  apply (FreeAbelianGroup.equivFinsupp (G × C.FY)).injective
  rw [map_zero]; ext ⟨g, ψ⟩
  by_cases hψ : ψ ∈ FA
  · let projG : FreeAbelianGroup (G × ℕ) →+ FreeAbelianGroup ℕ :=
      FreeAbelianGroup.lift fun p => if p.1 = g then FreeAbelianGroup.of p.2 else 0
    let cf := FreeAbelianGroup.equivFinsupp (G × C.FY) ω_A
    let elemR : FreeAbelianGroup C.amb.R :=
      ∑ ψ' ∈ FA, cf (g, ψ') • FreeAbelianGroup.of (C.rel ψ')
    have helemR_0 : abMap C.amb.R elemR = 0 := by
      have h0g : projG (bdry2G ω_A) = 0 := by rw [← hω_eq_A, hω_bdry, map_zero]
      rw [← h0g]
      have hωA_exp : ω_A = ∑ p ∈ cf.support, cf p • FreeAbelianGroup.of p := by
        apply (FreeAbelianGroup.equivFinsupp _).injective
        change cf = _
        rw [map_sum]; conv_lhs => rw [← Finsupp.sum_single cf]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_zsmul, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of]
        simp [Finsupp.smul_single]
      have hcf_supp : ∀ p ∈ cf.support, p.2 ∈ FA := by
        intro p hp
        by_contra hnm
        apply Finsupp.mem_support_iff.mp hp
        change (FreeAbelianGroup.equivFinsupp _ ω_A) p = 0
        simp only [ω_A, map_sum, map_zsmul, FreeAbelianGroup.equivFinsupp_apply,
          FreeAbelianGroup.toFinsupp_of, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        refine Finset.sum_eq_zero fun φ hφ => ?_
        have hne : (C.pot (stepStart C.src C.tgt ((C.walk φ)[0]'(C.walk_closed φ).1)), C.fF φ) ≠ p :=
          fun h => hnm (h ▸ (Finset.mem_filter.mp hφ).2)
        simp [hne]
      conv_rhs => rw [hωA_exp]
      simp only [elemR, map_sum, map_zsmul, abMap, bdry2G, FreeAbelianGroup.lift_apply_of]
      have hproj_map : ∀ (g' : G) (a : FreeAbelianGroup ℕ),
          projG (FreeAbelianGroup.map (fun n => (g', n)) a) = if g' = g then a else 0 := by
        intro g' a
        induction a using FreeAbelianGroup.induction_on with
        | zero => simp
        | of n => simp [projG, FreeAbelianGroup.map_of_apply]
        | neg n _ => simp [projG, FreeAbelianGroup.map_of_apply]; split_ifs <;> simp
        | add x y hx hy => simp [hx, hy]; split_ifs <;> simp
      have hrhs : ∑ p ∈ cf.support, cf p • projG (wordBdry p.1 (C.word p.2)) =
          ∑ p ∈ cf.support.filter (fun p => p.1 = g), cf p • (abℕ (C.rel p.2).1).toAdd := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun p : G × C.FY => p.1 = g) cf.support)]
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hmem := Finset.mem_filter.mp hp
          rw [hwordBdry_FA p.1 p.2 (hcf_supp p hmem.1), hproj_map, if_pos hmem.2]
        · intro p hp hnot
          have hne : p.1 ≠ g := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
          rw [hwordBdry_FA p.1 p.2 (hcf_supp p hp), hproj_map, if_neg hne, smul_zero]
      rw [hrhs]
      have hsub_FA : ∑ ψ' ∈ FA, cf (g, ψ') • (abℕ (C.rel ψ').1).toAdd =
          ∑ ψ' ∈ FA.filter (fun ψ' => cf (g, ψ') ≠ 0), cf (g, ψ') • (abℕ (C.rel ψ').1).toAdd := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro ψ' hψ' hnot
        have h0c : cf (g, ψ') = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hψ', hne⟩)
        rw [h0c, zero_smul]
      rw [hsub_FA]
      symm
      apply Finset.sum_nbij (fun p : G × C.FY => p.2)
      · intro p hp
        have hmem := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hcf_supp p hmem.1, ?_⟩
        have hp_eq : (g, p.2) = p := Prod.ext hmem.2.symm rfl
        rw [hp_eq]
        exact Finsupp.mem_support_iff.mp hmem.1
      · intro p₁ hp₁ p₂ hp₂ h
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
      · intro ψ' hψ'
        have hmem := Finset.mem_filter.mp hψ'
        exact ⟨(g, ψ'), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hmem.2, rfl⟩, rfl⟩
      · intro p hp
        have hg' : p.1 = g := (Finset.mem_filter.mp hp).2
        rw [← hg']
    have h0R := C.amb.hR_ab (helemR_0.trans (map_zero _).symm)
    have hcoef := congrArg (fun z => (FreeAbelianGroup.equivFinsupp C.amb.R z) (C.rel ψ)) h0R
    simp only [elemR, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, map_zsmul,
      FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hcoef
    have hterm : ∀ ψ' ∈ FA, cf (g, ψ') * (if C.rel ψ' = C.rel ψ then (1 : ℤ) else 0) =
        if ψ' = ψ then cf (g, ψ) else 0 := by
      intro ψ' _
      by_cases h : ψ' = ψ
      · subst h; simp
      · rw [if_neg h, if_neg (fun hr => h (C.rel_inj hr)), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoef
    rw [if_pos hψ] at hcoef
    exact hcoef
  · simp only [ω_A, map_sum, map_zsmul, FreeAbelianGroup.equivFinsupp_apply,
      FreeAbelianGroup.toFinsupp_of, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun φ hφ => ?_
    have hne : (C.pot (stepStart C.src C.tgt ((C.walk φ)[0]'(C.walk_closed φ).1)), C.fF φ) ≠ (g, ψ) :=
      fun h => hψ (by have h2 : C.fF φ = ψ := congrArg Prod.snd h; exact h2 ▸ (Finset.mem_filter.mp hφ).2)
    simp [hne]

private lemma lemma_4_1 (hBal : BalancedTrivialHyp) (C : Counterexample)
    (hmin : ∀ C' : Counterexample, ¬ Simpler C' C)
    {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ maxLevel C)
    (FA : Finset C.FY) (hFA_ne : FA.Nonempty) (hFA_sub : FA ⊆ facesAt C d) :
    FA.card < (FA.biUnion fun ψ => wordLetters (C.word ψ)).card := by
  classical
  let EA : Finset ℕ := FA.biUnion fun ψ => wordLetters (C.word ψ)
  obtain ⟨hcard_le, _⟩ := ab_lin_indep_card_and_span C.rel_inj C.word_eval FA
  by_contra hnot_lt
  have hnot_lt' : EA.card ≤ FA.card := Nat.le_of_not_lt hnot_lt
  have hcard : FA.card = EA.card := le_antisymm hcard_le hnot_lt'
  let Fset : Finset (FreeGroup ℕ) := FA.image fun ψ => (C.rel ψ).1
  have hFset_sub : (Fset : Set (FreeGroup ℕ)) ⊆ C.amb.R := by
    intro x hx
    obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (C.rel ψ).2
  have hFset_card : Fset.card = EA.card := by
    rw [Finset.card_image_of_injective FA (fun a b h => C.rel_inj (Subtype.ext h)), hcard]
  have hlift_word : ∀ ψ ∈ FA, ∃ v : FreeGroup EA, FreeGroup.map Subtype.val v = (C.rel ψ).1 := by
    intro ψ hψ
    have hsub : wordLetters (C.word ψ) ⊆ EA :=
      Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ
    have hlist : ∀ l : List (ℕ × Bool), (∀ p ∈ l, p.1 ∈ EA) →
        ∃ v : FreeGroup EA, FreeGroup.map Subtype.val v = FreeGroup.mk l := by
      intro l
      induction l with
      | nil => intro _; exact ⟨1, rfl⟩
      | cons hd tl ih =>
        intro h
        obtain ⟨v, hv⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
        rcases hd with ⟨a, b⟩
        have ha : a ∈ EA := h (a, b) (List.mem_cons_self ..)
        refine ⟨(if b then FreeGroup.of ⟨a, ha⟩ else (FreeGroup.of ⟨a, ha⟩)⁻¹) * v, ?_⟩
        rw [map_mul, hv]
        change _ * FreeGroup.mk tl = FreeGroup.mk [(a, b)] * FreeGroup.mk tl
        congr 1
        cases b
        · simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
        · simp [FreeGroup.of]
    obtain ⟨v, hv⟩ := hlist (C.word ψ) fun p hp => hsub (mem_wordLetters.mpr ⟨p.2, hp⟩)
    exact ⟨v, hv.trans (C.word_eval ψ)⟩
  let rEA : Fset → FreeGroup EA := fun x =>
    Classical.choose (hlift_word (Classical.choose (Finset.mem_image.mp x.2))
      (Classical.choose_spec (Finset.mem_image.mp x.2)).1)
  have hrEA : ∀ x : Fset, FreeGroup.map Subtype.val (rEA x) = x.1 := by
    intro x
    have hspec := Classical.choose_spec (Finset.mem_image.mp x.2)
    exact (Classical.choose_spec (hlift_word _ hspec.1)).trans hspec.2
  have htriv : Subsingleton (PresentedGroup (Set.range rEA)) :=
    hBal C.amb.R C.amb.hR_top C.amb.hR_ab Fset EA hFset_sub hFset_card rEA hrEA
  let relSet : Set (FreeGroup ℕ) := Set.range fun ψ : C.FY => (C.rel ψ).1
  have hEA_one_G : ∀ a ∈ EA, (PresentedGroup.of a : PresentedGroup relSet) = 1 := by
    intro a ha
    have hmem : FreeGroup.of (⟨a, ha⟩ : EA) ∈ Subgroup.normalClosure (Set.range rEA) := by
      rw [← PresentedGroup.mk_eq_one_iff]
      exact Subsingleton.elim _ _
    have hle : Subgroup.normalClosure (Set.range rEA) ≤
        (Subgroup.normalClosure relSet).comap (FreeGroup.map Subtype.val) := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨x, rfl⟩
      apply Subgroup.subset_normalClosure
      rw [hrEA x]
      obtain ⟨ψ, _, hψ⟩ := Finset.mem_image.mp x.2
      exact ⟨ψ, hψ⟩
    exact (PresentedGroup.mk_eq_one_iff).mpr (by simpa using hle hmem)
  let πA : FreeGroup ℕ →* FreeGroup ℕ :=
    FreeGroup.lift fun n => if n ∈ EA then 1 else FreeGroup.of n
  obtain ⟨amb', hR'_eq, hπA_mk, hπA_F, hπA_inj_out⟩ := collapse_ambient C FA hcard
  let FY' : Type := {ψ : C.FY // ψ ∉ FA}
  let word' : FY' → List (ℕ × Bool) := fun ψ => (C.word ψ.1).filter fun p => decide (p.1 ∉ EA)
  have hrel'_mem : ∀ ψ : FY', πA (C.rel ψ.1).1 ∈ amb'.R := fun ψ => by
    rw [hR'_eq]
    exact Or.inl ⟨(C.rel ψ.1).1, ⟨(C.rel ψ.1).2, fun hF => by
      obtain ⟨ψ₀, hψ₀, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
      exact ψ.2 ((C.rel_inj (Subtype.ext hEq)) ▸ hψ₀)⟩, rfl⟩
  let rel' : FY' → amb'.R := fun ψ => ⟨πA (C.rel ψ.1).1, hrel'_mem ψ⟩
  have hrel'_inj : Function.Injective rel' := by
    intro a b h
    have heq := congrArg (fun z : amb'.R => z.1) h
    have ha_mem : (C.rel a.1).1 ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)) :=
      ⟨(C.rel a.1).2, fun hF => by
        obtain ⟨ψ₀, hψ₀, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
        exact a.2 ((C.rel_inj (Subtype.ext hEq)) ▸ hψ₀)⟩
    have hb_mem : (C.rel b.1).1 ∈ C.amb.R \ (Fset : Set (FreeGroup ℕ)) :=
      ⟨(C.rel b.1).2, fun hF => by
        obtain ⟨ψ₀, hψ₀, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
        exact b.2 ((C.rel_inj (Subtype.ext hEq)) ▸ hψ₀)⟩
    exact Subtype.ext (C.rel_inj (Subtype.ext (hπA_inj_out _ _ ha_mem hb_mem heq)))
  have hword'_eval : ∀ ψ : FY', FreeGroup.mk (word' ψ) = (rel' ψ).1 := fun ψ => by
    rw [← hπA_mk, C.word_eval ψ.1]
  have hword'_ne : ∀ ψ : FY', 0 < (word' ψ).length := by
    intro ψ
    by_contra h0
    have hnil : word' ψ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h1 : (rel' ψ).1 = 1 := by rw [← hword'_eval ψ, hnil]; rfl
    exact amb'.one_not_mem (h1 ▸ (rel' ψ).2)
  let Ekeep : C.EX → Bool := fun e => decide (C.fE e ∉ EA)
  let sv : Setoid C.VX :=
    { r := Relation.EqvGen fun u v => ∃ e : C.EX, Ekeep e = false ∧ C.src e = u ∧ C.tgt e = v
      iseqv := Relation.EqvGen.is_equivalence _ }
  let VX' : Type := Quotient sv
  let EX' : Type := {e : C.EX // Ekeep e = true}
  let FX' : Type := {φ : C.FX // C.fF φ ∉ FA}
  let src' : EX' → VX' := fun e => Quotient.mk sv (C.src e.1)
  let tgt' : EX' → VX' := fun e => Quotient.mk sv (C.tgt e.1)
  let fE' : EX' → ℕ := fun e => C.fE e.1
  let fF' : FX' → FY' := fun φ => ⟨C.fF φ.1, φ.2⟩
  let walk' : FX' → List (EX' × Bool) := fun φ => filterWalk Ekeep (C.walk φ.1)
  have hwalk'_map : ∀ φ : FX', (walk' φ).map (fun p => (fE' p.1, p.2)) = word' (fF' φ) := fun φ => by
    rw [filterWalk_map Ekeep C.fE (fun n => decide (n ∉ EA)) (fun _ => rfl), C.walk_map φ.1]
  have hwalk'_filt_pos : ∀ φ : FX', 0 < ((C.walk φ.1).filter fun p => Ekeep p.1).length := by
    intro φ
    have h1 : ((C.walk φ.1).filter fun p => Ekeep p.1).length = (word' (fF' φ)).length := by
      have hmap : ((C.walk φ.1).filter fun p => Ekeep p.1).map (fun p => (C.fE p.1, p.2)) =
          word' (fF' φ) := by
        dsimp only [word', fF']
        rw [← C.walk_map φ.1, List.filter_map]; rfl
      simpa using congrArg List.length hmap
    rw [h1]; exact hword'_ne (fF' φ)
  have hwalk'_closed_and_start : ∀ φ : FX',
      IsClosedWalk src' tgt' (walk' φ) ∧
      Quotient.mk sv (stepStart C.src C.tgt ((C.walk φ.1)[0]'(C.walk_closed φ.1).1)) =
        stepStart src' tgt' ((walk' φ)[0]'(by
          have hlen : (walk' φ).length = (word' (fF' φ)).length := by
            simpa using congrArg List.length (hwalk'_map φ)
          rw [hlen]; exact hword'_ne (fF' φ))) := fun φ =>
    filter_closedWalk C.src C.tgt Ekeep sv (fun e he => Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩)
      (C.walk φ.1) (C.walk_closed φ.1) (hwalk'_filt_pos φ)
  have hwalk'_inc : ∀ (φ : FX') (e : EX'), walkInc (walk' φ) e = walkInc (C.walk φ.1) e.1 := fun φ e =>
    filterWalk_inc Ekeep (C.walk φ.1) e
  have hFA_walk_inc_zero : ∀ (φ : C.FX), C.fF φ ∈ FA → ∀ e : EX', walkInc (C.walk φ) e.1 = 0 := by
    intro φ hφ e
    have hgen : ∀ l : List (C.EX × Bool), (∀ p ∈ l, C.fE p.1 ∈ EA) → walkInc l e.1 = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [walkInc_cons, ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)), add_zero]
        have ha : C.fE a.1 ∈ EA := hl a (List.mem_cons_self ..)
        have he : C.fE e.1 ∉ EA := of_decide_eq_true e.2
        have hne : a.1 ≠ e.1 := fun h => he (h ▸ ha)
        simp [hne]
    apply hgen (C.walk φ)
    intro p hp
    have hmem : (C.fE p.1, p.2) ∈ C.word (C.fF φ) := by
      rw [← C.walk_map φ]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    exact Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hφ (mem_wordLetters.mpr ⟨p.2, hmem⟩)
  have hh1' : ∀ z' : EX' → ℚ,
      (∀ v' : VX', ∑ e : EX', z' e * ((if tgt' e = v' then (1 : ℚ) else 0) - (if src' e = v' then 1 else 0)) = 0) →
      ∃ u' : FX' → ℚ, ∀ e : EX', ∑ φ : FX', u' φ * (walkInc (walk' φ) e : ℚ) = z' e := by
    intro z' hz'
    let zExt : C.EX → ℚ := fun e => if h : Ekeep e = true then z' ⟨e, h⟩ else 0
    let b : C.VX → ℚ := fun v =>
      ∑ e : C.EX, zExt e * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0))
    have hb_sum : ∀ v' : VX', (∑ v : C.VX, if Quotient.mk sv v = v' then b v else 0) = 0 := by
      intro v'
      rw [← Finset.sum_filter]
      have h1 : ∑ v ∈ Finset.univ.filter (fun v => Quotient.mk sv v = v'), b v =
          ∑ e : C.EX, zExt e * ((if Quotient.mk sv (C.tgt e) = v' then (1 : ℚ) else 0) -
            (if Quotient.mk sv (C.src e) = v' then 1 else 0)) := by
        simp only [b]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_sub_distrib]; congr 1
        · by_cases h : Quotient.mk sv (C.tgt e) = v'
          · rw [if_pos h, Finset.sum_eq_single (C.tgt e)]
            · simp
            · intro v _ hne; simp [Ne.symm hne]
            · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
          · rw [if_neg h]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hne : C.tgt e ≠ v := fun heq => h (heq ▸ (Finset.mem_filter.mp hv).2)
            simp [hne]
        · by_cases h : Quotient.mk sv (C.src e) = v'
          · rw [if_pos h, Finset.sum_eq_single (C.src e)]
            · simp
            · intro v _ hne; simp [Ne.symm hne]
            · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
          · rw [if_neg h]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hne : C.src e ≠ v := fun heq => h (heq ▸ (Finset.mem_filter.mp hv).2)
            simp [hne]
      rw [h1]
      have h2 : ∑ e : C.EX, zExt e * ((if Quotient.mk sv (C.tgt e) = v' then (1 : ℚ) else 0) -
            (if Quotient.mk sv (C.src e) = v' then 1 else 0)) =
          ∑ e : EX', z' e * ((if tgt' e = v' then (1 : ℚ) else 0) - (if src' e = v' then 1 else 0)) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun e => Ekeep e = true) (Finset.subset_univ _)]
        · rw [← Finset.sum_coe_sort (Finset.univ.filter fun e => Ekeep e = true)]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by simp) _ _ fun e => ?_
          have he : Ekeep e.1 = true := (Finset.mem_filter.mp e.2).2
          simp only [zExt, dif_pos he, Equiv.subtypeEquivRight_apply, tgt', src']
          rfl
        · intro e _ hnot
          have hne : Ekeep e ≠ true := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [zExt, hne]
      rw [h2]; exact hz' v'
    obtain ⟨zA, hzA_supp, hzA_bdry⟩ := graph_component_bdry C.src C.tgt (fun e => Ekeep e = false) b hb_sum
    have hcycle : ∀ v : C.VX,
        ∑ e : C.EX, (zExt e - zA e) * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0)) = 0 := by
      intro v
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hzA_bdry v]; exact sub_self (b v)
    obtain ⟨u, hu⟩ := C.h1_zero (fun e => zExt e - zA e) hcycle
    refine ⟨fun φ => u φ.1, fun e => ?_⟩
    have hu_e := hu e.1
    have hzA0 : zA e.1 = 0 := hzA_supp e.1 (by simp [e.2])
    rw [hzA0, sub_zero] at hu_e
    simp only [zExt, dif_pos e.2] at hu_e
    rw [← hu_e]
    simp_rw [hwalk'_inc]
    have hsub_sum : ∑ φ : FX', u φ.1 * (walkInc (C.walk φ.1) e.1 : ℚ) =
        ∑ φ ∈ Finset.univ.filter (fun φ : C.FX => C.fF φ ∉ FA), u φ * (walkInc (C.walk φ) e.1 : ℚ) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun φ : C.FX => C.fF φ ∉ FA)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun φ => by simp) _ _ fun _ => rfl
    rw [hsub_sum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro φ _ hnot
    have hmem : C.fF φ ∈ FA := by
      by_contra hnm; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnm⟩)
    rw [hFA_walk_inc_zero φ hmem e, Int.cast_zero, mul_zero]
  let relSet' : Set (FreeGroup ℕ) := Set.range fun ψ : FY' => (rel' ψ).1
  let πG : PresentedGroup relSet →* PresentedGroup relSet' :=
    PresentedGroup.toGroup (f := fun n => if n ∈ EA then 1 else PresentedGroup.of n) (by
      rintro _ ⟨ψ, rfl⟩
      have hcomp : FreeGroup.lift (fun n : ℕ => if n ∈ EA then (1 : PresentedGroup relSet') else PresentedGroup.of n) =
          (PresentedGroup.mk relSet').comp πA := by
        refine FreeGroup.ext_hom _ _ fun n => ?_
        by_cases hn : n ∈ EA <;> simp [πA, hn]; rfl
      rw [hcomp, MonoidHom.comp_apply]
      by_cases hψ : ψ ∈ FA
      · have hmem : (C.rel ψ).1 ∈ Fset := Finset.mem_image.mpr ⟨ψ, hψ, rfl⟩
        rw [hπA_F _ hmem, map_one]
      · rw [PresentedGroup.mk_eq_one_iff]
        exact Subgroup.subset_normalClosure ⟨⟨ψ, hψ⟩, rfl⟩)
  let ιG : PresentedGroup relSet' →* PresentedGroup relSet :=
    PresentedGroup.toGroup (f := fun n => PresentedGroup.of n) (by
      rintro _ ⟨ψ, rfl⟩
      have hmk_πA : ∀ w : FreeGroup ℕ, PresentedGroup.mk relSet (πA w) = PresentedGroup.mk relSet w := by
        intro w
        induction w using FreeGroup.induction_on with
        | C1 => simp
        | of n =>
          by_cases hn : n ∈ EA
          · simp [πA, hn]; exact (hEA_one_G n hn).symm
          · simp [πA, hn]
        | inv_of n =>
          by_cases hn : n ∈ EA
          · simp [πA, hn]; exact hEA_one_G n hn
          · simp [πA, hn]
        | mul a b ha hb => simp [ha, hb]
      have hid : FreeGroup.lift (fun n : ℕ => (PresentedGroup.of n : PresentedGroup relSet)) =
          PresentedGroup.mk relSet := FreeGroup.ext_hom _ _ fun n => rfl
      rw [hid]
      change PresentedGroup.mk relSet (πA (C.rel ψ.1).1) = 1
      rw [hmk_πA, PresentedGroup.mk_eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨ψ.1, rfl⟩)
  have hπG_inj : Function.Injective πG := by
    have hcomp : ιG.comp πG = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro n
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, πG, PresentedGroup.toGroup.of]
      by_cases hn : n ∈ EA
      · rw [if_pos hn, map_one]; exact (hEA_one_G n hn).symm
      · rw [if_neg hn]; exact PresentedGroup.toGroup.of _
    intro x y hxy
    have h1 := DFunLike.congr_fun hcomp x
    have h2 := DFunLike.congr_fun hcomp y
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h1 h2
    rw [← h1, ← h2, hxy]
  have hπG_of_EA : ∀ a ∈ EA, πG (PresentedGroup.of a) = 1 := fun a ha => by
    simp [πG, PresentedGroup.toGroup.of, ha]
  have hπG_of_notEA : ∀ a, a ∉ EA → πG (PresentedGroup.of a) = PresentedGroup.of a := fun a ha => by
    simp [πG, PresentedGroup.toGroup.of, ha]
  let pot' : VX' → PresentedGroup relSet' :=
    Quotient.lift (fun v => πG (C.pot v)) (by
      intro u v huv
      induction huv with
      | rel u v h =>
        obtain ⟨e, he, rfl, rfl⟩ := h
        have hEA : C.fE e ∈ EA := by
          by_contra hnot; simp [Ekeep, hnot] at he
        rw [C.pot_edge e, map_mul, hπG_of_EA _ hEA, mul_one]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  have hess' : (∑ φ : FX', C.coeff φ.1 •
      FreeAbelianGroup.of (pot' (stepStart src' tgt' ((walk' φ)[0]'(hwalk'_closed_and_start φ).1.1)), fF' φ)) ≠ 0 := by
    intro h0
    apply collapse_essential_aux C FA hEA_one_G
    have hprod_inj : Function.Injective (Prod.map πG (id : FY' → FY')) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (hπG_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
    apply fag_map_injective' hprod_inj
    rw [map_zero, ← h0]
    simp only [map_sum, map_zsmul, FreeAbelianGroup.map_of_apply, Prod.map]
    refine Finset.sum_congr rfl fun φ _ => ?_
    congr 2
    have hst := (hwalk'_closed_and_start φ).2
    rw [← hst]; rfl
  let C' : Counterexample :=
    { amb := amb'
      FY := FY'
      word := word'
      word_ne := hword'_ne
      rel := rel'
      rel_inj := hrel'_inj
      word_eval := hword'_eval
      VX := VX'
      EX := EX'
      FX := FX'
      src := src'
      tgt := tgt'
      fE := fE'
      fF := fF'
      walk := walk'
      walk_closed := fun φ => (hwalk'_closed_and_start φ).1
      walk_map := hwalk'_map
      h1_zero := hh1'
      coeff := fun φ => C.coeff φ.1
      coeff_cycle := fun e => by
        simp_rw [hwalk'_inc]
        have hsub_sum : ∑ φ : FX', C.coeff φ.1 * walkInc (C.walk φ.1) e.1 =
            ∑ φ ∈ Finset.univ.filter (fun φ : C.FX => C.fF φ ∉ FA), C.coeff φ * walkInc (C.walk φ) e.1 := by
          rw [← Finset.sum_coe_sort (Finset.univ.filter fun φ : C.FX => C.fF φ ∉ FA)]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun φ => by simp) _ _ fun _ => rfl
        rw [hsub_sum, ← C.coeff_cycle e.1]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro φ _ hnot
        have hmem : C.fF φ ∈ FA := by
          by_contra hnm; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnm⟩)
        rw [hFA_walk_inc_zero φ hmem e, mul_zero]
      pot := pot'
      pot_edge := fun e => by
        change πG (C.pot (C.tgt e.1)) = πG (C.pot (C.src e.1)) * PresentedGroup.of (C.fE e.1)
        rw [C.pot_edge e.1, map_mul, hπG_of_notEA _ (of_decide_eq_true e.2)]
      essential := hess' }
  have hmult : ∀ ψ : FY', mult C' ψ = mult C ψ.1 := by
    intro ψ
    dsimp only [mult]
    refine Finset.card_nbij (fun φ : FX' => φ.1) ?_ ?_ ?_
    · intro φ hφ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hφ).2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro φ hφ
      have heq : C.fF φ = ψ.1 := (Finset.mem_filter.mp hφ).2
      exact ⟨⟨φ, heq ▸ ψ.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext heq⟩, rfl⟩
  have hsimpler : Simpler C' C := by
    apply simpler_of_level hd1 hdM
    · intro h _
      have hlen_eq_filt : lengthAt C' h =
          ∑ ψ ∈ (facesAt C h).filter (fun ψ => ψ ∉ FA), ((C.word ψ).filter fun p => decide (p.1 ∉ EA)).length := by
        dsimp only [lengthAt]
        refine Finset.sum_nbij (fun ψ : FY' => ψ.1) ?_ ?_ ?_ ?_
        · intro ψ hψ
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult ψ ▸ (Finset.mem_filter.mp hψ).2⟩, ψ.2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro ψ hψ
          have hmem := Finset.mem_filter.mp hψ
          exact ⟨⟨ψ, hmem.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmult _).symm ▸ (Finset.mem_filter.mp hmem.1).2⟩, rfl⟩
        · intro _ _; rfl
      have hlen_le : lengthAt C' h ≤ lengthAt C h := by
        rw [hlen_eq_filt]
        calc ∑ ψ ∈ (facesAt C h).filter (fun ψ => ψ ∉ FA), ((C.word ψ).filter fun p => decide (p.1 ∉ EA)).length
            ≤ ∑ ψ ∈ (facesAt C h).filter (fun ψ => ψ ∉ FA), (C.word ψ).length :=
              Finset.sum_le_sum fun ψ _ => List.length_filter_le _ _
          _ ≤ ∑ ψ ∈ facesAt C h, (C.word ψ).length :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      refine ⟨hlen_le, fun hleq => ?_⟩
      have hno_FA : ∀ ψ ∈ facesAt C h, ψ ∉ FA := by
        intro ψ hψ hmem
        have hpos : 0 < (C.word ψ).length := C.word_ne ψ
        have hsub : (facesAt C h).filter (fun ψ' => ψ' ∉ FA) ⊆ (facesAt C h).erase ψ := by
          intro ψ' hψ'
          have hm := Finset.mem_filter.mp hψ'
          exact Finset.mem_erase.mpr ⟨fun heq => hm.2 (heq ▸ hmem), hm.1⟩
        have h1 : lengthAt C' h ≤ ∑ ψ' ∈ (facesAt C h).erase ψ, (C.word ψ').length := by
          rw [hlen_eq_filt]
          exact (Finset.sum_le_sum fun ψ' _ => List.length_filter_le _ _).trans
            (Finset.sum_le_sum_of_subset hsub)
        have h2 : ∑ ψ' ∈ (facesAt C h).erase ψ, (C.word ψ').length + (C.word ψ).length = lengthAt C h :=
          Finset.sum_erase_add _ _ hψ
        omega
      have hno_EA : ∀ ψ ∈ facesAt C h, (C.word ψ).filter (fun p => decide (p.1 ∉ EA)) = C.word ψ := by
        intro ψ hψ
        have hfilt_eq : (facesAt C h).filter (fun ψ' => ψ' ∉ FA) = facesAt C h :=
          Finset.filter_true_of_mem hno_FA
        have hsum_eq : ∑ ψ' ∈ facesAt C h, ((C.word ψ').filter fun p => decide (p.1 ∉ EA)).length =
            ∑ ψ' ∈ facesAt C h, (C.word ψ').length :=
          calc ∑ ψ' ∈ facesAt C h, ((C.word ψ').filter fun p => decide (p.1 ∉ EA)).length
              = ∑ ψ' ∈ (facesAt C h).filter (fun ψ' => ψ' ∉ FA), ((C.word ψ').filter fun p => decide (p.1 ∉ EA)).length := by
                rw [hfilt_eq]
            _ = lengthAt C' h := hlen_eq_filt.symm
            _ = lengthAt C h := hleq
            _ = ∑ ψ' ∈ facesAt C h, (C.word ψ').length := rfl
        have hlen_eq : ((C.word ψ).filter fun p => decide (p.1 ∉ EA)).length = (C.word ψ).length := by
          by_contra hne
          have hlt_one : ((C.word ψ).filter fun p => decide (p.1 ∉ EA)).length < (C.word ψ).length :=
            lt_of_le_of_ne (List.length_filter_le _ _) hne
          have hlt_sum := Finset.sum_lt_sum (fun ψ' _ => List.length_filter_le _ _) ⟨ψ, hψ, hlt_one⟩
          omega
        exact List.filter_eq_self.mpr fun p hp => by
          by_contra hnot
          have hlt : ((C.word ψ).filter fun p => decide (p.1 ∉ EA)).length < (C.word ψ).length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨p, hp, by simpa using hnot⟩
          omega
      have hlet_sub : lettersAt C h ⊆ lettersAt C' h := by
        intro a ha
        obtain ⟨ψ, hψ, haψ⟩ := Finset.mem_biUnion.mp ha
        refine Finset.mem_biUnion.mpr ⟨⟨ψ, hno_FA ψ hψ⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmult _).symm ▸ (Finset.mem_filter.mp hψ).2⟩
        · change a ∈ wordLetters ((C.word ψ).filter fun p => decide (p.1 ∉ EA))
          rw [hno_EA ψ hψ]; exact haψ
      exact Finset.card_le_card hlet_sub
    · left
      obtain ⟨ψ₀, hψ₀⟩ := hFA_ne
      have hψ₀_d : ψ₀ ∈ facesAt C d := hFA_sub hψ₀
      have hpos : 0 < (C.word ψ₀).length := C.word_ne ψ₀
      have h1 : lengthAt C' d ≤ ∑ ψ ∈ (facesAt C d).erase ψ₀, (C.word ψ).length := by
        dsimp only [lengthAt]
        have hsum_eq : ∑ ψ ∈ facesAt C' d, (C'.word ψ).length =
            ∑ ψ ∈ (facesAt C d).filter (fun ψ => ψ ∉ FA), ((C.word ψ).filter fun p => decide (p.1 ∉ EA)).length := by
          refine Finset.sum_nbij (fun ψ : FY' => ψ.1) ?_ ?_ ?_ ?_
          · intro ψ hψ
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult ψ ▸ (Finset.mem_filter.mp hψ).2⟩, ψ.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro ψ hψ
            have hm := Finset.mem_filter.mp hψ
            exact ⟨⟨ψ, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmult _).symm ▸ (Finset.mem_filter.mp hm.1).2⟩, rfl⟩
          · intro _ _; rfl
        rw [hsum_eq]
        calc ∑ ψ ∈ (facesAt C d).filter (fun ψ => ψ ∉ FA), ((C.word ψ).filter fun p => decide (p.1 ∉ EA)).length
            ≤ ∑ ψ ∈ (facesAt C d).filter (fun ψ => ψ ∉ FA), (C.word ψ).length :=
              Finset.sum_le_sum fun ψ _ => List.length_filter_le _ _
          _ ≤ ∑ ψ ∈ (facesAt C d).erase ψ₀, (C.word ψ).length := by
              apply Finset.sum_le_sum_of_subset
              intro ψ hψ
              have hm := Finset.mem_filter.mp hψ
              exact Finset.mem_erase.mpr ⟨fun h => hm.2 (h ▸ hψ₀), hm.1⟩
      have h2 : ∑ ψ ∈ (facesAt C d).erase ψ₀, (C.word ψ).length + (C.word ψ₀).length = lengthAt C d :=
        Finset.sum_erase_add _ _ hψ₀_d
      omega
  exact hmin C' hsimpler

/-! ### Section 5: Move 2 — Whitehead Automorphism (Lemma 4.2 & Corollary 4.3) -/

/-- A turn `{d₁, d₂}` occurs in word `w` at cyclic position `k`. -/
def hasTurnInWord (w : List (ℕ × Bool)) (d₁ d₂ : ℕ × Bool) : Prop :=
  ∃ (h : 0 < w.length) (k : Fin w.length),
    let x := exitDart (w[k])
    let y := enterDart (w[(k.1 + 1) % w.length]'(Nat.mod_lt _ h))
    (x = d₁ ∧ y = d₂) ∨ (x = d₂ ∧ y = d₁)

/-- A turn `{d₁, d₂}` occurs at level `d` (in some face of `facesAt C d`). -/
def hasTurnAt (C : Counterexample) (d : ℕ) (d₁ d₂ : ℕ × Bool) : Prop :=
  ∃ ψ ∈ facesAt C d, hasTurnInWord (C.word ψ) d₁ d₂

/-- Finite set of darts appearing at level `1` (the vertex set of the nested turn graphs `Γ_d`). -/
abbrev Darts1 (C : Counterexample) : Type :=
  {x : ℕ × Bool // x.1 ∈ lettersAt C 1}

instance (C : Counterexample) : Fintype (Darts1 C) :=
  Fintype.ofEquiv (lettersAt C 1 × Bool)
    { toFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      invFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

instance (C : Counterexample) : DecidableEq (Darts1 C) :=
  fun a b => Subtype.instDecidableEq a b

/-- The level-`d` turn graph `Γ_d` on `Darts1 C`: two distinct darts are adjacent iff
they form a turn in some face of `facesAt C d`. -/
def turnGraph (C : Counterexample) (d : ℕ) : SimpleGraph (Darts1 C) where
  Adj u v := u ≠ v ∧ hasTurnAt C d u.1 v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ ⟨hψ, hpos, k, hor⟩ => ⟨hψ, hpos, k, hor.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma turnGraph_antitone (C : Counterexample) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    turnGraph C d₂ ≤ turnGraph C d₁ := by
  intro u v huv
  exact ⟨huv.1, huv.2.imp fun _ ⟨hψ, ht⟩ => ⟨facesAt_antitone C h hψ, ht⟩⟩

/-- Helper element `t_elt` for the Whitehead involution at dart `(a, s_i)`. -/
private def whTElt (a : ℕ) (s_i : Bool) : FreeGroup ℕ :=
  if s_i then (FreeGroup.of a)⁻¹ else FreeGroup.of a

/-- Helper element `u(b) = if b then t_elt else 1`. -/
private def whU (a : ℕ) (s_i : Bool) (b : Bool) : FreeGroup ℕ :=
  if b then whTElt a s_i else 1

/-- The algebraic Whitehead involution `β : FreeGroup ℕ →* FreeGroup ℕ` for `(a, s_i)` and
cut indicator `P : ℕ × Bool → Bool` with `P (a, s_i) = false`, `P (a, !s_i) = true`. -/
private def whAut (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool) : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun x =>
    if x = a then (FreeGroup.of a)⁻¹
    else whU a s_i (P (x, false)) * FreeGroup.of x * (whU a s_i (P (x, true)))⁻¹

private lemma whAut_tElt (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool) :
    whAut a s_i P (whTElt a s_i) = (whTElt a s_i)⁻¹ := by
  cases s_i <;> simp [whAut, whTElt]

private lemma whAut_u (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool) (b : Bool) :
    whAut a s_i P (whU a s_i b) = (whU a s_i b)⁻¹ := by
  cases b
  · simp [whU]
  · simpa [whU] using whAut_tElt a s_i P

private lemma whAut_invol (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool) (w : FreeGroup ℕ) :
    whAut a s_i P (whAut a s_i P w) = w := by
  have hcomp : (whAut a s_i P).comp (whAut a s_i P) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    have hstep : whAut a s_i P (FreeGroup.of x) =
        if x = a then (FreeGroup.of a)⁻¹
        else whU a s_i (P (x, false)) * FreeGroup.of x * (whU a s_i (P (x, true)))⁻¹ := by
      simp [whAut]
    rw [hstep]
    by_cases hx : x = a
    · subst hx; simp [whAut]
    · simp only [if_neg hx, map_mul, map_inv, whAut_u]
      have hof : whAut a s_i P (FreeGroup.of x) =
          whU a s_i (P (x, false)) * FreeGroup.of x * (whU a s_i (P (x, true)))⁻¹ := by
        simp [whAut, hx]
      rw [hof]
      group
  exact DFunLike.congr_fun hcomp w

private lemma whAut_term_identity (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool)
    (hPi : P (a, s_i) = false) (hPj : P (a, !s_i) = true) (p : ℕ × Bool) :
    whU a s_i (P (enterDart p)) * (if p.1 = a then (1 : FreeGroup ℕ) else FreeGroup.mk [p]) *
      (whU a s_i (P (exitDart p)))⁻¹ = whAut a s_i P (FreeGroup.mk [p]) := by
  rcases p with ⟨x, b⟩
  by_cases hx : x = a
  · subst hx
    cases s_i
    · simp only [Bool.not_false] at hPj
      cases b <;>
        simp [enterDart, exitDart, hPi, hPj, whU, whTElt, whAut, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    · simp only [Bool.not_true] at hPj
      cases b <;>
        simp [enterDart, exitDart, hPi, hPj, whU, whTElt, whAut, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · cases b
    · have hinv : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [hinv, map_inv]
      simp only [if_neg hx, enterDart, exitDart, Bool.not_false]
      have hof : whAut a s_i P (FreeGroup.of x) =
          whU a s_i (P (x, false)) * FreeGroup.of x * (whU a s_i (P (x, true)))⁻¹ := by
        simp [whAut, hx]
      rw [hof]; group
    · have hof_mk : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
      rw [hof_mk]
      simp only [if_neg hx, enterDart, exitDart, Bool.not_true]
      simp [whAut, hx]

/-- Bridge word between two consecutive darts across the cut `P`. -/
private def whBridgeWord (a : ℕ) (s_i : Bool) (b₁ b₂ : Bool) : List (ℕ × Bool) :=
  if b₁ = b₂ then []
  else if b₂ then [(a, !s_i)]
  else [(a, s_i)]

private lemma whBridgeWord_mk (a : ℕ) (s_i : Bool) (b₁ b₂ : Bool) :
    FreeGroup.mk (whBridgeWord a s_i b₁ b₂) = (whU a s_i b₁)⁻¹ * whU a s_i b₂ := by
  by_cases h : b₁ = b₂
  · subst h
    simp only [whBridgeWord, ↓reduceIte, inv_mul_cancel]; rfl
  · cases b₁ <;> cases b₂
    · exact (h rfl).elim
    · cases s_i <;> simp [whBridgeWord, whU, whTElt, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    · cases s_i <;> simp [whBridgeWord, whU, whTElt, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    · exact (h rfl).elim

/-- Word rewrite under the Whitehead move for `(a, s_i, P)`. -/
private def whWord (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool) (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  if h : 0 < w.length then
    (List.finRange w.length).flatMap fun k =>
      let p := w[k]
      let q := w[(k.1 + 1) % w.length]'(Nat.mod_lt _ h)
      (if p.1 = a then [] else [p]) ++ whBridgeWord a s_i (P (exitDart p)) (P (enterDart q))
  else []

private lemma whWord_eval (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool)
    (hPi : P (a, s_i) = false) (hPj : P (a, !s_i) = true)
    (w : List (ℕ × Bool)) (hw : 0 < w.length) :
    FreeGroup.mk (whWord a s_i P w) =
    (whU a s_i (P (enterDart (w[0]'hw))))⁻¹ * whAut a s_i P (FreeGroup.mk w) *
      whU a s_i (P (enterDart (w[0]'hw))) := by
  let L := w.length
  let piece : Fin L → List (ℕ × Bool) := fun k =>
    let p := w[k]
    let q := w[(k.1 + 1) % L]'(Nat.mod_lt _ hw)
    (if p.1 = a then [] else [p]) ++ whBridgeWord a s_i (P (exitDart p)) (P (enterDart q))
  have hwh_eq : whWord a s_i P w = (List.finRange L).flatMap piece := by
    simp only [whWord, dif_pos hw, L, piece]
  have hpiece_mk : ∀ k : Fin L,
      FreeGroup.mk (piece k) =
      (whU a s_i (P (enterDart (w[k]))))⁻¹ * whAut a s_i P (FreeGroup.mk [w[k]]) *
        whU a s_i (P (enterDart (w[(k.1 + 1) % L]'(Nat.mod_lt _ hw)))) := by
    intro k
    dsimp only [piece]
    have hmul : FreeGroup.mk ((if (w[k]).1 = a then [] else [w[k]]) ++
        whBridgeWord a s_i (P (exitDart (w[k]))) (P (enterDart (w[(k.1 + 1) % L]'(Nat.mod_lt _ hw))))) =
        FreeGroup.mk (if (w[k]).1 = a then [] else [w[k]]) *
        FreeGroup.mk (whBridgeWord a s_i (P (exitDart (w[k]))) (P (enterDart (w[(k.1 + 1) % L]'(Nat.mod_lt _ hw))))) := rfl
    rw [hmul, whBridgeWord_mk]
    have hterm : FreeGroup.mk (if (w[k]).1 = a then [] else [w[k]]) =
        if (w[k]).1 = a then (1 : FreeGroup ℕ) else FreeGroup.mk [w[k]] := by
      split_ifs <;> rfl
    rw [hterm]
    have hid := whAut_term_identity a s_i P hPi hPj (w[k])
    rw [← hid]; group
  have hpref : ∀ m : ℕ, (hm : m ≤ L) →
      FreeGroup.mk (((List.finRange L).take m).flatMap piece) =
      if hm0 : m = 0 then (1 : FreeGroup ℕ)
      else (whU a s_i (P (enterDart (w[0]'hw))))⁻¹ * whAut a s_i P (FreeGroup.mk (w.take m)) *
        whU a s_i (P (enterDart (w[m % L]'(Nat.mod_lt _ hw)))) := by
    intro m
    induction m with
    | zero => intro _; simp; rfl
    | succ m ih =>
      intro hm
      have htake_fin : (List.finRange L).take (m + 1) = (List.finRange L).take m ++ [⟨m, hm⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      have htake_w : w.take (m + 1) = w.take m ++ [w[m]'hm] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm]; rfl
      rw [htake_fin, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hmul : FreeGroup.mk (((List.finRange L).take m).flatMap piece ++ piece ⟨m, hm⟩) =
          FreeGroup.mk (((List.finRange L).take m).flatMap piece) * FreeGroup.mk (piece ⟨m, hm⟩) := rfl
      rw [hmul, ih (by omega), hpiece_mk ⟨m, hm⟩, htake_w]
      have hmul_w : FreeGroup.mk (w.take m ++ [w[m]'hm]) =
          FreeGroup.mk (w.take m) * FreeGroup.mk [w[m]'hm] := rfl
      rw [hmul_w, map_mul]
      simp only [Nat.succ_ne_zero, ↓reduceDIte]
      by_cases hm0 : m = 0
      · subst hm0; simp; rfl
      · simp only [dif_neg hm0, Fin.getElem_fin, Nat.mod_eq_of_lt hm]
        group
  have hfull := hpref L le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le le_rfl, dif_neg (by omega)] at hfull
  simp only [Nat.mod_self] at hfull
  rw [hwh_eq, hfull]

private lemma whitehead_ambient (C : Counterexample) (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool)
    (hPi : P (a, s_i) = false) (hPj : P (a, !s_i) = true) :
    ∃ amb' : AmbientPres,
      ∃ (rel' : C.FY → amb'.R),
        Function.Injective rel' ∧
        (∀ ψ : C.FY, FreeGroup.mk (whWord a s_i P (C.word ψ)) = (rel' ψ).1) ∧
        (∀ ψ : C.FY, (rel' ψ).1 =
          (whU a s_i (P (enterDart ((C.word ψ)[0]'(C.word_ne ψ)))))⁻¹ *
            whAut a s_i P (C.rel ψ).1 *
            whU a s_i (P (enterDart ((C.word ψ)[0]'(C.word_ne ψ))))) := by
  classical
  let β := whAut a s_i P
  let uOf : C.amb.R → FreeGroup ℕ := fun r =>
    if h : ∃ ψ : C.FY, C.rel ψ = r then
      whU a s_i (P (enterDart ((C.word (Classical.choose h))[0]'(C.word_ne _))))
    else 1
  let conjR : C.amb.R → FreeGroup ℕ := fun r => (uOf r)⁻¹ * β r.1 * uOf r
  let R' : Set (FreeGroup ℕ) := Set.range conjR
  let β_ab : FreeAbelianGroup ℕ →+ FreeAbelianGroup ℕ :=
    FreeAbelianGroup.lift fun n => (abℕ (β (FreeGroup.of n))).toAdd
  have hab_β : ∀ w : FreeGroup ℕ, (abℕ (β w)).toAdd = β_ab (abℕ w).toAdd := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp [abℕ]
    | of n => simp [abℕ, β_ab]
    | inv_of n => simp [abℕ, β_ab]
    | mul x y hx hy => simp [abℕ, hx, hy]
  have hβ_ab_invol : ∀ v : FreeAbelianGroup ℕ, β_ab (β_ab v) = v := by
    intro v
    induction v using FreeAbelianGroup.induction_on with
    | zero => simp
    | of n =>
      have h1 : β_ab (FreeAbelianGroup.of n) = (abℕ (β (FreeGroup.of n))).toAdd := by simp [β_ab]
      rw [h1, ← hab_β, whAut_invol]; simp [abℕ]
    | neg x hx => simp [hx]
    | add x y hx hy => simp [hx, hy]
  have hβ_ab_inj : Function.Injective β_ab :=
    Function.LeftInverse.injective hβ_ab_invol
  have hab_conjR : ∀ r : C.amb.R, (abℕ (conjR r)).toAdd = β_ab (abℕ r.1).toAdd := by
    intro r
    simp only [conjR, map_mul, map_inv, toAdd_mul, toAdd_inv]
    rw [hab_β]; abel
  have hconjR_inj : Function.Injective conjR := by
    intro r₁ r₂ heq
    have h1 : (abℕ (conjR r₁)).toAdd = (abℕ (conjR r₂)).toAdd := congrArg (fun z => (abℕ z).toAdd) heq
    rw [hab_conjR, hab_conjR] at h1
    have h2 : abMap C.amb.R (FreeAbelianGroup.of r₁) = abMap C.amb.R (FreeAbelianGroup.of r₂) := by
      simpa [abMap] using hβ_ab_inj h1
    exact FreeAbelianGroup.of_injective (C.amb.hR_ab h2)
  have hR'_top : Subgroup.normalClosure R' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem : β x ∈ Subgroup.normalClosure C.amb.R := by rw [C.amb.hR_top]; trivial
    have hle : Subgroup.normalClosure C.amb.R ≤ (Subgroup.normalClosure R').comap β := by
      apply Subgroup.normalClosure_le_normal
      intro r hr
      change β r ∈ Subgroup.normalClosure R'
      have hcr : conjR ⟨r, hr⟩ ∈ Subgroup.normalClosure R' :=
        Subgroup.subset_normalClosure ⟨⟨r, hr⟩, rfl⟩
      have heq : β r = uOf ⟨r, hr⟩ * conjR ⟨r, hr⟩ * (uOf ⟨r, hr⟩)⁻¹ := by
        simp only [conjR]; group
      rw [heq]
      exact Subgroup.Normal.conj_mem inferInstance _ hcr _
    have hx' : β (β x) ∈ Subgroup.normalClosure R' := hle hmem
    rwa [whAut_invol] at hx'
  have hR'_ab : Function.Injective (abMap R') := by
    let eR : C.amb.R ≃ R' := Equiv.ofBijective (fun r => ⟨conjR r, ⟨r, rfl⟩⟩)
      ⟨fun a b h => hconjR_inj (congrArg Subtype.val h), fun ⟨_, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
    have hcomp : (abMap R').comp (FreeAbelianGroup.map eR) = β_ab.comp (abMap C.amb.R) := by
      apply AddMonoidHom.ext
      intro z
      induction z using FreeAbelianGroup.induction_on with
      | zero => simp
      | of r =>
        simp only [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply, abMap,
          FreeAbelianGroup.lift_apply_of, eR]
        exact hab_conjR r
      | neg x hx => rw [map_neg, map_neg, hx]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hmap_surj : Function.Surjective (FreeAbelianGroup.map eR) := by
      intro y
      refine ⟨FreeAbelianGroup.map eR.symm y, ?_⟩
      induction y using FreeAbelianGroup.induction_on with
      | zero => simp
      | of z => simp
      | neg _ _ => simp
      | add x y hx hy => simp [hx, hy]
    intro y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := hmap_surj y₁
    obtain ⟨x₂, rfl⟩ := hmap_surj y₂
    have h1 : β_ab (abMap C.amb.R x₁) = β_ab (abMap C.amb.R x₂) := by
      have hc1 := DFunLike.congr_fun hcomp x₁
      have hc2 := DFunLike.congr_fun hcomp x₂
      simp only [AddMonoidHom.comp_apply] at hc1 hc2
      rw [← hc1, ← hc2, hy]
    exact congrArg (FreeAbelianGroup.map eR) (C.amb.hR_ab (hβ_ab_inj h1))
  let amb' : AmbientPres := ⟨R', hR'_top, hR'_ab⟩
  let rel' : C.FY → amb'.R := fun ψ => ⟨conjR (C.rel ψ), ⟨C.rel ψ, rfl⟩⟩
  have huOf_ψ : ∀ ψ : C.FY, uOf (C.rel ψ) = whU a s_i (P (enterDart ((C.word ψ)[0]'(C.word_ne ψ)))) := by
    intro ψ
    have hex : ∃ ψ' : C.FY, C.rel ψ' = C.rel ψ := ⟨ψ, rfl⟩
    simp only [uOf, dif_pos hex]
    have hch : Classical.choose hex = ψ := C.rel_inj (Classical.choose_spec hex)
    generalize Classical.choose hex = ψ' at hch
    subst hch; rfl
  refine ⟨amb', rel', fun a b h => C.rel_inj (hconjR_inj (congrArg Subtype.val h)), ?_, ?_⟩
  · intro ψ
    rw [whWord_eval a s_i P hPi hPj (C.word ψ) (C.word_ne ψ), C.word_eval ψ]
    change _ = conjR (C.rel ψ)
    simp only [conjR, huOf_ψ, β]
  · intro ψ
    change conjR (C.rel ψ) = _
    simp only [conjR, huOf_ψ, β]

/-- Every closed walk has zero 1-boundary over `ℤ`. -/
private lemma closedWalk_bdry_zero_int {VX EX : Type} [Fintype EX] [DecidableEq VX] [DecidableEq EX]
    (src tgt : EX → VX) (w : List (EX × Bool)) (hw : IsClosedWalk src tgt w) (v : VX) :
    ∑ e : EX, walkInc w e * ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then 1 else 0)) = 0 := by
  have hlist : ∀ l : List (EX × Bool),
      ∑ e : EX, walkInc l e * ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then 1 else 0)) =
      (l.map fun p => (if stepEnd src tgt p = v then (1 : ℤ) else 0) - (if stepStart src tgt p = v then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => simp [walkInc]
    | cons p t ih =>
      simp only [walkInc_cons, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
      congr 1
      have hsingle : ∑ e : EX, (if p.1 = e then (if p.2 then (1 : ℤ) else -1) else 0) *
          ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then 1 else 0)) =
          (if p.2 then (1 : ℤ) else -1) * ((if tgt p.1 = v then (1 : ℤ) else 0) - (if src p.1 = v then 1 else 0)) := by
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro e _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsingle]
      rcases p with ⟨e₀, b⟩
      cases b <;> simp [stepStart, stepEnd]
  rw [hlist w]
  have hxs : ∀ (xs : List ℤ), xs.sum = ∑ i : Fin xs.length, xs[i] := by
    intro xs
    have h1 : xs = (List.finRange xs.length).map fun i => xs[i] := by
      apply List.ext_getElem (by simp); intro i _ _; simp
    conv_lhs => rw [h1]
    rw [Fin.sum_univ_def]
  rw [hxs]
  have hlen : (w.map fun p => (if stepEnd src tgt p = v then (1 : ℤ) else 0) - (if stepStart src tgt p = v then 1 else 0)).length = w.length :=
    List.length_map _
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin w.length =>
    (if stepEnd src tgt (w[i]) = v then (1 : ℤ) else 0) - (if stepStart src tgt (w[i]) = v then 1 else 0))
    (fun i => by simp [finCongr, List.getElem_map]; rfl)]
  rw [Finset.sum_sub_distrib]
  let cyc : Fin w.length ≃ Fin w.length :=
    { toFun := fun i => ⟨(i.1 + 1) % w.length, Nat.mod_lt _ hw.1⟩
      invFun := fun i => ⟨(i.1 + w.length - 1) % w.length, Nat.mod_lt _ hw.1⟩
      left_inv := fun i => by
        ext; dsimp only
        by_cases h : i.1 + 1 < w.length
        · rw [Nat.mod_eq_of_lt h]
          have : i.1 + 1 + w.length - 1 = i.1 + w.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have hi : i.1 + 1 = w.length := by omega
          rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun i => by
        ext; dsimp only
        by_cases h : i.1 = 0
        · rw [h, zero_add]
          have hlt : w.length - 1 < w.length := by have := hw.1; omega
          rw [Nat.mod_eq_of_lt hlt]
          have hadd : w.length - 1 + 1 = w.length := by have := hw.1; omega
          rw [hadd, Nat.mod_self]
        · have h1 : (i.1 + w.length - 1) % w.length = i.1 - 1 := by
            have : i.1 + w.length - 1 = (i.1 - 1) + w.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : i.1 - 1 + 1 = i.1 := by omega
          rw [this, Nat.mod_eq_of_lt i.2] }
  have heq : ∑ i : Fin w.length, (if stepEnd src tgt (w[i]) = v then (1 : ℤ) else 0) =
      ∑ i : Fin w.length, (if stepStart src tgt (w[i]) = v then (1 : ℤ) else 0) := by
    refine Fintype.sum_equiv cyc _ _ fun i => ?_
    simp only [cyc, Equiv.coe_fn_mk, Fin.getElem_fin]
    have hcl := hw.2 i
    simp only [Fin.getElem_fin] at hcl
    simp only [hcl]
  rw [heq, sub_self]

/-- Every closed walk has zero 1-boundary over `ℚ`. -/
private lemma closedWalk_bdry_zero_rat {VX EX : Type} [Fintype EX] [DecidableEq VX] [DecidableEq EX]
    (src tgt : EX → VX) (w : List (EX × Bool)) (hw : IsClosedWalk src tgt w) (v : VX) :
    ∑ e : EX, (walkInc w e : ℚ) * ((if tgt e = v then (1 : ℚ) else 0) - (if src e = v then 1 else 0)) = 0 := by
  have hz := closedWalk_bdry_zero_int src tgt w hw v
  have hcast : (∑ e : EX, (walkInc w e : ℚ) * ((if tgt e = v then (1 : ℚ) else 0) - (if src e = v then 1 else 0))) =
      ((∑ e : EX, walkInc w e * ((if tgt e = v then (1 : ℤ) else 0) - (if src e = v then 1 else 0)) : ℤ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hcast, hz, Int.cast_zero]

/-- Flattening a cyclic sequence of nonempty connecting walk pieces yields a closed walk
whose first step equals the first step of piece `0`. -/
private lemma closedWalk_flatMap {VX EX : Type} (src tgt : EX → VX) {L : ℕ} (hL : 0 < L)
    (piece : Fin L → List (EX × Bool))
    (hne : ∀ k : Fin L, 0 < (piece k).length)
    (hstep : ∀ (k : Fin L) (i : ℕ) (hi : i + 1 < (piece k).length),
      stepEnd src tgt ((piece k)[i]'(by omega)) = stepStart src tgt ((piece k)[i + 1]'hi))
    (hlink : ∀ k : Fin L,
      stepEnd src tgt ((piece k)[(piece k).length - 1]'(by have := hne k; omega)) =
      stepStart src tgt ((piece ⟨(k.1 + 1) % L, Nat.mod_lt _ hL⟩)[0]'(hne _))) :
    let W := (List.finRange L).flatMap piece
    ∃ hpos : 0 < W.length,
      IsClosedWalk src tgt W ∧
      W[0]'hpos = (piece ⟨0, hL⟩)[0]'(hne ⟨0, hL⟩) := by
  intro W
  have haux : ∀ (l : List (Fin L)),
      (∀ i : ℕ, (hi : i + 1 < l.length) →
        stepEnd src tgt ((piece (l[i]'(by omega)))[(piece (l[i]'(by omega))).length - 1]'(by have := hne (l[i]'(by omega)); omega)) =
        stepStart src tgt ((piece (l[i + 1]'hi))[0]'(hne (l[i + 1]'hi)))) →
      let F := l.flatMap piece
      (∀ i : ℕ, (hi : i + 1 < F.length) →
        stepEnd src tgt (F[i]'(by omega)) = stepStart src tgt (F[i + 1]'hi)) ∧
      (∀ (hl : 0 < l.length),
        ∃ hF : 0 < F.length,
          F[0]'hF = (piece (l[0]'hl))[0]'(hne (l[0]'hl)) ∧
          F[F.length - 1]'(by omega) = (piece (l[l.length - 1]'(by omega)))[(piece (l[l.length - 1]'(by omega))).length - 1]'(by have := hne (l[l.length - 1]'(by omega)); omega)) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨fun i hi => by simp at hi, fun hl => by simp at hl⟩
    | cons k t ih =>
      intro hconn
      have hconn_t : ∀ i : ℕ, (hi : i + 1 < t.length) →
          stepEnd src tgt ((piece (t[i]'(by omega)))[(piece (t[i]'(by omega))).length - 1]'(by have := hne (t[i]'(by omega)); omega)) =
          stepStart src tgt ((piece (t[i + 1]'hi))[0]'(hne (t[i + 1]'hi))) := fun i hi =>
        hconn (i + 1) (by simpa using Nat.succ_lt_succ hi)
      obtain ⟨ih_walk, ih_ends⟩ := ih hconn_t
      simp only [List.flatMap_cons]
      have hk_pos : 0 < (piece k).length := hne k
      have happ_len : (piece k ++ t.flatMap piece).length = (piece k).length + (t.flatMap piece).length :=
        List.length_append
      have happ_pos : 0 < (piece k ++ t.flatMap piece).length := by omega
      refine ⟨?_, fun _ => ⟨happ_pos, ?_, ?_⟩⟩
      · intro i hi
        by_cases h1 : i + 1 < (piece k).length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          exact hstep k i h1
        · by_cases h2 : i < (piece k).length
          · have hi_eq : i = (piece k).length - 1 := by omega
            have ht_ne : t ≠ [] := by
              intro hnil; subst hnil; simp at hi; omega
            have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht_ne
            obtain ⟨htF_pos, htF_0, _⟩ := ih_ends ht_pos
            rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
            have hidx : i + 1 - (piece k).length = 0 := by omega
            simp only [hidx]
            rw [htF_0]
            simp only [hi_eq]
            exact hconn 0 (by simp; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hidx : i + 1 - (piece k).length = (i - (piece k).length) + 1 := by omega
            simp only [hidx]
            exact ih_walk (i - (piece k).length) (by omega)
      · rw [List.getElem_append_left hk_pos]; rfl
      · by_cases ht : t = []
        · subst ht; simp
        · have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht
          obtain ⟨htF_pos, _, htF_last⟩ := ih_ends ht_pos
          rw [List.getElem_append_right (by omega)]
          have hidx1 : (piece k ++ t.flatMap piece).length - 1 - (piece k).length = (t.flatMap piece).length - 1 := by
            omega
          have hidx2 : (k :: t).length - 1 = (t.length - 1) + 1 := by simp; omega
          simp only [hidx1, hidx2, List.getElem_cons_succ]
          exact htF_last
  have hconn_fr : ∀ i : ℕ, (hi : i + 1 < (List.finRange L).length) →
      stepEnd src tgt ((piece ((List.finRange L)[i]'(by omega)))[(piece ((List.finRange L)[i]'(by omega))).length - 1]'(by have := hne ((List.finRange L)[i]'(by omega)); omega)) =
      stepStart src tgt ((piece ((List.finRange L)[i + 1]'hi))[0]'(hne ((List.finRange L)[i + 1]'hi))) := by
    intro i hi
    simp only [List.length_finRange] at hi
    have hget1 : (List.finRange L)[i]'(by simp; omega) = ⟨i, by omega⟩ := by simp
    have hget2 : (List.finRange L)[i + 1]'(by simp; omega) = ⟨i + 1, hi⟩ := by simp
    simp only [hget1, hget2]
    have hlk := hlink ⟨i, by omega⟩
    have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt hi
    simpa [hmod] using hlk
  obtain ⟨hW_walk, hW_ends⟩ := haux (List.finRange L) hconn_fr
  obtain ⟨hW_pos, hW_0, hW_last⟩ := hW_ends (by simp [hL])
  have h0_eq : (List.finRange L)[0]'(by simp [hL]) = ⟨0, hL⟩ := by simp
  have hlast_eq : (List.finRange L)[(List.finRange L).length - 1]'(by simp [hL]) = ⟨L - 1, by omega⟩ := by simp
  rw [h0_eq] at hW_0
  simp only [hlast_eq] at hW_last
  refine ⟨hW_pos, ⟨hW_pos, fun i => ?_⟩, hW_0⟩
  by_cases hlast : i.1 + 1 < W.length
  · have hmod : (i.1 + 1) % W.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
    simp only [Fin.getElem_fin, hmod]
    exact hW_walk i.1 hlast
  · have hi_eq : i.1 = W.length - 1 := by omega
    have hmod : (W.length - 1 + 1) % W.length = 0 := by
      have : W.length - 1 + 1 = W.length := by omega
      rw [this, Nat.mod_self]
    simp only [Fin.getElem_fin, hi_eq, hmod]
    rw [hW_last, hW_0]
    have hlk := hlink ⟨L - 1, by omega⟩
    have hmodL : (L - 1 + 1) % L = 0 := by
      have : L - 1 + 1 = L := by omega
      rw [this, Nat.mod_self]
    simpa [hmodL] using hlk

/-- Construct the new `Counterexample` obtained by the Whitehead move `(a, s_i, P)`. -/
private lemma whitehead_counterexample (C : Counterexample) (a : ℕ) (s_i : Bool)
    (P : ℕ × Bool → Bool) (hPi : P (a, s_i) = false) (hPj : P (a, !s_i) = true) :
    ∃ C' : Counterexample,
      ∃ eFY : C'.FY ≃ C.FY,
        (∀ ψ : C'.FY, C'.word ψ = whWord a s_i P (C.word (eFY ψ))) ∧
        (∀ ψ : C'.FY, mult C' ψ = mult C (eFY ψ)) := by
  classical
  obtain ⟨amb', rel', hrel'_inj, hword'_eval, hrel'_conj⟩ :=
    whitehead_ambient C a s_i P hPi hPj
  let word' : C.FY → List (ℕ × Bool) := fun ψ => whWord a s_i P (C.word ψ)
  have hword'_ne : ∀ ψ : C.FY, 0 < (word' ψ).length := by
    intro ψ
    by_contra h0
    have hnil : word' ψ = [] := List.eq_nil_of_length_eq_zero (by omega)
    dsimp only [word'] at hnil
    have h1 : (rel' ψ).1 = 1 := by rw [← hword'_eval ψ, hnil]; rfl
    exact amb'.one_not_mem (h1 ▸ (rel' ψ).2)
  -- Step 1: Split every vertex v into (v, false) and (v, true) joined by edge Sum.inr v
  let Vhat := C.VX × Bool
  let Ehat := C.EX ⊕ C.VX
  let srchat : Ehat → Vhat := Sum.elim (fun e => (C.src e, P (C.fE e, false))) (fun v => (v, s_i))
  let tgthat : Ehat → Vhat := Sum.elim (fun e => (C.tgt e, P (C.fE e, true))) (fun v => (v, !s_i))
  let fEhat : Ehat → ℕ := Sum.elim C.fE (fun _ => a)
  let bridgeStep : C.VX → Bool → Bool → List (Ehat × Bool) := fun v b₁ b₂ =>
    if b₁ = b₂ then []
    else if b₂ then [(Sum.inr v, !s_i)]
    else [(Sum.inr v, s_i)]
  have hstepStart_inl : ∀ (e : C.EX) (b : Bool),
      stepStart srchat tgthat (Sum.inl e, b) = (stepStart C.src C.tgt (e, b), P (enterDart (C.fE e, b))) := by
    intro e b; cases b <;> rfl
  have hstepEnd_inl : ∀ (e : C.EX) (b : Bool),
      stepEnd srchat tgthat (Sum.inl e, b) = (stepEnd C.src C.tgt (e, b), P (exitDart (C.fE e, b))) := by
    intro e b; cases b <;> rfl
  have hstepStart_inr_not : ∀ v : C.VX, stepStart srchat tgthat (Sum.inr v, !s_i) = (v, false) := by
    intro v; cases s_i <;> rfl
  have hstepEnd_inr_not : ∀ v : C.VX, stepEnd srchat tgthat (Sum.inr v, !s_i) = (v, true) := by
    intro v; cases s_i <;> rfl
  have hstepStart_inr : ∀ v : C.VX, stepStart srchat tgthat (Sum.inr v, s_i) = (v, true) := by
    intro v; cases s_i <;> rfl
  have hstepEnd_inr : ∀ v : C.VX, stepEnd srchat tgthat (Sum.inr v, s_i) = (v, false) := by
    intro v; cases s_i <;> rfl
  let splitPiece : ∀ (φ : C.FX), Fin (C.walk φ).length → List (Ehat × Bool) := fun φ k =>
    let w := C.walk φ
    let p := w[k]
    let q := w[(k.1 + 1) % w.length]'(Nat.mod_lt _ (C.walk_closed φ).1)
    (Sum.inl p.1, p.2) ::
      bridgeStep (stepEnd C.src C.tgt p)
        (P (exitDart (C.fE p.1, p.2)))
        (P (enterDart (C.fE q.1, q.2)))
  let splitWalk : C.FX → List (Ehat × Bool) := fun φ =>
    (List.finRange (C.walk φ).length).flatMap (splitPiece φ)
  have hpiece_step_aux : ∀ (e : C.EX) (b : Bool) (b1 b2 : Bool)
      (hb1 : P (exitDart (C.fE e, b)) = b1) (i : ℕ)
      (hi : i + 1 < ((Sum.inl e, b) :: bridgeStep (stepEnd C.src C.tgt (e, b)) b1 b2).length),
      stepEnd srchat tgthat (((Sum.inl e, b) :: bridgeStep (stepEnd C.src C.tgt (e, b)) b1 b2)[i]'(by omega)) =
      stepStart srchat tgthat (((Sum.inl e, b) :: bridgeStep (stepEnd C.src C.tgt (e, b)) b1 b2)[i + 1]'hi) := by
    intro e b b1 b2 hb1 i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, hstepEnd_inl, hb1]
      cases b1 <;> cases b2
      · simp [bridgeStep] at hi
      · simp [bridgeStep, hstepStart_inr_not]
      · simp [bridgeStep, hstepStart_inr]
      · simp [bridgeStep] at hi
    | succ i =>
      simp only [bridgeStep] at hi
      split_ifs at hi <;> simp at hi
  have hpiece_last_aux : ∀ (e : C.EX) (b : Bool) (b1 b2 : Bool)
      (hb1 : P (exitDart (C.fE e, b)) = b1),
      let l := (Sum.inl e, b) :: bridgeStep (stepEnd C.src C.tgt (e, b)) b1 b2
      stepEnd srchat tgthat (l[l.length - 1]'(by simp [l])) = (stepEnd C.src C.tgt (e, b), b2) := by
    intro e b b1 b2 hb1
    dsimp only
    cases b1 <;> cases b2
    · simp [bridgeStep, hstepEnd_inl, hb1]
    · simp [bridgeStep, hstepEnd_inr_not]
    · simp [bridgeStep, hstepEnd_inr]
    · simp [bridgeStep, hstepEnd_inl, hb1]
  have hsplit_closed_and_0 : ∀ φ : C.FX,
      ∃ hpos : 0 < (splitWalk φ).length,
        IsClosedWalk srchat tgthat (splitWalk φ) ∧
        (splitWalk φ)[0]'hpos = (Sum.inl ((C.walk φ)[0]'(C.walk_closed φ).1).1, ((C.walk φ)[0]'(C.walk_closed φ).1).2) := by
    intro φ
    have hcl := closedWalk_flatMap srchat tgthat (C.walk_closed φ).1 (splitPiece φ)
      (fun k => by simp [splitPiece])
      (fun k i hi => hpiece_step_aux ((C.walk φ)[k]).1 ((C.walk φ)[k]).2 _ _ rfl i hi)
      (fun k => by
        have hlast := hpiece_last_aux ((C.walk φ)[k]).1 ((C.walk φ)[k]).2 _
          (P (enterDart (C.fE ((C.walk φ)[(k.1 + 1) % (C.walk φ).length]'(Nat.mod_lt _ (C.walk_closed φ).1)).1,
            ((C.walk φ)[(k.1 + 1) % (C.walk φ).length]'(Nat.mod_lt _ (C.walk_closed φ).1)).2))) rfl
        dsimp only [splitPiece]
        rw [hlast, List.getElem_cons_zero, hstepStart_inl]
        have hlink_orig := (C.walk_closed φ).2 k
        simp only [Fin.getElem_fin] at hlink_orig ⊢
        rw [hlink_orig])
    obtain ⟨hpos, hcw, h0⟩ := hcl
    refine ⟨hpos, hcw, ?_⟩
    exact h0.trans (by rfl)
  have hsplit_inc_inl : ∀ (φ : C.FX) (e : C.EX), walkInc (splitWalk φ) (Sum.inl e) = walkInc (C.walk φ) e := by
    intro φ e
    have hflat : ∀ (l : List (Fin (C.walk φ).length)),
        walkInc (l.flatMap (splitPiece φ)) (Sum.inl e) =
        walkInc (l.map fun k => (C.walk φ)[k]) e := by
      intro l
      induction l with
      | nil => rfl
      | cons k t ih =>
        simp only [List.flatMap_cons, walkInc_append, ih, List.map_cons, walkInc_cons]
        congr 1
        dsimp only [splitPiece]
        rw [walkInc_cons]
        have hbr0 : ∀ v b1 b2, walkInc (bridgeStep v b1 b2) (Sum.inl e) = 0 := by
          intro v b1 b2; dsimp only [bridgeStep]; split_ifs <;> simp [walkInc]
        rw [hbr0, add_zero]
        dsimp only [Ehat]
        simp only [Sum.inl.injEq, Fin.getElem_fin]
    have h1 := hflat (List.finRange (C.walk φ).length)
    have hmap : (List.finRange (C.walk φ).length).map (fun k => (C.walk φ)[k]) = C.walk φ := by
      apply List.ext_getElem (by simp); intro i _ _; simp
    rwa [hmap] at h1
  -- h1_zero and coeff_cycle on Xhat
  have hinr_ends : ∀ v : C.VX, srchat (Sum.inr v) = (v, s_i) ∧ tgthat (Sum.inr v) = (v, !s_i) :=
    fun _ => ⟨rfl, rfl⟩
  have hh1_hat : ∀ zhat : Ehat → ℚ,
      (∀ v : Vhat, ∑ e : Ehat, zhat e * ((if tgthat e = v then (1 : ℚ) else 0) - (if srchat e = v then 1 else 0)) = 0) →
      ∃ u : C.FX → ℚ, ∀ e : Ehat, ∑ φ : C.FX, u φ * (walkInc (splitWalk φ) e : ℚ) = zhat e := by
    intro zhat hzhat
    have hproj_cycle : ∀ v : C.VX,
        ∑ e : C.EX, zhat (Sum.inl e) * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0)) = 0 := by
      intro v
      have hsum2 : (∑ e : Ehat, zhat e * ((if tgthat e = (v, false) then (1 : ℚ) else 0) - (if srchat e = (v, false) then 1 else 0))) +
          (∑ e : Ehat, zhat e * ((if tgthat e = (v, true) then (1 : ℚ) else 0) - (if srchat e = (v, true) then 1 else 0))) = 0 := by
        rw [hzhat (v, false), hzhat (v, true), add_zero]
      rw [← Finset.sum_add_distrib, Fintype.sum_sum_type] at hsum2
      have hinr0 : ∑ v' : C.VX,
          (zhat (Sum.inr v') * ((if tgthat (Sum.inr v') = (v, false) then (1 : ℚ) else 0) - (if srchat (Sum.inr v') = (v, false) then 1 else 0)) +
           zhat (Sum.inr v') * ((if tgthat (Sum.inr v') = (v, true) then (1 : ℚ) else 0) - (if srchat (Sum.inr v') = (v, true) then 1 else 0))) = 0 := by
        refine Finset.sum_eq_zero fun v' _ => ?_
        rw [(hinr_ends v').1, (hinr_ends v').2]
        dsimp only [Vhat]
        by_cases hv : v' = v
        · subst hv; cases s_i <;> simp
        · simp [hv]
      rw [hinr0, add_zero] at hsum2
      calc ∑ e : C.EX, zhat (Sum.inl e) * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0))
          = ∑ e : C.EX, (zhat (Sum.inl e) * ((if tgthat (Sum.inl e) = (v, false) then (1 : ℚ) else 0) - (if srchat (Sum.inl e) = (v, false) then 1 else 0)) +
              zhat (Sum.inl e) * ((if tgthat (Sum.inl e) = (v, true) then (1 : ℚ) else 0) - (if srchat (Sum.inl e) = (v, true) then 1 else 0))) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← mul_add]; congr 1
            dsimp only [Vhat, srchat, tgthat, Sum.elim_inl]
            have hpt : ∀ b1 b2 : Bool,
                ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0)) =
                ((if (C.tgt e, b1) = (v, false) then (1 : ℚ) else 0) - (if (C.src e, b2) = (v, false) then 1 else 0)) +
                ((if (C.tgt e, b1) = (v, true) then (1 : ℚ) else 0) - (if (C.src e, b2) = (v, true) then 1 else 0)) := by
              intro b1 b2
              cases b1 <;> cases b2 <;> by_cases ht : C.tgt e = v <;> by_cases hs : C.src e = v <;> simp [ht, hs]
            exact hpt _ _
        _ = 0 := hsum2
    obtain ⟨u, hu⟩ := C.h1_zero (fun e => zhat (Sum.inl e)) hproj_cycle
    refine ⟨u, fun e => ?_⟩
    cases e with
    | inl e₀ =>
      simp_rw [hsplit_inc_inl]
      exact hu e₀
    | inr v₀ =>
      let zdiff : Ehat → ℚ := fun e => zhat e - ∑ φ : C.FX, u φ * (walkInc (splitWalk φ) e : ℚ)
      have hzdiff_inl : ∀ e : C.EX, zdiff (Sum.inl e) = 0 := fun e => by
        simp only [zdiff, hsplit_inc_inl, hu e, sub_self]
      have hzdiff_bdry : ∑ e : Ehat, zdiff e * ((if tgthat e = (v₀, !s_i) then (1 : ℚ) else 0) - (if srchat e = (v₀, !s_i) then 1 else 0)) = 0 := by
        simp only [zdiff, sub_mul, Finset.sum_sub_distrib, hzhat (v₀, !s_i), zero_sub, neg_eq_zero]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun φ _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [closedWalk_bdry_zero_rat srchat tgthat (splitWalk φ) (hsplit_closed_and_0 φ).choose_spec.1 (v₀, !s_i), mul_zero]
      rw [Fintype.sum_sum_type] at hzdiff_bdry
      have h1 : ∑ e : C.EX, zdiff (Sum.inl e) * ((if tgthat (Sum.inl e) = (v₀, !s_i) then (1 : ℚ) else 0) - (if srchat (Sum.inl e) = (v₀, !s_i) then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [hzdiff_inl e, zero_mul]
      rw [h1, zero_add] at hzdiff_bdry
      have h2 : ∑ v : C.VX, zdiff (Sum.inr v) * ((if tgthat (Sum.inr v) = (v₀, !s_i) then (1 : ℚ) else 0) - (if srchat (Sum.inr v) = (v₀, !s_i) then 1 else 0)) = zdiff (Sum.inr v₀) := by
        rw [Finset.sum_eq_single v₀]
        · rw [(hinr_ends v₀).1, (hinr_ends v₀).2]
          dsimp only [Vhat]
          have hne_b : s_i ≠ !s_i := by cases s_i <;> decide
          simp [hne_b]
        · intro v _ hne; rw [(hinr_ends v).1, (hinr_ends v).2]; dsimp only [Vhat]; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h2] at hzdiff_bdry
      exact (sub_eq_zero.mp hzdiff_bdry).symm
  have hcoeff_hat : ∀ e : Ehat, ∑ φ : C.FX, C.coeff φ * walkInc (splitWalk φ) e = 0 := by
    let chat : Ehat → ℤ := fun e => ∑ φ : C.FX, C.coeff φ * walkInc (splitWalk φ) e
    have hchat_inl : ∀ e : C.EX, chat (Sum.inl e) = 0 := fun e => by
      simp only [chat, hsplit_inc_inl, C.coeff_cycle e]
    intro e
    cases e with
    | inl e₀ => exact hchat_inl e₀
    | inr v₀ =>
      have hbdry : ∑ e : Ehat, chat e * ((if tgthat e = (v₀, !s_i) then (1 : ℤ) else 0) - (if srchat e = (v₀, !s_i) then 1 else 0)) = 0 := by
        simp only [chat, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun φ _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [closedWalk_bdry_zero_int srchat tgthat (splitWalk φ) (hsplit_closed_and_0 φ).choose_spec.1 (v₀, !s_i), mul_zero]
      rw [Fintype.sum_sum_type] at hbdry
      have h1 : ∑ e : C.EX, chat (Sum.inl e) * ((if tgthat (Sum.inl e) = (v₀, !s_i) then (1 : ℤ) else 0) - (if srchat (Sum.inl e) = (v₀, !s_i) then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [hchat_inl e, zero_mul]
      rw [h1, zero_add] at hbdry
      have h2 : ∑ v : C.VX, chat (Sum.inr v) * ((if tgthat (Sum.inr v) = (v₀, !s_i) then (1 : ℤ) else 0) - (if srchat (Sum.inr v) = (v₀, !s_i) then 1 else 0)) = chat (Sum.inr v₀) := by
        rw [Finset.sum_eq_single v₀]
        · rw [(hinr_ends v₀).1, (hinr_ends v₀).2]
          dsimp only [Vhat]
          have hne_b : s_i ≠ !s_i := by cases s_i <;> decide
          simp [hne_b]
        · intro v _ hne; rw [(hinr_ends v).1, (hinr_ends v).2]; dsimp only [Vhat]; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h2] at hbdry
      exact hbdry
  -- Step 2: Collapse original a-edges (Ekeep (Sum.inl e) = (fE e ≠ a), Ekeep (Sum.inr v) = true)
  let Ekeep : Ehat → Bool := Sum.elim (fun e => decide (C.fE e ≠ a)) (fun _ => true)
  let sv : Setoid Vhat :=
    { r := Relation.EqvGen fun u v => ∃ e : Ehat, Ekeep e = false ∧ srchat e = u ∧ tgthat e = v
      iseqv := Relation.EqvGen.is_equivalence _ }
  let VX' := Quotient sv
  let EX' := {e : Ehat // Ekeep e = true}
  let src' : EX' → VX' := fun e => Quotient.mk sv (srchat e.1)
  let tgt' : EX' → VX' := fun e => Quotient.mk sv (tgthat e.1)
  let fE' : EX' → ℕ := fun e => fEhat e.1
  let walk' : C.FX → List (EX' × Bool) := fun φ => filterWalk Ekeep (splitWalk φ)
  have hwalk'_map : ∀ φ : C.FX, (walk' φ).map (fun p => (fE' p.1, p.2)) = word' (C.fF φ) := by
    intro φ
    have hfw_append : ∀ l₁ l₂ : List (Ehat × Bool),
        filterWalk Ekeep (l₁ ++ l₂) = filterWalk Ekeep l₁ ++ filterWalk Ekeep l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil => rfl
      | cons x t ih =>
        simp only [List.cons_append, filterWalk]
        split_ifs <;> simp [ih]
    have hfw_flat : ∀ (ls : List (Fin (C.walk φ).length)),
        (filterWalk Ekeep (ls.flatMap (splitPiece φ))).map (fun p => (fE' p.1, p.2)) =
        ls.flatMap fun k => (filterWalk Ekeep (splitPiece φ k)).map (fun p => (fE' p.1, p.2)) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons k t ih =>
        simp only [List.flatMap_cons, hfw_append, List.map_append, ih]
    rw [show walk' φ = filterWalk Ekeep ((List.finRange (C.walk φ).length).flatMap (splitPiece φ)) from rfl, hfw_flat]
    have hlen : (C.walk φ).length = (C.word (C.fF φ)).length := by
      rw [← C.walk_map φ, List.length_map]
    have hget_word : ∀ (i : ℕ) (hi : i < (C.walk φ).length),
        (C.word (C.fF φ))[i]'(by omega) = (C.fE ((C.walk φ)[i]'hi).1, ((C.walk φ)[i]'hi).2) := by
      intro i hi
      have hm := congrArg (fun l => l[i]?) (C.walk_map φ)
      rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem (by omega), List.getElem_map] at hm
      exact (Option.some.inj hm).symm
    have hpiece_eq : ∀ k : Fin (C.walk φ).length,
        (filterWalk Ekeep (splitPiece φ k)).map (fun p => (fE' p.1, p.2)) =
        let p := (C.word (C.fF φ))[k.1]'(by omega)
        let q := (C.word (C.fF φ))[(k.1 + 1) % (C.word (C.fF φ)).length]'(Nat.mod_lt _ (C.word_ne _))
        (if p.1 = a then [] else [p]) ++ whBridgeWord a s_i (P (exitDart p)) (P (enterDart q)) := by
      intro k
      dsimp only [splitPiece]
      have hp := hget_word k.1 k.2
      have hq := hget_word ((k.1 + 1) % (C.walk φ).length) (Nat.mod_lt _ (C.walk_closed φ).1)
      have hbr : ∀ v b1 b2, (filterWalk Ekeep (bridgeStep v b1 b2)).map (fun p => (fE' p.1, p.2)) =
          whBridgeWord a s_i b1 b2 := by
        intro v b1 b2
        dsimp only [bridgeStep, whBridgeWord]
        split_ifs <;> simp [filterWalk, Ekeep, fE', fEhat]
      simp only [filterWalk, Ekeep, Sum.elim_inl, Fin.getElem_fin]
      by_cases ha : C.fE ((C.walk φ)[k.1]'k.2).1 = a
      · have hd : decide (C.fE ((C.walk φ)[k.1]'k.2).1 ≠ a) = false := by simp [ha]
        simp only [hd, Bool.false_eq_true, ↓reduceDIte]
        simp only [hp, ha, ↓reduceIte, List.nil_append]
        have hbr' := hbr (stepEnd C.src C.tgt ((C.walk φ)[k.1]'k.2))
          (P (exitDart (C.fE ((C.walk φ)[k.1]'k.2).1, ((C.walk φ)[k.1]'k.2).2)))
          (P (enterDart (C.fE ((C.walk φ)[(k.1 + 1) % (C.walk φ).length]'(Nat.mod_lt _ (C.walk_closed φ).1)).1,
            ((C.walk φ)[(k.1 + 1) % (C.walk φ).length]'(Nat.mod_lt _ (C.walk_closed φ).1)).2)))
        simpa only [fE', fEhat, Ekeep, ← hlen, hq, ha] using hbr'
      · have hd : decide (C.fE ((C.walk φ)[k.1]'k.2).1 ≠ a) = true := by simp [ha]
        simp only [hd, ↓reduceDIte, List.map_cons]
        simp only [hp, ha, ↓reduceIte, List.singleton_append, fE', fEhat, Sum.elim_inl]
        congr 1
        have hbr' := hbr (stepEnd C.src C.tgt ((C.walk φ)[k.1]'k.2))
          (P (exitDart (C.fE ((C.walk φ)[k.1]'k.2).1, ((C.walk φ)[k.1]'k.2).2)))
          (P (enterDart (C.fE ((C.walk φ)[(k.1 + 1) % (C.walk φ).length]'(Nat.mod_lt _ (C.walk_closed φ).1)).1,
            ((C.walk φ)[(k.1 + 1) % (C.walk φ).length]'(Nat.mod_lt _ (C.walk_closed φ).1)).2)))
        simpa only [fE', fEhat, Ekeep, ← hlen, hq] using hbr'
    dsimp only [word', whWord]
    rw [dif_pos (C.word_ne (C.fF φ))]
    have hfr : List.finRange (C.word (C.fF φ)).length =
        (List.finRange (C.walk φ).length).map (finCongr hlen) := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2; simp [finCongr]
    rw [hfr, List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    have hk := hpiece_eq k
    simpa only [Function.comp_apply, finCongr_apply, Fin.val_cast, Fin.getElem_fin] using hk
  have hwalk'_filt_pos : ∀ φ : C.FX, 0 < ((splitWalk φ).filter fun p => Ekeep p.1).length := by
    intro φ
    have h1 : ((splitWalk φ).filter fun p => Ekeep p.1).length = (walk' φ).length :=
      (filterWalk_length Ekeep (splitWalk φ)).symm
    have h2 : (walk' φ).length = (word' (C.fF φ)).length := by
      simpa using congrArg List.length (hwalk'_map φ)
    rw [h1, h2]; exact hword'_ne (C.fF φ)
  have hwalk'_closed_and_start : ∀ φ : C.FX,
      IsClosedWalk src' tgt' (walk' φ) ∧
      Quotient.mk sv (stepStart srchat tgthat ((splitWalk φ)[0]'(hsplit_closed_and_0 φ).choose)) =
        stepStart src' tgt' ((walk' φ)[0]'(by rw [filterWalk_length]; exact hwalk'_filt_pos φ)) := fun φ =>
    filter_closedWalk srchat tgthat Ekeep sv (fun e he => Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩)
      (splitWalk φ) (hsplit_closed_and_0 φ).choose_spec.1 (hwalk'_filt_pos φ)
  -- h1_zero' on X' via graph_component_bdry + hh1_hat
  have hh1' : ∀ z' : EX' → ℚ,
      (∀ v' : VX', ∑ e : EX', z' e * ((if tgt' e = v' then (1 : ℚ) else 0) - (if src' e = v' then 1 else 0)) = 0) →
      ∃ u : C.FX → ℚ, ∀ e : EX', ∑ φ : C.FX, u φ * (walkInc (walk' φ) e : ℚ) = z' e := by
    intro z' hz'
    let zExt : Ehat → ℚ := fun e => if h : Ekeep e = true then z' ⟨e, h⟩ else 0
    let b : Vhat → ℚ := fun v =>
      ∑ e : Ehat, zExt e * ((if tgthat e = v then (1 : ℚ) else 0) - (if srchat e = v then 1 else 0))
    have hb_sum : ∀ v' : VX', (∑ v : Vhat, if Quotient.mk sv v = v' then b v else 0) = 0 := by
      intro v'
      rw [← Finset.sum_filter]
      have h1 : ∑ v ∈ Finset.univ.filter (fun v => Quotient.mk sv v = v'), b v =
          ∑ e : Ehat, zExt e * ((if Quotient.mk sv (tgthat e) = v' then (1 : ℚ) else 0) -
            (if Quotient.mk sv (srchat e) = v' then 1 else 0)) := by
        simp only [b]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_sub_distrib]; congr 1
        · by_cases h : Quotient.mk sv (tgthat e) = v'
          · rw [if_pos h, Finset.sum_eq_single (tgthat e)]
            · simp
            · intro v _ hne; simp [Ne.symm hne]
            · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
          · rw [if_neg h]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hne : tgthat e ≠ v := fun heq => h (heq ▸ (Finset.mem_filter.mp hv).2)
            simp [hne]
        · by_cases h : Quotient.mk sv (srchat e) = v'
          · rw [if_pos h, Finset.sum_eq_single (srchat e)]
            · simp
            · intro v _ hne; simp [Ne.symm hne]
            · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
          · rw [if_neg h]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hne : srchat e ≠ v := fun heq => h (heq ▸ (Finset.mem_filter.mp hv).2)
            simp [hne]
      rw [h1]
      have h2 : ∑ e : Ehat, zExt e * ((if Quotient.mk sv (tgthat e) = v' then (1 : ℚ) else 0) -
            (if Quotient.mk sv (srchat e) = v' then 1 else 0)) =
          ∑ e : EX', z' e * ((if tgt' e = v' then (1 : ℚ) else 0) - (if src' e = v' then 1 else 0)) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun e => Ekeep e = true) (Finset.subset_univ _)]
        · rw [← Finset.sum_coe_sort (Finset.univ.filter fun e => Ekeep e = true)]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by simp) _ _ fun e => ?_
          have he : Ekeep e.1 = true := (Finset.mem_filter.mp e.2).2
          simp only [zExt, dif_pos he, Equiv.subtypeEquivRight_apply, tgt', src']
          rfl
        · intro e _ hnot
          have hne : Ekeep e ≠ true := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [zExt, hne]
      rw [h2]; exact hz' v'
    obtain ⟨zA, hzA_supp, hzA_bdry⟩ := graph_component_bdry srchat tgthat (fun e => Ekeep e = false) b hb_sum
    have hcycle : ∀ v : Vhat,
        ∑ e : Ehat, (zExt e - zA e) * ((if tgthat e = v then (1 : ℚ) else 0) - (if srchat e = v then 1 else 0)) = 0 := by
      intro v
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hzA_bdry v]; exact sub_self (b v)
    obtain ⟨u, hu⟩ := hh1_hat (fun e => zExt e - zA e) hcycle
    refine ⟨u, fun e => ?_⟩
    have hu_e := hu e.1
    have hzA0 : zA e.1 = 0 := hzA_supp e.1 (by simp [e.2])
    rw [hzA0, sub_zero] at hu_e
    simp only [zExt, dif_pos e.2] at hu_e
    simp_rw [show ∀ φ, walkInc (walk' φ) e = walkInc (splitWalk φ) e.1 from fun φ => filterWalk_inc Ekeep (splitWalk φ) e]
    exact hu_e
  -- Potential and essentiality
  let relSet : Set (FreeGroup ℕ) := Set.range fun ψ : C.FY => (C.rel ψ).1
  let relSet' : Set (FreeGroup ℕ) := Set.range fun ψ : C.FY => (rel' ψ).1
  let β := whAut a s_i P
  let βG : PresentedGroup relSet →* PresentedGroup relSet' :=
    PresentedGroup.toGroup (f := fun n => PresentedGroup.mk relSet' (β (FreeGroup.of n))) (by
      rintro _ ⟨ψ, rfl⟩
      have hcomp : FreeGroup.lift (fun n => PresentedGroup.mk relSet' (β (FreeGroup.of n))) =
          (PresentedGroup.mk relSet').comp β :=
        FreeGroup.ext_hom _ _ fun n => by simp
      rw [hcomp, MonoidHom.comp_apply, PresentedGroup.mk_eq_one_iff]
      have hcr : (rel' ψ).1 ∈ Subgroup.normalClosure relSet' :=
        Subgroup.subset_normalClosure ⟨ψ, rfl⟩
      have heq : β (C.rel ψ).1 =
          whU a s_i (P (enterDart ((C.word ψ)[0]'(C.word_ne ψ)))) * (rel' ψ).1 *
          (whU a s_i (P (enterDart ((C.word ψ)[0]'(C.word_ne ψ)))))⁻¹ := by
        dsimp only [β]; rw [hrel'_conj ψ]; group
      rw [heq]
      exact Subgroup.Normal.conj_mem inferInstance _ hcr _)
  let βG_inv : PresentedGroup relSet' →* PresentedGroup relSet :=
    PresentedGroup.toGroup (f := fun n => PresentedGroup.mk relSet (β (FreeGroup.of n))) (by
      rintro _ ⟨ψ, rfl⟩
      have hcomp : FreeGroup.lift (fun n => PresentedGroup.mk relSet (β (FreeGroup.of n))) =
          (PresentedGroup.mk relSet).comp β :=
        FreeGroup.ext_hom _ _ fun n => by simp
      rw [hcomp, MonoidHom.comp_apply, PresentedGroup.mk_eq_one_iff]
      change β (rel' ψ).1 ∈ Subgroup.normalClosure relSet
      rw [hrel'_conj ψ]
      simp only [β, map_mul, map_inv, whAut_invol]
      have hr : (C.rel ψ).1 ∈ Subgroup.normalClosure relSet :=
        Subgroup.subset_normalClosure ⟨ψ, rfl⟩
      have hconj := Subgroup.Normal.conj_mem (inferInstance : (Subgroup.normalClosure relSet).Normal)
        (C.rel ψ).1 hr (whAut a s_i P (whU a s_i (P (enterDart ((C.word ψ)[0]'(C.word_ne ψ))))))⁻¹
      simpa [inv_inv, mul_assoc] using hconj)
  have hβG_inj : Function.Injective βG := by
    have hcomp : βG_inv.comp βG = MonoidHom.id _ := by
      apply PresentedGroup.ext; intro n
      have hlift : βG_inv.comp (PresentedGroup.mk relSet') = (PresentedGroup.mk relSet).comp β :=
        FreeGroup.ext_hom _ _ fun k => by
          change βG_inv (PresentedGroup.of k) = _
          exact PresentedGroup.toGroup.of _
      have h1 : βG (PresentedGroup.of n) = PresentedGroup.mk relSet' (β (FreeGroup.of n)) := by
        simp [βG, PresentedGroup.toGroup.of]
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, h1]
      have h2 := DFunLike.congr_fun hlift (β (FreeGroup.of n))
      simp only [MonoidHom.comp_apply] at h2
      rw [h2, whAut_invol]; rfl
    intro x y hxy
    have h1 := DFunLike.congr_fun hcomp x
    have h2 := DFunLike.congr_fun hcomp y
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h1 h2
    rw [← h1, ← h2, hxy]
  have hβG_of : ∀ n : ℕ, βG (PresentedGroup.of n) = PresentedGroup.mk relSet' (β (FreeGroup.of n)) :=
    fun n => by simp [βG, PresentedGroup.toGroup.of]
  let pothat : Vhat → PresentedGroup relSet' := fun vb =>
    βG (C.pot vb.1) * PresentedGroup.mk relSet' (whU a s_i vb.2)
  let pot' : VX' → PresentedGroup relSet' :=
    Quotient.lift pothat (by
      intro u v huv
      induction huv with
      | rel u v h =>
        obtain ⟨e, he, rfl, rfl⟩ := h
        cases e with
        | inr v₀ => simp [Ekeep] at he
        | inl e₀ =>
          have hea : C.fE e₀ = a := by
            by_contra hne; simp [Ekeep, hne] at he
          dsimp only [pothat, srchat, tgthat, Sum.elim_inl]
          rw [C.pot_edge e₀, map_mul, hβG_of, hea, mul_assoc, ← map_mul]
          congr 1
          have hid := whAut_term_identity a s_i P hPi hPj (a, true)
          simp only [↓reduceIte, mul_one, enterDart, exitDart, Bool.not_true] at hid
          have hmul_eq : β (FreeGroup.of a) * whU a s_i (P (a, true)) = whU a s_i (P (a, false)) := by
            have hof : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
            rw [hof] at hid
            rw [← hid]; group
          rw [hmul_eq]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  have hpot'_edge : ∀ e : EX', pot' (tgt' e) = pot' (src' e) * PresentedGroup.of (fE' e) := by
    intro e
    change pothat (tgthat e.1) = pothat (srchat e.1) * PresentedGroup.of (fEhat e.1)
    rcases e with ⟨e₀, he₀⟩
    cases e₀ with
    | inl e₁ =>
      have hne : C.fE e₁ ≠ a := of_decide_eq_true he₀
      dsimp only [pothat, srchat, tgthat, fEhat, Sum.elim_inl]
      rw [C.pot_edge e₁, map_mul, hβG_of, mul_assoc, mul_assoc, ← map_mul]
      congr 1
      have hof : β (FreeGroup.of (C.fE e₁)) =
          whU a s_i (P (C.fE e₁, false)) * FreeGroup.of (C.fE e₁) * (whU a s_i (P (C.fE e₁, true)))⁻¹ := by
        simp [β, whAut, hne]
      rw [hof]
      have hgrp : whU a s_i (P (C.fE e₁, false)) * FreeGroup.of (C.fE e₁) * (whU a s_i (P (C.fE e₁, true)))⁻¹ *
          whU a s_i (P (C.fE e₁, true)) = whU a s_i (P (C.fE e₁, false)) * FreeGroup.of (C.fE e₁) := by group
      rw [hgrp, map_mul]; rfl
    | inr v₁ =>
      dsimp only [pothat, srchat, tgthat, fEhat, Sum.elim_inr]
      rw [mul_assoc]; congr 1
      cases s_i
      · simp [whU, whTElt]; rfl
      · simp only [Bool.not_true, whU, whTElt, ↓reduceIte, Bool.false_eq_true, map_one, map_inv]
        change 1 = (PresentedGroup.of a)⁻¹ * PresentedGroup.of a
        simp
  have hess' : (∑ φ : C.FX, C.coeff φ •
      FreeAbelianGroup.of (pot' (stepStart src' tgt' ((walk' φ)[0]'(hwalk'_closed_and_start φ).1.1)), C.fF φ)) ≠ 0 := by
    intro h0
    apply C.essential
    let fMap : PresentedGroup relSet × C.FY → PresentedGroup relSet' × C.FY := fun p =>
      (βG p.1 * PresentedGroup.mk relSet' (whU a s_i (P (enterDart ((C.word p.2)[0]'(C.word_ne p.2))))), p.2)
    have hfMap_inj : Function.Injective fMap := by
      rintro ⟨g₁, ψ₁⟩ ⟨g₂, ψ₂⟩ h
      have h2 : ψ₁ = ψ₂ := (Prod.mk.inj h).2
      subst h2
      have h1 := (Prod.mk.inj h).1
      exact Prod.ext (hβG_inj (mul_right_cancel h1)) rfl
    apply fag_map_injective' hfMap_inj
    rw [map_zero, ← h0]
    simp only [map_sum, map_zsmul, FreeAbelianGroup.map_of_apply, fMap]
    refine Finset.sum_congr rfl fun φ _ => ?_
    refine congrArg (fun x => C.coeff φ • FreeAbelianGroup.of (x, C.fF φ)) ?_
    have hst := (hwalk'_closed_and_start φ).2
    rw [← hst]
    change _ = pothat (stepStart srchat tgthat ((splitWalk φ)[0]'(hsplit_closed_and_0 φ).choose))
    rw [(hsplit_closed_and_0 φ).choose_spec.2, hstepStart_inl]
    dsimp only [pothat]
    have hw0 : (C.word (C.fF φ))[0]'(C.word_ne _) =
        (C.fE ((C.walk φ)[0]'(C.walk_closed φ).1).1, ((C.walk φ)[0]'(C.walk_closed φ).1).2) := by
      have hm := congrArg (fun l => l[0]?) (C.walk_map φ)
      rw [List.getElem?_eq_getElem (by simp [(C.walk_closed φ).1]),
        List.getElem?_eq_getElem (C.word_ne _), List.getElem_map] at hm
      exact (Option.some.inj hm).symm
    rw [hw0]
  refine ⟨
    { amb := amb'
      FY := C.FY
      word := word'
      word_ne := hword'_ne
      rel := rel'
      rel_inj := hrel'_inj
      word_eval := hword'_eval
      VX := VX'
      EX := EX'
      FX := C.FX
      src := src'
      tgt := tgt'
      fE := fE'
      fF := C.fF
      walk := walk'
      walk_closed := fun φ => (hwalk'_closed_and_start φ).1
      walk_map := hwalk'_map
      h1_zero := hh1'
      coeff := C.coeff
      coeff_cycle := fun e => by
        simp_rw [show ∀ φ, walkInc (walk' φ) e = walkInc (splitWalk φ) e.1 from fun φ => filterWalk_inc Ekeep (splitWalk φ) e]
        exact hcoeff_hat e.1
      pot := pot'
      pot_edge := hpot'_edge
      essential := hess' },
    Equiv.refl C.FY, fun _ => rfl, fun _ => rfl⟩

/-- Length and letter-preservation analysis for `whWord` on a word whose non-`i` turns preserve `P`. -/
private lemma whWord_length_and_letters (a : ℕ) (s_i : Bool) (P : ℕ × Bool → Bool)
    (hPi : P (a, s_i) = false)
    (w : List (ℕ × Bool)) (hw : 0 < w.length)
    (hcross : ∀ k : Fin w.length,
      let d₁ := exitDart (w[k])
      let d₂ := enterDart (w[(k.1 + 1) % w.length]'(Nat.mod_lt _ hw))
      P d₁ ≠ P d₂ → d₁ = (a, s_i) ∨ d₂ = (a, s_i)) :
    (whWord a s_i P w).length ≤ w.length ∧
    ((whWord a s_i P w).length = w.length →
      wordLetters w ⊆ wordLetters (whWord a s_i P w) ∧
      ∀ k : Fin w.length,
        let d₁ := exitDart (w[k])
        let d₂ := enterDart (w[(k.1 + 1) % w.length]'(Nat.mod_lt _ hw))
        (d₁ = (a, s_i) → P d₂ = true) ∧ (d₂ = (a, s_i) → P d₁ = true)) := by
  classical
  let L := w.length
  let crossSet : Finset (Fin L) := Finset.univ.filter fun k =>
    P (exitDart (w[k])) ≠ P (enterDart (w[(k.1 + 1) % L]'(Nat.mod_lt _ hw)))
  let occSet : Finset (Fin L) := Finset.univ.filter fun k => (w[k]).1 = a
  have hlen_wh : (whWord a s_i P w).length + occSet.card = L + crossSet.card := by
    have hsum_piece : (whWord a s_i P w).length =
        ∑ k : Fin L, ((if (w[k]).1 = a then 0 else 1) +
          (if P (exitDart (w[k])) = P (enterDart (w[(k.1 + 1) % L]'(Nat.mod_lt _ hw))) then 0 else 1)) := by
      simp only [whWord, dif_pos hw, List.length_flatMap]
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [List.length_append]
      congr 1
      · split_ifs <;> rfl
      · dsimp only [whBridgeWord]; split_ifs <;> rfl
    rw [hsum_piece, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin L, if (w[k]).1 = a then 0 else 1) + occSet.card = L := by
      have hcard : occSet.card = ∑ k : Fin L, if (w[k]).1 = a then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hcard, ← Finset.sum_add_distrib]
      have hones : ∑ k : Fin L, ((if (w[k]).1 = a then 0 else 1) + (if (w[k]).1 = a then 1 else 0)) =
          ∑ _k : Fin L, 1 := Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
      rw [hones]; simp
    have h2 : (∑ k : Fin L, if P (exitDart (w[k])) = P (enterDart (w[(k.1 + 1) % L]'(Nat.mod_lt _ hw))) then 0 else 1) =
        crossSet.card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp_all
    omega
  let matchIdx : Fin L → Fin L := fun k =>
    if exitDart (w[k]) = (a, s_i) then k else ⟨(k.1 + 1) % L, Nat.mod_lt _ hw⟩
  have hmatch_maps : ∀ k ∈ crossSet, matchIdx k ∈ occSet := by
    intro k hk
    have hne : P (exitDart (w[k])) ≠ P (enterDart (w[(k.1 + 1) % L]'(Nat.mod_lt _ hw))) :=
      (Finset.mem_filter.mp hk).2
    rcases hcross k hne with h1 | h2
    · simp only [matchIdx, if_pos h1, occSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact congrArg Prod.fst h1
    · by_cases h1 : exitDart (w[k]) = (a, s_i)
      · exact (hne (by rw [h1, h2])).elim
      · simp only [matchIdx, if_neg h1, occSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact congrArg Prod.fst h2
  have hmatch_branch : ∀ k ∈ crossSet,
      (exitDart (w[k]) = (a, s_i) → (w[matchIdx k]).2 = s_i) ∧
      (exitDart (w[k]) ≠ (a, s_i) → (w[matchIdx k]).2 = !s_i) := by
    intro k hk
    have hne : P (exitDart (w[k])) ≠ P (enterDart (w[(k.1 + 1) % L]'(Nat.mod_lt _ hw))) :=
      (Finset.mem_filter.mp hk).2
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · simp only [matchIdx, if_pos h1]; exact congrArg Prod.snd h1
    · simp only [matchIdx, if_neg h1]
      have h2 := (hcross k hne).resolve_left h1
      have h2s := congrArg Prod.snd h2
      dsimp only [enterDart, L] at h2s ⊢
      simp only [Fin.getElem_fin]
      cases hb : (w[(k.1 + 1) % w.length]'(Nat.mod_lt _ hw)).2 <;>
        simp only [hb, Bool.not_false, Bool.not_true] at h2s ⊢ <;>
        cases s_i <;> simp_all
  have hmatch_inj : Set.InjOn matchIdx crossSet := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_cases h1 : exitDart (w[k₁]) = (a, s_i)
    · have hb1 : (w[matchIdx k₁]).2 = s_i := (hmatch_branch k₁ hk₁).1 h1
      have h2 : exitDart (w[k₂]) = (a, s_i) := by
        by_contra h2'
        have hb2 : (w[matchIdx k₂]).2 = !s_i := (hmatch_branch k₂ hk₂).2 h2'
        simp only [← heq] at hb2
        rw [hb1] at hb2
        cases s_i <;> simp at hb2
      have h1' : matchIdx k₁ = k₁ := if_pos h1
      have h2' : matchIdx k₂ = k₂ := if_pos h2
      exact h1'.symm.trans (heq.trans h2')
    · have hb1 : (w[matchIdx k₁]).2 = !s_i := (hmatch_branch k₁ hk₁).2 h1
      have h2 : exitDart (w[k₂]) ≠ (a, s_i) := by
        intro h2'
        have hb2 : (w[matchIdx k₂]).2 = s_i := (hmatch_branch k₂ hk₂).1 h2'
        simp only [← heq] at hb2
        rw [hb1] at hb2
        cases s_i <;> simp at hb2
      simp only [matchIdx, if_neg h1, if_neg h2, Fin.mk.injEq] at heq
      ext
      have hlt1 := k₁.2; have hlt2 := k₂.2
      by_cases c1 : k₁.1 + 1 < L <;> by_cases c2 : k₂.1 + 1 < L
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
      · have hk2 : k₂.1 + 1 = L := by omega
        rw [Nat.mod_eq_of_lt c1, hk2, Nat.mod_self] at heq; omega
      · have hk1 : k₁.1 + 1 = L := by omega
        rw [hk1, Nat.mod_self, Nat.mod_eq_of_lt c2] at heq; omega
      · omega
  have hcard_le : crossSet.card ≤ occSet.card :=
    Finset.card_le_card_of_injOn matchIdx hmatch_maps hmatch_inj
  refine ⟨by omega, fun hlen_eq => ?_⟩
  have hcard_eq : crossSet.card = occSet.card := by omega
  have hmatch_surj : Set.SurjOn matchIdx crossSet occSet :=
    Finset.surjOn_of_injOn_of_card_le matchIdx hmatch_maps hmatch_inj (by omega)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb⟩ := mem_wordLetters.mp hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨hk_lt, hk_eq⟩ := hk
    by_cases hxa : x = a
    · subst hxa
      have hk_occ : (⟨k, hk_lt⟩ : Fin L) ∈ occSet := by
        simp [occSet, hk_eq]
      obtain ⟨k₀, hk₀_mem, _⟩ := hmatch_surj hk_occ
      have hne : P (exitDart (w[k₀])) ≠ P (enterDart (w[(k₀.1 + 1) % L]'(Nat.mod_lt _ hw))) :=
        (Finset.mem_filter.mp hk₀_mem).2
      have hbr_mem : ∃ b' : Bool, (x, b') ∈ whBridgeWord x s_i (P (exitDart (w[k₀])))
          (P (enterDart (w[(k₀.1 + 1) % L]'(Nat.mod_lt _ hw)))) := by
        dsimp only [whBridgeWord]
        rw [if_neg hne]
        split_ifs
        · exact ⟨!s_i, List.mem_singleton_self _⟩
        · exact ⟨s_i, List.mem_singleton_self _⟩
      obtain ⟨b', hb'⟩ := hbr_mem
      apply mem_wordLetters.mpr
      refine ⟨b', ?_⟩
      simp only [whWord, dif_pos hw, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨k₀, List.mem_append_right _ hb'⟩
    · apply mem_wordLetters.mpr
      refine ⟨b, ?_⟩
      simp only [whWord, dif_pos hw, List.mem_flatMap, List.mem_finRange, true_and]
      refine ⟨⟨k, hk_lt⟩, List.mem_append_left _ ?_⟩
      simp [hk_eq, hxa]
  · intro k
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have hk_occ : k ∈ occSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst h1⟩
      obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := hmatch_surj hk_occ
      have hbr1 : exitDart (w[k₀]) = (a, s_i) := by
        by_contra hne
        have hb2 := (hmatch_branch k₀ hk₀_mem).2 hne
        simp only [hk₀_eq] at hb2
        have h1s : (w[k]).2 = s_i := congrArg Prod.snd h1
        rw [h1s] at hb2
        cases s_i <;> simp at hb2
      have hkk₀ : k₀ = k := (if_pos hbr1).symm.trans hk₀_eq
      subst hkk₀
      have hne := (Finset.mem_filter.mp hk₀_mem).2
      rw [h1, hPi] at hne
      exact Bool.eq_true_of_not_eq_false (Ne.symm hne)
    · let m : Fin L := ⟨(k.1 + 1) % L, Nat.mod_lt _ hw⟩
      have hm_occ : m ∈ occSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst h2⟩
      obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := hmatch_surj hm_occ
      have hbr2 : exitDart (w[k₀]) ≠ (a, s_i) := by
        intro heq
        have hb1 := (hmatch_branch k₀ hk₀_mem).1 heq
        simp only [hk₀_eq] at hb1
        have h2s := congrArg Prod.snd h2
        dsimp only [enterDart] at h2s
        simp only [m, L, Fin.getElem_fin] at hb1
        rw [hb1] at h2s
        cases s_i <;> simp at h2s
      have hmod_eq : (k₀.1 + 1) % L = (k.1 + 1) % L := by
        have h' : (⟨(k₀.1 + 1) % L, Nat.mod_lt _ hw⟩ : Fin L) = m := (if_neg hbr2).symm.trans hk₀_eq
        exact congrArg Fin.val h'
      have hkk₀ : k₀ = k := by
        ext
        have hlt1 := k₀.2; have hlt2 := k.2
        by_cases c1 : k₀.1 + 1 < L <;> by_cases c2 : k.1 + 1 < L
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod_eq; omega
        · have hk2 : k.1 + 1 = L := by omega
          rw [Nat.mod_eq_of_lt c1, hk2, Nat.mod_self] at hmod_eq; omega
        · have hk1 : k₀.1 + 1 = L := by omega
          rw [hk1, Nat.mod_self, Nat.mod_eq_of_lt c2] at hmod_eq; omega
        · omega
      subst hkk₀
      have hne := (Finset.mem_filter.mp hk₀_mem).2
      rw [h2, hPi] at hne
      exact Bool.eq_true_of_not_eq_false hne

/-- Lemma 4.2 (Whitehead minimality): in a minimal counterexample, for every dart `i` at level `d`,
every turn at `i` in `Γ_d` goes to a dart in the component of `j = (a, !s_i)` in `Γ_d - i`. -/
private lemma lemma_4_2 (C : Counterexample) (hmin : ∀ C' : Counterexample, ¬ Simpler C' C)
    {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ maxLevel C)
    (i : Darts1 C) (_hi_d : i.1.1 ∈ lettersAt C d) :
    let j : Darts1 C := ⟨(i.1.1, !i.1.2), i.2⟩
    let hij : j ≠ i := fun h => by
      have hs := congrArg (fun z : Darts1 C => z.1.2) h
      rcases hb : i.1.2 with _ | _ <;> simp [j, hb] at hs
    ∀ y : Darts1 C, hasTurnAt C d i.1 y.1 →
      ∃ hne : y ≠ i,
        ((turnGraph C d).induce {z : Darts1 C | z ≠ i}).Reachable ⟨j, hij⟩ ⟨y, hne⟩ := by
  classical
  intro j hij
  let Gind := (turnGraph C d).induce {z : Darts1 C | z ≠ i}
  let P : ℕ × Bool → Bool := fun x =>
    if hx : x.1 ∈ lettersAt C 1 then
      if hne : (⟨x, hx⟩ : Darts1 C) ≠ i then
        decide (Gind.Reachable ⟨j, hij⟩ ⟨⟨x, hx⟩, hne⟩)
      else false
    else false
  have hPi : P (i.1.1, i.1.2) = false := by
    have hi_eq : (⟨(i.1.1, i.1.2), i.2⟩ : Darts1 C) = i := Subtype.ext (Prod.ext rfl rfl)
    simp only [P, dif_pos i.2, hi_eq, ne_eq, not_true_eq_false, ↓reduceDIte]
  have hPj : P (i.1.1, !i.1.2) = true := by
    simp only [P, dif_pos i.2]
    change (if hne : j ≠ i then decide (Gind.Reachable ⟨j, hij⟩ ⟨j, hne⟩) else false) = true
    rw [dif_pos hij, decide_eq_true_eq]
  obtain ⟨C', eFY, hword', hmult'⟩ := whitehead_counterexample C i.1.1 i.1.2 P hPi hPj
  have hP_turn : ∀ (u v : Darts1 C), hasTurnAt C d u.1 v.1 → u ≠ i → v ≠ i → P u.1 = P v.1 := by
    intro u v ht hui hvi
    simp only [P, dif_pos u.2, dif_pos v.2, Subtype.eta, dif_pos hui, dif_pos hvi]
    by_cases huv : u = v
    · subst huv; rfl
    · have hadj : Gind.Adj ⟨u, hui⟩ ⟨v, hvi⟩ := ⟨huv, ht⟩
      have hiff : Gind.Reachable ⟨j, hij⟩ ⟨u, hui⟩ ↔ Gind.Reachable ⟨j, hij⟩ ⟨v, hvi⟩ :=
        ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      exact decide_eq_decide.mpr hiff
  have hword_cross : ∀ ψ ∈ facesAt C d, ∀ k : Fin (C.word ψ).length,
      let d₁ := exitDart ((C.word ψ)[k])
      let d₂ := enterDart ((C.word ψ)[(k.1 + 1) % (C.word ψ).length]'(Nat.mod_lt _ (C.word_ne ψ)))
      P d₁ ≠ P d₂ → d₁ = i.1 ∨ d₂ = i.1 := by
    intro ψ hψ k d₁ d₂ hne
    have hd1_mem : d₁.1 ∈ lettersAt C 1 :=
      lettersAt_antitone C hd1 (Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ
        (mem_wordLetters.mpr ⟨((C.word ψ)[k]).2, List.getElem_mem _⟩))
    have hd2_mem : d₂.1 ∈ lettersAt C 1 :=
      lettersAt_antitone C hd1 (Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ
        (mem_wordLetters.mpr ⟨((C.word ψ)[(k.1 + 1) % (C.word ψ).length]'(Nat.mod_lt _ (C.word_ne ψ))).2,
          List.getElem_mem _⟩))
    let u₁ : Darts1 C := ⟨d₁, hd1_mem⟩
    let u₂ : Darts1 C := ⟨d₂, hd2_mem⟩
    have ht : hasTurnAt C d u₁.1 u₂.1 := ⟨ψ, hψ, C.word_ne ψ, k, Or.inl ⟨rfl, rfl⟩⟩
    by_contra hor
    push Not at hor
    have hu1 : u₁ ≠ i := fun h => hor.1 (congrArg Subtype.val h)
    have hu2 : u₂ ≠ i := fun h => hor.2 (congrArg Subtype.val h)
    exact hne (hP_turn u₁ u₂ ht hu1 hu2)
  have hlen_eq_sum : ∀ h : ℕ, lengthAt C' h = ∑ ψ ∈ facesAt C h, (whWord i.1.1 i.1.2 P (C.word ψ)).length := by
    intro h
    dsimp only [lengthAt]
    refine Finset.sum_nbij (fun ψ : C'.FY => eFY ψ) ?_ ?_ ?_ ?_
    · intro ψ hψ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult' ψ ▸ (Finset.mem_filter.mp hψ).2⟩
    · intro a _ b _ hab; exact eFY.injective hab
    · intro ψ hψ
      refine ⟨eFY.symm ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eFY.apply_symm_apply ψ⟩
      rw [hmult', eFY.apply_symm_apply]
      exact (Finset.mem_filter.mp hψ).2
    · intro ψ _; rw [hword' ψ]
  have hlen_le_h : ∀ h : ℕ, d ≤ h → lengthAt C' h ≤ lengthAt C h := by
    intro h hdh
    rw [hlen_eq_sum h]
    refine Finset.sum_le_sum fun ψ hψ => ?_
    exact (whWord_length_and_letters i.1.1 i.1.2 P hPi (C.word ψ) (C.word_ne ψ)
      (hword_cross ψ (facesAt_antitone C hdh hψ))).1
  have hlen_eq_d : lengthAt C' d = lengthAt C d := by
    by_contra hne
    have hlt : lengthAt C' d < lengthAt C d := lt_of_le_of_ne (hlen_le_h d le_rfl) hne
    apply hmin C'
    apply simpler_of_level hd1 hdM
    · intro h hdh
      refine ⟨hlen_le_h h hdh, fun hleq => ?_⟩
      have hψ_eq : ∀ ψ ∈ facesAt C h, (whWord i.1.1 i.1.2 P (C.word ψ)).length = (C.word ψ).length := by
        intro ψ hψ
        by_contra hneψ
        have hlt1 : (whWord i.1.1 i.1.2 P (C.word ψ)).length < (C.word ψ).length :=
          lt_of_le_of_ne (whWord_length_and_letters i.1.1 i.1.2 P hPi (C.word ψ) (C.word_ne ψ)
            (hword_cross ψ (facesAt_antitone C hdh hψ))).1 hneψ
        have hlt_sum := Finset.sum_lt_sum (fun ψ' hψ' =>
          (whWord_length_and_letters i.1.1 i.1.2 P hPi (C.word ψ') (C.word_ne ψ')
            (hword_cross ψ' (facesAt_antitone C hdh hψ'))).1) ⟨ψ, hψ, hlt1⟩
        rw [← hlen_eq_sum h] at hlt_sum
        change lengthAt C' h < lengthAt C h at hlt_sum
        omega
      have hsub : lettersAt C h ⊆ lettersAt C' h := by
        intro x hx
        obtain ⟨ψ, hψ, hxψ⟩ := Finset.mem_biUnion.mp hx
        have hx' := ((whWord_length_and_letters i.1.1 i.1.2 P hPi (C.word ψ) (C.word_ne ψ)
          (hword_cross ψ (facesAt_antitone C hdh hψ))).2 (hψ_eq ψ hψ)).1 hxψ
        refine Finset.mem_biUnion.mpr ⟨eFY.symm ψ, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hmult', eFY.apply_symm_apply]; exact (Finset.mem_filter.mp hψ).2⟩
        · rw [hword', eFY.apply_symm_apply]; exact hx'
      exact Finset.card_le_card hsub
    · exact Or.inl hlt
  have hψ_eq_d : ∀ ψ ∈ facesAt C d, (whWord i.1.1 i.1.2 P (C.word ψ)).length = (C.word ψ).length := by
    intro ψ hψ
    by_contra hneψ
    have hlt1 : (whWord i.1.1 i.1.2 P (C.word ψ)).length < (C.word ψ).length :=
      lt_of_le_of_ne (whWord_length_and_letters i.1.1 i.1.2 P hPi (C.word ψ) (C.word_ne ψ)
        (hword_cross ψ hψ)).1 hneψ
    have hlt_sum := Finset.sum_lt_sum (fun ψ' hψ' =>
      (whWord_length_and_letters i.1.1 i.1.2 P hPi (C.word ψ') (C.word_ne ψ')
        (hword_cross ψ' hψ')).1) ⟨ψ, hψ, hlt1⟩
    rw [← hlen_eq_sum d] at hlt_sum
    change lengthAt C' d < lengthAt C d at hlt_sum
    omega
  intro y hy
  obtain ⟨ψ, hψ, hpos, k, hor⟩ := hy
  have hprop := ((whWord_length_and_letters i.1.1 i.1.2 P hPi (C.word ψ) (C.word_ne ψ)
    (hword_cross ψ hψ)).2 (hψ_eq_d ψ hψ)).2 k
  have hPy : P y.1 = true := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; exact hprop.1 h1
    · rw [← h1]; exact hprop.2 h2
  simp only [P, dif_pos y.2, Subtype.eta] at hPy
  by_cases hne : y = i
  · rw [dif_neg (not_not.mpr hne)] at hPy; simp at hPy
  · rw [dif_pos hne, decide_eq_true_eq] at hPy
    exact ⟨hne, hPy⟩

/-- Corollary 4.3(a1): No self-turns at any level `1 ≤ d ≤ maxLevel C`. -/
private lemma no_self_turns (C : Counterexample) (hmin : ∀ C' : Counterexample, ¬ Simpler C' C)
    {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ maxLevel C) (i : Darts1 C) :
    ¬ hasTurnAt C d i.1 i.1 := by
  intro ht
  obtain ⟨ψ, hψ, hpos, k, hor⟩ := ht
  have hi_d : i.1.1 ∈ lettersAt C d := by
    refine Finset.mem_biUnion.mpr ⟨ψ, hψ, mem_wordLetters.mpr ?_⟩
    rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨((C.word ψ)[k]).2, by rw [← congrArg Prod.fst h1]; exact List.getElem_mem _⟩
    · exact ⟨((C.word ψ)[k]).2, by rw [← congrArg Prod.fst h1]; exact List.getElem_mem _⟩
  obtain ⟨hne, _⟩ := lemma_4_2 C hmin hd1 hdM i hi_d i ⟨ψ, hψ, hpos, k, hor⟩
  exact hne rfl

/-- Corollary 4.3(a2): Every turn graph `Γ_d` (`1 ≤ d ≤ maxLevel C`) is cut-vertex-free. -/
private lemma turnGraph_cutVertexFree (C : Counterexample) (hmin : ∀ C' : Counterexample, ¬ Simpler C' C)
    {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ maxLevel C)
    (u v w : Darts1 C)
    (huv_r : (turnGraph C d).Reachable u v) (huw_r : (turnGraph C d).Reachable u w)
    (huv : v ≠ u) (huw : w ≠ u) :
    ((turnGraph C d).induce {x : Darts1 C | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩ := by
  let G := turnGraph C d
  let Gind := G.induce {x : Darts1 C | x ≠ u}
  have hex_nb : ∀ {z : Darts1 C} (hzu : z ≠ u), G.Reachable u z →
      ∃ b : Darts1 C, G.Adj u b ∧ ∃ hbu : b ≠ u, Gind.Reachable ⟨b, hbu⟩ ⟨z, hzu⟩ := by
    intro z hzu hr
    obtain ⟨p⟩ := hr
    have hrec : ∀ n : ℕ, ∀ (q : G.Walk u z), q.length ≤ n →
        ∃ b : Darts1 C, G.Adj u b ∧ ∃ hbu : b ≠ u, Gind.Reachable ⟨b, hbu⟩ ⟨z, hzu⟩ := by
      intro n
      induction n with
      | zero =>
        intro q hq
        cases q with
        | nil => exact (hzu rfl).elim
        | cons _ _ => simp at hq
      | succ n ih =>
        intro q hq
        cases q with
        | nil => exact (hzu rfl).elim
        | @cons _ b _ hub q' =>
          by_cases hmem : u ∈ q'.support
          · let hdrop := q'.dropUntil u hmem
            have hlen_lt : hdrop.length ≤ q'.length := SimpleGraph.Walk.length_dropUntil_le_length q' hmem
            have hlen_le : hdrop.length ≤ n := by simp at hq; omega
            exact ih hdrop hlen_le
          · have hbu : b ≠ u := hub.ne.symm
            have hlift : ∀ {x y : Darts1 C} (r : G.Walk x y), u ∉ r.support →
                ∀ (hx : x ≠ u) (hy : y ≠ u), Gind.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
              intro x y r
              induction r with
              | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
              | @cons x₁ x₂ x₃ h₁₂ r' ihr =>
                intro hnot hx₁ hx₃
                have hx₂ : x₂ ≠ u := fun h => hnot (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support r'))
                have hnot' : u ∉ r'.support := fun h => hnot (List.mem_cons_of_mem _ h)
                have hadj_ind : Gind.Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := h₁₂
                exact SimpleGraph.Reachable.trans hadj_ind.reachable (ihr hnot' hx₂ hx₃)
            exact ⟨b, hub, hbu, hlift q' hmem hbu hzu⟩
    exact hrec p.length p le_rfl
  obtain ⟨v₁, hv₁_adj, hv₁_ne, hv₁_r⟩ := hex_nb huv huv_r
  obtain ⟨w₁, hw₁_adj, hw₁_ne, hw₁_r⟩ := hex_nb huw huw_r
  have hu_d : u.1.1 ∈ lettersAt C d := by
    obtain ⟨ψ, hψ, _, k, hor⟩ := hv₁_adj.2
    refine Finset.mem_biUnion.mpr ⟨ψ, hψ, mem_wordLetters.mpr ?_⟩
    rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨((C.word ψ)[k]).2, by rw [← congrArg Prod.fst h1]; exact List.getElem_mem _⟩
    · exact ⟨((C.word ψ)[(k.1 + 1) % (C.word ψ).length]'(Nat.mod_lt _ (C.word_ne ψ))).2,
        by rw [← congrArg Prod.fst h2]; exact List.getElem_mem _⟩
  obtain ⟨_, hv₁_j⟩ := lemma_4_2 C hmin hd1 hdM u hu_d v₁ hv₁_adj.2
  obtain ⟨_, hw₁_j⟩ := lemma_4_2 C hmin hd1 hdM u hu_d w₁ hw₁_adj.2
  exact hv₁_r.symm.trans (hv₁_j.symm.trans (hw₁_j.trans hw₁_r))

/-- Corollary 4.3(b): For every `a ∈ lettersAt C d`, `(a, false)` and `(a, true)` are in the same
connected component of `Γ_d`. -/
private lemma dart_pair_reachable (C : Counterexample) (hmin : ∀ C' : Counterexample, ¬ Simpler C' C)
    {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ maxLevel C) {a : ℕ} (ha : a ∈ lettersAt C d) :
    have ha1 : a ∈ lettersAt C 1 := lettersAt_antitone C hd1 ha
    (turnGraph C d).Reachable ⟨(a, false), ha1⟩ ⟨(a, true), ha1⟩ := by
  intro ha1
  obtain ⟨ψ, hψ, haψ⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨b, hb⟩ := mem_wordLetters.mp haψ
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hb
  let i : Darts1 C := ⟨(a, false), ha1⟩
  let j : Darts1 C := ⟨(a, true), ha1⟩
  have hex_turn : ∃ y : Darts1 C, hasTurnAt C d i.1 y.1 := by
    cases b
    · let d₂ := enterDart ((C.word ψ)[(k + 1) % (C.word ψ).length]'(Nat.mod_lt _ (C.word_ne ψ)))
      have hd₂ : d₂.1 ∈ lettersAt C 1 :=
        lettersAt_antitone C hd1 (Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ
          (mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩))
      refine ⟨⟨d₂, hd₂⟩, ψ, hψ, C.word_ne ψ, ⟨k, hk_lt⟩, Or.inl ⟨?_, rfl⟩⟩
      simp [i, exitDart, hk_eq]
    · let kprev := (k + (C.word ψ).length - 1) % (C.word ψ).length
      have hkprev_lt : kprev < (C.word ψ).length := Nat.mod_lt _ (C.word_ne ψ)
      have hkprev_next : (kprev + 1) % (C.word ψ).length = k := by
        dsimp only [kprev]
        by_cases hk0 : k = 0
        · subst hk0
          rw [zero_add]
          have hlt : (C.word ψ).length - 1 < (C.word ψ).length := by have := C.word_ne ψ; omega
          rw [Nat.mod_eq_of_lt hlt]
          have : (C.word ψ).length - 1 + 1 = (C.word ψ).length := by have := C.word_ne ψ; omega
          rw [this, Nat.mod_self]
        · have h1 : (k + (C.word ψ).length - 1) % (C.word ψ).length = k - 1 := by
            have : k + (C.word ψ).length - 1 = (k - 1) + (C.word ψ).length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : k - 1 + 1 = k := by omega
          rw [this, Nat.mod_eq_of_lt hk_lt]
      let d₁ := exitDart ((C.word ψ)[kprev]'hkprev_lt)
      have hd₁ : d₁.1 ∈ lettersAt C 1 :=
        lettersAt_antitone C hd1 (Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ
          (mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩))
      refine ⟨⟨d₁, hd₁⟩, ψ, hψ, C.word_ne ψ, ⟨kprev, hkprev_lt⟩, Or.inr ⟨rfl, ?_⟩⟩
      simp only [hkprev_next, hk_eq, enterDart, Bool.not_true, i]
  obtain ⟨y, hy⟩ := hex_turn
  obtain ⟨hne, hreach_ind⟩ := lemma_4_2 C hmin hd1 hdM i ha y hy
  have hadj : (turnGraph C d).Adj i y := ⟨hne.symm, hy⟩
  have hreach_full : (turnGraph C d).Reachable j y := by
    obtain ⟨p⟩ := hreach_ind
    exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  exact hadj.reachable.trans hreach_full.symm

open scoped Classical in
/-- Corollary 4.3(c): Under any vertex ordering `ord` of `Darts1 C`, the number of darts in `Γ_d`
that are neither minimum nor maximum in their `Γ_d`-component is at least `2 * (facesAt C d).card`. -/
private lemma corollary_4_3_c (hBal : BalancedTrivialHyp) (C : Counterexample)
    (hmin : ∀ C' : Counterexample, ¬ Simpler C' C)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C)))
    {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ maxLevel C) :
    let G := turnGraph C d
    let interior := Finset.univ.filter fun u : Darts1 C =>
      (∃ v : Darts1 C, G.Reachable u v ∧ ord v < ord u) ∧
      (∃ v : Darts1 C, G.Reachable u v ∧ ord u < ord v)
    2 * (facesAt C d).card ≤ interior.card := by
  intro G interior
  -- Every face ψ ∈ facesAt C d has all its darts in one connected component of G
  have hface_conn : ∀ ψ ∈ facesAt C d, ∀ (u v : Darts1 C),
      u.1.1 ∈ wordLetters (C.word ψ) → v.1.1 ∈ wordLetters (C.word ψ) → G.Reachable u v := by
    intro ψ hψ u v hu hv
    have hsame_a : ∀ (a : ℕ) (ha1 : a ∈ lettersAt C 1) (b₁ b₂ : Bool),
        a ∈ lettersAt C d → G.Reachable ⟨(a, b₁), ha1⟩ ⟨(a, b₂), ha1⟩ := by
      intro a ha1 b₁ b₂ had
      have hft := dart_pair_reachable C hmin hd1 hdM had
      cases b₁ <;> cases b₂
      · exact SimpleGraph.Reachable.refl _
      · exact hft
      · exact hft.symm
      · exact SimpleGraph.Reachable.refl _
    have hstep_r : ∀ k : Fin (C.word ψ).length,
        ∀ (h1 : ((C.word ψ)[k]).1 ∈ lettersAt C 1)
          (h2 : ((C.word ψ)[(k.1 + 1) % (C.word ψ).length]'(Nat.mod_lt _ (C.word_ne ψ))).1 ∈ lettersAt C 1),
        G.Reachable ⟨((C.word ψ)[k]), h1⟩
          ⟨(((C.word ψ)[(k.1 + 1) % (C.word ψ).length]'(Nat.mod_lt _ (C.word_ne ψ))).1,
            !((C.word ψ)[(k.1 + 1) % (C.word ψ).length]'(Nat.mod_lt _ (C.word_ne ψ))).2), h2⟩ := by
      intro k h1 h2
      let w := C.word ψ
      let d₁ : Darts1 C := ⟨w[k], h1⟩
      let d₂ : Darts1 C := ⟨enterDart (w[(k.1 + 1) % w.length]'(Nat.mod_lt _ (C.word_ne ψ))), h2⟩
      change G.Reachable d₁ d₂
      by_cases heq : d₁ = d₂
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, ψ, hψ, C.word_ne ψ, k, Or.inl ⟨rfl, rfl⟩⟩
    have hidx_r : ∀ (m : ℕ) (hm : m < (C.word ψ).length)
        (h0 : ((C.word ψ)[0]'(C.word_ne ψ)).1 ∈ lettersAt C 1)
        (hm1 : ((C.word ψ)[m]'hm).1 ∈ lettersAt C 1),
        G.Reachable ⟨((C.word ψ)[0]'(C.word_ne ψ)), h0⟩ ⟨((C.word ψ)[m]'hm), hm1⟩ := by
      intro m
      induction m with
      | zero => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm h0 hm1
        have hm_prev : ((C.word ψ)[m]'(by omega)).1 ∈ lettersAt C 1 := lettersAt_antitone C hd1
          (Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ (mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩))
        have hprev := ih (by omega) h0 hm_prev
        have hmod : (m + 1) % (C.word ψ).length = m + 1 := Nat.mod_eq_of_lt hm
        have hst := hstep_r ⟨m, by omega⟩ hm_prev (by simp only [hmod]; exact hm1)
        simp only [Fin.getElem_fin, hmod] at hst
        have hmem_d : ((C.word ψ)[m + 1]'hm).1 ∈ lettersAt C d :=
          Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ (mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩)
        have hflip := hsame_a ((C.word ψ)[m + 1]'hm).1 hm1
          (!((C.word ψ)[m + 1]'hm).2) ((C.word ψ)[m + 1]'hm).2 hmem_d
        exact hprev.trans (hst.trans hflip)
    have hto0 : ∀ (x : Darts1 C), x.1.1 ∈ wordLetters (C.word ψ) →
        ∀ (h0 : ((C.word ψ)[0]'(C.word_ne ψ)).1 ∈ lettersAt C 1),
        G.Reachable ⟨((C.word ψ)[0]'(C.word_ne ψ)), h0⟩ x := by
      intro x hx h0
      obtain ⟨b, hb⟩ := mem_wordLetters.mp hx
      obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp hb
      have hm1 : ((C.word ψ)[m]'hm).1 ∈ lettersAt C 1 := by rw [hmeq]; exact x.2
      have hr := hidx_r m hm h0 hm1
      have hmem_d : x.1.1 ∈ lettersAt C d :=
        Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ hx
      have hflip := hsame_a x.1.1 x.2 b x.1.2 hmem_d
      have hcast : (⟨(C.word ψ)[m]'hm, hm1⟩ : Darts1 C) = ⟨(x.1.1, b), x.2⟩ := Subtype.ext hmeq
      rw [hcast] at hr
      exact hr.trans hflip
    have h0 : ((C.word ψ)[0]'(C.word_ne ψ)).1 ∈ lettersAt C 1 := lettersAt_antitone C hd1
      (Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ (mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩))
    exact (hto0 u hu h0).symm.trans (hto0 v hv h0)
  -- Partition facesAt C d and interior by connected components of G
  let compOf : Darts1 C → G.ConnectedComponent := G.connectedComponentMk
  let faceComp : ∀ ψ ∈ facesAt C d, G.ConnectedComponent := fun ψ hψ =>
    compOf ⟨((C.word ψ)[0]'(C.word_ne ψ)), lettersAt_antitone C hd1
      (Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψ (mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩))⟩
  let FComp : G.ConnectedComponent → Finset C.FY := fun K =>
    (facesAt C d).filter fun ψ => ∃ hψ : ψ ∈ facesAt C d, faceComp ψ hψ = K
  let IComp : G.ConnectedComponent → Finset (Darts1 C) := fun K =>
    interior.filter fun u => compOf u = K
  have hF_sum : (facesAt C d).card = ∑ K : G.ConnectedComponent, (FComp K).card := by
    rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun ψ h1 h2 => by
      obtain ⟨_, hψ1, heq1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_filter.mp h2
      exact hne (heq1.symm.trans heq2))]
    congr 1; ext ψ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, FComp, Finset.mem_filter]
    constructor
    · intro hψ; exact ⟨faceComp ψ hψ, hψ, hψ, rfl⟩
    · rintro ⟨_, hψ, _⟩; exact hψ
  have hI_sum : interior.card = ∑ K : G.ConnectedComponent, (IComp K).card := by
    rw [← Finset.card_biUnion (fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun u h1 h2 => by
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    congr 1; ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, IComp, Finset.mem_filter]
    constructor
    · intro hu; exact ⟨compOf u, hu, rfl⟩
    · rintro ⟨_, hu, _⟩; exact hu
  rw [hF_sum, hI_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ => ?_
  by_cases hFK : (FComp K).Nonempty
  · have hFK_sub : FComp K ⊆ facesAt C d := Finset.filter_subset _ _
    have hlt := lemma_4_1 hBal C hmin hd1 hdM (FComp K) hFK hFK_sub
    let EK : Finset ℕ := (FComp K).biUnion fun ψ => wordLetters (C.word ψ)
    have hEK_lt : (FComp K).card < EK.card := hlt
    let DK : Finset (Darts1 C) := (Finset.univ : Finset (Darts1 C)).filter fun u => compOf u = K
    have hEK_sub_DK : ∀ a ∈ EK, ∀ b : Bool, ∃ h1 : a ∈ lettersAt C 1, (⟨(a, b), h1⟩ : Darts1 C) ∈ DK := by
      intro a ha b
      obtain ⟨ψ, hψK, haψ⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨hψd, hψ_comp⟩ := (Finset.mem_filter.mp hψK).2
      have ha1 : a ∈ lettersAt C 1 := lettersAt_antitone C hd1
        (Finset.subset_biUnion_of_mem (fun ψ => wordLetters (C.word ψ)) hψd haψ)
      refine ⟨ha1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← hψ_comp]
      apply SimpleGraph.ConnectedComponent.eq.mpr
      exact hface_conn ψ hψd _ _ haψ (mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩)
    have h2EK_le_DK : 2 * EK.card ≤ DK.card := by
      let f : EK × Bool → Darts1 C := fun p => ⟨(p.1.1, p.2), (hEK_sub_DK p.1.1 p.1.2 p.2).choose⟩
      have hf_mem : ∀ p ∈ (Finset.univ : Finset (EK × Bool)), f p ∈ DK := fun p _ =>
        (hEK_sub_DK p.1.1 p.1.2 p.2).choose_spec
      have hf_inj : Set.InjOn f (Finset.univ : Finset (EK × Bool)) := by
        intro p₁ _ p₂ _ heq
        have hv := congrArg Subtype.val heq
        exact Prod.ext (Subtype.ext (Prod.mk.inj hv).1) (Prod.mk.inj hv).2
      have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hcard
      omega
    have hDK_ne : DK.Nonempty := by
      obtain ⟨ψ₀, hψ₀⟩ := hFK
      have hne_E : EK.Nonempty := by
        have ha : ((C.word ψ₀)[0]'(C.word_ne ψ₀)).1 ∈ EK :=
          Finset.mem_biUnion.mpr ⟨ψ₀, hψ₀, mem_wordLetters.mpr ⟨_, List.getElem_mem _⟩⟩
        exact ⟨_, ha⟩
      obtain ⟨a₀, ha₀⟩ := hne_E
      exact ⟨_, (hEK_sub_DK a₀ ha₀ false).choose_spec⟩
    -- Remove ord-min and ord-max of DK; every remaining element is in IComp K
    obtain ⟨uMin, huMin_mem, huMin_le⟩ := Finset.exists_min_image DK ord hDK_ne
    obtain ⟨uMax, huMax_mem, huMax_ge⟩ := Finset.exists_max_image DK ord hDK_ne
    have hsub_IComp : (DK.erase uMin).erase uMax ⊆ IComp K := by
      intro u hu
      have hu1 := Finset.mem_erase.mp hu
      have hu2 := Finset.mem_erase.mp hu1.2
      have hu_DK := hu2.2
      have hu_K : compOf u = K := (Finset.mem_filter.mp hu_DK).2
      have hmin_r : G.Reachable u uMin := SimpleGraph.ConnectedComponent.eq.mp (hu_K.trans (Finset.mem_filter.mp huMin_mem).2.symm)
      have hmax_r : G.Reachable u uMax := SimpleGraph.ConnectedComponent.eq.mp (hu_K.trans (Finset.mem_filter.mp huMax_mem).2.symm)
      have hmin_lt : ord uMin < ord u :=
        lt_of_le_of_ne (huMin_le u hu_DK) (fun heq => hu2.1 (ord.injective heq).symm)
      have hmax_lt : ord u < ord uMax :=
        lt_of_le_of_ne (huMax_ge u hu_DK) (fun heq => hu1.1 (ord.injective heq))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨uMin, hmin_r, hmin_lt⟩, ⟨uMax, hmax_r, hmax_lt⟩⟩, hu_K⟩
    have hcard_er : DK.card - 2 ≤ ((DK.erase uMin).erase uMax).card := by
      have h1 : (DK.erase uMin).card = DK.card - 1 := Finset.card_erase_of_mem huMin_mem
      have h2 : ((DK.erase uMin).erase uMax).card ≥ (DK.erase uMin).card - 1 := by
        by_cases hm : uMax ∈ DK.erase uMin
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      omega
    have hle := Finset.card_le_card hsub_IComp
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFK, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-! ### Section 6: Move 3 — Tietze Edge Splitting (Lemma 6.1) -/

/-- Vertex at the endpoint of dart `(e, b)`: `tgt e` if `b = true`, `src e` if `b = false`. -/
def dartVert (C : Counterexample) (p : C.EX × Bool) : C.VX :=
  if p.2 then C.tgt p.1 else C.src p.1

/-- An edge of `X` is active (belongs to subcomplex `P`) iff some face walk traverses it. -/
def ActiveEdge (C : Counterexample) (e : C.EX) : Prop :=
  ∃ (φ : C.FX) (b : Bool), (e, b) ∈ C.walk φ

/-- A vertex of `X` is active (belongs to `P`) iff it is incident to some active edge. -/
def ActiveVert (C : Counterexample) (v : C.VX) : Prop :=
  ∃ e : C.EX, ActiveEdge C e ∧ (C.src e = v ∨ C.tgt e = v)

private lemma activeEdge_letter_mem (C : Counterexample) {e : C.EX} (he : ActiveEdge C e) :
    C.fE e ∈ lettersAt C 1 := by
  obtain ⟨φ, b, hb⟩ := he
  have hmult : 1 ≤ mult C (C.fF φ) :=
    Finset.card_pos.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hface : C.fF φ ∈ facesAt C 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult⟩
  have hmem : (C.fE e, b) ∈ C.word (C.fF φ) := by
    rw [← C.walk_map φ]; exact List.mem_map.mpr ⟨(e, b), hb, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨C.fF φ, hface, mem_wordLetters.mpr ⟨b, hmem⟩⟩

/-- Label of an active dart `(e, b)` in `Darts1 C`. -/
def dartLabel (C : Counterexample) (e : {e : C.EX // ActiveEdge C e}) (b : Bool) : Darts1 C :=
  ⟨(C.fE e.1, b), activeEdge_letter_mem C e.2⟩

/-- A dart `(e, b)` of `P` is marked under `ord` iff at its vertex `v = dartVert (e, b)`,
there exist active darts with strictly smaller and strictly larger `ord`-labels. -/
def isMarkedDart (C : Counterexample) (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C)))
    (e : {e : C.EX // ActiveEdge C e}) (b : Bool) : Prop :=
  let v := dartVert C (e.1, b)
  let i := dartLabel C e b
  (∃ (e₁ : {e : C.EX // ActiveEdge C e}) (b₁ : Bool),
    dartVert C (e₁.1, b₁) = v ∧ ord (dartLabel C e₁ b₁) < ord i) ∧
  (∃ (e₂ : {e : C.EX // ActiveEdge C e}) (b₂ : Bool),
    dartVert C (e₂.1, b₂) = v ∧ ord i < ord (dartLabel C e₂ b₂))

/-- Partner dart label at the `(a, s_i)`-end of occurrence `k` in word `w`. -/
private def partnerDart (s_i : Bool) (w : List (ℕ × Bool)) (hw : 0 < w.length) (k : Fin w.length) : ℕ × Bool :=
  if (w[k]).2 = s_i then
    enterDart (w[(k.1 + 1) % w.length]'(Nat.mod_lt _ hw))
  else
    exitDart (w[(k.1 + w.length - 1) % w.length]'(Nat.mod_lt _ hw))

/-- Whether index `k` of word `w` has a partner dart earlier than `i` under `ord`. -/
private def isEarlyIdx (C : Counterexample) (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C)))
    (i : Darts1 C) (w : List (ℕ × Bool)) (hw : 0 < w.length) (k : Fin w.length) : Bool :=
  let y := partnerDart i.1.2 w hw k
  if hy : y.1 ∈ lettersAt C 1 then decide (ord ⟨y, hy⟩ < ord i) else false

/-- Word rewrite under the Tietze split at dart `i`: shift all letters by `+1`, and replace
early occurrences of `i.1.1` by the fresh letter `0`. -/
private def tietzeWord (C : Counterexample) (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C)))
    (i : Darts1 C) (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  if hw : 0 < w.length then
    (List.finRange w.length).map fun k =>
      let p := w[k]
      if p.1 = i.1.1 ∧ isEarlyIdx C ord i w hw k = true then (0, p.2)
      else (p.1 + 1, p.2)
  else []

private lemma tietzeWord_length (C : Counterexample) (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C)))
    (i : Darts1 C) (w : List (ℕ × Bool)) :
    (tietzeWord C ord i w).length = w.length := by
  dsimp only [tietzeWord]
  split_ifs with hw
  · simp
  · have h0 : ([] : List (ℕ × Bool)).length = 0 := rfl; omega

private lemma fg_mk_cons (p : ℕ × Bool) (l : List (ℕ × Bool)) :
    FreeGroup.mk (p :: l) = FreeGroup.mk [p] * FreeGroup.mk l := rfl

private lemma cycPrev_next {L k : ℕ} (hL : 0 < L) (hk : k < L) :
    ((k + L - 1) % L + 1) % L = k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [zero_add]
    have hlt : L - 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hadd : L - 1 + 1 = L := by omega
    rw [hadd, Nat.mod_self]
  · have h1 : (k + L - 1) % L = k - 1 := by
      have : k + L - 1 = (k - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have hadd : k - 1 + 1 = k := by omega
    rw [hadd, Nat.mod_eq_of_lt hk]

private lemma cycNext_prev {L k : ℕ} (hL : 0 < L) (hk : k < L) :
    ((k + 1) % L + L - 1) % L = k := by
  by_cases hlt : k + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]
    have : k + 1 + L - 1 = k + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hk' : k + 1 = L := by omega
    rw [hk', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma stepStart_eq_dartVert (C : Counterexample) (p : C.EX × Bool) :
    stepStart C.src C.tgt p = dartVert C (p.1, !p.2) := by
  rcases p with ⟨e, b⟩; cases b <;> rfl

private lemma stepEnd_eq_dartVert (C : Counterexample) (p : C.EX × Bool) :
    stepEnd C.src C.tgt p = dartVert C (p.1, p.2) := by
  rcases p with ⟨e, b⟩; cases b <;> rfl

private lemma tietze_ambient (C : Counterexample) (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C)))
    (i : Darts1 C) :
    let a := i.1.1
    let rB : FreeGroup ℕ := FreeGroup.of (a + 1) * (FreeGroup.of 0)⁻¹
    let unsplitFG : FreeGroup ℕ →* FreeGroup ℕ :=
      FreeGroup.lift fun n => match n with | 0 => FreeGroup.of a | k + 1 => FreeGroup.of k
    ∃ amb' : AmbientPres,
      ∃ (rel' : Option C.FY → amb'.R),
        Function.Injective rel' ∧
        (rel' none).1 = rB ∧
        (∀ ψ : C.FY, (rel' (some ψ)).1 = FreeGroup.mk (tietzeWord C ord i (C.word ψ))) ∧
        (∀ ψ : C.FY, unsplitFG (rel' (some ψ)).1 = (C.rel ψ).1) := by
  classical
  intro a rB unsplitFG
  let shiftFG : FreeGroup ℕ →* FreeGroup ℕ := FreeGroup.map Nat.succ
  have hunsplit_shift : ∀ w : FreeGroup ℕ, unsplitFG (shiftFG w) = w := by
    have hcomp : unsplitFG.comp shiftFG = MonoidHom.id _ :=
      FreeGroup.ext_hom _ _ fun n => by simp [unsplitFG, shiftFG]
    exact DFunLike.congr_fun hcomp
  have hunsplit_tietze : ∀ w : List (ℕ × Bool),
      unsplitFG (FreeGroup.mk (tietzeWord C ord i w)) = FreeGroup.mk w := by
    intro w
    by_cases hw : 0 < w.length
    · have hgen : ∀ (l : List (Fin w.length)),
          unsplitFG (FreeGroup.mk (l.map fun k =>
            if (w[k]).1 = a ∧ isEarlyIdx C ord i w hw k = true then (0, (w[k]).2)
            else ((w[k]).1 + 1, (w[k]).2))) =
          FreeGroup.mk (l.map fun k => w[k]) := by
        intro l
        induction l with
        | nil => rfl
        | cons k t ih =>
          simp only [List.map_cons]
          conv_lhs => rw [fg_mk_cons]
          conv_rhs => rw [fg_mk_cons]
          rw [map_mul, ih]
          congr 1
          by_cases hcond : (w[k]).1 = a ∧ isEarlyIdx C ord i w hw k = true
          · rw [if_pos hcond]
            rcases hb : (w[k]).2 with _ | _
            · have hinv1 : FreeGroup.mk [(0, false)] = (FreeGroup.of 0)⁻¹ := by
                simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
              have hinv2 : FreeGroup.mk [w[k]] = (FreeGroup.of a)⁻¹ := by
                have hw_eq : w[k] = (a, false) := Prod.ext hcond.1 hb
                rw [hw_eq]; simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
              rw [hinv1, hinv2, map_inv]; simp [unsplitFG]
            · have hw_eq : w[k] = (a, true) := Prod.ext hcond.1 hb
              rw [hw_eq]; simp [unsplitFG, FreeGroup.of]
          · rw [if_neg hcond]
            rcases hb : (w[k]).2 with _ | _
            · have hinv1 : FreeGroup.mk [((w[k]).1 + 1, false)] = (FreeGroup.of ((w[k]).1 + 1))⁻¹ := by
                simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
              have hinv2 : FreeGroup.mk [w[k]] = (FreeGroup.of (w[k]).1)⁻¹ := by
                have hw_eq : w[k] = ((w[k]).1, false) := Prod.ext rfl hb
                rw [hw_eq]; simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
              rw [hinv1, hinv2, map_inv]; simp [unsplitFG]
            · have hw_eq : w[k] = ((w[k]).1, true) := Prod.ext rfl hb
              have hof1 : FreeGroup.mk [((w[k]).1 + 1, true)] = FreeGroup.of ((w[k]).1 + 1) := rfl
              have hof2 : FreeGroup.mk [w[k]] = FreeGroup.of (w[k]).1 := by rw [hw_eq]; rfl
              rw [hof1, hof2]; simp [unsplitFG]
      dsimp only [tietzeWord]
      rw [dif_pos hw, hgen]
      congr 1
      apply List.ext_getElem (by simp); intro k _ _; simp
    · have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp [tietzeWord]; rfl
  let liftRel : C.amb.R → FreeGroup ℕ := fun r =>
    if h : ∃ ψ : C.FY, C.rel ψ = r then
      FreeGroup.mk (tietzeWord C ord i (C.word (Classical.choose h)))
    else shiftFG r.1
  have hunsplit_liftRel : ∀ r : C.amb.R, unsplitFG (liftRel r) = r.1 := by
    intro r
    dsimp only [liftRel]
    split_ifs with h
    · rw [hunsplit_tietze, C.word_eval, Classical.choose_spec h]
    · exact hunsplit_shift r.1
  have hliftRel_inj : Function.Injective liftRel := fun r₁ r₂ heq =>
    Subtype.ext ((hunsplit_liftRel r₁).symm.trans (congrArg unsplitFG heq |>.trans (hunsplit_liftRel r₂)))
  have hunsplit_rB : unsplitFG rB = 1 := by simp [rB, unsplitFG]
  have hrB_notMem : rB ∉ Set.range liftRel := by
    rintro ⟨r, hr⟩
    have h1 : r.1 = 1 := (hunsplit_liftRel r).symm.trans (hr ▸ hunsplit_rB)
    exact C.amb.one_not_mem (h1 ▸ r.2)
  let R' : Set (FreeGroup ℕ) := Set.range liftRel ∪ {rB}
  have hR'_top : Subgroup.normalClosure R' = ⊤ := by
    rw [eq_top_iff]
    let N := Subgroup.normalClosure R'
    have hrB_mem : rB ∈ N := Subgroup.subset_normalClosure (Or.inr rfl)
    -- In FreeGroup ℕ ⧸ N, of 0 = of (a + 1), so mk(tietzeWord w) = mk(shiftFG (mk w))
    let qN : FreeGroup ℕ →* PresentedGroup R' := PresentedGroup.mk R'
    have h0_eq_a1 : qN (FreeGroup.of 0) = qN (FreeGroup.of (a + 1)) := by
      have h1 : qN rB = 1 := (PresentedGroup.mk_eq_one_iff).mpr hrB_mem
      simp only [rB, map_mul, map_inv] at h1
      exact (mul_inv_eq_one.mp h1).symm
    have hqN_tietze : ∀ w : List (ℕ × Bool),
        qN (FreeGroup.mk (tietzeWord C ord i w)) = qN (shiftFG (FreeGroup.mk w)) := by
      intro w
      by_cases hw : 0 < w.length
      · have hgen : ∀ (l : List (Fin w.length)),
            qN (FreeGroup.mk (l.map fun k =>
              if (w[k]).1 = a ∧ isEarlyIdx C ord i w hw k = true then (0, (w[k]).2)
              else ((w[k]).1 + 1, (w[k]).2))) =
            qN (shiftFG (FreeGroup.mk (l.map fun k => w[k]))) := by
          intro l
          induction l with
          | nil => rfl
          | cons k t ih =>
            simp only [List.map_cons]
            conv_lhs => rw [fg_mk_cons]
            conv_rhs => rw [fg_mk_cons]
            rw [map_mul, map_mul, map_mul, ih]
            congr 1
            by_cases hcond : (w[k]).1 = a ∧ isEarlyIdx C ord i w hw k = true
            · rw [if_pos hcond]
              rcases hb : (w[k]).2 with _ | _
              · have hinv1 : FreeGroup.mk [(0, false)] = (FreeGroup.of 0)⁻¹ := by
                  simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
                have hinv2 : FreeGroup.mk [w[k]] = (FreeGroup.of a)⁻¹ := by
                  have hw_eq : w[k] = (a, false) := Prod.ext hcond.1 hb
                  rw [hw_eq]; simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
                rw [hinv1, hinv2, map_inv, map_inv, map_inv, h0_eq_a1]; rfl
              · have hw_eq : w[k] = (a, true) := Prod.ext hcond.1 hb
                rw [hw_eq]; exact h0_eq_a1
            · rw [if_neg hcond]
              rcases hb : (w[k]).2 with _ | _
              · have hinv1 : FreeGroup.mk [((w[k]).1 + 1, false)] = (FreeGroup.of ((w[k]).1 + 1))⁻¹ := by
                  simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
                have hinv2 : FreeGroup.mk [w[k]] = (FreeGroup.of (w[k]).1)⁻¹ := by
                  have hw_eq : w[k] = ((w[k]).1, false) := Prod.ext rfl hb
                  rw [hw_eq]; simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
                rw [hinv1, hinv2, map_inv, map_inv, map_inv]; rfl
              · have hw_eq : w[k] = ((w[k]).1, true) := Prod.ext rfl hb
                have hof1 : FreeGroup.mk [((w[k]).1 + 1, true)] = FreeGroup.of ((w[k]).1 + 1) := rfl
                have hof2 : FreeGroup.mk [w[k]] = FreeGroup.of (w[k]).1 := by rw [hw_eq]; rfl
                rw [hof1, hof2]; rfl
        dsimp only [tietzeWord]
        rw [dif_pos hw, hgen]
        congr 3
        apply List.ext_getElem (by simp); intro k _ _; simp
      · have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; simp [tietzeWord]; rfl
    have hshift_in : ∀ w : FreeGroup ℕ, shiftFG w ∈ N := by
      have hle : Subgroup.normalClosure C.amb.R ≤ N.comap shiftFG := by
        apply Subgroup.normalClosure_le_normal
        intro r hr
        change shiftFG r ∈ N
        rw [← PresentedGroup.mk_eq_one_iff]
        have hlr : qN (liftRel ⟨r, hr⟩) = 1 :=
          (PresentedGroup.mk_eq_one_iff).mpr (Subgroup.subset_normalClosure (Or.inl ⟨⟨r, hr⟩, rfl⟩))
        have heq : qN (liftRel ⟨r, hr⟩) = qN (shiftFG r) := by
          dsimp only [liftRel]
          split_ifs with h
          · rw [hqN_tietze, C.word_eval, Classical.choose_spec h]
          · rfl
        exact heq.symm.trans hlr
      intro w
      have hw : w ∈ Subgroup.normalClosure C.amb.R := by rw [C.amb.hR_top]; trivial
      exact hle hw
    have hgen_in : ∀ m : ℕ, FreeGroup.of m ∈ N := by
      intro m
      cases m with
      | zero =>
        rw [← PresentedGroup.mk_eq_one_iff, h0_eq_a1, PresentedGroup.mk_eq_one_iff]
        exact hshift_in (FreeGroup.of a)
      | succ k => exact hshift_in (FreeGroup.of k)
    have hmem_all : ∀ x : FreeGroup ℕ, x ∈ N := by
      intro x
      induction x using FreeGroup.induction_on with
      | C1 => exact N.one_mem
      | of m => exact hgen_in m
      | inv_of m => exact N.inv_mem (hgen_in m)
      | mul x y hx hy => exact N.mul_mem hx hy
    exact fun x _ => hmem_all x
  have hR'_ab : Function.Injective (abMap R') := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    let q_ab : FreeAbelianGroup ℕ →+ FreeAbelianGroup ℕ :=
      FreeAbelianGroup.lift fun n => match n with
        | 0 => FreeAbelianGroup.of a
        | k + 1 => FreeAbelianGroup.of k
    have hq_unsplit : ∀ w : FreeGroup ℕ, q_ab (abℕ w).toAdd = (abℕ (unsplitFG w)).toAdd := by
      intro w
      induction w using FreeGroup.induction_on with
      | C1 => simp [abℕ]
      | of n => cases n <;> simp [abℕ, q_ab, unsplitFG]
      | inv_of n => cases n <;> simp [abℕ, q_ab, unsplitFG]
      | mul x y hx hy => simp [abℕ, hx, hy]
    let projR : R' → Option C.amb.R := fun x =>
      if h : ∃ r : C.amb.R, liftRel r = x.1 then some (Classical.choose h) else none
    let mapToR : FreeAbelianGroup R' →+ FreeAbelianGroup C.amb.R :=
      FreeAbelianGroup.lift fun x => match projR x with
        | some r => FreeAbelianGroup.of r
        | none => 0
    have hcomp_q : q_ab.comp (abMap R') = (abMap C.amb.R).comp mapToR := by
      apply AddMonoidHom.ext; intro z
      induction z using FreeAbelianGroup.induction_on with
      | zero => simp
      | of x =>
        simp only [AddMonoidHom.comp_apply, abMap, mapToR, FreeAbelianGroup.lift_apply_of]
        rw [hq_unsplit]
        dsimp only [projR]
        split_ifs with h
        · have hx_eq : x.1 = liftRel (Classical.choose h) := (Classical.choose_spec h).symm
          conv_lhs => rw [hx_eq]
          rw [hunsplit_liftRel]; simp
        · have hx_rB : x.1 = rB := by
            rcases x.2 with h1 | h2
            · exact (h h1).elim
            · exact h2
          rw [hx_rB, hunsplit_rB]; simp [abℕ]
      | neg x hx => rw [map_neg, map_neg, hx]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hmap0 : mapToR d = 0 := by
      apply C.amb.hR_ab
      rw [map_zero]
      have hc := DFunLike.congr_fun hcomp_q d
      simp only [AddMonoidHom.comp_apply, hd, map_zero] at hc
      exact hc.symm
    let df := FreeAbelianGroup.equivFinsupp R' d
    have hd_eq : d = ∑ x ∈ df.support, df x • FreeAbelianGroup.of x := by
      apply (FreeAbelianGroup.equivFinsupp R').injective
      change df = (FreeAbelianGroup.equivFinsupp R') (∑ x ∈ df.support, df x • FreeAbelianGroup.of x)
      rw [map_sum]; conv_lhs => rw [← Finsupp.sum_single df]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_zsmul, FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of]
      simp [Finsupp.smul_single]
    have hcoeff_lift : ∀ r : C.amb.R, ∀ hx : liftRel r ∈ R', df ⟨liftRel r, hx⟩ = 0 := by
      intro r hx
      have hcoef := congrArg (fun z => (FreeAbelianGroup.equivFinsupp C.amb.R z) r) hmap0
      rw [hd_eq] at hcoef
      simp only [map_sum, map_zsmul, mapToR, FreeAbelianGroup.lift_apply_of, map_zero,
        Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoef
      have hterm : ∀ x ∈ df.support,
          df x * (FreeAbelianGroup.equivFinsupp C.amb.R (match projR x with
            | some r' => FreeAbelianGroup.of r'
            | none => 0)) r =
          if x = ⟨liftRel r, hx⟩ then df ⟨liftRel r, hx⟩ else 0 := by
        intro x _
        by_cases hxr : x = ⟨liftRel r, hx⟩
        · subst hxr
          have hex : ∃ r' : C.amb.R, liftRel r' = liftRel r := ⟨r, rfl⟩
          have hch : Classical.choose hex = r := hliftRel_inj (Classical.choose_spec hex)
          simp only [projR, dif_pos hex, hch, ↓reduceIte, FreeAbelianGroup.equivFinsupp_apply,
            FreeAbelianGroup.toFinsupp_of, Finsupp.single_eq_same, mul_one]
        · rw [if_neg hxr]
          dsimp only [projR]
          split_ifs with hex
          · have hne : Classical.choose hex ≠ r := fun heq =>
              hxr (Subtype.ext ((Classical.choose_spec hex).symm.trans (heq ▸ rfl)))
            simp [hne]
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoef
      by_cases hm : (⟨liftRel r, hx⟩ : R') ∈ df.support
      · rwa [if_pos hm] at hcoef
      · exact Finsupp.notMem_support_iff.mp hm
    have hrB_mem : rB ∈ R' := Or.inr rfl
    have hcoeff_rB : df ⟨rB, hrB_mem⟩ = 0 := by
      have h0 : (FreeAbelianGroup.equivFinsupp ℕ (abMap R' d)) 0 = 0 := by rw [hd]; simp
      rw [hd_eq] at h0
      simp only [map_sum, map_zsmul, abMap, FreeAbelianGroup.lift_apply_of,
        Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      have hterm : ∀ x ∈ df.support,
          df x * (FreeAbelianGroup.equivFinsupp ℕ (abℕ x.1).toAdd) 0 =
          if x = ⟨rB, hrB_mem⟩ then -df ⟨rB, hrB_mem⟩ else 0 := by
        intro x _
        by_cases hxr : x = ⟨rB, hrB_mem⟩
        · subst hxr
          rw [if_pos rfl]
          have hval : (FreeAbelianGroup.equivFinsupp ℕ (abℕ rB).toAdd) 0 = -1 := by
            simp [rB, abℕ]
          rw [hval]; ring
        · rw [if_neg hxr]
          rcases x.2 with ⟨r, hr⟩ | hr
          · have hxeq : x = ⟨liftRel r, Or.inl ⟨r, rfl⟩⟩ := Subtype.ext hr.symm
            rw [hxeq, hcoeff_lift r (Or.inl ⟨r, rfl⟩), zero_mul]
          · exact (hxr (Subtype.ext hr)).elim
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      by_cases hm : (⟨rB, hrB_mem⟩ : R') ∈ df.support
      · rw [if_pos hm] at h0; omega
      · exact Finsupp.notMem_support_iff.mp hm
    apply (FreeAbelianGroup.equivFinsupp R').injective
    rw [map_zero]; ext x
    change df x = 0
    rcases x.2 with ⟨r, hr⟩ | hr
    · have hxeq : x = ⟨liftRel r, Or.inl ⟨r, rfl⟩⟩ := Subtype.ext hr.symm
      rw [hxeq]; exact hcoeff_lift r _
    · have hxeq : x = ⟨rB, hrB_mem⟩ := Subtype.ext hr
      rw [hxeq]; exact hcoeff_rB
  let amb' : AmbientPres := ⟨R', hR'_top, hR'_ab⟩
  let rel' : Option C.FY → amb'.R := fun o => match o with
    | none => ⟨rB, Or.inr rfl⟩
    | some ψ => ⟨liftRel (C.rel ψ), Or.inl ⟨C.rel ψ, rfl⟩⟩
  have hrel'_some_eq : ∀ ψ : C.FY, (rel' (some ψ)).1 = FreeGroup.mk (tietzeWord C ord i (C.word ψ)) := by
    intro ψ
    change liftRel (C.rel ψ) = _
    have hex : ∃ ψ' : C.FY, C.rel ψ' = C.rel ψ := ⟨ψ, rfl⟩
    simp only [liftRel, dif_pos hex]
    have hch : Classical.choose hex = ψ := C.rel_inj (Classical.choose_spec hex)
    generalize Classical.choose hex = ψ' at hch
    subst hch; rfl
  refine ⟨amb', rel', ?_, rfl, hrel'_some_eq, ?_⟩
  · intro o₁ o₂ heq
    cases o₁ <;> cases o₂
    · rfl
    · exact (hrB_notMem ⟨C.rel _, (congrArg Subtype.val heq).symm⟩).elim
    · exact (hrB_notMem ⟨C.rel _, congrArg Subtype.val heq⟩).elim
    · exact congrArg some (C.rel_inj (hliftRel_inj (congrArg Subtype.val heq)))
  · intro ψ
    rw [hrel'_some_eq ψ, hunsplit_tietze, C.word_eval ψ]

private def tietzeEarlyStep (C : Counterexample)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C))) (i : Darts1 C)
    (φ : C.FX) (k : Fin (C.walk φ).length) : Bool :=
  decide (C.fE ((C.walk φ)[k]).1 = i.1.1) &&
    isEarlyIdx C ord i (C.word (C.fF φ)) (C.word_ne _)
      (finCongr (by rw [← C.walk_map φ, List.length_map]) k)

private def tietzeHasEarly (C : Counterexample)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C))) (i : Darts1 C) (e : C.EX) : Prop :=
  ∃ (φ : C.FX) (k : Fin (C.walk φ).length), ((C.walk φ)[k]).1 = e ∧ tietzeEarlyStep C ord i φ k = true

private def tietzeHasLate (C : Counterexample)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C))) (i : Darts1 C) (e : C.EX) : Prop :=
  ∃ (φ : C.FX) (k : Fin (C.walk φ).length), ((C.walk φ)[k]).1 = e ∧ tietzeEarlyStep C ord i φ k = false

private def tietzeIsMixed (C : Counterexample)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C))) (i : Darts1 C) (e : C.EX) : Prop :=
  tietzeHasEarly C ord i e ∧ tietzeHasLate C ord i e

/-- Helper: presented-group retraction `ιG : G →* G'`, `πG : G' →* G` for Tietze splitting. -/
private lemma tietze_presented_retract (C : Counterexample)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C))) (i : Darts1 C)
    (amb' : AmbientPres) (rel' : Option C.FY → amb'.R)
    (hrel'_none : (rel' none).1 = FreeGroup.of (i.1.1 + 1) * (FreeGroup.of 0)⁻¹)
    (hrel'_some : ∀ ψ : C.FY, (rel' (some ψ)).1 = FreeGroup.mk (tietzeWord C ord i (C.word ψ)))
    (hunsplit_some : ∀ ψ : C.FY,
      (FreeGroup.lift fun n => match n with | 0 => FreeGroup.of i.1.1 | k + 1 => FreeGroup.of k) (rel' (some ψ)).1 = (C.rel ψ).1) :
    let relSet : Set (FreeGroup ℕ) := Set.range fun ψ : C.FY => (C.rel ψ).1
    let relSet' : Set (FreeGroup ℕ) := Set.range fun o : Option C.FY => (rel' o).1
    ∃ (ιG : PresentedGroup relSet →* PresentedGroup relSet')
      (πG : PresentedGroup relSet' →* PresentedGroup relSet),
      (∀ n : ℕ, ιG (PresentedGroup.of n) = PresentedGroup.of (n + 1)) ∧
      (PresentedGroup.of 0 : PresentedGroup relSet') = PresentedGroup.of (i.1.1 + 1) ∧
      (∀ g : PresentedGroup relSet, πG (ιG g) = g) := by
  intro relSet relSet'
  let a := i.1.1
  have h0_eq_a1_G' : (PresentedGroup.of 0 : PresentedGroup relSet') = PresentedGroup.of (a + 1) := by
    have h1 : PresentedGroup.mk relSet' (FreeGroup.of (a + 1) * (FreeGroup.of 0)⁻¹) = 1 := by
      rw [PresentedGroup.mk_eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨none, hrel'_none⟩
    simp only [map_mul, map_inv] at h1
    exact (mul_inv_eq_one.mp h1).symm
  let ιG : PresentedGroup relSet →* PresentedGroup relSet' :=
    PresentedGroup.toGroup (f := fun n => PresentedGroup.of (n + 1)) (by
      rintro _ ⟨ψ, rfl⟩
      have hcomp : FreeGroup.lift (fun n => (PresentedGroup.of (n + 1) : PresentedGroup relSet')) =
          (PresentedGroup.mk relSet').comp (FreeGroup.map Nat.succ) :=
        FreeGroup.ext_hom _ _ fun n => rfl
      rw [hcomp, MonoidHom.comp_apply]
      have hq_eq : PresentedGroup.mk relSet' (FreeGroup.map Nat.succ (C.rel ψ).1) =
          PresentedGroup.mk relSet' (rel' (some ψ)).1 := by
        rw [← C.word_eval ψ, hrel'_some ψ]
        have hgen : ∀ (l : List (Fin (C.word ψ).length)),
            PresentedGroup.mk relSet' (FreeGroup.map Nat.succ (FreeGroup.mk (l.map fun k => (C.word ψ)[k]))) =
            PresentedGroup.mk relSet' (FreeGroup.mk (l.map fun k =>
              if ((C.word ψ)[k]).1 = a ∧ isEarlyIdx C ord i (C.word ψ) (C.word_ne ψ) k = true then (0, ((C.word ψ)[k]).2)
              else (((C.word ψ)[k]).1 + 1, ((C.word ψ)[k]).2))) := by
          intro l
          induction l with
          | nil => rfl
          | cons k t ih =>
            simp only [List.map_cons]
            conv_lhs => rw [fg_mk_cons]
            conv_rhs => rw [fg_mk_cons]
            rw [map_mul, map_mul, map_mul, ih]
            congr 1
            by_cases hcond : ((C.word ψ)[k]).1 = a ∧ isEarlyIdx C ord i (C.word ψ) (C.word_ne ψ) k = true
            · rw [if_pos hcond]
              rcases hb : ((C.word ψ)[k]).2 with _ | _
              · have hinv1 : FreeGroup.mk [(C.word ψ)[k]] = (FreeGroup.of a)⁻¹ := by
                  have hw_eq : (C.word ψ)[k] = (a, false) := Prod.ext hcond.1 hb
                  rw [hw_eq]; simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
                have hinv2 : FreeGroup.mk [(0, false)] = (FreeGroup.of 0)⁻¹ := by
                  simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
                rw [hinv1, hinv2, map_inv, map_inv, map_inv, FreeGroup.map.of]
                exact congrArg Inv.inv h0_eq_a1_G'.symm
              · have hw_eq : (C.word ψ)[k] = (a, true) := Prod.ext hcond.1 hb
                rw [hw_eq]
                change PresentedGroup.mk relSet' (FreeGroup.map Nat.succ (FreeGroup.of a)) = PresentedGroup.of 0
                rw [FreeGroup.map.of]
                exact h0_eq_a1_G'.symm
            · rw [if_neg hcond]
              rcases hb : ((C.word ψ)[k]).2 with _ | _
              · have hinv1 : FreeGroup.mk [(C.word ψ)[k]] = (FreeGroup.of ((C.word ψ)[k]).1)⁻¹ := by
                  have hw_eq : (C.word ψ)[k] = (((C.word ψ)[k]).1, false) := Prod.ext rfl hb
                  rw [hw_eq]; simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
                have hinv2 : FreeGroup.mk [(((C.word ψ)[k]).1 + 1, false)] = (FreeGroup.of (((C.word ψ)[k]).1 + 1))⁻¹ := by
                  simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
                rw [hinv1, hinv2, map_inv, map_inv, map_inv]; rfl
              · have hw_eq : (C.word ψ)[k] = (((C.word ψ)[k]).1, true) := Prod.ext rfl hb
                have hof1 : FreeGroup.mk [(C.word ψ)[k]] = FreeGroup.of ((C.word ψ)[k]).1 := by rw [hw_eq]; rfl
                have hof2 : FreeGroup.mk [(((C.word ψ)[k]).1 + 1, true)] = FreeGroup.of (((C.word ψ)[k]).1 + 1) := rfl
                rw [hof1, hof2]; rfl
        have hfr : (List.finRange (C.word ψ).length).map (fun k => (C.word ψ)[k]) = C.word ψ := by
          apply List.ext_getElem (by simp); intro k _ _; simp
        dsimp only [tietzeWord]
        rw [dif_pos (C.word_ne ψ), ← hgen (List.finRange (C.word ψ).length), hfr]
      rw [hq_eq, PresentedGroup.mk_eq_one_iff]
      exact Subgroup.subset_normalClosure ⟨some ψ, rfl⟩)
  let πG : PresentedGroup relSet' →* PresentedGroup relSet :=
    PresentedGroup.toGroup (f := fun n => match n with | 0 => PresentedGroup.of a | k + 1 => PresentedGroup.of k) (by
      rintro _ ⟨o, rfl⟩
      have hcomp : FreeGroup.lift (fun n => match n with | 0 => (PresentedGroup.of a : PresentedGroup relSet) | k + 1 => PresentedGroup.of k) =
          (PresentedGroup.mk relSet).comp (FreeGroup.lift fun n => match n with | 0 => FreeGroup.of a | k + 1 => FreeGroup.of k) :=
        FreeGroup.ext_hom _ _ fun n => by cases n <;> rfl
      rw [hcomp, MonoidHom.comp_apply]
      cases o with
      | none =>
        change PresentedGroup.mk relSet ((FreeGroup.lift _) (rel' none).1) = 1
        rw [hrel'_none]; simp [a]
      | some ψ =>
        change PresentedGroup.mk relSet ((FreeGroup.lift _) (rel' (some ψ)).1) = 1
        rw [hunsplit_some ψ, PresentedGroup.mk_eq_one_iff]
        exact Subgroup.subset_normalClosure ⟨ψ, rfl⟩)
  have hπG_ιG : ∀ g : PresentedGroup relSet, πG (ιG g) = g := by
    have hcomp : πG.comp ιG = MonoidHom.id _ := by
      apply PresentedGroup.ext; intro n
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ιG, PresentedGroup.toGroup.of]
      exact PresentedGroup.toGroup.of _
    exact DFunLike.congr_fun hcomp
  exact ⟨ιG, πG, fun _ => PresentedGroup.toGroup.of _, h0_eq_a1_G', hπG_ιG⟩

open scoped Classical in
/-- Helper: construct the Tietze-split `Counterexample` `C'` at dart `i`, with `C'.FY = Option C.FY`. -/
private lemma tietze_counterexample (C : Counterexample)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C))) (i : Darts1 C) :
    ∃ C' : Counterexample,
      ∃ eFY : C'.FY ≃ Option C.FY,
        (∀ ψ : C.FY, C'.word (eFY.symm (some ψ)) = tietzeWord C ord i (C.word ψ)) ∧
        (∀ ψ : C.FY, mult C' (eFY.symm (some ψ)) = mult C ψ) ∧
        mult C' (eFY.symm none) = Fintype.card {e : C.EX // tietzeIsMixed C ord i e} := by
  let a := i.1.1
  let MixedA : Type := {e : C.EX // tietzeIsMixed C ord i e}
  have hwalk_len : ∀ φ : C.FX, (C.walk φ).length = (C.word (C.fF φ)).length := fun φ => by
    rw [← C.walk_map φ, List.length_map]
  have hwalk_get : ∀ (φ : C.FX) (k : ℕ) (hk : k < (C.walk φ).length),
      (C.word (C.fF φ))[k]'(by rw [← hwalk_len φ]; exact hk) =
      (C.fE ((C.walk φ)[k]'hk).1, ((C.walk φ)[k]'hk).2) := by
    intro φ k hk
    have hm := congrArg (fun l => l[k]?) (C.walk_map φ)
    rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by rw [← hwalk_len φ]; exact hk),
      List.getElem_map] at hm
    exact (Option.some.inj hm).symm
  have hmixed_a : ∀ m : MixedA, C.fE m.1 = a := by
    rintro ⟨e, ⟨φ₁, k₁, hk₁_e, hk₁_early⟩, _⟩
    have h1 : C.fE ((C.walk φ₁)[k₁]).1 = a :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hk₁_early).1
    exact hk₁_e ▸ h1
  obtain ⟨amb', rel', hrel'_inj, hrel'_none, hrel'_some, hunsplit_some⟩ := tietze_ambient C ord i
  let word' : Option C.FY → List (ℕ × Bool) := fun o => match o with
    | none => [(a + 1, true), (0, false)]
    | some ψ => tietzeWord C ord i (C.word ψ)
  have hword'_ne : ∀ o : Option C.FY, 0 < (word' o).length := by
    intro o; cases o
    · simp [word']
    · simp [word', tietzeWord_length, C.word_ne]
  have hword'_eval : ∀ o : Option C.FY, FreeGroup.mk (word' o) = (rel' o).1 := by
    intro o; cases o with
    | none =>
      rw [hrel'_none, fg_mk_cons]
      have hinv : FreeGroup.mk [(0, false)] = (FreeGroup.of 0)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [hinv]; rfl
    | some ψ => exact (hrel'_some ψ).symm
  let src' : (C.EX ⊕ MixedA) → C.VX := Sum.elim C.src (fun m => C.src m.1)
  let tgt' : (C.EX ⊕ MixedA) → C.VX := Sum.elim C.tgt (fun m => C.tgt m.1)
  let fE' : (C.EX ⊕ MixedA) → ℕ :=
    Sum.elim (fun e => if C.fE e = a ∧ tietzeHasEarly C ord i e ∧ ¬ tietzeHasLate C ord i e then 0 else C.fE e + 1)
      (fun _ => 0)
  let fF' : (C.FX ⊕ MixedA) → Option C.FY := Sum.elim (fun φ => some (C.fF φ)) (fun _ => none)
  let stepFn : ∀ (φ : C.FX), Fin (C.walk φ).length → (C.EX ⊕ MixedA) × Bool := fun φ k =>
    let p := (C.walk φ)[k]
    if h : tietzeIsMixed C ord i p.1 ∧ tietzeEarlyStep C ord i φ k = true then (Sum.inr ⟨p.1, h.1⟩, p.2)
    else (Sum.inl p.1, p.2)
  let walk' : (C.FX ⊕ MixedA) → List ((C.EX ⊕ MixedA) × Bool) := Sum.elim
    (fun φ => (List.finRange (C.walk φ).length).map (stepFn φ))
    (fun m => [(Sum.inl m.1, true), (Sum.inr m, false)])
  have hstepStart_inl_inr : ∀ (e : C.EX) (b : Bool),
      stepStart src' tgt' (Sum.inl e, b) = stepStart C.src C.tgt (e, b) ∧
      stepEnd src' tgt' (Sum.inl e, b) = stepEnd C.src C.tgt (e, b) := fun _ b => by cases b <;> exact ⟨rfl, rfl⟩
  have hstep_inr : ∀ (m : MixedA) (b : Bool),
      stepStart src' tgt' (Sum.inr m, b) = stepStart C.src C.tgt (m.1, b) ∧
      stepEnd src' tgt' (Sum.inr m, b) = stepEnd C.src C.tgt (m.1, b) := fun _ b => by cases b <;> exact ⟨rfl, rfl⟩
  have hwalk'_closed : ∀ φ' : C.FX ⊕ MixedA, IsClosedWalk src' tgt' (walk' φ') := by
    intro φ'
    cases φ' with
    | inr m =>
      refine ⟨by simp [walk'], fun idx => ?_⟩
      rcases idx with ⟨idx, hidx⟩
      simp only [walk', Sum.elim_inr, List.length_cons, List.length_nil] at hidx
      interval_cases idx <;> simp [walk', stepStart, stepEnd, src', tgt']
    | inl φ =>
      have hlen' : (walk' (Sum.inl φ)).length = (C.walk φ).length := by simp [walk']
      refine ⟨by rw [hlen']; exact (C.walk_closed φ).1, fun idx => ?_⟩
      have hget' : ∀ (j : ℕ) (hj : j < (C.walk φ).length),
          stepStart src' tgt' ((walk' (Sum.inl φ))[j]'(by omega)) = stepStart C.src C.tgt ((C.walk φ)[j]'hj) ∧
          stepEnd src' tgt' ((walk' (Sum.inl φ))[j]'(by omega)) = stepEnd C.src C.tgt ((C.walk φ)[j]'hj) := by
        intro j hj
        simp only [walk', Sum.elim_inl, List.getElem_map, List.getElem_finRange, stepFn]
        split_ifs
        · exact hstep_inr _ _
        · exact hstepStart_inl_inr _ _
      have hj1 : idx.1 < (C.walk φ).length := by omega
      have hj2 : (idx.1 + 1) % (walk' (Sum.inl φ)).length < (C.walk φ).length := by
        simp only [hlen']; exact Nat.mod_lt _ (C.walk_closed φ).1
      simp only [Fin.getElem_fin]
      rw [(hget' idx.1 hj1).2, (hget' _ hj2).1]
      have hcl := (C.walk_closed φ).2 ⟨idx.1, hj1⟩
      simpa only [Fin.getElem_fin, hlen'] using hcl
  have hwalk'_map : ∀ φ' : C.FX ⊕ MixedA, (walk' φ').map (fun p => (fE' p.1, p.2)) = word' (fF' φ') := by
    intro φ'
    cases φ' with
    | inr m =>
      have hfa_m : C.fE m.1 = a := hmixed_a m
      have hlate_m : tietzeHasLate C ord i m.1 := m.2.2
      simp only [walk', fF', word', Sum.elim_inr, List.map_cons, List.map_nil, fE', Sum.elim_inl]
      simp [hfa_m, hlate_m]
    | inl φ =>
      simp only [walk', fF', word', Sum.elim_inl, tietzeWord, dif_pos (C.word_ne (C.fF φ)), List.map_map]
      apply List.ext_getElem (by simp [hwalk_len φ])
      intro k hk1 hk2
      simp only [List.length_map, List.length_finRange] at hk1
      have hget_w := hwalk_get φ k hk1
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, stepFn]
      have hcond_iff : tietzeEarlyStep C ord i φ ⟨k, hk1⟩ = true ↔
          ((C.word (C.fF φ))[k]'(by rw [← hwalk_len φ]; exact hk1)).1 = a ∧
          isEarlyIdx C ord i (C.word (C.fF φ)) (C.word_ne _) ⟨k, by rw [← hwalk_len φ]; exact hk1⟩ = true := by
        simp only [tietzeEarlyStep, Bool.and_eq_true, decide_eq_true_eq, hget_w, finCongr_apply]
        rfl
      split_ifs with h1 h2 h3
      · simp only [fE', Sum.elim_inr, hget_w, Fin.getElem_fin, Fin.val_cast]
      · simp only [Fin.getElem_fin, Fin.val_cast] at h1 h2
        exact (h2 (hcond_iff.mp h1.2)).elim
      · simp only [Fin.getElem_fin, Fin.val_cast] at h1 h3
        have hearly : tietzeEarlyStep C ord i φ ⟨k, hk1⟩ = true := hcond_iff.mpr h3
        have hnot_mix : ¬ tietzeIsMixed C ord i ((C.walk φ)[k]'hk1).1 := fun hm => h1 ⟨hm, hearly⟩
        have hhasE : tietzeHasEarly C ord i ((C.walk φ)[k]'hk1).1 := ⟨φ, ⟨k, hk1⟩, rfl, hearly⟩
        have hnotL : ¬ tietzeHasLate C ord i ((C.walk φ)[k]'hk1).1 := fun hl => hnot_mix ⟨hhasE, hl⟩
        have hfa_k : C.fE ((C.walk φ)[k]'hk1).1 = a := by
          have := h3.1; rw [hget_w] at this; exact this
        simp [fE', hfa_k, hhasE, hnotL, hget_w]
      · simp only [Fin.getElem_fin, Fin.val_cast] at h3
        have hnot_early : tietzeEarlyStep C ord i φ ⟨k, hk1⟩ = false := Bool.eq_false_iff.mpr fun h => h3 (hcond_iff.mp h)
        have hhasL : tietzeHasLate C ord i ((C.walk φ)[k]'hk1).1 := ⟨φ, ⟨k, hk1⟩, rfl, hnot_early⟩
        simp [fE', hhasL, hget_w]
  let earlyInc : C.FX → MixedA → ℤ := fun φ m =>
    walkInc (walk' (Sum.inl φ)) (Sum.inr m)
  have hwalk'_inc_sum : ∀ (φ : C.FX) (m : MixedA),
      walkInc (walk' (Sum.inl φ)) (Sum.inl m.1) + earlyInc φ m = walkInc (C.walk φ) m.1 := by
    intro φ m
    have hstep_add : ∀ k : Fin (C.walk φ).length,
        (if (stepFn φ k).1 = Sum.inl m.1 then (if (stepFn φ k).2 then (1 : ℤ) else -1) else 0) +
        (if (stepFn φ k).1 = Sum.inr m then (if (stepFn φ k).2 then (1 : ℤ) else -1) else 0) =
        if ((C.walk φ)[k]).1 = m.1 then (if ((C.walk φ)[k]).2 then (1 : ℤ) else -1) else 0 := by
      intro k
      dsimp only [stepFn]
      simp only [Fin.getElem_fin]
      by_cases hc : tietzeIsMixed C ord i ((C.walk φ)[k.1]'k.2).1 ∧ tietzeEarlyStep C ord i φ k = true
      · simp [dif_pos hc, MixedA, Subtype.ext_iff]
      · simp [dif_neg hc]
    have hgen : ∀ (l : List (Fin (C.walk φ).length)),
        walkInc (l.map (stepFn φ)) (Sum.inl m.1) + walkInc (l.map (stepFn φ)) (Sum.inr m) =
        walkInc (l.map fun k => (C.walk φ)[k]) m.1 := by
      intro l
      induction l with
      | nil => rfl
      | cons k t ih =>
        simp only [List.map_cons, walkInc_cons]
        have hs := hstep_add k
        omega
    have h1 := hgen (List.finRange (C.walk φ).length)
    have hmap : (List.finRange (C.walk φ).length).map (fun k => (C.walk φ)[k]) = C.walk φ := by
      apply List.ext_getElem (by simp); intro k _ _; simp
    rwa [hmap] at h1
  have hwalk'_inc_nonmix : ∀ (φ : C.FX) (e : C.EX), ¬ tietzeIsMixed C ord i e →
      walkInc (walk' (Sum.inl φ)) (Sum.inl e) = walkInc (C.walk φ) e := by
    intro φ e hnm
    have hgen : ∀ (l : List (Fin (C.walk φ).length)),
        walkInc (l.map (stepFn φ)) (Sum.inl e) = walkInc (l.map fun k => (C.walk φ)[k]) e := by
      intro l
      induction l with
      | nil => rfl
      | cons k t ih =>
        simp only [List.map_cons, walkInc_cons, ih]
        congr 1
        dsimp only [stepFn]
        simp only [Fin.getElem_fin]
        by_cases hc : tietzeIsMixed C ord i ((C.walk φ)[k.1]'k.2).1 ∧ tietzeEarlyStep C ord i φ k = true
        · have hne : ((C.walk φ)[k.1]'k.2).1 ≠ e := fun heq => hnm (heq ▸ hc.1)
          simp [dif_pos hc, hne]
        · simp [dif_neg hc]
    have h1 := hgen (List.finRange (C.walk φ).length)
    have hmap : (List.finRange (C.walk φ).length).map (fun k => (C.walk φ)[k]) = C.walk φ := by
      apply List.ext_getElem (by simp); intro k _ _; simp
    rwa [hmap] at h1
  have hbigon_inc_inl : ∀ (m : MixedA) (e : C.EX),
      walkInc (walk' (Sum.inr m)) (Sum.inl e) = if m.1 = e then 1 else 0 := fun m e => by
    simp [walk', walkInc]
  have hbigon_inc_inr : ∀ (m m' : MixedA),
      walkInc (walk' (Sum.inr m)) (Sum.inr m') = if m = m' then -1 else 0 := fun m m' => by
    simp [walk', walkInc]
  have hh1' : ∀ z' : (C.EX ⊕ MixedA) → ℚ,
      (∀ v : C.VX, ∑ e : C.EX ⊕ MixedA, z' e * ((if tgt' e = v then (1 : ℚ) else 0) - (if src' e = v then 1 else 0)) = 0) →
      ∃ u' : (C.FX ⊕ MixedA) → ℚ, ∀ e : C.EX ⊕ MixedA, ∑ φ' : C.FX ⊕ MixedA, u' φ' * (walkInc (walk' φ') e : ℚ) = z' e := by
    intro z' hz'
    let z : C.EX → ℚ := fun e =>
      if h : tietzeIsMixed C ord i e then z' (Sum.inl e) + z' (Sum.inr ⟨e, h⟩) else z' (Sum.inl e)
    have hz_cycle : ∀ v : C.VX,
        ∑ e : C.EX, z e * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0)) = 0 := by
      intro v
      have hv := hz' v
      rw [Fintype.sum_sum_type] at hv
      have hsplit : ∑ e : C.EX, z e * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0)) =
          (∑ e : C.EX, z' (Sum.inl e) * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0))) +
          (∑ e : C.EX, (if h : tietzeIsMixed C ord i e then z' (Sum.inr ⟨e, h⟩) else 0) * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [z]; split_ifs <;> ring
      rw [hsplit]
      have hinr_eq : (∑ e : C.EX, (if h : tietzeIsMixed C ord i e then z' (Sum.inr ⟨e, h⟩) else 0) * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0))) =
          ∑ m : MixedA, z' (Sum.inr m) * ((if C.tgt m.1 = v then (1 : ℚ) else 0) - (if C.src m.1 = v then 1 else 0)) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (tietzeIsMixed C ord i)) (Finset.subset_univ _)]
        · rw [← Finset.sum_coe_sort (Finset.univ.filter (tietzeIsMixed C ord i))]
          refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by simp) _ _ fun e => ?_
          have he : tietzeIsMixed C ord i e.1 := (Finset.mem_filter.mp e.2).2
          simp only [dif_pos he, Equiv.subtypeEquivRight_apply]; rfl
        · intro e _ hnot
          have hnm : ¬ tietzeIsMixed C ord i e := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [dif_neg hnm]
      rw [hinr_eq]
      exact hv
    obtain ⟨u, hu⟩ := C.h1_zero z hz_cycle
    let u' : (C.FX ⊕ MixedA) → ℚ := Sum.elim u (fun m => (∑ φ : C.FX, u φ * (earlyInc φ m : ℚ)) - z' (Sum.inr m))
    refine ⟨u', fun e' => ?_⟩
    rw [Fintype.sum_sum_type]
    cases e' with
    | inr m =>
      simp only [u', Sum.elim_inl, Sum.elim_inr, hbigon_inc_inr, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero]
      have h2 : ∑ m' : MixedA, ((∑ φ : C.FX, u φ * (earlyInc φ m' : ℚ)) - z' (Sum.inr m')) * (if m' = m then (-1 : ℚ) else 0) =
          -((∑ φ : C.FX, u φ * (earlyInc φ m : ℚ)) - z' (Sum.inr m)) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h2]
      change (∑ φ : C.FX, u φ * (earlyInc φ m : ℚ)) + -((∑ φ : C.FX, u φ * (earlyInc φ m : ℚ)) - z' (Sum.inr m)) = _
      ring
    | inl e =>
      simp only [u', Sum.elim_inl, Sum.elim_inr, hbigon_inc_inl, Int.cast_ite, Int.cast_one, Int.cast_zero]
      by_cases hm : tietzeIsMixed C ord i e
      · have h1 : (∑ φ : C.FX, u φ * (walkInc (walk' (Sum.inl φ)) (Sum.inl e) : ℚ)) =
            (∑ φ : C.FX, u φ * (walkInc (C.walk φ) e : ℚ)) - ∑ φ : C.FX, u φ * (earlyInc φ ⟨e, hm⟩ : ℚ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun φ _ => ?_
          have hi : walkInc (walk' (Sum.inl φ)) (Sum.inl e) + earlyInc φ ⟨e, hm⟩ = walkInc (C.walk φ) e :=
            hwalk'_inc_sum φ ⟨e, hm⟩
          have hiq : (walkInc (walk' (Sum.inl φ)) (Sum.inl e) : ℚ) + (earlyInc φ ⟨e, hm⟩ : ℚ) = (walkInc (C.walk φ) e : ℚ) := by
            exact_mod_cast hi
          rw [← hiq]; ring
        have h2 : ∑ m' : MixedA, ((∑ φ : C.FX, u φ * (earlyInc φ m' : ℚ)) - z' (Sum.inr m')) * (if m'.1 = e then (1 : ℚ) else 0) =
            (∑ φ : C.FX, u φ * (earlyInc φ ⟨e, hm⟩ : ℚ)) - z' (Sum.inr ⟨e, hm⟩) := by
          rw [Finset.sum_eq_single ⟨e, hm⟩]
          · simp
          · intro m' _ hne
            have hne1 : m'.1 ≠ e := fun h => hne (Subtype.ext h)
            simp [hne1]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2, hu e]
        simp only [z, dif_pos hm]; ring
      · have h2 : ∑ m' : MixedA, ((∑ φ : C.FX, u φ * (earlyInc φ m' : ℚ)) - z' (Sum.inr m')) * (if m'.1 = e then (1 : ℚ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun m' _ => ?_
          have hne : m'.1 ≠ e := fun h => hm (h ▸ m'.2)
          simp [hne]
        rw [h2, add_zero]
        simp_rw [hwalk'_inc_nonmix _ e hm]
        rw [hu e]; simp [z, dif_neg hm]
  let coeff' : (C.FX ⊕ MixedA) → ℤ := Sum.elim C.coeff (fun m => ∑ φ : C.FX, C.coeff φ * earlyInc φ m)
  have hcoeff'_cycle : ∀ e' : C.EX ⊕ MixedA, ∑ φ' : C.FX ⊕ MixedA, coeff' φ' * walkInc (walk' φ') e' = 0 := by
    intro e'
    rw [Fintype.sum_sum_type]
    cases e' with
    | inr m =>
      simp only [coeff', Sum.elim_inl, Sum.elim_inr, hbigon_inc_inr]
      have h2 : ∑ m' : MixedA, (∑ φ : C.FX, C.coeff φ * earlyInc φ m') * (if m' = m then (-1 : ℤ) else 0) =
          -(∑ φ : C.FX, C.coeff φ * earlyInc φ m) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h2]; change (∑ φ : C.FX, C.coeff φ * earlyInc φ m) + _ = 0; ring
    | inl e =>
      simp only [coeff', Sum.elim_inl, Sum.elim_inr, hbigon_inc_inl]
      by_cases hm : tietzeIsMixed C ord i e
      · have h1 : (∑ φ : C.FX, C.coeff φ * walkInc (walk' (Sum.inl φ)) (Sum.inl e)) =
            (∑ φ : C.FX, C.coeff φ * walkInc (C.walk φ) e) - ∑ φ : C.FX, C.coeff φ * earlyInc φ ⟨e, hm⟩ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun φ _ => ?_
          have hi : walkInc (walk' (Sum.inl φ)) (Sum.inl e) + earlyInc φ ⟨e, hm⟩ = walkInc (C.walk φ) e :=
            hwalk'_inc_sum φ ⟨e, hm⟩
          rw [← hi]; ring
        have h2 : ∑ m' : MixedA, (∑ φ : C.FX, C.coeff φ * earlyInc φ m') * (if m'.1 = e then (1 : ℤ) else 0) =
            ∑ φ : C.FX, C.coeff φ * earlyInc φ ⟨e, hm⟩ := by
          rw [Finset.sum_eq_single ⟨e, hm⟩]
          · simp
          · intro m' _ hne
            have hne1 : m'.1 ≠ e := fun h => hne (Subtype.ext h)
            simp [hne1]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2, C.coeff_cycle e]; ring
      · have h2 : ∑ m' : MixedA, (∑ φ : C.FX, C.coeff φ * earlyInc φ m') * (if m'.1 = e then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun m' _ => ?_
          have hne : m'.1 ≠ e := fun h => hm (h ▸ m'.2)
          simp [hne]
        rw [h2, add_zero]
        simp_rw [hwalk'_inc_nonmix _ e hm]
        exact C.coeff_cycle e
  obtain ⟨ιG, πG, hιG_of, h0_eq_a1_G', hπG_ιG⟩ :=
    tietze_presented_retract C ord i amb' rel' hrel'_none hrel'_some hunsplit_some
  let pot' : C.VX → PresentedGroup (Set.range fun o : Option C.FY => (rel' o).1) := fun v => ιG (C.pot v)
  have hpot'_edge : ∀ e' : C.EX ⊕ MixedA, pot' (tgt' e') = pot' (src' e') * PresentedGroup.of (fE' e') := by
    intro e'
    cases e' with
    | inr m =>
      have hfa_m : C.fE m.1 = a := hmixed_a m
      simp only [pot', tgt', src', fE', Sum.elim_inr]
      rw [C.pot_edge m.1, map_mul, hfa_m, h0_eq_a1_G', hιG_of]
    | inl e =>
      simp only [pot', tgt', src', fE', Sum.elim_inl]
      rw [C.pot_edge e, map_mul, hιG_of]
      split_ifs with hc
      · rw [hc.1, h0_eq_a1_G']
      · rfl
  have hess' : (∑ φ' : C.FX ⊕ MixedA, coeff' φ' •
      FreeAbelianGroup.of (pot' (stepStart src' tgt' ((walk' φ')[0]'(hwalk'_closed φ').1)), fF' φ')) ≠ 0 := by
    intro h0
    let projSome : FreeAbelianGroup (PresentedGroup (Set.range fun o : Option C.FY => (rel' o).1) × Option C.FY) →+
        FreeAbelianGroup (PresentedGroup (Set.range fun ψ : C.FY => (C.rel ψ).1) × C.FY) :=
      FreeAbelianGroup.lift fun p => match p.2 with
        | none => 0
        | some ψ => FreeAbelianGroup.of (πG p.1, ψ)
    have hp0 : projSome (∑ φ' : C.FX ⊕ MixedA, coeff' φ' •
        FreeAbelianGroup.of (pot' (stepStart src' tgt' ((walk' φ')[0]'(hwalk'_closed φ').1)), fF' φ')) = 0 := by
      rw [h0, map_zero]
    rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at hp0
    have h2 : ∑ m : MixedA, projSome (coeff' (Sum.inr m) •
        FreeAbelianGroup.of (pot' (stepStart src' tgt' ((walk' (Sum.inr m))[0]'(hwalk'_closed (Sum.inr m)).1)), fF' (Sum.inr m))) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [projSome, fF']
    rw [h2, add_zero] at hp0
    apply C.essential
    rw [← hp0]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp only [map_zsmul, projSome, FreeAbelianGroup.lift_apply_of, coeff', fF', Sum.elim_inl]
    refine congrArg (fun x => C.coeff φ • FreeAbelianGroup.of (x, C.fF φ)) ?_
    have hst0 : stepStart src' tgt' ((walk' (Sum.inl φ))[0]'(hwalk'_closed (Sum.inl φ)).1) =
        stepStart C.src C.tgt ((C.walk φ)[0]'(C.walk_closed φ).1) := by
      simp only [walk', Sum.elim_inl, List.getElem_map, List.getElem_finRange, stepFn]
      split_ifs
      · exact (hstep_inr _ _).1
      · exact (hstepStart_inl_inr _ _).1
    rw [hst0]; exact (hπG_ιG _).symm
  let C' : Counterexample :=
    { amb := amb'
      FY := Option C.FY
      word := word'
      word_ne := hword'_ne
      rel := rel'
      rel_inj := hrel'_inj
      word_eval := hword'_eval
      VX := C.VX
      EX := C.EX ⊕ MixedA
      FX := C.FX ⊕ MixedA
      src := src'
      tgt := tgt'
      fE := fE'
      fF := fF'
      walk := walk'
      walk_closed := hwalk'_closed
      walk_map := hwalk'_map
      h1_zero := hh1'
      coeff := coeff'
      coeff_cycle := hcoeff'_cycle
      pot := pot'
      pot_edge := hpot'_edge
      essential := hess' }
  refine ⟨C', Equiv.refl (Option C.FY), fun _ => rfl, ?_, ?_⟩
  · intro ψ
    dsimp only [mult, Equiv.refl_symm, Equiv.refl_apply, C']
    have hfilt : (Finset.univ.filter fun φ' : C.FX ⊕ MixedA => fF' φ' = some ψ) =
        (Finset.univ.filter fun φ : C.FX => C.fF φ = ψ).image Sum.inl := by
      ext φ'; cases φ' <;> simp [fF']
    rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective]
  · dsimp only [mult, Equiv.refl_symm, Equiv.refl_apply, C']
    have hfilt : (Finset.univ.filter fun φ' : C.FX ⊕ MixedA => fF' φ' = none) =
        (Finset.univ : Finset MixedA).image Sum.inr := by
      ext φ'; cases φ' <;> simp [fF']
    rw [hfilt, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]

open scoped Classical in
/-- Lemma 6.1 (Tietze edge splitting): if dart `i` in `Γ_d` has both an earlier neighbor and
a later neighbor under `ord`, then at least `d` marked active darts have label `i`. -/
private lemma lemma_6_1 (C : Counterexample) (hmin : ∀ C' : Counterexample, ¬ Simpler C' C)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C)))
    {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ maxLevel C) (i : Darts1 C)
    (hprev : ∃ v : Darts1 C, (turnGraph C d).Adj i v ∧ ord v < ord i)
    (hnext : ∃ v : Darts1 C, (turnGraph C d).Adj i v ∧ ord i < ord v) :
    d ≤ (Finset.univ.filter fun e : {e : C.EX // ActiveEdge C e} =>
      C.fE e.1 = i.1.1 ∧ isMarkedDart C ord e i.1.2).card := by
  let a := i.1.1
  let s_i := i.1.2
  have hwalk_len : ∀ φ : C.FX, (C.walk φ).length = (C.word (C.fF φ)).length := fun φ => by
    rw [← C.walk_map φ, List.length_map]
  have hwalk_get : ∀ (φ : C.FX) (k : ℕ) (hk : k < (C.walk φ).length),
      (C.word (C.fF φ))[k]'(by rw [← hwalk_len φ]; exact hk) =
      (C.fE ((C.walk φ)[k]'hk).1, ((C.walk φ)[k]'hk).2) := by
    intro φ k hk
    have hm := congrArg (fun l => l[k]?) (C.walk_map φ)
    rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by rw [← hwalk_len φ]; exact hk),
      List.getElem_map] at hm
    exact (Option.some.inj hm).symm
  let MixedA : Type := {e : C.EX // tietzeIsMixed C ord i e}
  have hstep_partner : ∀ (φ : C.FX) (k : Fin (C.walk φ).length),
      C.fE ((C.walk φ)[k]).1 = a →
      let e := ((C.walk φ)[k]).1
      ∃ (ep : {e : C.EX // ActiveEdge C e}) (bp : Bool),
        dartVert C (ep.1, bp) = dartVert C (e, s_i) ∧
        (dartLabel C ep bp).1 = partnerDart s_i (C.word (C.fF φ)) (C.word_ne _) (finCongr (hwalk_len φ) k) := by
    intro φ k _ e
    let w := C.walk φ
    let L := w.length
    have hL : 0 < L := (C.walk_closed φ).1
    have hget_k := hwalk_get φ k.1 k.2
    have hwk_snd : ((C.word (C.fF φ))[finCongr (hwalk_len φ) k]).2 = (w[k]).2 := by
      simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, hget_k, w]
    by_cases hbs : (w[k]).2 = s_i
    · let knext : Fin L := ⟨(k.1 + 1) % L, Nat.mod_lt _ hL⟩
      have hact : ActiveEdge C (w[knext]).1 := ⟨φ, (w[knext]).2, List.getElem_mem _⟩
      refine ⟨⟨(w[knext]).1, hact⟩, !(w[knext]).2, ?_, ?_⟩
      · have hcl : stepEnd C.src C.tgt (w[k]) = stepStart C.src C.tgt (w[knext]) := (C.walk_closed φ).2 k
        have hstepE : stepEnd C.src C.tgt (w[k]) = dartVert C (e, s_i) := by
          dsimp only [e, w]; rw [stepEnd_eq_dartVert, hbs]
        have hstepS : stepStart C.src C.tgt (w[knext]) = dartVert C ((w[knext]).1, !(w[knext]).2) :=
          stepStart_eq_dartVert C (w[knext])
        exact hstepS.symm.trans (hcl.symm.trans hstepE)
      · dsimp only [dartLabel, partnerDart]
        rw [if_pos (hwk_snd.trans hbs)]
        have hget_n := hwalk_get φ knext.1 knext.2
        simp only [enterDart, finCongr_apply, Fin.val_cast, ← hwalk_len φ]
        simp only [Fin.getElem_fin, knext, L, w] at hget_n ⊢
        rw [hget_n]
    · have hbs' : (!((C.walk φ)[k]).2) = s_i := by
        dsimp only [w] at hbs
        cases hs : s_i <;> cases hw2 : ((C.walk φ)[k]).2 <;> simp_all
      let kprev : Fin L := ⟨(k.1 + L - 1) % L, Nat.mod_lt _ hL⟩
      have hact : ActiveEdge C (w[kprev]).1 := ⟨φ, (w[kprev]).2, List.getElem_mem _⟩
      refine ⟨⟨(w[kprev]).1, hact⟩, (w[kprev]).2, ?_, ?_⟩
      · have hcl := (C.walk_closed φ).2 kprev
        have hnext_prev : (kprev.1 + 1) % L = k.1 := cycPrev_next hL k.2
        have hstepS : stepStart C.src C.tgt (w[k]) = dartVert C (e, s_i) := by
          dsimp only [e, w]; rw [stepStart_eq_dartVert, hbs']
        have hstepE : stepEnd C.src C.tgt (w[kprev]) = dartVert C ((w[kprev]).1, (w[kprev]).2) :=
          stepEnd_eq_dartVert C (w[kprev])
        have hcl' : stepEnd C.src C.tgt (w[kprev]) = stepStart C.src C.tgt (w[k]) := by
          simpa only [w, L, Fin.getElem_fin, hnext_prev] using hcl
        exact hstepE.symm.trans (hcl'.trans hstepS)
      · dsimp only [dartLabel, partnerDart]
        rw [if_neg (by rw [hwk_snd]; exact hbs)]
        have hget_p := hwalk_get φ kprev.1 kprev.2
        simp only [exitDart, finCongr_apply, Fin.val_cast, ← hwalk_len φ]
        simp only [Fin.getElem_fin, kprev, L, w] at hget_p ⊢
        rw [hget_p]
  have hmixed_marked : ∀ e : MixedA, ∃ hact : ActiveEdge C e.1,
      C.fE e.1 = a ∧ isMarkedDart C ord ⟨e.1, hact⟩ s_i := by
    rintro ⟨e, ⟨φ₁, k₁, hk₁_e, hk₁_early⟩, ⟨φ₂, k₂, hk₂_e, hk₂_late⟩⟩
    have hact : ActiveEdge C e := ⟨φ₁, ((C.walk φ₁)[k₁]).2, by rw [← hk₁_e]; exact List.getElem_mem _⟩
    have hfa : C.fE e = a := by
      have h1 : C.fE ((C.walk φ₁)[k₁]).1 = a := of_decide_eq_true ((Bool.and_eq_true _ _).mp hk₁_early).1
      exact hk₁_e ▸ h1
    refine ⟨hact, hfa, ?_, ?_⟩
    · obtain ⟨ep₁, bp₁, hv₁, hlab₁⟩ := hstep_partner φ₁ k₁ (hk₁_e.symm ▸ hfa)
      rw [hk₁_e] at hv₁
      refine ⟨ep₁, bp₁, hv₁, ?_⟩
      have he1 : isEarlyIdx C ord i (C.word (C.fF φ₁)) (C.word_ne _) (finCongr (hwalk_len φ₁) k₁) = true :=
        ((Bool.and_eq_true _ _).mp hk₁_early).2
      dsimp only [isEarlyIdx] at he1
      split_ifs at he1 with hy1
      · have hlt := of_decide_eq_true he1
        have heq1 : dartLabel C ep₁ bp₁ = ⟨partnerDart s_i (C.word (C.fF φ₁)) (C.word_ne _) (finCongr (hwalk_len φ₁) k₁), hy1⟩ :=
          Subtype.ext hlab₁
        have heq_i : dartLabel C ⟨e, hact⟩ s_i = i := Subtype.ext (Prod.ext hfa rfl)
        rw [heq1, heq_i]; exact hlt
    · obtain ⟨ep₂, bp₂, hv₂, hlab₂⟩ := hstep_partner φ₂ k₂ (hk₂_e.symm ▸ hfa)
      rw [hk₂_e] at hv₂
      refine ⟨ep₂, bp₂, hv₂, ?_⟩
      have hnot_early : isEarlyIdx C ord i (C.word (C.fF φ₂)) (C.word_ne _) (finCongr (hwalk_len φ₂) k₂) = false := by
        have hfa2 : decide (C.fE ((C.walk φ₂)[k₂]).1 = i.1.1) = true := by rw [hk₂_e]; simp [hfa, a]
        simp only [tietzeEarlyStep, hfa2, Bool.true_and] at hk₂_late
        exact hk₂_late
      have hmem1 : (partnerDart s_i (C.word (C.fF φ₂)) (C.word_ne _) (finCongr (hwalk_len φ₂) k₂)).1 ∈ lettersAt C 1 := by
        rw [← hlab₂]; exact (dartLabel C ep₂ bp₂).2
      dsimp only [isEarlyIdx] at hnot_early
      rw [dif_pos hmem1, decide_eq_false_iff_not] at hnot_early
      have hle : ord i ≤ ord (dartLabel C ep₂ bp₂) := by
        have heq2 : dartLabel C ep₂ bp₂ = ⟨partnerDart s_i (C.word (C.fF φ₂)) (C.word_ne _) (finCongr (hwalk_len φ₂) k₂), hmem1⟩ :=
          Subtype.ext hlab₂
        rw [heq2]; exact le_of_not_gt hnot_early
      have hne_i : dartLabel C ep₂ bp₂ ≠ i := by
        intro heq
        apply no_self_turns C hmin (le_refl 1) (maxLevel_pos C) i
        have hface1 : C.fF φ₂ ∈ facesAt C 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨φ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
        have hget2 := hwalk_get φ₂ k₂.1 k₂.2
        have hlab_eq : partnerDart s_i (C.word (C.fF φ₂)) (C.word_ne _) (finCongr (hwalk_len φ₂) k₂) = i.1 := by
          rw [← hlab₂, heq]
        dsimp only [partnerDart] at hlab_eq
        split_ifs at hlab_eq with hdir
        · refine ⟨C.fF φ₂, hface1, C.word_ne _, finCongr (hwalk_len φ₂) k₂, Or.inl ⟨?_, hlab_eq⟩⟩
          simp only [exitDart, finCongr_apply, Fin.getElem_fin, Fin.val_cast] at hdir ⊢
          simp only [Fin.getElem_fin] at hk₂_e
          rw [hget2, hk₂_e, hfa]
          exact Prod.ext rfl (by simpa [hget2] using hdir)
        · let L2 := (C.word (C.fF φ₂)).length
          let k2' : Fin L2 := finCongr (hwalk_len φ₂) k₂
          let kprev2 : Fin L2 := ⟨(k2'.1 + L2 - 1) % L2, Nat.mod_lt _ (C.word_ne _)⟩
          have hnext2 : (kprev2.1 + 1) % L2 = k2'.1 := cycPrev_next (C.word_ne _) k2'.2
          refine ⟨C.fF φ₂, hface1, C.word_ne _, kprev2, Or.inr ⟨hlab_eq, ?_⟩⟩
          simp only [enterDart]
          have hmod_eq : (kprev2.1 + 1) % (C.word (C.fF φ₂)).length = k2'.1 := hnext2
          simp only [hmod_eq]
          have hwk2 : (C.word (C.fF φ₂))[k2'.1]'k2'.2 = (a, !s_i) := by
            have hget2' : (C.word (C.fF φ₂))[k2'.1]'k2'.2 = (C.fE ((C.walk φ₂)[k₂]).1, ((C.walk φ₂)[k₂]).2) := hget2
            have hs_ne : ((C.word (C.fF φ₂))[k2'.1]'k2'.2).2 ≠ s_i := hdir
            rw [hget2', hk₂_e, hfa] at hs_ne ⊢
            cases hs : s_i <;> cases hb : ((C.walk φ₂)[k₂]).2 <;> simp_all
          rw [hwk2]; simp [a, s_i]
      have heq_i : dartLabel C ⟨e, hact⟩ s_i = i := Subtype.ext (Prod.ext hfa rfl)
      rw [heq_i]
      exact lt_of_le_of_ne hle (fun h => hne_i (ord.injective h.symm))
  have hmixed_card_le : Fintype.card MixedA ≤
      (Finset.univ.filter fun e : {e : C.EX // ActiveEdge C e} =>
        C.fE e.1 = a ∧ isMarkedDart C ord e s_i).card := by
    let f : MixedA → {e : C.EX // ActiveEdge C e} := fun m => ⟨m.1, (hmixed_marked m).choose⟩
    have hf_maps : ∀ m ∈ (Finset.univ : Finset MixedA),
        f m ∈ Finset.univ.filter fun e : {e : C.EX // ActiveEdge C e} => C.fE e.1 = a ∧ isMarkedDart C ord e s_i :=
      fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmixed_marked m).choose_spec⟩
    have hf_inj : Set.InjOn f (Finset.univ : Finset MixedA) := fun m₁ _ m₂ _ h =>
      Subtype.ext (congrArg (fun x : {e : C.EX // ActiveEdge C e} => x.1) h)
    have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
    simpa only [Finset.card_univ] using hcard
  by_contra hlt_d
  have hmixed_lt : Fintype.card MixedA < d := lt_of_le_of_lt hmixed_card_le (Nat.lt_of_not_ge hlt_d)
  obtain ⟨C', eFY, hword'_some, hmult_some, hmult_none⟩ := tietze_counterexample C ord i
  have hmult_none_lt : mult C' (eFY.symm none) < d := by
    rw [hmult_none]; exact hmixed_lt
  have hfaces_h : ∀ h : ℕ, d ≤ h → facesAt C' h = (facesAt C h).image (fun ψ => eFY.symm (some ψ)) := by
    intro h hdh
    ext ψ'
    rcases ho : eFY ψ' with _ | ψ
    · have hψ'_eq : ψ' = eFY.symm none := by rw [← ho, Equiv.symm_apply_apply]
      rw [hψ'_eq]
      simp only [facesAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hle; omega
      · rintro ⟨_, _, heq⟩
        have hnone := eFY.symm.injective heq
        simp at hnone
    · have hψ'_eq : ψ' = eFY.symm (some ψ) := by rw [← ho, Equiv.symm_apply_apply]
      rw [hψ'_eq]
      simp only [facesAt, Finset.mem_filter, Finset.mem_univ, true_and, hmult_some,
        Finset.mem_image]
      constructor
      · intro hm; exact ⟨ψ, hm, rfl⟩
      · rintro ⟨ψ₁, hψ₁, heq⟩
        have h1 : ψ₁ = ψ := Option.some.inj (eFY.symm.injective heq)
        rwa [← h1]
  have hlen_h : ∀ h : ℕ, d ≤ h → lengthAt C' h = lengthAt C h := by
    intro h hdh
    dsimp only [lengthAt]
    rw [hfaces_h h hdh, Finset.sum_image (fun _ _ _ _ heq => Option.some.inj (eFY.symm.injective heq))]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [hword'_some ψ]
    exact tietzeWord_length C ord i (C.word ψ)
  have hletters_card_ge : ∀ h : ℕ, d ≤ h → numLettersAt C h ≤ numLettersAt C' h := by
    intro h hdh
    let mapL : ℕ → ℕ := fun x =>
      if x = a then (if 0 ∈ lettersAt C' h then 0 else a + 1) else x + 1
    have hmaps : ∀ x ∈ lettersAt C h, mapL x ∈ lettersAt C' h := by
      intro x hx
      obtain ⟨ψ, hψ, hxψ⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨b, hb⟩ := mem_wordLetters.mp hxψ
      obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hb
      have hψ' : eFY.symm (some ψ) ∈ facesAt C' h := by
        rw [hfaces_h h hdh]; exact Finset.mem_image_of_mem _ hψ
      by_cases hxa : x = a
      · subst hxa
        simp only [mapL, ↓reduceIte]
        by_cases h0 : 0 ∈ lettersAt C' h
        · rw [if_pos h0]; exact h0
        · rw [if_neg h0]
          have hmem_t : (if ((C.word ψ)[k]'hk_lt).1 = a ∧
              isEarlyIdx C ord i (C.word ψ) (C.word_ne ψ) ⟨k, hk_lt⟩ = true then (0, ((C.word ψ)[k]'hk_lt).2)
              else (((C.word ψ)[k]'hk_lt).1 + 1, ((C.word ψ)[k]'hk_lt).2)) ∈ C'.word (eFY.symm (some ψ)) := by
            rw [hword'_some ψ]
            simp only [tietzeWord, dif_pos (C.word_ne ψ), List.mem_map, List.mem_finRange, true_and]
            exact ⟨⟨k, hk_lt⟩, rfl⟩
          split_ifs at hmem_t with hc
          · exfalso; apply h0
            exact Finset.mem_biUnion.mpr ⟨eFY.symm (some ψ), hψ', mem_wordLetters.mpr ⟨_, hmem_t⟩⟩
          · rw [hk_eq] at hmem_t
            exact Finset.mem_biUnion.mpr ⟨eFY.symm (some ψ), hψ', mem_wordLetters.mpr ⟨_, hmem_t⟩⟩
      · simp only [mapL, if_neg hxa]
        refine Finset.mem_biUnion.mpr ⟨eFY.symm (some ψ), hψ', mem_wordLetters.mpr ⟨b, ?_⟩⟩
        rw [hword'_some ψ]
        simp only [tietzeWord, dif_pos (C.word_ne ψ), List.mem_map, List.mem_finRange, true_and]
        exact ⟨⟨k, hk_lt⟩, by simp [hk_eq, hxa, a]⟩
    have hinj : Set.InjOn mapL (lettersAt C h) := by
      intro x₁ _ x₂ _ heq
      by_cases h1 : x₁ = a <;> by_cases h2 : x₂ = a
      · exact h1.trans h2.symm
      · simp only [mapL, if_pos h1, if_neg h2] at heq
        split_ifs at heq; omega
      · simp only [mapL, if_neg h1, if_pos h2] at heq
        split_ifs at heq; omega
      · simp only [mapL, if_neg h1, if_neg h2] at heq; omega
    exact Finset.card_le_card_of_injOn mapL hmaps hinj
  have hturn_gives_letter : ∀ (v : Darts1 C), (turnGraph C d).Adj i v →
      (ord v < ord i → 0 ∈ lettersAt C' d) ∧ (ord i < ord v → a + 1 ∈ lettersAt C' d) := by
    intro v hadj
    obtain ⟨ψ, hψ, hpos, k, hor⟩ := hadj.2
    have hψ' : eFY.symm (some ψ) ∈ facesAt C' d := by
      rw [hfaces_h d le_rfl]; exact Finset.mem_image_of_mem _ hψ
    have hex_idx : ∃ m : Fin (C.word ψ).length,
        ((C.word ψ)[m]).1 = a ∧ partnerDart s_i (C.word ψ) hpos m = v.1 := by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨k, congrArg Prod.fst h1, ?_⟩
        dsimp only [partnerDart]
        have h1s : ((C.word ψ)[k]).2 = s_i := congrArg Prod.snd h1
        rw [if_pos h1s]
        exact h2
      · let L := (C.word ψ).length
        let m : Fin L := ⟨(k.1 + 1) % L, Nat.mod_lt _ hpos⟩
        have hprev_m : (m.1 + (C.word ψ).length - 1) % (C.word ψ).length = k.1 := cycNext_prev hpos k.2
        have hms : ((C.word ψ)[m]).2 ≠ s_i := by
          have h2s : (!((C.word ψ)[m]).2) = s_i := by
            simpa only [enterDart, m, L, s_i, Fin.getElem_fin] using congrArg Prod.snd h2
          intro heq
          rw [heq] at h2s
          cases hs : s_i <;> simp [hs] at h2s
        refine ⟨m, ?_, ?_⟩
        · simpa only [enterDart, m, L, a, Fin.getElem_fin] using congrArg Prod.fst h2
        · dsimp only [partnerDart]
          rw [if_neg hms]
          simpa only [Fin.getElem_fin, hprev_m] using h1
    obtain ⟨m, hm_a, hm_part⟩ := hex_idx
    have hm_part' : partnerDart i.1.2 (C.word ψ) (C.word_ne ψ) m = v.1 := hm_part
    have hmem_m : (if ((C.word ψ)[m]).1 = a ∧ isEarlyIdx C ord i (C.word ψ) (C.word_ne ψ) m = true
        then (0, ((C.word ψ)[m]).2) else (((C.word ψ)[m]).1 + 1, ((C.word ψ)[m]).2)) ∈ C'.word (eFY.symm (some ψ)) := by
      rw [hword'_some ψ]
      simp only [tietzeWord, dif_pos (C.word_ne ψ), List.mem_map, List.mem_finRange, true_and]
      exact ⟨m, rfl⟩
    refine ⟨fun hlt => ?_, fun hgt => ?_⟩
    · have hearly : isEarlyIdx C ord i (C.word ψ) (C.word_ne ψ) m = true := by
        simp only [isEarlyIdx, hm_part', dif_pos v.2, Subtype.eta, decide_eq_true_eq]
        exact hlt
      rw [if_pos ⟨hm_a, hearly⟩] at hmem_m
      exact Finset.mem_biUnion.mpr ⟨eFY.symm (some ψ), hψ', mem_wordLetters.mpr ⟨_, hmem_m⟩⟩
    · have hlate : isEarlyIdx C ord i (C.word ψ) (C.word_ne ψ) m = false := by
        simp only [isEarlyIdx, hm_part', dif_pos v.2, Subtype.eta, decide_eq_false_iff_not]
        exact not_lt.mpr (le_of_lt hgt)
      rw [if_neg (by simp [hlate]), hm_a] at hmem_m
      exact Finset.mem_biUnion.mpr ⟨eFY.symm (some ψ), hψ', mem_wordLetters.mpr ⟨_, hmem_m⟩⟩
  have h0_mem : 0 ∈ lettersAt C' d := by
    obtain ⟨v, hadj, hlt⟩ := hprev
    exact (hturn_gives_letter v hadj).1 hlt
  have ha1_mem : a + 1 ∈ lettersAt C' d := by
    obtain ⟨v, hadj, hgt⟩ := hnext
    exact (hturn_gives_letter v hadj).2 hgt
  have hnum_strict : numLettersAt C d < numLettersAt C' d := by
    have hsub : (lettersAt C d).image Nat.succ ⊆ (lettersAt C' d).erase 0 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_erase.mpr ⟨Nat.succ_ne_zero x, ?_⟩
      by_cases hxa : x = a
      · rw [hxa]; exact ha1_mem
      · obtain ⟨ψ, hψ, hxψ⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨b, hb⟩ := mem_wordLetters.mp hxψ
        obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hb
        have hψ' : eFY.symm (some ψ) ∈ facesAt C' d := by
          rw [hfaces_h d le_rfl]; exact Finset.mem_image_of_mem _ hψ
        refine Finset.mem_biUnion.mpr ⟨eFY.symm (some ψ), hψ', mem_wordLetters.mpr ⟨b, ?_⟩⟩
        rw [hword'_some ψ]
        simp only [tietzeWord, dif_pos (C.word_ne ψ), List.mem_map, List.mem_finRange, true_and]
        exact ⟨⟨k, hk_lt⟩, by simp [hk_eq, hxa, a]⟩
    have hcard_img : ((lettersAt C d).image Nat.succ).card = (lettersAt C d).card :=
      Finset.card_image_of_injective _ Nat.succ_injective
    have hle_er := Finset.card_le_card hsub
    have her_lt : ((lettersAt C' d).erase 0).card < (lettersAt C' d).card :=
      Finset.card_erase_lt_of_mem h0_mem
    dsimp only [numLettersAt]; omega
  apply hmin C'
  apply simpler_of_level hd1 hdM
  · intro h hdh
    exact ⟨le_of_eq (hlen_h h hdh), fun _ => hletters_card_ge h hdh⟩
  · exact Or.inr ⟨hlen_h d le_rfl, hnum_strict⟩

/-! ### Section 7: Dart Counting, Euler Rank-Nullity, and Main Proof -/

open scoped Classical in
/-- Euler characteristic bound on the active subcomplex `P` from `H₁(X; ℚ) = 0`:
`2 * |EP| + 2 ≤ 2 * |VP| + 2 * |FX|`. -/
private lemma euler_bound_P (C : Counterexample) :
    2 * Fintype.card {e : C.EX // ActiveEdge C e} + 2 ≤
      2 * Fintype.card {v : C.VX // ActiveVert C v} + 2 * Fintype.card C.FX := by
  let EP := {e : C.EX // ActiveEdge C e}
  let VP := {v : C.VX // ActiveVert C v}
  have hVP_ne : Nonempty VP := by
    obtain ⟨φ₀⟩ := FX_nonempty C
    let p₀ := (C.walk φ₀)[0]'(C.walk_closed φ₀).1
    have hact_e : ActiveEdge C p₀.1 := ⟨φ₀, p₀.2, List.getElem_mem _⟩
    exact ⟨⟨C.src p₀.1, p₀.1, hact_e, Or.inl rfl⟩⟩
  let B1 : (EP → ℚ) →ₗ[ℚ] (VP → ℚ) :=
    { toFun := fun z v => ∑ e : EP, z e * ((if C.tgt e.1 = v.1 then (1 : ℚ) else 0) - (if C.src e.1 = v.1 then 1 else 0))
      map_add' := fun z₁ z₂ => by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c z => by ext v; simp [mul_assoc, Finset.mul_sum] }
  let B2 : (C.FX → ℚ) →ₗ[ℚ] (EP → ℚ) :=
    { toFun := fun u e => ∑ φ : C.FX, u φ * (walkInc (C.walk φ) e.1 : ℚ)
      map_add' := fun u₁ u₂ => by ext e; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext e; simp [mul_assoc, Finset.mul_sum] }
  let sumV : (VP → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => ∑ v : VP, f v
      map_add' := fun f₁ f₂ => Finset.sum_add_distrib
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  have hker_le_range : LinearMap.ker B1 ≤ LinearMap.range B2 := by
    intro z hz
    let zExt : C.EX → ℚ := fun e => if h : ActiveEdge C e then z ⟨e, h⟩ else 0
    have hzExt_cycle : ∀ v : C.VX,
        ∑ e : C.EX, zExt e * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0)) = 0 := by
      intro v
      by_cases hv : ActiveVert C v
      · have hB1v : B1 z ⟨v, hv⟩ = 0 := congrFun (LinearMap.mem_ker.mp hz) ⟨v, hv⟩
        calc ∑ e : C.EX, zExt e * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0))
            = ∑ e ∈ Finset.univ.filter (ActiveEdge C),
                zExt e * ((if C.tgt e = v then (1 : ℚ) else 0) - (if C.src e = v then 1 else 0)) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro e _ hnot
              have hna : ¬ ActiveEdge C e := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [zExt, dif_neg hna]
          _ = B1 z ⟨v, hv⟩ := by
              rw [← Finset.sum_coe_sort (Finset.univ.filter (ActiveEdge C))]
              dsimp only [B1, LinearMap.coe_mk, AddHom.coe_mk]
              refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by simp) _ _ fun e => ?_
              have he : ActiveEdge C e.1 := (Finset.mem_filter.mp e.2).2
              simp [zExt, dif_pos he]; left; rfl
          _ = 0 := hB1v
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases he : ActiveEdge C e
        · have ht : C.tgt e ≠ v := fun h => hv ⟨e, he, Or.inr h⟩
          have hs : C.src e ≠ v := fun h => hv ⟨e, he, Or.inl h⟩
          simp [ht, hs]
        · simp [zExt, dif_neg he]
    obtain ⟨u, hu⟩ := C.h1_zero zExt hzExt_cycle
    refine ⟨u, ?_⟩
    ext e
    simpa only [B2, LinearMap.coe_mk, AddHom.coe_mk, zExt, dif_pos e.2] using hu e.1
  have hrange_le_ker : LinearMap.range B1 ≤ LinearMap.ker sumV := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    dsimp only [sumV, B1, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    let vt : VP := ⟨C.tgt e.1, e.1, e.2, Or.inr rfl⟩
    let vs : VP := ⟨C.src e.1, e.1, e.2, Or.inl rfl⟩
    have h1 : ∑ v : VP, (if C.tgt e.1 = v.1 then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single vt]
      · simp [vt]
      · intro v _ hne; have hne1 : C.tgt e.1 ≠ v.1 := fun h => hne (Subtype.ext h.symm); simp [hne1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : ∑ v : VP, (if C.src e.1 = v.1 then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single vs]
      · simp [vs]
      · intro v _ hne; have hne1 : C.src e.1 ≠ v.1 := fun h => hne (Subtype.ext h.symm); simp [hne1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2, sub_self, mul_zero]
  have hsumV_surj : LinearMap.range sumV = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨v₀⟩ := hVP_ne
    refine ⟨Pi.single v₀ q, ?_⟩
    simp [sumV]
  have hrk_B1 := LinearMap.finrank_range_add_finrank_ker B1
  have hrk_sumV := LinearMap.finrank_range_add_finrank_ker sumV
  have hfin_EP : Module.finrank ℚ (EP → ℚ) = Fintype.card EP := by simp
  have hfin_VP : Module.finrank ℚ (VP → ℚ) = Fintype.card VP := by simp
  have hfin_FX : Module.finrank ℚ (C.FX → ℚ) = Fintype.card C.FX := by simp
  have hfin_range_sumV : Module.finrank ℚ (LinearMap.range sumV) = 1 := by
    rw [hsumV_surj, finrank_top, Module.finrank_self]
  have hker_B1_le : Module.finrank ℚ (LinearMap.ker B1) ≤ Fintype.card C.FX := by
    calc Module.finrank ℚ (LinearMap.ker B1)
        ≤ Module.finrank ℚ (LinearMap.range B2) := Submodule.finrank_mono hker_le_range
      _ ≤ Module.finrank ℚ (C.FX → ℚ) := LinearMap.finrank_range_le B2
      _ = Fintype.card C.FX := hfin_FX
  have hrange_B1_le : Module.finrank ℚ (LinearMap.range B1) ≤ Module.finrank ℚ (LinearMap.ker sumV) :=
    Submodule.finrank_mono hrange_le_ker
  have hVP_pos : 1 ≤ Fintype.card VP := Fintype.card_pos_iff.mpr hVP_ne
  change 2 * Fintype.card EP + 2 ≤ 2 * Fintype.card VP + 2 * Fintype.card C.FX
  omega

open scoped Classical in
/-- Upper bound on marked active darts: at every active vertex `v`, the `ord`-min and `ord`-max
active darts are distinct (by `no_self_turns` at level 1) and unmarked. -/
private lemma marked_upper_bound (C : Counterexample)
    (hmin : ∀ C' : Counterexample, ¬ Simpler C' C)
    (ord : Darts1 C ≃ Fin (Fintype.card (Darts1 C))) :
    let EP := {e : C.EX // ActiveEdge C e}
    let VP := {v : C.VX // ActiveVert C v}
    let markedDarts := (Finset.univ : Finset (EP × Bool)).filter fun p => isMarkedDart C ord p.1 p.2
    markedDarts.card + 2 * Fintype.card VP ≤ 2 * Fintype.card EP := by
  intro EP VP markedDarts
  let Dv : VP → Finset (EP × Bool) := fun v =>
    (Finset.univ : Finset (EP × Bool)).filter fun p => dartVert C (p.1.1, p.2) = v.1
  let Mv : VP → Finset (EP × Bool) := fun v =>
    markedDarts.filter fun p => dartVert C (p.1.1, p.2) = v.1
  have hD_sum : 2 * Fintype.card EP = ∑ v : VP, (Dv v).card := by
    have hcard_univ : 2 * Fintype.card EP = (Finset.univ : Finset (EP × Bool)).card := by
      simp [Fintype.card_prod, mul_comm]
    rw [hcard_univ, ← Finset.card_biUnion (fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
      hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
    congr 1; ext p
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, Dv, Finset.mem_filter, true_iff]
    have hv : ActiveVert C (dartVert C (p.1.1, p.2)) := by
      cases p.2
      · exact ⟨p.1.1, p.1.2, Or.inl rfl⟩
      · exact ⟨p.1.1, p.1.2, Or.inr rfl⟩
    exact ⟨⟨dartVert C (p.1.1, p.2), hv⟩, rfl⟩
  have hM_sum : markedDarts.card = ∑ v : VP, (Mv v).card := by
    rw [← Finset.card_biUnion (fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
      hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
    congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Mv, Finset.mem_filter]
    constructor
    · intro hp
      have hv : ActiveVert C (dartVert C (p.1.1, p.2)) := by
        cases p.2
        · exact ⟨p.1.1, p.1.2, Or.inl rfl⟩
        · exact ⟨p.1.1, p.1.2, Or.inr rfl⟩
      exact ⟨⟨dartVert C (p.1.1, p.2), hv⟩, hp, rfl⟩
    · rintro ⟨_, hp, _⟩; exact hp
  rw [hD_sum, hM_sum]
  have h2VP : 2 * Fintype.card VP = ∑ _v : VP, 2 := by simp [mul_comm]
  rw [h2VP, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  -- Find two darts in Dv v with distinct labels via a face corner visiting v
  have htwo_labels : ∃ p₁ ∈ Dv v, ∃ p₂ ∈ Dv v, dartLabel C p₁.1 p₁.2 ≠ dartLabel C p₂.1 p₂.2 := by
    obtain ⟨e, ⟨φ, b, hb⟩, hinc⟩ := v.2
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hb
    let w := C.walk φ
    let L := w.length
    have hL : 0 < L := (C.walk_closed φ).1
    have hlen_w : L = (C.word (C.fF φ)).length := by rw [← C.walk_map φ, List.length_map]
    have hget_w : ∀ (j : ℕ) (hj : j < L),
        (C.word (C.fF φ))[j]'(by rw [← hlen_w]; exact hj) = (C.fE (w[j]'hj).1, (w[j]'hj).2) := by
      intro j hj
      have hm := congrArg (fun l => l[j]?) (C.walk_map φ)
      rw [List.getElem?_eq_getElem (by simp; exact hj), List.getElem?_eq_getElem (by rw [← hlen_w]; exact hj),
        List.getElem_map] at hm
      exact (Option.some.inj hm).symm
    have hcorner : ∃ m : Fin L, stepEnd C.src C.tgt (w[m]) = v.1 := by
      rcases hinc with hs | ht
      · cases b
        · refine ⟨⟨k, hk_lt⟩, ?_⟩; simp [w, hk_eq, stepEnd, hs]
        · let kprev : Fin L := ⟨(k + L - 1) % L, Nat.mod_lt _ hL⟩
          have hcl := (C.walk_closed φ).2 kprev
          have hnext : (kprev.1 + 1) % L = k := cycPrev_next hL hk_lt
          refine ⟨kprev, ?_⟩
          have hcl' : stepEnd C.src C.tgt (w[kprev]) = stepStart C.src C.tgt (w[k]'hk_lt) := by
            simpa only [w, L, Fin.getElem_fin, hnext] using hcl
          rw [hcl']; simp [w, hk_eq, stepStart, hs]
      · cases b
        · let kprev : Fin L := ⟨(k + L - 1) % L, Nat.mod_lt _ hL⟩
          have hcl := (C.walk_closed φ).2 kprev
          have hnext : (kprev.1 + 1) % L = k := cycPrev_next hL hk_lt
          refine ⟨kprev, ?_⟩
          have hcl' : stepEnd C.src C.tgt (w[kprev]) = stepStart C.src C.tgt (w[k]'hk_lt) := by
            simpa only [w, L, Fin.getElem_fin, hnext] using hcl
          rw [hcl']; simp [w, hk_eq, stepStart, ht]
        · refine ⟨⟨k, hk_lt⟩, ?_⟩; simp [w, hk_eq, stepEnd, ht]
    obtain ⟨m, hm_v⟩ := hcorner
    let mnext : Fin L := ⟨(m.1 + 1) % L, Nat.mod_lt _ hL⟩
    let p₁ : EP × Bool := (⟨(w[m]).1, ⟨φ, (w[m]).2, List.getElem_mem _⟩⟩, (w[m]).2)
    let p₂ : EP × Bool := (⟨(w[mnext]).1, ⟨φ, (w[mnext]).2, List.getElem_mem _⟩⟩, !(w[mnext]).2)
    have hp₁ : p₁ ∈ Dv v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← stepEnd_eq_dartVert]; exact hm_v⟩
    have hp₂ : p₂ ∈ Dv v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← stepStart_eq_dartVert]
      exact ((C.walk_closed φ).2 m).symm.trans hm_v⟩
    refine ⟨p₁, hp₁, p₂, hp₂, ?_⟩
    intro heq
    apply no_self_turns C hmin (le_refl 1) (maxLevel_pos C) (dartLabel C p₁.1 p₁.2)
    have hface1 : C.fF φ ∈ facesAt C 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.card_pos.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    refine ⟨C.fF φ, hface1, C.word_ne _, finCongr hlen_w m, Or.inl ⟨?_, ?_⟩⟩
    · simp only [exitDart, finCongr_apply, Fin.getElem_fin, Fin.val_cast, hget_w m.1 m.2]; rfl
    · rw [heq]
      have hgm := hget_w mnext.1 mnext.2
      simp only [enterDart, finCongr_apply, Fin.val_cast, ← hlen_w]
      simp only [mnext, L, w] at hgm ⊢
      rw [hgm]; rfl
  obtain ⟨p₁, hp₁, p₂, hp₂, hne_lab⟩ := htwo_labels
  have hDv_ne : (Dv v).Nonempty := ⟨p₁, hp₁⟩
  obtain ⟨pMin, hpMin_mem, hpMin_le⟩ := Finset.exists_min_image (Dv v) (fun p => ord (dartLabel C p.1 p.2)) hDv_ne
  obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := Finset.exists_max_image (Dv v) (fun p => ord (dartLabel C p.1 p.2)) hDv_ne
  have hpMin_ne_Max : pMin ≠ pMax := by
    intro heq
    have h1 : ord (dartLabel C p₁.1 p₁.2) = ord (dartLabel C pMin.1 pMin.2) :=
      le_antisymm (heq ▸ hpMax_ge p₁ hp₁) (hpMin_le p₁ hp₁)
    have h2 : ord (dartLabel C p₂.1 p₂.2) = ord (dartLabel C pMin.1 pMin.2) :=
      le_antisymm (heq ▸ hpMax_ge p₂ hp₂) (hpMin_le p₂ hp₂)
    exact hne_lab (ord.injective (h1.trans h2.symm))
  have hsub : Mv v ⊆ ((Dv v).erase pMin).erase pMax := by
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hp_mark := (Finset.mem_filter.mp hpm.1).2
    have hp_Dv : p ∈ Dv v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm.2⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp_Dv⟩⟩
    · intro hEq
      subst hEq
      obtain ⟨e₂, b₂, hv₂, hgt⟩ := hp_mark.2
      have hmem : (e₂, b₂) ∈ Dv v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂.trans hpm.2⟩
      have hle := hpMax_ge (e₂, b₂) hmem
      exact not_lt_of_ge hle hgt
    · intro hEq
      subst hEq
      obtain ⟨e₁, b₁, hv₁, hlt⟩ := hp_mark.1
      have hmem : (e₁, b₁) ∈ Dv v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁.trans hpm.2⟩
      have hle := hpMin_le (e₁, b₁) hmem
      exact not_lt_of_ge hle hlt
  have hcard_er : (((Dv v).erase pMin).erase pMax).card + 2 = (Dv v).card := by
    have h1 : ((Dv v).erase pMin).card + 1 = (Dv v).card := Finset.card_erase_add_one hpMin_mem
    have hmem2 : pMax ∈ (Dv v).erase pMin := Finset.mem_erase.mpr ⟨hpMin_ne_Max.symm, hpMax_mem⟩
    have h2 : (((Dv v).erase pMin).erase pMax).card + 1 = ((Dv v).erase pMin).card :=
      Finset.card_erase_add_one hmem2
    omega
  have hle := Finset.card_le_card hsub
  omega

open scoped Classical in
/-- Main theorem for `MO265770H3`: no counterexample exists under `BalancedTrivialHyp` and `SimulSTHyp`. -/
private lemma no_counterexample (hBal : BalancedTrivialHyp) (hST : SimulSTHyp) :
    IsEmpty Counterexample := by
  refine ⟨fun C₀ => ?_⟩
  obtain ⟨C, hmin⟩ := exists_minimal_counterexample C₀
  let n := maxLevel C
  let G : Fin n → SimpleGraph (Darts1 C) := fun d => turnGraph C (d.1 + 1)
  have hanti : ∀ i j : Fin n, i ≤ j → G j ≤ G i := fun i j hij =>
    turnGraph_antitone C (Nat.succ_le_succ hij)
  have hcut : ∀ (d : Fin n) (u v w : Darts1 C),
      (G d).Reachable u v → (G d).Reachable u w →
      ∀ (huv : v ≠ u) (huw : w ≠ u),
        ((G d).induce {x : Darts1 C | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩ := fun d u v w hr1 hr2 huv huw =>
    turnGraph_cutVertexFree C hmin (Nat.succ_pos _) d.2 u v w hr1 hr2 huv huw
  obtain ⟨ord, hord⟩ := hST (Darts1 C) n G hanti hcut
  let EP := {e : C.EX // ActiveEdge C e}
  let VP := {v : C.VX // ActiveVert C v}
  let markedDarts : Finset (EP × Bool) := (Finset.univ : Finset (EP × Bool)).filter fun p => isMarkedDart C ord p.1 p.2
  -- Lower bound: 2 * |FX| ≤ markedDarts.card
  let I_d : Fin n → Finset (Darts1 C) := fun d =>
    (Finset.univ : Finset (Darts1 C)).filter fun u =>
      (∃ v : Darts1 C, (G d).Reachable u v ∧ ord v < ord u) ∧
      (∃ v : Darts1 C, (G d).Reachable u v ∧ ord u < ord v)
  have h2FX_eq : 2 * Fintype.card C.FX = ∑ d : Fin n, 2 * (facesAt C (d.1 + 1)).card := by
    rw [← Finset.mul_sum]
    congr 1
    have hsum_mult : ∑ ψ : C.FY, mult C ψ = Fintype.card C.FX := by
      dsimp only [mult]
      rw [← Finset.card_biUnion (fun ψ₁ _ ψ₂ _ hne => Finset.disjoint_left.mpr fun φ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      have huniv : Finset.univ.biUnion (fun ψ : C.FY => Finset.univ.filter fun φ : C.FX => C.fF φ = ψ) = Finset.univ := by
        ext φ; simp
      rw [huniv, Finset.card_univ]
    rw [← hsum_mult]
    have hswap : ∑ d : Fin n, (facesAt C (d.1 + 1)).card =
        ∑ ψ : C.FY, (Finset.univ.filter fun d : Fin n => d.1 + 1 ≤ mult C ψ).card := by
      simp only [facesAt, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    have hle_n : mult C ψ ≤ n := Finset.le_sup (f := mult C) (Finset.mem_univ ψ)
    have hbij : (Finset.univ.filter fun d : Fin n => d.1 + 1 ≤ mult C ψ).card = (Finset.range (mult C ψ)).card := by
      refine Finset.card_nbij (fun d : Fin n => d.1) ?_ ?_ ?_
      · intro d hd; have := (Finset.mem_filter.mp hd).2; exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        have hlt : k < mult C ψ := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hlower_sum : ∑ d : Fin n, 2 * (facesAt C (d.1 + 1)).card ≤ ∑ d : Fin n, (I_d d).card :=
    Finset.sum_le_sum fun d _ => corollary_4_3_c hBal C hmin ord (Nat.succ_pos _) d.2
  have hI_swap : ∑ d : Fin n, (I_d d).card =
      ∑ u : Darts1 C, (Finset.univ.filter fun d : Fin n => u ∈ I_d d).card := by
    have h1 : ∀ d : Fin n, (I_d d).card = ∑ u : Darts1 C, if u ∈ I_d d then 1 else 0 := fun d => by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
  have hmarked_sum : markedDarts.card =
      ∑ u : Darts1 C, (Finset.univ.filter fun e : EP => C.fE e.1 = u.1.1 ∧ isMarkedDart C ord e u.1.2).card := by
    have hpart : markedDarts.card = ∑ u : Darts1 C, (markedDarts.filter fun p => dartLabel C p.1 p.2 = u).card := by
      rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hp => ⟨dartLabel C p.1 p.2, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.card_nbij (fun p : EP × Bool => p.1) ?_ ?_ ?_
    · intro p hp
      have hm := Finset.mem_filter.mp hp
      have hmark := (Finset.mem_filter.mp hm.1).2
      have hlab := hm.2
      have h1 : C.fE p.1.1 = u.1.1 := congrArg (fun z : Darts1 C => z.1.1) hlab
      have h2 : p.2 = u.1.2 := congrArg (fun z : Darts1 C => z.1.2) hlab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2 ▸ hmark⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := congrArg (fun z : Darts1 C => z.1.2) (Finset.mem_filter.mp hp₁).2
      have h2 := congrArg (fun z : Darts1 C => z.1.2) (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (h1.trans h2.symm)
    · intro e he
      have hm := (Finset.mem_filter.mp he).2
      refine ⟨(e, u.1.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩,
        Subtype.ext (Prod.ext hm.1 rfl)⟩, rfl⟩
  have hlower_u : ∀ u : Darts1 C,
      (Finset.univ.filter fun d : Fin n => u ∈ I_d d).card ≤
      (Finset.univ.filter fun e : EP => C.fE e.1 = u.1.1 ∧ isMarkedDart C ord e u.1.2).card := by
    intro u
    let Su := Finset.univ.filter fun d : Fin n => u ∈ I_d d
    by_cases hSu : Su.Nonempty
    · obtain ⟨dMax, hdMax_mem, hdMax_ge⟩ := Finset.exists_max_image Su (fun d : Fin n => d.1) hSu
      have hSu_le : Su.card ≤ dMax.1 + 1 := by
        have hsub : Su.image Fin.val ⊆ Finset.range (dMax.1 + 1) := by
          intro k hk
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hdMax_ge d hd))
        have h1 : (Su.image Fin.val).card = Su.card := Finset.card_image_of_injective _ Fin.val_injective
        have h2 := Finset.card_le_card hsub
        rw [h1, Finset.card_range] at h2; exact h2
      have hu_I : u ∈ I_d dMax := (Finset.mem_filter.mp hdMax_mem).2
      have hu_reach := (Finset.mem_filter.mp hu_I).2
      have hprev : ∃ v : Darts1 C, (G dMax).Adj u v ∧ ord v < ord u := (hord dMax u).1 hu_reach.1
      have hnext : ∃ v : Darts1 C, (G dMax).Adj u v ∧ ord u < ord v := (hord dMax u).2 hu_reach.2
      have h61 := lemma_6_1 C hmin ord (Nat.succ_pos _) dMax.2 u hprev hnext
      exact hSu_le.trans h61
    · change Su.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hSu, Finset.card_empty]
      exact Nat.zero_le _
  have hlower : 2 * Fintype.card C.FX ≤ markedDarts.card := by
    calc 2 * Fintype.card C.FX
        = ∑ d : Fin n, 2 * (facesAt C (d.1 + 1)).card := h2FX_eq
      _ ≤ ∑ d : Fin n, (I_d d).card := hlower_sum
      _ = ∑ u : Darts1 C, (Finset.univ.filter fun d : Fin n => u ∈ I_d d).card := hI_swap
      _ ≤ ∑ u : Darts1 C, (Finset.univ.filter fun e : EP => C.fE e.1 = u.1.1 ∧ isMarkedDart C ord e u.1.2).card :=
          Finset.sum_le_sum fun u _ => hlower_u u
      _ = markedDarts.card := hmarked_sum.symm
  have hupper : markedDarts.card + 2 * Fintype.card VP ≤ 2 * Fintype.card EP :=
    marked_upper_bound C hmin ord
  have heuler : 2 * Fintype.card EP + 2 ≤ 2 * Fintype.card VP + 2 * Fintype.card C.FX :=
    euler_bound_P C
  omega

end MO265770H3

theorem OMA.solution : OMA.R_mo_265770_R1.H3 := by
  intro hBal hST R hR_top hR_ab S hS
  by_contra hnot_inj
  have hex := MO265770H3.exists_initial_counterexample ⟨R, hR_top, hR_ab⟩ S hS hnot_inj
  obtain ⟨C⟩ := hex
  exact (MO265770H3.no_counterexample hBal hST).false C
