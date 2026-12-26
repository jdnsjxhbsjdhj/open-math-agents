import OMAReductions.R_opg_p_vs_np_R11

/-!
Proof of `OMA.R_opg_p_vs_np_R11.H1`: every language in `PClass` (`FinTM2` computable in
polynomial time) is decidable in polynomial time by a deterministic single-tape Turing machine
over `Fin (a + 3)` (`0` = blank, `1` = false, `2` = true).

Construction (finite-alphabet multi-track stack simulation):
- Since `tm.σ` and `tm.Γ tm.k₀` are `Fintype` and `tm.m` contains finitely many `push`
  instructions, the set `allSyms tm k` of symbols that can ever appear on stack `k` is finite.
- Each tape cell holds either a raw input symbol `Fin 3` (`0, 1, 2` preserved verbatim) or a
  track cell `(wall : Wall, trk : ∀ k : tm.K, Option (SymK tm k))`, where `Wall` marks
  `leftWall` at `L` and `rightWall` at `R` (`L < R`).
- `initR` / `initL` converts the length-`n` binary input into stack `tm.k₀` starting at cell `0`
  (top-of-stack on the left, matching `List` order with zero reversal!), placing `rightWall` at
  `n` and `leftWall` at `-1` in `2 * n + 2` steps (`2` steps for `n = 0`).
- Every atomic `TM2.Stmt` operation runs starting and ending with the head parked at `L`:
  - `push k f q'`: expands `leftWall` left by `1`, walks right to the first `some _` (or
    `rightWall`), steps left `1` cell to write `some (f v)`, and returns to `leftWall`.
  - `peek k f q'` / `pop k f q'`: walks right from `L + 1` to the first `some y` (or
    `rightWall`), computes `f v (some y)` / `f v none` (clearing track `k` for `pop`), and
    returns to `leftWall`.
  - `load` / `branch` / `goto`: executes in `1` step in place at `L`.
- Once `tm` reaches `l = none` (halt), `haltSeek` / `haltRet` reads `(S tm.k₁).head?`, maps it
  via `outputAlphabet`, and loops forever in `done b` (so running up to any polynomial time bound
  `p.eval n` after halting preserves acceptance).
-/

namespace OMA.R_opg_p_vs_np_R11_H1

open Computability Turing

local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

private lemma update_eq_of_eq {α : Type*} {β : α → Type*} [DecidableEq α]
    (f : ∀ a, β a) (a : α) (v : β a) (h : f a = v) : Function.update f a v = f := by
  subst h; exact Function.update_eq_self a f

private def stepOf (s a : ℕ)
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (c : Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ) :
    Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ :=
  let r := δ c.1 (c.2.1 c.2.2)
  (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)

private def initTape (a : ℕ) (x : List Bool) : ℤ → Fin (a + 3) := fun i =>
  match i with
  | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
  | Int.negSucc _ => 0

private def moveL : Fin 3 := 0
private def moveS : Fin 3 := 1
private def moveR : Fin 3 := 2

private lemma add_moveL (pos : ℤ) : pos + (moveL.val : ℤ) - 1 = pos - 1 := by dsimp [moveL]; omega
private lemma add_moveS (pos : ℤ) : pos + (moveS.val : ℤ) - 1 = pos := by dsimp [moveS]; omega
private lemma add_moveR (pos : ℤ) : pos + (moveR.val : ℤ) - 1 = pos + 1 := by dsimp [moveR]; omega

/-- Finite set of stack symbols pushed by a `TM2.Stmt`. -/
private noncomputable def pushSyms (tm : FinTM2) (k : tm.K) : TM2.Stmt tm.Γ tm.Λ tm.σ → Finset (tm.Γ k)
  | .push k' f q =>
    let rest := pushSyms tm k q
    if h : k' = k then
      open scoped Classical in
      (Finset.univ.image (fun v : tm.σ => h ▸ f v)) ∪ rest
    else rest
  | .peek _ _ q => pushSyms tm k q
  | .pop _ _ q => pushSyms tm k q
  | .load _ q => pushSyms tm k q
  | .branch _ q₁ q₂ =>
    open scoped Classical in
    pushSyms tm k q₁ ∪ pushSyms tm k q₂
  | .goto _ => ∅
  | .halt => ∅

/-- Finite set of all symbols ever occurring on stack `k` of `tm`. -/
private noncomputable def allSyms (tm : FinTM2) (k : tm.K) : Finset (tm.Γ k) :=
  open scoped Classical in
  let fromProg := Finset.univ.biUnion (fun l : tm.Λ => pushSyms tm k (tm.m l))
  if h : k = tm.k₀ then
    (Finset.univ.image (fun c : tm.Γ tm.k₀ => h ▸ c)) ∪ fromProg
  else fromProg

private lemma mem_allSyms_of_init (tm : FinTM2) (c : tm.Γ tm.k₀) :
    c ∈ allSyms tm tm.k₀ := by
  classical
  simp only [allSyms, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  left; exact ⟨c, rfl⟩

private lemma mem_pushSyms_of_push (tm : FinTM2) (k : tm.K)
    (f : tm.σ → tm.Γ k) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) :
    f v ∈ pushSyms tm k (.push k f q) := by
  classical
  simp only [pushSyms, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  left; exact ⟨v, rfl⟩

private lemma pushSyms_subset_allSyms (tm : FinTM2) (l : tm.Λ) (k : tm.K) :
    pushSyms tm k (tm.m l) ⊆ allSyms tm k := by
  classical
  intro c hc
  unfold allSyms
  have hmem : c ∈ Finset.univ.biUnion (fun l' : tm.Λ => pushSyms tm k (tm.m l')) :=
    Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hc⟩
  split_ifs
  · exact Finset.mem_union_right _ hmem
  · exact hmem

/-- All sub-statements appearing inside a `TM2.Stmt`. -/
private def stmtSubList (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → List (TM2.Stmt tm.Γ tm.Λ tm.σ)
  | .push k f q' => .push k f q' :: stmtSubList tm q'
  | .peek k f q' => .peek k f q' :: stmtSubList tm q'
  | .pop k f q' => .pop k f q' :: stmtSubList tm q'
  | .load f q' => .load f q' :: stmtSubList tm q'
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (stmtSubList tm q₁ ++ stmtSubList tm q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

private lemma self_mem_stmtSubList (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) :
    q ∈ stmtSubList tm q := by
  cases q <;> simp [stmtSubList]

private lemma pushSyms_subset_of_mem_stmtSubList (tm : FinTM2) {q q₀ : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (hq : q ∈ stmtSubList tm q₀) (k : tm.K) :
    pushSyms tm k q ⊆ pushSyms tm k q₀ := by
  classical
  induction q₀ with
  | push k' f q' ih =>
    simp only [stmtSubList, List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih hm) (by
        intro c hc; simp only [pushSyms]; split_ifs <;> [exact Finset.mem_union_right _ hc; exact hc])
  | peek _ _ _ ih =>
    simp only [stmtSubList, List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact Finset.Subset.refl _
    · exact ih hm
  | pop _ _ _ ih =>
    simp only [stmtSubList, List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact Finset.Subset.refl _
    · exact ih hm
  | load _ _ ih =>
    simp only [stmtSubList, List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact Finset.Subset.refl _
    · exact ih hm
  | branch _ q₁ q₂ ih₁ ih₂ =>
    simp only [stmtSubList, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | h1 | h2
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih₁ h1) (Finset.subset_union_left)
    · exact Finset.Subset.trans (ih₂ h2) (Finset.subset_union_right)
  | goto _ => simp only [stmtSubList, List.mem_singleton] at hq; subst q; exact Finset.Subset.refl _
  | halt => simp only [stmtSubList, List.mem_singleton] at hq; subst q; exact Finset.Subset.refl _

private lemma stmtSubList_trans (tm : FinTM2) {q q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (h1 : q ∈ stmtSubList tm q₁) (h2 : q₁ ∈ stmtSubList tm q₂) : q ∈ stmtSubList tm q₂ := by
  induction q₂ with
  | push _ _ q' ih =>
    simp only [stmtSubList, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | hm
    · exact (List.mem_cons.mp h1).elim Or.inl Or.inr
    · exact Or.inr (ih hm)
  | peek _ _ q' ih =>
    simp only [stmtSubList, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | hm
    · exact (List.mem_cons.mp h1).elim Or.inl Or.inr
    · exact Or.inr (ih hm)
  | pop _ _ q' ih =>
    simp only [stmtSubList, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | hm
    · exact (List.mem_cons.mp h1).elim Or.inl Or.inr
    · exact Or.inr (ih hm)
  | load _ q' ih =>
    simp only [stmtSubList, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | hm
    · exact (List.mem_cons.mp h1).elim Or.inl Or.inr
    · exact Or.inr (ih hm)
  | branch _ a b iha ihb =>
    simp only [stmtSubList, List.mem_cons, List.mem_append] at h2 ⊢
    rcases h2 with rfl | ha | hb
    · simpa [stmtSubList] using h1
    · exact Or.inr (Or.inl (iha ha))
    · exact Or.inr (Or.inr (ihb hb))
  | goto _ => simp only [stmtSubList, List.mem_singleton] at h2; subst q₁; exact h1
  | halt => simp only [stmtSubList, List.mem_singleton] at h2; subst q₁; exact h1

/-- Upper bound on atomic operations along any path through a statement. -/
private def stmtSize (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ
  | .push _ _ q => 1 + stmtSize tm q
  | .peek _ _ q => 1 + stmtSize tm q
  | .pop _ _ q => 1 + stmtSize tm q
  | .load _ q => 1 + stmtSize tm q
  | .branch _ q₁ q₂ => 1 + max (stmtSize tm q₁) (stmtSize tm q₂)
  | .goto _ => 1
  | .halt => 1

private def maxStmtSize (tm : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : tm.Λ => stmtSize tm (tm.m l))

private lemma stmtSize_le_max (tm : FinTM2) (l : tm.Λ) :
    stmtSize tm (tm.m l) ≤ maxStmtSize tm :=
  Finset.le_sup (f := fun l' : tm.Λ => stmtSize tm (tm.m l')) (Finset.mem_univ l)

/-- All sub-statements reachable from `tm.m l` for some `l : tm.Λ`. -/
private noncomputable def stmtPool (tm : FinTM2) : Finset (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  open scoped Classical in
  Finset.univ.biUnion (fun l : tm.Λ => (stmtSubList tm (tm.m l)).toFinset)

private lemma mem_stmtPool_main (tm : FinTM2) (l : tm.Λ) : tm.m l ∈ stmtPool tm := by
  classical
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
    List.mem_toFinset.mpr (self_mem_stmtSubList tm (tm.m l))⟩

private lemma mem_stmtPool_of_sub (tm : FinTM2) {q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (h1 : q₁ ∈ stmtSubList tm q₂) (h2 : q₂ ∈ stmtPool tm) : q₁ ∈ stmtPool tm := by
  classical
  simp only [stmtPool, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at h2 ⊢
  obtain ⟨l, hl⟩ := h2
  exact ⟨l, stmtSubList_trans tm h1 hl⟩

private lemma mem_stmtPool_pushSyms (tm : FinTM2) {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (hq : q ∈ stmtPool tm) (k : tm.K) :
    pushSyms tm k q ⊆ allSyms tm k := by
  classical
  simp only [stmtPool, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset] at hq
  obtain ⟨l, hl⟩ := hq
  exact Finset.Subset.trans (pushSyms_subset_of_mem_stmtSubList tm hl k)
    (pushSyms_subset_allSyms tm l k)

private abbrev SymK (tm : FinTM2) (k : tm.K) : Type := {c : tm.Γ k // c ∈ allSyms tm k}
private abbrev Node (tm : FinTM2) : Type := {q : TM2.Stmt tm.Γ tm.Λ tm.σ // q ∈ stmtPool tm}

private def unliftStk (tm : FinTM2) (S : ∀ k : tm.K, List (SymK tm k)) :
    ∀ k : tm.K, List (tm.Γ k) :=
  fun k => (S k).map Subtype.val

private lemma unlift_head (tm : FinTM2) (S : ∀ k : tm.K, List (SymK tm k)) (k : tm.K) :
    (unliftStk tm S k).head? = (S k).head?.map Subtype.val := by
  cases h : S k <;> simp [unliftStk, h]

private lemma unlift_tail (tm : FinTM2) (S : ∀ k : tm.K, List (SymK tm k)) (k : tm.K) :
    unliftStk tm (Function.update S k (S k).tail) =
      Function.update (unliftStk tm S) k (unliftStk tm S k).tail := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [unliftStk]
  · simp [unliftStk, Function.update_of_ne h]

private lemma unlift_cons (tm : FinTM2) (S : ∀ k : tm.K, List (SymK tm k)) (k : tm.K)
    (c : SymK tm k) :
    unliftStk tm (Function.update S k (c :: S k)) =
      Function.update (unliftStk tm S) k (c.val :: unliftStk tm S k) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [unliftStk]
  · simp [unliftStk, Function.update_of_ne h]

/-- Wall markers on the single tape. -/
private inductive Wall : Type
  | none
  | left
  | right
deriving DecidableEq

private instance : Fintype Wall where
  elems := {.none, .left, .right}
  complete w := by cases w <;> simp

private abbrev TrackCell (tm : FinTM2) : Type := Wall × (∀ k : tm.K, Option (SymK tm k))
private abbrev Cell (tm : FinTM2) : Type := Fin 3 ⊕ TrackCell tm

private def emptyTrk (tm : FinTM2) : ∀ k : tm.K, Option (SymK tm k) := fun _ => none

private noncomputable def trkUpdate (tm : FinTM2) (trk : ∀ k : tm.K, Option (SymK tm k))
    (k : tm.K) (val : Option (SymK tm k)) : ∀ k' : tm.K, Option (SymK tm k') :=
  fun k' => if h : k' = k then h ▸ val else trk k'

@[simp] private lemma trkUpdate_self (tm : FinTM2) (trk : ∀ k : tm.K, Option (SymK tm k))
    (k : tm.K) (val : Option (SymK tm k)) :
    trkUpdate tm trk k val k = val := by simp [trkUpdate]

@[simp] private lemma trkUpdate_ne (tm : FinTM2) (trk : ∀ k : tm.K, Option (SymK tm k))
    {k k' : tm.K} (h : k' ≠ k) (val : Option (SymK tm k)) :
    trkUpdate tm trk k val k' = trk k' := by simp [trkUpdate, h]

/-- Finite state space of the single-tape simulator. -/
private inductive SimSt (tm : FinTM2) : Type
  | initR
  | initL
  | exec (nd : Node tm) (v : tm.σ)
  | pushExp (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
  | pushPutL (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
  | pushSeek (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
  | pushWrite (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
  | opSeek (nd : Node tm) (v : tm.σ)
  | ret (next : Node tm) (v : tm.σ)
  | haltSeek
  | haltRet (b : Bool)
  | done (b : Bool)

private noncomputable instance simStFintype (tm : FinTM2) : Fintype (SimSt tm) := by
  classical
  let e : SimSt tm ≃
      (Bool ⊕ Bool ⊕ Fin 3) ⊕
      (Node tm × tm.σ × Fin 3) ⊕
      (Node tm × tm.σ × (Σ k : tm.K, SymK tm k) × Fin 4) :=
    { toFun := fun
        | .done b => .inl (.inl b)
        | .haltRet b => .inl (.inr (.inl b))
        | .initR => .inl (.inr (.inr 0))
        | .initL => .inl (.inr (.inr 1))
        | .haltSeek => .inl (.inr (.inr 2))
        | .exec n v => .inr (.inl (n, v, 0))
        | .opSeek n v => .inr (.inl (n, v, 1))
        | .ret n v => .inr (.inl (n, v, 2))
        | .pushExp n v k c => .inr (.inr (n, v, ⟨k, c⟩, 0))
        | .pushPutL n v k c => .inr (.inr (n, v, ⟨k, c⟩, 1))
        | .pushSeek n v k c => .inr (.inr (n, v, ⟨k, c⟩, 2))
        | .pushWrite n v k c => .inr (.inr (n, v, ⟨k, c⟩, 3))
      invFun := fun
        | .inl (.inl b) => .done b
        | .inl (.inr (.inl b)) => .haltRet b
        | .inl (.inr (.inr ⟨0, _⟩)) => .initR
        | .inl (.inr (.inr ⟨1, _⟩)) => .initL
        | .inl (.inr (.inr ⟨2, _⟩)) => .haltSeek
        | .inr (.inl (n, v, ⟨0, _⟩)) => .exec n v
        | .inr (.inl (n, v, ⟨1, _⟩)) => .opSeek n v
        | .inr (.inl (n, v, ⟨2, _⟩)) => .ret n v
        | .inr (.inr (n, v, ⟨k, c⟩, ⟨0, _⟩)) => .pushExp n v k c
        | .inr (.inr (n, v, ⟨k, c⟩, ⟨1, _⟩)) => .pushPutL n v k c
        | .inr (.inr (n, v, ⟨k, c⟩, ⟨2, _⟩)) => .pushSeek n v k c
        | .inr (.inr (n, v, ⟨k, c⟩, ⟨3, _⟩)) => .pushWrite n v k c
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with (b | b | ⟨i, hi⟩) | ⟨n, v, ⟨i, hi⟩⟩ | ⟨n, v, ⟨k, c⟩, ⟨i, hi⟩⟩
        · rfl
        · rfl
        · match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        · match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        · match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl }
  exact Fintype.ofEquiv _ e.symm

private noncomputable def simDelta (tm : FinTM2)
    (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (st : SimSt tm) (cell : Cell tm) : SimSt tm × Cell tm × Fin 3 :=
  match st with
  | .initR =>
    match cell with
    | .inl 1 =>
      let c : SymK tm tm.k₀ := ⟨inA.invFun false, mem_allSyms_of_init tm _⟩
      (.initR, .inr (.none, trkUpdate tm (emptyTrk tm) tm.k₀ (some c)), moveR)
    | .inl 2 =>
      let c : SymK tm tm.k₀ := ⟨inA.invFun true, mem_allSyms_of_init tm _⟩
      (.initR, .inr (.none, trkUpdate tm (emptyTrk tm) tm.k₀ (some c)), moveR)
    | _ =>
      (.initL, .inr (.right, emptyTrk tm), moveL)
  | .initL =>
    match cell with
    | .inl 0 =>
      (.exec ⟨tm.m tm.main, mem_stmtPool_main tm tm.main⟩ tm.initialState,
        .inr (.left, emptyTrk tm), moveS)
    | _ =>
      (.initL, cell, moveL)
  | .exec nd v =>
    match hq : nd.val with
    | .push k f q' =>
      have hc : f v ∈ allSyms tm k :=
        mem_stmtPool_pushSyms tm nd.property k (by rw [hq]; exact mem_pushSyms_of_push tm k f q' v)
      have hq' : q' ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
      (.pushExp ⟨q', hq'⟩ v k ⟨f v, hc⟩, .inr (.none, emptyTrk tm), moveL)
    | .peek _ _ _ =>
      (.opSeek nd v, cell, moveR)
    | .pop _ _ _ =>
      (.opSeek nd v, cell, moveR)
    | .load f q' =>
      have hq' : q' ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
      (.exec ⟨q', hq'⟩ (f v), cell, moveS)
    | .branch f q₁ q₂ =>
      have h1 : q₁ ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; simp only [stmtSubList, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl (self_mem_stmtSubList tm q₁))) nd.property
      have h2 : q₂ ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; simp only [stmtSubList, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (self_mem_stmtSubList tm q₂))) nd.property
      (.exec (if f v then ⟨q₁, h1⟩ else ⟨q₂, h2⟩) v, cell, moveS)
    | .goto f =>
      let l' := f v
      (.exec ⟨tm.m l', mem_stmtPool_main tm l'⟩ v, cell, moveS)
    | .halt =>
      (.haltSeek, cell, moveR)
  | .pushExp next v k c =>
    (.pushPutL next v k c, .inr (.left, emptyTrk tm), moveR)
  | .pushPutL next v k c =>
    (.pushSeek next v k c, cell, moveR)
  | .pushSeek next v k c =>
    match cell with
    | .inr (.right, _) => (.pushWrite next v k c, cell, moveL)
    | .inr (_, trk) =>
      match trk k with
      | some _ => (.pushWrite next v k c, cell, moveL)
      | none => (.pushSeek next v k c, cell, moveR)
    | .inl _ => (.pushSeek next v k c, cell, moveR)
  | .pushWrite next v k c =>
    match cell with
    | .inr (w, trk) => (.ret next v, .inr (w, trkUpdate tm trk k (some c)), moveL)
    | .inl _ => (.ret next v, cell, moveL)
  | .opSeek nd v =>
    match hq : nd.val with
    | .peek k f q' =>
      have hq' : q' ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
      match cell with
      | .inr (.right, _) => (.ret ⟨q', hq'⟩ (f v none), cell, moveL)
      | .inr (_, trk) =>
        match trk k with
        | some c => (.ret ⟨q', hq'⟩ (f v (some c.val)), cell, moveL)
        | none => (.opSeek nd v, cell, moveR)
      | .inl _ => (.opSeek nd v, cell, moveR)
    | .pop k f q' =>
      have hq' : q' ∈ stmtPool tm :=
        mem_stmtPool_of_sub tm (by
          rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
      match cell with
      | .inr (.right, _) => (.ret ⟨q', hq'⟩ (f v none), cell, moveL)
      | .inr (w, trk) =>
        match trk k with
        | some c => (.ret ⟨q', hq'⟩ (f v (some c.val)), .inr (w, trkUpdate tm trk k none), moveL)
        | none => (.opSeek nd v, cell, moveR)
      | .inl _ => (.opSeek nd v, cell, moveR)
    | _ => (.ret nd v, cell, moveL)
  | .ret next v =>
    match cell with
    | .inr (.left, _) => (.exec next v, cell, moveS)
    | _ => (.ret next v, cell, moveL)
  | .haltSeek =>
    match cell with
    | .inr (.right, _) => (.haltRet false, cell, moveL)
    | .inr (_, trk) =>
      match trk tm.k₁ with
      | some c => (.haltRet (outA c.val), cell, moveL)
      | none => (.haltSeek, cell, moveR)
    | .inl _ => (.haltSeek, cell, moveR)
  | .haltRet b =>
    match cell with
    | .inr (.left, _) => (.done b, cell, moveS)
    | _ => (.haltRet b, cell, moveL)
  | .done b => (.done b, cell, moveS)

private def simAcc (tm : FinTM2) : SimSt tm → Bool
  | .done b => b
  | _ => false

private noncomputable def simStep (tm : FinTM2)
    (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (c : SimSt tm × (ℤ → Cell tm) × ℤ) : SimSt tm × (ℤ → Cell tm) × ℤ :=
  let r := simDelta tm inA outA c.1 (c.2.1 c.2.2)
  (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)

private lemma simStep_keep (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (st st' : SimSt tm) (T : ℤ → Cell tm) (pos : ℤ) (c : Cell tm) (mv : Fin 3)
    (ht : T pos = c) (hd : simDelta tm inA outA st c = (st', c, mv)) :
    simStep tm inA outA (st, T, pos) = (st', T, pos + (mv.val : ℤ) - 1) := by
  simp only [simStep, ht, hd, update_eq_of_eq T pos c ht]

private def rawInit (tm : FinTM2) (x : List Bool) : ℤ → Cell tm := fun i =>
  match i with
  | Int.ofNat k => match x[k]? with | some false => .inl 1 | some true => .inl 2 | none => .inl 0
  | Int.negSucc _ => .inl 0

private lemma iter_add {α : Type} (f : α → α) (m k : ℕ) (c : α) :
    f^[m + k] c = f^[k] (f^[m] c) := by
  rw [show m + k = k + m from Nat.add_comm m k]
  exact Function.iterate_add_apply f k m c

/-- Multi-track tape invariant encoding stacks `S` between walls `L < R`. -/
private def TapeInv (tm : FinTM2) (T : ℤ → Cell tm) (L R : ℤ)
    (S : ∀ k : tm.K, List (SymK tm k)) : Prop :=
  L < R ∧
  T L = .inr (.left, emptyTrk tm) ∧
  (∃ trkR, T R = .inr (.right, trkR)) ∧
  (∀ i : ℤ, L < i → i < R → ∃ trk, T i = .inr (.none, trk)) ∧
  (∀ k : tm.K, ∃ pk : ℤ, L < pk ∧ pk + (S k).length ≤ R ∧
    (∀ i : ℤ, L < i → i < R →
      (match T i with | .inr (_, trk) => trk k | .inl _ => none) =
        if pk ≤ i ∧ i < pk + (S k).length then (S k)[(i - pk).toNat]? else none))

private lemma tapeInv_read_none (tm : FinTM2) {T : ℤ → Cell tm} {L R : ℤ}
    {S : ∀ k : tm.K, List (SymK tm k)} (h : TapeInv tm T L R S)
    {i : ℤ} (hiL : L < i) (hiR : i < R) :
    ∃ trk, T i = .inr (.none, trk) :=
  h.2.2.2.1 i hiL hiR

private lemma tapeInv_cell_trk (tm : FinTM2) {T : ℤ → Cell tm} {L R : ℤ}
    {S : ∀ k : tm.K, List (SymK tm k)} (h : TapeInv tm T L R S)
    (k : tm.K) :
    ∃ pk : ℤ, L < pk ∧ pk + (S k).length ≤ R ∧
      (∀ i : ℤ, L < i → i < R →
        (match T i with | .inr (_, trk) => trk k | .inl _ => none) =
          if pk ≤ i ∧ i < pk + (S k).length then (S k)[(i - pk).toNat]? else none) :=
  h.2.2.2.2 k

/-- Walk `ret next v` left across interior `.none`-wall cells until hitting `leftWall` at `L`. -/
private lemma walk_ret (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (next : Node tm) (v : tm.σ) (T : ℤ → Cell tm) (L : ℤ)
    (hL : T L = .inr (.left, emptyTrk tm))
    (_hmid : ∀ i : ℤ, L < i → ∀ pos', i ≤ pos' → True)
    (pos : ℤ) (hposL : L < pos)
    (hnone : ∀ i : ℤ, L < i → i ≤ pos → ∃ trk, T i = .inr (.none, trk)) :
    (simStep tm inA outA)^[(pos - L).toNat + 1] (.ret next v, T, pos) =
      (.exec next v, T, L) := by
  let m := (pos - L).toNat
  have hwalk : ∀ d : ℕ, ∀ p : ℤ, L < p → p - d ≥ L →
      (∀ i : ℤ, L < i → i ≤ p → ∃ trk, T i = .inr (.none, trk)) →
      p = L + d →
      (simStep tm inA outA)^[d] (.ret next v, T, p) = (.ret next v, T, L) := by
    intro d
    induction d with
    | zero => intro p _ _ _ hp; simp at hp; omega
    | succ d ih =>
      intro p hpL _ hn hp
      obtain ⟨trk, htp⟩ := hn p hpL (le_refl p)
      have hs : simStep tm inA outA (.ret next v, T, p) = (.ret next v, T, p - 1) := by
        rw [simStep_keep tm inA outA _ _ T p _ _ htp rfl, add_moveL]
      rw [Function.iterate_succ_apply, hs]
      by_cases hd0 : d = 0
      · subst hd0; simp only [Function.iterate_zero_apply]; exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      · exact ih (p - 1) (by omega) (by omega) (fun i hi1 hi2 => hn i hi1 (by omega)) (by omega)
  have hm := hwalk m pos hposL (by dsimp [m]; omega) hnone (by dsimp [m]; omega)
  rw [iter_add, hm, Function.iterate_one]
  rw [simStep_keep tm inA outA _ _ T L _ _ hL rfl, add_moveS]

/-- Walk `haltRet b` left until hitting `leftWall` at `L`, then transition to `done b`. -/
private lemma walk_haltRet (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (T : ℤ → Cell tm) (L : ℤ)
    (hL : T L = .inr (.left, emptyTrk tm))
    (pos : ℤ) (hposL : L < pos)
    (hnone : ∀ i : ℤ, L < i → i ≤ pos → ∃ trk, T i = .inr (.none, trk)) :
    (simStep tm inA outA)^[(pos - L).toNat + 1] (.haltRet b, T, pos) =
      (.done b, T, L) := by
  let m := (pos - L).toNat
  have hwalk : ∀ d : ℕ, ∀ p : ℤ, L < p →
      (∀ i : ℤ, L < i → i ≤ p → ∃ trk, T i = .inr (.none, trk)) →
      p = L + d →
      (simStep tm inA outA)^[d] (.haltRet b, T, p) = (.haltRet b, T, L) := by
    intro d
    induction d with
    | zero => intro p _ _ hp; simp at hp; omega
    | succ d ih =>
      intro p hpL hn hp
      obtain ⟨trk, htp⟩ := hn p hpL (le_refl p)
      have hs : simStep tm inA outA (.haltRet b, T, p) = (.haltRet b, T, p - 1) := by
        rw [simStep_keep tm inA outA _ _ T p _ _ htp rfl, add_moveL]
      rw [Function.iterate_succ_apply, hs]
      by_cases hd0 : d = 0
      · subst hd0; simp only [Function.iterate_zero_apply]; exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      · exact ih (p - 1) (by omega) (fun i hi1 hi2 => hn i hi1 (by omega)) (by omega)
  have hm := hwalk m pos hposL hnone (by dsimp [m]; omega)
  rw [iter_add, hm, Function.iterate_one]
  rw [simStep_keep tm inA outA _ _ T L _ _ hL rfl, add_moveS]

/-- `done b` loops forever. -/
private lemma done_iter (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (T : ℤ → Cell tm) (pos : ℤ) (t : ℕ) :
    (simStep tm inA outA)^[t] (.done b, T, pos) = (.done b, T, pos) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hs : simStep tm inA outA (.done b, T, pos) = (.done b, T, pos) := by
      rw [simStep_keep tm inA outA _ _ T pos (T pos) _ rfl rfl, add_moveS]
    rw [hs, ih]

/-- Generic right-seek helper for `pushSeek` across empty track-`k` cells. -/
private lemma walk_pushSeek (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (next : Node tm) (v : tm.σ) (k : tm.K) (c : SymK tm k)
    (T : ℤ → Cell tm) (L R : ℤ) (pos stop : ℤ)
    (_hL : L < pos) (hstop : pos ≤ stop) (hstopR : stop ≤ R)
    (hmid : ∀ i : ℤ, pos ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk k = none) :
    (simStep tm inA outA)^[(stop - pos).toNat] (.pushSeek next v k c, T, pos) =
      (.pushSeek next v k c, T, stop) := by
  have hwalk : ∀ d : ℕ, ∀ p : ℤ,
      p + d = stop →
      (∀ i : ℤ, p ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk k = none) →
      (simStep tm inA outA)^[d] (.pushSeek next v k c, T, p) = (.pushSeek next v k c, T, stop) := by
    intro d
    induction d with
    | zero => intro p hp _; simp at hp; subst hp; rfl
    | succ d ih =>
      intro p hp hm
      obtain ⟨trk, htp, hnone⟩ := hm p (le_refl p) (by omega)
      have hs : simStep tm inA outA (.pushSeek next v k c, T, p) =
          (.pushSeek next v k c, T, p + 1) := by
        rw [simStep_keep tm inA outA _ (.pushSeek next v k c) T p _ moveR htp (by simp only [simDelta, hnone]), add_moveR]
      rw [Function.iterate_succ_apply, hs]
      exact ih (p + 1) (by omega) (fun i hi1 hi2 => hm i (by omega) hi2)
  exact hwalk (stop - pos).toNat pos (by omega) hmid

/-- Generic right-seek helper for `opSeek` across empty track-`k` cells. -/
private lemma walk_opSeek (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (nd : Node tm) (v : tm.σ) (k : tm.K)
    (hkind : (∃ f q', nd.val = .peek k f q') ∨ (∃ f q', nd.val = .pop k f q'))
    (T : ℤ → Cell tm) (pos stop : ℤ)
    (hstop : pos ≤ stop)
    (hmid : ∀ i : ℤ, pos ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk k = none) :
    (simStep tm inA outA)^[(stop - pos).toNat] (.opSeek nd v, T, pos) =
      (.opSeek nd v, T, stop) := by
  have hwalk : ∀ d : ℕ, ∀ p : ℤ, p + d = stop →
      (∀ i : ℤ, p ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk k = none) →
      (simStep tm inA outA)^[d] (.opSeek nd v, T, p) = (.opSeek nd v, T, stop) := by
    intro d
    induction d with
    | zero => intro p hp _; simp at hp; subst hp; rfl
    | succ d ih =>
      intro p hp hm
      obtain ⟨trk, htp, hnone⟩ := hm p (le_refl p) (by omega)
      have hs : simStep tm inA outA (.opSeek nd v, T, p) = (.opSeek nd v, T, p + 1) := by
        obtain ⟨nd_val, hnd⟩ := nd
        rcases hkind with ⟨f, q', hq⟩ | ⟨f, q', hq⟩ <;>
        · dsimp only at hq; subst nd_val
          rw [simStep_keep tm inA outA _ (.opSeek ⟨_, hnd⟩ v) T p _ moveR htp (by simp only [simDelta, hnone]), add_moveR]
      rw [Function.iterate_succ_apply, hs]
      exact ih (p + 1) (by omega) (fun i hi1 hi2 => hm i (by omega) hi2)
  exact hwalk (stop - pos).toNat pos (by omega) hmid

/-- Generic right-seek helper for `haltSeek` across empty track-`k₁` cells. -/
private lemma walk_haltSeek (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (T : ℤ → Cell tm) (pos stop : ℤ)
    (hstop : pos ≤ stop)
    (hmid : ∀ i : ℤ, pos ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk tm.k₁ = none) :
    (simStep tm inA outA)^[(stop - pos).toNat] (.haltSeek, T, pos) =
      (.haltSeek, T, stop) := by
  have hwalk : ∀ d : ℕ, ∀ p : ℤ, p + d = stop →
      (∀ i : ℤ, p ≤ i → i < stop → ∃ trk, T i = .inr (.none, trk) ∧ trk tm.k₁ = none) →
      (simStep tm inA outA)^[d] (.haltSeek, T, p) = (.haltSeek, T, stop) := by
    intro d
    induction d with
    | zero => intro p hp _; simp at hp; subst hp; rfl
    | succ d ih =>
      intro p hp hm
      obtain ⟨trk, htp, hnone⟩ := hm p (le_refl p) (by omega)
      have hs : simStep tm inA outA (.haltSeek, T, p) = (.haltSeek, T, p + 1) := by
        rw [simStep_keep tm inA outA _ .haltSeek T p _ moveR htp (by simp only [simDelta, hnone]), add_moveR]
      rw [Function.iterate_succ_apply, hs]
      exact ih (p + 1) (by omega) (fun i hi1 hi2 => hm i (by omega) hi2)
  exact hwalk (stop - pos).toNat pos (by omega) hmid

/-- Simulate `rawInit` phase: takes `2 * n + 2` steps and establishes `TapeInv` at `(-1, n)`. -/
private lemma init_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (x : List Bool) :
    let n := x.length
    let S0 : ∀ k : tm.K, List (SymK tm k) := fun k =>
      if h : k = tm.k₀ then
        h ▸ x.map (fun b => ⟨inA.invFun b, mem_allSyms_of_init tm _⟩)
      else []
    ∃ T,
      (simStep tm inA outA)^[2 * n + 2] (.initR, rawInit tm x, 0) =
        (.exec ⟨tm.m tm.main, mem_stmtPool_main tm tm.main⟩ tm.initialState, T, -1) ∧
      TapeInv tm T (-1) n S0 := by
  intro n S0
  let mkCell (b : Bool) : Cell tm :=
    .inr (.none, trkUpdate tm (emptyTrk tm) tm.k₀ (some ⟨inA.invFun b, mem_allSyms_of_init tm _⟩))
  let T1 : ℤ → Cell tm := fun i =>
    match i with
    | Int.ofNat k => match x[k]? with | some b => mkCell b | none => .inl 0
    | Int.negSucc _ => .inl 0
  let T2 : ℤ → Cell tm := Function.update T1 n (.inr (.right, emptyTrk tm))
  let T3 : ℤ → Cell tm := Function.update T2 (-1) (.inr (.left, emptyTrk tm))
  -- Build intermediate tape after processing first `d` bits
  let midT (d : ℕ) : ℤ → Cell tm := fun i =>
    match i with
    | Int.ofNat k =>
      if k < d then match x[k]? with | some b => mkCell b | none => .inl 0
      else rawInit tm x i
    | Int.negSucc _ => .inl 0
  have hwalkR : ∀ d ≤ n, (simStep tm inA outA)^[d] (.initR, rawInit tm x, 0) =
      (SimSt.initR, midT d, (d : ℤ)) := by
    intro d hd
    induction d with
    | zero =>
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext i; cases i <;> simp [midT, rawInit]
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hkx : d < x.length := by omega
      have hget : x[d]? = some x[d] := List.getElem?_eq_getElem hkx
      have hcell : midT d d = match x[d] with | false => .inl 1 | true => .inl 2 := by
        change (if d < d then _ else rawInit tm x (Int.ofNat d)) = _
        simp only [lt_irrefl, ↓reduceIte, rawInit, hget]
        cases x[d] <;> rfl
      have hupd : Function.update (midT d) d (mkCell x[d]) = midT (d + 1) := by
        funext i
        by_cases hid : i = (d : ℤ)
        · subst hid
          simp only [Function.update_self]
          change mkCell x[d] = if d < d + 1 then (match x[d]? with | some b => mkCell b | none => .inl 0) else _
          simp [hget]
        · rw [Function.update_of_ne hid]
          cases i with
          | negSucc _ => rfl
          | ofNat k =>
            have hkd : k ≠ d := fun h => hid (by subst h; rfl)
            simp only [midT]
            by_cases h1 : k < d
            · simp [h1, Nat.lt_succ_of_lt h1]
            · have h2 : ¬ k < d + 1 := by omega
              simp [h1, h2]
      cases hxb : x[d] with
      | false =>
        simp only [simStep, simDelta, hcell, hxb, add_moveR]
        refine Prod.ext rfl (Prod.ext ?_ (by push_cast; ring))
        simpa [mkCell, hxb] using hupd
      | true =>
        simp only [simStep, simDelta, hcell, hxb, add_moveR]
        refine Prod.ext rfl (Prod.ext ?_ (by push_cast; ring))
        simpa [mkCell, hxb] using hupd
  have hmidn : midT n = T1 := by
    funext i; cases i with
    | negSucc _ => rfl
    | ofNat k =>
      by_cases hk : k < n
      · simp [midT, T1, hk]
      · simp [midT, T1, hk, rawInit, List.getElem?_eq_none (by omega : x.length ≤ k)]
  have hs_endR : simStep tm inA outA (.initR, T1, n) = (SimSt.initL, T2, (n : ℤ) - 1) := by
    have htn : T1 n = .inl 0 := by
      change (match x[n]? with | some b => mkCell b | none => .inl 0) = .inl 0
      simp [List.getElem?_eq_none (le_refl n)]
    simp only [simStep, simDelta, htn, T2, add_moveL]
  have hT1 : ∀ (m : ℕ) (hm : m < x.length), T1 (m : ℤ) = mkCell (x[m]'hm) := by
    intro m hm
    have hgetm : x[m]? = some (x[m]'hm) := List.getElem?_eq_getElem hm
    change (match x[m]? with | some b => mkCell b | none => .inl 0) = mkCell (x[m]'hm)
    rw [hgetm]
  -- Walk initL from n - 1 down to -1 (n steps)
  have hwalkL : ∀ d ≤ n, (simStep tm inA outA)^[d] (.initL, T2, (n : ℤ) - 1) =
      (.initL, T2, (n : ℤ) - 1 - d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      set p : ℤ := (n : ℤ) - 1 - d
      have hp0 : 0 ≤ p := by omega
      have hpn : p < n := by omega
      have hpn_len : p.toNat < x.length := by omega
      have htp : T2 p = mkCell (x[p.toNat]'hpn_len) := by
        rw [show T2 = Function.update T1 n _ from rfl, Function.update_of_ne (by omega : p ≠ n)]
        have hp_eq : p = (p.toNat : ℤ) := (Int.toNat_of_nonneg hp0).symm
        rw [show T1 p = T1 (p.toNat : ℤ) from congrArg T1 hp_eq]
        exact hT1 p.toNat hpn_len
      rw [simStep_keep tm inA outA _ _ T2 p _ _ htp rfl, add_moveL]
      exact Prod.ext rfl (Prod.ext rfl (by dsimp only [p]; omega))
  have hs_endL : simStep tm inA outA (.initL, T2, -1) =
      (.exec ⟨tm.m tm.main, mem_stmtPool_main tm tm.main⟩ tm.initialState, T3, -1) := by
    have ht : T2 (-1) = .inl 0 := by
      rw [show T2 = Function.update T1 n _ from rfl, Function.update_of_ne (by omega : (-1 : ℤ) ≠ n)]
      rfl
    simp only [simStep, simDelta, ht, T3, add_moveS]
  refine ⟨T3, ?_, ?_⟩
  · have h1 : (simStep tm inA outA)^[n + 1] (.initR, rawInit tm x, 0) = (.initL, T2, (n : ℤ) - 1) := by
      rw [iter_add, hwalkR n (le_refl n), hmidn, Function.iterate_one, hs_endR]
    have h2 : (simStep tm inA outA)^[(n + 1) + n] (.initR, rawInit tm x, 0) = (.initL, T2, -1) := by
      rw [iter_add, h1, hwalkL n (le_refl n)]
      exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    rw [show 2 * n + 2 = ((n + 1) + n) + 1 by omega, iter_add, h2, Function.iterate_one, hs_endL]
  · refine ⟨by omega, by simp [T3], ⟨emptyTrk tm, by simp [T3, T2]⟩,
      ?_, ?_⟩
    · intro i hi1 hi2
      have hneL : i ≠ -1 := by omega
      have hneR : i ≠ n := by omega
      simp only [T3, T2, Function.update_of_ne hneL, Function.update_of_ne hneR]
      cases i with
      | negSucc _ => omega
      | ofNat m =>
        have hm : m < x.length := by change (m : ℤ) < (n : ℤ) at hi2; omega
        exact ⟨_, by rw [show Int.ofNat m = (m : ℤ) from rfl, hT1 m hm]⟩
    · intro k
      by_cases hk : k = tm.k₀
      · subst hk
        refine ⟨0, by omega, by simp [S0, n], ?_⟩
        intro i hi1 hi2
        have hneL : i ≠ -1 := by omega
        have hneR : i ≠ n := by omega
        simp only [T3, T2, Function.update_of_ne hneL, Function.update_of_ne hneR]
        cases i with
        | negSucc _ => omega
        | ofNat m =>
          have hm : m < x.length := by change (m : ℤ) < (n : ℤ) at hi2; omega
          have hget : x[m]? = some (x[m]'hm) := List.getElem?_eq_getElem hm
          have hcond : (0 : ℤ) ≤ Int.ofNat m ∧ Int.ofNat m < 0 + (S0 tm.k₀).length := by
            simp [S0, hm]
          rw [if_pos hcond, show Int.ofNat m = (m : ℤ) from rfl, hT1 m hm]
          have hto : ((m : ℤ) - 0).toNat = m := by omega
          rw [hto]; simp [mkCell, S0, hget]
      · refine ⟨n, by omega, by simp [S0, hk], ?_⟩
        intro i hi1 hi2
        have hneL : i ≠ -1 := by omega
        have hneR : i ≠ n := by omega
        simp only [T3, T2, Function.update_of_ne hneL, Function.update_of_ne hneR]
        cases i with
        | negSucc _ => omega
        | ofNat m =>
          have hm : m < x.length := by change (m : ℤ) < (n : ℤ) at hi2; omega
          have hcond : ¬ ((n : ℤ) ≤ Int.ofNat m ∧ Int.ofNat m < n + (S0 k).length) := by
            simp [S0, hk]
          rw [if_neg hcond, show Int.ofNat m = (m : ℤ) from rfl, hT1 m hm]
          simp [mkCell, hk, emptyTrk]

/-- Simulate one `push k f q'` atomic step in at most `2 * (R - L) + 5` steps, expanding `L` to `L - 1`. -/
private lemma push_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (nd : Node tm) (v : tm.σ) (k : tm.K) (f : tm.σ → tm.Γ k) (q' : tm.Stmt)
    (hq : nd.val = .push k f q')
    (T : ℤ → Cell tm) (L R : ℤ) (S : ∀ k' : tm.K, List (SymK tm k'))
    (hinv : TapeInv tm T L R S) :
    ∃ (t : ℕ) (T' : ℤ → Cell tm),
      t ≤ 2 * (R - L).toNat + 5 ∧
      (simStep tm inA outA)^[t] (.exec nd v, T, L) =
        (.exec ⟨q', mem_stmtPool_of_sub tm (by
            rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property⟩ v,
          T', L - 1) ∧
      TapeInv tm T' (L - 1) R (Function.update S k
        (⟨f v, mem_stmtPool_pushSyms tm nd.property k (by rw [hq]; exact mem_pushSyms_of_push tm k f q' v)⟩ :: S k)) := by
  have hc_mem : f v ∈ allSyms tm k :=
    mem_stmtPool_pushSyms tm nd.property k (by rw [hq]; exact mem_pushSyms_of_push tm k f q' v)
  let c : SymK tm k := ⟨f v, hc_mem⟩
  have hq'_mem : q' ∈ stmtPool tm :=
    mem_stmtPool_of_sub tm (by
      rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) nd.property
  let next : Node tm := ⟨q', hq'_mem⟩
  obtain ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩ := hinv
  obtain ⟨pk, hpkL, hpkR, hpk⟩ := htrks k
  let T1 := Function.update T L (.inr (.none, emptyTrk tm))
  let T2 := Function.update T1 (L - 1) (.inr (.left, emptyTrk tm))
  -- Steps 0 -> 1 -> 2 -> 3: expand left wall to L - 1, land at L in pushSeek
  have hs1 : simStep tm inA outA (.exec nd v, T, L) = (.pushExp next v k c, T1, L - 1) := by
    obtain ⟨nd_val, hnd⟩ := nd
    dsimp only at hq; subst nd_val
    simp only [simStep, simDelta, add_moveL]; rfl
  have hs2 : simStep tm inA outA (.pushExp next v k c, T1, L - 1) =
      (.pushPutL next v k c, T2, L) := by
    simp only [simStep, simDelta, T2, add_moveR]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  have hs3 : simStep tm inA outA (.pushPutL next v k c, T2, L) =
      (.pushSeek next v k c, T2, L + 1) := by
    rw [simStep_keep tm inA outA _ _ T2 L (T2 L) _ rfl rfl, add_moveR]
  -- Pick stop index: pk if (S k).length > 0, else R
  let stop : ℤ := if (S k).length = 0 then R else pk
  have hstop_ge : L + 1 ≤ stop := by
    dsimp only [stop]; split_ifs <;> omega
  have hstop_le : stop ≤ R := by
    dsimp only [stop]; split_ifs <;> omega
  have hT2_mid (i : ℤ) (hi1 : L - 1 < i) (hi2 : i < R) : ∃ trk, T2 i = .inr (.none, trk) := by
    by_cases hiL : i = L
    · subst i; exact ⟨emptyTrk tm, by simp [T2, T1, Function.update_of_ne (by omega : L ≠ L - 1)]⟩
    · have hne1 : i ≠ L - 1 := by omega
      simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hiL]
      exact hmid i (by omega) hi2
  have hseek := walk_pushSeek tm inA outA next v k c T2 (L - 1) R (L + 1) stop
    (by omega) hstop_ge hstop_le (fun i hi1 hi2 => by
      have hne1 : i ≠ L - 1 := by omega
      have hneL : i ≠ L := by omega
      obtain ⟨trk, ht⟩ := hmid i (by omega) (by omega)
      refine ⟨trk, by simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hneL, ht], ?_⟩
      have htk := hpk i (by omega) (by omega)
      rw [ht] at htk; dsimp only at htk
      rw [htk]
      dsimp only [stop] at hi2
      by_cases hsz : (S k).length = 0
      · rw [if_pos hsz] at hi2; split_ifs with hc
        · exfalso; omega
        · rfl
      · rw [if_neg hsz] at hi2; split_ifs with hc
        · exfalso; omega
        · rfl)
  have hs_hit : simStep tm inA outA (.pushSeek next v k c, T2, stop) =
      (.pushWrite next v k c, T2, stop - 1) := by
    dsimp only [stop]
    split_ifs with hz
    · have htR : T2 R = .inr (.right, trkR) := by
        simp only [T2, T1, Function.update_of_ne (by omega : R ≠ L - 1),
          Function.update_of_ne (by omega : R ≠ L), hTR]
      rw [simStep_keep tm inA outA _ _ T2 R _ _ htR rfl, add_moveL]
    · have hpk_lt : pk < R := by omega
      obtain ⟨trk, ht⟩ := hmid pk hpkL hpk_lt
      have ht2 : T2 pk = .inr (.none, trk) := by
        simp only [T2, T1, Function.update_of_ne (by omega : pk ≠ L - 1),
          Function.update_of_ne (by omega : pk ≠ L), ht]
      have htk := hpk pk hpkL hpk_lt
      rw [ht, if_pos ⟨le_refl pk, by omega⟩] at htk; dsimp only at htk
      rw [Int.sub_self, Int.toNat_zero] at htk
      have hpos : 0 < (S k).length := by omega
      rw [List.getElem?_eq_getElem hpos] at htk
      rw [simStep_keep tm inA outA _ (.pushWrite next v k c) T2 pk _ moveL ht2 (by simp only [simDelta, htk]), add_moveL]
  obtain ⟨trkW, htrkW⟩ := hT2_mid (stop - 1) (by omega) (by omega)
  let T3 := Function.update T2 (stop - 1) (.inr (.none, trkUpdate tm trkW k (some c)))
  have hs_write : simStep tm inA outA (.pushWrite next v k c, T2, stop - 1) =
      (.ret next v, T3, stop - 2) := by
    simp only [simStep, simDelta, htrkW, T3, add_moveL]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  -- Return from stop - 2 (note stop - 2 >= L - 1)
  have hT3_L1 : T3 (L - 1) = .inr (.left, emptyTrk tm) := by
    simp only [T3, Function.update_of_ne (by omega : L - 1 ≠ stop - 1), T2, Function.update_self]
  have hT3_mid (i : ℤ) (hi1 : L - 1 < i) (hi2 : i < R) : ∃ trk, T3 i = .inr (.none, trk) := by
    by_cases his : i = stop - 1
    · subst i; exact ⟨trkUpdate tm trkW k (some c), by simp [T3]⟩
    · simp only [T3, Function.update_of_ne his]; exact hT2_mid i hi1 hi2
  -- If stop - 2 = L - 1, ret finishes in 1 step; otherwise walk_ret
  have hret : ∃ tr : ℕ, tr ≤ (stop - L).toNat ∧
      (simStep tm inA outA)^[tr] (.ret next v, T3, stop - 2) = (.exec next v, T3, L - 1) := by
    by_cases hbase : stop - 2 = L - 1
    · refine ⟨1, by omega, ?_⟩
      rw [hbase, Function.iterate_one]
      rw [simStep_keep tm inA outA _ _ T3 (L - 1) _ _ hT3_L1 rfl, add_moveS]
    · have hgt : L - 1 < stop - 2 := by omega
      refine ⟨((stop - 2) - (L - 1)).toNat + 1, by omega, ?_⟩
      exact walk_ret tm inA outA next v T3 (L - 1) hT3_L1 (fun _ _ _ _ => trivial)
        (stop - 2) hgt (fun i hi1 hi2 => hT3_mid i hi1 (by omega))
  obtain ⟨tr, htr_le, hret_eq⟩ := hret
  refine ⟨3 + (stop - (L + 1)).toNat + 1 + 1 + tr, T3, by omega, ?_, ?_⟩
  · have h3 : (simStep tm inA outA)^[3] (.exec nd v, T, L) = (.pushSeek next v k c, T2, L + 1) := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, hs3]
    have h4 : (simStep tm inA outA)^[3 + (stop - (L + 1)).toNat] (.exec nd v, T, L) =
        (.pushSeek next v k c, T2, stop) := by rw [iter_add, h3, hseek]
    have h5 : (simStep tm inA outA)^[3 + (stop - (L + 1)).toNat + 1] (.exec nd v, T, L) =
        (.pushWrite next v k c, T2, stop - 1) := by rw [iter_add, h4, Function.iterate_one, hs_hit]
    have h6 : (simStep tm inA outA)^[3 + (stop - (L + 1)).toNat + 1 + 1] (.exec nd v, T, L) =
        (.ret next v, T3, stop - 2) := by rw [iter_add, h5, Function.iterate_one, hs_write]
    rw [iter_add, h6, hret_eq]
  · refine ⟨by omega, hT3_L1,
      ⟨trkR, by simp only [T3, Function.update_of_ne (by omega : R ≠ stop - 1),
        T2, Function.update_of_ne (by omega : R ≠ L - 1),
        T1, Function.update_of_ne (by omega : R ≠ L), hTR]⟩,
      hT3_mid, ?_⟩
    intro k'
    by_cases hkk : k' = k
    · subst k'
      by_cases hz : (S k).length = 0
      · have hstop_eq : stop = R := by simp [stop, hz]
        have hSnil : S k = [] := List.eq_nil_of_length_eq_zero hz
        refine ⟨R - 1, by omega, by rw [Function.update_self, hSnil]; simp, ?_⟩
        intro i hi1 hi2
        rw [Function.update_self, hSnil]
        by_cases his : i = R - 1
        · subst i
          rw [if_pos ⟨le_refl _, by simp⟩]
          simp [T3, ← hstop_eq, c]
        · have hne_stop : i ≠ stop - 1 := by rw [hstop_eq]; exact his
          rw [if_neg (by simp; omega)]
          simp only [T3, Function.update_of_ne hne_stop]
          by_cases hiL : i = L
          · subst i
            simp [T2, T1, Function.update_of_ne (by omega : L ≠ L - 1), emptyTrk]
          · have hne1 : i ≠ L - 1 := by omega
            simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hiL]
            rw [hpk i (by omega) hi2, hSnil]; simp
      · have hstop_eq : stop = pk := by simp [stop, hz]
        refine ⟨pk - 1, by omega, by rw [Function.update_self, List.length_cons]; omega, ?_⟩
        intro i hi1 hi2
        rw [Function.update_self, List.length_cons]
        by_cases his : i = pk - 1
        · subst i
          rw [if_pos ⟨le_refl _, by omega⟩]
          simp [T3, ← hstop_eq, c]
        · have hne_stop : i ≠ stop - 1 := by rw [hstop_eq]; exact his
          simp only [T3, Function.update_of_ne hne_stop]
          by_cases hiL : i = L
          · subst i
            simp only [T2, T1, Function.update_of_ne (by omega : L ≠ L - 1), Function.update_self, emptyTrk]
            rw [if_neg (by omega)]
          · have hne1 : i ≠ L - 1 := by omega
            simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hiL]
            rw [hpk i (by omega) hi2]
            by_cases hcond : pk ≤ i ∧ i < pk + (S k).length
            · rw [if_pos hcond, if_pos ⟨by omega, by omega⟩]
              have hidx : (i - (pk - 1)).toNat = (i - pk).toNat + 1 := by omega
              rw [hidx, List.getElem?_cons_succ]
            · rw [if_neg hcond, if_neg (by omega)]
    · obtain ⟨pk', hpk'L, hpk'R, hpk'⟩ := htrks k'
      refine ⟨pk', by omega, by simpa [Function.update_of_ne hkk] using hpk'R, ?_⟩
      intro i hi1 hi2
      simp only [Function.update_of_ne hkk]
      have hsame : (match T3 i with | .inr (_, trk) => trk k' | .inl _ => none) =
          (match T2 i with | .inr (_, trk) => trk k' | .inl _ => none) := by
        by_cases his : i = stop - 1
        · subst i
          simp only [T3, Function.update_self, htrkW]; rw [trkUpdate_ne tm trkW hkk]
        · simp only [T3, Function.update_of_ne his]
      rw [hsame]
      by_cases hiL : i = L
      · subst i
        simp only [T2, T1, Function.update_of_ne (by omega : L ≠ L - 1), Function.update_self, emptyTrk]
        rw [if_neg (by omega)]
      · have hne1 : i ≠ L - 1 := by omega
        simp only [T2, T1, Function.update_of_ne hne1, Function.update_of_ne hiL]
        exact hpk' i (by omega) hi2

/-- Simulate one `peek` or `pop` atomic step in at most `2 * (R - L) + 2` steps. -/
private lemma op_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (nd : Node tm) (v : tm.σ) (k : tm.K) (f : tm.σ → Option (tm.Γ k) → tm.σ) (q' : tm.Stmt)
    (isPop : Bool)
    (hq : nd.val = if isPop then .pop k f q' else .peek k f q')
    (T : ℤ → Cell tm) (L R : ℤ) (S : ∀ k' : tm.K, List (SymK tm k'))
    (hinv : TapeInv tm T L R S) :
    ∃ (t : ℕ) (T' : ℤ → Cell tm),
      t ≤ 2 * (R - L).toNat + 2 ∧
      (simStep tm inA outA)^[t] (.exec nd v, T, L) =
        (.exec ⟨q', mem_stmtPool_of_sub tm (by
            cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;>
              (rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q'))) nd.property⟩
          (f v ((S k).head?.map Subtype.val)),
          T', L) ∧
      TapeInv tm T' L R (if isPop then Function.update S k (S k).tail else S) := by
  have hq'_mem : q' ∈ stmtPool tm :=
    mem_stmtPool_of_sub tm (by
      cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;>
        (rw [hq]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q'))) nd.property
  let next : Node tm := ⟨q', hq'_mem⟩
  obtain ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩ := hinv
  obtain ⟨pk, hpkL, hpkR, hpk⟩ := htrks k
  have hkind : (∃ f' q'', nd.val = .peek k f' q'') ∨ (∃ f' q'', nd.val = .pop k f' q'') := by
    cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq
    · exact Or.inl ⟨f, q', hq⟩
    · exact Or.inr ⟨f, q', hq⟩
  have hs0 : simStep tm inA outA (.exec nd v, T, L) = (.opSeek nd v, T, L + 1) := by
    obtain ⟨nd_val, hnd⟩ := nd
    cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;>
    · subst nd_val
      rw [simStep_keep tm inA outA _ (.opSeek ⟨_, hnd⟩ v) T L (T L) moveR rfl (by simp only [simDelta]), add_moveR]
  let stop : ℤ := if (S k).length = 0 then R else pk
  have hstop_ge : L + 1 ≤ stop := by dsimp only [stop]; split_ifs <;> omega
  have hstop_le : stop ≤ R := by dsimp only [stop]; split_ifs <;> omega
  have hseek := walk_opSeek tm inA outA nd v k hkind T (L + 1) stop hstop_ge (fun i hi1 hi2 => by
    obtain ⟨trk, ht⟩ := hmid i (by omega) (by omega)
    refine ⟨trk, ht, ?_⟩
    have htk := hpk i (by omega) (by omega)
    rw [ht] at htk
    change trk k = _ at htk
    rw [htk]
    dsimp only [stop] at hi2
    by_cases hsz : (S k).length = 0
    · rw [if_pos hsz] at hi2; split_ifs with hc
      · exfalso; omega
      · rfl
    · rw [if_neg hsz] at hi2; split_ifs with hc
      · exfalso; omega
      · rfl)
  -- Hit at stop!
  have hhit : ∃ T',
      simStep tm inA outA (.opSeek nd v, T, stop) =
        (.ret next (f v ((S k).head?.map Subtype.val)), T', stop - 1) ∧
      TapeInv tm T' L R (if isPop then Function.update S k (S k).tail else S) := by
    by_cases hz : (S k).length = 0
    · have hstop_eq : stop = R := by simp [stop, hz]
      have hhead : (S k).head? = none := by
        cases h : S k <;> simp_all
      refine ⟨T, ?_, ?_⟩
      · rw [hstop_eq, hhead]
        obtain ⟨nd_val, hnd⟩ := nd
        cases isPop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢ <;>
        · subst nd_val
          rw [simStep_keep tm inA outA _ (.ret next (f v none)) T R _ moveL hTR (by simp only [simDelta]; rfl), add_moveL]; rfl
      · cases isPop
        · exact ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩
        · have hupd : Function.update S k (S k).tail = S := by
            funext k'; by_cases h : k' = k
            · subst k'; simp; cases hS : S k <;> simp_all
            · simp [Function.update_of_ne h]
          rw [if_pos rfl, hupd]
          exact ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩
    · have hstop_eq : stop = pk := by simp [stop, hz]
      have hpk_lt : pk < R := by omega
      obtain ⟨trk, ht⟩ := hmid pk hpkL hpk_lt
      have hpos : 0 < (S k).length := by omega
      obtain ⟨c, tl, hcons⟩ : ∃ c tl, S k = c :: tl := by
        cases hS : S k with
        | nil => simp [hS] at hpos
        | cons c tl => exact ⟨c, tl, rfl⟩
      have htk := hpk pk hpkL hpk_lt
      rw [ht, if_pos ⟨le_refl pk, by omega⟩] at htk; dsimp only at htk
      rw [Int.sub_self, Int.toNat_zero, hcons, List.getElem?_cons_zero] at htk
      cases isPop
      · refine ⟨T, ?_, ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩⟩
        rw [hstop_eq, hcons]
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        obtain ⟨nd_val, hnd⟩ := nd
        dsimp only at hq; subst nd_val
        rw [simStep_keep tm inA outA _ (.ret next (f v (some c.val))) T pk _ moveL ht
          (by simp only [simDelta, htk]; rfl), add_moveL]
        simp only [List.head?_cons, Option.map_some]
      · let T' := Function.update T pk (.inr (.none, trkUpdate tm trk k none))
        refine ⟨T', ?_, ?_⟩
        · rw [hstop_eq, hcons]
          simp only [↓reduceIte] at hq
          obtain ⟨nd_val, hnd⟩ := nd
          dsimp only at hq; subst nd_val
          simp only [simStep, simDelta, ht, htk, List.head?_cons, Option.map_some, T', add_moveL]; rfl
        · refine ⟨hLR, by simp [T', Function.update_of_ne (by omega : L ≠ pk), hTL],
            ⟨trkR, by simp [T', Function.update_of_ne (by omega : R ≠ pk), hTR]⟩,
            fun i hi1 hi2 => by
              by_cases hip : i = pk
              · subst i; exact ⟨trkUpdate tm trk k none, by simp [T']⟩
              · simp [T', Function.update_of_ne hip]; exact hmid i hi1 hi2,
            fun k' => ?_⟩
          by_cases hkk : k' = k
          · subst k'
            refine ⟨pk + 1, by omega, by rw [if_pos rfl, Function.update_self, hcons, List.tail_cons]; rw [hcons, List.length_cons] at hpkR; omega, ?_⟩
            intro i hi1 hi2
            rw [if_pos rfl, Function.update_self, hcons, List.tail_cons]
            by_cases hip : i = pk
            · subst i
              simp only [T', Function.update_self, trkUpdate_self]
              rw [if_neg (by omega)]
            · simp only [T', Function.update_of_ne hip]
              rw [hpk i hi1 hi2, hcons]
              simp only [List.length_cons]
              by_cases hcond : pk + 1 ≤ i ∧ i < pk + 1 + tl.length
              · rw [if_pos hcond, if_pos ⟨by omega, by omega⟩]
                have hidx : (i - pk).toNat = (i - (pk + 1)).toNat + 1 := by omega
                rw [hidx, List.getElem?_cons_succ]
              · rw [if_neg hcond, if_neg (by omega)]
          · obtain ⟨pk', hpk'L, hpk'R, hpk'⟩ := htrks k'
            refine ⟨pk', hpk'L, by simpa [Function.update_of_ne hkk] using hpk'R, ?_⟩
            intro i hi1 hi2
            rw [if_pos rfl, Function.update_of_ne hkk]
            have hsame : (match T' i with | .inr (_, trk') => trk' k' | .inl _ => none) =
                (match T i with | .inr (_, trk') => trk' k' | .inl _ => none) := by
              by_cases hip : i = pk
              · subst i; simp only [T', Function.update_self, ht]; rw [trkUpdate_ne tm trk hkk]
              · simp only [T', Function.update_of_ne hip]
            rw [hsame]; exact hpk' i hi1 hi2
  obtain ⟨T', hs_hit, hinv'⟩ := hhit
  have hret : ∃ tr : ℕ, tr ≤ (stop - L).toNat ∧
      (simStep tm inA outA)^[tr] (.ret next (f v ((S k).head?.map Subtype.val)), T', stop - 1) =
        (.exec next (f v ((S k).head?.map Subtype.val)), T', L) := by
    by_cases hbase : stop - 1 = L
    · refine ⟨1, by omega, ?_⟩
      rw [hbase, Function.iterate_one]
      rw [simStep_keep tm inA outA _ _ T' L _ _ hinv'.2.1 rfl, add_moveS]
    · refine ⟨((stop - 1) - L).toNat + 1, by omega, ?_⟩
      exact walk_ret tm inA outA next _ T' L hinv'.2.1 (fun _ _ _ _ => trivial)
        (stop - 1) (by omega) (fun i hi1 hi2 => hinv'.2.2.2.1 i hi1 (by omega))
  obtain ⟨tr, htr_le, hret_eq⟩ := hret
  refine ⟨1 + (stop - (L + 1)).toNat + 1 + tr, T', by omega, ?_, hinv'⟩
  have h1 : (simStep tm inA outA)^[1 + (stop - (L + 1)).toNat] (.exec nd v, T, L) =
      (.opSeek nd v, T, stop) := by rw [iter_add, Function.iterate_one, hs0, hseek]
  have h2 : (simStep tm inA outA)^[1 + (stop - (L + 1)).toNat + 1] (.exec nd v, T, L) =
      (.ret next (f v ((S k).head?.map Subtype.val)), T', stop - 1) := by
    rw [iter_add, h1, Function.iterate_one, hs_hit]
  rw [iter_add, h2, hret_eq]

/-- Simulate any full `TM2.Stmt` execution to its next `goto`/`halt` step. -/
private lemma stmt_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (W : ℕ) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq_mem : q ∈ stmtPool tm) (v : tm.σ)
    (T : ℤ → Cell tm) (L R : ℤ) (S : ∀ k : tm.K, List (SymK tm k))
    (hinv : TapeInv tm T L R S)
    (hW : (R - L).toNat + stmtSize tm q ≤ W) :
    let cfg := TM2.stepAux q v (unliftStk tm S)
    ∃ (t : ℕ) (T' : ℤ → Cell tm) (L' : ℤ) (S' : ∀ k : tm.K, List (SymK tm k)),
      t ≤ stmtSize tm q * (2 * W + 5) ∧
      unliftStk tm S' = cfg.stk ∧
      TapeInv tm T' L' R S' ∧
      (R - L').toNat ≤ (R - L).toNat + stmtSize tm q ∧
      match cfg.l with
      | some l' =>
        (simStep tm inA outA)^[t] (.exec ⟨q, hq_mem⟩ v, T, L) =
          (.exec ⟨tm.m l', mem_stmtPool_main tm l'⟩ cfg.var, T', L')
      | none =>
        (simStep tm inA outA)^[t] (.exec ⟨q, hq_mem⟩ v, T, L) =
          (.haltSeek, T', L' + 1) := by
  induction q generalizing v T L S with
  | push k f q' ih =>
    obtain ⟨t1, T1, ht1, hs1, hinv1⟩ :=
      push_spec tm inA outA ⟨.push k f q', hq_mem⟩ v k f q' rfl T L R S hinv
    have hq'_mem : q' ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by rw [stmtSubList]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) hq_mem
    have hW1 : (R - (L - 1)).toNat + stmtSize tm q' ≤ W := by
      have := hinv.1; simp only [stmtSize] at hW; omega
    let c : SymK tm k := ⟨f v, mem_stmtPool_pushSyms tm hq_mem k (mem_pushSyms_of_push tm k f q' v)⟩
    obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ :=
      ih hq'_mem v T1 (L - 1) (Function.update S k (c :: S k)) hinv1 hW1
    have hcfg : TM2.stepAux (.push k f q') v (unliftStk tm S) =
        TM2.stepAux q' v (unliftStk tm (Function.update S k (c :: S k))) := by
      rw [TM2.stepAux, unlift_cons]
    refine ⟨t1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, ?_, ?_⟩
    · simp only [stmtSize] at hW ⊢
      have : t1 ≤ 2 * W + 5 := by omega
      nlinarith
    · have := hinv.1; simp only [stmtSize]; omega
    · rw [hcfg]
      cases hl : (TM2.stepAux q' v (unliftStk tm (Function.update S k (c :: S k)))).l with
      | some l' => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
      | none => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
  | peek k f q' ih =>
    obtain ⟨t1, T1, ht1, hs1, hinv1⟩ :=
      op_spec tm inA outA ⟨.peek k f q', hq_mem⟩ v k f q' false rfl T L R S hinv
    have hq'_mem : q' ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by rw [stmtSubList]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) hq_mem
    have hW1 : (R - L).toNat + stmtSize tm q' ≤ W := by simp only [stmtSize] at hW; omega
    simp only [Bool.false_eq_true, ↓reduceIte] at hinv1
    obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ :=
      ih hq'_mem (f v ((S k).head?.map Subtype.val)) T1 L S hinv1 hW1
    have hcfg : TM2.stepAux (.peek k f q') v (unliftStk tm S) =
        TM2.stepAux q' (f v ((S k).head?.map Subtype.val)) (unliftStk tm S) := by
      simp only [TM2.stepAux.eq_2, unlift_head]
    refine ⟨t1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
    · simp only [stmtSize] at hW ⊢
      have : t1 ≤ 2 * W + 5 := by omega
      nlinarith
    · rw [hcfg]
      cases hl : (TM2.stepAux q' (f v ((S k).head?.map Subtype.val)) (unliftStk tm S)).l with
      | some l' => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
      | none => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
  | pop k f q' ih =>
    obtain ⟨t1, T1, ht1, hs1, hinv1⟩ :=
      op_spec tm inA outA ⟨.pop k f q', hq_mem⟩ v k f q' true rfl T L R S hinv
    have hq'_mem : q' ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by rw [stmtSubList]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) hq_mem
    have hW1 : (R - L).toNat + stmtSize tm q' ≤ W := by simp only [stmtSize] at hW; omega
    simp only [↓reduceIte] at hinv1
    obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ :=
      ih hq'_mem (f v ((S k).head?.map Subtype.val)) T1 L (Function.update S k (S k).tail) hinv1 hW1
    have hcfg : TM2.stepAux (.pop k f q') v (unliftStk tm S) =
        TM2.stepAux q' (f v ((S k).head?.map Subtype.val)) (unliftStk tm (Function.update S k (S k).tail)) := by
      simp only [TM2.stepAux.eq_3, unlift_head, unlift_tail]
    refine ⟨t1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
    · simp only [stmtSize] at hW ⊢
      have : t1 ≤ 2 * W + 5 := by omega
      nlinarith
    · rw [hcfg]
      cases hl : (TM2.stepAux q' (f v ((S k).head?.map Subtype.val)) (unliftStk tm (Function.update S k (S k).tail))).l with
      | some l' => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
      | none => rw [iter_add, hs1]; rw [hl] at hrun2; exact hrun2
  | load f q' ih =>
    have hq'_mem : q' ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by rw [stmtSubList]; exact List.mem_cons_of_mem _ (self_mem_stmtSubList tm q')) hq_mem
    have hs1 : simStep tm inA outA (.exec ⟨.load f q', hq_mem⟩ v, T, L) =
        (.exec ⟨q', hq'_mem⟩ (f v), T, L) := by
      rw [simStep_keep tm inA outA _ _ T L (T L) _ rfl rfl, add_moveS]
    have hW1 : (R - L).toNat + stmtSize tm q' ≤ W := by simp only [stmtSize] at hW; omega
    obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ := ih hq'_mem (f v) T L S hinv hW1
    refine ⟨1 + t2, T2, L2, S2, ?_, hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
    · simp only [stmtSize]; nlinarith
    · rw [TM2.stepAux]
      cases hl : (TM2.stepAux q' (f v) (unliftStk tm S)).l with
      | some l' => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
      | none => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h1_mem : q₁ ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by simp only [stmtSubList, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl (self_mem_stmtSubList tm q₁))) hq_mem
    have h2_mem : q₂ ∈ stmtPool tm :=
      mem_stmtPool_of_sub tm (by simp only [stmtSubList, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (self_mem_stmtSubList tm q₂))) hq_mem
    cases hb : f v with
    | true =>
      have hs1 : simStep tm inA outA (.exec ⟨.branch f q₁ q₂, hq_mem⟩ v, T, L) =
          (.exec ⟨q₁, h1_mem⟩ v, T, L) := by
        rw [simStep_keep tm inA outA _ (.exec ⟨q₁, h1_mem⟩ v) T L (T L) moveS rfl (by simp only [simDelta, hb, ↓reduceIte]), add_moveS]
      have hW1 : (R - L).toNat + stmtSize tm q₁ ≤ W := by simp only [stmtSize] at hW; omega
      obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ := ih₁ h1_mem v T L S hinv hW1
      have hcfg : TM2.stepAux (.branch f q₁ q₂) v (unliftStk tm S) = TM2.stepAux q₁ v (unliftStk tm S) := by
        simp only [TM2.stepAux.eq_5, hb, Bool.cond_true]
      refine ⟨1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
      · simp only [stmtSize]; have : stmtSize tm q₁ ≤ max (stmtSize tm q₁) (stmtSize tm q₂) := le_max_left _ _; nlinarith
      · rw [hcfg]
        cases hl : (TM2.stepAux q₁ v (unliftStk tm S)).l with
        | some l' => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
        | none => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
    | false =>
      have hs1 : simStep tm inA outA (.exec ⟨.branch f q₁ q₂, hq_mem⟩ v, T, L) =
          (.exec ⟨q₂, h2_mem⟩ v, T, L) := by
        rw [simStep_keep tm inA outA _ (.exec ⟨q₂, h2_mem⟩ v) T L (T L) moveS rfl (by simp only [simDelta, hb, Bool.false_eq_true, ↓reduceIte]), add_moveS]
      have hW1 : (R - L).toNat + stmtSize tm q₂ ≤ W := by simp only [stmtSize] at hW; omega
      obtain ⟨t2, T2, L2, S2, ht2, hunl2, hinv2, hlen2, hrun2⟩ := ih₂ h2_mem v T L S hinv hW1
      have hcfg : TM2.stepAux (.branch f q₁ q₂) v (unliftStk tm S) = TM2.stepAux q₂ v (unliftStk tm S) := by
        simp only [TM2.stepAux.eq_5, hb, Bool.cond_false]
      refine ⟨1 + t2, T2, L2, S2, ?_, by rw [hcfg]; exact hunl2, hinv2, by simp only [stmtSize]; omega, ?_⟩
      · simp only [stmtSize]; have : stmtSize tm q₂ ≤ max (stmtSize tm q₁) (stmtSize tm q₂) := le_max_right _ _; nlinarith
      · rw [hcfg]
        cases hl : (TM2.stepAux q₂ v (unliftStk tm S)).l with
        | some l' => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
        | none => rw [iter_add, Function.iterate_one, hs1]; rw [hl] at hrun2; exact hrun2
  | goto f =>
    refine ⟨1, T, L, S, by simp [stmtSize], rfl, hinv, by simp [stmtSize], ?_⟩
    rw [TM2.stepAux, Function.iterate_one, simStep_keep tm inA outA _ _ T L (T L) _ rfl rfl, add_moveS]
  | halt =>
    refine ⟨1, T, L, S, by simp [stmtSize], rfl, hinv, by simp [stmtSize], ?_⟩
    rw [TM2.stepAux, Function.iterate_one, simStep_keep tm inA outA _ _ T L (T L) _ rfl rfl, add_moveR]

/-- Final `haltSeek` → `haltRet` → `done` extraction of `(S tm.k₁).head?`. -/
private lemma halt_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (T : ℤ → Cell tm) (L R : ℤ) (S : ∀ k : tm.K, List (SymK tm k))
    (hinv : TapeInv tm T L R S) (b : Bool)
    (hout : (S tm.k₁).head?.map Subtype.val = some (outA.invFun b)) :
    ∃ t ≤ 2 * (R - L).toNat + 2,
      (simStep tm inA outA)^[t] (.haltSeek, T, L + 1) = (.done b, T, L) := by
  obtain ⟨hLR, hTL, ⟨trkR, hTR⟩, hmid, htrks⟩ := hinv
  obtain ⟨pk, hpkL, hpkR, hpk⟩ := htrks tm.k₁
  have hcons : ∃ c tl, S tm.k₁ = c :: tl ∧ outA c.val = b := by
    cases hS : S tm.k₁ with
    | nil => simp [hS] at hout
    | cons c tl =>
      simp only [hS, List.head?_cons, Option.map_some, Option.some.injEq] at hout
      exact ⟨c, tl, rfl, by rw [hout]; exact outA.right_inv b⟩
  obtain ⟨c, tl, hS, hcb⟩ := hcons
  have hpk_lt : pk < R := by rw [hS] at hpkR; simp at hpkR; omega
  have hseek := walk_haltSeek tm inA outA T (L + 1) pk (by omega) (fun i hi1 hi2 => by
    obtain ⟨trk, ht⟩ := hmid i (by omega) (by omega)
    refine ⟨trk, ht, ?_⟩
    have htk := hpk i (by omega) (by omega)
    rw [ht] at htk; dsimp only at htk; rw [htk, if_neg (by omega)])
  obtain ⟨trk, ht⟩ := hmid pk hpkL hpk_lt
  have htk := hpk pk hpkL hpk_lt
  rw [ht, if_pos ⟨le_refl pk, by rw [hS]; simp⟩] at htk; dsimp only at htk
  rw [Int.sub_self, Int.toNat_zero, hS, List.getElem?_cons_zero] at htk
  have hs_hit : simStep tm inA outA (.haltSeek, T, pk) = (.haltRet b, T, pk - 1) := by
    rw [simStep_keep tm inA outA _ (.haltRet b) T pk _ moveL ht (by simp only [simDelta, htk, hcb]), add_moveL]
  have hret : ∃ tr ≤ (pk - L).toNat,
      (simStep tm inA outA)^[tr] (.haltRet b, T, pk - 1) = (.done b, T, L) := by
    by_cases hbase : pk - 1 = L
    · refine ⟨1, by omega, ?_⟩
      rw [hbase, Function.iterate_one]
      rw [simStep_keep tm inA outA _ _ T L _ _ hTL rfl, add_moveS]
    · refine ⟨((pk - 1) - L).toNat + 1, by omega, ?_⟩
      exact walk_haltRet tm inA outA b T L hTL (pk - 1) (by omega)
        (fun i hi1 hi2 => hmid i hi1 (by omega))
  obtain ⟨tr, htr_le, hret_eq⟩ := hret
  refine ⟨(pk - (L + 1)).toNat + 1 + tr, by omega, ?_⟩
  rw [iter_add, iter_add, hseek, Function.iterate_one, hs_hit, hret_eq]

/-- Multi-step simulation following `EvalsToInTime tm.step`. -/
private lemma bind_step_none_iter (tm : FinTM2) (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k))
    (k : ℕ) : (flip bind tm.step)^[k + 1] (some ⟨none, v, S⟩) = none := by
  rw [Function.iterate_succ_apply]
  have h1 : flip bind tm.step (some ⟨none, v, S⟩) = none := rfl
  rw [h1]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

private lemma evals_spec (tm : FinTM2) (inA : tm.Γ tm.k₀ ≃ Bool) (outA : tm.Γ tm.k₁ ≃ Bool)
    (b : Bool) (k : ℕ) (W : ℕ)
    (l : tm.Λ) (v : tm.σ) (T : ℤ → Cell tm) (L R : ℤ)
    (S : ∀ k' : tm.K, List (SymK tm k'))
    (hinv : TapeInv tm T L R S)
    (hW : (R - L).toNat + (k + 1) * maxStmtSize tm ≤ W)
    (heval : (flip bind tm.step)^[k] (some ⟨some l, v, unliftStk tm S⟩) =
      some (haltList tm [outA.invFun b])) :
    ∃ (t : ℕ) (T' : ℤ → Cell tm) (L' : ℤ),
      t ≤ (k + 1) * (maxStmtSize tm * (2 * W + 5)) + (2 * W + 2) ∧
      (simStep tm inA outA)^[t] (.exec ⟨tm.m l, mem_stmtPool_main tm l⟩ v, T, L) =
        (.done b, T', L') := by
  induction k generalizing l v T L S with
  | zero =>
    simp only [Function.iterate_zero_apply] at heval
    have hcfg := Option.some.inj heval
    have := congrArg TM2.Cfg.l hcfg
    simp [haltList] at this
  | succ k ih =>
    rw [Function.iterate_succ_apply] at heval
    have hstep1 : flip bind tm.step (some ⟨some l, v, unliftStk tm S⟩) =
        some (TM2.stepAux (tm.m l) v (unliftStk tm S)) := rfl
    rw [hstep1] at heval
    obtain ⟨t1, T1, L1, S1, ht1, hunl1, hinv1, hlen1, hrun1⟩ :=
      stmt_spec tm inA outA W (tm.m l) (mem_stmtPool_main tm l) v T L R S hinv
        (by have h1 := stmtSize_le_max tm l; have h2 : 1 * maxStmtSize tm ≤ (k + 1 + 1) * maxStmtSize tm := Nat.mul_le_mul_right _ (by omega); omega)
    cases hnext : TM2.stepAux (tm.m l) v (unliftStk tm S) with
    | mk lopt v1 stk1 =>
      rw [hnext] at hunl1 hrun1 heval
      cases lopt with
      | none =>
        have hk0 : k = 0 := by
          cases k with
          | zero => rfl
          | succ k' =>
            change (flip bind tm.step)^[k' + 1] (some (⟨none, v1, stk1⟩ : tm.Cfg)) = _ at heval
            rw [bind_step_none_iter] at heval
            exact absurd heval (by simp)
        subst hk0
        change some (⟨none, v1, stk1⟩ : tm.Cfg) = some (haltList tm [outA.invFun b]) at heval
        have heval := Option.some.inj heval
        have hout_eq : (S1 tm.k₁).head?.map Subtype.val = some (outA.invFun b) := by
          have hstk : unliftStk tm S1 tm.k₁ = [outA.invFun b] := by
            rw [hunl1, heval]; simp [haltList]
          rw [← unlift_head, hstk]; rfl
        have hW1 : (R - L1).toNat ≤ W := by
          have := stmtSize_le_max tm l; nlinarith
        obtain ⟨th, hth, hhalt_eq⟩ := halt_spec tm inA outA T1 L1 R S1 hinv1 b hout_eq
        refine ⟨t1 + th, T1, L1, ?_, by rw [iter_add, hrun1, hhalt_eq]⟩
        have hsle : stmtSize tm (tm.m l) ≤ maxStmtSize tm := stmtSize_le_max tm l
        nlinarith
      | some l' =>
        have hW1 : (R - L1).toNat + (k + 1) * maxStmtSize tm ≤ W := by
          have := stmtSize_le_max tm l; nlinarith
        have heval' : (flip bind tm.step)^[k] (some ⟨some l', v1, unliftStk tm S1⟩) =
            some (haltList tm [outA.invFun b]) := by
          rw [hunl1]; exact heval
        obtain ⟨t2, T2, L2, ht2, hrun2⟩ := ih l' v1 T1 L1 S1 hinv1 hW1 heval'
        refine ⟨t1 + t2, T2, L2, ?_, by rw [iter_add, hrun1, hrun2]⟩
        have hsle : stmtSize tm (tm.m l) ≤ maxStmtSize tm := stmtSize_le_max tm l
        nlinarith

/-- Encode `Cell tm` into `Fin (a + 3)` preserving raw symbols `0, 1, 2`. -/
private noncomputable def cellEquiv (tm : FinTM2) [Fintype (TrackCell tm)] :
    Cell tm ≃ Fin (Fintype.card (TrackCell tm) + 3) :=
  let eT : TrackCell tm ≃ Fin (Fintype.card (TrackCell tm)) := Fintype.equivFin (TrackCell tm)
  { toFun := fun
      | .inl i => ⟨i.val, by omega⟩
      | .inr c => ⟨(eT c).val + 3, by omega⟩
    invFun := fun k =>
      if h : k.val < 3 then .inl ⟨k.val, h⟩
      else .inr (eT.symm ⟨k.val - 3, by omega⟩)
    left_inv := fun
      | .inl i => by dsimp only; simp [i.isLt]
      | .inr c => by dsimp only; rw [dif_neg (by omega)]; simp
    right_inv := fun k => by
      dsimp only
      split_ifs with h
      · exact Fin.ext rfl
      · ext; dsimp only; simp only [Equiv.apply_symm_apply]; omega }

end OMA.R_opg_p_vs_np_R11_H1

theorem OMA.solution : OMA.R_opg_p_vs_np_R11.H1 := by
  classical
  rintro L ⟨c⟩
  let tm := c.tm
  have := tm.kDecidableEq
  have := tm.kFin
  have := tm.ΛFin
  have := tm.σFin
  have := tm.Γk₀Fin
  have : Fintype (OMA.R_opg_p_vs_np_R11_H1.TrackCell tm) := by classical exact Fintype.ofFinite _
  have : Fintype (OMA.R_opg_p_vs_np_R11_H1.SimSt tm) := OMA.R_opg_p_vs_np_R11_H1.simStFintype tm
  let a : ℕ := Fintype.card (OMA.R_opg_p_vs_np_R11_H1.TrackCell tm)
  let s : ℕ := Fintype.card (OMA.R_opg_p_vs_np_R11_H1.SimSt tm)
  let eCell : OMA.R_opg_p_vs_np_R11_H1.Cell tm ≃ Fin (a + 3) :=
    OMA.R_opg_p_vs_np_R11_H1.cellEquiv tm
  let eSt0 : OMA.R_opg_p_vs_np_R11_H1.SimSt tm ≃ Fin s := Fintype.equivFin _
  let decSt (k : Fin (s + 1)) : OMA.R_opg_p_vs_np_R11_H1.SimSt tm :=
    if h : k.val = 0 then .initR else eSt0.symm ⟨k.val - 1, by omega⟩
  let encSt (st : OMA.R_opg_p_vs_np_R11_H1.SimSt tm) : Fin (s + 1) :=
    ⟨(eSt0 st).val + 1, by omega⟩
  have hdec_zero : decSt 0 = .initR := by simp [decSt]
  have hdec_enc (st : OMA.R_opg_p_vs_np_R11_H1.SimSt tm) : decSt (encSt st) = st := by
    simp [decSt, encSt]
  let δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3 :=
    fun q b =>
      let r := OMA.R_opg_p_vs_np_R11_H1.simDelta tm c.inputAlphabet c.outputAlphabet
        (decSt q) (eCell.symm b)
      (encSt r.1, eCell r.2.1, r.2.2)
  let acc : Fin (s + 1) → Bool := fun q => OMA.R_opg_p_vs_np_R11_H1.simAcc tm (decSt q)
  let M : ℕ := OMA.R_opg_p_vs_np_R11_H1.maxStmtSize tm
  let Wp : Polynomial ℕ := Polynomial.X + 1 + (c.time + 1) * Polynomial.C M
  let p : Polynomial ℕ :=
    (2 * Polynomial.X + 2) + ((c.time + 1) * (Polynomial.C M * (2 * Wp + 5)) + (2 * Wp + 2))
  refine ⟨s, a, δ, acc, p, ?_⟩
  dsimp only
  intro x
  have hstep_sim (q : Fin (s + 1)) (T : ℤ → OMA.R_opg_p_vs_np_R11_H1.Cell tm) (pos : ℤ) :
      OMA.R_opg_p_vs_np_R11_H1.stepOf s a δ (q, fun i => eCell (T i), pos) =
        let r := OMA.R_opg_p_vs_np_R11_H1.simStep tm c.inputAlphabet c.outputAlphabet
          (decSt q, T, pos)
        (encSt r.1, fun i => eCell (r.2.1 i), r.2.2) := by
    simp only [OMA.R_opg_p_vs_np_R11_H1.stepOf, OMA.R_opg_p_vs_np_R11_H1.simStep, δ,
      Equiv.symm_apply_apply]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    by_cases h : i = pos
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hiter_sim (t : ℕ) (q : Fin (s + 1)) (T : ℤ → OMA.R_opg_p_vs_np_R11_H1.Cell tm) (pos : ℤ) :
      (OMA.R_opg_p_vs_np_R11_H1.stepOf s a δ)^[t] (q, fun i => eCell (T i), pos) =
        if t = 0 then (q, fun i => eCell (T i), pos)
        else
          let r := (OMA.R_opg_p_vs_np_R11_H1.simStep tm c.inputAlphabet c.outputAlphabet)^[t]
            (decSt q, T, pos)
          (encSt r.1, fun i => eCell (r.2.1 i), r.2.2) := by
    cases t with
    | zero => simp
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      induction t generalizing q T pos with
      | zero => simpa using hstep_sim q T pos
      | succ t ih =>
        rw [Function.iterate_succ_apply, hstep_sim, ih, hdec_enc, ← Function.iterate_succ_apply]
  have hinit_eq : OMA.R_opg_p_vs_np_R11_H1.initTape a x =
      fun i => eCell (OMA.R_opg_p_vs_np_R11_H1.rawInit tm x i) := by
    funext i
    cases i with
    | negSucc _ =>
      change 0 = eCell (.inl 0)
      ext; simp [eCell, OMA.R_opg_p_vs_np_R11_H1.cellEquiv]
    | ofNat k =>
      cases hx : x[k]? with
      | none =>
        simp only [OMA.R_opg_p_vs_np_R11_H1.initTape, OMA.R_opg_p_vs_np_R11_H1.rawInit, hx]
        ext; simp [eCell, OMA.R_opg_p_vs_np_R11_H1.cellEquiv]
      | some b =>
        cases b <;>
        · simp only [OMA.R_opg_p_vs_np_R11_H1.initTape, OMA.R_opg_p_vs_np_R11_H1.rawInit, hx]
          ext; simp [eCell, OMA.R_opg_p_vs_np_R11_H1.cellEquiv]
  let n := x.length
  obtain ⟨T0, hinit_run, hinv0⟩ :=
    OMA.R_opg_p_vs_np_R11_H1.init_spec tm c.inputAlphabet c.outputAlphabet x
  let S0 : ∀ k : tm.K, List (OMA.R_opg_p_vs_np_R11_H1.SymK tm k) := fun k =>
    if h : k = tm.k₀ then
      h ▸ x.map (fun b => ⟨c.inputAlphabet.invFun b, OMA.R_opg_p_vs_np_R11_H1.mem_allSyms_of_init tm _⟩)
    else []
  have hunl0 : OMA.R_opg_p_vs_np_R11_H1.unliftStk tm S0 =
      (Turing.initList tm (List.map c.inputAlphabet.invFun (id x))).stk := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk
      simp [OMA.R_opg_p_vs_np_R11_H1.unliftStk, S0, Turing.initList, List.map_map, Function.comp_def]
    · simp [OMA.R_opg_p_vs_np_R11_H1.unliftStk, S0, Turing.initList, hk]
  have hout := c.outputsFun x
  have hev_eq : (flip bind tm.step)^[hout.steps] (some ⟨some tm.main, tm.initialState,
      OMA.R_opg_p_vs_np_R11_H1.unliftStk tm S0⟩) =
      some (Turing.haltList tm [c.outputAlphabet.invFun (L x)]) := by
    rw [hunl0]
    simpa [Turing.initList, Computability.encodeBool, Equiv.invFun_as_coe] using hout.evals_in_steps
  let W : ℕ := Wp.eval n
  have hW_eq : W = n + 1 + (c.time.eval n + 1) * M := by
    simp [W, Wp, n, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  have hW_le : ((n : ℤ) - (-1)).toNat + (hout.steps + 1) * M ≤ W := by
    have hst : hout.steps ≤ c.time.eval n := hout.steps_le_m
    have hsub : ((n : ℤ) - (-1)).toNat = n + 1 := by omega
    rw [hW_eq, hsub]; nlinarith
  have hinv0' : OMA.R_opg_p_vs_np_R11_H1.TapeInv tm T0 (-1) n S0 := by
    convert hinv0 using 1
    funext k; by_cases hk : k = tm.k₀ <;> simp [S0, hk]
  obtain ⟨tRun, Tfin, Lfin, htRun, hRun⟩ :=
    OMA.R_opg_p_vs_np_R11_H1.evals_spec tm c.inputAlphabet c.outputAlphabet (L x)
      hout.steps W tm.main tm.initialState T0 (-1) n S0 hinv0' hW_le hev_eq
  have hp_eq : p.eval n = (2 * n + 2) + ((c.time.eval n + 1) * (M * (2 * W + 5)) + (2 * W + 2)) := by
    simp [p, W, n, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  have htotal_ge : (2 * n + 2) + tRun ≤ p.eval n := by
    have hst : hout.steps ≤ c.time.eval n := hout.steps_le_m
    change tRun ≤ (hout.steps + 1) * (M * (2 * W + 5)) + (2 * W + 2) at htRun
    have hmul : (hout.steps + 1) * (M * (2 * W + 5)) ≤ (c.time.eval n + 1) * (M * (2 * W + 5)) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hst 1)
    omega
  have hdone_at : (OMA.R_opg_p_vs_np_R11_H1.simStep tm c.inputAlphabet c.outputAlphabet)^[p.eval n]
      (.initR, OMA.R_opg_p_vs_np_R11_H1.rawInit tm x, 0) = (.done (L x), Tfin, Lfin) := by
    rw [show p.eval n = ((2 * n + 2) + tRun) + (p.eval n - ((2 * n + 2) + tRun)) by omega,
        OMA.R_opg_p_vs_np_R11_H1.iter_add,
        OMA.R_opg_p_vs_np_R11_H1.iter_add,
        hinit_run, hRun,
        OMA.R_opg_p_vs_np_R11_H1.done_iter]
  have hp_pos : p.eval n ≠ 0 := by omega
  change acc ((OMA.R_opg_p_vs_np_R11_H1.stepOf s a δ)^[p.eval n]
    (0, OMA.R_opg_p_vs_np_R11_H1.initTape a x, 0)).1 = L x
  rw [hinit_eq, hiter_sim, if_neg hp_pos, hdec_zero, hdone_at]
  dsimp only [acc]
  rw [hdec_enc]
  rfl
