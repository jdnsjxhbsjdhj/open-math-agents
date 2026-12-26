import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1
import Mathlib.Tactic

/-!
# Reduction of `Constant14.c14_le_7910.R1.H2.R2.H2.R1.H1` to a loader and an interpreter

The parent asks for a 7910-state two-symbol machine for each small combinator program `D`. This file
separates the two parts of that machine. The tape code uses cells of 5 bits:
`A = 01001` (application), `S = 00010`, `K = 00011`, `u = 00001` (one unit of a reference),
`R = 01000` (end of a reference), `; = 01110` (end of a definition), `: = 11110` (cursor).
A reference `i` is `u` repeated `min i D.length` times, and then `R`. The initial tape is
`R : D₀ ; D₁ ; … ;`, where the first `R` is the start term (reference `0`).

* `H1` (loader): a token is a pair `(r, j)`. It writes `r ≤ 3` application cells and then an empty
  text, `;`, `S`, `K`, or the reference `j - 4`. For each list of at most 6000 tokens there is a
  6950-state machine that starts on the blank tape, writes the text of the tokens, returns to the
  first bit and halts.
* `H2` (interpreter): one 960-state machine, the same for all programs, executes the program that is
  on its initial tape.

`main` converts a program with at most 200 definitions and at most 4400 leaves to at most 6000 tokens,
and connects the two machines (6950 + 960 = 7910).

Design for `H1` (6823 states are sufficient): the tape is `1^i 0 1 0…0 text`. State `d k` moves right
over the counter `1^i`. At the first `0` it is in state `d i`, writes one bit of `r`, and
goes to one of two chains that write `j + 1` in unary. Common states then append the cells to
the text and add one to the left end of the counter.

Design for `H2` (843 states are sufficient): for `K` and `S` the machine marks the front cell, finds the
end of each argument with a unary tally at the left of the front cell, and copies cells one at a
time to the left. For a reference it moves the cursor `:` over the separators, once for each `u`.

Credit: @bigdegenenergy
-/

namespace OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1

open Turing BusyBeaver

private lemma rep_add (A : List (Fin 2)) (m n : ℕ) :
    (List.replicate (m + n) A).flatten =
      (List.replicate m A).flatten ++ (List.replicate n A).flatten := by
  rw [List.replicate_add, List.flatten_append]

private lemma leaf_tokens (A X : List (Fin 2)) (e : Fin 4 × Fin 205 → List (Fin 2)) (j : Fin 205)
    (h0 : ∀ r : Fin 4, e (r, 0) = (List.replicate r.val A).flatten)
    (hX : ∀ r : Fin 4, e (r, j) = (List.replicate r.val A).flatten ++ X) :
    ∀ r : ℕ, ∃ l : List (Fin 4 × Fin 205), 3 * l.length ≤ 3 + r ∧
      l.flatMap e = (List.replicate r A).flatten ++ X := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hr : r < 4
    · refine ⟨[(⟨r, hr⟩, j)], by simp, ?_⟩
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hX]
    · obtain ⟨l, hl, hle⟩ := ih (r - 3) (by omega)
      refine ⟨(3, 0) :: l, by simp only [List.length_cons]; omega, ?_⟩
      rw [List.flatMap_cons, hle, h0, ← List.append_assoc, ← rep_add]
      have : (3 : Fin 4).val + (r - 3) = r := by
        change 3 + (r - 3) = r
        omega
      rw [this]

private lemma term_tokens (A S K U R : List (Fin 2)) (e : Fin 4 × Fin 205 → List (Fin 2))
    (enc : FreeMagma ℕ → List (Fin 2)) (d : ℕ) (hd : d ≤ 200)
    (h0 : ∀ r : Fin 4, e (r, 0) = (List.replicate r.val A).flatten)
    (h2 : ∀ r : Fin 4, e (r, 2) = (List.replicate r.val A).flatten ++ S)
    (h3 : ∀ r : Fin 4, e (r, 3) = (List.replicate r.val A).flatten ++ K)
    (h4 : ∀ (r : Fin 4) (i : ℕ) (hi : i + 4 < 205), e (r, ⟨i + 4, hi⟩) =
      (List.replicate r.val A).flatten ++ ((List.replicate i U).flatten ++ R))
    (hS : enc (.of 0) = S) (hK : enc (.of 1) = K)
    (hR : ∀ i, enc (.of (i + 2)) = (List.replicate (min i d) U).flatten ++ R)
    (hM : ∀ f a, enc (.mul f a) = A ++ enc f ++ enc a) :
    ∀ (t : FreeMagma ℕ) (r : ℕ), ∃ l : List (Fin 4 × Fin 205),
      3 * l.length + 1 ≤ 4 * t.length + r ∧
      l.flatMap e = (List.replicate r A).flatten ++ enc t := by
  intro t
  induction t using FreeMagma.rec with
  | of n =>
    intro r
    have hlen : (FreeMagma.of n).length = 1 := rfl
    rw [hlen]
    rcases n with _ | _ | i
    · obtain ⟨l, hl, hle⟩ := leaf_tokens A S e 2 h0 h2 r
      exact ⟨l, by omega, by rw [hle]; exact congrArg _ hS.symm⟩
    · obtain ⟨l, hl, hle⟩ := leaf_tokens A K e 3 h0 h3 r
      exact ⟨l, by omega, by rw [hle]; exact congrArg _ hK.symm⟩
    · obtain ⟨l, hl, hle⟩ := leaf_tokens A ((List.replicate (min i d) U).flatten ++ R) e
        ⟨min i d + 4, by omega⟩ h0 (fun r => h4 r _ _) r
      exact ⟨l, by omega, by rw [hle, hR]⟩
  | mul f a ihf iha =>
    intro r
    obtain ⟨l₁, h₁, e₁⟩ := ihf (r + 1)
    obtain ⟨l₂, h₂, e₂⟩ := iha 0
    have hlen : (FreeMagma.mul f a).length = f.length + a.length := rfl
    refine ⟨l₁ ++ l₂, by rw [hlen, List.length_append]; omega, ?_⟩
    rw [List.flatMap_append, e₁, e₂, hM, rep_add]
    simp

private lemma program_tokens (A Z : List (Fin 2)) (e : Fin 4 × Fin 205 → List (Fin 2))
    (enc : FreeMagma ℕ → List (Fin 2)) (h1 : e (0, 1) = Z)
    (ht : ∀ (t : FreeMagma ℕ) (r : ℕ), ∃ l : List (Fin 4 × Fin 205),
      3 * l.length + 1 ≤ 4 * t.length + r ∧
      l.flatMap e = (List.replicate r A).flatten ++ enc t) :
    ∀ D : List (FreeMagma ℕ), ∃ l : List (Fin 4 × Fin 205),
      3 * l.length ≤ 4 * (D.map FreeMagma.length).sum + 2 * D.length ∧
      l.flatMap e = D.flatMap (fun t => enc t ++ Z) := by
  intro D
  induction D with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons t D ih =>
    obtain ⟨l, hl, hle⟩ := ih
    obtain ⟨l', hl', hle'⟩ := ht t 0
    refine ⟨l' ++ (0, 1) :: l, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      omega
    · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, hle, hle', h1]
      simp

/-- Connection of two machines: the halting state of `L` becomes the start state of `I`. -/
private lemma connect (L : BusyBeaver.Machine (Fin 2) (Fin 6950))
    (I : BusyBeaver.Machine (Fin 2) (Fin 960)) (w w' : List (Fin 2)) (hw : w' = w)
    (hL : L.Reaches (Machine.init []) ⟨none, Tape.mk₁ w'⟩) :
    ∃ A : BusyBeaver.Machine (Fin 2) (Fin 7910),
      ((∃ n, I.HaltsAfter (Machine.init w) n) → A.IsHalting) ∧
      ∀ n, A.HaltsAfter (Machine.init []) n → I.HaltsAfter (Machine.init w) n := by
  rw [hw] at hL
  let iL : Option (Fin 6950) → Option (Fin 7910) := fun q =>
    some (q.elim ⟨6950, by omega⟩ fun y => ⟨y.val, by omega⟩)
  let iI : Option (Fin 960) → Option (Fin 7910) := fun q =>
    q.map fun y => ⟨6950 + y.val, by omega⟩
  let A : BusyBeaver.Machine (Fin 2) (Fin 7910) := fun s b =>
    if h : s.val < 6950 then (L ⟨s.val, h⟩ b).map fun x => (iL x.1, x.2)
    else (I ⟨s.val - 6950, by omega⟩ b).map fun x => (iI x.1, x.2)
  let cL : Cfg (Fin 2) (Fin 6950) → Cfg (Fin 2) (Fin 7910) := fun c => ⟨iL c.q, c.tape⟩
  let cI : Cfg (Fin 2) (Fin 960) → Cfg (Fin 2) (Fin 7910) := fun c => ⟨iI c.q, c.tape⟩
  have sL : ∀ c c', L.step c = some c' → A.step (cL c) = some (cL c') := by
    rintro ⟨_ | q, T⟩ c' h
    · simp [Machine.step] at h
    · have hA : A ⟨q.val, by omega⟩ T.head = (L q T.head).map fun x => (iL x.1, x.2) := by
        change (if h : q.val < 6950 then _ else _) = _
        rw [dif_pos q.isLt]
      change (A ⟨q.val, by omega⟩ T.head).map _ = _
      rw [hA]
      change (L q T.head).map _ = _ at h
      rcases hq : L q T.head with _ | ⟨q', a⟩
      · rw [hq] at h; simp at h
      · rw [hq] at h
        simp only [Option.map_some, Option.some.injEq] at h ⊢
        subst h
        rfl
  have sI : ∀ c, A.step (cI c) = (I.step c).map cI := by
    rintro ⟨_ | q, T⟩
    · rfl
    · have hA : A ⟨6950 + q.val, by omega⟩ T.head = (I q T.head).map fun x => (iI x.1, x.2) := by
        change (if h : 6950 + q.val < 6950 then _ else _) = _
        rw [dif_neg (by omega)]
        have : (⟨6950 + q.val - 6950, by omega⟩ : Fin 960) = q := Fin.ext (by simp)
        rw [this]
      change (A ⟨6950 + q.val, by omega⟩ T.head).map _ = Option.map cI ((I q T.head).map _)
      rw [hA]
      rcases I q T.head with _ | ⟨q', a⟩ <;> rfl
  have mL : ∃ t, A.multiStep (Machine.init []) t = some (cI (Machine.init w)) := by
    have h0 : ∀ c, Relation.ReflTransGen (fun a b => b ∈ L.step a) (Machine.init []) c →
        ∃ t, A.multiStep (Machine.init []) t = some (cL c) := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, rfl⟩
      | tail _ hbc ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨t + 1, by rw [Machine.multiStep_succ, ht]; exact sL _ _ hbc⟩
    obtain ⟨t, ht⟩ := h0 _ hL
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := mL
  have mI : ∀ n, A.multiStep (cI (Machine.init w)) n =
      (I.multiStep (Machine.init w) n).map cI := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
      rcases I.multiStep (Machine.init w) n with _ | c
      · rfl
      · exact sI c
  have mA : ∀ n, A.multiStep (Machine.init []) (n + t) =
      (I.multiStep (Machine.init w) n).map cI := by
    intro n
    rw [← mI n]
    change (Option.bind · A.step)^[n + t] _ = (Option.bind · A.step)^[n] _
    rw [Function.iterate_add_apply]
    exact congrArg _ ht
  refine ⟨A, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    refine (Machine.isHalting_iff_exists_haltsAt A).mpr ⟨n + t, ?_⟩
    change A.multiStep _ (n + t + 1) = none
    rw [show n + t + 1 = (n + 1) + t by omega, mA]
    have hn' : I.multiStep (Machine.init w) (n + 1) = none := hn
    rw [hn']
    rfl
  · intro n hn
    have h1 : A.multiStep (Machine.init []) (n + 1 + t) = none :=
      Machine.multiStep_eq_none_mono hn (Nat.le_add_right _ _)
    rw [mA] at h1
    exact Option.map_eq_none_iff.mp h1

private lemma ref_token (r : Fin 4) (i : ℕ) (hi : i + 4 < 205) :
    (fun p : Fin 4 × Fin 205 => (List.replicate p.1.val [0, 1, 0, 0, 1]).flatten ++
          match p.2.val with
          | 0 => []
          | 1 => [0, 1, 1, 1, 0]
          | 2 => [0, 0, 0, 1, 0]
          | 3 => [0, 0, 0, 1, 1]
          | i + 4 => (List.replicate i ([0, 0, 0, 0, 1] : List (Fin 2))).flatten ++
              [0, 1, 0, 0, 0]) (r, ⟨i + 4, hi⟩) =
      (List.replicate r.val [0, 1, 0, 0, 1]).flatten ++
        ((List.replicate i [0, 0, 0, 0, 1]).flatten ++ [0, 1, 0, 0, 0]) := by
  first
    | rfl
    | (dsimp only; done)
    | (simp only [List.append_cancel_left_eq]; done)
    | (simp; done)
    | (dsimp only
       congr 1
       split
       · omega
       · omega
       · omega
       · omega
       · rename_i j hj
         obtain rfl : i = j := by omega
         rfl)

/-- **Loader.** For each list of at most 6000 tokens there is a 6950-state machine that starts on the
blank tape, writes the text of the tokens, and halts on the first bit of the text. -/
def H1 : Prop :=
  ∀ l : List (Fin 4 × Fin 205), l.length ≤ 6000 →
    ∃ L : BusyBeaver.Machine (Fin 2) (Fin 6950),
      L.Reaches (Machine.init []) ⟨none, Tape.mk₁ ([0, 1, 0, 0, 0] ++ [1, 1, 1, 1, 0] ++
        l.flatMap fun p => (List.replicate p.1.val [0, 1, 0, 0, 1]).flatten ++
          match p.2.val with
          | 0 => []
          | 1 => [0, 1, 1, 1, 0]
          | 2 => [0, 0, 0, 1, 0]
          | 3 => [0, 0, 0, 1, 1]
          | i + 4 => (List.replicate i ([0, 0, 0, 0, 1] : List (Fin 2))).flatten ++ [0, 1, 0, 0, 0])⟩

/-- **Interpreter.** One 960-state machine executes each program with at most 200 definitions that is
written on its initial tape. It halts if the program stops, and the program needs no more steps than
the machine. -/
def H2 : Prop :=
  let step : List (FreeMagma ℕ) → List (FreeMagma ℕ) → Option (List (FreeMagma ℕ)) :=
    fun D c => match c with
      | .mul f a :: r => some (f :: a :: r)
      | .of 0 :: x :: y :: z :: r => some (x :: z :: .mul y z :: r)
      | .of 1 :: x :: _ :: r => some (x :: r)
      | .of (i + 2) :: r => (D[i]?).map (· :: r)
      | _ => none
  let enc : ℕ → FreeMagma ℕ → List (Fin 2) := fun d t =>
    FreeMagma.rec (motive := fun _ => List (Fin 2))
      (fun n => match n with
        | 0 => [0, 0, 0, 1, 0]
        | 1 => [0, 0, 0, 1, 1]
        | i + 2 => (List.replicate (min i d) [0, 0, 0, 0, 1]).flatten ++ [0, 1, 0, 0, 0])
      (fun _ _ (x y : List (Fin 2)) => ([0, 1, 0, 0, 1] : List (Fin 2)) ++ x ++ y) t
  ∃ I : BusyBeaver.Machine (Fin 2) (Fin 960), ∀ D : List (FreeMagma ℕ), D.length ≤ 200 →
    let w : List (Fin 2) := [0, 1, 0, 0, 0] ++ [1, 1, 1, 1, 0] ++
      D.flatMap fun t => enc D.length t ++ ([0, 1, 1, 1, 0] : List (Fin 2))
    ((∃ n, (Option.bind · (step D))^[n + 1] (some [.of 2]) = none) →
      ∃ n, I.HaltsAfter (Machine.init w) n) ∧
    ∀ n, I.HaltsAfter (Machine.init w) n →
      (Option.bind · (step D))^[n + 1] (some [.of 2]) = none

theorem main : H1 → H2 → OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1.H1 := by
  rintro h1 ⟨I, hI⟩ D hlen hsum
  obtain ⟨hI1, hI2⟩ := hI D hlen
  obtain ⟨l, hl, hle⟩ := program_tokens [0, 1, 0, 0, 1] [0, 1, 1, 1, 0]
    (fun p => (List.replicate p.1.val [0, 1, 0, 0, 1]).flatten ++
          match p.2.val with
          | 0 => []
          | 1 => [0, 1, 1, 1, 0]
          | 2 => [0, 0, 0, 1, 0]
          | 3 => [0, 0, 0, 1, 1]
          | i + 4 => (List.replicate i ([0, 0, 0, 0, 1] : List (Fin 2))).flatten ++ [0, 1, 0, 0, 0])
    (fun t => FreeMagma.rec (motive := fun _ => List (Fin 2))
      (fun n => match n with
        | 0 => [0, 0, 0, 1, 0]
        | 1 => [0, 0, 0, 1, 1]
        | i + 2 => (List.replicate (min i D.length) [0, 0, 0, 0, 1]).flatten ++ [0, 1, 0, 0, 0])
      (fun _ _ (x y : List (Fin 2)) => ([0, 1, 0, 0, 1] : List (Fin 2)) ++ x ++ y) t)
    rfl
    (term_tokens [0, 1, 0, 0, 1] [0, 0, 0, 1, 0] [0, 0, 0, 1, 1] [0, 0, 0, 0, 1] [0, 1, 0, 0, 0]
      _ _ D.length hlen (fun _ => List.append_nil _) (fun _ => rfl) (fun _ => rfl)
      ref_token rfl rfl (fun _ => rfl) (fun _ _ => rfl)) D
  obtain ⟨L, hL⟩ := h1 l (by omega)
  obtain ⟨A, hA1, hA2⟩ := connect L I _ _
    (congrArg (fun z : List (Fin 2) =>
      ([0, 1, 0, 0, 0] : List (Fin 2)) ++ [1, 1, 1, 1, 0] ++ z) hle) hL
  exact ⟨A, fun h => hA1 (hI1 h), fun n hn => hI2 n (hA2 n hn)⟩

end OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1
