import OMAStatements.S_mo_486627

open OMA.S_mo_486627

namespace OMA.P486627

/-! ### Closure of a Turing ideal -/

section closure
variable {M : Set (ℕ → ℕ)} (hM : Ideal M)
include hM

theorem mem_of_nat {f : ℕ → ℕ}
    (h : Nat.RecursiveIn {g : ℕ →. ℕ | ∃ x ∈ M, g = (x : ℕ →. ℕ)} (fun n => Part.some (f n))) : f ∈ M :=
  hM f (RecursiveIn.iff_nat.2 h)

omit hM in
theorem nat_of_mem {f : ℕ → ℕ} (h : f ∈ M) :
    Nat.RecursiveIn {g : ℕ →. ℕ | ∃ x ∈ M, g = (x : ℕ →. ℕ)} (fun n => Part.some (f n)) :=
  Nat.RecursiveIn.oracle _ ⟨f, h, rfl⟩

theorem mem_prim {f : ℕ → ℕ} (h : Primrec f) : f ∈ M :=
  mem_of_nat hM (Nat.Primrec.recursiveIn (Primrec.nat_iff.1 h))

theorem mem_comp {f g : ℕ → ℕ} (hf : f ∈ M) (hg : g ∈ M) : (fun n => f (g n)) ∈ M := by
  refine mem_of_nat hM (((nat_of_mem hf).comp (nat_of_mem hg)).of_eq fun n => ?_)
  exact Part.bind_some _ _

theorem mem_pair {f g : ℕ → ℕ} (hf : f ∈ M) (hg : g ∈ M) : (fun n => Nat.pair (f n) (g n)) ∈ M := by
  refine mem_of_nat hM (((nat_of_mem hf).pair (nat_of_mem hg)).of_eq fun n => ?_)
  simp [Seq.seq]

theorem mem_rec (a : ℕ) {h : ℕ → ℕ} (hh : h ∈ M) :
    (fun n => Nat.rec (motive := fun _ => ℕ) a (fun y i => h (Nat.pair y i)) n) ∈ M := by
  have h1 : (fun n : ℕ => a) ∈ M := mem_prim hM (Primrec.const a)
  have h2 : (fun n => h (Nat.unpair n).2) ∈ M :=
    mem_comp hM hh (mem_prim hM (Primrec.snd.comp Primrec.unpair))
  have h3 : (fun n => Nat.pair 0 n) ∈ M :=
    mem_pair hM (mem_prim hM (Primrec.const 0)) (mem_prim hM Primrec.id)
  refine mem_of_nat hM ((((nat_of_mem h1).prec (nat_of_mem h2)).comp (nat_of_mem h3)).of_eq fun n => ?_)
  refine (Part.bind_some _ _).trans ?_
  simp only [Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only at ih ⊢
    rw [ih]
    exact Part.bind_some _ _

theorem mem_push (a : ℕ) {f : ℕ → ℕ} (hf : f ∈ M) : push a f ∈ M := by
  have h2 : (fun n => f (Nat.unpair n).1) ∈ M :=
    mem_comp hM hf (mem_prim hM (Primrec.fst.comp Primrec.unpair))
  have h := mem_rec hM a h2
  have e : (fun n => Nat.rec (motive := fun _ => ℕ) a (fun y i => f (Nat.unpair (Nat.pair y i)).1) n) = push a f := by
    funext n
    cases n with
    | zero => rfl
    | succ n => simp [push]
  rw [← e]; exact h

end closure

/-! ### Plays -/

abbrev enc (l : List ℕ) : ℕ := Encodable.encode l
abbrev dec (m : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) m

theorem dec_enc (l : List ℕ) : dec (enc l) = l := Denumerable.ofNat_encode l

theorem seg_succ (x : ℕ → ℕ) (n : ℕ) : seg x (n + 1) = seg x n ++ [x n] := by
  simp [seg, List.range_succ]

theorem seg_push (a : ℕ) (x : ℕ → ℕ) (n : ℕ) : seg (push a x) (n + 1) = a :: seg x n := by
  unfold seg
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem seg_length (x : ℕ → ℕ) (n : ℕ) : (seg x n).length = n := by simp [seg]

theorem exists_play {M : Set (ℕ → ℕ)} (hM : Ideal M) {g : ℕ → ℕ} (hg : g ∈ M) :
    ∃ y ∈ M, ∀ n, y n = g (enc (seg y n)) := by
  let H : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) (enc [])
    (fun y i => (fun q => enc (dec (Nat.unpair q).2 ++ [g (Nat.unpair q).2])) (Nat.pair y i)) n
  have hT : (fun q => enc (dec (Nat.unpair q).2 ++ [g (Nat.unpair q).2])) ∈ M := by
    have h1 : (fun q => enc (dec (Nat.unpair q).1 ++ [(Nat.unpair q).2])) ∈ M := by
      apply mem_prim hM
      refine Primrec.encode.comp (Primrec.list_concat.comp ?_ ?_)
      · exact (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair)
      · exact Primrec.snd.comp Primrec.unpair
    have h2 : (fun q => (Nat.unpair q).2) ∈ M := mem_prim hM (Primrec.snd.comp Primrec.unpair)
    have h3 := mem_comp hM h1 (mem_pair hM h2 (mem_comp hM hg h2))
    simpa using h3
  have hH : H ∈ M := mem_rec hM _ hT
  have hs : ∀ n, H (n + 1) = enc (dec (H n) ++ [g (H n)]) := by
    intro n
    show (fun q => enc (dec (Nat.unpair q).2 ++ [g (Nat.unpair q).2])) (Nat.pair n (H n)) = _
    simp
  have key : ∀ n, H n = enc (seg (fun n => g (H n)) n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hs, seg_succ]
      conv_lhs => rw [show dec (H n) = seg (fun n => g (H n)) n by rw [ih, dec_enc]]
  exact ⟨fun n => g (H n), mem_comp hM hg hH, fun n => congrArg g (key n)⟩

/-! ### The game in which Two first says who wins -/

/-- One names `p`, Two says who wins `A p`, and then they play it, Two on the side it has named. -/
def claim (A : ℕ → (ℕ → ℕ) → Prop) (x : ℕ → ℕ) : Prop :=
  (x 1 = 0 ∧ ¬ A (x 0) (fun i => x (i + 3))) ∨ (x 1 ≠ 0 ∧ A (x 0) (fun i => x (i + 2)))

theorem push_two (a b : ℕ) (y : ℕ → ℕ) : (fun i => push a (push b y) (i + 2)) = y := rfl
theorem push_three (a b c : ℕ) (y : ℕ → ℕ) : (fun i => push a (push b (push c y)) (i + 3)) = y := rfl

theorem not_one {M : Set (ℕ → ℕ)} (hM : Ideal M) (A : ℕ → (ℕ → ℕ) → Prop) : ¬ WinsI M (claim A) := by
  rintro ⟨s, hs, h⟩
  set p := s (enc []) with hp
  set c := s (enc [p, 0]) with hc
  have hq : (fun m => enc (if (dec m).length % 2 = 0 then p :: 1 :: dec m else p :: 0 :: c :: dec m)) ∈ M := by
    apply mem_prim hM
    have hd : Primrec dec := Primrec.ofNat (List ℕ)
    refine Primrec.encode.comp (Primrec.ite ?_ ?_ ?_)
    · exact Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.list_length.comp hd) (Primrec.const 2)) (Primrec.const 0)
    · exact Primrec.list_cons.comp (Primrec.const p) (Primrec.list_cons.comp (Primrec.const 1) hd)
    · exact Primrec.list_cons.comp (Primrec.const p) (Primrec.list_cons.comp (Primrec.const 0)
        (Primrec.list_cons.comp (Primrec.const c) hd))
  obtain ⟨y, hy, hyn⟩ := exists_play hM (mem_comp hM hs hq)
  simp only [dec_enc, seg_length] at hyn
  have h1 := h (push p (push 1 y)) (mem_push hM _ (mem_push hM _ hy)) (by
    rintro n hn
    rcases n with _ | _ | n
    · rfl
    · exact absurd hn (by decide)
    · rw [seg_push, seg_push]
      show y n = _
      rw [hyn n, if_pos (by rw [Nat.even_iff] at hn; omega)])
  have h0 := h (push p (push 0 (push c y))) (mem_push hM _ (mem_push hM _ (mem_push hM _ hy))) (by
    rintro n hn
    rcases n with _ | _ | _ | n
    · rfl
    · exact absurd hn (by decide)
    · rfl
    · rw [seg_push, seg_push, seg_push]
      show y n = _
      rw [hyn n, if_neg (by rw [Nat.even_iff] at hn; omega)])
  rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact absurd h1 one_ne_zero
  rcases h0 with ⟨_, h0⟩ | ⟨h0, _⟩
  · exact h0 h1
  · exact h0 rfl

theorem two_wins {M : Set (ℕ → ℕ)} (hM : Ideal M) (A : ℕ → (ℕ → ℕ) → Prop) (h : WinsII M (claim A)) :
    ∃ w ∈ M, ∀ p, (w p = 1 ∧ WinsI M (A p)) ∨ (w p = 0 ∧ WinsII M (A p)) := by
  obtain ⟨t, ht, h⟩ := h
  have hd : Primrec dec := Primrec.ofNat (List ℕ)
  refine ⟨fun p => (fun m => if m = 0 then 1 else 0) (t (enc [p])), ?_, ?_⟩
  · refine mem_comp hM (mem_prim hM (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0))) (mem_comp hM ht (mem_prim hM ?_))
    exact Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))
  intro p
  by_cases hb : t (enc [p]) = 0
  · left
    refine ⟨if_pos hb, fun m => t (enc (p :: 0 :: 0 :: dec m)), mem_comp hM ht (mem_prim hM ?_), ?_⟩
    · exact Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const p) (Primrec.list_cons.comp (Primrec.const 0)
        (Primrec.list_cons.comp (Primrec.const 0) hd)))
    intro y hy hyn
    have h1 := h (push p (push 0 (push 0 y))) (mem_push hM _ (mem_push hM _ (mem_push hM _ hy))) (by
      rintro n hn
      rcases n with _ | _ | _ | n
      · exact absurd hn (by decide)
      · exact hb.symm
      · exact absurd hn (by decide)
      · rw [seg_push, seg_push, seg_push]
        show y n = _
        rw [hyn n (by rw [Nat.odd_iff] at hn; rw [Nat.even_iff]; omega)]
        exact congrArg (fun l => t (enc (p :: 0 :: 0 :: l))) (dec_enc _))
    by_contra h2
    exact h1 (Or.inl ⟨rfl, h2⟩)
  · right
    refine ⟨if_neg hb, fun m => t (enc (p :: t (enc [p]) :: dec m)), mem_comp hM ht (mem_prim hM ?_), ?_⟩
    · exact Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const p) (Primrec.list_cons.comp (Primrec.const _) hd))
    intro y hy hyn
    have h1 := h (push p (push (t (enc [p])) y)) (mem_push hM _ (mem_push hM _ hy)) (by
      rintro n hn
      rcases n with _ | _ | n
      · exact absurd hn (by decide)
      · rfl
      · rw [seg_push, seg_push]
        show y n = _
        rw [hyn n (by rw [Nat.odd_iff] at hn ⊢; omega)]
        exact congrArg (fun l => t (enc (p :: t (enc [p]) :: l))) (dec_enc _))
    intro h2
    exact h1 (Or.inr ⟨hb, h2⟩)

/-! ### Substitution -/

/-- Replace the free number variables by `N` and the applications of free function variables by `F`; here
`c` and `d` are the numbers of bound variables. -/
def sbT (N : ℕ → ℕ → Tm) (F : ℕ → Tm → Tm) (c d : ℕ) : Tm → Tm
  | .var i => if i < c then .var i else N c d
  | .par g t => .par g (sbT N F c d t)
  | .app i t => if i < d then .app i (sbT N F c d t) else F d (sbT N F c d t)
  | .add t s => .add (sbT N F c d t) (sbT N F c d s)
  | .mul t s => .mul (sbT N F c d t) (sbT N F c d s)

def sb (N : ℕ → ℕ → Tm) (F : ℕ → Tm → Tm) : ℕ → ℕ → Fm → Fm
  | c, d, .eq t s => .eq (sbT N F c d t) (sbT N F c d s)
  | c, d, .neg φ => .neg (sb N F c d φ)
  | c, d, .and φ ψ => .and (sb N F c d φ) (sb N F c d ψ)
  | c, d, .exN φ => .exN (sb N F (c + 1) d φ)
  | c, d, .exF φ => .exF (sb N F c (d + 1) φ)

/-- `N` and `F` compute `p` and `y` when the free variables are `q` and `x`. -/
def Good (N : ℕ → ℕ → Tm) (F : ℕ → Tm → Tm) (q : ℕ) (x : ℕ → ℕ) (p : ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ (c d : ℕ) (e : ℕ → ℕ) (X : ℕ → ℕ → ℕ), e c = q → X d = x →
    (N c d).val e X = p ∧ ∀ t, (F d t).val e X = y (t.val e X)

theorem sbT_val {N F q x p y} (h : Good N F q x p y) (c d : ℕ) (e : ℕ → ℕ) (X : ℕ → ℕ → ℕ)
    (he : e c = q) (hX : X d = x) (t : Tm) :
    (sbT N F c d t).val e X = t.val (fun i => if i < c then e i else p) (fun i => if i < d then X i else y) := by
  induction t with
  | var i =>
    unfold sbT
    split_ifs with hi
    · simp [Tm.val, hi]
    · simp [Tm.val, hi, (h c d e X he hX).1]
  | par g t ih => simp [sbT, Tm.val, ih]
  | app i t ih =>
    unfold sbT
    split_ifs with hi
    · simp [Tm.val, hi, ih]
    · rw [(h c d e X he hX).2, ih]; simp [Tm.val, hi]
  | add t s h1 h2 => simp [sbT, Tm.val, h1, h2]
  | mul t s h1 h2 => simp [sbT, Tm.val, h1, h2]

theorem push_ite {α : Type} (c : ℕ) (e : ℕ → α) (k p : α) :
    (fun i => if i < c + 1 then push k e i else p) = push k (fun i => if i < c then e i else p) := by
  funext i
  cases i with
  | zero => simp [push]
  | succ i => simp [push]

theorem sb_holds (M : Set (ℕ → ℕ)) {N F q x p y} (h : Good N F q x p y) (φ : Fm) :
    ∀ (c d : ℕ) (e : ℕ → ℕ) (X : ℕ → ℕ → ℕ), e c = q → X d = x →
    (Holds M e X (sb N F c d φ) ↔
      Holds M (fun i => if i < c then e i else p) (fun i => if i < d then X i else y) φ) := by
  induction φ with
  | eq t s =>
    intro c d e X he hX
    simp only [sb, Holds, sbT_val h c d e X he hX]
  | neg φ ih =>
    intro c d e X he hX
    simp only [sb, Holds, ih c d e X he hX]
  | and φ ψ h1 h2 =>
    intro c d e X he hX
    simp only [sb, Holds, h1 c d e X he hX, h2 c d e X he hX]
  | exN φ ih =>
    intro c d e X he hX
    simp only [sb, Holds]
    refine exists_congr fun k => ?_
    rw [ih (c + 1) d (push k e) X he hX, push_ite]
  | exF φ ih =>
    intro c d e X he hX
    simp only [sb, Holds]
    refine exists_congr fun Y => and_congr_right fun _ => ?_
    rw [ih c (d + 1) e (push Y X) he hX, push_ite]

theorem sb_at (M : Set (ℕ → ℕ)) {N F q x p y} (h : Good N F q x p y) (φ : Fm) :
    At M (sb N F 0 0 φ) q x ↔ At M φ p y := by
  unfold At
  rw [sb_holds M h φ 0 0 _ _ rfl rfl]
  simp

theorem sb_arith (N F) (φ : Fm) : ∀ c d, φ.Arith → (sb N F c d φ).Arith := by
  induction φ with
  | eq t s => intro c d _; trivial
  | neg φ ih => intro c d h; exact ih c d h
  | and φ ψ h1 h2 => intro c d h; exact ⟨h1 c d h.1, h2 c d h.2⟩
  | exN φ ih => intro c d h; exact ih (c + 1) d h
  | exF φ ih => intro c d h; exact h.elim

theorem sb_cl (N F) {b : Bool} {n : ℕ} {φ : Fm} (h : Cl b n φ) : ∀ c d, Cl b n (sb N F c d φ) := by
  induction h with
  | arith h => intro c d; exact .arith (sb_arith N F _ c d h)
  | up _ ih => intro c d; exact .up (ih c d)
  | neg _ ih => intro c d; exact .neg (ih c d)
  | and _ _ h1 h2 => intro c d; exact .and (h1 c d) (h2 c d)
  | exF _ ih => intro c d; exact .exF (ih c (d + 1))

theorem sbT_over {M : Set (ℕ → ℕ)} {N : ℕ → ℕ → Tm} {F : ℕ → Tm → Tm} (hN : ∀ c d, (N c d).Over M)
    (hF : ∀ d t, t.Over M → (F d t).Over M) (c d : ℕ) (t : Tm) (h : t.Over M) : (sbT N F c d t).Over M := by
  induction t with
  | var i => unfold sbT; split_ifs; exacts [trivial, hN c d]
  | par g t ih => exact ⟨h.1, ih h.2⟩
  | app i t ih => unfold sbT; split_ifs; exacts [ih h, hF d _ (ih h)]
  | add t s h1 h2 => exact ⟨h1 h.1, h2 h.2⟩
  | mul t s h1 h2 => exact ⟨h1 h.1, h2 h.2⟩

theorem sb_over {M : Set (ℕ → ℕ)} {N : ℕ → ℕ → Tm} {F : ℕ → Tm → Tm} (hN : ∀ c d, (N c d).Over M)
    (hF : ∀ d t, t.Over M → (F d t).Over M) (φ : Fm) : ∀ c d, φ.Over M → (sb N F c d φ).Over M := by
  induction φ with
  | eq t s => intro c d h; exact ⟨sbT_over hN hF c d t h.1, sbT_over hN hF c d s h.2⟩
  | neg φ ih => intro c d h; exact ih c d h
  | and φ ψ h1 h2 => intro c d h; exact ⟨h1 c d h.1, h2 c d h.2⟩
  | exN φ ih => intro c d h; exact ih (c + 1) d h
  | exF φ ih => intro c d h; exact ih c (d + 1) h

/-! ### The formula of the claim game -/

/-- The value of the play at the number `j`. -/
def mv (j d : ℕ) : Tm := .app d (.par (fun _ => j) (.var 0))

def shiftN (_ d : ℕ) : Tm := mv 0 d
def shiftF (j d : ℕ) (t : Tm) : Tm := .app d (.par (fun i => i + j) t)

theorem shift_good (j q : ℕ) (x : ℕ → ℕ) : Good shiftN (shiftF j) q x (x 0) (fun i => x (i + j)) := by
  intro c d e X he hX
  constructor
  · simp [shiftN, mv, Tm.val, hX]
  · intro t; simp [shiftF, Tm.val, hX]

/-- For `φ` equivalent to `ψ` this expresses the claim game. -/
def claimF (φ ψ : Fm) : Fm :=
  .neg (.and (.neg (.and (.eq (mv 1 0) (mv' )) (.neg (sb shiftN (shiftF 3) 0 0 ψ))))
    (.neg (.and (.neg (.eq (mv 1 0) (mv' ))) (sb shiftN (shiftF 2) 0 0 φ))))
where mv' : Tm := .par (fun _ => 0) (.var 0)

theorem claimF_at (M : Set (ℕ → ℕ)) (φ ψ : Fm) (q : ℕ) (x : ℕ → ℕ) :
    At M (claimF φ ψ) q x ↔
      (x 1 = 0 ∧ ¬ At M ψ (x 0) (fun i => x (i + 3))) ∨ (x 1 ≠ 0 ∧ At M φ (x 0) (fun i => x (i + 2))) := by
  rw [← sb_at M (shift_good 3 q x) ψ, ← sb_at M (shift_good 2 q x) φ]
  simp only [At, claimF, claimF.mv', Holds, mv, Tm.val]
  tauto

theorem claimF_cl {n : ℕ} {φ ψ : Fm} {b : Bool} (h1 : Cl b n φ) (h2 : Cl (!b) n ψ) : Cl b n (claimF φ ψ) := by
  have ar : ∀ c, Cl c n (.eq (mv 1 0) claimF.mv') := fun c => .arith trivial
  have ar' : ∀ c, Cl c n (.neg (.eq (mv 1 0) claimF.mv')) := fun c => .arith trivial
  have e2 := (sb_cl shiftN (shiftF 3) h2 0 0).neg
  rw [Bool.not_not] at e2
  have := (((ar b).and e2).neg.and ((ar' b).and (sb_cl shiftN (shiftF 2) h1 0 0)).neg).neg
  rw [Bool.not_not] at this
  exact this

theorem claimF_over {M : Set (ℕ → ℕ)} (hM : Ideal M) {φ ψ : Fm} (h1 : φ.Over M) (h2 : ψ.Over M) :
    (claimF φ ψ).Over M := by
  have hc : ∀ j : ℕ, (fun _ : ℕ => j) ∈ M := fun j => mem_prim hM (Primrec.const j)
  have hs : ∀ j : ℕ, (fun i : ℕ => i + j) ∈ M := fun j =>
    mem_prim hM (Primrec.nat_add.comp Primrec.id (Primrec.const j))
  have hN : ∀ c d, (shiftN c d).Over M := fun _ _ => ⟨hc 0, trivial⟩
  have hF : ∀ j d t, t.Over M → (shiftF j d t).Over M := fun j _ _ h => ⟨hs j, h⟩
  exact ⟨⟨⟨⟨hc 1, trivial⟩, ⟨hc 0, trivial⟩⟩, sb_over hN (hF 3) ψ 0 0 h2⟩,
    ⟨⟨⟨hc 1, trivial⟩, ⟨hc 0, trivial⟩⟩, sb_over hN (hF 2) φ 0 0 h1⟩⟩

theorem region {M : Set (ℕ → ℕ)} {n : ℕ} (hM : Ideal M) (hD : Det M n) (φ ψ : Fm) (o1 : φ.Over M) (o2 : ψ.Over M)
    (c1 : Cl true n φ) (c2 : Cl false n ψ) (he : ∀ p, ∀ x ∈ M, At M φ p x ↔ At M ψ p x) :
    ∃ w ∈ M, ∀ p, (w p = 1 ∧ WinsI M (At M φ p)) ∨ (w p = 0 ∧ WinsII M (At M φ p)) := by
  have hs : ∀ j : ℕ, (fun i : ℕ => i + j) ∈ M := fun j =>
    mem_prim hM (Primrec.nat_add.comp Primrec.id (Primrec.const j))
  have e1 : ∀ x ∈ M, At M (claimF φ ψ) 0 x ↔ claim (At M φ) x := by
    intro x hx
    rw [claimF_at, claim, he _ _ (mem_comp hM hx (hs 3))]
  have e2 : ∀ x ∈ M, At M (claimF ψ φ) 0 x ↔ claim (At M φ) x := by
    intro x hx
    rw [claimF_at, claim, he _ _ (mem_comp hM hx (hs 2))]
  have hd := hD (claimF φ ψ) (claimF ψ φ) (claimF_over hM o1 o2) (claimF_over hM o2 o1)
    (claimF_cl c1 c2) (claimF_cl c2 c1) (fun x hx => (e1 x hx).trans (e2 x hx).symm)
  rcases hd with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
  · exact (not_one hM (At M φ) ⟨s, hs, fun x hx hf => (e1 x hx).1 (h x hx hf)⟩).elim
  · exact two_wins hM (At M φ) ⟨s, hs, fun x hx hf hc => h x hx hf ((e1 x hx).2 hc)⟩

/-! ### Comprehension -/

def fixN (c _ : ℕ) : Tm := .var c
def fixF (Y : ℕ → ℕ) (_ : ℕ) (t : Tm) : Tm := .par Y t

theorem fix_good (q : ℕ) (x Y : ℕ → ℕ) : Good fixN (fixF Y) q x q Y := by
  intro c d e X he hX
  exact ⟨he, fun t => rfl⟩

theorem compr {M : Set (ℕ → ℕ)} {n : ℕ} (hM : Ideal M) (hD : Det M n) (φ ψ : Fm) (o1 : φ.Over M) (o2 : ψ.Over M)
    (c1 : Cl true n φ) (c2 : Cl false n ψ) (Y : ℕ → ℕ) (hY : Y ∈ M) (he : ∀ p, At M φ p Y ↔ At M ψ p Y) :
    ∃ w ∈ M, ∀ p, w p = 1 ↔ At M φ p Y := by
  have hN : ∀ c d, (fixN c d).Over M := fun _ _ => trivial
  have hF : ∀ d t, t.Over M → (fixF Y d t).Over M := fun _ _ h => ⟨hY, h⟩
  obtain ⟨w, hw, h⟩ := region hM hD (sb fixN (fixF Y) 0 0 φ) (sb fixN (fixF Y) 0 0 ψ)
    (sb_over hN hF φ 0 0 o1) (sb_over hN hF ψ 0 0 o2) (sb_cl _ _ c1 0 0) (sb_cl _ _ c2 0 0) (fun p x _ => by
      rw [sb_at M (fix_good p x Y), sb_at M (fix_good p x Y)]; exact he p)
  refine ⟨w, hw, fun p => ?_⟩
  rcases h p with ⟨h1, s, hs, h2⟩ | ⟨h1, s, hs, h2⟩
  · obtain ⟨y, hy, hyn⟩ := exists_play hM hs
    exact iff_of_true h1 ((sb_at M (fix_good p y Y) φ).1 (h2 y hy fun n _ => hyn n))
  · obtain ⟨y, hy, hyn⟩ := exists_play hM hs
    refine iff_of_false (by omega) fun h3 => h2 y hy (fun n _ => hyn n) ?_
    exact (sb_at M (fix_good p y Y) φ).2 h3

theorem cl_lt {b c : Bool} {k n : ℕ} {φ : Fm} (h : Cl b k φ) (hk : k < n) : Cl c n φ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  clear hk
  have : ∀ m, ∀ c, Cl c (k + m + 1) φ := by
    intro m
    induction m with
    | zero => intro c; exact .up h
    | succ m ih => intro c; exact .up (ih c)
  exact this m c

end OMA.P486627

open OMA.P486627 in
theorem OMA.solution : type_of% @OMA.S_mo_486627.main := by
  intro M n hM hD
  refine ⟨region hM hD, compr hM hD, ?_, ?_⟩
  · intro b k φ hk ho hc Y hY
    exact compr hM hD φ φ ho ho (cl_lt hc hk) (cl_lt hc hk) Y hY fun _ => Iff.rfl
  · intro f hf
    have ar : (Fm.exN (.eq (.par f (.var 0)) (.var 1))).Arith := trivial
    have ho : (Fm.exN (.eq (.par f (.var 0)) (.var 1))).Over M := ⟨⟨hf, trivial⟩, trivial⟩
    obtain ⟨w, hw, h⟩ := compr hM hD _ _ ho ho (.arith ar) (.arith ar) f hf fun _ => Iff.rfl
    exact ⟨w, hw, fun p => (h p).trans Iff.rfl⟩
