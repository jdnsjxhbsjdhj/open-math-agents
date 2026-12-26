import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
A loader with 6946 states. The tape is `1^r 0 1^j 0 1^m R : cells`, where `1^m` counts the tokens
that are complete and `(r, j)` is the part of the current token that is not yet written.
State `d k` moves left over the counter, and at its left end it writes token `k` in unary.
Common states then append one cell at a time at the right end of the text.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H1

open Turing BusyBeaver

inductive Cell | A | Z | S | K | R | U
deriving DecidableEq

instance : Fintype Cell := ⟨{.A, .Z, .S, .K, .R, .U}, by intro x; cases x <;> decide⟩

/-- The common states. -/
inductive Cm
  | i0 | i1 | i2 | i3 | g4 | g3 | g2 | g1 | g0 | y4 | y3 | y2 | y1 | y0 | k1 | k2 | k3 | s0
  | c0 | c1 | c2 | c3 | c4 | b3 | b2 | b1 | f | d' | z | z2 | a1 | h0 | h1 | h2 | h3
  | a2 (c : Cell) | a3 (c : Cell)
  | x0 (c : Cell) | x1 (c : Cell) | x2 (c : Cell) | x3 (c : Cell) | x4 (c : Cell)
  | n1 (c : Cell) | n2 (c : Cell) | n3 (c : Cell) | n4 (c : Cell)
  | w3 (c : Cell) | w2 (c : Cell) | w1 (c : Cell) | w0 (c : Cell)
deriving DecidableEq, Fintype

inductive St
  | m (q : Cm)
  | d (k : Fin 6001)
  | e (r : Fin 4) (j : Fin 205)

def cell : Cell → List (Fin 2)
  | .A => [0, 1, 0, 0, 1]
  | .Z => [0, 1, 1, 1, 0]
  | .S => [0, 0, 0, 1, 0]
  | .K => [0, 0, 0, 1, 1]
  | .R => [0, 1, 0, 0, 0]
  | .U => [0, 0, 0, 0, 1]

def bit (c : Cell) (k : ℕ) : Fin 2 := (cell c).getD k 0

def sw {α : Type} (b : Fin 2) (x y : α) : α := match b with
  | 0 => x
  | 1 => y

abbrev Act := Option St × Fin 2 × Bool

def rt (q : Cm) (b : Fin 2) : Act := (some (.m q), b, true)
def lt (q : Cm) (b : Fin 2) : Act := (some (.m q), b, false)

def cmt : Cm → Fin 2 → Act
  | .i0, _ => lt .i1 1
  | .i1, _ => lt .i2 1
  | .i2, _ => lt .i3 1
  | .i3, _ => lt .g4 1
  | .g4, _ => lt .g3 0
  | .g3, _ => lt .g2 0
  | .g2, _ => lt .g1 0
  | .g1, _ => lt .g0 1
  | .g0, _ => lt .k1 0
  | .y4, b => lt .y3 b
  | .y3, b => lt .y2 b
  | .y2, b => lt .y1 b
  | .y1, b => lt .y0 b
  | .y0, b => sw b (lt .y4 0) (lt .g4 1)
  | .k1, b => sw b (lt .k2 0) (lt .k1 1)
  | .k2, b => sw b (lt .k3 0) (lt .k2 1)
  | .k3, b => sw b (rt .s0 0) (lt .k3 1)
  | .s0, b => sw b (rt .c0 0) (rt .a1 0)
  | .c0, b => sw b (rt .f 1) (rt .c1 0)
  | .c1, b => sw b (rt (.a3 .Z) 0) (rt .c2 0)
  | .c2, b => sw b (rt (.a3 .S) 0) (rt .c3 0)
  | .c3, b => sw b (rt (.a3 .K) 0) (rt .c4 0)
  | .c4, b => sw b (rt (.a3 .R) 0) (lt .b3 1)
  | .b3, _ => lt .b2 1
  | .b2, _ => lt .b1 1
  | .b1, _ => rt (.a2 .U) 1
  | .f, b => sw b (lt .d' 0) (rt .f 1)
  | .d', b => (some (.d 0), b, false)
  | .z, b => sw b (rt .z2 0) (rt .z 0)
  | .z2, b => (none, b, false)
  | .a1, b => sw b (rt (.a2 .A) 0) (rt .a1 1)
  | .h3, _ => lt .h2 1
  | .h2, _ => lt .h1 1
  | .h1, _ => lt .h0 1
  | .h0, _ => rt .s0 0
  | .a2 c, b => sw b (rt (.a3 c) 0) (rt (.a2 c) 1)
  | .a3 c, b => sw b (rt (.x1 c) 0) (rt (.a3 c) 1)
  | .x0 c, b => sw b (rt (.x1 c) 0) (rt (.n1 c) 1)
  | .x1 c, b => sw b (rt (.x2 c) 0) (rt (.n2 c) 1)
  | .x2 c, b => sw b (rt (.x3 c) 0) (rt (.n3 c) 1)
  | .x3 c, b => sw b (rt (.x4 c) 0) (rt (.n4 c) 1)
  | .x4 c, b => sw b (lt (.w3 c) (bit c 4)) (rt (.x0 c) 1)
  | .n1 c, b => rt (.n2 c) b
  | .n2 c, b => rt (.n3 c) b
  | .n3 c, b => rt (.n4 c) b
  | .n4 c, b => rt (.x0 c) b
  | .w3 c, _ => lt (.w2 c) (bit c 3)
  | .w2 c, _ => lt (.w1 c) (bit c 2)
  | .w1 c, _ => lt (.w0 c) (bit c 1)
  | .w0 c, _ => lt .y4 (bit c 0)

def hh : ℕ → Cm
  | 0 => .h0
  | 1 => .h1
  | 2 => .h2
  | _ => .h3

abbrev Tok := Fin 4 × Fin 205

def tr (l : List Tok) : St → Fin 2 → Act
  | .m q, b => cmt q b
  | .d k, b => sw b
      (match l[k.val]? with
        | some p => (some (.e p.1 p.2), 0, false)
        | none => rt .z 0)
      (if h : k.val + 1 < 6001 then (some (.d ⟨k.val + 1, h⟩), 1, false) else rt .z 0)
  | .e r ⟨0, _⟩, _ => lt (hh r.val) 0
  | .e r ⟨j + 1, h⟩, _ => (some (.e r ⟨j, by omega⟩), 1, false)

abbrev Con := Option St × List (Fin 2) × List (Fin 2)

def nx (l : List Tok) (c : Con) : Con :=
  match c.1 with
  | none => c
  | some q =>
    let t := tr l q c.2.2.headI
    match t.2.2 with
    | true => (t.1, t.2.1 :: c.2.1, c.2.2.tail)
    | false => (t.1, c.2.1.tail, c.2.1.headI :: t.2.1 :: c.2.2.tail)

noncomputable def Mg (l : List Tok) (g : St → Fin 6950) : BusyBeaver.Machine (Fin 2) (Fin 6950) :=
  fun q b =>
    haveI : Nonempty St := ⟨.m .i0⟩
    let t := tr l (Function.invFun g q) b
    some (t.1.map g, ⟨t.2.1, match t.2.2 with | true => Dir.right | false => Dir.left⟩)

def C (g : St → Fin 6950) (c : Con) : Cfg (Fin 2) (Fin 6950) := ⟨c.1.map g, Tape.mk₂ c.2.1 c.2.2⟩

def RR (l : List Tok) (g : St → Fin 6950) (a b : Cfg (Fin 2) (Fin 6950)) : Prop := (Mg l g).Reaches a b

theorem RR.trans {l g a b c} (h : RR l g a b) (h' : RR l g b c) : RR l g a c :=
  Relation.ReflTransGen.trans h h'

theorem RR.refl {l g a} : RR l g a a := Relation.ReflTransGen.refl

theorem RR.of_eq {l g a b} (h : a = b) : RR l g a b := h ▸ RR.refl

theorem tR (L R : List (Fin 2)) (b : Fin 2) :
    ((Tape.mk₂ L R).write b).move Dir.right = Tape.mk₂ (b :: L) R.tail := rfl

theorem tL (L R : List (Fin 2)) (b : Fin 2) :
    ((Tape.mk₂ L R).write b).move Dir.left = Tape.mk₂ L.tail (L.headI :: b :: R.tail) := rfl

theorem nx_reach {l : List Tok} {g : St → Fin 6950} (hg : Function.Injective g) (c : Con) :
    RR l g (C g c) (C g (nx l c)) := by
  rcases c with ⟨_ | q, L, R⟩
  · exact RR.refl
  · refine Relation.ReflTransGen.single ?_
    change (Mg l g).step ⟨some (g q), Tape.mk₂ L R⟩ = some _
    have : Nonempty St := ⟨.m .i0⟩
    have hi : Function.invFun g (g q) = q := Function.leftInverse_invFun hg q
    have hh : (Tape.mk₂ L R).head = R.headI := rfl
    have hM : Mg l g (g q) (Tape.mk₂ L R).head = some ((tr l q R.headI).1.map g,
        ⟨(tr l q R.headI).2.1,
          match (tr l q R.headI).2.2 with | true => Dir.right | false => Dir.left⟩) := by
      rw [hh]
      unfold Mg
      rw [hi]
    simp only [BusyBeaver.Machine.step, hM, Option.map_some, nx, C]
    rcases tr l q R.headI with ⟨q', b, _ | _⟩ <;> rfl

theorem st {l : List Tok} {g : St → Fin 6950} (hg : Function.Injective g) (n : ℕ) {c c' : Con}
    (h : (nx l)^[n] c = c') : RR l g (C g c) (C g c') := by
  subst h
  induction n with
  | zero => exact RR.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (nx_reach hg _)

abbrev V (g : St → Fin 6950) (q : Cm) (L R : List (Fin 2)) := C g (some (.m q), L, R)
abbrev Vl (g : St → Fin 6950) (q : Cm) (L R : List (Fin 2)) :=
  C g (some (.m q), L.tail, L.headI :: R)

def ones : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => 1 :: ones n

theorem ones_c (m : ℕ) (R : List (Fin 2)) : ones m ++ 1 :: R = 1 :: (ones m ++ R) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [ones, List.cons_append, ih]

def flat (cs : List Cell) : List (Fin 2) := cs.flatMap cell

abbrev hdr : List (Fin 2) := [0, 1, 0, 0, 0, 1, 1, 1, 1, 0]

theorem blankL (g : St → Fin 6950) (q : Option St) (L R : List (Fin 2)) (n : ℕ) :
    C g (q, L ++ List.replicate n 0, R) = C g (q, L, R) := by
  have h : ListBlank.mk (L ++ List.replicate n (0 : Fin 2)) = ListBlank.mk L :=
    Quotient.sound' (Or.inr ⟨n, rfl⟩)
  simp only [C, Tape.mk₂, h]

theorem blankR (g : St → Fin 6950) (q : Option St) (L R : List (Fin 2)) (n : ℕ) :
    C g (q, L, R ++ List.replicate n 0) = C g (q, L, R) := by
  have h : ListBlank.mk (R ++ List.replicate n (0 : Fin 2)) = ListBlank.mk R :=
    Quotient.sound' (Or.inr ⟨n, rfl⟩)
  simp only [C, Tape.mk₂, h]

section
variable {l : List Tok} {g : St → Fin 6950} (hg : Function.Injective g)
include hg

theorem skipL (s : Cm) (hs : cmt s 1 = lt s 1) (m : ℕ) (L R : List (Fin 2)) :
    RR l g (Vl g s (ones m ++ 0 :: L) R) (V g s L (0 :: (ones m ++ R))) := by
  induction m generalizing R with
  | zero => exact RR.refl
  | succ m ih =>
    have h1 : RR l g (Vl g s (ones (m + 1) ++ 0 :: L) R) (Vl g s (ones m ++ 0 :: L) (1 :: R)) := by
      refine st hg 1 ?_
      change nx l (some (.m s), ones m ++ 0 :: L, 1 :: R) = _
      simp only [nx, tr, List.headI, hs, lt, List.tail]
    have h2 := ih (1 :: R)
    rw [ones_c] at h2
    exact h1.trans h2

theorem skipR (s : Cm) (hs : cmt s 1 = rt s 1) (m : ℕ) (L R : List (Fin 2)) :
    RR l g (V g s L (ones m ++ R)) (V g s (ones m ++ L) R) := by
  induction m generalizing L with
  | zero => exact RR.refl
  | succ m ih =>
    have h1 : RR l g (V g s L (ones (m + 1) ++ R)) (V g s (1 :: L) (ones m ++ R)) := by
      refine st hg 1 ?_
      change nx l (some (.m s), L, 1 :: (ones m ++ R)) = _
      simp only [nx, tr, List.headI, hs, rt, List.tail]
    have h2 := ih (1 :: L)
    rw [ones_c] at h2
    exact h1.trans h2

theorem skipZ (m : ℕ) (L R : List (Fin 2)) :
    RR l g (V g .z L (ones m ++ R)) (V g .z (List.replicate m 0 ++ L) R) := by
  induction m generalizing L with
  | zero => exact RR.refl
  | succ m ih =>
    have h1 : RR l g (V g .z L (ones (m + 1) ++ R)) (V g .z (0 :: L) (ones m ++ R)) :=
      st hg 1 rfl
    have h2 := ih (0 :: L)
    have e : List.replicate m (0 : Fin 2) ++ 0 :: L = List.replicate (m + 1) 0 ++ L := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e] at h2
    exact h1.trans h2

theorem crossR (c : Cell) (cs : List Cell) (L R : List (Fin 2)) :
    RR l g (V g (.x0 c) L (flat cs ++ R)) (V g (.x0 c) ((flat cs).reverse ++ L) R) := by
  induction cs generalizing L with
  | nil => exact RR.refl
  | cons q cs ih =>
    have e : flat (q :: cs) = cell q ++ flat cs := by simp [flat]
    rw [e, List.append_assoc, List.reverse_append, List.append_assoc]
    refine RR.trans ?_ (ih _)
    cases q <;> exact st hg 5 rfl

theorem crossL (cs : List Cell) (L R : List (Fin 2)) :
    RR l g (Vl g .y4 ((flat cs).reverse ++ L) R) (Vl g .y4 L (flat cs ++ R)) := by
  induction cs generalizing L with
  | nil => exact RR.refl
  | cons q cs ih =>
    have e : flat (q :: cs) = cell q ++ flat cs := by simp [flat]
    rw [e, List.append_assoc, List.reverse_append, List.append_assoc]
    refine RR.trans (ih _) ?_
    cases q <;> exact st hg 5 rfl

theorem app (c : Cell) (m : ℕ) (L : List (Fin 2)) (cs : List Cell) :
    RR l g (V g (.a3 c) L (ones m ++ (hdr ++ flat cs)))
      (Vl g .k1 (ones m ++ L) (hdr ++ flat (cs ++ [c]))) := by
  have e : flat (cs ++ [c]) = flat cs ++ cell c := by simp [flat]
  rw [e]
  refine (skipR hg _ rfl m _ _).trans ?_
  have h2 : RR l g (V g (.a3 c) (ones m ++ L) (hdr ++ flat cs))
      (V g (.x0 c) ([0, 1, 1, 1, 1, 0, 0, 0, 1, 0] ++ (ones m ++ L)) (flat cs)) := st hg 10 rfl
  refine h2.trans ?_
  have h3 := crossR (l := l) hg c cs ([0, 1, 1, 1, 1, 0, 0, 0, 1, 0] ++ (ones m ++ L)) []
  rw [List.append_nil] at h3
  refine h3.trans ?_
  generalize hL : (flat cs).reverse ++ ([0, 1, 1, 1, 1, 0, 0, 0, 1, 0] ++ (ones m ++ L)) = L2
  have h4 : RR l g (V g (.x0 c) L2 []) (Vl g .y4 L2 (cell c)) := by
    cases c <;> exact st hg 9 rfl
  refine h4.trans ?_
  rw [← hL]
  refine (crossL hg cs _ _).trans ?_
  exact st hg 10 rfl

theorem back (m j r : ℕ) (X : List (Fin 2)) :
    RR l g (Vl g .k1 (ones m ++ 0 :: (ones j ++ 0 :: (ones r ++ [0]))) X)
      (V g .s0 [] (ones r ++ 0 :: (ones j ++ 0 :: (ones m ++ X)))) := by
  refine (skipL hg .k1 rfl m _ _).trans ?_
  refine RR.trans (b := Vl g .k2 (ones j ++ 0 :: (ones r ++ [0])) (0 :: (ones m ++ X)))
    (st hg 1 rfl) ?_
  refine (skipL hg .k2 rfl j _ _).trans ?_
  refine RR.trans (b := Vl g .k3 (ones r ++ [0]) (0 :: (ones j ++ 0 :: (ones m ++ X))))
    (st hg 1 rfl) ?_
  refine (skipL hg .k3 rfl r _ _).trans ?_
  refine RR.trans (st hg 1 rfl) (RR.of_eq (blankL g _ [] _ 1))

end

/-- The loop configuration. -/
def P (g : St → Fin 6950) (r j m : ℕ) (cs : List Cell) : Cfg (Fin 2) (Fin 6950) :=
  V g .s0 [] (ones r ++ 0 :: (ones j ++ 0 :: (ones m ++ (hdr ++ flat cs))))

section
variable {l : List Tok} {g : St → Fin 6950} (hg : Function.Injective g)
include hg

theorem stepA (r j m : ℕ) (cs : List Cell) :
    RR l g (P g (r + 1) j m cs) (P g r j m (cs ++ [.A])) := by
  refine RR.trans (b := V g .a1 [0] (ones r ++ 0 :: (ones j ++ 0 :: (ones m ++ (hdr ++ flat cs)))))
    (st hg 1 rfl) ?_
  refine (skipR hg .a1 rfl r _ _).trans ?_
  refine RR.trans (b := V g (.a2 .A) (0 :: (ones r ++ [0]))
    (ones j ++ 0 :: (ones m ++ (hdr ++ flat cs)))) (st hg 1 rfl) ?_
  refine (skipR hg (.a2 .A) rfl j _ _).trans ?_
  refine RR.trans (b := V g (.a3 .A) (0 :: (ones j ++ 0 :: (ones r ++ [0])))
    (ones m ++ (hdr ++ flat cs))) (st hg 1 rfl) ?_
  exact (app hg .A m _ cs).trans (back hg m j r _)

theorem stepU (j m : ℕ) (cs : List Cell) :
    RR l g (P g 0 (j + 5) m cs) (P g 0 (j + 4) m (cs ++ [.U])) := by
  refine RR.trans (b := V g (.a2 .U) [1, 0, 0]
    (ones (j + 3) ++ 0 :: (ones m ++ (hdr ++ flat cs)))) (st hg 9 rfl) ?_
  refine (skipR hg (.a2 .U) rfl (j + 3) _ _).trans ?_
  rw [ones_c]
  refine RR.trans (b := V g (.a3 .U) (0 :: (ones (j + 4) ++ 0 :: (ones 0 ++ [0])))
    (ones m ++ (hdr ++ flat cs))) (st hg 1 rfl) ?_
  exact (app hg .U m _ cs).trans (back hg m (j + 4) 0 _)

theorem stepE (c : Cell) (n m : ℕ) (cs : List Cell) :
    RR l g (V g (.a3 c) (0 :: 0 :: 0 :: List.replicate n 0) (ones m ++ (hdr ++ flat cs)))
      (P g 0 0 m (cs ++ [c])) := by
  refine RR.trans (RR.of_eq (blankL g _ [0, 0, 0] _ n)) ?_
  exact (app hg c m _ cs).trans (back hg m 0 0 _)

theorem loopA (r j m : ℕ) (cs : List Cell) :
    RR l g (P g r j m cs) (P g 0 j m (cs ++ List.replicate r .A)) := by
  induction r generalizing cs with
  | zero => rw [List.replicate_zero, List.append_nil]; exact RR.refl
  | succ r ih =>
    have h := (stepA (l := l) hg r j m cs).trans (ih _)
    rwa [List.append_assoc, List.singleton_append, ← List.replicate_succ] at h

def jc : ℕ → List Cell
  | 0 => []
  | 1 => [.Z]
  | 2 => [.S]
  | 3 => [.K]
  | n + 4 => List.replicate n .U ++ [.R]

theorem loopU (n m : ℕ) (cs : List Cell) :
    RR l g (P g 0 (n + 4) m cs) (P g 0 0 m (cs ++ (List.replicate n .U ++ [.R]))) := by
  induction n generalizing cs with
  | zero => exact RR.trans (st hg 6 rfl) (stepE hg .R 3 m cs)
  | succ n ih =>
    have h := (stepU (l := l) hg n m cs).trans (ih _)
    rwa [List.append_assoc, List.singleton_append, ← List.cons_append, ← List.replicate_succ] at h

theorem loopJ (j m : ℕ) (cs : List Cell) :
    RR l g (P g 0 j m cs) (P g 0 0 m (cs ++ jc j)) := by
  rcases j with _ | _ | _ | _ | n
  · rw [jc, List.append_nil]; exact RR.refl
  · exact RR.trans (st hg 3 rfl) (stepE hg .Z 0 m cs)
  · exact RR.trans (st hg 4 rfl) (stepE hg .S 1 m cs)
  · exact RR.trans (st hg 5 rfl) (stepE hg .K 2 m cs)
  · exact loopU hg n m cs

def tok (p : Tok) : List Cell := List.replicate p.1.val .A ++ jc p.2.val

theorem loopT (p : Tok) (m : ℕ) (cs : List Cell) :
    RR l g (P g p.1.val p.2.val m cs) (P g 0 0 m (cs ++ tok p)) := by
  have h := (loopA (l := l) hg p.1.val p.2.val m cs).trans (loopJ hg p.2.val m _)
  rwa [List.append_assoc] at h

theorem walk (m k : ℕ) (hk : k + m < 6001) (L R : List (Fin 2)) :
    RR l g (C g (some (.d ⟨k, by omega⟩), (ones m ++ 0 :: L).tail, (ones m ++ 0 :: L).headI :: R))
      (C g (some (.d ⟨k + m, hk⟩), L, 0 :: (ones m ++ R))) := by
  induction m generalizing k R with
  | zero => exact RR.refl
  | succ m ih =>
    have h1 : RR l g (C g (some (.d ⟨k, by omega⟩), ones m ++ 0 :: L, 1 :: R))
        (C g (some (.d ⟨k + 1, by omega⟩), (ones m ++ 0 :: L).tail,
          (ones m ++ 0 :: L).headI :: 1 :: R)) := by
      refine st hg 1 ?_
      have h : k + 1 < 6001 := by omega
      rw [Function.iterate_one]
      simp only [nx, tr, List.headI, sw, h, dif_pos, List.tail]
    have h2 := ih (k + 1) (by omega) (1 :: R)
    rw [ones_c] at h2
    have e : (⟨k + 1 + m, by omega⟩ : Fin 6001) = ⟨k + (m + 1), hk⟩ := Fin.ext (by simp; omega)
    rw [e] at h2
    exact h1.trans h2

theorem finish (m : ℕ) (hm : m < 6001) (cs : List Cell) :
    RR l g (P g 0 0 m cs) (C g (some (.d ⟨m, hm⟩), [], 0 :: (ones (m + 1) ++ (hdr ++ flat cs)))) := by
  refine RR.trans (b := V g .f [1, 0] (ones m ++ (hdr ++ flat cs))) (st hg 2 rfl) ?_
  refine (skipR hg .f rfl m _ _).trans ?_
  rw [ones_c]
  refine RR.trans (b := C g (some (.d ⟨0, by omega⟩), (ones m ++ 0 :: []).tail,
    (ones m ++ 0 :: []).headI :: 1 :: (hdr ++ flat cs))) (st hg 2 rfl) ?_
  have h := walk (l := l) hg m 0 (by omega) [] (1 :: (hdr ++ flat cs))
  rw [ones_c] at h
  have e : (⟨0 + m, by omega⟩ : Fin 6001) = ⟨m, hm⟩ := Fin.ext (by simp)
  rw [e] at h
  exact h

theorem emitJ (r : Fin 4) (j : ℕ) (hj : j < 205) (R : List (Fin 2)) :
    RR l g (C g (some (.e r ⟨j, hj⟩), [], 0 :: R)) (V g (hh r.val) [] (0 :: 0 :: (ones j ++ R))) := by
  induction j generalizing R with
  | zero => exact st hg 1 rfl
  | succ j ih =>
    have h2 := ih (by omega) (1 :: R)
    rw [ones_c] at h2
    exact RR.trans (st hg 1 rfl) h2

theorem emitR (r : Fin 4) (R : List (Fin 2)) :
    RR l g (V g (hh r.val) [] (0 :: R)) (V g .s0 [] (ones r.val ++ R)) := by
  refine RR.trans (b := V g .s0 [0] (ones r.val ++ R)) ?_ (RR.of_eq (blankL g _ [] _ 1))
  fin_cases r
  · exact st hg 1 rfl
  · exact st hg 2 rfl
  · exact st hg 3 rfl
  · exact st hg 4 rfl

theorem fetch (m : ℕ) (hm : m < 6001) (p : Tok) (hp : l[m]? = some p) (cs : List Cell) :
    RR l g (P g 0 0 m cs) (P g 0 0 (m + 1) (cs ++ tok p)) := by
  refine (finish hg m hm cs).trans ?_
  refine RR.trans ?_ (loopT hg p (m + 1) cs)
  refine RR.trans (b := C g (some (.e p.1 p.2), [], 0 :: 0 :: (ones (m + 1) ++ (hdr ++ flat cs))))
    (st hg 1 ?_) ?_
  · rw [Function.iterate_one]
    simp only [nx, tr, List.headI, sw, hp, List.tail]
    rfl
  · exact (emitJ hg p.1 p.2.val p.2.isLt _).trans (emitR hg p.1 _)

theorem all (hl : l.length ≤ 6000) (m : ℕ) (hm : m ≤ l.length) :
    RR l g (P g 0 0 0 []) (P g 0 0 m ((l.take m).flatMap tok)) := by
  induction m with
  | zero => exact RR.refl
  | succ m ih =>
    have hp : l[m]? = some l[m] := List.getElem?_eq_getElem (by omega)
    have h := (ih (by omega)).trans (fetch hg m (by omega) _ hp _)
    have e : (l.take (m + 1)).flatMap tok = (l.take m).flatMap tok ++ tok l[m] := by
      rw [List.take_add_one, hp]
      simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    rw [e]
    exact h

theorem start : RR l g (C g (some (.m .i0), [], [])) (P g 0 0 0 []) := by
  refine RR.trans (b := V g .s0 [0] [0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1]) (st hg 12 rfl) ?_
  refine RR.trans (RR.of_eq (blankL g _ [] _ 1)) ?_
  exact RR.of_eq (blankR g _ [] [0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1] 1).symm

theorem total (hl : l.length ≤ 6000) :
    RR l g (C g (some (.m .i0), [], [])) ⟨none, Tape.mk₁ (hdr ++ flat (l.flatMap tok))⟩ := by
  refine (start hg).trans ((all hg hl l.length le_rfl).trans ?_)
  rw [List.take_length]
  refine (finish hg l.length (by omega) _).trans ?_
  generalize l.flatMap tok = cs
  refine RR.trans (b := V g .z [0] (ones (l.length + 1) ++ (hdr ++ flat cs))) (st hg 1 ?_) ?_
  · rw [Function.iterate_one]
    have hp : l[l.length]? = none := List.getElem?_eq_none le_rfl
    simp only [nx, tr, List.headI, sw, hp, List.tail, rt]
  · refine (skipZ hg _ _ _).trans ?_
    refine RR.trans (b := C g (none, List.replicate (l.length + 1) 0 ++ [0], hdr ++ flat cs))
      (st hg 2 rfl) ?_
    have e : List.replicate (l.length + 1) (0 : Fin 2) ++ [0] =
        [] ++ List.replicate (l.length + 2) 0 := by
      rw [List.nil_append, List.replicate_succ' (n := l.length + 1)]
    rw [e]
    exact RR.of_eq (blankL g _ [] _ _)

end

theorem exists_g : ∃ g : St → Fin 6950, Function.Injective g ∧ g (.m .i0) = default := by
  let s : St → Cm ⊕ Fin 6001 ⊕ (Fin 4 × Fin 205) := fun q => match q with
    | .m q => .inl q
    | .d k => .inr (.inl k)
    | .e r j => .inr (.inr (r, j))
  have hs : Function.Injective s := by
    rintro (q | k | ⟨r, j⟩) (q' | k' | ⟨r', j'⟩) h <;> simp_all [s]
  have hC : Fintype.card Cm = 125 := by decide +kernel
  have hc : Fintype.card (Cm ⊕ Fin 6001 ⊕ (Fin 4 × Fin 205)) ≤ Fintype.card (Fin 6950) := by
    simp [hC]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨Equiv.swap (f (s (.m .i0))) default ∘ f ∘ s,
    (Equiv.injective _).comp (f.injective.comp hs), ?_⟩
  simp

theorem flat_tok (p : Tok) : flat (tok p) =
    (List.replicate p.1.val [0, 1, 0, 0, 1]).flatten ++
          match p.2.val with
          | 0 => []
          | 1 => [0, 1, 1, 1, 0]
          | 2 => [0, 0, 0, 1, 0]
          | 3 => [0, 0, 0, 1, 1]
          | i + 4 => (List.replicate i ([0, 0, 0, 0, 1] : List (Fin 2))).flatten ++
              [0, 1, 0, 0, 0] := by
  have hrep : ∀ (n : ℕ) (c : Cell), flat (List.replicate n c) = (List.replicate n (cell c)).flatten := by
    intro n c
    simp [flat, List.flatMap_def]
  have happ : ∀ a b, flat (a ++ b) = flat a ++ flat b := by
    intro a b
    simp [flat]
  rcases p with ⟨r, j, hj⟩
  unfold tok
  rw [happ, hrep]
  refine congrArg _ ?_
  rcases j with _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rfl
  · change flat (List.replicate n .U ++ [.R]) = _
    rw [happ, hrep]
    rfl

end OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H1

open OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro l hl
  obtain ⟨g, hg, h0⟩ := exists_g
  refine ⟨Mg l g, ?_⟩
  have h := total (l := l) hg hl
  have e : flat (l.flatMap tok) = l.flatMap (fun p => flat (tok p)) := by
    simp [flat, List.flatMap_assoc]
  rw [e, funext flat_tok] at h
  have hi : C g (some (.m .i0), [], []) = Turing.BusyBeaver.Machine.init [] := by
    change (⟨some (g (.m .i0)), _⟩ : Turing.BusyBeaver.Cfg (Fin 2) (Fin 6950)) = _
    rw [h0]
    rfl
  rw [hi] at h
  exact h
