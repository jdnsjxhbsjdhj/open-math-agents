import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

namespace OMA.E107FiniteBridge

abbrev Point := Fin 15
abbrev Coloring := Point → Point → Point → Bool
abbrev Flags := Point → Point → Bool

def PacketTriple (x y z : Bool) : Prop :=
  (x = true ∨ y = false ∨ z = true) ∧ (x = false ∨ y = true ∨ z = false)

structure Constraints (h : Coloring) (u : Flags) : Prop where
  quad {a b c d : Point} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    PacketTriple (h a b c) (h a b d) (h a c d) ∧
    PacketTriple (h a b c) (h a b d) (h b c d) ∧
    PacketTriple (h a b c) (h a c d) (h b c d) ∧
    PacketTriple (h a b d) (h a c d) (h b c d) ∧
    (h a b c = false ∨ h b c d = false ∨ u a d = true) ∧
    (h a b c = true ∨ h b c d = true ∨ u a d = false)
  quint {a b c d e : Point} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    (h a b c = true ∨ h b c d = true ∨ h c d e = true) ∧
    (h a b c = false ∨ h b c d = false ∨ h c d e = false)

private theorem packet_cases (x y z t : Bool) :
    ((x = y ∧ y = z) ∨ (x = y ∧ z = t) ∨ (y = z ∧ z = t)) →
    PacketTriple x y z ∧ PacketTriple x y t ∧ PacketTriple x z t ∧ PacketTriple y z t := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp [PacketTriple]

private def Chain (h : Coloring) (s : Bool) (n : Nat) (a : Point) (p : Point × Point) :=
  ∃ f : Nat → Point, f 0 = a ∧ f (n - 2) = p.1 ∧ f (n - 1) = p.2 ∧
    (∀ i, i + 1 < n → f i < f (i + 1)) ∧
    ∀ i, i + 2 < n → h (f i) (f (i + 1)) (f (i + 2)) = s

private theorem chain_four {h : Coloring} {s : Bool} {a b c d : Point}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h₁ : h a b c = s) (h₂ : h b c d = s) : Chain h s 4 a (c, d) := by
  refine ⟨(fun | 0 => a | 1 => b | 2 => c | _ => d), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact hab
    | 1 => exact hbc
    | 2 => exact hcd
    | i + 3 => omega
  · intro i hi
    match i with
    | 0 => exact h₁
    | 1 => exact h₂
    | i + 2 => omega

private theorem chain_five {h : Coloring} {s : Bool} {a b c d e : Point}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h₁ : h a b c = s) (h₂ : h b c d = s) (h₃ : h c d e = s) : Chain h s 5 a (d, e) := by
  refine ⟨(fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => e), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact hab
    | 1 => exact hbc
    | 2 => exact hcd
    | 3 => exact hde
    | i + 4 => omega
  · intro i hi
    match i with
    | 0 => exact h₁
    | 1 => exact h₂
    | 2 => exact h₃
    | i + 3 => omega

private theorem flag_clauses (x y u : Bool)
    (hp : x = true → y = true → u = true)
    (hn : x = false → y = false → u = false) :
    (x = false ∨ y = false ∨ u = true) ∧ (x = true ∨ y = true ∨ u = false) := by
  cases x <;> cases y <;> cases u <;> simp_all

private theorem chain_clauses (x y z : Bool)
    (hn : x = false → y = false → z = false → False)
    (hp : x = true → y = true → z = true → False) :
    (x = true ∨ y = true ∨ z = true) ∧ (x = false ∨ y = false ∨ z = false) := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem target_of_unsat (refute : ∀ (h : Coloring) (u : Flags), Constraints h u → False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  change ∀ h : Coloring,
    (∀ a b c d : Point, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) →
    (¬ ∃ a p, Chain h true 5 a p) →
    (∀ a p q, Chain h true 4 a p → Chain h false 4 a q → p.2 ≠ q.2) →
    ∃ a p, Chain h false 5 a p
  intro h hk noPos separate
  apply Classical.byContradiction
  intro noNeg
  let u : Flags := fun a d => decide (∃ c : Point, Chain h true 4 a (c, d))
  apply refute h u
  constructor
  · intro a b c d hab hbc hcd
    obtain ⟨p₁, p₂, p₃, p₄⟩ := packet_cases _ _ _ _ (hk a b c d hab hbc hcd)
    refine ⟨p₁, p₂, p₃, p₄, ?_⟩
    apply flag_clauses
    · intro t₁ t₂
      have yes : ∃ c' : Point, Chain h true 4 a (c', d) :=
        ⟨c, chain_four hab hbc hcd t₁ t₂⟩
      simp [u, yes]
    · intro t₁ t₂
      have no : ¬ ∃ c' : Point, Chain h true 4 a (c', d) := by
        intro witness
        obtain ⟨c', positive⟩ := witness
        exact separate a (c', d) (c, d) positive (chain_four hab hbc hcd t₁ t₂) rfl
      simp [u, no]
  · intro a b c d e hab hbc hcd hde
    apply chain_clauses
    · intro t₁ t₂ t₃
      exact noNeg ⟨a, (d, e), chain_five hab hbc hcd hde t₁ t₂ t₃⟩
    · intro t₁ t₂ t₃
      exact noPos ⟨a, (d, e), chain_five hab hbc hcd hde t₁ t₂ t₃⟩

private theorem packet_complement (x y z : Bool) :
    PacketTriple x y z → PacketTriple (!x) (!y) (!z) := by
  cases x <;> cases y <;> cases z <;> simp [PacketTriple]

private theorem flag_complement (x y u : Bool) :
    ((x = false ∨ y = false ∨ u = true) ∧ (x = true ∨ y = true ∨ u = false)) →
    (((!x) = false ∨ (!y) = false ∨ (!u) = true) ∧ ((!x) = true ∨ (!y) = true ∨ (!u) = false)) := by
  cases x <;> cases y <;> cases u <;> decide

private theorem quint_complement (x y z : Bool) :
    ((x = true ∨ y = true ∨ z = true) ∧ (x = false ∨ y = false ∨ z = false)) →
    (((!x) = true ∨ (!y) = true ∨ (!z) = true) ∧ ((!x) = false ∨ (!y) = false ∨ (!z) = false)) := by
  cases x <;> cases y <;> cases z <;> decide

theorem Constraints.complement {h : Coloring} {u : Flags} (H : Constraints h u) :
    Constraints (fun a b c => !(h a b c)) (fun a d => !(u a d)) := by
  constructor
  · intro a b c d hab hbc hcd
    obtain ⟨p₁, p₂, p₃, p₄, endpoint⟩ := H.quad hab hbc hcd
    exact ⟨packet_complement _ _ _ p₁, packet_complement _ _ _ p₂,
      packet_complement _ _ _ p₃, packet_complement _ _ _ p₄, flag_complement _ _ _ endpoint⟩
  · intro a b c d e hab hbc hcd hde
    exact quint_complement _ _ _ (H.quint hab hbc hcd hde)

theorem target_of_normalized_unsat
    (refute : ∀ (h : Coloring) (u : Flags), Constraints h u → h 0 1 2 = true → False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  apply target_of_unsat
  intro h u H
  cases e : h 0 1 2 with
  | true => exact refute h u H e
  | false => exact refute _ _ H.complement (by simp [e])

end OMA.E107FiniteBridge

namespace Fleet107

structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, DecidableEq, Repr

def Clause.Holds (c : Clause) (v : Nat → Bool) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ v i = true) ∨
       (c.neg.testBit i = true ∧ v i = false)

def Clause.both (a b : Clause) : Clause := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩

theorem Clause.holds_both_left {a : Clause} (b : Clause) {v} (h : a.Holds v) :
    (a.both b).Holds v := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩
  · exact ⟨i, Or.inr ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩

def Clause.cut (a b : Clause) (p : Nat) : Clause :=
  ⟨(a.pos ^^^ (2 ^ p)) ||| b.pos, a.neg ||| (b.neg ^^^ (2 ^ p))⟩

theorem Clause.holds_cut {a b : Clause} {v} (p : Nat) (ha : a.Holds v) (hb : b.Holds v) :
    (a.cut b p).Holds v := by
  have bnext (i : Nat) (hi : i ≠ p) : (2 ^ p : Nat).testBit i = false := by
    exact Nat.testBit_two_pow_of_ne (Ne.symm hi)
  cases hp : v p with
  | false =>
    obtain ⟨i, hi | hi⟩ := ha
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inl ⟨by simp [cut, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩
    · exact ⟨i, Or.inr ⟨by simp [cut, Nat.testBit_or, hi.1], hi.2⟩⟩
  | true =>
    obtain ⟨i, hi | hi⟩ := hb
    · exact ⟨i, Or.inl ⟨by simp [cut, Nat.testBit_or, hi.1], hi.2⟩⟩
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inr ⟨by simp [cut, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩

def Clause.maskedCut (a b : Clause) (m : Nat) : Clause :=
  if m &&& (m - 1) = 0 then
    ⟨(a.pos ^^^ m) ||| b.pos, a.neg ||| (b.neg ^^^ m)⟩
  else a

theorem Clause.holds_maskedCut {a b : Clause} {v} (m : Nat)
    (ha : a.Holds v) (hb : b.Holds v) : (a.maskedCut b m).Holds v := by
  unfold maskedCut
  split
  next hs =>
    by_cases hz : m = 0
    · subst m
      simpa [both] using (holds_both_left b ha)
    · obtain ⟨p, hp⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz).mp hs
      simpa only [hp, cut] using (holds_cut p ha hb)
  next => exact ha

def Clause.resolve (a b : Clause) : Clause :=
  if a.pos &&& b.neg = 0 then b.maskedCut a (b.pos &&& a.neg)
  else a.maskedCut b (a.pos &&& b.neg)

theorem Clause.holds_resolve {a b : Clause} {v} (ha : a.Holds v) (hb : b.Holds v) :
    (a.resolve b).Holds v := by
  unfold resolve
  split
  · exact holds_maskedCut _ hb ha
  · exact holds_maskedCut _ ha hb


def taut : Clause := ⟨1, 1⟩

theorem holds_taut (v : Nat → Bool) : taut.Holds v := by
  refine ⟨0, ?_⟩
  cases v 0 <;> decide

def Valid (v : Nat → Bool) (db : Array Clause) := ∀ c ∈ db, c.Holds v

structure Step where
  first : Nat
  rest : List Nat
  weaken : Clause

def empty : Clause := ⟨0, 0⟩

theorem no_empty {v} : ¬ empty.Holds v := by
  simp [empty, Clause.Holds]

end Fleet107

namespace Fleet107
open OMA.E107FiniteBridge

private inductive Entry where
  | unused
  | turn (a b c : Point)
  | flag (a d : Point)
  deriving DecidableEq

private def entries : Array Entry := #[
  .unused, .turn 0 1 2, .turn 0 1 3, .turn 0 1 4, .turn 0 1 5, .turn 0 1 6, .turn 0 1 7,
  .turn 0 1 8, .turn 0 1 9, .turn 0 1 10, .turn 0 1 11, .turn 0 1 12, .turn 0 1 13, .turn 0 1 14,
  .turn 0 2 3, .turn 0 2 4, .turn 0 2 5, .turn 0 2 6, .turn 0 2 7, .turn 0 2 8, .turn 0 2 9,
  .turn 0 2 10, .turn 0 2 11, .turn 0 2 12, .turn 0 2 13, .turn 0 2 14, .turn 0 3 4, .turn 0 3 5,
  .turn 0 3 6, .turn 0 3 7, .turn 0 3 8, .turn 0 3 9, .turn 0 3 10, .turn 0 3 11, .turn 0 3 12,
  .turn 0 3 13, .turn 0 3 14, .turn 0 4 5, .turn 0 4 6, .turn 0 4 7, .turn 0 4 8, .turn 0 4 9,
  .turn 0 4 10, .turn 0 4 11, .turn 0 4 12, .turn 0 4 13, .turn 0 4 14, .turn 0 5 6, .turn 0 5 7,
  .turn 0 5 8, .turn 0 5 9, .turn 0 5 10, .turn 0 5 11, .turn 0 5 12, .turn 0 5 13, .turn 0 5 14,
  .turn 0 6 7, .turn 0 6 8, .turn 0 6 9, .turn 0 6 10, .turn 0 6 11, .turn 0 6 12, .turn 0 6 13,
  .turn 0 6 14, .turn 0 7 8, .turn 0 7 9, .turn 0 7 10, .turn 0 7 11, .turn 0 7 12, .turn 0 7 13,
  .turn 0 7 14, .turn 0 8 9, .turn 0 8 10, .turn 0 8 11, .turn 0 8 12, .turn 0 8 13, .turn 0 8 14,
  .turn 0 9 10, .turn 0 9 11, .turn 0 9 12, .turn 0 9 13, .turn 0 9 14, .turn 0 10 11, .turn 0 10 12,
  .turn 0 10 13, .turn 0 10 14, .turn 0 11 12, .turn 0 11 13, .turn 0 11 14, .turn 0 12 13, .turn 0 12 14,
  .turn 0 13 14, .turn 1 2 3, .turn 1 2 4, .turn 1 2 5, .turn 1 2 6, .turn 1 2 7, .turn 1 2 8,
  .turn 1 2 9, .turn 1 2 10, .turn 1 2 11, .turn 1 2 12, .turn 1 2 13, .turn 1 2 14, .turn 1 3 4,
  .turn 1 3 5, .turn 1 3 6, .turn 1 3 7, .turn 1 3 8, .turn 1 3 9, .turn 1 3 10, .turn 1 3 11,
  .turn 1 3 12, .turn 1 3 13, .turn 1 3 14, .turn 1 4 5, .turn 1 4 6, .turn 1 4 7, .turn 1 4 8,
  .turn 1 4 9, .turn 1 4 10, .turn 1 4 11, .turn 1 4 12, .turn 1 4 13, .turn 1 4 14, .turn 1 5 6,
  .turn 1 5 7, .turn 1 5 8, .turn 1 5 9, .turn 1 5 10, .turn 1 5 11, .turn 1 5 12, .turn 1 5 13,
  .turn 1 5 14, .turn 1 6 7, .turn 1 6 8, .turn 1 6 9, .turn 1 6 10, .turn 1 6 11, .turn 1 6 12,
  .turn 1 6 13, .turn 1 6 14, .turn 1 7 8, .turn 1 7 9, .turn 1 7 10, .turn 1 7 11, .turn 1 7 12,
  .turn 1 7 13, .turn 1 7 14, .turn 1 8 9, .turn 1 8 10, .turn 1 8 11, .turn 1 8 12, .turn 1 8 13,
  .turn 1 8 14, .turn 1 9 10, .turn 1 9 11, .turn 1 9 12, .turn 1 9 13, .turn 1 9 14, .turn 1 10 11,
  .turn 1 10 12, .turn 1 10 13, .turn 1 10 14, .turn 1 11 12, .turn 1 11 13, .turn 1 11 14, .turn 1 12 13,
  .turn 1 12 14, .turn 1 13 14, .turn 2 3 4, .turn 2 3 5, .turn 2 3 6, .turn 2 3 7, .turn 2 3 8,
  .turn 2 3 9, .turn 2 3 10, .turn 2 3 11, .turn 2 3 12, .turn 2 3 13, .turn 2 3 14, .turn 2 4 5,
  .turn 2 4 6, .turn 2 4 7, .turn 2 4 8, .turn 2 4 9, .turn 2 4 10, .turn 2 4 11, .turn 2 4 12,
  .turn 2 4 13, .turn 2 4 14, .turn 2 5 6, .turn 2 5 7, .turn 2 5 8, .turn 2 5 9, .turn 2 5 10,
  .turn 2 5 11, .turn 2 5 12, .turn 2 5 13, .turn 2 5 14, .turn 2 6 7, .turn 2 6 8, .turn 2 6 9,
  .turn 2 6 10, .turn 2 6 11, .turn 2 6 12, .turn 2 6 13, .turn 2 6 14, .turn 2 7 8, .turn 2 7 9,
  .turn 2 7 10, .turn 2 7 11, .turn 2 7 12, .turn 2 7 13, .turn 2 7 14, .turn 2 8 9, .turn 2 8 10,
  .turn 2 8 11, .turn 2 8 12, .turn 2 8 13, .turn 2 8 14, .turn 2 9 10, .turn 2 9 11, .turn 2 9 12,
  .turn 2 9 13, .turn 2 9 14, .turn 2 10 11, .turn 2 10 12, .turn 2 10 13, .turn 2 10 14, .turn 2 11 12,
  .turn 2 11 13, .turn 2 11 14, .turn 2 12 13, .turn 2 12 14, .turn 2 13 14, .turn 3 4 5, .turn 3 4 6,
  .turn 3 4 7, .turn 3 4 8, .turn 3 4 9, .turn 3 4 10, .turn 3 4 11, .turn 3 4 12, .turn 3 4 13,
  .turn 3 4 14, .turn 3 5 6, .turn 3 5 7, .turn 3 5 8, .turn 3 5 9, .turn 3 5 10, .turn 3 5 11,
  .turn 3 5 12, .turn 3 5 13, .turn 3 5 14, .turn 3 6 7, .turn 3 6 8, .turn 3 6 9, .turn 3 6 10,
  .turn 3 6 11, .turn 3 6 12, .turn 3 6 13, .turn 3 6 14, .turn 3 7 8, .turn 3 7 9, .turn 3 7 10,
  .turn 3 7 11, .turn 3 7 12, .turn 3 7 13, .turn 3 7 14, .turn 3 8 9, .turn 3 8 10, .turn 3 8 11,
  .turn 3 8 12, .turn 3 8 13, .turn 3 8 14, .turn 3 9 10, .turn 3 9 11, .turn 3 9 12, .turn 3 9 13,
  .turn 3 9 14, .turn 3 10 11, .turn 3 10 12, .turn 3 10 13, .turn 3 10 14, .turn 3 11 12, .turn 3 11 13,
  .turn 3 11 14, .turn 3 12 13, .turn 3 12 14, .turn 3 13 14, .turn 4 5 6, .turn 4 5 7, .turn 4 5 8,
  .turn 4 5 9, .turn 4 5 10, .turn 4 5 11, .turn 4 5 12, .turn 4 5 13, .turn 4 5 14, .turn 4 6 7,
  .turn 4 6 8, .turn 4 6 9, .turn 4 6 10, .turn 4 6 11, .turn 4 6 12, .turn 4 6 13, .turn 4 6 14,
  .turn 4 7 8, .turn 4 7 9, .turn 4 7 10, .turn 4 7 11, .turn 4 7 12, .turn 4 7 13, .turn 4 7 14,
  .turn 4 8 9, .turn 4 8 10, .turn 4 8 11, .turn 4 8 12, .turn 4 8 13, .turn 4 8 14, .turn 4 9 10,
  .turn 4 9 11, .turn 4 9 12, .turn 4 9 13, .turn 4 9 14, .turn 4 10 11, .turn 4 10 12, .turn 4 10 13,
  .turn 4 10 14, .turn 4 11 12, .turn 4 11 13, .turn 4 11 14, .turn 4 12 13, .turn 4 12 14, .turn 4 13 14,
  .turn 5 6 7, .turn 5 6 8, .turn 5 6 9, .turn 5 6 10, .turn 5 6 11, .turn 5 6 12, .turn 5 6 13,
  .turn 5 6 14, .turn 5 7 8, .turn 5 7 9, .turn 5 7 10, .turn 5 7 11, .turn 5 7 12, .turn 5 7 13,
  .turn 5 7 14, .turn 5 8 9, .turn 5 8 10, .turn 5 8 11, .turn 5 8 12, .turn 5 8 13, .turn 5 8 14,
  .turn 5 9 10, .turn 5 9 11, .turn 5 9 12, .turn 5 9 13, .turn 5 9 14, .turn 5 10 11, .turn 5 10 12,
  .turn 5 10 13, .turn 5 10 14, .turn 5 11 12, .turn 5 11 13, .turn 5 11 14, .turn 5 12 13, .turn 5 12 14,
  .turn 5 13 14, .turn 6 7 8, .turn 6 7 9, .turn 6 7 10, .turn 6 7 11, .turn 6 7 12, .turn 6 7 13,
  .turn 6 7 14, .turn 6 8 9, .turn 6 8 10, .turn 6 8 11, .turn 6 8 12, .turn 6 8 13, .turn 6 8 14,
  .turn 6 9 10, .turn 6 9 11, .turn 6 9 12, .turn 6 9 13, .turn 6 9 14, .turn 6 10 11, .turn 6 10 12,
  .turn 6 10 13, .turn 6 10 14, .turn 6 11 12, .turn 6 11 13, .turn 6 11 14, .turn 6 12 13, .turn 6 12 14,
  .turn 6 13 14, .turn 7 8 9, .turn 7 8 10, .turn 7 8 11, .turn 7 8 12, .turn 7 8 13, .turn 7 8 14,
  .turn 7 9 10, .turn 7 9 11, .turn 7 9 12, .turn 7 9 13, .turn 7 9 14, .turn 7 10 11, .turn 7 10 12,
  .turn 7 10 13, .turn 7 10 14, .turn 7 11 12, .turn 7 11 13, .turn 7 11 14, .turn 7 12 13, .turn 7 12 14,
  .turn 7 13 14, .turn 8 9 10, .turn 8 9 11, .turn 8 9 12, .turn 8 9 13, .turn 8 9 14, .turn 8 10 11,
  .turn 8 10 12, .turn 8 10 13, .turn 8 10 14, .turn 8 11 12, .turn 8 11 13, .turn 8 11 14, .turn 8 12 13,
  .turn 8 12 14, .turn 8 13 14, .turn 9 10 11, .turn 9 10 12, .turn 9 10 13, .turn 9 10 14, .turn 9 11 12,
  .turn 9 11 13, .turn 9 11 14, .turn 9 12 13, .turn 9 12 14, .turn 9 13 14, .turn 10 11 12, .turn 10 11 13,
  .turn 10 11 14, .turn 10 12 13, .turn 10 12 14, .turn 10 13 14, .turn 11 12 13, .turn 11 12 14, .turn 11 13 14,
  .turn 12 13 14, .flag 0 3, .flag 0 4, .flag 0 5, .flag 0 6, .flag 0 7, .flag 0 8,
  .flag 0 9, .flag 0 10, .flag 0 11, .flag 0 12, .flag 0 13, .flag 0 14, .flag 1 4,
  .flag 1 5, .flag 1 6, .flag 1 7, .flag 1 8, .flag 1 9, .flag 1 10, .flag 1 11,
  .flag 1 12, .flag 1 13, .flag 1 14, .flag 2 5, .flag 2 6, .flag 2 7, .flag 2 8,
  .flag 2 9, .flag 2 10, .flag 2 11, .flag 2 12, .flag 2 13, .flag 2 14, .flag 3 6,
  .flag 3 7, .flag 3 8, .flag 3 9, .flag 3 10, .flag 3 11, .flag 3 12, .flag 3 13,
  .flag 3 14, .flag 4 7, .flag 4 8, .flag 4 9, .flag 4 10, .flag 4 11, .flag 4 12,
  .flag 4 13, .flag 4 14, .flag 5 8, .flag 5 9, .flag 5 10, .flag 5 11, .flag 5 12,
  .flag 5 13, .flag 5 14, .flag 6 9, .flag 6 10, .flag 6 11, .flag 6 12, .flag 6 13,
  .flag 6 14, .flag 7 10, .flag 7 11, .flag 7 12, .flag 7 13, .flag 7 14, .flag 8 11,
  .flag 8 12, .flag 8 13, .flag 8 14, .flag 9 12, .flag 9 13, .flag 9 14, .flag 10 13,
  .flag 10 14, .flag 11 14]

private def turnId (a b c : Point) : Nat :=
  let beforeA := 455 - (15-a.val)*(14-a.val)*(13-a.val)/6
  let beforeB := (14-a.val)*(13-a.val)/2 - (15-b.val)*(14-b.val)/2
  beforeA + beforeB + (c.val-b.val)

private def flagId (a d : Point) : Nat :=
  456 + (78 - (12-a.val)*(13-a.val)/2) + (d.val-a.val-3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem turn_lookup : ∀ a b c : Point, a < b → b < c →
    entries[turnId a b c]? = some (.turn a b c) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem flag_lookup : ∀ a d : Point, a.val + 3 ≤ d.val →
    entries[flagId a d]? = some (.flag a d) := by decide

private def assignment (h : Coloring) (u : Flags) (i : Nat) : Bool :=
  match entries[i]? with
  | some (.turn a b c) => h a b c
  | some (.flag a d) => u a d
  | _ => false

set_option maxRecDepth 10000 in
private theorem read_turn (h : Coloring) (u : Flags) {a b c : Point}
    (hab : a < b) (hbc : b < c) : assignment h u (turnId a b c) = h a b c := by
  unfold assignment
  rw [turn_lookup a b c hab hbc]

set_option maxRecDepth 10000 in
private theorem read_flag (h : Coloring) (u : Flags) {a d : Point}
    (had : a.val + 3 ≤ d.val) : assignment h u (flagId a d) = u a d := by
  unfold assignment
  rw [flag_lookup a d had]

private def literal (i : Nat) (s : Bool) : Clause :=
  if s then ⟨1 <<< i, 0⟩ else ⟨0, 1 <<< i⟩

private def unite (c d : Clause) : Clause := ⟨c.pos ||| d.pos, c.neg ||| d.neg⟩

private def three (i j k : Nat) (s t u : Bool) : Clause :=
  unite (literal i s) (unite (literal j t) (literal k u))

private theorem literal_holds {v : Nat → Bool} {i : Nat} {s : Bool} (hs : v i = s) :
    (literal i s).Holds v := by
  cases s with
  | false => exact ⟨i, Or.inr ⟨by simp [literal, Nat.shiftLeft_eq], hs⟩⟩
  | true => exact ⟨i, Or.inl ⟨by simp [literal, Nat.shiftLeft_eq], hs⟩⟩

private theorem unite_holds {v : Nat → Bool} {c d : Clause} (w : c.Holds v ∨ d.Holds v) :
    (unite c d).Holds v := by
  rcases w with ⟨i, h⟩ | ⟨i, h⟩
  · refine ⟨i, ?_⟩
    rcases h with ⟨p, t⟩ | ⟨n, f⟩
    · exact Or.inl ⟨by simp [unite, Nat.testBit_or, p], t⟩
    · exact Or.inr ⟨by simp [unite, Nat.testBit_or, n], f⟩
  · refine ⟨i, ?_⟩
    rcases h with ⟨p, t⟩ | ⟨n, f⟩
    · exact Or.inl ⟨by simp [unite, Nat.testBit_or, p], t⟩
    · exact Or.inr ⟨by simp [unite, Nat.testBit_or, n], f⟩

private theorem three_holds {v : Nat → Bool} {i j k : Nat} {s t u : Bool}
    (w : v i = s ∨ v j = t ∨ v k = u) : (three i j k s t u).Holds v := by
  rcases w with a | b | c
  · exact unite_holds (Or.inl (literal_holds a))
  · exact unite_holds (Or.inr (unite_holds (Or.inl (literal_holds b))))
  · exact unite_holds (Or.inr (unite_holds (Or.inr (literal_holds c))))

private def quadRows (a b c d : Point) : List Clause :=
  let i := turnId a b c
  let j := turnId a b d
  let k := turnId a c d
  let l := turnId b c d
  let g := flagId a d
  [three i j k true false true, three i j k false true false,
   three i j l true false true, three i j l false true false,
   three i k l true false true, three i k l false true false,
   three j k l true false true, three j k l false true false,
   three i l g false false true, three i l g true true false]

private def quintRows (a b c d e : Point) : List Clause :=
  let i := turnId a b c
  let j := turnId b c d
  let k := turnId c d e
  [three i j k true true true, three i j k false false false]

private theorem quad_rows_hold {h : Coloring} {u : Flags} (H : Constraints h u)
    {a b c d : Point} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {cl : Clause} (hc : cl ∈ quadRows a b c d) : cl.Holds (assignment h u) := by
  obtain ⟨p₁, p₂, p₃, p₄, f₁, f₂⟩ := H.quad hab hbc hcd
  have abc := read_turn h u hab hbc
  have abd := read_turn h u hab (lt_trans hbc hcd)
  have acd := read_turn h u (lt_trans hab hbc) hcd
  have bcd := read_turn h u hbc hcd
  have flag := read_flag h u (a := a) (d := d) (by
    change a.val < b.val at hab
    change b.val < c.val at hbc
    change c.val < d.val at hcd
    omega)
  simp only [quadRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply three_holds <;> simp only [abc, abd, acd, bcd, flag] <;>
    first | exact p₁.1 | exact p₁.2 | exact p₂.1 | exact p₂.2 |
      exact p₃.1 | exact p₃.2 | exact p₄.1 | exact p₄.2 | exact f₁ | exact f₂

private theorem quint_rows_hold {h : Coloring} {u : Flags} (H : Constraints h u)
    {a b c d e : Point} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    {cl : Clause} (hc : cl ∈ quintRows a b c d e) : cl.Holds (assignment h u) := by
  have Q := H.quint hab hbc hcd hde
  have abc := read_turn h u hab hbc
  have bcd := read_turn h u hbc hcd
  have cde := read_turn h u hcd hde
  simp only [quintRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> apply three_holds <;> simp only [abc, bcd, cde] <;>
    first | exact Q.1 | exact Q.2

private def pointDigit (word shift : Nat) : Point :=
  ⟨((word >>> shift) % 16) % 15, Nat.mod_lt _ (by decide)⟩

private def rowPick : List Clause → Nat → Clause
  | [], _ => taut
  | c :: _, 0 => c
  | _ :: cs, k + 1 => rowPick cs k

private theorem rowPick_holds {v : Nat → Bool} (cs : List Clause)
    (hv : ∀ c ∈ cs, c.Holds v) (k : Nat) : (rowPick cs k).Holds v := by
  induction cs generalizing k with
  | nil => exact holds_taut v
  | cons c cs ih =>
    cases k with
    | zero => exact hv c (List.Mem.head _)
    | succ k => exact ih (fun x hx => hv x (List.Mem.tail _ hx)) k

private def safeQuad (w row : Nat) : Clause :=
  let a := pointDigit w 0
  let b := pointDigit w 4
  let c := pointDigit w 8
  let d := pointDigit w 12
  if a < b ∧ b < c ∧ c < d then rowPick (quadRows a b c d) row else taut

private def safeQuint (w row : Nat) : Clause :=
  let a := pointDigit w 0
  let b := pointDigit w 4
  let c := pointDigit w 8
  let d := pointDigit w 12
  let e := pointDigit w 16
  if a < b ∧ b < c ∧ c < d ∧ d < e then rowPick (quintRows a b c d e) row else taut

private theorem safeQuad_holds {h : Coloring} {u : Flags} (H : Constraints h u) (w k : Nat) :
    (safeQuad w k).Holds (assignment h u) := by
  simp only [safeQuad]
  split
  next hs => exact rowPick_holds _ (fun _ hc => quad_rows_hold H hs.1 hs.2.1 hs.2.2 hc) k
  next => exact holds_taut _

private theorem safeQuint_holds {h : Coloring} {u : Flags} (H : Constraints h u) (w k : Nat) :
    (safeQuint w k).Holds (assignment h u) := by
  simp only [safeQuint]
  split
  next hs => exact rowPick_holds _ (fun _ hc => quint_rows_hold H hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hc) k
  next => exact holds_taut _

private def binomialTable : Nat := 0x3e916c05b00e0012cb11e04e00d0011ef0dc04200c00114a0a503700b0010d207802d00a00107e05402400900104603801c00800102302301500700100f01400f00600100500a00a005001001004006004001000001003003001000000001002001000000000001001000000000000001

private def orderedTuple : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, k, rank =>
    if k = 0 then 0 else
      let count := (binomialTable >>> (12*(5*n + (k-1)))) % 4096
      if rank < count then (14-n) + ((orderedTuple n (k-1) rank) <<< 4)
      else orderedTuple n k (rank-count)

def indexClause (i : Nat) : Clause :=
  if i = 0 then taut
  else if i ≤ 13650 then safeQuad (orderedTuple 15 4 ((i-1)/10)) ((i-1)%10)
  else if i ≤ 19656 then safeQuint (orderedTuple 15 5 ((i-13651)/2)) ((i-13651)%2)
  else if i = 19657 then literal 1 true else taut

theorem indexClause_holds {h : Coloring} {u : Flags} (H : Constraints h u)
    (firstColor : h 0 1 2 = true) (i : Nat) : (indexClause i).Holds (assignment h u) := by
  unfold indexClause
  split
  next => exact holds_taut _
  next =>
    split
    next => exact safeQuad_holds H _ _
    next =>
      split
      next => exact safeQuint_holds H _ _
      next =>
        split
        next =>
          apply literal_holds
          calc assignment h u 1 = h 0 1 2 := read_turn h u (a := 0) (b := 1) (c := 2) (by decide) (by decide)
               _ = true := firstColor
        next => exact holds_taut _

end Fleet107

namespace Fleet107

/-- The table stores a 16-bit clause identifier at each position. -/
def dictAt (d : Array Nat) (k : Nat) : Nat :=
  (d[0]?.getD 0 >>> (16 * k)) % 65536

/-- All four tags end in a bounded clause index and consume at least nine bits. -/
def parentWord (d : Array Nat) (x : Nat) : Nat × Nat :=
  if x % 2 = 0 then (dictAt d (320 + (x >>> 1) % 2048), x >>> 12)
  else if x % 4 = 1 then ((x >>> 2) % 32768, x >>> 17)
  else if x % 8 = 3 then (dictAt d ((x >>> 3) % 64), x >>> 9)
  else (dictAt d (64 + (x >>> 3) % 256), x >>> 11)

def numParents (d : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x =>
    if x ≤ 1 then [] else
      let (i, rest) := parentWord d x
      i :: numParents d k rest

def numWeak : Nat → Nat → Clause → Clause × Nat
  | 0, x, c => (c, x)
  | k+1, x, c =>
    let t := x % 2048
    let bit := (1 : Nat) <<< (t / 2)
    let c' : Clause := if t % 2 = 0 then ⟨c.pos ||| bit, c.neg⟩ else ⟨c.pos, c.neg ||| bit⟩
    numWeak k (x >>> 11) c'

def numStep (d : Array Nat) (x : Nat) : Step :=
  let (weak, rest) := numWeak (x % 16) (x >>> 4) empty
  let p := numParents d 256 rest
  ⟨p.headD 0, p.tail, weak⟩

end Fleet107

namespace Fleet107

private inductive Rack where
  | leaf (c : Clause)
  | node (half : Nat) (lo hi : Rack)

private def rackRead : Rack → Nat → Clause
  | .leaf c, _ => c
  | .node half lo hi, i => if i < half then rackRead lo i else rackRead hi (i - half)

private def rackGood (v : Nat → Bool) : Rack → Prop
  | .leaf c => c.Holds v
  | .node _ lo hi => rackGood v lo ∧ rackGood v hi

private theorem rackRead_sound {v} (t : Rack) (h : rackGood v t) (i : Nat) :
    (rackRead t i).Holds v := by
  induction t generalizing i with
  | leaf => exact h
  | node half lo hi il ir =>
    by_cases e : i < half
    · simpa [rackRead, e] using il h.1 i
    · simpa [rackRead, e] using ir h.2 (i - half)

private def growRack : Nat → Nat → Nat → Rack
  | 0, first, m => .leaf (if m % 2 = 0 then taut else indexClause first)
  | k + 1, first, m =>
    if m = 0 then .leaf taut else
      let half := 1 <<< k
      .node half (growRack k first (m % (1 <<< half)))
        (growRack k (first + half) (m >>> half))

private theorem growRack_sound {v} (h : ∀ j, (indexClause j).Holds v) (k first m : Nat) :
    rackGood v (growRack k first m) := by
  induction k generalizing first m with
  | zero =>
    change (if m % 2 = 0 then taut else indexClause first).Holds v
    split
    · exact holds_taut v
    · exact h first
  | succ k ih =>
    simp only [growRack]
    split
    · exact holds_taut v
    · exact ⟨ih _ _, ih _ _⟩

private structure CertifiedRack where
  value : Rack
  sound : ∀ v, (∀ j, (indexClause j).Holds v) → rackGood v value

private def makeRack (first mask : Nat) (t : {r : Rack // r = growRack 9 first mask}) :
    CertifiedRack := ⟨t.val, fun _ h => t.property.symm ▸ growRack_sound h 9 first mask⟩

private def blankRack : CertifiedRack := ⟨.leaf taut, fun v _ => holds_taut v⟩

private def joinRack (half : Nat) (lo hi : CertifiedRack) : CertifiedRack :=
  ⟨.node half lo.value hi.value, fun v h => ⟨lo.sound v h, hi.sound v h⟩⟩

set_option maxHeartbeats 0 in
private def rack0 := makeRack 0 0x2000000000000002048060000000000000020080200800000000000000802008020084000000000000080a0182608d2c0a000000000000200802109025495054 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack1 := makeRack 512 0x100e190280000000000010240900c1305000000000000100401094156f41e0000000000000000000000000000000000000000000000000000000000000000000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack2 := makeRack 1024 0x4018160106c0e00000000000000000000000000000000000000000000000000000000000000001004000000000000004010040000000000010040 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack3 := makeRack 1536 0x44010060184000000000000000000000000000000000000000000000000006000000000000000008000000000000110041181000000010000180401856100 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack4 := makeRack 2048 0x2000032000000000008004118061800000000000000000000000000000000000800000000000001800000000002201002000000000008006198260000000000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack5 := makeRack 2560 0x80000000000040102200000000000000000000000000000000000018000000000000000000000000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack6 := makeRack 3072 0x2000000000000000000000000000000000000000000000000000000000000018040000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack7 := makeRack 3584 0x40902c0200000000010240b02c0a00000004010240b0acab22800000000040102c0b22cae6b80000000004010041b0842e7f9ae00000000000000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack8 := makeRack 4096 0x18060b8000000400006018be0980800002000020993613c735e00000000000020192a2ad69de000000000000000000000000000001004000000000000004090 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack9 := makeRack 4608 0x80201800000041000209a260800000040098063b82600000000000802208afe28a80000000000000000000000000000002000060000000000018060000001000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack10 := makeRack 5120 0x8000000000006098000000000026008228800000040088260986698000000000000000000000000000000800008000000000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack11 := makeRack 5632 0x40000000000000061000000000008060000000000000000000000002000000002001800000000000201800000000000200c22080000000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack12 := makeRack 6144 0xf47ddf77dd9fe0000080743d9fd7fdff67f9fe00000000000000000000000000000000000000000000000000000000000000400000000000000000000000000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack13 := makeRack 6656 0x57d5f5e0000190241fa7f5fdffe7f800000000000180000006018000000601806000000180711c47520000180701d075dd400000601d0743d575df5800002019 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack14 := makeRack 7168 0xd8755d500000601d777dddf580000188711d4f77ddf5e000000000000600000018260000001806018000000609d0755d400000601d2731d573800001907c3d77 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack15 := makeRack 7680 0x826099a70000000000000040000001886000000188601c200000609907c1d40010060992751d47da00000000000060000001806000040180601dd00000649 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack16 := makeRack 8192 0xe000000000000000000000020000000000000020000200c460000000000000060000001887000000180611800000000000221800000063180000006018863800 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack17 := makeRack 8704 0x601f97b9fffff7f800000000000180000006018000000601806000000180681bcf8c0000180681ea7ffef80000621a86a1ebffe7f8000060188625bf7feff9f (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack18 := makeRack 9216 0x65181000006758462c0000180619bf7fc00001816f9b97ffff8000000000001800008060180000006e18868800001826f1ede9e00001827a3bfeffff8000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack19 := makeRack 9728 0x40000401850000869db5000000000000183020006158300000615857900000000001006180000191614000218d671a6000006519c63da70000000000001820 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack20 := makeRack 10240 0x7fbfeffe7f800002000000188001006a18000100679847700022190647f3ffe0024190773ffefe7f80000621acef5ff9fe7f8000000000000000000800186000 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack21 := makeRack 10752 0xf878018875f8f7fe000018000180656086018bf7a00641ffefdf6000806f99efffff0000060000601830018067f8c841907ff9fefc0060199649bdffa00001dc (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack22 := makeRack 11264 0x2c018063fdda018865fdfffe00641dff67ff9fe006018bee7dfdfe7f80000000000000860000401a60000062008601a78418065faf0000060000601878618077 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack23 := makeRack 11776 0x1807e180711f7e019c7fffee01807e1c0661fff2182fffffe01907ffffffe00401b8001c87fe00641ffff780601fffffff801907f7ffffeff8000060080601e (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack24 := makeRack 12288 0xffe09987ffffe01807e190641ffec1d07ffffe019d7ffff9fe0040180601807f780641ffffc086419fefe7fc41c063fc79fe7fe018060182601807c180641e6e (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack25 := makeRack 12800 0x9ff80601806a180621f8641d97ff80601f8f21fa7ff807e3ff9ff80601a86218077fb8781fb9f388611ff9fe7fe018060180601d86e180621ffe01e07e980649 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack26 := makeRack 13312 0xe0fff81fff8010504415415505550555415554055551f07e1e0791fffe7e1b83ff80fe07fef13f9ff907618877b817a9f9f21affff80601f8661b49ffb87d7ff (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack27 := makeRack 13824 0xe002080681f817e057e07ff81fff8000000000000000000000420000800000c003a02a8400104013e1ff84ff840800661be0ff83ff81ffe000001a81f83fe0ff (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack28 := makeRack 14336 0xd781fc08c3e1787f87fe177e000161f81f817c07f6057f8000000000800020080008c6d02a8000393e07607f800970761fe07f857f8200005e1fe1df81ff815f (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack29 := makeRack 14848 0x10000102800a0821c0d035015402004188000800c000640380a0320021c0d037817e000063585f817e0d7e00100000040000e54000008640040001c150 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack30 := makeRack 15360 0xa0aaa0a28a2a8aa82aa0aaa0aae808aa8aa02a0aa82aa82aaa0aaaa00000000002000000000000208112001000000000800808400008600102a1420200018002 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack31 := makeRack 15872 0x8001383e1821e5e91f860828aa0ae5ff8218f97e1fe1ff82ff8a00782e0be1ef83ff80ffe200a80a2aa0aaaa2a82abbaaa2aa0826abe8aa8aaa08aaa2aaaa8aa (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack32 := makeRack 16384 0x2878fe28a0a1a86f808a0022078e3a387e1a21e0f82f8208f83a0fe0af808200a8878a88b87e1a20a3f87f8aa8282e0fe0ff8208286e0fa1bf86ff8002000003 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack33 := makeRack 16896 0x21925875e157df7f875d7d7f5fe1065f5f97f9ffe1075e5f97f97fe1ffe0071f1f85f95fe1ffe07ff8000000040000000000010418014980080020020060078a (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack34 := makeRack 17408 0xb45b55e5d65e7f8679f97e7fe977bf7ff5e5f75f7f875df9ff7fe7565e7f9ff97fe823a65865e1d65f7f84f979fe5fe51e5e5fd7f97fe1567e7f9ff97fe17fe0 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack35 := makeRack 17920 0xfff7f97ffffffffe39efe7fdff97ff061d75df7e5ffff7f9679fdfe7fe38f3e7f8ff87fe18e3e7faff8ffe1ffe80e1440c1465e65b7c0471d75d7879d7dfe015 (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack36 := makeRack 18432 0x867bf9fffffdffffffffe7ffffff97fbf9ffffe19effff9ff97fff5f5d75f5d7fd77dff5d77df7dfd7fdfdffff5ff7ff5f7ff7f7f8ef9f9fe7ffbf7ffffffe7f (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack37 := makeRack 18944 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff87f9fbfefffffffffffffffffffffffffffffffffffffffffffffffffffffff (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxHeartbeats 0 in
private def rack38 := makeRack 19456 0x3ffffffffffffffffffffffffffffffffffffffffffffffffff (by
  apply Subtype.mk
  conv => rhs; reduce)

private def bank := (joinRack 16384 (joinRack 8192 (joinRack 4096 (joinRack 2048 (joinRack 1024 (joinRack 512 rack0 rack1) (joinRack 512 rack2 rack3)) (joinRack 1024 (joinRack 512 rack4 rack5) (joinRack 512 rack6 rack7))) (joinRack 2048 (joinRack 1024 (joinRack 512 rack8 rack9) (joinRack 512 rack10 rack11)) (joinRack 1024 (joinRack 512 rack12 rack13) (joinRack 512 rack14 rack15)))) (joinRack 4096 (joinRack 2048 (joinRack 1024 (joinRack 512 rack16 rack17) (joinRack 512 rack18 rack19)) (joinRack 1024 (joinRack 512 rack20 rack21) (joinRack 512 rack22 rack23))) (joinRack 2048 (joinRack 1024 (joinRack 512 rack24 rack25) (joinRack 512 rack26 rack27)) (joinRack 1024 (joinRack 512 rack28 rack29) (joinRack 512 rack30 rack31))))) (joinRack 8192 (joinRack 4096 (joinRack 2048 (joinRack 1024 (joinRack 512 rack32 rack33) (joinRack 512 rack34 rack35)) (joinRack 1024 (joinRack 512 rack36 rack37) (joinRack 512 rack38 blankRack))) blankRack) blankRack))
private def cachedOriginal (i : Nat) := rackRead bank.value i
private theorem cachedOriginal_sound {v} (h : ∀ j, (indexClause j).Holds v) (i : Nat) :
    (cachedOriginal i).Holds v := rackRead_sound _ (bank.sound v h) _

private def AllRows (v : Nat → Bool) (rs : List Clause) := ∀ c ∈ rs, c.Holds v

private structure Archive where
  nextId : Nat
  read : Nat → Clause
  sound : ∀ v, (∀ j, (indexClause j).Holds v) → ∀ i, (read i).Holds v

private def archive0 : Archive := ⟨19658, cachedOriginal, fun _ h => cachedOriginal_sound h⟩

private def archiveRead (a : Archive) (n : Nat) (rs : List Clause) (i : Nat) :=
  if i < 19658 then cachedOriginal i else if i < a.nextId then a.read i else rowPick rs (n - 1 - i)

private theorem archiveRead_holds {v} (a : Archive) (n : Nat) (rs : List Clause)
    (h : (∀ j, (indexClause j).Holds v)) (hr : AllRows v rs) (i : Nat) : (archiveRead a n rs i).Holds v := by
  unfold archiveRead
  split
  · exact cachedOriginal_sound h i
  · split
    · exact a.sound v h i
    · exact rowPick_holds rs hr _

private def rowParents (get : Nat → Clause) : List Nat → Clause → Clause
  | [], c => c
  | i :: is, c => rowParents get is (c.resolve (get i))

private theorem rowParents_holds {v} {get : Nat → Clause} (hg : ∀ i, (get i).Holds v)
    (is : List Nat) (c : Clause) (hc : c.Holds v) : (rowParents get is c).Holds v := by
  induction is generalizing c with
  | nil => exact hc
  | cons i is ih => exact ih _ (Clause.holds_resolve hc (hg i))

private def deriveRow (get : Nat → Clause) (s : Step) : Clause :=
  (rowParents get s.rest (get s.first)).both s.weaken

private theorem deriveRow_holds {v} {get : Nat → Clause} (hg : ∀ i, (get i).Holds v)
    (s : Step) : (deriveRow get s).Holds v :=
  Clause.holds_both_left _ (rowParents_holds hg _ _ (hg s.first))

private def batchRows (d : Array Nat) (a : Archive) : List Nat → Nat → List Clause → List Clause
  | [], _, rs => rs
  | x :: xs, n, rs =>
    batchRows d a xs (n + 1) (deriveRow (archiveRead a n rs) (numStep d x) :: rs)

private theorem batchRows_hold {v} (d : Array Nat) (a : Archive) (h : (∀ j, (indexClause j).Holds v))
    (xs : List Nat) (n : Nat) (rs : List Clause) (hr : AllRows v rs) :
    AllRows v (batchRows d a xs n rs) := by
  induction xs generalizing n rs with
  | nil => exact hr
  | cons x xs ih =>
    apply ih
    intro c hc
    rcases List.mem_cons.mp hc with eq | old
    · subst c
      exact deriveRow_holds (archiveRead_holds a n rs h hr) _
    · exact hr c old

private def extendArchive (d : Array Nat) (a : Archive) (n : Nat) (xs : List Nat)
    (rows : { rs : List Clause // rs = batchRows d a xs a.nextId [] }) : Archive where
  nextId := n
  read := archiveRead a n rows.val
  sound := by
    intro v h i
    apply archiveRead_holds a _ _ h
    rw [rows.property]
    apply batchRows_hold d a h
    intro c hc
    cases hc

end Fleet107
namespace Fleet107

def parentDictionary : Array Nat := #[
0x339833533179315230dc30a72d292cbd2c642bac287c27b4274b24f423e5220220441f541dce1dc41cf11c46198312330e43099207e406685e4c5aed58545790513b4ede4c3e4c3d4c1d4c014bf54bf04bc74bac4b914b7d4b6a4b554aaf4a844a814a6e4a4748e04894486e485e47c7475c473846ea454343dd439c41d740a73e4939b13822381237b8369f35b2353034be344133f7338632b0323a323931e0309830652ec22e7b2e452d782d702d672d652d302ca62c882b982b972a2328c9258923f9238c22d722872229220421ff21fd1dba1d68199f19960f6f0f15016700065e3f5a9f59e357fc574952f9525450ae50414c7d4c5d4c534c104bf64bab4ae448b4481e47e047da4782476f471f46c64640463445a0449b4456435240a93f0d3d7f396c395c394c387637fe37b6364a3645361d360e3602352f347b341b34033371322830ca307230662fab2f492e222d682d2f2d2a28cb28bf271926512539241822691daa1d501cc91cbf1bc21aa419e819e019d61969137310d4100e5f2459295320505b4f804c0a4bfd4bb24b564af1490148a1488d4881483547c8479e479046f546b145da4533450a449d44624444432e40473fed3f8f3f833f383d43395a386a3810380034c1342434203402333d32f032ac32a2326d30a430972f572e372d4f2d262d222b0b29dd28c4269723d123c122b02212206c1dae1c661c3c1c0c1a4613b90622037e60c35b265a85554852c64d874cfb4cc04c9a4c784c774c2a4c094c044b844b4f4ab04a8d48f048c7485f4856483647c546f646e745e045cb4563450944db436142d33fb93f4b3d7537a4366b365d365b35dd3520347c3439340433773278321a30c92edf2ec12e412c81280e26bf236e20a71c8d1bf61ba21b961ac119c9196f540e4f4d4cb04c644c1e4b3f4ac44a434a1849db49d9498a495a48ba48ab487a486d485d4850484a48124755462c462045bc45b545a9458945344511448a446b437743043f8d3ef3352834933475343a337933783358335732ce326e326330da306b2f122f0c2e382cbe2c422bd32b1529e5287b254e222d22001f4a1bee1bec1b9b1b9819db198419731229007b616e5bc1580a55bc51ce4ef34edf4e4b4b894a4a4936487b4868486748654847481d471e46fe46f446af45cc45ac458f458a4561455b44cd4495446742f242d142c64071406f3f553eff3e73396a366935f035df35de35db34d934403395333432e631fe31fd3139310f2fca2fc92f582ee02d3b2d252c2e2bc92bab29e928d228952530221f22151e271cd31bc510d00f2100b353f6524f4f954f454c7e4c4b4c294a484941483347fe479b4770470845ca45b645b4453943023fe13f013ef53daf39a23858365836573611360035d7351b3515350b34f8349433f633ad3339324f324631ec2e432c6a2bfb2a2529fd290e288526dd23f022af220a22081a9a0ee2034801535dba4c8b4a884a584a3e49c749a848934824472846ce469f464645fa453d44fa44b3445d4451441c4409431e402b3e3d394a36673647352234ee349e341133cc31db2fda2f752e4a2e492da92b8e2a2628d126b52647252f23d2221921fe1f0e1c971a8f1a49197a03e8618551554e2c4b834a834a574a5249f3493548ea48604849483d4804478d47634746471d46b2463f460e45ee45ad45454384436442fa42eb42df4029360f350c34f7348a3489341c33f93394328b327731fa300c2e7c2e3c2daa2d772c822af82a0828c2287427b0265c2238221a1fd61e631c02162f13eb0e7403fc015d51584f924c374c0f4c024a5e4a4449c149b6493348ce479c46a244874454439a3ee03dd93dbd3d6136013500346b346033c233c131eb317330b830b630a32fac2f112d452d3c2c412a0728a0288b25bb24d61fd51f721e591c831a4a151711b1606d5ceb4ca24c914c834b3a4b394a6c49bc493448e6481147ed477c476447484737471c4713470046ad4590457744b9434c431b3f393ee33ddb3d9d351f34da342333723331329831f9318730f230f12ef32e3a2d6a2c242c232a4329ea290d28c522881d6a1d5e1c5c1b9e14d10e4456314b144ad64a5d4a5148e848cd48ac4874479a470646c846bd46004583450544bb44914480441e43a1433a3edd36593603347f344433cb3354333a32e5328c328231dc31a53188315f30b730a62fd92f0f2e852c602b0c287927ba257f242224212417241522f6222320121c5b1c1f19f619cc19724db14caa4bcb4a8a4a504a2049f9491648d3483147ee47504745463a4532450844194342404540393edf3e0535f33430342f340133f8335b330331d8316030dd3083302a2e542d332b012abc29fe29a32543247b243522cd22921cfc1c151b8c1a2b11f70e47061861584b404aac4940493f48c0487c483447c447bb47b5476245ae452f44dc43bf3fb73f7f35e135dc3516348033fa339332453150314c30a530292fb22c6928aa2594258a23db2273226a1f7b1ec81e001a901a85199c0f0b0ea84e3e4b464a934a1249da48d948bf47cf47c3473246f346be45aa44a4437c3ef13eb73e9b3dc735d934ed34c23333314f311030062d6b2d502bca2b3d2a3a29a4292b2896287a230a22740f3c05c803f2613d4ca94a494a384a114888484047fd47d147c647a7472946bb44604423437042c33ee13e9935ff34b234a8349d346c341233ae333f32fa328130b530842fa82e862d692b1629222575243622ce227d220c1df61bb20eb356b053ca4cb84a894a2649c849a2496a495f4954480c47b045e845d245c2457544253f57344333d6329c31d73174314b30de2f102d822c052bdd28ef268e1e0a1db01bb819f919f007d0004559bc4a6b4a654a3249f4496c493e483e482347ef470d46db45e6457e454c453c44ce44c8444843a4432742c13f493f3b335e330432db32be32bd329d2f762f442f1c2f1b2e5d2d8b2b6528e528c1288c271a264823dc2314227e1fe91d561ae0198107da05b405aa4b804b5a4a664a0149e44984496b48fc4727459d451c42d63dc935ef35a634a73367334a329932362ef42ed52e042d462bde2b6f2af72a7628dc2652243f242b23e623c5234622b922421f401a3f19951988060e03a2010d54484caf4aab4a1e4a1749e549b548f648a2486647f847f047a64761440743e0432c3e7135ee351c34b130052fee2fd02e532e3b2ddb2db42bd42b022986266622ba2224150d0fd2516a4a8e49694908480b47ae47a546e546d546bc459e4578447443de43ae431942e43ea13368334932dc329b329a313e2eb72d8c2bfc2b8d2a442a3029f428c3268325e4257625582544245e245d2313213d20e320111f031e321e311d551ca21c521a7b1a354ca14b444af049ee49d74992494a47df47af478e472a46ff4442440c4398437a437842f840373646360d35ec34e1335d3332317d30692ead2e422d812b3e28db25ed1f7c1c3e1b92198c11e34a944a3149eb49d84994494c48da4842481847a845c74522450644b444854428441742f042dd40273f473dd135b03543340033ea300b2f252e032db32a6c2a6129212724247124671f041e821c981bbb19d81982196a001d4ab34a0349a1485b47d0474d474746b045f4455a452844d04494447a439543333e3b3e113dd335eb34bd33e933d5329632093123306c2e5e2d6c2a6229f3291828e626c025c5253a2300222e21471f3f1c511bed1bcf1b911b90197013a511ed10044b8a4ad84a4f4a0249244848478944f93f813eb53e973e853e7b3e5b3e593d6b35fd35f1354e331732f932ab319b31242f8a2f4e2f432ed62eae2ddc2a2f28f02756274c24ae2472201b1f711f171e3c1e3b1dff1b9a1a2c19dc4aba4ab24a3748794809473d473046e64584455c44af43c443a63e6f3790347633e033a433a3334033182fcf2b332a75268425ee25bc25b122c320d920b11fdf1ec71e5a196b16250f8c00f95dd84b434b134b0e4af54aa04a9a4a784a0c480347e54799471b456a449643c24382434a42c442bd42bb3e473e2333ff31a6313c308d2e462b342a9e2a6b2a3924cc2364230922d81f0d1d7d1c471bf719ce197e13af10df0f174e954ba84b904b864a254a1f49ed49e349b0499149594922488747f747d245c84512436243383ea33e793dcf3d5f3544325a323c31e230e730682fa72f892f262e8f2de52d212b48298526b6258024d524cb23321da61ad6135511390eba038e00ef52244cc24bd24bcf4ad74a0a49d548324817480a473146fc46f146c744aa43c03d5334e034c02de62c06260b22c41c651c3d1c0b1a860320001800025fac4c994c0c4be64b8f4ab14a2c49e6499c492c491047f5478a470746fd44bc44b243cc433542fc3eef3e7d358833df339a339932b4317e313d31062b662917272e233c1d601cf21ca11c8e1c481b9d19de1992135f11930f0d4cb74c0b4bcd4acd4ac74a994974495247d9474f46c546c44530445243a23e213d313648345c337b30c02fb12f6c2f4d24a4242c234520431ed11ba8136903984ac04abf4a7e4a724a0b4902475b47434726457645033e8332b33295320a2eb82b702abb1edb1d5f1cd41cca1bf81a4001034b544a45493d490e47d8469d446c43ac431742cf3df535ed345f310525b21deb05be008b4bd04ac84ab94aa64a04492a474e46f246cd46a0456243443e533e4f3235308e2e392a942872249a204d1f491ebe19ec14c714bd10f34bc34ba74ace4a8c4a7d49bb4993497e4976470546b9446a436b323b30e82fed2b47287625c61f211d1a0e6a03844b084aea49834973494b47ce469b45524546451044f644f5436e435d3dbb34c434bf34bc319c2dbe24401bb11bae1b1219ef1974130f11576103566d4c574be54be04b684b2e4ad54ab44a634a0947d747a44798472f453a449e44924472445e444d43ca3e19354d345b320031ff31b925e3246823fa1d691c0119e6549f4b964ad049ae4948453e441844053f3734c330bf2d2e2d24297c292c1dec1c841ba41b3a4bd14b614b0047ad44ba44323e513e3935ae26981a7c19e261025f9259214cc14b5f4b534b224b1c4a644a464968493147eb46cf455845574488435f357631562f6b2a9d24ad24a31f9a1ebd1e641dc31ac21a3619e5033e4c9d4c344bae4b7f4aff4acf4a2b49894951485c47f64514441a33b831ba313b2a93297b247c236d236320bb196c00a954c24aa549af49ad491c443442cd3e45337c32592dbd295e294922f5198b11a70f144bbc4bb64b674a9f4a8b49e24564443a33b731552954294a238b1df54a7149ec445b443c306a1e281d870fc85b694bb04b744b60499b472546ab4396431c321e1da411434c5b4bd94baf4b6e4b5949a7493247cd452d4340432a42bf2e9022ff1daf19664bc44b4e4aef492e4797478c44b03e0f3dad3d5d0ed84c584b2d4afe4afd4a1d471946ae4699452e451a44f835da352134fd33f4295d00954c1c4c154b3449e147c247a3444f321d31e12d2d2499233b1ba71acc119d4b454b2147ec478b4468443044081db91d7310e9032a4c424bcc4bbb4a7749d6499a497247c1474446fb4570440a1f531b580e454bdf4bce4b7a4b1b4ad446ba3d9b35624c7a4bed4bda4b6244f73e031da519674b884b87497b497546b72d2c295351d34c334b0d497c492d449c359834fe34df1cc00e3f50904cbb4b85497d496746e145443e6d3e1b3d693d5135262d201e09009f4999495349494486441542ee30671ee54b054ae0471a442644061b080fbe0ea94b954b4c4b4b4b3346c344243e171dcd1afe114d500a4c3c4c274ac546ac20250e5603344c224bd84b4d4b2849ff28751ff30f32003b4c5c4bc946e3469e3dc52d2b23314c9e4bca4b9c42c235a41d5453674c794c474c3b46e21b3019d40e604bad3d4f34bb0e3b4b074325130512fb4c884c5a4ba24afc499046e445044bec4bd74bb54336431a4c9c4ae2498f469a444e35d84c874c504b6d4b1a4b06436c42d44c8e4c4f4ae7494746a93db94c8d4c68493b44503d5b4c734c134ae94ade4ac60f1e4c9b4c4e4c484c124c114c0628710ec44c164b194ad346ef46b843153e014cbe4c954c674c41497142ec19684cb44cac4c594b414ae84ae13df33d2f19ca0f824ca64b79435e3d4135a24c00469c432835744cc54adf3dab0ece000e493c43604c964c394c143e432d234bf44b7344163e3500274a00492f42c00f784c3a4c284bc2493042e24c624c564c554b2746f04c814c050f6e4c614ad14cb34c744c6d4c4d4bff42e03e37306d196549662d1f4cbc4ca54bee4ba14afb4c214bf33d4d359633f35f234c1b4965445c42d24fa64ad2306e4c824c2e431835600f284c2d4beb4bc143344cc64cb94cab4c804c934cbd4cba4cb14ca03dc34add3d3b00044cc442de4c9f3def3d2d4bfa3d29352550ce3d994b9b4c7f4c6e4bf942ce42be3df135944c9442bc4cb23d9735a000314b420e493da94cc335863dff3d4b355e46aa42d03db73d3d355c431635723d3f3d393d2b4cc73e0b3e0d43263d273d93355a3d953da73d253db535923570356e35844cc835823da5358060b135905d7a356c35583dfd356a3ded357e3554600f54fc35564cc9]

def stepBlock0 : List Nat := [
0x2fd717eb0bf5657a5b2e8d2fee75d6a8c8577ed8e6a2004ca44c11a9dac0818534fae186a5cf1a45d50,
0x40733290110b9c55ce1a7d432d2691b9a6f4eb4956c486c8c13df04698fb9cb43b1fb33c370e0,
0x101dcd49a45c39da94d85826ab57c009b0,
0x101d570595970c3d9450ced2d3e57ea0a7e1cc3ab9bc2df83b66f533317386c4306b06174ea84b92a00695a22988e0f93500,
0x1a0e2b4e6d1978dc40,
0xc03a4831cda2a3391d4eee210e5e2f6060166509ef448c52ddd85f4de8d87dfd00,
0x101c8015236af5b568e29e31acb45b80d4de3a448d9bf2e667b11cb9cdb2010671669f63481db0fa8f3dc32fd0345eb7a2048632231949cc699f0d99c22558c3a9e20,
0x20305d684ccd6667333418cf26915c9e8d94bc0760c039b454673bdc830ad09183b9c00bab4d2f7a91b491cb1acb5d39eb6a9dcd0,
0x80e665a8d832cd1dd692ab4695a332608bda9e706998cc84655b3f74800e7790ae2d121c6ff350e32e59597c2f1090cd99a2831b619fa7d4d7c90,
0x199a4a3648055339a42bd84d5190af2e9940068d281f4225620,
0x80e669b332d7384cba34bfb54642ba0000768c8caaa66193bc140c7f971c40b63a8e031cd22e6c953edb4cc0de87f1e450,
0x9bf01332732e43625414f5194a661094063751fe062b5da3223010,
0x203738cb9c45ce12e70199a8e4a0073045e969601b1456965d1a5ffc00fa85fa0daa3215ea3a3706369f025a66a6b7459466ba652367caf266abd10e6c9fa4d8e11d5b0f2919a8d9fb37a81824b121f70c56a6f08a409b203567c5f4c90900f13a8da2d6b4644810c74a2745598eb3d30bc0,
0x20752385c8e1d50,
0x40617c8497d22678968e231080ce9f00699aea571c268128556e829087db059fa22fd78d6bb5352c9af68d490f10b14cedc8834700a218eb2274701ab67c29e1167b47712a0,
0x9b00376ad7a022751b45ad68c843e68d3dd8b820fc2f1af38f2,
0x2fc8381eb8274c0810,
0x406e2c18497e9cbf4c5fa52ce5df6e1f0974caa73ea065eaa8454b4512b78e54c867518c3818da739924ad367725a4cd862ca3028dd42cc15418ad2640938888445822738e3b97650bc40536813932e8ef844cf9336550ebae99d15dab59499b4e3f6f22a1f7327b407e178240c9419363340,
0x21a1ab7da8aebfc0,
0x101857a8e8df2795f22c01f5982ab14cdb4df80986099707c146624250294d4dd42089325e34e43f9008014e99d33711b69194d00d72f9570a6643614f0,
0xc8e59f9a86240,
0x5cdc2e6e95507f25710ca865d926ab089daa3d8b7dcbeedd5a89c9e6e240,
0x15b4e84e1b24cdf61523edaf1075d509170af4a8097354b9ac6ba9d9baba5202beed50c89c9f00,
0xabd24fa84abc3ae38209c88e0f60a2e1bc731b1ce2373a33691,
0x1667091f70d20da82920355366cc29a8202140,
0x20385486278883899c283539a651e02674170415f3721cce26d71e294f22ca999454c1f0afa5421429e534999cbd5a1572,
0xbb237f0defe5c31ca19439c21426429a4145360,
0xb338472b8673843c4c81448292035ac2536558e009aa0,
0x101ff31b6317067bd6068d2f40767ccde53c95486181bba08866b67404ce75923431e7059a2e0ee7e0c9c04ce05a7a3e344a8460053b99c6b9b85cda2be10bc7378ae6e0fe67238459a133951126152ca706a20289a0190a385ccd08524d8a68480b520e2,
0x21bffd2059b6403ab5c220a294e0d8d59d03f6801206428c9b19a2ec1,
0x2037370b9b65cda220ce2d2da58a96b4f26ac9f53c51cda1818dbcde673aa6ccce11cae19ce20a13237c1,
0x2c6d33850a281c0,
0x80e7b173c35bc7281689dc34836ce41ce20a42b29b15fe6ee8c2b46e49006099d2df93ff2da654796f15b1,
0x101bff286f41c147a970,
0x203b7f09cd3e8fa45b6c998a9b9e5f2631aea1e3690e4d9b57a936d5496550509116949be6df272a390af95a2df8fbac8577d7cceb58db343aea08dac3ed0,
0xa4f68057a22a4ac0,
0x1019678c66b4c2899bcced66762ea4d7fe7536cceb633a8f946f5eb1897cce80d21a24c4e51f1b4afbda2df70c90aac9ba4a7d2a16a1,
0x407d1e6742cfd6fdd5420b91f33a90f692f09c16e647b5814d34cee66d1cd32674108c15ca2a4874a9cbca7a663401,
0x2037f01b691bd96577b174d94c2da66f3339936c89ce98f76e17c38e3dfd042ff2b90a06705a3626ab128d29a88f2b9705cc33accd9b9bda59c6cc0ccef6ae11d8d912ba8ca5f41be2129541d98448470acfd397550b9aa6b795f0fdc8923a33fe2373ebb6674a0c0ea557fe9640a8f2de0,
0x61519fbf9b2b9ef0,
0x5b73d861f51872b8611023d43a84704c9d714b04e17d05143c31b0a623717f1,
0xb6e67921ec705f65b9933b50a29a682ec1b5f7030ac514b33217d1811,
0x20384e4826fbe0354cf142d8867b67eee1e21471263c7085f1b7abedf470b9c1ba2b8860fd1e7a7bce38ee022fc850339ddbd21ef0b2cdacc70517df08104cf35cd52e69966242c5a86cb2359910a8ab2b6819a8ea0b8c3b5f0f658a382dcc0,
0x4ea81b92a0f7ae80bf1440,
0x2032020be19c2fe138a23fc672e25fc29f881c3a808216355bb594e8efc83d1eb8bf910,
0x20383f09c37ccf542feaeee267b23287bd548bb1d9217a17303955fbb977af471e80,
0x40709f2b85f3deaa45d8ec90bd42ddc7e74726a0,
0x101c2799f0c0a05f0e05786bf86568854217bbe8e2c04d48291f84bc7b6111e7760]

def stepBlock1 : List Nat := [
0xaf096a3ff94cf76afcf6187d46e1ccf9513eacc40ea81ba8e16b8f7d1d04e657ada3ae0,
0x323967f679f70,
0x40644d142cc22de60bf09d0a8c7abc3667d2898b9dd4765f489b23b218701eaa1170fe1913acaf303987eb447bdda8543f997ddb0b89cddd8546d159d181eac1490,
0x2030bf3dcbb0a2217db0,
0x121201fe1e67ea7be4732b98f5503640,
0x80eb5a139c5b39a3210fcfc4a194d49ed04781fbbb09070201c1,
0x80e64533d9a8cd20d690ef0d90ba31cc86d93699fef471604145fd292f3f208f2ca3bb7023391,
0x101ad424fabc3ccfd4f7e5717eaa075c288138ff1998e2ad3401b204fcb1a0ea288da2ad60,
0x407335199aca364cdd45a06fc87e6a8cdaf610e307e2674e14cf0667a2e6d97368b9ba4419fa7244f971669f07e67e26e71e0a39ccfe6052af8be4d015b7ab5ce0dd33d58ae479a83f3df95ee48e2c333c97760,
0x80c0442395a8ccb817ce7047a5313600b1776d5bd9f5b9b3275173c691754d06a5ed9e04a8f95cbf9ef06e0,
0x1788caee735736e89703e7bc1d0979fa5237cbfcf75529a06b9a3617b9015786f0,
0x80c044244f97e94bf4e44182fd900f80ca4a605717f9dc2d037cbf8a258d39a365733dd0de5378acf60,
0xb9b97df2030718d39fe4873be15e06e22084fb12bc0,
0x101cd025ce5a02217ec892f05f9a0cca61324d046681b34150,
0x2039a0a9060ec044244f9106cae07cf78b40df2ff33f599eef870,
0x1cae07cf78b40df2ff33f599f0f870,
0x407341d9a04808854ffbe39cb42fcd085fb324bcfda194c990cea356f11e9a12bbb7021a0d5cf1abfadf5ce1b02067b12f97d7ae75d0,
0x101cd0a6681202210114a262092fa44848fa800b2dea57ed8a8cc5cebae7657366e4feb07e9c8df79f2ccd74c79b22a86573df3dc68aae68d0c80cadfba2ec8c121981cafbb58293138c0f50,
0xcb1f683b8722793097f8a0769d8aff85f2a2e91005209573aab00a580abdc471ce77d60b6b6b1,
0x2037366b9a35ce5a20d2b9b4a9efd990deb7e6863c30ec60c73aac01116166f1d219bf2dbd103f7661966316d1,
0x2030be8099fdc66fcb40edbd864018d5533c3abbb216de9bb24e45852e875c7ea43e0,
0x20301ce1c4fc58764f63064d0e4dc0b42c11faa0088b0b378de8cdd8130f2,
0x406fcf97e78f203310570c1092d73ba1bc3da5b2bd3e63b9ec64b883061743093343da0e89dd19307419306174cbfc53f00d7281e1fb4ec43a9b832f95176a8596a85d237645855f2e8f20952e81606014b01557fc2ce871d1b5d60b6acc1,
0x40615c83060a8014cac820ada1ed6351ffd479eb4f39913c5c581fc3c51462f9bbfd0472db2a4d9df82686b3441e0af0e5115adb441d49f8ea46a097f90bbf3370ecbd01b2a987366f449ceec43c0,
0x80cd983b0aa07b11131901faf412a006a6f2a60e3c8d9bb7a41feec23c2400,
0x1d5c1f4c43aa4a80,
0x203477e8513f82461087a6893344de1c8d362140347380fd29d1e9e3d9d75ec9231ab471d1eddb280,
0x80cf6a689b9ec530,
0x406e2cfd291067e98bf585a79f561759037a74e76359dc6bc1fa3cf5c7a1e268a2858fcf9e40e9e1bdfc133455a0e1d9343d8cec18d0d25cdc33190a934a469b692326802b047ea0,
0x633c4f32626eb0460c3700,
0x101c8ca6035955004100fd448d345d44e2b528b9508f6838e5be0,
0x407ab42a3aa60092edb4b5c5acd6c6ff9bc465fcb4e424694e2b48e40,
0x406858fd69e406627e7cbf3c670adf87b06f0bfd3e287b23d990ac857346521c8e68c20351f85b7c7888e4ffe0,
0x40709c719237dffef2e92dc9a9963923e5b9f16f9cb01a91b6ea115ea4f03c407b4566da702895814b5e217d2723324a73251,
0x2038770c2724f8f1ef9778263e5ac03322b32f8343e62461ec9468c5fc4ad2392df1d237f396e0514e429694e2fa6c26a0e1,
0x406db8816cceb6464a063332880d2b521a5be4e547215f2b4b7a246bd0911ec7f2841930ad4670,
0x80e66a3342d36a45c621073d40fe498235c3d0002b8b40df2ff21f1f9fac2edc38d1ffd9a22ce17d24d16510721ed6fe3e4b34691122b2754882c28a47ed64d1d47394442b9e68da8f357882bf1f8d8fc2cd1c6ae8d990795415a0f612341a7762695e85bd4de349337f7a6f4296a982fa8780,
0x80da39920e223ef4cdca5bbb97d04836055582b32,
0x4069656b9a7d3b90dceba20e43d8c7ab81fc2244d86cc7f4ab480896d874d1c40871b713512f6268fbb95994b9d261b6035230,
0x4062dd9f9b6a1bd71e8816bff34da2d2608fe4a391a6d3682a147ae453400d25b1ab24c30df732a1beae1361fd2023472df648cc655f4a690e61,
0x2030f67884b20a28074baa4546630cad8fc6a88a75f82eb426903348549eaf51e3d254302dc466128da0e32e7915ae1d34845de63a0e90c88eb32e051e594b26f2fa6426c26b8c1,
0x20368b4913d49224cf2fd614c612e75649d531405a04ae70d9002ba405a156bb96e5798da00c8bbccbe4537ee23211a7914e9551,
0x80c5b801a75609d4b88550790752c525c9786b35d1fe4d2351b17a2bc7ef3af7dbed804dee91cb0,
0x20384e0f67888656a43140f26912cc4fcf17e74a1624836137aa832056081c741d134919194c06ac08200f70df89b996ca365a741ac904512e46c0,
0x101c8d77a6ca60359599ec25cd9a963a46ce62e3f7b04e990,
0x80c17b0a845b80f20ada1ec1d840452dde0a1b22264a1606b3f82669334b88b885507e58a4b8dd22058a1c7fd482ab5266e81f513bbf2f8fba42360973211,
0x406bd1546cbcfc7e3133ddd7bb37d809bc0,
0x4062de0f8d74b25ec304a56d5d2e02741e7cfe307bf0752c50b44b01ac7f9ab534a173529d50974d1342d1a9513786cddb4cdd56ad4b0eb51173f77d500900]

def stepBlock2 : List Nat := [
0x4078b7ee8d4fd5a35e8fb53086c0a90f4d296469b01a39c07e3481ec3662a80,
0x20368b4bf7459fab34957167e94bf505fa4220c7d585c0249bdd5dbd6a73cee9a4e86fe400a29a54b6e206a9b608a040ec3480,
0x4067d43b0ead805f28ca6f2ad1f76dbf8a218133634fad994e941207f4d8150,
0x1019060ed4fa997ab4b634f3b45a5452c80e6d3894fc99684b8cde177a44b8aaea39e6963037558029fe1be13074cb0b10db0351af1ad97d3f2130394552a9101246b258d2ea03f0,
0x80c8314c83787b78faaf2be8839f879a5a9b30762ad0d94a006b4433da56b2cf6bc68320980bb01c1,
0x80c748d983b03fbdf2a80142581901ec55a60894047dac6a14c21ed1b02b5ad5dc1f96790d75af1bade6f0e504c19bb7e7778c4c81c1,
0xaf3f7f3f572e87ae3cf5aca8cd78d1300,
0x4066e05d1e3d4d9dbaa636e1300,
0x203ba820c53ea65056d96c68e9113c42f86f39b4e243fbdf42294ce40f0ee3c0509606426b3b89fdc329e697320b59a5ebce12e332c73098c5de99bc5ee2916157c8d65b34c19a62b4645831a3f28900c8fd59e7f41c2ed5ac260d78d0,
0x118fda82ec0c8b3c9cb94b499c2eb28d52500,
0x1a424481b44442a818a0,
0xe47f98df0c77eb290673f7c00f62ae716ad68c8924c361749a6681c1,
0x203da019e75d4cb230580610e7d1dbbf6c941bc8b28d5c360,
0x14be63134d19a6a9ec1,
0x101a991cde698d34dd3d247968c79a689f41,
0x330ad248cc862de9ca04840935fd1b86cc991915ac5d0e94c07d7d6eb40,
0x10185f20c53ea641be44874973ba1ecc2a59a64f204a61cfc387f7bfd1131c5be8745e7114cce3c0506426b043849a69b329fb8a697b32d34e19bcc8e27839e69ca5285100feb581f9af1bb443142613344412a8d5d4c045ba0,
0x1019067a66473603eae1e4dc1d8970105e601b4033f230582551bd1c3abb6de550,
0xf57fcebcfd0462e8c62b840,
0x406710419400a7d4cafb8b7d0e1ff87fa61010091ce1dd224d4cce3e638512d475b0ab308fee1371c913475a24bbf825fd9334ed9a78fcda110804382f0ec60c370938a9741bb9749bb6666d2721743e26fc0,
0x80d4ca0097c8e734c50,
0x10185f9a7490650029f0f61d25cee8f84a610100970507fe1ef7e69ea44d171e028320804fe0905e1d8364c1934f97489bce5b3740f054dbcd59cc587c261a8879daf1bddeb5b8fc4323678f0,
0x18861b2014608ed0f6e2aa2c580,
0x80d4cbc7a0517de30dde3ce73501ed9b742c4c1a90640f7a1ca87a252f25512e329a1f01,
0x6242556aa69820e1edc0e44ae74f5a0,
0x10185fed2590f1efd6194c20c1821e015ae8b66a0a00ce2090f208440add9b742c4c1a90640f79c19b43ea8adf9a62a01cfcd4251d06ca1c835a1b86f9502042,
0x101ac878f7eb09ecc42f9060690acd11bbf5350d05fbfc43b053ec0ca9fb760dcd685d81909cb6725b5aabd87ec550f0966b00,
0x77f8cf35a160c927dbc9bd28130fa1ec11daa26e2c580,
0x40617ff3f57973eb4d479f84a33801c16602c4bdc4f8823937b1d9bf26a2a549b5c0197e09a902b766dc26032143dcfd5139734c01c1,
0x80e69fbf613b461e37c6b05f53253e30540177109e5f92cbef681ef7ca61cd755b0bcabaacdc975aa66135115e8ade79a8cba74be32170134f90,
0x80d4fd007cdd39b525ff0fe3c801046560e11002501c64187ecf4a611325988f89fc03dd4b64c18a0534f9b803fc0aaf466fc47a0a8979ab14904c0211af1a6f4fb790,
0x10b419050213023054251c0,
0x407d5fba25ef26fda0c255d5735190,
0x20353253e105e1ed3f8f10739cd486533f39e97a7befcfe2152129c7c7f81c5e75549a94a0e1f72cc8c4c98fbba6fc6e8d07b390c899e8fd6bb0f0,
0x4067a5e9f3322ea334f169f1f2be9bcd142630,
0x1019f56ee6f9bcba2c94f46c92add5b2d263e22720,
0x407352d59053253e105e1fc78838000b7d0f7b158444a611700a0933ce6d2fb8ea4d4c531be701da3ad14d4d4ba221983180ab10a95b25563e20,
0x80cfa85be87bdf8713c3601267dc5c2c33f885e273328d91ce8a02d10b04437ea2a0e9556f2aa755776e945d0facc07deb40,
0x80e2e0cc3c7a17c154cf3da4d5947e2d75f2ab60148da2c8e758143af0facf5b574a4ee6b6a1,
0x161dcf3a45b8581f26fd828af9796e2aa2c580,
0x20303288696a60f2b8d6ff354160c60a1b22e810e02910f9996a1eb5e6faa64cf7b8995acd517d699a42549350140a3da0842637901a88f12f16d1,
0x1018443750b3113449789926fa3f1688c6fe116bf33d7616b94f0c80981591,
0x101b0796ac5cd537a0a0242fd61d5e1c0790422e24d49687ad79bea9933dcb91916885423a9ee1f656ce1e18accca799eee837e55ea8ba51a614d2560ae2158902a4774f5ac0ce740,
0x4078b9aa8f4140485fac3bfc438cf35a60a2e21767da3a0321396ce4815540987ec550f5ae12d33dac11937e9ab0abc151bf0,
0x10185f1d9b8e54c860a8026a7241fc38314a61cc04bc7ae4772384440f9b42268b364d4f6d3cd52776de6d6f2ab79766aab170661055b910bd688f6935642a025c280fbab60,
0x83f93eba8309ad4b75f5e54bac84d0,
0x13ab4f290322cf0,
0x4d198bba728b3c7383230e1]

def stepBlock3 : List Nat := [
0x91730f8ed4cac366abb35611eee9bc60e74b926514afbd9c0642720,
0x407bfc439d70018d382c634d6a9e1c09bb4997c5d8881d482a26aca46d3569ef45aeb1fd43c0960,
0x594a0942c5102018965466c7918474e1c92daa3258f2c0d0dc8d128fd47e78c995c9f01,
0xf997972074d5c41426acac4fd5c68acc8df4f023a04f39f28c47e6060,
0x19ab29a32e3407e46fa3f9db1,
0x16529aba8634811a935469f9abcc57a60402c50189686e8720,
0x43916bd0f43c816b2fde86e0a9dfbc3d8939e6cb06d3c4c854365f4f7a6afb88127f0e81f91340c0cc24b451e6556a8e50cda311a19c00282faef4d31291508ea0,
0x716fd6133090eb2e1e4dad78d356d9ac0e1c00a12c0c8475663872260d9e56cbeaa10bb11028e69fafe35214057aaaa6d4f7b59019175073bec1f9ca10b58f5e60,
0x80a12c0c83040d9098184480145d88817526ac2b75874c6bd48cda8abb774,
0xfef1a8c52590f11c9272c9a556b8010cd3231d180,
0x4060ff102500dca28f2331358dc6e23d18c1996c001e02266a43de0,
0xb7540a2da8497a3fcd6450fb295772485466c4b1844b0a61caa321ba51fb3231774c0c0,
0xbda329221166afa6f0b3e040a4d8d26ee93137e390fc8179b4783bd47f6a835e0d87b85028ea0,
0x2a4c29935910,
0x80eea316fd617ce41ed62cbda7973ce1c4d61717b68566b12635af43fbd15a953a0587b1b49b41935957ec4cd6641fc9f479ac0c43c4d674a0bebbd34471508ea0,
0x2fd61b2f69c839b94d68510c33585b38dfe21cebcd5b4d69828559fe722ec8e9d38169ab0c0c49f0,
0x80cfa82fa990c1427edd6b4a66476f36b7954e77dd69c3c80dbdc60df39a6b4a2df43a2f38861213c99a126c361741cf2a8d9552ca3b488269cb2c2907eba914795ba1ecc040,
0x80c5be8745ea6452827824c739a728e70,
0x40518792c40d0038c13186c820936873c8779804246d2052fea5471f5b4fba51fd27735b02ad87d090ce8d5091cea870,
0x9bd37c0a442b13f0,
0xad70e404a54e2e87b8652887cb195661abaa4b3e6b6a894109eb4dd4bef125e9918c630447981f2fa2160a2fef37162c2a91,
0x19ad8ca70,
0x101a9929f182bb884f35a9c8fe3ce78bca22350a62406541d10c639ad6b842e516d3cd6e405187cd6f53693191f8e708719e75d2d873e5d0b04c1f7540de82417f1afe6deb45a47d674a0,
0x9891bd5ca2815cc2aa1e70,
0x2b64aa918993ce7f810,
0xe2e13a9596d3cadfb3373cb18d9ae2c2756b38b35e372484c23b5397c88185888ba4a7f2f3cd72540855a40abf5fa6c84d5d45ba0,
0xb8c1b9b761b53853d0984a3b431a55ba440399d35d48a3cadd0f66022461,
0x407bfc679d784ea7d4c8762c1c8073a289ae6e87bda2f6121269ae8f6cc48ba073261faa4cc07d5a4eb474a7d60,
0x1bc83122e81c0963c92865a2fa357d52a4c78895fd4e9f7d614c74a7f46b2636b1,
0x406c24cc03b84ea6441ce2007343a2ff1e8c60f201cdfb7224d139a70cd76653f6fa09c735d136cc3663b4affda60c621c352b0611ed1b151,
0x5550f3ad95285cc26605ea1d6240a14031954ab729ac9d35d40,
0x80f17450f3b4e3207306dce36de2614f84403c135e19969ac4cd4946392f13201c08f20368cea2c1a538d91,
0x40617e6b83400a7d4ca13cd60c800a12c30fe4020f298024737ee8cd756fbbce6bba6e50ee94c6b4e91bd6c3ecd797b71a852ae608e7f10a95b290e448bcf092108494f1b259ae2973e57f62a4c298facd81574a3fa0,
0x42117dc281531152a4de0c760,
0x13fd4d8362c4c5e5b897de2c11d0,
0x40609519d18a62a744d7c6fbda61fdc59c2451ac2882b15880,
0x203e8edd44d44bd35f55eceb7162c20da7f798531bac47778cc4da60471571,
0x18863123d200ef792e751c0e7ec0dc7d00221f207135f90849af6c6c9502a6b8a5493125c76de0607cb53a5828b88cdc4bf61e4c0,
0x2c0c8fca995963c9411843df76a31710b28fdc76c10de0c0e0,
0x4a33a7f5cc61fdd213d147932888e3bd4953c10ec1de043c6a78e8c04b79b4a416560b14918664720,
0x1dffafd039537b3601d640,
0x101a9f18253284fc812ddd2465a74ad767f39e97577f74bde1cdc5b9f914878fe2c0e1ff1335fdad68c8c92c389b02cd82431a409ea253cc5e6d30ea3002622bddd148b64dbc18df5924d31dbf79710a92cf7dd0,
0x80dc58419fa42a6444f93ea0bf34fd9a8e9ce53072da41e6ab29fe6b8335e9958720003a7a1eb5c7b179da6e169c2a0f4babad7669b18babc7cf3bfba66c1ab3d5537f9d701e156d8a312ad6c9235a0966fc43c8c4c9a8c7bbe370,
0x29ec10cfe6d4280ae0,
0x101cd844e688328014f8c171b286f5107309ca5c1ec48c904d35c26c06a5ee454ea25a4a20c481641d6b831040509626bd2c3d3693b9a7f439c8fdeb6a8087993313615526ec67f22cef8fe1b080ce7cff8d16c0,
0xcd8666c22734418305c6de1d10721ec48cbdccbc18833b56b135596620,
0x3c151e3d67e3e40,
0x108e20010956c815564548c361aeec74f041d40]

def stepBlock4 : List Nat := [
0x144c7be424be91ec476440a13a981c9520e02ed171d1819adc5e08c171e4c0,
0x80ed3cca76b782a4d8a5f8ba3b7513512f47e35f319571,
0x3970c2c9f0240f738f9499107481c05f20,
0x575ab22062479e17ae9a56e4210571fada5ff316c1713eb0025c602c145cf86e2c580,
0x101aea87c78194d8940ea6c5ab9e50de3e01edd1c1e04187a221b3363114485e88eaa532d59b1a8e009d2f96623a44de1161796cdd03b7a6185e34770,
0x136022c5505523e47640,
0x181f8f0325d50cd8f45bcd8e443a5930555b19855942f0,
0x101eff10e33c5b9ad2c6152c8b896993e951b2fc2fa0cab26aaab63454a45b4c6d86d4e4fd00,
0xb0746ac8fbd5b4a77e80,
0xf8f08e0d1364957aaa905586c35ddbb07bc3a9e098e854889526f55c61be2e47e850e689ab701,
0x80d9973039b1ecdf16f364db4fbcd5bc153741f88541688d153684637646be8984c651660,
0x406d5460186068f140fcb0,
0x80c832ee28014f8c12996f43f58497385eaca9ce7039dc8f9b20cd8f66c4261dd055ac2dd98adbe496d149253e4d9170e26ca21bc7c16f83c4d9543aa553aaff51428c63de5522e476485e5c6f0244a920c74f040,
0x76388a6cfb84c620,
0x80c3d8378f800779df42df6ae0f1365d44bccd955c7cfa1e7cfc684376ad744bd45b78be103cc172fc0851223e7c7eb29a5504ac952d244174d2bcc197fcf3f68b0af23ba0d51,
0x4064c6526a6bf1f8630,
0x17e2adf265366595768b34eb22619e6f33b24b6003407d8f2f892a4b30c74876f040,
0x2031fe79ee0203aada39bf6aac300,
0x407365db8e68a982c31a6f0,
0x407d0587001ca5f34f8b8844c9a5e9b30da70549b34af474965f222e3f36711ff366db808d655a070,
0x1c745ab4c3b65fc529b79cfe3e40,
0x1665c9879be118e5ccdd366529e5d80,
0x203441ec275a829f182deea65dbde85dae82106258ed1e42024a9ce6dbc1bc0ef7ca6113466cea038711fe02e82e536792a4608eaa17f23f644d01b367d0deb7c17b560f04153ea207144e5c47cf80,
0x101ecf8c309667773d88b370,
0x101f0e38f1c2202e3f368580f2f512f86de5e609f0207608ec47e5b7167c62c2581,
0x4061ecb9dd0dfd1e4b8831354da2702a0bb9f5f814455e5c2070,
0x2034e803c0665b4ed2fa38f413554047e12f24554c623dc7d37e8f0d2c1b5be8f0,
0x20326a1e88fca803192f35f0,
0xcda349d1997261e317337cf80231ff22559369182e9b4af4736444c5507643e40,
0x1de67e280f369540ae8e548898f7d2d92f890,
0x101ccbf4400211029790a54929d7342f7c7dc1aa5f53169997c48832f9e5038e83051556330dc47c61c580,
0x101ef440f3c0dce3770418a7c60896198739b10aa794c4c06629b2c8079b40bccab8e622162129cfd8888ca6d43d9536992061f0054cd49b4ed6f0,
0x2898be91de696c13a80f2f891c07be9100,
0x4700ba24417342f7d2fa9695caf9e4751828ac0496e2e4c0,
0x2033ce3fc10a65fb01e54a6d5b49c4e97cb310ff037004585d1aadbd0dfde361823d1591,
0x203d8e8d971f67f1f82c2cc4de630,
0x4070300e55c6f5d1c2522162c44ba0d9d69b5acda66f736a93ce3fe65fb36b180f1bd97136ad10640ebe4abb800,
0x14023cf0bd631b01f2fb476aa7fcac8abb374,
0x80dfee33181ec025bd634fb9393473e26ac6fc82aad840e3a0ab1983e30b6b1,
0x407bd0104ce4b20419e1c188dc739e17714006e7153e3041990315cd88404953d1462e6d089a2cc57de6d4a9810ee930edfe21c6780f4d965b0abb142c05c4d07d00ef35d639848b6919361b66d73d05dbb6e0dc258d6a6cf2a8cb4cc11d9b5eff25ed848d01b4f52af55f76c9b366d82e3e9b9772f8094260c342cc4de630,
0x47318fabd35ba5d40,
0xcdb245ba638ab3034b60251b1311231537176ec00642720,
0x288812208193a290b66d9b288d901eca9142707311320bf4e5b24fcc902513821c1,
0x40617d70b7f88719f82875e9c08601de723957ac69ad40d699fb3328bd39851a286220acc48b69192d475901b36d1546202048bdac6351f0f3de353e49965fb989af0bac3a95ca1a7851111ebba34faace6f4a980,
0x94674c2782f3d7b009fe0331c17580,
0x57a307e1c007cbe81ca9b575222247ed649b6ca313035ca1414b65cc3df766382b8851d47bec480,
0x67fa0031d46073b12fcba65190c42cc17813d31f19d6fbeb1f4595fc9fdbe9926332a5849a624452467a0edb892,
0x19d644cb3f2d8f50fef10]

def stepBlock5 : List Nat := [
0x1019034db76072643e12aedd469b70a3e4814db945989a898ca23da3b06b3f9a9d7dcfc4505d0ef2,
0x407b1e5d1a2288d801dfad24521e3fe65e60cb3198e4c6186319fbe803fec7bbad7455199bffd229166f19f35930901f8fc9efbb28d55c42b833df3dd6246b64903371,
0xcc9275b09f9f05777eeddd7902a22b6328e5876b300,
0x5bbbdf742a1710b28e57be8c6c489200,
0x33e9a3c1e2958b38924c705a9b78cc12eb5376229b7aa3305e1997df1580,
0x40607c239e78ba284fe3bb4e0f0a6430509d5addb20c95df798ea9c89f2e2d190dbc43a6ddb4f83fcf398c3ac42831f2a9575926df337e5b5b0bce0cddfefc5166bb8ac75c4ba3fca66363014c8c96a28f9b0b94a416564b14918664720,
0x2d5c86e3f5ea53fcf9b7ef5200708a1e70,
0x2753928038a0be0,
0x10bef9e991dc114117cc781f10ba321b30a8a450,
0x196f37097c49496cbd344e303a084643f005a634a2,
0x2f64a4026991cfb910,
0x7b522af3370d0,
0x1a6eb8f97dc49c54646070,
0x66e2337199b8a8c71760,
0x2b8c01fafd1462df81cfcdc77251af9347daff34fc444888135e7f4af6a28d09a5c61123d922d31f3f036141c613e2682f843a2836c3f7a861,
0x20303e01e8a31769e6e0228cd5d4b1e7531da7fd3eb5c9120a6ebfcdd171dfcdc14e7b07764b1bb85431755678324dc84b3fd32e825f72639c4231405a420a575fec2838d3b88a5379f45d69820,
0x20341e4a35f268fd1422164708889f89a3f8badda91579982b768b008571af3fa548918f952db0a0a7a13c0719c7aae76efc1d86eafa1c6a0,
0x66e23371d70e8f5ac0a7ad13822ec7cf88e0d15797ba0,
0x80e56f300e150fc0e7fafae14dcb41c8e7e396883f564ef424443c49e92c1d0191caccfb9148aa981343cee6617a0,
0xb07371c88be881ff5d60,
0x66e5b30516010,
0x207cf3cfa466e7679e41e78bf3e1754fc191bb8a50544dca66e63373597a39f37395d69b8ca3d5b329ed44e2579328e56ceac4d6e60e0,
0x3ffd2a96ba2174ddc2a18baab3df626e7a2288d8cb5d7ef929a213719c7247a0,
0x4062288d8a8c8f2d5ae8bee27feb2399f3ce01f82f21010542b6c3c58048c119a90,
0x9ff59263f6aeb3fe47b924d29bbd545247b59f712e565924c8e850a7c4f463e56ceca7f42f2103efadb68b1994f46b73061,
0x101d6c6f070a9be882f1762683e8a7dc4cdc4723886ba73d3d31c9d49ea8661786af963e1e2e84e800,
0x80c0f80785f13f99ba2f652b30120ff8cdc98c5775b49ba4b9f9149720729ba69de862af23c52e9d002b1530cf9ccc178889759853,
0x2f300e954fd21a994630bc71711d53ce626e82465abc712d90668f0d85e8cccb4dfdc3d866ea392947d1b0708888f007fc55e6140c618fabb85e4ba7df1580,
0x101d1403c0a33579a279cdc94766e8198fcdf6b3d335fcdd577bbd700708a1e70,
0x100e9b2e9e70,
0xbe70100be1387c40,
0x19f45d68abc8c79829bb082b32b4a7f5c1204acc262623310ed12115b10,
0x3e803d102d9b9c6cea4613898601000a0,
0x404253fa01518d30d24148d30e17be0,
0xda7628ceb54ddb5df82b09c3e76ce7dc0,
0x40607dd673169dab8ffa7c5e20f643a4f407256cecdd9610070a9bae3e518a6ee27fdeea23b2b3e78076cdd862a024c10f19984cc5ce537aff33907962e59f12b251a43ba2900,
0x2039bacd1474162c1e2d3b57798073740cd80412c828707779dfb49b39cc0f51770a66de09e779192dfa7c9baeabfd71c26eea7bc7c4228a8d71d96cafddb80983ce20b004137b827610396e90b300e537716567ba0,
0x80c70978fa7c1c7ef3c47dbecf84dfcb0,
0x1758412c8677fe07dbcb673982eecc52493bf6b8ba0b92a11d448442a4833f645309e486613ba26b559bbe8c7176064fdb2f15ed9c29c31c12238b81,
0xfd7bb698ef597e400d11cdd027617f0a55d5f9ab974e729835805331ce211a6e77d5097587a85d0ffc7549205f3af3f0e6281321cbca16f50,
0x20300679cde17caaa7a3372c8a903bf039f914aefa006312808f2d933ec160cc4483191537c56c56e97508805d361a493069f7220f8c8426899122d5e140,
0x4663898648a0f3a28c5cb94de27251af9347c7091102a85da8a342a9b0c2e8ec08b4dbdf81a13e2682f843a2836c3f7a861,
0x1c946be48e12a176a3265bb0010572dfe420,
0x3248fb9148a1546e41b092ee0550,
0x101bf718fda87d4eac5e4806f8daf9bca8e20ba6980bb37914192bffeda11610c8a8d2,
0x66f233799a6ef74e00973f379570c17498e5420,
0x5c30b3cc73ee2a145f64c3929f60,
0x10185f64c9b8480120f3470]

def stepBlock6 : List Nat := [
0x1a9be03bf0a6b5c9b8ccde8575863f6a28d3f04dc465ba044de952689b05d8a181922822facf105283e4603ae963210fb891,
0x20379a554eb51462dfa423b53ef81cdddfa8e1baa57463378192c9bc6f54387f2a60eef2c7926e0a294ddd111c1a6f3a14cc2e586f37a90110e4a35f268f8e12a122207b505d055018c2de651b0f1e133591,
0xd1433164a51f088442c8bb0fe3260ba4860d80013f235b7ac5b709bc6d0814c500d1c4595dad615ce1a1b760,
0x33c90d518b904411eb58884ca1434342e5649b17b32c982e93ed248298fb89e648584a446606614a48a0,
0x24371a12ce6da60,
0x2030f60a6b5c0befb917ce490ba7da6f72e344f2a771b01fc0,
0x1d7f37b50,
0x967a9ae03f4866f6337bd9ec044d20b5cdf04a1a653a64d82e9248fb794ff31ca020721899cb262,
0x3248914fb896e4bf4c680,
0x40617fcf85d1493fc0a53779be4a226163f2445d1c3013e734c746e6d42a124628e69f0,
0x40727c7128c07bcc96192282ac9c1039152422334456ca2ec2ea35f220174d86924c1a7dc483e2c542c0896e645a3691,
0x144c3643628121980,
0x4078b30f37cd19b679be88416777dbc8464923370ba14f0bb2ec2314df579ba8e2a112f13235f5f8559ee1,
0x406f34aa1087e90d144deb747a1d2f8b1da052e7da2120c8f2137c530f37d90f6662c94a3e1b888591761fc174d867606de8b4fc0d38eff1e7df71f5066ff0d70b4fef8a00,
0x2f369b8d1433138b64a51f2183546f7f042747fb5f87b3179d9ecbbd1c20240b23bccaeb14914328e2a41360d80ba61336ff1bb78ea9be8f137910ba0,
0x4148a4bdb81805d1013ccecfab60294c7f8e9fbefa499f66f2acbbd1740b226c2860,
0x1c590f67cdf940926c1f6f2f5c069249267d63e2e8cbbd26c0b22860,
0x82f9bf4c6f0073f4a66c0809437aa1cd0,
0xb8322242f3864df0,
0x20380ec1d58de00ef0e630fd29ad69248c81741729bdcaa137e1d45863f64530812a6fe29dd16ee6b55aef356127fadef3cdf3948c4ca01c7bbb370,
0x101b2a66c7b873d3a90a9fa6fe3181c7dbbb1997bbc9a3374964038b061,
0xf6f7bcdfc5b7b771749ab08bb16b1,
0x406210d0897e0e3288f37c2f8e844ff811e19683815f5d9973579afeb027726ff26310dc63f6a4dff4a1b7d1dfaa431f3b588d8136337702ab260ba7779f69240907de0af120612f0,
0xd7746622a4ca65a0,
0x10067fe093fa1f23bd91f6e7435f82e0a29c02b7707e29537f19ef31c3d0e211542154df41741b0924702aa4512f40c0,
0x2ff915d63a82b61744eede650,
0x406ffc18accc8ef5a0fa7c0c218ba282cead19d1af1cfdf723f24cfa63682ece025afc5ec6a7cda2ec0464c766e7dbc94f4920ba2e81,
0x406f371f3acfee1374090f1729f9b8f51cc28e4df861e7337ed3eaeca1249c06cdfd6702318616598cdf04a60f380195b371,
0x4068cc43c8fd60c6a5a311e0,
0x170644496c36204a0,
0x5e601cdd024e9377981e2c7ab4397f6128ae8bce2299a554b2345b9fe137dd9bf0ec62429706a702ac2037d2f967f22b871cf937064144ad69b07f8cc924644271749bdcf201100bb0f03f5a665a703adde7032ba8b6ddd940,
0x101ce084778be8221c6f0076ea00e6bd38b1b656b4d8347e6323249437b09f0e303e7a72036854c736e90,
0x80de601e70436bd8cc5d147410ec0707c2fbebd2a7398372022232b389c129e755f8ecf1145e8ecd9755189813bf677525e73454cd9c5c60de6c0c63dcd6a6dd2da150,
0x670433829d8cc5b1f0fe37ee2c0,
0x406801dac9dca00fa82f80795bc8a09defbb81d148be708f5ac8d9bd70eb88548c0723e6d3e9e9adc6785a5738fd910,
0x31bc0c3351fda7f95e4e0c73391f1482b7e82cd8d0679a7cd4853203baacc955d0,
0x121bc90da703e7360e3ac1,
0x2033ea0be5014fe378183cc038df6050a51c87162179ff524f1cd2de47c9c1ace63a6a5b60055b5f868e10374d801a937b55b75b383971a25b53bad62d53771,
0x551a732f6b243fcc607b9102ea6b2422d7651537a5ad50862340e0f80009591,
0x2030be3085047591a9ec77dc1e678cf95242cc1798058fd6d813c2079c3771,
0x407f7fd8817f5ca30eb7221817926980514918b18c2132066ba27a2a412f1913a09e539b798aa8020bc3,
0x16b21164d26c90f5b15a49950,
0x40732475714b055c56c5391afce1350bbfb3a66473ee2487eb0b16acb17d0,
0xff03d323d57efba93752379c28af0a44fa3cb64fbf46d70,
0x37bd0e63ef300e33b643063982329c20ce114a336517602797527092b781a0c9c2abf3a64fe806d72b60,
0x101b40547fed7f54f587f648c4946bebf0ab0,
0xa177f658e91859b10,
0x91f7ac08b007986f545e8a46ddc62dce5f1d42229870a313df30d1]

def stepBlock7 : List Nat := [
0x80e38275b37b08001e70ca85e70c2fc507d19c2edc70,
0x4067d417c17e2e705bd04fd219c1080779f1664e238070e619608ca707a337506ceacd3859082672666cefda5bb0cc0546f2e8279c34ab4155b4be7067c9e8a8d39885c7fc00050e88a83101066581244c0,
0xe6a75f0c746c0,
0x10187f11f08b39830bb7c7a2fe0f42e811aa0730138d6a93bb2f1,
0x101da76442851071f51db24a422c630851f4d8a9cd74307336652f19c2b88cde45945ae603d81,
0xe0f921e926553d9b15a97050,
0x407209afe6581785f36808811e9c3ce2f00a318081ae1705e337a4e1f5f891f2409c71909dc87eb0b16acb17d0,
0xa7f28c28009ef5e0,
0xcc8a7dba311971133b10029d92048dfa607330e1ac467e60e8a9cb891,
0x101ca3967112bd1d2597cd7002942b7722fe3700ad8ab0,
0x407d2597ca13a6b89c8014ab50ab80ddc0,
0x80e0601e705b38217980e0ef17d04fd212063ea108a9ce1c747386d2ce0913875b5ce4241b6239d51b32914d96ea3687c88ad8ce207a738850826722d40f94bede5998331d7f3925870b88da159c46d064e2457a255db38890,
0x7a738850,
0x13ac894119e60f0,
0x1b5c473868665229b26d0f9138998ad8ebf9c4eaa05bb0573f9d53db0799e27af420330005c520,
0x40640c44459c121e621138a16b2d187f4e1d5d18a77c0cb171c88b81,
0xce2767f8cd0bc6f0,
0x15e842ea0197d5a1afc750,
0x6712b382179d1f01cc5d1433135f27251c5a70e3fc0dd4444885946c84ed0e5aabf43ce3fdaa003932a714b8d00bcf02715b2046788f93ffa6518e16999209e080ca58629456c6000aa809ebd0,
0x74024f95b6d70,
0x80d0b94534f0671df3387e28492744647f324311d40,
0x101ce2d481baaafc8230a3264a8c07b8b304f421652c1563de59c5cc6720956f6a263acc6e644a1793325f627df43034a8e8b490c644e33d08e51ee14b8e24029f14,
0x101a0922643436370245484b5c1cc36d643829611876913c8d21,
0x101935257357e068957336be19c98caead00fd0,
0x20316637589354e3166f9f697e0c82731aba078aab6d8f766bf7c44c65022edd50bc1,
0x406b1c0eb551f8845972a719332251864128686c6ca90978ec55521a9b8f38c1b300,
0x80c03ce3350bfac1457aa0671fee504b1141a00940,
0x4cfa70caad058400,
0x4070320600f7bb7079e8774c2301500d1f3209254821a717a104ce5bb881c8664e34416d9c1b82766e9c6abfb21774c58ed5d101831024468544c8002f376d8e8c0,
0x20317aa12f1e85871a770,
0x16f229e02775ac5aa0,
0xeaa57e5f123e5801a97c14e3854791363839264045d81e2ae91,
0x10182f05baea7c1262b1047163f4f5bd431bd0bce396a4a1f62db1000522a2a4aa43c97d7b21cfdb5e1a4be86ec059a460,
0x101fb743396b78ed3a036a477b23a56676c4d9fe3525331861a221c26a4ec3d8b36a03e3f44a96b0cf16aca7ccb543cad6e08ce7be6a29218a1838b1,
0x203adf4395253fe644a8f9d8938ed19db230d4e2742f087859b00868898cab6d330120cf5f8eacdb1398acd018d23,
0x203b707982f4aa10853f93d0e824034e2c65a6e8d963f677c0c938d9f4e062d7e8f41a3063bee0c2afefbf9d671d338f1c1e20138a90,
0xe6a75f3f71140,
0x1adf1dd38f51f0d0ee1c0,
0xe77b8247b0a3d664111362824f512642cdd9103c526a23dc9f813195be33d997c4045d0,
0x4061e84dc7242d399a741cd76973068a8609ab638b359822619e4b60032656645b25490ed8e923910,
0x19ff310d9c82c4e4127202f50db1d91000523ce91e1,
0x80e4fb6a5f902a14670c5700b340e04f20943125846e45b2d35cc0,
0x80d13104a5b237b8c4b5300,
0x12d826e3e0735093993e9c8482a4e437553c39f79c888b31354df1902d13470,
0x40703b70f6e8ee79ce3f403d9f58f43859c122722b90c22d093910853f6b7d2d1cc575301a453666500287dfa2cc6d0f9002119c898824d451b69ccc977cc860555f31243190e094840947e260152c1d3899ac49ff310d0,
0x101e2f078806bf9c4ee674e83be4893b87211386e5c1331deb350fc50924e88c8fe4d1075045040a4862dc1444f7cf9148c6d0fd3d0345e00,
0x1304b8e051bb930e11d40,
0xee78db4709857643ac180]

def stepBlock8 : List Nat := [
0x20381dee723240d32fd8ee00e954a7f2738f51002cf391d36fd556b0347546cc545366650da27132f90ea4964f6be7242adc7f9a24e496664b0922aac5c90e08030141523762d9650c243c2348ccb12903ba0,
0xbd700708a1e70,
0x440003ce4866cba22971cde1aff2dc0e50f7c46792a426080aa96b1,
0x6724b1bb5ec6101550,
0x80f35820bc38804e4c4e68de07f9a21e780f39359992c2494c317241d200cb9a12a40,
0x406c259158e465a73325c3674ce6ab988f01916cc8be63e523a0c7399214c3321823924b2681,
0x235f1647538994ffd36d428cbb2219ce14472251e23ca5325143189462a684f2532653a584e4f6361a41303590e79b0c758c4898e08ea2f61,
0x40648972913b9869d0c1e71de1140940,
0x57d0ba1d32fdc1e01c86cfed9c9cce5175ea716b39410ca0,
0x6dc081803dee72331dd3929d8c618cd65e810042eb9d1be8a00bae08401272e8e7cce525fb017cd9755a2aba2d1fee61d80aae5fb6e8744651c180,
0xdb802f8ee8246305d16ce3d5208a90710,
0x4076e1394d00e40cbd020085e0901631c3c9bd428c4fd952a49ca8af215ef8b3ce1d653dadf3afbbac9bae687b70e7906f97dd61966331c1c481d40,
0x80e3b807017d37cc054048cd6b3ed9e57db3ee0dda3c994d9a568a078b37c4c4d0,
0x203b70bdc124771034e53672aadea1b3e0b9c7e8241679c3ac9f3e70693adc6b35a72b3db9fee347c9027a8ec8ad823cecb640015131b61fb0a67a90,
0x25b9381d0,
0x17e872610e8bedc0f3bac6d87f14282e11133651cac7caa5d6c20bfa57b1089359202a6df332410,
0x40703b7005d4f79c124e57403e670623b3ea3cb5f9ea73031d188802fbce5848c917b57cd638aedca710e71ce597ac3919fb6ad8714be7aaae8cfc0,
0x10182fa7d54f98d9df3a563df9298386f4ff37d50129bf69f76fd853e03886de4c89842e91f875105529dab0fbb470,
0x181d1fb7079c124e574e6063a3137a849d272da39953e72d357444cd482cbace7abb7643e76d7114443f8459959cc1fe3af7485ce7cb3bea2e8276fcc73f6145191796e4e37709b69912c263d79902cd0,
0x6078ade7e2ba2f91a6c22922dc656e429c6ebdd347c2653e2b9f07aafee18ff101cd98e4e222b0ed42460ba1,
0x203059041133672ead5c15a9be88277c7271a3d57f0,
0xb5716e91f6a9f2e42ef3be6eebd61c8cfdb56c38a5f3d557467e2c41,
0x80e06eb05d8f32c6d74e5e6a7cda0f79c5aeec13b6f9cbec5791a6c26563628121980,
0x1ff01748ef08f035634655b082fa9054288598e7f67a6f6d80872b61,
0x101c0edc272e20bc16f300f049395d1d9cc0c719e6f50cfe231187232bcf39815caaa4117871725bb18025d11e98404068a9fa667fb6d9db7adf9b2eb4786730a7114bcd5cf38ff2eee3f0fa77cbd450eb91179839f93661910b6f01750,
0x80c7fe6b1e75ceabaf80ea9d0594c0973bd9fb6fe4443abcea7ccfc80bad2f5b79b30a581,
0x40769f35803b571def75da39a71e405362121e67ee0abfce6366cba22971d6f84a3940d00d21,
0x686367e314da1477b2816fa5364981be42d93507a4e20,
0x2032a031abb839a75f4dc252e12732b01fb81058be14c0f809711d9fb6f4369cc2a7c5ef6f74db7dbed93531e0,
0x20368441653025b3fbde87021c3c1b60d8410,
0x1dcecfef7adf43823288f07633ea27c0a24470,
0x406ba1d710034bca31a00e73509e0602539997efc916ded7ce6759662094bc8a68bf939a1ad92fbfa980b14490a232c1,
0x1019062f00073773d73346cf7c604a0247ca5e4b5e2c511d4d17f3bfa7c56fb1b73c932df0,
0xce695c7fcf0,
0x101a41163683d303030e4e801de70321ca94e6a75ea4b81a4e6b4e6a5f163b9f1448925d0530816e92d9fa1c0f03ea5efb6f01556c9acdf18f3576dff760,
0x80e076e1395d9cc482f61800fb18788f39cc89875cf2f0317f388d0ec24fd852ec9552b184e6c7d30831782735201cddcf5c1b4f8c095137ca5e4ad8b129a77f0,
0x132a534932e8842f242c455e5a4d22f518995ff25f582d988bade3e23141,
0x20349e1b4fcf589b876dbf3f5112b7331e4a8c92a72c4488fe8bf799c9cdcf7f16270c3fe3d045c551a106c24baff0,
0x4073acf34aa867e9e2677e6e8f69630f2ae5ce6f5f78cc711869c891425c88a8589cfc8a2d81213f7318940933ec163943191466137add2f22ea29a48577f760ad95f0cedee90a43eef9a42658cda80,
0x101fd728c9c5a99e1623c4a4ce17f1ff3200a4258670,
0x167e09c33a1c21b29005218a4461d444d403b6d7b336e7da89deb1920c53046791984c2ec698f69ff4f89894b391,
0x8b14477aeef7f704a28656dae7ce14807c34834052121895bc7c40,
0x3d3ed42fe5d66ce0c753203ff1281484dce6d56c20,
0x101ce714bbed79ce4d6c9739cd9ce8d373e0094f921a00,
0x101d4dd7bcc7739c19ceaf560411d84c70,
0x14301a253e4947f80,
0x406ea55bb228c9ce2cc78945d8d943ab8b85a51e835c01391ef155837c49c2429afb763b03823673bb330cf77d783dd9fe0fb923109b6a05d0052,
0x209c33a9018a4e32f0403b5ab9fe199ad7e0c6d46e748c66e2350b391]

def stepBlock9 : List Nat := [
0x203e98463e625d0ee73c2c9e73cb33258d115507450b3e76c06c20,
0x29d843c3c8332920,
0x80e06c2539899cda87329f05f7b8ae8bf43db80073c479a5548d6ef01a333849d0b71c4042273b3a358e0752f9438d02945ef6ee7da21339e9f4e062a3055ce7b468a67133d07221c422a4500,
0x3130ce1b4148388c347fe17cce0085377542607aa2984c20,
0x4675dd1981f89ffdf91e48ac1990d21,
0x27c14de4792c44d9d52027124310107be080a469860,
0x20361ef34aa3c453f8b0629cfad6e670f95e4f2549c719cfcb7679f0da9b9ad3205430df61bce7f62af2badcfe6ec2bc82280ad20019f4980ecc1598492061d9bb9d92,
0x101bf77988454d6aa2af3a35ac9bb09cf0563585700,
0x80c0ffffa9c7706d77f0180ef1615d00a992273a010a8adccda7e2ad9c9fbfc9529e2f94c5158faba0fcaa80f69693a05910d107ba5e60e3955a48fa4e7b51259c82cad5e0775b5c5211f890,
0x4075b99f27eff2540fc92df7d1c856219a5d1919323e90,
0x24c1d9c5318384650f192468cba7420ac31f7df6e80,
0xc0e73e38b79d4c03b279d008b139f9d04b0d5720cc823578e21f25778a2c94848a4b94c976741acfc33de74ae2ff361c6742239855222d371149392c56063372688c5a9e80568d166fa8fdf3ee0bc42663ec1ce840,
0x80e73e20c5e55cb9d0ae8018c08a0ff0,
0x52092fde3f9353e481149bb0daf1feea9b9d0ea77ad61,
0x143ae44cfcec6ae84f84360,
0x13441ff3a2180feab42572677b7d477383d5af4e2baa0,
0x201ea61cc19f5bb2767f0be609d1297608a5c781bab2d94251ca0040681d51ea8c01b0e3d8cdee9e46233c9191300ce5d539e0bc1,
0x101a9f17e2c4e7fa711d2aa63bce5499386412f9d14d6c9739cde4fdfe1bcb235325d5f253465a6d747eea801912d17a5b2203fdef96e430db59118c86264382d1610287740,
0xbf75d61149829f40,
0x74ca3ba442295d14029d18b967d515b7c904a0d03701,
0x80e061ccf3a9ce7c41e051a689abf379d0ccc79d16b2708c2ef3a35dae4b66e67e19c13b6f300bce0a4a7ccfc4f49d0ec05d4ff8392b674ada025308137710,
0x101a7403156f58e5cb1df65aacc7555486193cbf718ce090ce59da2512d7073a646951913cc88464819c0bc2,
0x122a63f6c3e552b11ca49039351ee14ee9e898eae8b3061,
0x20330cfff8e0331db9103f7df8ac1583329d208b177f4f23583be0e52d0b30b30,
0x29e46b077ce78291ab2970,
0x149e77f83b6c1493b94be4d1ab3db23d3864971e8618992a51d91,
0x101d9787bef271df8fe6e25cca860815d793ca971b1507382b72d1815c2748b356119ce927bf8b14e93461bafcf721a10234622e9cc9247ffe08f6bc695ac1e81320,
0xcec338c349c1df0,
0x40690c0bd9503081e051a68ab606931f9bebfe029d28b370,
0x2031621487aeef7f2301c8c9ac3d07953e875f44b6d40b5cb3f41a896e3c8ec12bb161f6c853ef5ba8f788d21,
0x2720339cf69494000f23180d40aa3420d857fc260,
0x38b6de2b41687c8944a74bae183d13a610ba4661c422a4500,
0x203818ed951a6e290d3a59ad92e2ba2fd0e2dd84a46a0b42d84e201c4278e4dbbde44bcf17d90d70f2892424b8c674cada931d6e43278c8713208f78d5248518d3b01fa4b70,
0x606ca97b8ae2df33246a0b42d841c427855539cdf2276626ec5482ea25226989457234a89902785521ff0,
0x101d4e7472ca93a6948606264f5bd5b25ad73674db65c1581e2747a77c9460c540,
0x20308e20919559224eaa41504788c83c891809aaa90598fedaf9d533cebeb99d1e569c72e0e633a44f2d4469510,
0x261077de41b39bb24464d27754e489052ee30e071d04522792b65c1c84522543395980d22,
0x80fc7a4362c072c4818a97b272e6adead92c77d9703405456e1990f7d87e2ce9d4161573f73a799c66cb9e60c2230c3a83c7d8672a302252792e0e4d2a322790,
0x83fffeafd27e738a5189fd63ed7c541ce13c0bd0bccbf6634b135198b18c89d4f0816e9a54540244e31588e41791491c029e89250b831,
0x1a143ab4f072e40,
0x1c99ff9d40ae91,
0x80c818a31eb3a6060da890d3a8589456e4b1de6410fc59d44847104adeebcfecb34940,
0x107f8818e0958179fbc022260,
0x4078b08e15420924499fe149179d452865af2e752248441045d4b88127675f80038e4129240c870b370d0f4437b9ca460,
0x203c5ce9c672ba0bea7031d80e1034e9f52180d2751b65eb64bd7f0f7d87cab1df61bdbf7e752b02938a99c4ee0f39099ae81d4e3c5c3e2fb0,
0xc4cf44124c88bf932974ec0,
0x81fb2e8c028ca580a14bc15a217afc6501a8852b8f2b87774e927bf9920b1476c5c32e71ed112967ab91,
0x4070375f8b1d5ab2a36cdc7b76c90d53050883a90562b130b4980b319012551c8ce42b66a91bc78fbe4442c90977c85caf2753b3aa18ae2dd848a4a73da1c5bbc3c9095e4ca25c3c351ddd7380b51db17a03240]

def stepBlock10 : List Nat := [
0xe5566058e3825cb2a91df0,
0x4073aa54861d5a82f050a9b94873eab78b9b3bd6c964c2d2602cc66ac3316baa3c7df222169194e84a74da77d1993aa9dfcb2e0f0a97169ed8246087bec4cf4412c090bc91264caa902e927f6d7ceabfe75f5ccec671c72e0e5a8a44f269510,
0x47fd045de4a965f21f8122ee898d5e217b133d443cc990d21,
0x1cfa64f3ab181c5791a6c26563628121980,
0x5b0a73da8903f0af610,
0xe8828c6395aa1cf7ba6560,
0x4073a99c5ceab6a60bde62103ab582600ecb990d1bf78d8ed64428b7017628e46533bebce73d40df1cd3c85e756a6e3dbb661a3909d5eceae55e2352515c7e1aba7644cf4791f1fb264e1d6aca17493e67be7fcdd28ce5f46a20,
0xc131053104ea3703274468123621980,
0x2033441ffea9eb0a33d98a7ceb5b333aa18a04064b21d0390496fc60c4cc8d93634c00,
0x406228aa971c251119ca2628680980965311b2321ae5460,
0xb1910220122a2296037114eb26178082a41,
0x2038180f0cf13e01f175bd4fd93e77d1ca109d62ceb3675a37b30eefd1791191a94f9d9833c89a49669510,
0x4064094fcc39053bf45e44646a53e0cf334306ec362270622ae0a6f27e0b9d91,
0x19d6698c0ff0,
0x10924305983580720,
0x20381ceb06a6f300e78803c21c6789f3ae211a38a34c644094fe93b468a93ac57dee453ad59d6cb740eeecbef8e26035ee2b2833e5a17a804eb755c0042874608f41ae055a57849c1391bb275c3330cf63314f760723eedf8426c960,
0x1402f96a9cb2f80c9dd43ca007e9430,
0xc5608713e75dbbfa97df93f1d83096c131c6800f922002275d37b82f317d31a9b649fa48550ca89758d22,
0x45bdec9d2079986c0278554ecd8a8b1e44d2ae469514f00,
0x4b9061b27b151829181d993ca44d269510,
0xc0e3b16bab3af1b2f3af53be6ec9116b0084464ee3fea9cf960,
0x101e2e7583039d7289f01e10e90d4fc811a0fa4b19bef4549d42b744ebe6b79c7a75da3b0,
0x7a6f993a850,
0x13bfc1d263ba24e0cfd2830a5d79cb2cdfd834fe0,
0x60765c078439d7c58f75274764ec05198558e42c88dfabfbca9d828c375f21a1021a80,
0x8c375f21a1021a80,
0x80d219950c1173d3afe713a4b1df3b87203710fc5bb09d869df93a37605ab5f3707f08b4bfb423e4c7ca089a26b0e10ed24a10,
0x80e073b09b2e90d8b65464e0ad5b9d80a7f9d88c8969f0530241cf31cec36688519966a014629199de0fc9e19fa910a5c9dc930c60ae0b2d935efd3a4961bdb77fa3c16215470ceee0,
0x101c0d21b16ca8db4ff5bfff3b159d80e878ae2def68bdc42469b0bbda0b42e4c1c44e8bcf17d252ef2221a5ca5121164849d2e81d69f0533860d42cb0f41c52ffaa48c248d84000871546300,
0x82832a45716f7b000884ec4136107113a24201d28902d1c53d055277f84a162eee70c0,
0x101c0d218142a78b9d8cc7832a27fade2b48c7700fd2602cc512f76ec8985a6a9e451e43c7d37e3513b1db2f3aa11020489d8889f10e88d1d96440117949dc6ef10,
0x80d21a76424b64e5cc3718e0b5cd0cc4a54c9d257a64492e5131c50,
0x10181fa9e2e75faa1c164f9de97cec94299cc11e340b1c3aa803ceb16d3fa02274c53e75ae72ba2cd6be3e53118e1a119f3acd1fe68939259992c248aa97c8202ba00404e1f224383024050898dd932fd4301a4aa0290711a9dd488332c56cb321e10,
0x7177657e5d37cc511281847874b5e014023c254f3b438a6c9cff5e02231415851a68087dfae8bc663447c0b7403f37a48206519b1f1d08df19da43ee4260,
0xb8684dccb328101be8660eb4270c04f90e04d90009f91b131f37629e2180ba1,
0x273ea6cb9d98be705631457047a52e358596430c1b7627f1b10fe3113311,
0x10181f13e75d00aa62ac308c5c788aa8f3b9e6ef13e06344d9e1080a89983268d5b0249668d59f2aa73e766ab71d518ecdd2b320dc00acf7cae11d613585f40,
0x20382699065b100077eea30fe2ec9d5e9cf1df35769e0480,
0x406d5df7231b2a7cbc0839867cf3a310cf48c0ad4de67301d6e04308c67be92092188d21,
0x4075379d1456e66211dfe4ab466b0ae00adb5d37618fa8c8fa79c92cb7c2,
0x10181f9d94cebf717534ff3b25824ffef3482cf035180842af466fe765b3b399d9eebf9ca6cf24ee357b4f5750dddfa2f0531cf9da096773e2c53b45898673d00a441e0,
0xe132ffc0eb2d2f5552e0a40,
0x203799e225562e759f02a78ad0cfd77fa7c14cc601fd370597f6b7783044489d6e6725523e14487ef1fd19da68d80bd0aa42c77729a38677f1620,
0xaf00226f745e52e0a665a9f2cb2182ff6ec1b03621fc6220,
0x1a9e2cb38d110f3774449daabbf7ce86a88c8fccc342a43760d82182ff2ce21c47e0,
0x203d7f5375f9dcb393b1704ee16e4379daccce2619dc6dd0bc186cdde016a06932d5c538190d2da66f8ca131f73691,
0xf4db52710a9fd1e131f290,
0x2039da89e23cfffe4d8425f2d8920b2211461914e7f46ab0649daeb551]

def stepBlock11 : List Nat := [
0x80e76c29fde75375f3b65108518ef466e95fd29906207eedc0cacd84088f746c48bce7dbb0b3a1829f3861,
0x407533c44aa9db4b4dc54382c9f3b85323c6813427554353664dff4098a7d272eb5f118f910d120016ec1989beac33f79b8d634c48321860c4cd5db73b470,
0x40700c964eccd6be6fabad0fd85e6ea5151ac6986d02c83218143b7062664719dcf0e410,
0xd4faab16da9314fa4efe2339821aa1a1bb121066276e29fe639e804e16d1f11,
0x177f6b86a9948680,
0x2039d7eced25d7c0ea73b256128af7b45e2dcf11e601e4689d0b7042276dba313e03dbfc438cf3afa38a358f142149d3b751cc62e184156899c84ccb78b381810c0cd52dd9de9f786c4534088dc036d2fc5a6f3b55ec00642720,
0x2033d617e65f473ef011178117833eef04c05e0,
0x406b0c0888d43b4e80a697debed17a194aa5c19d65ae8a6bb77ccd7fdd26ed3ce0bd2636c718b42c2ab46c1f11,
0x12ce4309214a76c4c59411b32510b31154a49f05a850c7de0,
0x203998260d143fd6771385d9ae2fbcb502f4e05521c944e8c73b90302823ce18b1ef1,
0x8e662ed8bd69059aba9dc0cee14a39dfcc55afef1f3a4fb51802b4e9c34223d25fddf49dc6c4dc61a4c5d424df1918e3ee352426da60,
0x101a553cfd6788ebea63b1cccce211575fff474613b815596f4ee46759f039bbbf45e0a697deae8c51ab778b0432954b833acb4cd7fbce0bd18b09a3f034c0af4308c20cce1c55378e68d8c3eaad2429d8eb36ddab340,
0x101c1332d880756b1b08851518222e8c517a5f8b421bbe028ad28bf158ebcaf944aa38f2,
0x53fcc728009c2da0,
0x80e664b1a0f9481244ce6f26c55366cc79c5043160,
0x406f375f53108274cd8f5a0168d99f33b819dccc8d4d72c29dcade574faaaf53a9ad6effef2628ae34e80fa773ac9ed7e384ee859fc6f73a1c4193479362abb36660c2824842670,
0x406f3c59e24d703ee0cdd01698ad13e304fa4d6deebbf9333f78fe8a9e29a7f7884e8fe45ff4763613b4d0,
0x406f33c4a98844ee9736120b3a347089fb3e1857ec89e4e2e0343be7306ff690ff1daba9b82a0f6ef3ba917e59d3452bc118e18652b7a55b09bf128904ccfde673fbe9207d5d70,
0x203e1d2d44fd98240f901a5a434054a29c50222c6d419dc5eb83e96266b3524010920,
0x40751c478080812aa1e822344ed73304c00a879682f4900797c360c614f0,
0x4ed03329cbc6319daa53e2a42cc3975a8adcb011b10c70ab1f11,
0x101d4d7852954f33c4cce77e713b63d3bb1390f59bf9ddabc72448982602f4eee7d7dae6191191a9200d894ba691b81c3d2b2cb55105be8e04d6020,
0x4064b04c1a005e90e4f2f661c8c614f0,
0x6a79b001c338cbe5717e7ad3bad4aa2902ce090ba11a50eee9dd88b315c4eef7a7d54a335b5cc54ca01f5b502d14027f64f6bd9980a325a7782b191b9c928d7394260c48cf2d8190,
0x6775b53cd89de290302401f12e16957de388b2094ff21281c2b8b5baa3637d399403ed3a862c3e5013ba14feea510,
0x103e25eb7d170,
0x2030be4b04c05e87faf2ffee24019d6b8368712c8a0592aad8194bd091b26a70bbcad3d096d7cfe9022232e9949c155a64933b601ed1,
0x2031087ec47261ad1a3ee677a2d8198dd8c338279034b7be6230cfa539a7dd6d440884c4e192d100b1846790,
0xc6ec619c13c400d744614519f260c6daa629b032ccc4679c9658c0,
0x101bafa9d1768bcbccbfd5f6b50bf666d05b1bc2b115c4ef559397356f0144b2f5d9a77b24b04c871282f489e5a8397ae0e6d6ba65f584467cfefaa425b5a79ca0bbcb539d00e839d2e19c90,
0x80d939735c70cc7281a025a600674fa7560,
0x4078b054a9e6c4ef27a6f9806001de678889f36842381aaf8338cb83b1eb68cbb21fc3514631f48b3bdd11e8de81845146dc0cb0949df0a397df5b0085e13831d448110b81a1450679982643cb417a4802240c9418363340,
0xc6f42f43938ed0,
0x20311e8df27b54240f8a17df3d6a065e8e88a2aa25a76228c558eb92db18e64329578369df48cdf7b0d09079e13002f2a302611914c2481,
0x3539df2e6c4ef263b8039e2677e062ec9df6d5f78f38a90,
0x62619c368a2ad910bc3fa1c18c3a87560,
0xc3c361e5b4392401a580,
0x80f171dd539df8e6c4ef25d7807e1d2d6cc0700d184277f3339dfadcfade64f9dd9738d10540,
0x219c291780ffcc207e4a950af94f66e18c29e7560,
0x256c1292e4d1a0f920,
0x406678517f5308c44f9813c01470caaad92ca64cd0ded65ff7910ccf015fbcce07d6925d70,
0x80eb64b1a026690c8f2f65908c614f0,
0x353cd864f9df3e8bba386ce27cf024b09eb85a5e55925ea38232b3e751aec03b40f82f999ad7cf034c6b6a19fee758c4389de53c4679ec60,
0x18986704e1b4148a40c343891352e4af9229639dedee9233c9f72c62136d42481,
0x12081c450e69ee5ca450979214e762007d2670,
0x3b3470799e206d1497f7a641e45cb4ceea5113d7eb02244d21178fe894f6590b241,
0x4078b79bafa9cd78d1ebd70b4d9a3808435c478c13e92fb3d9e0ad6c99bbfff77a053c35856c4092cf07482a78323b0,
0x120819c7aa5c88480cca0da930cd190da630c85169f4d7791e893f0]

def stepBlock12 : List Nat := [
0x2fdd758ff87d05f5d77cfa49b1d1609b9c0,
0x40753fee211e7e6e6ba341e5a0fa1d9e149f02f30647a3b1d4a8f9ca7f2f18c0,
0x2034aa7997fadccc1321f2b2540bd248191f4cf0b4673c25120933aaf515a3c306da00b649636eb4e1,
0x2039de4bcea78b33c2e6c4eff417b8a257d9c4f0af3c9c5c06800cfd959e08cc747b4f9576372e78427ac2fd58a7863130ce1b41496c8c347fe1fcce0c65377562603a82984c20,
0xbd55375162602980,
0x82e06789ae04623ab38c2903698b92193ba35fde78e230d0cc428639e6d88151a21ea481cc2c97f5d5278731951a1c5881a23526fb0e0e1f72131f11,
0x53b08722e0a7be1aaae3621fc6e00,
0x1fee15d39336c462d373555641fb1c5a0fa1d0,
0x1019eb1970ce17e0ed0d45a9baf1084727c52e8d1f7275f19dc0b6064083661fcca5bc3193c3dadccc1321f5a0bc96f9fefcbc1824502f9c63a0d8480673c451a24ec9e20c5c1547c346e953626e00,
0x101e2cf102ebcfbcd2ab159c39c837795e83dc1a73db000345a95b9cf74a34fde2b02f3cdd2b26750be22ea37ced093b4d17a858134c3c534a10efee1d2479d8e874ddad280,
0x203add144ce789aea4520820a1c419b173910ee5c887842b0b8d16e74f066451d5b24852675318a4c0,
0x52aa786af33c49dfee6c4eeb6a68043993c499aef5e78a3130ce1b4c5c62838821525fda480,
0x4ec29bd216802c01,
0x2038d86704e0b927905cf304490348522354e318a2905dfa5294e6cc695f3a8d0744f16563afc3572afdd9af9f72462136d40051,
0x163f89293155563d94b749412c94daeef5b879c17e3160,
0x80c9d1ebc9e04e4f174422664b04cd199043fd5178bfa78b2b1e4fcc972f1384f18657a9f218276c6485262c2fd5857b9299de248b49e6aac62a0,
0x2039e1ae2de69553bfdcd89dd6bafa9cf155f30420c3f4ca33ebddb5f93d65d94c7d1bbff601d95c49e04e4184955678ca65c33a77024e08e42595c08fb193ed81982e46a19e2ca4628d7703cf75e0,
0x38554dd30a068a5dca63e48980afdd537be5cf0671a78d42,
0x105c0ce4ecb80050148eac90cf3cffa60c53ba2f3a7851a6c0cb620678dab1e87203eba5c009100df61dce0f56bd38aea959bfc2,
0x4076c505c6884a09a8a6cb0,
0x80f3e993d4eb78f58cb8670bf766028364cbee6f3c71adccc960990fad05efeea6c5713c7592ad6e9c993160fa7efd9e9e2d8146068146128cb0,
0x40704d320cb6567eea37ba518b540,
0x7b3d37094b601a00,
0x5468bf9759e79900af0be9104be77046560,
0x25de79033c7d0,
0x80de73325d4e790aefe79136c505c688aa83a1ca1f3cb09595a04be512c237492271ba2874bdcd280,
0x19e1abce77fa01e78d33badcd833c2d4f819d7987ade64f9dddfa27abe87e3193c797af51470d3c8d6de19c138b90524e32352f018a2903cf12c95f00ed55e2b335afda8dce918b191a453046a1516c185fe6ae0ac0,
0x74c8c82a91e7f840b84c464d2f3bbd2281e1eeae0,
0xa272743deca8f5ea2baf9722a900562a3edc112200e94495ca792a970193c4b6cc882645032c759138d9b75759a70f6ef0d21,
0x35bd1a9164e5cd9dd00aa6b5cde9f3c9962ec9970ce4cff78ecc088f6c6c1189590f72cca5db1caa493c3200,
0x27ad3b8105e12c17049479eb375e0,
0x4078b4867acbb6e9cec066392c1307727e4f20bcf204c812b825fc1d03418a8910ae53ca17ae7bfafa894f256a91c313e10635be95847e8e08dd967b262aaac0,
0x56b9a6180fe4f85e2e47519861183bb255582cce1710aff8f22a48a4c79efa1d94a6eef7cf389a9ac7123d977faac923cc7b6679958b4a2,
0x101e2d2189d1ebcd73df8ad5bebe5c830cfb21a03a9e549d5a4e4067e7dc3caf41e3c939ed1a880068497b6ea557fe1ec2670e17aa101340,
0x5a1faf3c8ba97256f5fa9e0f1af9d5b005ccee9f70e5360,
0x80d2189d3175305030e8055b6992c131dfc3eb67fa793a9a419e52d414f2b67f8c61eb1970ce076d3205e5e44727c52a5be7979dfe4ebe32281488f7202083612019cf2c5a0322e0278ae4fb5860,
0x7270287fe715383d9fe20745c8fb0,
0x7d30819a6db3cb965489c68c97e96fc88b4ff6682dcf69132196796306c331200,
0x5a30c7b1d451bb747df0,
0x80f1690d9b44b04c1de19c7ac0ecac50fc547205e7c52c9284ebe20413cbdbb29d80b6a4c78f0c4093f3cc14cf9318858ef3c0206810b89b6a7454a206e83f48aca1a8024a1,
0x8673b33051b03ee75ea25dfdea703ea449375d438d0b7c2,
0x80f17534869e5a82812c13077e6d34db61f8a19d95cf581d958a49425200bcf8a53b84bbb4f314b9ab7b3bcb2f5d9a58eaf6d9353cc979f5499332068cd540,
0x1cee5cc0a8199aa92249a580,
0x466410dd0240c9418363340,
0x203c59032434f33736ab64b1dfb3a5a4704af13d58a1efb0fc5680a9330032faf61bdac77d9250a5a25aa679a3f7ceb9251855e7972d18209245133c9e6ac8770d1177b6bb02569d86dd750e0,
0x2a5ea757c9d895bd7b2dedb53cd23862894971e8ebec3132e0ea94f215ac123,
0x430bcffff7eecb7ca95e1f53cdd6934af6553988bc1e34fffaf5e348654ce0f20f46b721a1324925ac3dad01,
0x20333d6cf38510e323375ec4d57bba3b72e18bc697b698ca92b1170]

def stepBlock13 : List Nat := [
0x40677a95620800ce17fe558b87ca8f14c323972e49029013ce520819ab79e12b9138605f52a4540fad6a04ac71bac874ee0,
0x101cf367160a13cb5486a9b2a05730fb347071489e95eb73377f0f0d2b6e2efe826628c006ab8e02e4fe5477a98b10b3712ee58f12e306b0e71969e7485a3d73de9f49ebe30ddfd448869e80d6353e1f7d12d1012b21014fd06a1f55a3c9f58e1d87db3d04104151ee11dd564b77b20,
0xcf36679db3cb50af9de279374f21b058e487b960,
0x40757000c4e890cca93cf10affd0fc55be4f5744cd0fad12e39e83dc517187398a361458846593994b895965b53a8975fe0e7bc5fb867773884621aa265be8a94e0450,
0x80e79e353d9a3825789fc3b48006034839eb9818faab808b819bcf3d4121a02b3b110,
0x5b2023d2208b36c1,
0x101c9818d95121b2781fb2e5dc39391df0d2d4b45629d868fa2bb43f14edc324a13bfbbe4eb1bc9c3e7f4959f4974cb75d80b2a1d20890,
0x15d14ae9952025ba0f1b608bd193be08cb0e72564e60,
0x203486cae7ac0ec65e4c0121a6da0985200bcf8a59e7efafdde7709c9bbb3e7f402353cf405e3cf416d7a193bb95ca0,
0xb2a7ac12173d3389d39037f3d0903e25de3cff0,
0x4078b4869e8692e76023718e0b5cd4a54c9d3941df0,
0x203cd8c5d4e8fcf24595279f290d3cf1f5cf444973c9d667ca7f82d09422eb27fff915ae2fae8e6770208942135cf785341cb65f7bd7cb927ba172890e77dc07f539a5c62714d151d95482bcb7c0021fd4ac2613417a0,
0x203c8eca8ccf9ef65d6482b3e906752e5d1c82256e84029a0e5a35d658f5046b93c05144c84ba3c073b0d39952ab38df0e20,
0x20310467ea98f0a482a0d220af2ee0cfe444a43bd5b87d377b681,
0x422978f245391964e62560,
0x28d4ba21c59292972406179a483c6acb4f485f731898d1e10b1834a40,
0x3931f4bfe011ebf77ea77a056ec3f3d25b59da04ddb97c56878a8630a79931,
0xc4c339e849c5670,
0x101e4d9511be4f2ee459b75bbea5a6c41d724edc255f1b9bf57f3d290,
0x13b409bb09e4870,
0x406fb882932a84d1df044f07796921c14906165b069490b03fc98ca6824d7fe5ba4932ba65874e7268ae9911,
0x5d7eb8647c98282445ae2f9b70089e9c84510d0d420c56797a6a170712772f2f603ea37ccfd32dc5d5df51b41ca61fe4a40,
0x67a42904f0c141e0,
0x71791d17530505b6ccf4650027a3b939e98bc7d70282b59c82351bf52e9e9ee17252786ec1cd7eca7a82fb47413c98091e0,
0x40791e7a5a4b1de3713d456d447809e849c5670,
0x203c5faea78953d19c8e8b4009e8ec0a64cde0db95c4f5255ba7fcce1351756b98a7ce7d9bb6b85af8ad0f152372ee29e318eadcbd3e87d1b0223bd5db73b470,
0x1c98df44d0e758c0,
0x406b9e104423037823e96cc9451bad44d05512214b876d78b2c4f0c323a4a281728154f544c73742cb9c61578375f53d102b51,
0x406ca953050c4a9ea688c64745a570b4d9f0d1c1c5001a1a1ba95a3c56c068e60dfe5b93c04c2bd9e96b3738cad99c1331684f556448121078570,
0x101d6d38c3c9c999a80b4243f6120f2ba4ee76e3565988c4aa9722e3320a1201dc852cf4119638f2,
0xcec33b9349c4870,
0x80eb7330ae95e27ecd1c0ad899a1e4a00d3c9fd077a91e26d06a090f72d6399dfcaa7abbcb0,
0xd4e727911cc9184f5062a5da0c25c19323e1587eca18cd3256d62a0,
0x29dc0fd31bd18a9180,
0x24103356e504308214c865e208367ceacf5b7939ea47faeeb6159409eb4cf13621,
0x20390f91d785a278e4c528cb35acf31c51ce43449045d399249e7b9783aaaf2265da342026510bd5ac1d9ec5f3712,
0xa4c1ab3e4b52d98f16caab2ce1cc3a104a21340,
0x22c90c1420e14e1d2f85b9a0,
0x4069313d797c96c8d6caa6ebd70ea100,
0x101cf584141953ff93b6b805d56c460100e427aeb2700a41c4a5ca5c6fa764006a54191184f60793c9184f52cca7afa2c90c1268da10ab471270eaf0d900,
0x20320a67eacf5c4578efebbd64c79104f0f32024a72e928ebcb30,
0x372cca7976eb1ce1f278641548f9d57185cceb8575743048a05b70d2f23cad59c5740,
0x101e2d1791d9502bb3f54140c388c6b84f585222b733258ef3388792c3f767aca9d3987d6cf614c5a7b139de35233d8d90ecb253fb2cc6f44f315035a1ea792b27896f981f2281422eaef0ab9a0,
0x67b23b34b0c278fb0,
0x5f68e9ae1d3dbb89709e5adb3d4e48f2e5488e644b3300a99ee16653a8e1552131ed712c3c9346b881,
0x155e158adcca8598c6c3d34f0b854e1a5e644b32281ba6eaec12b9af0a0,
0x101e2e7ac28babf91f5c23b28bf4f25cf6656d136b48808a1be8ba0087eb2e2a4f675b4057bdc2a6488e6a713b9a7a43be7f5a8174ca6979eae9140aa21,
0x4078b5020ac7ec69180d729b27d0fa3604477e976e727c0]

def stepBlock14 : List Nat := [
0x80f178953d4dceec9ea60a05cd1a91c8f0299345cf65513ad734de1e7d5f15c4f6861fa372ee18c3fe76c60a54c98c5ca47470a666b5f87e7b4b8792be16224a7522d2d6f9d92c6edcbdd596087d13e963077b60448cf36327c0,
0x80ca39466b6b892864376e5f034b043e8c503be4fd8d1a1bde29bcfb963109b259ab2cf2,
0xcec33ce30452f023a4af0ac2289104b571d95df27c0,
0x1fee24115a10fa8364ce669880c6496280,
0x203b4cbb6e9fd728cbb279e3babe87e3193dad9ed88ef1f4bff3db5d4e2e092cb8cfb87aaac19608a482a2021a95e7e9169430,
0x203998ef1f412017019c3d79f95fb9c90439c3457e93183cd8d11e00c07b18e21c0,
0x40623d1be4f2eec9b2a3cfc8fb108bfbe9690d2d3b709df44eb92919947c8e376142ae0113db95b6cfa64f6f6373b89cf6c67a5b206908a62ec2fabd86a516a8e91971dce5880043526face0e1f72131541,
0x326559eccbee0c04f11586fcef31449f0,
0x42b15799cf7ec2631aadcd3355b869e456a9c83091208c537d1,
0x19ded9298d6be7f5a88ac8c553ebfe6951924cc89e679a4adb1ed90,
0x4073da99ea6c0a0284f3b6a6ebf266f08b9ecae4779e5713dc178fae145e7ac29111bc963bc021f79050cc910773dc5faf25358ba7249ee490d34f9657cf73515a0c062a2b24472a01539434ee3f45820,
0x20382a0c9557c88eb9255e796241433339e890385e60db7d24502c86d6432a5c063d52640f58928ebce07d0,
0x101cf5371281427ba33d9145e4797e10440069b698f687e8524f476270bbb27a370fa0ce259b30968ed84b1df0e051f49130ff79eea86b1731ff2a60d938561f0,
0xe772e69ae80103cff95324402e1565d87eeb8d907d06b7f70,
0x409082091090914a5da5025c156b0fab11,
0x4070d05074c5b970aa8ee63bed9262b05f0520204c31830674809eec92c77b8a437947d2ffc88c67bbb25359ef0f95117e5a97f5e6553487195fd035aed11a0fa3590edd63789020b88244d2cb81f5a94575ebc895b9bb53b8db5c39872,
0x101e2e79b20a003895e27ecdc5386d3fd0b4a997722c64f46e00d0d0dc7a2b68b1081a4b9276212d1db38099bcf79726bc3908a65865469bc39cc5c41290497eb2efb10d61f7582c43545502d13be90cb51b215f2d1f2401373c4d5cbdb55c0d0e03d492543abc623e58f24430c0,
0x8562af6ae28e9c60,
0x101bafc582854d173d95c564009ef4b4db67bb27d417cc19de368b399590042b3d610a488c9387268ff8dd5177237f08c3fc54dfad06808ac3c29ea415474934a8c615c3ab4f7053eb3bb27b5e6921b8fb9cab93e4f7b4231cba7b62358dac59066f68bbca6f0,
0x203c5a2f238284f7c6a78ad3d590be60cef19ccac93d619e9685244649c39347fc6ea91ba7f60e1346df0fb65715327b5ecbdd4d6bc3c29f71f73b9749a546309f06b397c8332545de4ababf0,
0x406bb8dfbf1acc608a849e02e583cc4c25bcd31e9a605acb01162f39d7bc8037b16447436b16e3c835f013e03d38f1,
0x407d54da91748b9efabe95ad100a06538911927007dae0a4513d89340e1f1022ee2be46ed95c541bdb11a14ed853d83c11953619781d27bf223258ef7d06441b81f4bfe05ce5e9f5e3486fc65147ea73cb4b26070,
0x96a06f0e35670,
0xab7cce89d3dfd0,
0x80f9da7a5a970230,
0x2031cc88ef1a21f4dce17087a0,
0x101b1b288848414432d01208759121e814ff8543ebc75288e173c489e207d422a8bb8af948b277d1b0ec293e0d5dfbf9c00d864087a82f68b836c0655bdd18b9642f70,
0x10186c32040743d417b52985c1b60339e55bdd24018b9782f70c82c80,
0x406abe7c2ad01978256e9c09c61f0a0e27dbbca88812559298ec98bce73dc8011b36e1,
0x15dcf4b4822373b0cf9388cf7ef3e05123e300454e261f9020cf8665783a2f03c54324490d60174f7e606ac693c5ac44e127c9cf0f0780d7890,
0xc1c03a4afc3e05c704f150c96b15e81a03e2ea1a08b2f940,
0x203ca67969454a8f1e60,
0x80f173df52eeb2f93caf91be4d951e7c0a22f2390d3602ea969a14ed8a3699f04a9164edc278993be8cf8171bb5ba58527c3a23258ef0ee4ba7d01f49340cf8845c01827c1aabd0b2b0f4adcfb059840ca98777d9f50772f4dc70744f896e401029c0ba9ec18118c92c84d0,
0x80e8bcf5875c0476b4ba06c0,
0x7173df59f16e4de7a2f2390d367c533e0944ec34337df3e110,
0x203ad88c9992e9913d78342e43811813d80ca0c41,
0x4069d0af2120a3acc94155572d8542d888a57213dc19115453cca2c3a6c4f8d60bdabb0cedb01f7ecd5ee8bb874c5901b12b8bdc6524660464cb91ebda83b82,
0x80d5e42bb0cecd5efe4e23b5a74ce9d1d25e2a6854cae3ab06c14f04019482e6a6c01f37b2f79194cc98c89035bebd43be8d62e4b2e98f8ab5c80,
0x101d0a1d5c4ca1840ec9573e350,
0x101e2e7beb0293e2d9f18e4d1791c3f90d3727a578cf1a39e1a3844f0b4714d9c61167c1301754b440ab18d1e6ff649c61a37de33522c9df44f132eaf19368b2a15851add387e33082a319999f1cc0f26e1b27566c9a067c7a2325a5d0e371514f4d89f2086428718830a1a040e03e6040407b00,
0x1018521a70ce974230,
0x203af410476e0af21e7ac27b0230ee0,
0xcf7d53a27c9b3e45d9a5863d88820,
0x2039f28a4305f11e2507725d0370e31df0,
0x80c2fccc464b1a22aa4ba87ec180268381787cf87c3a3e5283cb6362c98c8f6b77cd77210af3ce7d46e118b5240bf2761,
0x2035194da50c894aa50b22fd20d0dc90,
0x1a0f2da596d6ae7f4a88cbd453191ed6ef6858eb734366dbb3fac7e898f93e5d0ee7b8988ae745451a65452f421ae933acc1,
0x101d445732275b56cf986e383a271ae407e270296a36f2cc5341f2a726099a9f07851a474c0f51359be00d06d66d4d36b1]

def stepBlock15 : List Nat := [
0x21dcf72de2612b9cade58a8a34ca8a5e8435d2670,
0x406b5e5a8a9f3494cc8aeea3a2922588b3e5d0,
0x80d743cf9c165c3c544938e665ab0ba83cb636c60fb170baeef2a29aefa89f36f2f1d5c5563c94902fdb2ca553e6969451a471,
0x1ec6c90e423c012a0,
0x2254fe55b4bfe425aa18aa9d9f0966eae91,
0x4f6dc8b9cdb54913cd1c25fa8e240,
0x80f169d15e989935cf79613d76a46e056870976a4ee6d41244132c3ceb7d0e15e2c7e2e518c8846cf468bd3e595dc6e2619d9f84fc603d04402b74220d4c522310d844867d3df3e1f85203ec3c9f38caf995ccf99487861144423f021449d474693e7d12aa4f046d95d6affa2a668a8684d744d6659ba74caa9d3c2f4a0,
0x80fd3228b243d208a22149f25e164368fc4e0127d22a7251b0f26c52040655741734f7535370b108409f720,
0x371d38d7213814b61e8a6a404fe0,
0x80d7619c27a20b444a7d0a89e7d1341c810f6b7795113814d4b30db3be1edffc423701,
0x20372babcb4d328f2de0,
0x4078b30e93c820673e8d9988c1321e8a34497567c0bd0ff521edde89e8389f060b8e0e8562b907c0ebe79218a8f9593b1b9cbe33e91a70cbe5ae27009c0,
0x101a5c2201447130,
0x9878cacc176f0b6245e23f3e950,
0x124421efb81a2a1c0,
0xc3cb766946620d885dd2b2ffb12122bca1c0dfc922a60ccb67c05c5a9a2ec6d6e9fe4060bc1,
0x33ea5b5d0703e2041a03b27280,
0x2039988c96974fa13ea911f57e8b8a903609f5ae838af01f1020d013839465f35c2941,
0x1018a24b636d741e24ab781f10258c4009c02622010e906a0b0c8a400a6ef92cc5450194382e69fb37b0d526f0200,
0x10ce47e3eb2514fa0542e579195158f3e8d0,
0x101e2c8fcfa04338850f5b130869a93ccb8bf00fc90f320819a8c64423473e9d9f56b4db5771b0cf3eb509e882d9c4a0ec2e987f3eb15220,
0x80c5125b1ad3ca00acc16164bc50e533552c39876552330b139e6b851f6c1ed9d8ab137b032,
0x2039f5e87403621758efc4bf05c0ab0,
0x33704714e4c9413340,
0x2039f5cd7a62611f9f40c4f8cfc3d9b8a52d00749e2ff2bab144d461178b984277f32ff91987042168ee9b8b266464f9fdf046a8cc775d8675469ae09e882d7568e72c444c34fb07ee11f01518f3a57932918ca892721e8e128fc3b120bc5473ec53dd5709526c43614f0,
0x86a2f732c0d87620,
0x80cea2711279abfd20106dd47decae28729bed450ca0641641812e46e01ba4fb35472389629934a927d7cf726c14f0,
0x80f8b8910eb32a22124f1188a5cbc3f3ed14064e2899865eb6a8bed4ee6abc85d399a95f15f2,
0x33648087f4cece9ca97966a0,
0x80ca664465d950fb78368ab9f68b7b1,
0x3c5c339f6a82a2dad6a2a7db2cd89f053d2b893cd4ee68200ca3c2160dbaf5b503e13f2952550184f0aded3edd9f6684333b3ae52daf1e309e11a260d211319ee717494ffdc5223f60,
0x33ecd2780866bc75c0,
0x101d7a11f89f1f4ec33aee7d92ca8d8c1efcd4be4bfe6309ebca93c229105a8bc3fa309ef9fd8e56ccf9f70b0a841b04f88e8840ed5b057d5cfaadad40f9bd8652a2a7dca5332288a6a873021b40,
0x15cfacb636d6328fd807d0d8d1a03021881b40,
0x406a329ddf69a0342073221851942871920,
0x203dbc1928c061055cf9058bdaad8d6e93e7cb081,
0x4062325cfbd457a5d287188b2430a1a040e03e6040407b00,
0x80f678b23e95f1327d93c389f19d1c1c5102927d7a30871710417f45c9c04667688b0d3fd0b45fa8b2f4d77185924fba6b7331192c99a1e1a9750ded9f76c8ee644620d93dc53d363d7cfbe58a03179d452b8fcb3285c86443020681947027b00,
0x80c910878eb33e9c8a4345cb328dce5c86443020681947027b00,
0x407461428ab3b21e62280,
0x8645c83201752a2c7b7b299cbd307d3e258be2aa41,
0x20334ed36d79f25e106c382b8e458cf48a8bdee4af4d846e5dc57c23e1c1a3e90c0d8796c8987d78b835e2648333f0144e0c13f059612cfc25438c40564680d043d01f6977c0e82028f95ec15542e04e5810688a20,
0x2adcd3cba055cfacb697778490fa3ce17718b55f90e2a599924116b8ba6dc2c1217eb6ec7c0,
0x2038381089f86a2ed741da6db87f472d8d03e3da6329da1a015e86c6b2ff949f8899c2af9f1083a1b53c201708f0928b269e080dc27cfeb4fd922d017e79c3160,
0x2030fe17e6623258ef19be825d4fc56d89abb7841747630e34567d2ec51d221ec90b8e0e85b42c0fb90040e9f34cf61a593a5db1b8586d4f45ac17499187fc17e57431659c79c0,
0x2f612b93a561cba4e381a17c545405c5f740,
0x2b1cded50d4960d4cd4eac6823af365152df0684b3d5749562a869e947842e0ed3683,
0x2b4f5b6e967aa0163e411d63c7bb81454fcf13746860d07e9a86a34f5d2558abaa21a7a51e13681]

def stepBlock16 : List Nat := [
0x5b6973993231c3db280,
0x80d1d927ae013a18782ede132a1832efb80e95291595c74e34cfd98b909c04d8a5ba1379662994707d34cc75581e560c6d3f1d10a5a7acfc965c0b3f219676c36667e527b7f268690a2d632df3881,
0x80f8291e72bfd0f0544aecae4cc138ca1813f857700242ab97b9fe06c7bf9980,
0x16be3fc7b0aae194dc03020,
0x2033460c366501a7e62bfcc5e572558653d79812e42eb1,
0x407e9875996802445114a3d86411161fdb112796f9f9695972f0bbc724e95bdf50e32452d9811e57cd1694d8830acfcd7dfce006c3204fce6c6955dd846f34c7a3175ee591ee90475f204a9a8ce2ff2031f11,
0x101a0215f9b2bbeb499048a0d1889104ec219641336592b1e87f8c5fdfce006c4a9857b8641641611,
0x3720d5dc144f895b947b0d2cecae3cfcd48a27e63efe592b2a619c00,
0x80e7127e8a8d0a1e40273a5316b4063d841734651bd9af13793c1573f664a0,
0x101a2e712af8e081b2e3a71a6aa57d17c8211e8dcbb8af8da991a2f6059fa0c69436667e92a362e537429562629c00609006409f82a870c80,
0x20351b1729c4534c89a50e7a5594aa551257d21d342554399174d0dc9c1217eb6ec7c0,
0x17a26da3cc4565b80,
0x1abe13121e7eaa7954b5a06ba6b8ca84cf30c1d08ba6f44c12b6e0,
0x2f048f0add05752a2fb050096d2ae7f48e9a7b77b7b34cd67ea2bdcf64f06213f5911e8dcec92988da73c803681,
0x5f4a378c08b9c402e11e8dcafa230da8ec9db342b0fb5f2d76609db3df90,
0x1996ca5f6b8a5c7015e8a8d1b6973915a79b649918b2dc50,
0x97f3d9564fd95afa0695120c1a7949a078cbde401bd9bc92dac519cf200,
0x101cfb267ca38b9f7e87f23e55c8b799e268725524f518c8841040cf473f195dc6c3384fc60441ace24fcb67e7a89eafa1fa914fd36d741c7480f8f698c8812c73f5d6164aaf8640745f428d60174fd84548260bfcfda546537423225a04d04d681a0,
0x2035194da51462229b774644a54c80cbcbc25babaa08450dc9b6e17ec7c0,
0x36bf4c82b6d07e1f18f1dde544988b9d55cfa81f4b295bd8f698cac73f713dcb72785ee6209a4c4c0cd2dd5340a5a1165435d5b7267f44d080,
0xae4e65ceacb3d42224082cadb711e37b13c2f7f44626d08340ca80,
0x24812dd523c422278b6ef440,
0x58a7330915d4afb42679fbca6b66f626340ca8d089fbea842697d74b75be8d48e72b711,
0x19fc0f0fb90a58331882ff3dbfa3434b2f667a843c71,
0x101f0f8d23007545d4ab4f7ce32807c1d13f855194d460c8a54e25e1ed0bf0ab2de0609fb8b433f94cfe6c5085befae0,
0x15f48a275b4292670f15a9fc4ac70015dfb1e55488e64452a9c99662fb41e160421a4cf9600,
0x400ac72c1223999f2cbd5080,
0xb433f94cfe6c5085befae0,
0x80fdb89337914723b9ea3072c0352a7143407e69d4fb43aa4fe45752b2ded9702cfe55b927ee2cbcb40ce1c13882,
0xb0e663f8b410d0bebc7c2a670fb351e4dd80,
0x56b293ccf5fea10fe92cbd0,
0x5b93700f6cbf1f1b6a5bab6dc56131510,
0x7f89d53a7b4f5d4afff4fe967f433f958b6f689538b881,
0x80c3695b88223b3cf19b923976c88c1a93b2012f9f4930f5044b47b588bd3f752b2b8e15a9fc68c2288a7d38428939944fe667f52f548686b015163c2170cec57b8b4a2471,
0xd8e6c912db2c0b5886916cde6176eb409ac795060df4ebdcb23dd208ebe40953519c5443c60,
0x7d3e643071551277cae0da0ca22818134f823aee039ef5939d50b21d6d216ad8b65eee5e13ca5a00,
0xb273aa2d045b3b70,
0x2033acca88a79649e4013405727f62b7cd17278d3fb54d69fdcb4f6864503d8da12f0,
0x64013412beb3fb54d69fdcb4f6864503d8da12f0,
0xbae2d73b032734f0,
0x33fbd9009d65b42a6874f9fd8adfb449fe0b021,
0x2039f28a744fdb48f9e244c33b3faf49c45dceb442f527a20b7be9cb98d460d441066499c3c27e8c2bcfeb4bfc6789fb33b43b699e4806713fc524f3fc9919cb19321a1683aa34f0,
0x101ed91853fa2682b528f55bcb45d15cbc29ad0bb50,
0x4069a919cdfe276864c76d1fcd406713fd12d072bce1b34f88e2b270401540200da3d821f6b84bed7cda1335a5e288741702,
0x80c410c6847b9707eac851c8d7794ee793b28c0787f4ffd2518caaa2864083a92a6cb8bf5967faaf3dc9247c34f0c88651e9c1912ca52f0a7030a0,
0x130a15e2f09fd09778b6328a786440,
0x135665eb912dd5c7c422b6e0,
0x407c3cacae3b2298116b8dc0569ec1938ed9a3281d007c3416c0bf1720abdc217e9ff0ccfdb4508d4efaee6c5be0]

def stepBlock17 : List Nat := [
0x80cac856bda27fcb4e0700110a62a8f2e2efa6fc16268b670264e7b09ff08ca4cfdb4508d4efaee6c5be0,
0x20307472eaddfc066f3e46429ca1dce91f0cc634930f538798b22e727d3250407e9108cff76bf9ee7fd36ba0eb9fd5cea81f3190d06da5b03c645c97709562fd3fe10,
0x4078993f6d9fe6d7a27411f49f3ace5db22b6d39988c962091835885e8cc930f523127fa4a92ea1f82be8eb9a17bbc9e4e125fe3b520fd3fd9616e9f3fed470d99331da47f3501db19c16834f64e0808b60403904cff45ec078b0d8b59b40aa12f8da35c21f0,
0x407c3d9c674af13d1c02d0e7afcdff8c023971001ac913e92f5e526655b8101f198e4cc9bd18c09dfc2fc4b859111392348cb211945a829f534d89ff8faf7aece5d1e457c9f3aa2821f1b40,
0x4075b9988c164bf0849ed1691a064492a7df335f299be2ca7febafcf3d569ca12f06263162eee05cbdb9c9c7917e95f2429cb8b361e4b34a48fa80,
0x158eb195fb605fe7b57c6328922ef2bad8236d0795eda892c86d6694c54d28b0682ff44d66657274c785e94aa9df44966ef364f83f92863c51,
0x80f3f92ca8d24022989665c5b444d083e4afaa7c2b446928b0852ff3204cae55e2b3e7d45c9f3cc4d67d28e98f09ae9dc2,
0x188c3829c63149c4c3f2be8002de49a5eb70ac7025fe6265165ee338dede40dacd0,
0xc59287e67cdb30d9fa8b36b340,
0x188c11e93c44a14ba798a3cfb1272438af08c3f3ffd83a82f2adfa002fa6415b683a276f63da4c4dde544ad115ee7b3c21ea6263103a6578ea2e44d6680125e14b3b00660,
0x14e833aed3211f99434f388629c2007c09c1b587c5e27ff2bb67e13d0da801bb38cf13c2d38c2c92c61c09810e99db9276f30c5448044c263a17b9bf26419bd8f6120dacd12ae428236adfbe007a0,
0x203119cb33f3a64360,
0x101b95967d2327d9e5ae41541,
0xf0dc523385a4a9e5bf99358c50054c919121f86923a62e5e11781946590a06b4a7be8d5363d7d0066bfa1f964974c7c0,
0x62495f2647ac80bfd046d5162c82980,
0x101e264ffc4f108f9a79fb68e341c66d1ef7ae58535c0fa4ff086c88c1ac87c3e04c700fbf46f9d1780fa8022a39194d460c8a803af3e9e0bc15ec2c885dd8b14a8474015e5e55b3f57988bf21b4aae6804363345ca8b2ff3204afb36cb8b341e4fa8a480,
0x406882d4ba0ce230,
0x407c1436ca32994d19a84130989463cea40254c29d555805682eec589855c0ab7aa27075469e8a17743c8f15ebe951360a7a471,
0x6400bc1788bbc401a3049c1458811eab661d51361a7a28411b5b90b22ab97bd2031330f1a034d1,
0x40649ddf29631d2cdadeafa0320432ea1fc17367f72a44decd3d37bb00104b71aa3f60,
0x101ce208fb3c1796806b201403158058eb19773dc84474893612abb55de75480de7161e3403c85ee591046df74960f207aa19c5160,
0x355c955d74ef48b400,
0x10188ec6004ea08975a01ea6c33b566aa3ee29352d4c99d3cbf8ba2,
0x2033d02f8d9f388cabd7e690f200dfce0a29a0b000402b85dc6d0d172984f54751fc4ea8871d3da7c1b15140a6aadc859125d7baff3c81b07620,
0x406233d00ae1bdec3a13c33b3f1129c4a016bde168073b389f19e7928083404524f4b9fe2eb7457ecb77e06e1a4c2057402e2953068a7b2129126f3f60201aa0,
0x7e498a4265d51a0cc03f49fe2cb70,
0x72e3d7d2a26c14f0,
0x80f4cb0d97fd01352b7ac58368898955daa0f245b22832734f0,
0x1d9c4f8ce8e003015e7938c1713fa099b9389003f74fa02ae1342d74c286c2ba9603d21d89dd9a5ddc1e2790266d73e0,
0x40740590afd9c5c15c8762bee43b1d81a89c9462d9939f3b4f03e1a0f92d6ec58a8d9559380f22283301,
0x40647e7c9bc5cd3bcf840410e29b239a2306a15c37837e8cbfbef19d00951791619cac42fccb90a1eb1161ff5d6a024c3095bc7abb3eaadccc96098d79192a871282f48f4644f3bbe80a3405d5194d46223db6a8c88651e9c5dc231602343301cb13a6914513f4bf675721700,
0x80ccb90a52014d475a5cbe2cc3979629ea3d360dffaf0,
0x81f12e898394d4557f0a1f5cb930d993e9150406031679c0,
0x101a25b643ccd1cf04003f34f9662cb2f7a7b434cf94f4e043f03599139311d7979669451f1fcad4df4ae38f3,
0x80e03b7fccec1c37eba378f5910cc52665d0a0e1a271b83eac0f921b6594c9fd4065c3f1d595f41a453e1941f82ea73b2501a5fd280da23cbb8ff07d1cbd31d51796e2a51e53cdfa6c7af0,
0x12bf77d6913db611e91680af94a935a43a826663b97a7964696455414c2a21e32fa1,
0x93b03a55f1ac0985445a04d60,
0x5681aaa5542d0d58c300b7cee52efd0,
0xc873c6a03cea5775335a47e0afe4ae9cd9407d75409869f57e5d8ad0cb3933da514214a941126b312,
0xf0e37cc1388add1381507f81f407566c68e95cd004a04088f46e57cd946f8ed9a14cbd3df90740,
0x167f119cc11e05c3f1d1408512ef5cb0a643242425486d2bad8a88525838caae54a9411b325dcad4ed9f0bda50ce6c7f20,
0x203abe94cdc3e098c5c47a69e83555c03432ad9d9a6fd363d79de1,
0x203e2eade80c35e98989558b1b651c8d8b94c67c21070fe13f6d36ef30a01280dec1c269bfe6782328843e75af8689f4607db6d40713c21184f334cba147a46d110b4089459972143bf0d0535e748350d4b4835d77c019a3d023447d4737c8ba6daf4aa45562550d86fca7faf4d80,
0x627f5f834abc0f5839a544513cab7b09e157b8f51fe15127f614396b68783022a4f9ffb61f7b268cc7d30b182c86c089894f7188a913251fb1551,
0x111f51d1b95f37f09accf1dd0438689e812a35c161b08b311c2c0,
0x1019279cf4b53cea9435c50d87030590fd5fa910101fb0d53051,
0xb9eb55d9aa98fbb409d0b5ae7f7fe6e89a18343a4fe090a405eee5f11ea5a00,
0x4062309f1b48600f409909accf046590f57c071138a904c5028512c2896db42a4f77f06b489fde75480de7161e07a5a0be03ca6d62af76f60]

def stepBlock18 : List Nat := [
0x101ba8307e2686805ac3e3a0cbd50dec1d9759b786a4586710a01f07055fa0528a932200c35c6bf2acdffaf4d8676acd514f8fb8c84c5f83acc3996a6b6c988eb4f4fc0ee57da401b00,
0x10190a22c338cbe573d60df2b954e8a5080e07d32877c380079b76586c344355029576c893325826474c4aa86e01783bb94502a447d478796c5d363bc900556af86fe1b3d794f4d80,
0x4cab5090c20824852d98a192ee59f00,
0x80dbfe670de200f5c0faec06113b8689c72aafccc97850554371931f28af91652badd7e558f2502c659303cfa460b818258eaf38d9862ca083119cbc53,
0x80c26b3386f12ef5c0f9612743e90e56a315e18a34f04e01f431f82877178212022a05a88c27b3f8e66a1b42946a4103664bb9658eb3e1ce8e68a1983986cd278b26e4a59811,
0x33d9064ccf923c90c976292035d2842675040,
0x144b4d2f40a8740bdabe2a4130d707f097e6182478a8958c3012b8358ee43292efd8d45be8e72b031,
0x20325b4781e94cd5764a6aa5735158a008e4078d40c1cfeffe93a6860e69aaf84c21d35560c04834359c2f769e30045093ca2a42bb95f24b236271294907cd7c0e932d91ac49ecfed307f259c4a862a7f59c7b2cad0,
0x40623bbf36532d9784a03ca26f5bcb20f57c0dac52a42df244e2527b4c16712ad4554fed0e595b1a8ce3d50c0,
0x20309a95c6e6760f04650de2390f03e818b77ec657e6c9137a9ed9987f09a533f531a78c03b94b2352920faaa214a8193e9daf8b20f297bbc51,
0x80c4613d3a2bd223271026983c119493b9823603cdbe1fa06688f46e57c6d4d94ed9a14cbc0e93df902e6be0,
0x101c4908f2ee80e6d4d94f6051f4dc64a54b2f4cf0ffca03a198940ba2c9afb5fa3aa2abe2a37e53fd7a6c1811,
0x83f1ab74f965eccf8fe50879c5043160,
0x2034fec1f33ed967d1975729976fe90903bcdfab543f7681b2124f089d396be3164a45049646bb93571,
0x2d3c600201dc8249e124822d7dee158cf6005d2e05977eea72df7363881,
0x80c674061a048d7a2b7c4ce2e9d13f6d4aa79bf870841c00f0de134c1e572a2116b7d26586e8c0fa815b87e81721fe81a2bb6449992c77c74c46e03bd0354bfccd5037681c381f53267b5b42624548bba32ec5abe3efd50857450459c31679c0,
0xbce0496ef8fe1f82f4f57407e59ce9bc72100,
0xb4f78f57c840260fe13488f20b2b07db58258cda8d0,
0x84e3c740f6fa9040,
0x80c8f87c06f16a07f41efe056835cb68aa15aa81d3335dc6e2613e81e340edabea30987425a00,
0x8fc34a10f0302270,
0xc1fa19633c736a560adadac10,
0x10188c27c2933f4360,
0x80f8b91fa030e2657a503967edaf37f01c6e10838a840deffe2114604ac3e42040b50c5a35598b2956cc47ac004cba75055ec3eba07a9c6159352366b8972c238081ca646eef1cb7a81f2a3a07ec6a5040577339f50bce2270600,
0x80f278998bf0c4aa75f3c91a5e7d4b8460c0c3d3d00da67a88c6ffa8f943108102d1cfd988f32f35c4bc0e3c798f3b950,
0xc6c33c4dc68d5cc07a0cf56b98aea62da41e5082c855006d064315dd9235178f060de88b481ca50df19e843eeda44260,
0x94016d5672a878418a09207e0,
0x26eda74e1a1a088b77e983e14941819c61af78f081247e4100a5128cd0368fe50879c5043160,
0x203a4ef0cc4cffec2ed2cf5364ef3a08ad185adf3aad1aa750460dfa973de2cb3c231e0491ab32d1,
0x203ffef369e59a108a30d1aad5b879894a822b6b0,
0x80fffe262077860c73ccbfa5560ea6c9e8c28232aba08e9bf0927844ea0d673163d08b48e075046d44787721ce944e9ff1,
0x6d651cee588cfbc5092615ac65be0,
0x40600917142b35c473b50879966824a48229d41ba6316504556a09291f1290207d96c86095780d21,
0x203fff8998bf0c3c475f4bd16db78feb7997fa9f03504844228c266ae0b29b46ab6d475e8b011bf5aa75a8d8700488c2e5a41c2a6714129c2e948d7cf08124b346acf95541eb71d2d055679c3160,
0x411199e318b9b58fc174e8a115d2822206cb39d379c1cc316fb85045080,
0x203c5f864f7d5d7d2ffffeb1af537997f4aa824108a30482cf0368d57335410d37ed3999a2968263412d518ecdd2a73cc413211b0d3c6ac230f9fd41e670ba652d055669452a0,
0x4074109fffe193df50fef32ffa1d460c20abd9d04d43680c237c4e8bccc732d883186888713b1721f1fb568b56586083348f2955d1671e70c5955a36209afd0778d07b0,
0x203a09cd0427c327bea23cbb917534aa36a1025546ca9e96bde1e84cc77d5a36a0fa1c63033b4617865682032f72f28e18c0e828a29e3453dd23b90,
0x101ecd2ba383cc2b8037f4133084746727d1af95ea5821b83062243f75aa5ac41e5a067023076d0ca53b40a40,
0x6c13fba1a15f65aaac6e0c0550,
0x1080118040fb4d90422af00,
0x1724de451691f0f4568823a3dd7b463946c55a2ab4c0d682930ca5036ef8508930af832df3881,
0x723bc233fb456aa7254f3092a0a6bcf9f2ece17c45eb2bb51c35ac1cdfb41180,
0x29542b50fad8eea9c9522d39324edb9c62d4151ace45dcbbcf3d4a0a6f270,
0x13dd0506a6cb0,
0x80e827b406145cf7d4f102ea9ff9f0da8eea9bcce41bbcaf89857250adccd5aa82ab254e288e1b9d23e9fe8266f86e4f1fca507e54159518ecdd2b320fdf441ee979838e556941490,
0x80d463b518374acc853c3f76c24480,
0x20320e7a8801c0d5b9982e97d4de6eff9385792aa0aea0fa0b0b6e8283eb87d6a3527266194a62c2314149fb45568d8a6ff9dc92b2a7c86930c2]

def stepBlock19 : List Nat := [
0x1898673d00a438a0,
0x80f17899e19ffe827b048f34aa8eea9d2f5ae8d05a68c1f0189fa17d56efe78d25bc4ed415db4a2521ae6feae9856a8f13705a0b2b772500,
0x8cc823fc81133bc950c20e24f62442997a5f784318092aee0fc5bfa78c548f87d92463aea3db27cd256db280,
0x4073325a274aa8ee4be4ed254f80c4fd86daa56e773a63fca488a5938644f236587b6c13e4d139aca7123e60,
0x80d16f34aa8eeadccc9615c421f024393b43eb64ab475909c99dce316a0b8a27c82a0bacf627f3b277ee1913c810,
0x203ad8ce82f2f38eed9a38057fe8266e4e0fcbe57a96083cd5370a0a2add75831339543600da5770,
0x5e123342125d00df51e843eec1c4260,
0x35c8c34314953507e830528a0c0fe75442603c62980,
0x59fd8c008afee7d5fdf52239ccca0c2b27b5ece5e9e02db755d3de117c9b6824a049adf514e207a0,
0x5ea92fa1d4ef1921b464e550c343140fd06141815280,
0x6fa08b33bad801c5726e50da3df3023460db61e34ad2a22481,
0x20375e7683e4e5c33d27859db70f3d499a036dac7547aa30035809a3e478b974189a0c6b7ba7f3c0db5fbd064663b27f4f17514de4c100f5baa95c73c54419c3c60,
0x4c01ea9bdd33c39516baa19c73c0,
0x39f8ea9270d0365080,
0x80f17899e19cf11dc95553659e23cdf78cc2bbe07031ba06548bfbbfa0be86767e1488d5df5419572ec4ce49b3e1e7a9034515adaca0cebd550664d60341891e20,
0x40741a1c4cf0ce788eea9a8d7794cf11d78cf57857518592e0615e2ff1d316cecb2799a9606c0db50fa5fbbc0,
0x80c56a391a6ca63bc56a067e1ed346576792c93104c80b756425f996ca443271188eacdde7aa19c2fa6e17ac200b54f9b028bcc8f540a9ea1a0a88710,
0x33b0c5115b8eae17e8820f2949f0,
0x80db399cf49d2d889db8ba0b9870041a255fb32aaa8e0be4384d431df2999983018c2c9ec127906698328307f368f2961a0aae8b38697979c914098b506b6a4262a3084315e9d938d21,
0x1ac88792fe7973edc127506482212862cd4c91a0f94ccc62e2c0d1247a7864dc264f323d17e18afaf904b71060c55520c99192b6d942351,
0x101dc132eb22664b1dec201fe1fbbb3a0d8d1778f3b4fd881c488cbe1b2a31d41b50364bef081240fc100d3dd3ed6adcf9fdf64f58d9262af54e523ab8b2770b48bf2aeab37d0c5a2d1e71c10b3f9d5982ba0,
0x407700874abf764e43eedf8426c960,
0x63619c000072afd177ec9da443884c5f4145507b1b2f678b5cc5147497740d8a1020157ec915d1a622b04b5a23585e2506f52ffe75442603c62980,
0x2c355c84c65bf2e0aafc62e71c10ab0ec7c95c930a9db1,
0x406789abf16fbdd78cd8403ff035c16ce66a8352cb3dd06e433c6e83820de0ca0bd3d0b240ef6838b37c4d59ddab97e207aae4f20b8c81affbb13196eaa01ea045d95cbe2b0e71c0,
0x18dfa004c6e766cb4468e95cd6aa00465e78c06ddec100574300ee526dd1ac6b0544bc44bf41bd0,
0x541137142243b23a8cc895be0,
0x203a0d2e2f9e15bcf947c303f9044120ccbfbcf81ae0aa621133581f4741a9a0e4b2c26913b33a3c27fd02b5cc53e775340f64e5cda756bc593a7d0736664b2aacccf4ef08124100be402006d7a9ffcfbd2615a0e8a673166c079c60cb043700,
0x10192c779550fa486c797f150c614f0,
0x10180762604d27f36ec1da2d2608d9422865dd7dae62993b2f7a776c260a0ecdaf34cdce0dc2589f1ac241b7eb958aba6f0,
0xea84f7b5ab95fcdf72b3974830d62a21,
0x203384ceec9fd3a2727cabe87e318eac9f4def1dfa2af41e14684de96c4c130d998abaa807aaf04ae4c8f67bdb034d5fe73c51619c0,
0x80d106b41e5b0fd9e472bff055b230d5724e743f260ece2ea18c298c1c81a3b275651686430254695f6d86b2922895a614faebfc48919710c65883520,
0xdb230d43f26018c2987564063a80,
0x1a0f4ecd70f6713c0d283da5159dd9382a0c93364c1a4a7a7b9d58a78c63681,
0x1a0f68c93270,
0x73eb3bb27dce89e592a1916be9c247a3755022d0044e26fac83d16d1,
0x2030cf1bd5f704f6051c72d07c4f777cafd8c6218ca24a83eb2bf672209d984d84aaeaa31aca683f2c28c355c9f5c983b392a6a48853183818c80c6a4bfcb1119710,
0x19ce8362ea3343b281a86495e451f5c9108798fb234523b90,
0x40612817e664b1df8b03403e9273518890d8aca1e81683b2bcc190bd897c56daf67eb8c16d60a2cea40696a42647b6be47933da51a22b826a0,
0x4078b9f28a2f9e2834b41d5f0cc9e2b4121042550cc3f88f46e8b05dd53e06b8211436a554d880686e07bc2c0a0eed07f6663be1e4a3e97fe4832241420164f2c252eaa102b2d88146539d489628944af0ac0,
0x88fa8e2280204c0628530464a8ceac3190fca7db24363279858dc70,
0x2036f6ab7b95eaabb9dfb245036bd0b8e241b6aa465455f048263bd7a2a32eb108409f720,
0x60bc65664fac4412a68a89c26384e1ed1,
0x1018ad106b118ebc4c61a01d4fba5b223950826da8bf80787e75f1610c0a18c020d9bab27744d6a3ee54215a2e67c25992c408b184e09be64b0d24fb8d1,
0x97a517cbe514874dac58ba8b7b26f0,
0x1018ccf583395881d8cbb0854dbf8af8a5d9d08673bb2744e05157d1010fc631d5930626949020a10ec17fbc6ae9c60,
0x20319fba3ad842a6deada108ece84439b4584f5e0b987bca43631477f25fd6d66be70e882bcb3456a697e257cd757e2ae4e5ad7d26fb6949fd94f887dcc690854b2969233b8e21e31]

def stepBlock20 : List Nat := [
0x20338612e2e48259fd26c56cc820504d424ce6fcf912ab0,
0x80e84134109c5befc4ca072cf2455bbcc03dc154f158fa82f9836d12b2649673008564904230383197980bb2eab47420d168610a112ecf40837b9804d27ff4070d2baa359387cf4ae004b20f435cfe016ac87e319cbe845219c65e7702354050041101421d0,
0x80c3385ff341ff4820cc2066730d29529b94f26018c4deeac040983134a09831,
0x101dd51b79de5b0bc142313867ae58587e578b918a5e54f7b6419b59b7a8bfdcacdec8705309bd45b96f3cd1e313ca786a9dd2,
0x17af2be5c8c524524bfbc61491b310a0,
0x10192da399d0578271959a846ad5c5dcec0d182c9c712638c2391508e45f9ff22a4c24507aa2ba4f40,
0x101d0826845b8998be78a030e252b74aa00ef38eec5620819d4cfa82f9834c267364700856491f002b8524465d57ba3bf98bed08f5781bdaadee52bfb9e4402e516be6398c0e20c21641214b0508e4a61ea85fa611ff0,
0x41e9bdca1f3d4b849460b81,
0x6738b31d6ba2c4fd0,
0x4078b01608f5bf8be2b0b745fa1ce22073afd8aeefdd787111616e3881f505f306984ce6c8e010ac8d46e77b2355cf5c8ea1b031979823e62148871b512605754ab6b35c35a27de7fb31a58c65dad4d4e704a621e835f94249eca87d8b27a12297768f3bf6be7f4844e034f936f8ff94826f88e349cbcf80,
0x1cfc7549bb0c9c940426133588ce410,
0x80e4e0290728be111dcf80c9da7120f0efcbbed78fa8d0945fc733a1d2b643a30026082c3478a6fe595f1,
0xbf8e56c10e9fb8ff1140,
0x80e75bafa4125105a02c39455f52be0509546786f77f6c95c838942499cface31f242f73e5200212b8ea8bfd42593580b570f11a3048ca1e332e82b0b6df7c630a6daeadd00a8d19b90,
0x80f163356e02d03e2f8ad8947d417cc19de2613398042a0c65486938baaf7470ee8078ee7c00df424dbce9a26fbed09767da1e1b02aacdf2ce5122695bfb9ed7db22394e7d7ef98c25575259cf94db4b2105925303c4465d00a8d19b90,
0x2897544b0b072f2f969fdcc9e84f3a5a953cb3543304abb108905ea3bc2909c5624a865f11b399c821c12a7993ecb813076b70b81,
0x80df00ef88200115fb186f52c728892a132c185596bb71e3bcb02be21a2a73966f30cfee6463d4bdcb23dd208fbe40955d19c5462320,
0x67f72ea83d4f54bddb0e2120d81d0,
0x3426d96a54e1982544707b0,
0x101a59345a578b5b8be3164401a2e697ff4ab2323cee46546f3c756d680129868720d09c547238982ddf50300d4aa44200d5a5bbb7612e4b6d2289612a59dd29200,
0x101c0cc139827102924e384196ca20877e63aa13e3ba08463509d490ae381420d480197649394d6b993953c1675758a044f64dec0255a4c08bdf1aa238f51ff37cd6a61e920c6e9870ad61,
0x58a33ad4791520d9c68130e113861e410c6e022c6aad20,
0x6178952081edec897b022061270,
0x6f391e331f51382a13edf40e01ff98c6c47a140c7713834a7c496f12d9984cb81351259c82f602f16dd2f15894c9dd53b15d1,
0x4d284e25bbe24498661332dc50,
0x103eea8eb5c8885270854d53b3f7c01045dde704f5d5e88900950a1685131dd0425bdb42810228c688ec511ad23ff8d5ad479124068130e161ec6e0,
0x1d6a3c86ce8b613864e37e0,
0x4df9212a271988f882f112d97020,
0x6138e329f34eb9f37be002726550a343d8e0a8523429564e6b88b625ee0b942a42842c0ae3060,
0x80c0fd4cd3f081b75dcef5bf183509fc88875a3a14ca8e465339ebbc580940c9ff7c434e13832441057035851a8aa783c9fdca5a067aa0802cc40,
0x184ede951ef004cf81456b19882b0d010bccca5d1040dfa54b32a7951a88134c655a8a327113e60,
0x5d7ccf3201a711f914324a00a86f4b94bc56d787904e0ca9f1038254f2774ce410,
0x20d870525e1a52a15295e1ff104952cabce54b1b3aa400684e374a3ba581ab2db5d825b1,
0x8a21ff55e6aaf07e71e295e737751ba585eb6d2ded4b08c6dd29200,
0x10181fa99a7e105dd8e138823641d828e465362c2efadc27a965ae28c1cb00d19765572848680fd42a175475aa767f79cbabd012a154d0ab5902854b22927a1972bba0,
0xc8a4b95af37209c5277c45ff12d917a7020,
0x3fe4288118f145587b0,
0x194509563671ec4e04aa3b9951,
0x16e4b5e93ecd271385fed9d131add2cd560eac40,
0x2039fdc81f31a1046c83b0578ee6f62c5e2d6ed1d757aa9e5a827a0108922e2ae96b51d0120cc34892c2de066d68a15aaa7261c82984e7cf232030aa5ebc3a2d9f98380e0a858342bd85eb59427196f69ee374a79d11f15b6d163329e8d6e0,
0x406adcd3a9fa9b642ec663fc8b0d10bca3372d1c37ab450a74bbaf17bb50ac413b37c1e50b15bd2a3dc822d62179bf32745b44b64e402e0b99741e2296158e802fa67c5660bca98e660,
0x101f8f42706737e5d8f764e2088b6e3eedd7b9be0f50e61,
0x8551d80be1775e219d0b255bd8940386a6fe0a59c1fdda6ac2cb6568e0dcde3da158af4b51b2859bc1542790,
0x203a168d0b26139a71c6b12a9bf82e79decb651043be0dcbbb8e0f0a588d9d608350588f25a13c86737ee8a19e64e2323228b65aee4670289bfe5dbf2cdf1378f571f73e30616c0,
0x1a16a8cf840d38e358954db39df06e5d867a13484f0,
0x40742d984e38d624a7ff38567341dccef8373f4855e0dcab098379a79b74ea10bf9424cc23fec6a351a08b7a83c9388ae7911ec59158b52701a2d146d0,
0x2037dcac3e2f55cd07dbe0f1e536e8dd3239018b22caa85462176ae5e10,
0x20351c8d8b260ba154e84a30ab69c4a9642f76d523a538704fe5d2c60560c915b14f1c4b202]

def stepBlock21 : List Nat := [
0x36a91d2927f2e82c42b1dfd5b14f0b8b202,
0xa5737738588d1d2e05229dfc5e25ca5e2bb691dc7924222270654f881c123e93ba67208d41,
0x18eee7b51388926ce0,
0x80e06c585dd7882a9575c0651344804c89c9dcb0bb01f833285cb9be85d2ec516d018c9c024a9e85da4fd38f323c9749c866c685e30bcd5a5bdb76118cb6d24096124310,
0x80c7f97966fe44f9290c49ff7c4162138efeae0a786b0a9d939ae35f897aad7fab644c1541,
0x101bf81a71c68c1a8821dfd183c29650be517196cb71d069ca3770c2a1b8a34044c07d68cc9c04d16cb5c7cc7209cc01e23324609240a7977f0,
0x203b8e6ff1396a0641a2ec30a88c2e60395e4898cca28a3b63a5cc911813c8ac0d02,
0x80c0fd0b75fc0d38e329fa9d8905fadccc460b25fedb20410efc3f0374953ef0df3440f0804a58e59c9f4ca25217bbd8cd781a1708ce85ea0fd5dc33285faa39194eefb4d286023fcbca7d21b6b778fc3df9243ee5e198298cae134f8963b63131cb32456c53c0,
0x11ff65cbc8f3ec6313a6ef2176b01d53e9921f4169f3aa4b1,
0x506b6798511a57f0,
0x80e3bb5b1a557f85c2e1376d44c3cb2b628f0,
0x20334e88e6490be588d2a9e1ac35e0686230bc4a95c394057b36a40e5792fc0,
0x1b02caa0e80781f00,
0x2a9c4aabb8e39757b01dd15ed660125b6cc03320,
0x573d2100b9d501a0e8932f260,
0xc0c03aa796a87e0ee0cc83c3aaa18acbd44d54382863b2bade4273d8c852685e2ce89d6638e0,
0x6faae09482bff285dd42f0,
0x184eb9eb7d0c66811cd1b2e2a211d32212ec6a190aa7a194c3f07741e50c257d4b71f638cfa18682fa19295a1,
0x101e670de14169c72a267a0a9679264e6994d1ba1e3c0e00ba4fc63fe5174673513891,
0x20381c8d77a6ca6cc54331618adf432d9fe92ec2e21a41a77baf524c56824f284fd4d4c740f02bd954e5790,
0x203ede735320,
0x2be47355d0a6112521111445d348b148877f4b4aa00,
0x40771cda9ca26cba5fc0fc4939ec451033922c5a5fbfa302792d41,
0x80f7b99f0c202e3e0a9e68b93d0cf75609c0a0fdef2803d0d047f9e786dac07f9273f0a0b1f06da7e40b142fcdf7f5703580,
0x1018ff9f43ce67d89d30db580fa65f24e7e1416982db4fc89108c2fcdcb7b55c2cc0d633e10c3bff2dbb249022b80510ed17710,
0x80c0f83719f5e8aec65e754f4349b8fb1e5d1ae51b3d0709e95815f2249cf6294d16ce8ee19c99108d626974604f2cf8be6effcbf989240a970e060e8b7c8d61,
0x31df6d2862227112517f153c6ce38eeff24810,
0x1d540783201f00e80,
0x406a9ebb95f1758a25471d0d950123c03dadb6601bfc4ccbf524902cdfbfab81ac2d61,
0x101c8e42737608000a0c2a190b8fe4ebb7da9a29224a7ac53d4296b50be0a97f871ca152481ec66808ae80c332bce024b6cac0fe1d41c4160,
0x81f01802f5be7fa868ad84121d0d5520d30fc1dc825079434d00e77ceaa86ba950b5d2d4199435185f43590,
0x733c5751c02a5fe51d39a40f07063b3dada8ce0e06a2f98be60,
0x407030bf5b69ccc460b25847a182b8fb7efbccf977a19a8e3a686c205d8386f1b8c86b4f27caf99a92fc7e11dc4397f31a2e347c50d961f356bb44d42cd8b889800cec85492149c740,
0x4af012333aee160dcc7b2e02a4770280a84996aa3f16ad68a078b77d5f21b43685da11dd6ad2ec951d13059a6ccb012d6c92a2501174f7af89a91b627315fa492,
0x33bc5e5faa387a2a3af18ba1,
0x53feefc799e8ea8e21f35617136597780,
0x4069fc37e6703a58e0aa05402fbb1ca44e7e273463a8d0c8e130286e355e86ea01889b5cf4e3888b0d6d5ab18d6ad2ec8fb4d7ca911301d6200cdd5d184bcdb0ef10005c520,
0xa5927fccf9a9ba00a821e86dae69bbc1d0de4aba70e2789470d4d47514de30,
0x10182104406f60f90d4a02b1cab4e79f3525fa653b437d10e9b29dcf48e39c0a06fa12a6a68ef3b34aac4bb42646926eac5c44c0067642a453f0c9f657072c1d29090,
0x10199fd8f71f46b67a0d2bd11a3c50953adc63b883444e34bb672304a2853c8c928bb598d3be80230382a7c9f6676c1c30d5892e8d0,
0x80c7fd979f43ce67d03363203bae85601538384c1082a5b93370be5bdaae1d896606b0be86492ab9d660288769428b891,
0x1a1c2ec753c8ecf2340,
0x8955770051c72eb14dfb3da22aa0259dcb6d3b5fa43430058b0b376b31991da1,
0x21e0ead3b01295e5b6bcf01dd5608e641c0,
0x2a9c201d20068d1c2a58b161956cb6c7b702a4e61f32853406b319950e57e42dfcced6a7b541,
0x185f43910,
0x40fccb540390eb7d0c656fb65c5cd28733439db588ef774d54694270f1527a15fa6926ce9dca286a7c010466621a71925500d225a4882dc8574d328c163ece4167e3ba0,
0x40693159cd060b8244af03b90be70ad1a478135be4d02bf1]

def stepBlock22 : List Nat := [
0x20303f430584f436971e11d47235dec5d3653b9e67e870243e270a4c491c72d5be8712225b1cc12e3d0e3546520503a001c849785b43a52183fa1d0d0c65b3d8cafd0d55b2e219e4e912db395e7d045d3f84343a634a52c956cc7705438e12a680a2ad6654ea155f8664db143959cc0,
0x685958258aaa14cc8542260e0,
0xac760d867b33ea7a138f0a47f1f406941c11de2df225543ad54e9b9478964d5988e166c244e86f90a90adabdbe06d4883d02a379854b10d13b9ff2,
0x6efd8cafee71c9ec2733e11dc7a536755105ad7a9741c822e92740704a3ce05171fcfa729ca0038a12bc368762bb7182806157f6c92aa7ca057c4e28ee0f4c68df2145a0,
0x41c8038a16f7bae0500ea1f06aa4fc07885e6013655817eb7ba6dbb649403ca63cd841dbeff3d30e0,
0x106e5e808c36ae7736594be7edaa781,
0x103f09f7b973061017cee198a9d302877b365d1ffc888753661cfcb6f01750,
0x15dc2db782784eb7c0bf97dee1854f8b31f05ceeaa7a5e022402a1dc97650f06368322179cc09904e5d34b3f86b0cd84bfe5afbafd859cc4c3466cbb0026553ac0cd0,
0x275430d0f9ab0b89b2cbbc1571,
0x2c7c5bb45a5a2f3b3e879207d1b3a286788ca6d0a599c8ce289cb808988a20b6447c166042c4bfa37c0,
0x39bcdf367e760a71194da14b33918b11c51382c113116c0,
0x15d0f021129206d2f04f460,
0x19db3f1386676afd5e72f4565d1b79eb1231aac287aad9cff1313138ec1d4ed12990,
0xc77ed99fd8eb7cd2ae3b554b741a82c61d0f464b8f55fd35b3723bd4b21273e46045114c47a1ecd0f368792904546c0,
0x40607e3bd0f77b669565e7d0f39794b72ae80f9bfe7b6f4bd44be1320f6923c930471fca397e051dd56507f888f9f16fdfad4bcb38557d0ab525dbcbfe7521a2c32e65774e7f2f1504e1780,
0x140e2b80f8e2b9c160884fef0,
0x4070bd2b989fb42814f4c3032f8ab6b4c3a979fe7b43e5e5ba467c7947eb47755913212,
0x30bc7fd984fa1e765b4b07150ea87d2cab92f888f3054ad31311d087697c4aa01,
0x267c0f8134ef5cf2cb550f14333b6981d1e87c2254c35985f2ded37ea1f6ec7b8fb3e8626a20b003247ace87a249cc380887aafe94452b4c820ef471d2a1fd9942879b18d43d59dd584af5e70,
0x1a1f8aa7d1abfe0,
0x100c3dc47c48e097a2a72d2564b5b7f6c70d2269e8c024220,
0x14dcbcf4792bcb311d84c2c0,
0x80c4791134073ec7213d33e600b5d3bc93bd144c7b13f350fe6398dd24fb324c94b541c61f633324a75f244e8687fbac4ac12c5550a6642a113072eb1,
0x195e756bce024ac1de10555f9f5355a41a18d4fb4b249434b400,
0xcec33b2e0392a775448eb9d5a200ce303c39a31d27eea0ccb14ca147ccde499898d1016731b62bf2f8aa680b8adabd0,
0x17de885c2d733203c7dd2c52854cdc5582f38351,
0x379e402aac0cc8550a60e4220,
0x2dd5337125e0,
0xc7349757a42a42c0,
0x101b2e6442a79a0b4e807881721ae754609d532c9c10099f540169da87566794409aaec7e70be418619fbdf288324335930c85a14f7440da208806457510552b01e11516b9d208e1c0a3cb4a6296a0c2fa4e466494e0,
0x20344aec8c199041c0a20446a107ff78833bc1901,
0x3db026aaf7dcdf8c391dfac7dfe7b53c7c14b01e1172884249d6b8eaa1f35617136597780,
0xc2f65f5dc25404d86098028471c7bb4682ce9bf51097df91c4ed7e910baf4475449d2a16b8e383c31d247c26262bc1534d9d4405afc9cc6d80,
0x4064b6aa5df8d7e9ad8eaa1f35617136597780,
0x686d207e85bb43a908ee3ccfd0e04bbd6fa1dacefa1faadfa1e28073bed175ed8e85107409a5a833130288536b1c84c1d18eed54694bf52de7753e885a895d00c11292f4419f7a4287780ae0,
0x1b58e429da44aeb7208949707061a154074d042cb689616acd977bef416485127e90ae6ac9844380,
0xa1b79a0bc67f21f3021f2447b926d21124c85d07c67ca0,
0x1edae830b06248448f91b4912bb72487c09cfb959b00b89840,
0x209cfb959b00b89840,
0x11c4a21af6e7392753e2cb7f9f4439a220d10f45e1941810e3c474c87ca7c60,
0x18de0f67c63827ca0,
0x3db4be24f7de888287c2f1724c08da511c44a8892c7c511741f5205b307dfe1a43851060b89840,
0x45120adaba0b3cd2c4210e7c06912583c01a0fa8554ddbedafdaf80,
0x1edb792493d113676cfc33b9321c79a0bc21f3025c94476d2f48112b4074ea228af01593e509f7c692c82a286854d3551,
0x95a42733f444502ef9c4a986c27b3e425f445544ae8062066cf2f88de96a2fab26431917e7add41fa02106958824438d8667f3088b431c438f836c223fef3cc3507028b0d1,
0x25c50d3919f30939890,
0x80f43a9fbae81c6d062380f27c4e6d4d1e201e5e5b64d503db70,
0x28405f12fe110f2e4d05efdc783921f52dbdef6f85ac5e3824]

def stepBlock23 : List Nat := [
0x101c0c0bd10c5c798f25adf84fa1e2ba2f38816e43cc3b8848d16e7f81164efa22caedb7de52ed5a86f717217404e9b1e8093564d84154125118451288ca94b5c6291f708fa94dc781c90178870,
0x2038da0aed5d701781c2704e9b1e9cd29831909f9cda85f00f2ee76c9adaf70cdad479564,
0x76d14f8a82d1252de03cdd3e377f7ca1620,
0x80c588d3bbfb0b3d07ea2893370,
0x6bfd094b221f3e48b2b92198a2388e82be22813d21002317c08705e881447522a3e0cc02fe75c3208940,
0x10189e2d733ebb00f5ba23c99754c2857a1210681c1e2857093a038253e30143e529d0b177f0,
0x4070302ee3e8863446931e43ccf8cc2db43c5745e2dd848e20c3bbf367965eb8848d116511b53a013b562f087c0dcf3a23e88e6ca88b2cfcafa25b50590e33314f3301e585a71eda1977a934b30b24080,
0x2b1d869833fea89134e76e74cf48de617d807a5ef7c0decdacd0,
0x80d72222358e65ae9910e4f400ac69a0448c98c65a982b827e08db44852ee590bdcf29f615e3af488b8ede4b1c09d39cfda07a432a1,
0x101c11b569aaaf133ed61b9169bb1dc47ea488467c7b9941647582de156b9ed03833f5ee5b827d0e0f29f628912af1d7a45be8b8eddcf6b258e0416b574e73ee619f480,
0x1d6e5dcec2960cd448d12a4509723dc8a15639f22a0,
0x4f217597bbf471f0,
0x101a9f02e69dfc2c48ad2561510b201fbbd27cfb0d388b8c1edb5ccfc56434827f6bd1254ffc47cf83cce5b81453794b32117d60d3ed1,
0x269dfc2c48ad04a986c3cd1fb3d9f250112f6ba8b2dbe198a4061e340a24cb792493b024473fe790d04bdc70a0bcadedc7db59a0215f200b819c21daa6161530d1,
0x1a1243e49d516b164c099bc66223d201ff61e3c83400,
0x101ab784e2353e05cd3bf858949704ad013bf77a4f9d0f80fa892344895cf3bd6c1bad1449db58eb6a250b72206497d6242a90842c438dae67eeb0,
0x2e2b9c348b9ce4821f3fef887802c4b78d0ddfc381c51a65480501b373,
0x3a98c643c827dcb1d8a25b2790f887fd6f0588383bf9951df1,
0x20381d10c6890205cd3c277f01c66c80b6d0f15d17b0929fa98ce0d3f72cbd71091a2b4dde04e1787ce87d44a503e0185db2260b56e664b8ea4c950d066f4adcd0b35d6bf2ae895344ad2efb693252e48a04e1228dd89c790,
0x4069b0ee87eebec163d843e30ef31b82fe6bfc9f04b8d60f62b01f25ff8c3e440b265adc8b14cf4ada319d77927cc2b95f32783551,
0xc0e896211e886205c0606e18386f1ca93ed0e2ddd426fb6452850d32127e04592703bc67cbbd12d63682bb409d363d09479d372fe0,
0x20381d12c68973443184e084c1da62ddb3cdf5dcecafee722c64e30d6bcbbf247c93f73e00,
0x9f0341f63a9fb887e485d86666bed9ddafe0,
0x101f6852f72909a286d08c6ec944c17b8c343c8a6e9be068a4c0d93500f2b9e362046730a9308c18d02,
0x80e06031443102f09e897b44b1d0e2dce209799d8386f71022c85aedb7cdf6c8bca2ec64ebb42e8118249c4c09d9bcbbcd8f59b812a6c1e653c9dd1824a262ad16313535c25370,
0x1438f3449a17843e6d2964b923e40,
0x407e3971a8e108f77ff816481144cda220b3f43e19eb142cc82a0,
0xf6fc7e601be8ea89a34718bc55d43750,
0x4f626c7babbb80,
0x14e46aeb1e46150e139f71f16c9840,
0x50ab06c342c9450ac04127d50c70,
0x13e091de8c7ce8824eca6620,
0x65673144e14be3c6e3837d0d6d12f2ac0e08d040c0668d48ba8bf126f6bf44e55d6a26e8e142971f9229840,
0x383619ee1780870,
0x101c119733b070de11005c9704a9880870ccdf6c81ca7997708c124a1b37513573fa26173d0d00c744e967e87053d2b1f7ddc9404b525d680,
0x80e899211e074431a25888c5bb0968745f15e08cb99d8386fa26cb88413e4ad26fb645280e54b3757222119c4c67c128bb814513c6ef95f9b200244dec2b5b07c93262a685be8439f05a037945d381ea4b2f80341b5fa554d0,
0x32e351c2ffc19e0b267f27e94364386ac852b42fa00e00,
0x40611e06236c8a501ca71039c48e070b686fa4426482ef0ac57e89f25fcd4cf39d9b04d8f6ed16a0aecca7e1bd60,
0x203974abccbf8f82d51602176a614a8ade3c8dd0d2645145f6978e74ab951727816c1,
0x101c0e89eb443108e1bc1098384428d365316ec25a1db229407285737d460e702801c2da289fa884c385de8a027b1363d0ee5da0,
0x40687ebfdde11a32d50c34be08aa4b8f83300e7604f32fe0,
0x1a2848af0383c54077ca7c60,
0x80c578c29e381c1340379274079616bc50255b432ef40a18729514ebb6a7c4a2b9cb0,
0x80ccc6ae3e8a1a2c511fbfb02514450fb95e622fb778331430d1d0adc7a0f2ea245f99b0,
0x101a1f72bcbca1912f501f3e70,
0x80c58a23b9f82ee5e632a6635eff11a57bf451954e2bc61425528195787c415ade3e70e003e32a6441e472f0f2e7c4ad5d9caa23,
0x4069701dc0790fc0dc5682f0b9e194b45150a4a28e9ffb546826441bc03e41be70,
0x1a290dc154efa90fb8fbbcf2f430dadc0]

def stepBlock24 : List Nat := [
0x4062c469ce7ccc6b228df85eff0be59723ea6bc0c11b4790b20ca887a21c11d295bc7c40,
0x80e138131af7df452521fadd8b0bbb8f8aa55d14a4ffdaa3413220de01f20df3aa61,
0x1b18013196a611232609f82369d326a1641a71d414c1ff4c20,
0x63b4a4fd3095e632884e08a04096b027c7ba6a33f3a84380,
0x4062339621e5de8a63284c5868b9a29a9a739fa00ac8a0f7972b580,
0x203a00a99208dd6909d45a6903223a4940c8adf11f3ade0d233f3371,
0x1019a7e68a29ed891a71ff6825801bc3224181f3e70,
0x40333daee9080be33b9140439f04ed9f91535321c33745314f1ee2c01,
0xbc50383e54077c60,
0x34549a22495a225d48d2c7b3e8a8ab91d0,
0x24699ed2f79cee8de0,
0x101d10c60611e8a0b44f584f7b16fa1e2ba2f9252d6f51c8d36531d91638815a48d16e41a280d68114628a5a72d4539119c72625cf454171f454d34e88f40153243a6365eff33d8553b2b455107027e57a24e80e2ba9e0956d0e08c90aa433cf38905340,
0x80f85b57c0c5bc57612d346c23dc453411a4689b9779f26ef5c632b54f752cb65c516a049329e60d4ca3312839cdbfd549b02a24c84f4122cd0,
0x2031ff65d03132a822503353c56e08968f3656910534992eaf3056e4231e5183120d1617740,
0x407b75d60834b40,
0x2039a0b4eb7c4016c8f3fa8f500f11df4604f20,
0x80cd619595c1c1336ea597980,
0x80e06b9d0b9a744701e3a632458b49e61ee515650d006a17c01515a7312682a82df28abb23ebdba80efa792a9037230382697752cfe534a1,
0x110476e3fe0784c40f0cb5598eab1485a0b5a819bf718cd00a999a0e9200a29484a255da2e0e53bb772,
0xd4f68099dac79d726bf644c9dc664035acd2ad938e0,
0x10787349182d8145347b5c548f0,
0x80cefdcb58e3a9668aeaf319b0,
0x1704332a9facd268cf92571d169e80,
0xf1761e11d785a964b9d6b9b5bc43d15c5a2a8af3955457d54c8f5f55206e41a62e0deb32d5663ab41d1185380fda2511351605a025142144e7176929095c1cae94f2bbd5ab385,
0x3c5d73a8c5035c7a2c2a3600719e41a3220,
0x78bae7056a2c48ff9f46274a062656552c054f98208c9450aed1,
0x304cd04919563891deab4087d783dcb020,
0x25f084123bd10e7b960514daf1714ad099350,
0x4070308fc5fe3cc856f518a2b6c4d555e63458d944bd8b7d0f15c11a99a469b09140d888a9189a007089ba8b2b459198bef341ec1aa34822d6c35c658551a49ce6f5bf91d98d00376877814444136c90,
0x4076e50308e72c2326220a5ec51845688e5287078ba25d4298031b92229b63a2cc9770aa3b0fea1ee144c6d25396803ae9a83688a115d4b006adeb998e019f0560cca5d254b32a79932c93f91464648de1a74b920cc9264ba334968669340,
0x80e33a267aff926417490,
0x203f2f5485f8a259b0,
0x101db904781a8e46bbd36531deaff8ec40a3041446814022cccd4084bfda2cedcf4ba35e17eb7b3bb948675fa2b8a1ed191d7e74e1a8a23d16841e05b82377051694ffdaa2784512b96970,
0x662fa6347e92dd8faaec0b752151ef10,
0x10185f05ab7046a9b7966c3ef658ac908e916428219688a9c89eb2287b46545ad75e68a55fac7566fa9e0,
0x4066c0b91d70c5a6ecc72282a111528e33714f6bfa327a615ed569f58aafedb06cee88718f6df0,
0x4061c44591d83d5f3d5b85234552b087518cf7020b0678ea0fe5e4b1a3154f0a80f0516d6092dc057464af1afd140a788a99b975b6b2,
0x4e601913085d8ea118b6b9b109f4460,
0x406adc8b2076e4de461d2e996030efe8b6209e16dbe370bb05d29f25be6fa2dc98d1ff3f4bec8e409e431464328e92e1bf7034519815a7746849b45bddaa1ceb19b50e799cc338d8814c2c2a0,
0x80edc823dec5b9c4457ade45945c177e01cf8db3df289f9f7056430,
0x20313805685f7712fd5e0711aa8579dc3a9f38464aa75f722a73588d9cc1d31310,
0x80c028c3886b4c2b6a427e3de3e20,
0x4069315d1909113f4ff1464ac4520,
0x1bf20244664ac22a0,
0x267de1803b35aabb8d07b1e79c2479efbe3a848f2bf45c9010a2e6e434d00393fc46336df13d1250d3f345d16d8218cced426785a4e73972ea2eae7708c66e300fba07850a9cc5606a43de0,
0x16668058dd604624633757e18036c7dd03c2854e62b03521ef16b1,
0x1024a2eaa560b311503c3914c70,
0x185aede19ad00399a28bb39acefc379e77df6fe373b05c5e04125fa19bfc51786d7ee7a2eeadf314a2e48082ef1]

def stepBlock25 : List Nat := [
0x345d1e4e339a2a2f082a6770,
0x1018476f2a218bc335a0077c797f5bf57b0e2ccf3bbf4b210e1fd2f56cc52145e5adb4c164b874abefb7e90695e04127f8494320d54a2f4acc03918a00842f1381c46cecef221108c0,
0xadaf48a91eb29592051fd9991132461,
0x4076e417c16adf57b790be6253ef3d92124c56c8db7115f5a2f8b915194c77ac0781047f675e49459b561,
0x20b942610,
0x8cc2f1d4aa7d8e5f903c0b33fb19e24669f0,
0x2038198db2105517f55032b6c3b498af090b2a2bea67412d29780bd30a31994ff2ac47c0,
0x4075ddfec04471d0bd469b02fd56d2ca7f567a1028c02b219dc57638e0931119898bfb4dda523059b4f99e16d1,
0x5eda8bbae184c4d1e80,
0x80d91818ac7056119f740f130c7cd03c59898d1825587b02b584048ca46d3f7386783d02ccfedaa1573,
0x163ac8ce8bfa1788cd02b5273edd63a958e4b5c76a81e2075b03c56a4022ece65f136c3d91,
0x156e33a308cc97d722a63f6e2054f4ac47275294bec52467522c70d9e84220,
0x40617c148d14adcc1183e3abcf6cbf2eea11d56d4b3a1eb18a838575fb961420eaa302e430393fc2cc51835252d928c2a93a2e88912b0f6056bce10807cd46015b6c020,
0x80edc823b7918225925d3bf56fabcf6cb10e4bc3f8d1a25a5ebada8bea5210be8bf30b06e09dc6a4c9d428c336376e31a3fe20877efb18a43ad41940f0cdd70c6009209e82b072817eab69563210073cddb4b9118a092731338950,
0x101d971fec5210ca824ed044134457377579afb1,
0x406c3e7d2cb8ff4ba19805bad00813b6f750b1c40518850e8ffcc11f027a79718f6d5049cdd3779498ae2beaaf12f0185f0ed29fdb300,
0x4076e545c5a2f68476f2d5f5bcf6cba30e92febe1fe805b5e95a25a8c4afbe84c35c02ba080,
0x295cc4fd98e6312c910ca9820,
0x23fecbcfa2064eb12747ea316eecabba3f3f1e83e0c34d6ab80b9c5f29101c00,
0x80c411db8ffcc7541e051b0d261020cdd1c2e07a0c197f23500bc616066a45747038faf926f748e5b5c1,
0x83c0a3442a6c73a3a2136e587a0df0efb2d565513fb3e644a9898dce2f91,
0x2bd09d9e27522b51c0b8a5f5ab7c29445b48bc2,
0x11c059ea6cea08a466494e0,
0x6c8980b2f6c895fb0,
0x1416af4b1e9a0b4e30408c6f6a8c7e7e802d66e890a0ea31cd18f7338effdd519144e967a8c83d40d7816f8adab1a7e5f69b601d630005c520,
0xd18f6460abeb53be679d41a7dbe2ab1461cff3d0,
0x203304b7256e180de411e8c3a881da6e988d5eb9cf6cb056b8ec8c0c5da48202b08c0620956518d68c9363cbab17b2e7e2750b0380b3d221464d078146b1ce8f72c2c03d131d55f9adce30335b8a6263c98c1710,
0xcc77ac07875e7f6599c70224100,
0x68cabfec8cc75910bc8b00fdf3321580,
0x15b5e9151d6452b22c03fb3322260,
0x1c7fbb19cc9397620519668cbb3400e48cc99f548f31deb01e1d78599155b93867947f4fb322c51de1,
0x3464f4d1ed714df150,
0x4ab16399b8a799da59228f8ef8e7028d2cf9122558cec05be3bd37c56ac1332bfb0,
0xcd003934214dc5a99f548f12c3d14665d7eb6b19ff901466947e22a24e958fcdcb5fbef088f891331a24cca5e03e147cccb25e709681320,
0xa3f1277e63ce88f88540ac4561994b44bc0663ab3d1a2cba5c725a3,
0x80d639a295b9821a328863fddc7544b75b3973b785e6f94661498acce82f3d466d79aa32affb2086bf5b58cff238022c8059d19c4ab28cd2b5cdf2596810e915a9571,
0x406de411c4742ddd5f45f9659edc6897d18c68ca29658ff7621dcba8cea208edc7fd956a0f131d56290eb50657ee63c631562334901d22dac419a59f229cef8bb8ab193c8ab077a0,
0x406de411e8c5344b1adfabd96efcf61ccc7c97ac73a8518c677a591826a90870fe97a909e948519e5e189bb5a0074bf59a8863fddb970e201242f3e22f8d9e7bc2859514661498acce82f3d466d79a0224100,
0x100e97e08dbb0240,
0x3f3dd7a5bbd63b06bf75c0,
0x406d1417d1d91d421ddbd1a1532157eaf34fc3d79e07c15c5f0,
0x1198e764246698f36c990a760457ebf03706a8f9e21,
0x4069dd443774dc7111408a8ab28d127fe62fa635cd0194bac13e8d1a2b3a414e3f469034096edf25d06760d86aaca8c96677c06695863ead012dd3371,
0x4ffcc5f79a1908f217e2ae7dd68face95b0c9d55c1a56816c4c2c2a0,
0x80edc9bca0611e8c53abe8cfacbade230e63d98f8ae2dce21dfc8d51a0438b4c18fd1a45103b4dc180990cacd84b9d643b49c32048563d0330df1d1cd89786abc2933c46213cd3e88451ce6814695b8a68af9fb60993591de9a87efce8eca0,
0x1a6e0c06560627040,
0x101dbc05f7cf10e4c8db079a79e15b85c62fc5003e7ef9240,
0x101db937940c2388f0b08b038996c749a2fcd1a77778fed92b907126389a1f27fb54f7b220896e8b05a35098d73404f891cd3b2083f036399acb8d9ba61ccc2fa3ed34711834939bd6b2109e0e70]

def stepBlock26 : List Nat := [
0x80c16dbc13d8ea78ba5f64ef908b86a240,
0x101befa130b2c909262b2683a41343f47b296ebadc11733,
0x101c0daa0a7102de8d32d515d0e8be2bdb937904776e31a14888e03c69dfe0459bbce205b9234cba352b1d276bb0b09d51a75956b46ad9396fec16eb6deea02e546a935e7048a1eaa90ae6f5b445d0,
0x20356e82c6bc176304edbe77f9717417290694aa9af0cc1655b524dc2866e095dc18aa798c110319157516e9141d92,
0x40703388b726f2a34cd1ac62b8b792528a4447ff0658b100f1a705248d071280d68d4b469d4f50b0b51ad5f7d09868d5a4849315b4d450774e0661cd336d5294f419b5120,
0x40703388b726f208f46b9a34cd6f16f11d9601cddcf5d2fdd50a03cefe8d0245808c0940304fc048bc82b0620f9e90dc138e9549c3bb39b5933ea9a49200965977b9f02e8fe090b2e5b564152970,
0xee785adf0ea6aa0,
0x80d46aa0200069ae885f46c1ad92fbf9900d255014825a1dd488339056e4322310,
0x203b7f9acf0cd68cd0b20ce40c56bd999c123ea22b0ccbac55221ccb5450b8e83a28d8a6281000e5c9dd237e2b7cbdcf0b4e44c0a0c8bf8a7d2853522b01ef16d1,
0x101d1b25f7bc335a3345bf0241c4fae9590bd1ec28a8020dd0629f7c1cbe5a831662a71d21bdd3cb3ee4e4426df8bac0,
0xfd7024734ca561f16cf4543de1424c06a40ea4fa7520a80,
0x2034bacd678600e66833fbcd5bd3d52c7495e16bbfa36682c63b1f85ce123cf5863df24795fa368ac83390317f05af1586638233110d3015499922a03c741d132d5142a36287514251734200c019cbb340e910df929094ee5adc862a729c94411a0c44a4fa3de6a40,
0x406bd81cc3321d4f3acc85e00533e72e6801ca83123a7264e4a751f6640,
0x101b8f08f6e4de4be8965bc36af97ed687b59d1b56de37621df5c0907112b217a2a00851b65262b12279e59879a4100,
0x20311a4c56594244d34f3c5a5456579a7b24100,
0x17b296e8216f1f3c1f0c3a879fe7bd7ff78a16d17bf0,
0x10185f2b7cef8fc4d04ca8dc2338bee1713accc5072e8dcb3400e491d596aabd976e6f97f477e5a1155bde193895947d1519902f253befa725062821,
0x101ab74ef8ff76bd1d6c228269f5d7d130be8dd2edc63477c27dfd4f72e4cde6f99d829c464749c8c2b70b88e7afa2c416cc8e0,
0x20311af432d8e9268d45f9a376cc406003138258e5cb1df82c5522aeeb0d7c1c01ea5f237c7482c4e5a6f0,
0x2034150dc00f145ce7a0179824585910cc41c013a0,
0x78bf431272aee8f469d988944ef3f886ccc9742e0c1a8deb004be5988381220bcc1984cb512580127ccc1456024b717263751,
0x4062308ecbd5eefe8bf2be893db1f25f46f18cdcd972f21ff9bd03093ca2968df29df774dc713eb98c4b026bbb8575e7867da8f349384ca140b4d7944c976dfa3babfad4bcb385c6e5500cb106596312cd1617740,
0x1018e27d731885eb60ee41aee485f98337df9b4982c63ab834d0272223584f40720,
0x2036f2b72b2e3fd96975470159015d098673136e0eb3060,
0x101b7967708f6e4e09a70c749658aec7284c372ceb3beaa53989b703060,
0x7eb8cea7b67aeee6858f3adc35f650f51b47afdcb7ee056b297d1422266386875517f591bb80526884514919e80,
0x2035f44ab758ff5d439a0b6f23dc2c1392fa3869a324cfb0b29b5226bc5a41d49e82840e5b3e7bdc648ad4a642ff3d6420,
0x4066292946b19b5700,
0x4070308f6e4de5abeb7d1a668d7acb3d80f0a40b1103447a36e92f5f44a962b7a37ed1c17a18d1a8e13d6df5e73a1788a51c4404284c2fbd26e69912269a268a38a8990392cc2ce5a0efa790c32306fb6970,
0x80c86a84c230c83dba0,
0x80dbc92cadc8bb8554606de6e52f30be32c06357841317b557c1e617a7807b1c4b64fbead918d97c925471d05bac13ba858cd182464e95d546f388405b64b097474a4bd542827a31f03929e05e4b90ce451071f4379f592e499200,
0x101de35b925d1770aad6f3ac0b35e3de3b84120102771904479172fa6eb293419650de16927a4a7f41c95b4b18c6b12e50811f5228b6d2e494b0920fac0,
0x406155add24a84c2fbc86851926831221bc3f28fe4b1f4ba3740ac7df0,
0x5bca8e436e45dd9765f5784151c94f747290,
0x11223f263e3ce1589743329734cb92591924fe856a291325d69a8669547e60,
0x10181fa38cb79513d487fb71048c1ab8f76e2eebc5adcec357b2d00851b4677c208f638818131cdf93472985fafdd63dd5c1d408228e5a9de974dd9d8f02237255947e8e62acc930909c4a8e72e40,
0x101c0e8e32de54735a258977d6e76115f57b2c20a468f638931e5ca2111424509c1cfa421152f1651986f066830,
0x179c1228d5b80870,
0x80e060b6f2a27ae6e6af65a7f04260e13411014c2b9be2216bea6daa6c8ddb9705f36f6f2acc73d70ba53748b0d1cf66c7ae353904d82a050d2a450b2ffc0,
0x2fb79ddf5f13b2981676cff73c2c8b1a986192372870cdc5d8b44f329ecdf44c50,
0x407a1c5b9c440e8e8211dbca89eb9b8e21c5f57a7f04260e1341bef2993d6f29e345737e629b224f8bba3f50986d7f133d70255375e4a3a2b4c967e03705fcf39b1e9b02d415d992a4322690,
0x80e8e930308f9b96e4de49fc1098384d06f65c40e45790c2216bea6b4fbb00a97e994eee80b3008087ac444c33c7641e568031f24671521483512e0e62a72c1d227934a8a548496b450b1500,
0x27540dc9513211b4e71c0a8b343ded2e08ce09e6a28bebe691c88bc1,
0xda793ecd43f02fe0,
0x108f475149879cba357a2befd4755bcefed3fc44d18c9a219194c5f49048e45750052,
0x108e96421e8eb3c9e3e26898d1fd8cba8eab15cb8cb29591583,
0x102c08f90c964bc1798a4113f10ba10f475d68021e3f093eae29194a542201991d5457007bcee5044d0dc50,
0x4070308e0588f19a5efa10fc1dcbb6f1edc707ed2c175da042507817eb6d35eea3b0967abc66608b156027aa7bf807e4e7540fc9501991cb153ceb856c1580]

def stepBlock27 : List Nat := [
0x40703a3b281625952f1027ee5ce93d77c1c2aa611b5b69cd450c5a761c1de9fe32891a0bdf75454a8807f9db57985d859e28858b4bf7f4604f20,
0x80dc022d9cbc3e5e170a5f86959b5700,
0x101c0c0b3c3d2f21b8f20049e1f18bcd7c3f2ece798ccebb0795b69d1da52d3af8f38ff2f29f4b4f0e5d15c85dacff48a86452330523292ce2c5dfea814e8d625e2b476dc646ee198a78ad82b1d712e92349aeed1610287740,
0x101cb024329e7484485304fde99226a445adb4eba27fa465259e178589c1bbfcc516a814d12d1792441dd174d2d16191a48d21,
0x101d6da733092eff0e5d9fe5f29150d744c256a824692968ba699100,
0xe7e49c97f8aba3efd5068b0ac201c59193d7118f90,
0x1018b14df7c0def7d443fcbd6e77026db7477967f13568bce8f54a5a51df5ea9d61bea221db7ef798f5b7ecc0,
0x20303e05847faf8f38ffb2f3e8689bdefa88081e2d398c51dd7cbcc7adca3c0a6c9fb6e3083229198cc9fe05d621cbabe4d367f13bcefe27229392fdf6428e8b1541,
0x101d1dc5c7f5f1e7b2e9708040f001d31f7bdf57a6797adc4db6e6ef347859cb4d4f5c20,
0x20327e1542f9ade3fb2a85a6fa8cff168ab4f4bc86b9e9f94789cfc850fe2ae8812ac4d2f8e526aca39d7a5a5c8fdb59b76a8e1,
0x36e139895c20,
0x101c0eab97717cd6e0be9a71fff4609385ea5c1e47f4e0e82a931fa3c6c2f4df0,
0x101ef70c284e85eb2020254eaa563461c2840fe3ceb6754c41d46d844f94fc7529f83508bfca42f19bf5c31f1137421ef37a3525e32d31db1,
0xd5e55d5601cf14200a0ea35c0,
0x558289142a50ca844cc8560e0,
0x80c0f82e56432061629bf8befb83c5a77aeed1e64a39e198ff1d51e76bf85d385967b8a10751ae02b0051db459cbb4d96cd16f9a3d0acf3de7b46a4b22aa64be0,
0x2430ba202f3e0fd8ff4c335967bb0c19e33f0a1454e43a8b48d71fb22014e1947a17b47320,
0x15e895bc310e8f5259f219f7002ba99df8085a7a8fba02cd03c515033c7a69c83ac8e9f9fede9907e8f86a5020d9f8a24022e9ef5f135236c4e61dd1,
0x50488488ac24c4d35236c9f80,
0x347b17eb68b34877773da5ce2cf44a0,
0x2801db07ef7dd9ef0b14238e0ea9924d1ed7a08db27e0d4abf34fb6c19e4e616922915fb23ac9738b8850,
0x80ed3cc84416e6953d8efb03c5a3dcc5e77ef99cf58a02f0d1c31e75c026d82269cc3de6a40,
0x268db98c7ed47edef47bd472b204fcb1a8500ea07f1e7563e57facaa7629221787bccf844da2c6653d132490,
0x13469ffbdf5fd1f05198ab01fa3e58d5a7b200,
0x203a3c49af03c0584702c4b2a3b890c760ddb7c2c13b8e5621efbc9953e51e46abd1e550f9a351e958747ad20c1447d4a3e2cc77a6078150dd00,
0x101f4db50230a32fca63d7223c458eb213d08590780bc8be1ef2cca7459befc6720968b35137a9637da0d334a8df3489a647228e53d114910,
0x2035b64b914b244b3bbb8c32261955b69b9c5f348e47e631d1540a91ed00196799e2250b32e34d10977270,
0x23e13fd3452329ae24d10f277383320ec91c88970ac63a2e37df44a07e59e0fded17522b2,
0x101d6da765c5118a430f95a3eada793e99089f810f34e03f8ba6be4b7dfa7bad955ed0e3b1d243a47230661be61e52b514673891,
0x1deebb459d6c27febfedbf72dec80114472a3e8d1f651fa771385b8c6197e89090fe2059d5b736cbdf3f0fa86a49f95f969e6422db071d39932496a43323de2260,
0x171b6f27f4f92291a3c6c8f0,
0x80e07db4b208ebb459c43de651f368fba1542f84fe302d3ffd4c2f64523ad8b3e813efc6326e8fc3240db69cff0ef26884252472256d8e93388950ce50,
0x407c1ffe9d7aa946186863ef9e208a38370331f17640dd681946db0941de69b8e27b590a09f86a116f90b37eee4c100c5eccf3c73c54619c2320,
0x80c12217b593b0eabde15d3f0c3a1d426a11eb866e2b044df7ef3b834af31f2d37425e337a24a1,
0x20303eebf7baed06152f2025a84aa7a3f29030b14df88f34569e17aaf3ebd1fa6c82b02c6850a65aba000fd43fb8816751459b6e6d93f147edadb4fbfc3a352591cac9a19bae1919323490,
0x793f7f53c4f263ee0e7e4a94c30,
0x80eaebae0e78ac0052b67df75a010a3fade331a56dbd1c71345a43edd0df2163e3eee844269f80,
0x2030ba2020da7708b77e3a8983df42a2b6e315e4f47f508075a0,
0x80f17c47206162e341485e16cdf31b1d266888c0ef5251dc043c51501483cb37460a3fed5d51fe4e78be0057073e16bad0c351fd6775b0,
0x42a89fda7654cbbf7dc0,
0xf4e8f9b13f10,
0xde63ee7a03bfc66b4f7f08f82ccc341221c8000,
0x40299d02020270d9d248138e60e9ef58930bd0,
0x80c0f9825bf75f4bc23a596c71d008e21df4087c5e63a3f8e7966b3c333426e90034805a404cffa40696766b294705d06d14874c03f89c54e4cf2b70f95a4088392cc7279a29224c872853da2b02cf0,
0x44bc7c6c16c04660a109b2791d75f37cc3231,
0x203e2eebccebb8bcdda3c20f5363c6228d81fb0e18fc90c3227e37808c073d480c51469a020eb55d0c698d81de9032d367f3b2bf208108a186ed0932a8a11f74ef21360136755ba09fabf7d392830b5b8e2,
0x2eb4020c04c69838f84924983460,
0x80f3580389bb343d75bfc590fe3b29e6cfb9547823c64a2b17e0fa40e81a18e4fabf9d8092244da63bc77a1f8b482128400a672e9dc14819b454e6611a21d9c2a6d0c1ca1524a10]

def stepBlock28 : List Nat := [
0x9982a708ece5d875a8ab3da48d661d9a75d678ea4a791c895b63a0df2252e334d1,
0x60767f07d20a58d23e16692604b8b8383e2a0ab2302a82797cc5f33231,
0x2b983e49929a1863491acc381984110ab1d70,
0x2229482d0,
0x101b4e66a9c40a1e5b4831a41ac8a4510a20a03bc01c250bb1b740ca30,
0xd20e440a27428489209c1f07d0c59f7a80,
0x101e2c40b66a4fabf20627f483de9b6a5d94ec07948ca00388a317b6860983ef8ef11e47f89a736d98d94c0cf2321ae5460,
0x26e3daee3110b8dcefb3061a053c795f06808a80a48a115b36756716a4fd51362b84e44541aea0c4c04fa0,
0x20358f1f14819002083f0778acc6c0,
0x406401b1c86ebe902b4bf17d2094c6184bb4a9d69c348415a84c1ea5b12c7ac7f2407f674e3da008c05046d9c6c2285194845698efa424c3f158d1357323592a61d413691c88878be09e0,
0x406d3998492e603f7df1584b0f5e916cc722618a727b03932fd0,
0x20384fd36d4054bb6030bb2bf2510ec50c664a90a39e06d96dc599cba36ad1b497bc261048c39d6265fb394134f4c39e4ae347ebc35c2b0b4df7ef19ba1bd18fba10c0b8e2,
0x20300489c6e411d7a093d45cf16634f4b6f47390911e00f293197b310f25d2,
0x20303f8b200a426dbf21bafa5e45879c7f9a25f451e27029b1803ae62ff8c612b938a2d5dcf96c5d72a71f0a42adca60fb9e9886a3e49f424e7518ebd2166720adb51c8d3745a1adc6a2cc25f405a9440,
0x203a42ebafa5f8ba9ced24fa82fab21832e1030f418ca90d416993848289e833d06d37fd5c3bad5e2cfa73c120420c6514ccb9d1f534ecb459a7672825391d0,
0x1c30520817ea3d1872176dfda431e0,
0x407ec5ec0c7dd05e0302771837b9e67d9806b597f062ec9f554c6b8dea1a6c0563b68c522d345fa98a432abb0391cfdf8464374c9607aca24e20,
0x273c1c96b123e7fc2848a0,
0x147a01000a410f1c5fd2c07c0,
0x9e76960bd51fe66acea980,
0x80d6d3239cb6899c4e8ab667798b73af6282a052ac884207697da3a434da02775aa602500c1a271690db4358e70e0454871bc60561386f47cf32914e170d0be45bb456c616290ebe348a93bee493470ae5760,
0x40601d2b5cb4ae353fa5f48797588474d443a8f5dd1b673a9c9405e01a24665229b3ac00b5ebc73cc39210560029211a0214869bc64efe36f4858a43ab201,
0x80c0fd21845bbc3b573ce3fecbecf02e5640cd8c6314791798325186ff13e75d56b18dc06a7f49d73c6fe90fb6a153dee18509ddb012b9854fd10dbc1bb8e1dd372861d36d57cc7160,
0x66daab842dd38290,
0x13ab49723147070,
0x34be90bbd328c95e103e638b522169113335d93ebd197dd482a02f3d891524d04da292221e54da13cc89dc029e8de20,
0x5b12c794103f0,
0x450b839752f3407d6635329f07a516bbfdb3aa2ac6b44fd5b228a44bea6caa60,
0xa3422ef6cffa860f40ea44a972418467b9763ee06eb3579260eed21b61711,
0x8c76ff15635ab22aa64be0,
0x101a9f424304aae3ba444fa94e14480773900a857f48997081f27a87dc811df04b922b634d9489dd7f04528b5870689aef143b2b21,
0x101d22077b950521845ba13bb76a1530c205cafa2216dbc1bb8c0488015398743ba41a2911a849ea148a1554a3c88ab1d70,
0x60b0b92fe8d1873c0dd4e52046bb484d8dd7ee7903f519c35a23254661c76db438e4,
0x10190c8009be6b212387c5e015edecfc0a18dd6b07af42da255fb0165f0a835c71a6f4cad4522a450b83d2254bab2894f6abccc7d29f7fd2274d6a9b13ea2913009faa0f4d9d54e20,
0x82b00523d45f488c0e85c01020501f58c309757070,
0x1a456a12387c9d22c57222020cb5d0,
0x116e554a3c88ab1d70,
0x3932069e5c9cf51eca24180523be5c9058b8d35650,
0x203d9a42481405ada26713b0b06ee30a8390068a45aabf39e77148bd51e20026ea7653365e60,
0x2baad0365c9a90c9b9db65954276c93367dc8b1888703450a3680,
0x4ef82941bf66787c8b1ca8c9148dee58b18d364385534112d21d70,
0x4e79dc6cd21210313fa462e4e797348c92e482c7d8e783eae65307174302413995da0e7adba54640fe036eb7b94eb8ce2d21192a330e1,
0x4b93af8e71024e60,
0xb2a02b477f82b5e68aa458cb76402a91a2ffe2fb2cf783c3811b1c951160f4b87c89f2089bdca75d3f9691bf969a9b0c3a2936f967540d6adbd50,
0x3c1c50952bdfbffede48a0,
0x203a430d22969103b34849ea12b16ea45c90352227d487748c127e294720150a20978afeba12fa919ae1e91aa4326e01567dd6b07e36523658083b9724f71ea1ce68c6f94b2c4d2c0,
0x11ea2e4afa23237ce462c416cc920,
0x34889cec66a93f48e145e6c8fb450bdfaee76f09b51f4546c3685e7e87df4e4a0c0]

def stepBlock29 : List Nat := [
0x101d218697d2206914b2ba46ef4dd4abd50673d89fce101401d527a5af001be30dc18d22046334489bb1cf30e8774e6b0054cd769112eb4bd127f1b20f528d0e0b5f244de8c148e5390c999b5bc8ade5da446e5f35c0,
0x203a474f4e90c34bc239b8f627e38407549e9698f7e4518fc43b31cdc141e0598279afd1f27740cf22fbb6edc203315395a858bea2e5ab198e487eadb1b450005c520,
0xdab23e0b312733c8d0d3e43f50,
0x1c7e59d1e3ae00f8a478c5604d0f3a3405ea8ff3343c54c16d1,
0x4078ff838a12a57bf61a2675638dfd2fb548f1146b4fcdddff0145405f738e99bb7a523d42e96fc9714ab7692600c0ae48ada20,
0x42e880bcf83fe986ce9ef16013461345444dfd3b737c0,
0x11489be8f1578269e3ac0bfa40c37c5444bb70,
0x38ccefefe2d3b0e91e26fe97da0,
0x71f94209c5e352415d6a91f2fb948fd2cf49010,
0x40703a47490d9a1ad290ba40011d2cb17c7851f244398f1fd23b75fcff2e0a484d2414043a60028cf01c8e7899247bc05acc9c14a00c48a0,
0x512d2914a76dc9c0,
0x156f0bdc3d24440316b04c8468518cf25da2ce5dcce8412e9f86cb0014c2cd6c1dd60e2adb9d926664281c16d0a101b7c4dedd6d84b26ce60b81,
0x139e0e5911ffef02449238650a5524541488b9df3ff48d19ee291077534613425f7ec7b0,
0xc97b0061e9f54a33c1320,
0x1c7ea20ca9491905670e0156bc8f5f0517ce4bc748d1e0f491d04814613254a44cac6843c51f0,
0x2e1d4813f11ea05fb5fd0bb8f01227e003ca28c63cd8412d27f9eb7aa4c3b6f8d01,
0x80c0fd243691d3486116effe11c163ba42aefd592c09d0c18f473d6ef3fe6ec222d49210a805601885b8c13a1f619a34f71423be1d40a54e86ed17e924a73c1c8dd3583281ed9e42c88f792f9a92a993ea9b2292a637e249aeb1191b2e29c48f80f428cdea92d20,
0x80c1747c9ebee3858814e0e6140bb303bd516940dd7071b0e2dea973ce4619c2320,
0xf5fa468d0f32d77e0827ad6225d4f0159a8fb831,
0x81fa4308b752fa474cae925296527cb78556e54600be51e4451ad3b17b783d2224b91df8a52e30e79ab284840956925b8fe73899524c49b90e900bc742915f42697f46f858866198c823216ce460,
0xd4fb747c90,
0x3486116ea474cae92734935ebeb2e80547910,
0x20334e73ef74649cfe46db0,
0x2a30be92a59dd29200,
0x101b87358cbc010980e96a72c30e157562cad18d494186ebf3527f48cdc4d043848c4f7d494551b6c7a39304eae707035b9819ac1710,
0x80f1380ff5f1e72f2b2e0b7996a5374bf62c1464022ae108bc805655f47a86d18542b82b652524e7cdcd71c8d3b4439f8c76d91128e472c073c6496353cb7ae660,
0x4cc523f1380e8dd3d630,
0x4073808bbdb56f1ee9e7dab183ac4340d1c2298db0acd0005c520,
0xc8737570d4c7437b9ca460,
0x10182e37a4f0307292f2c4c42179ff52599d179d3e6f10d6e51d2565b6424678e0096f8d3e0c39e9e14ca4aaab36480be1,
0x43f8a925fdb21055feecb02cf41e09d3009580b2dc5085c98c1710,
0x101e274ad5e22d5f028e7cd016a08879752574120c4b3f9bf5cf09ba1ab1cf28db6108e00940a428a4b09d7156b2213a59e1c06b2960a6c5768a40ae94eb380,
0x2e00935013a59e4f66b2ace0d2fde61cff3d0,
0x80e9b8441104b2de15d5488b2084c3f408a92d2dba2c51ca8198a6efad027b37c1,
0x80f138b532f29ba929a4585e565cd101727c159ababc45e655cad1460aba4b2b875d588055af7c145f392a4b6c8c141210ba5326c03c434fa8ccf1b6beb513a1c00,
0x2d453fd7d28ba621bba5f41588cfcc1d26190,
0x101a9f75c1c1b8f5b6768970d09ae1bf02d469bd183e1599db09a113839e2ee8be40fbf64d2319d4975c1e9ecb3577dc5eb6f42adccc6c4a79288be860c5f2b83,
0x20351a6eb707e0e78991bab17113001a5b0a9158332969c74876bda0,
0xa2ef7b7b742d5acfbed1373758d6b2057472a444c7be96c89888256a40bc1,
0x121244c5f48a054b609d1520250e03df2f695819b890dc4c171e4c0,
0x80e060d45b13f46243e1730e3572973d310dc1e75ecc351a92fa1ddb6c454985a4c0b756481322e158312f68c4795f30e2,
0xbadf3c7db692f2ced9d5c0,
0x20303e51062579079cbcb6780c9f74601500c8aba4c4ab629fa4c6b6d4673c3f01004c96b6ea06c5198a172120,
0x101bae0e38424b72210909535c37edae483682d7af68f310d2af19baa510561bd19f14482701079ccc969531540be8a396e03dc10242452d83cbe93dab390932d2,
0x20301e205e64436583e2a45e4044e019bdf803bfd1239410d1faf5e30ac37a33e54c1c07330351,
0x203e9a3d75cd2af988f557161060b42d6737552665469b39eadc07e67c1584b0f5e94b4ca6265b07418e7289928932fd5f48664969340,
0x103f2bc4e1fe79cbcacbb57d0e5788b6301e2653cc81a93221052511942752486f66824f0f886e59c120e7eae1c10134c35f730ea4cac6f5cc52675c6ae514432c6d555310dc1e75ec5acc072884827d25f5159add543b5633d4b8205f69b601d621a1000525ec525c20,
0x13c8d6c8b6332c6415867c0]

def stepBlock30 : List Nat := [
0x17004c8c6438e8f7d650cc41780,
0x4138ec337851340526949fcdfa4d4aaf47e7b82e60f9a80837ef5c20,
0x407234d80d50256e4016214a4c73109fcc254d3a53b2648ba69aa09104b40,
0x1a4d6f870,
0x80c4e97cb311054245851e2e800,
0x2f8125cf5d1bce3c0f256af1dbeec7fcb843a9363b619be936b3f5790db0a81e8886cf3fcf03cef9e991244b8549b91c09105d34af306e7225b331b18c28eb647538130025c6cb37c5e9c75331454038b0517161b89bba1e2,
0x5f39bf09c3e2367499661e332a79952cc8ef59c82f7469ce0c64931451a43ba67e0,
0x10181f8cdc9e73442f2b2f89c0ba4b8bccab95a2934338719d67c0402e8f49bd75a9f34e1ec71525e13822800de6eedb51c8d460e7a938300404ca359cc439f07937354b434eaa03240,
0x269e4bc27fe938269ca35932483caa04b40,
0x65826e6b6334eb7a324e6653c0,
0x4063fc47cfa1a25973c44824a45f4ab8e7ad3563816b8b304f3cc4638a4e28845272573e8e9b81599595c2603a6b16614941324a56d6689087693489701,
0x20303f89c0b958ff9f43ce6885e565e938a55c994ad0f3b1f4841955de5812b9f9fa90a68c0bf863cc13776db8ae488922fa150a391a6dc62b98873c73949cdf9ca4e8c6f31f85e14470634e98a299229a55044825a3ba4883458574d329d90,
0xac5a4c910d00694f13cb99b83dbd4e515f0,
0x9c17ce07b07639c38d3da5ed2cfc7444a0,
0x9a72965a700a01a11212e348566cae3527765e85118f9bf47db59f84e22a72d9cce89d6660e38eac49ef30bd0,
0x69f90171631f37e0,
0x4060b00aa420ca18e8d949e1a4f2e670240e51ce37d3a342b15f0,
0x10181fa4eae2748d3763e09331e40b97e40043a3e49f3952394b9cb1f02478918293b349e9c8639ea9e249a6ac1e0a32901af9021252c956cc872853da2b02cf0,
0xa744873753da4c72cfb9c44a0,
0x101f8f04219e6aa221d66b6ba7e2f3b6ac57c531f68d1c30f00eb16d8c5280029571,
0x3edc59c12333a073211a4faafad693e2381324913afae0,
0xe271441895e44bfa4ead2106557703c9fe15060831ce422411b15b293dadbf1e419c6d41c4040c41a4fc8a35a7e6fd1ec814707a2c6b83b1776617abd0955259fd882750bc8943813241b9c6066afcd66492c1716e2e4c0,
0x2038c32b29e4b38be13f76e5d01bfad8bc69112b9c8909229105c21c0e3ebe5dde6f19bace1,
0x80ffd230cadb9fac7e20ce3602e3d0e07d98e4cc2f69402d4c59920c2f2a93cfac0dd023803d4be46f9378588cdfbbb891,
0x80e0611f139100a970510625790e3c1749d597e43d8f3fc2a12c8c13178871d031d27f55b31f8878554604c23783cc2f451ad3cd12cf9a88c30b2d0631b9bf47dac8b0cd2816469b3328a475023240cf3f42361dea4b9078971918112a93b269cacd9a4f0967d6c3829200f6bda71ac740,
0x80e0c225c92e791d441a058f1f57198bbb9948c0b3da393c912aefd1727b5ed1ae63a38d3231,
0x7839e97a924c4b53496274a7a4d295b030e071c6fc6617b4e342acf698e875d67c112253f45073413681,
0x1aaf83e94233514a0d6480,
0x80746c9a819e6480,
0x694339e404d4a150,
0x101ec721b174db5742499bcc4e148189fd287553e441dc07803544733f19b454e443cc234da19c2aa14c1d2b310,
0x9524a717c83dacc237729ab96755a74abfdd9ca8a48b24acf300944e9b8980b3c99bc4c1710,
0x3c1e47da46d4a254282dec15644274b3c381395d454d9a5d14815dfa0d86d0,
0x203d8f2feabf8f653c82c1b38d8609108a064b8f554e6f837d4a291ce8343d4bd01cca73e13a09059e4f6ea2ace00416c232e460,
0xa126c7c1e2001088154a2d00fd60aa931c11c015613a3aec0592a40,
0x40607e93ab89db1e5f90ca20c4a9413e60ca7906cc5f63dabbff31abfa510b6e94633fecfc8e01d5cf4c43630c206475ec1a2152c444c949856ea0,
0x80dd638d624a7cefb2d741b9b66fcaa88d8a3026156e1a18f40c73cebc379544e396ae2856884c31b44470360742171f82bc0,
0x80c0eb21a7fd0e15e10302c0c8b3c5e7401397495d0,
0x80755446c9544f0d2311f3437dd2a467be0,
0xf5f06e1023541a80,
0xc1107f4384bfb65662d1358760,
0x80cc1146c5c760b39f1305a0689c29ab52904dde34a4583c3be0a40b43e533dcdd4a4946413e75eefa232d259155325f2481,
0x201ceff8f05203299e1f260a960b2259e13a0,
0xb57c9d2717138e788872c16a1035e013f390a51eabf42e2011bc3c8dfd4038a46949adb1e8a528a0552584eb8ab5912aa25f09d5233567819132c0e7ad0,
0x80c0419cba014882505d23462fd3b08a2361c92b64518ba29efa92dbba4afd10,
0x80c0f82c7123090bd372ea8575628825110e58f3e0ad2dd97924bea76b5ef8261c28ea2b6461bd2352964eff0768ce82913e4e50f95df59ea524c1e1d7aa65a40,
0x80e946b49c56af9305d23a4c4af2294721519782214dd4a5505670ebab100ab5ef828be725a5cfe95a52ecffa1c2bc91c1164b5680252344123ac3c4070146274db0,
0x2154e1fe0a929348d12ae0]

def stepBlock31 : List Nat := [
0x40607e946b4a61a4e285562702dd6964bc42f828d69e7e8c4a611bc1f9bf470f6a51cf5f8b0cf0132d744099bab852994e7e39688290c463bf0e51b0df01b8b907aac2073dc404858d598d182d1c4646a9c8ce01116c73e0,
0x7afcf706e102ccab089df711630,
0x3078274c025a322d913712113db7264be7582e2be4d0,
0x30339f911340cb94921658292152209644933ebe3e83a94e3464159e6c20f504b03fd5647c9337cc42ba922a850e0110,
0x101c66e4172bc4e39ecb80a5d7f960d5977e5d2240189d925e94eb231d9cb00d425527654b255b2425495938ed660,
0x80c166bd97459239503962bf49d99ca9adaeb31095ce1694c72461,
0x80c0fd28d694d349d5fff89c0b75d8f9604d2106541267ab2f21103a11c63e86479528e67f85423608b2b64dd872f396294da0ac77f83c6675040148dd94bc5fa53cb875d58cb76408986fb6bc71d0dce4a91a94fa274b3dd4139523cafc3c1872df7f9e8247ef146350e8ee0110,
0xae81c141f88e1060,
0x9bf20801141f1060,
0x406bd969d4b0867a9508b8fc09fd4a544b3734abc696ede91261f7aeb82961582fa67c878380a98e660,
0x3dbc07eac8491e4b8b3aaa54690337551054120b3cc723d5533a6422b6c122638e3329924b8e1,
0x3bc87bda0228b243c738394090a580340fccf82b0665d71f3929d92cec8c934e8663249344960,
0x101ccb569523234dd2a5428a2281e21043f7413c3de538e8be8cebda6a2a2e0,
0x80c0f84715a59087a54c972317041bab03150e03575788c0cf89b29a790ac5171c1662f9d9937b57ad26925719e8d16994e83c5a70a2763ab407ce6232fb1,
0x20306e62e4c66a47513cb567009b67ca2e158bda8be0,
0x194e13d67e3322fb609a495b0329e9bda1d40,
0x139f4aa510e26c8a854c700694ea4d25d446b2d0040,
0x101c78f62673cdbae7b8f1e75479ad3161d23cb41fa3661052a7605266ba84907a950e1e5115e488c14aa191f6d2aa537ab6180fb0fc70916d7e8296dae26c5f48288a8d86d0b0238fd04a64e4a0c0,
0x5f322291eabc7c2797ba0a0f50581fe38e1,
0x4074a8105d2756575099a01bc5a893c3e2c4313bccbc3c3710239e079ab804d30d8bcc74aad7fe1b9154fddc1ffe81ba639335131c167ceb046ca50c9c063274526f0088c807f2352ac4842aaa61fb62d67c2aa2dad3bb74a837c38fef43d5de0e7d34a116c5c20,
0x20303e5dce285f28ee2155e3102ffa985e88ed3c634d41e744f833820e3a4725426f19033209eab77d23817a2c8d68c246505eeab659be3d44fcdf35b187a4831bb120f78be2,
0x101f1723f070afe9572205058d5ecfccde68626a3fe9732c5936d3aaa5d82a78d8ea2e6879c471830,
0x1a55ef0791c17c0,
0x6098a0a858d69e0fa540111c73f80,
0x54b2d3d3121a25427e61137984e39fc1a5011416760f96336a14041b5f0d841dbeff3d30e0,
0x2d33158eb9da00189e89454b15c3613bcc52165eb45e745ed0b5982226ba8961ecfa479d7969dcab04ada27ac425c7e4067a1318d156122a51cf77a08682ad969592fb4b249b56b400,
0x20311fe72e700f62093e956aa9ceabc73ba564c5310302441995cd0b38e54c846958adf471cd00de51992499952b36ff1f683428aa095ada8522602e2de7be295e6d89cc0,
0x80c03a4f5fa5e12b5352b46469b39648e4346fa52c1ca0480,
0x19047223326faf9c0,
0x1cd40482fe1ca39c0,
0x1a56ed175a78c6bdaa04920f9c0,
0x4ab0cc98fdb32497e69e888f8b771,
0x40607e956b89c6098be2e47ca803e127d4206f1cf05a0268387cfb5d8bcc74ac158eb9e8ee296405171c47e310f1b9da0962f52b560b061ab018b92835efc3dc55e8ecba376eaaf1182f3cdf4f22268bea570a6d8647079da2d4ae50668a60786a6cd40,
0x4069e4c5c998e08c311c6873ce3a8bd1dbce44d17d2391be669aee37e30987a20,
0x59d9e8a2608e3d89151f984da23e221e5cba13cc89dc029e8de20,
0x101a74047c1e20119b90034acc13b56310a1ec39823ec08a0f354986b9410d4aed00ebf425d4af1f1aeda71f0c6923594d609970ea48e462ba2faf39130361,
0x40600690ee5eeb0efb52012e6920,
0x203814a57c88d23a373b91e13061c7f0694ad8194f4ad30ea4af5ed5e78be2260,
0x80cdb84772a1c883d4a347927bf23052bd5374afd5e8e807bcf31c14f22261d4a2e8bebda0,
0x56dbb04d5676d682c82ac5ef8483d4ab6537cc6e61e0,
0x40731c182c3ab08ea4d450c5c72e4c48ae0e0c328830aa587040ef32434d36bb8df8e960ade5109e19e35ca8c464530338591e40da8d0,
0xa2719e9fc35cb311d84c2c0,
0x40623f1bffe0f1b236c1d2c34f7208a594b0e0d135de28760,
0x80d3a2f920f80f89d081152c4576d38f863491ac9974380584110cf0,
0x40789d4ab5a57498211fe2f8b08e85f8d307d4224f0deb100f806c21005a10239f6be9b6a04662f696c20c2231d2c055fc5d1d586961201c4ba760205032504958bb8b6a04b19b5ea5575a58aa6e95f2d242334a94f4c6ef7c381874112d30cf1ae0,
0x80c46e851b5a00980,
0x20351a6d890e7a963a0fcbdc1999851c8905af5e9441585f456c53c0,
0x101aed7ba671c89cc2092f5e05a07e1586ec0cc56c43053c0]

def stepBlock32 : List Nat := [
0x4069d011c4010be0f23fc5db181b08403783e2d7d36d439e014d2d8454b2101e2a4e014b251184f8d84c2d03ac1fc37964d2808a0b3b07cb19b51a020daf8ec8dbeff3d30e0,
0x18c4054ec47e263a8b9a40e17060e18827a2108e263e296079cc665c48d167e69e888f8b891,
0xb57b3e0912edd206a5968e555548258b37d04f0,
0x127e791ad8ca919c0c4633261ec48158c6e3ce55b291c6122ea1,
0x40fc1e1a54b7f9ee009918c871c3316eebad14b3569f8cdf650513e8bc0bd4bc557f9e70ac4ba4c6c5a892c8c9967ac33447c5f99eb9ed2,
0x5c01323190e38663280bd3d71,
0xaaf47e7bb783eb4058dfc504f50,
0x40f90fb107228f54c8266f8f24f8e9672c39565a6d2d04f3a169c02967aa2a5c649bfad01994b350,
0x5ab96727e119c4dad8790558680ec4bff0918786c156cb2cd5c6e8c6c489200,
0x40607ec404693c37a0f0bc8f38ffd9e57f13f1afa9737edf3ff19f4b31627ef5f1c51772de06694fc18bb14b455b6eada16098bad058d4b4983f37fe7d2cf57f9e7446e4562595b2e931b10,
0x80c0ff4e956b48eddea1002806963aa4c4fc48faec3b8f39a218da63939a592c3975463347716ae0a92eddd5481cb307f3ac3104f2656645b317d0ed23910,
0x80dabd9fa92aaaccea30486a4ed8b06f00c0e5424e77fb0a3479843efd05a8ce6ec6a24301785690f3774,
0x4074b51deaa55ae270801a211f5da4f0de69cce96aa7154789af40,
0x10181fc4ea55aef511f4e89f42f23ce3ff678d112786f58802700fcdf167d83c318ae52ca76f88497d4a33e96b34b4df19b75cf869cb504ad5ae2cc12a224979630663b75ff07c5ea263e7cb355322743b12cc0e3cc7c5943522649313118760,
0x9b75cf869173955e4cc17ce16734e324a00aa9e29d4bc555b00a0561dd3ae1a2c329d90,
0x1c42949893f97434e15832456c53c0,
0x20311ba17092684fa17901f89b3f15ca58ead05e77f12fa95bb8660cfa5b0d2d94e29ab95e4bb747e2cc0878151f8a070b8218827a52d2ac198be876bda0,
0x412072b2b2cf0da326330a8b42f90d451d615f40,
0x10181fa55ae276f552d748f9a21791e751c8d3693c37aa12b722cfa63a594d2da6176b0fcfa1078424bea519f4b6d6ae7154771af40,
0x17d023fc5de508483e29a8e7da7026a04b46eda34a85c28051,
0xf6b3703f78fa1bc6a26af45a10,
0x40628d69e217b85dddce539deed353206b00adca0ae0a419b2fc0,
0x80e97ddb4ff8bcef2e753a09022cc40bb575dfb145a16a20,
0x2038cce9df9d2482928f23479651e0,
0x80d47234d94c774b75bcaa5bc9bbc620a0980eacbd2e0681851a96fb10bd39f69dddce53969aa5c2a791762304516970,
0x18ba69a334e21f80015e4125ac1320,
0x19a2146e4e264b312d0b30,
0x10199e74e783932e52e359ea448c31b527bcff3be0a54b918bced3572d0494bc002762d51,
0x80d1f22f3a439cb61a97bf84ecc660481160,
0x80d63ebb6da53508220b20940052e675527fc37b7aa1b50279f4b08b970316317cff91f898cefd86a20,
0x80c29b4f9658c6a5cbc11f512cfd702c42b147f556c0,
0x101ed6727e0f199d11aa518530e97427e41b55ffcfb1f53223d0544b3041584e0e3a194ad9d24817368d1fd5d015b1478d01,
0x2030daf3f4c86181513dd86fb174d62eeaacf802b3eec078a761a8c1ca89e4ac0d34d9d20510,
0x20381ef52c75ea49dcc56734182e25919e76bdb4f02f88c43d2e240600bf6f268a5cab87a5cecd103c0a35a7867e89961735f26974b4ba9d3e31cec34b79860f812bc03c459eaf118058ab00f85b47f50,
0x80c5f18b02ab5ba5970755cd10a35a798468c32b6433f44c9dfc81a4869af922a89247baaebb01a89d86fb76185e07368967df6162d2f47f54600,
0x40703a5b8d2eb57a92773159cd060b8674679daf6d3c0be23f52a5c4854017ede4d14bb191c03a1865ca0,
0x101b9b24c50316311968cff827119cf90d4520018fa0,
0xb87a5dcc003e9432944581581235013b0693e82,
0xb57a1c03a33badfa0b30d120952ef4e7b2e4892d60181ee7f90e23e2481,
0x1019ec6487b377c45701380,
0x406f89184d138d1ab834a1,
0x4d629792148e6d5056a38a8d21,
0x101d2dc6976abd493b99cd060b86893e85e479f67acbe9e19dd42f88c24a176b25df1c7894b8977ac9402fdbcdd324d0b554bc1a6ee70199c8fe4a458660a40a2d354bcd39ecf4b58b4d97403d85428f3f256c63e53c0,
0x368c6288f4451142e0,
0x80d6d2248815102559472d2f565be22710ca57364c463a03e428f9000ab647d29e2cb1,
0x4d10f3d9733babab156a824a4b8f11d492c04a0192983a19f92cc31f039387a5ecf5436a3e91e837447ca7d7bef8ac17e1,
0x101b9430a9676861a2e9a434aba4109bf3149d86dbf0,
0xbad7966c06360770]

def stepBlock33 : List Nat := [
0x101d2dc697a20b8e1e3fdcc567341817ede20085f0785f6992e0107d8aaa97bbb754be1142e0fe25d6c0ac6292dd9d40b7f0e063c9abf1f29d82c111d70,
0xd67c98043c00f92771ebb6760a67e93af20818228700,
0x87a5bf33a6b32d61d5a66c909128a10f2081bc250a3680,
0x4074b5da5e8f6f3bf7308f0080a5a794bed0,
0x4074be9a5aed2f47b7da71dc5cc56734182e08060f42fc683ed8df4f35d82fc6f2cf4bdda5f89556dd52fd5ca2761b174d37eab0,
0x4074bf9a5aed2f4456734182e76f02e11c40307a1733a685f1f6b1e95d4bdd30ce1660eaedd61123c279719e8e798a00878931a0a166f186df6d2f48194600,
0x363d43b8f18552fe3c7940,
0x91f0ee87e7ee06e9384f070,
0x2033bfc1d260148ba95fa8f31bcb3c05d764fe3b371,
0x2035ec35f4c0970ee505d9174d558f24ec37e3aed5d77ec4512796974600,
0x80ebda81b4f2980b7946ef1a606da71cf3b8c6e6ad4bf137f935580445d353ba7b9df0,
0x80cd594783e0dfa5c28fed67960,
0x2036e0ed6374ca8c66a71f470e1990358056570e50cda9017e0ea1,
0x203a5fed2dc697a2a35de9b298ed7aae67d82b39a0c17023f1a217d3c6da8b6a075d8ceea17c471bcb38dc05035fe6980383da5d01f5824ad3044d10f3d9709292eadc8266cd0d3054e7d30678bc3f3ca01341e64c5a341b36170b2a010,
0x4b50378e024b73ebd146d1580,
0x40604d070ea897feb4651e270ad8f90a7926918fa0,
0x2e1f5dade85bb99a98437901514c25a2c990950056b5e0,
0x406578d5fc429a812084845af09880da009a0e1d512f9168c1fb9a4babfe4672781,
0x80e983a07cd127d0bc8f3d97d9ea4eaad002d5a0e7ab7209af4abb1262b39a0f950b297c0cf234c29176bbe8f655a44f63af83e985a378d0526597560a908660a4dc2d346b14bc934f320f300ad9b5700,
0x101b160be0557fd2af83da756c1e406e552c2ea522fc796c3827548b2a87f289fe9734e460a4ecaa11,
0x2039ee19530bd8ba6e654d6d6b10f8030ac3c53908c07049e54a8d3526e90,
0x4074c3906e5ae694431705d493508701f95146dd2e2b08c117c9e52619fd80,
0x101ba92527d421c0451b4563ae22fa4bc32619c2efd8b4ed454d519c424ff81fb90,
0x1a6acce21274684a0,
0x1018131ae2c7654f2cb4671e2714c3d8ccef079ca2bf6f5ccd4c41312bc89fe1512cc1a6229c75a7c2e75489c14ceb5b38c7accad949d90,
0x101c0e975bbd4e1c162dc93b98ace75ecbe14c49883acbf9902d4ffe0ad2dd90caa536b0e35870ba816bc71d199de0f0dcc748cad94a7d0,
0x80e074c4da5daef538705dcce75ed4c3591c03a06e8820,
0x101d30777a9c3847c1e0bb98af27c4536d5ec6e2d0a065405696ec8136a05af0ea31051618e948b2a1ba4afceff07bbe930c746ef11f283ca524d531d75a40,
0x4074c55a60eef5047c1ff1c172b3981306e2f82197961ae75127b0025df3596b4748fb732a7b8e81,
0x40703a60ed2ad5c3d30c698a26f8dc80b16e49dcc567308eafd1c1eaf65f0a62cd8f28850e08137965a31ae530f7a8a47da0086b2d0,
0x203f8e1e84351a8aeab41b0cd8fb24e22dad982be88750a3680,
0x20376e36ea35dec5d36531dd3074148c1071828266f313857808982b10441d707a98b34a4d0,
0x4074c65deaffe3b3bf739ef5ed174da522aacdfa5b1,
0x80e983b4b7108e85d47235dec5d36531d82e566bc5bae6738df13850a0f2e396742d3ca62eab614ee0e7cd053185d6f3fff2763dd73b4c692f239e5a0b7c6b20d20,
0x1019791e7b2e1f073cb40c1cd82631235696022f3fe2ddb63ab4b7aa622f333571bc7560b413ff1ff51f494156c53c0,
0xe3f7b7ccae0e0dc6a9610d1d711630,
0x80d21a5be75048f0,
0x500081a9aa988a4fc848afc2b37c3891,
0x10181fa636d2f4696e2a391aef62e9b298ec162dc6bd277339a0dd08e5a270a4c4be14c5d24665c39f341910b4d15ceac8907c05475438f531c67fd7b531d432a98faa594c793bf7fd4a6d0,
0xb7c221d7a3ac7e9e146cceb561047da22e1a124c2987c9c5a463,
0x320dd926d0414cbfc0d07da0,
0x17da92cb56a01eda04375924e351e21,
0x2db9d838a961f40e0b5d90805be24b26b6c4e638e1,
0x159d6953225190afd3246c003424b2991b403dc2c86eb339c6a0,
0x107265c39e40cdd550199c8f973d082548f18b5912e7024e75cf994280325e026e94c95618dd1c407bc1f69582ff167d1e1841,
0x9690917505be48f0,
0x34c995100,
0x80e68197264ba73d73f561e7a5daef502973d48936e7f82d264d05954c9da6428a3738532851f19cfae385d7f43fac194147a13523deafc6a46d89cc0]

def stepBlock34 : List Nat := [
0x203a6529cfa5daef52c73bec1cd05a4e7b9172cacca1049de28d632d29600,
0x4074ca939ea9e681972d3a976bbd41f1cf4511fff85a44973aa802d05b1f499cc0bf2a007241340c0b2a993b23e7f8a37381a7e69942a14db10b5609cc3de6a40,
0x25a42442649e8b5809cf74b3f23ce0,
0x4074cada5daef573d1cf54e0e4cb80b49a0fb7ad36573ab2245943b84d0151d513ff1f8d1a996228c15599c0743f4d50e8dd3d630,
0x5abc8e01d75f1faa1e1024ecc0e090e31ca09f434100220,
0x80d95121aab82b4b787503e091ea603b4cb9ec40aa1c217c8c69856f5f8c32d0f08168d6d303a732b838d7b9ac04f1ea69a41037c977c81130f1ffad29724e354906377d624a1,
0x1019826f5532d6976b2b70fcf493b99cd07dbc0b82c372bd97c22b4a3ec4d1ea4150c37d86f4cbd0f44326b4e9cb3e43d66964155adc5f2611b18169c5194b3a6b83cc2f567e1709122e38fb1231a5b8229c6806f87209d80bfa77a5a8134ab0977c93f2cf19795d0920888dd66d2f460,
0xb1774d1960167b9c5586eb7a31ec1,
0x259ffd0299743e9bc62240ccda54cc541a619f91561e71990ac3061,
0x229cefcdf07aafe9de96a04d1e485229993e7d940e3d3b20844a644e1b3a59232f0160460e24f588dc930bd92e834c30,
0x406ee11f3e2671afed9da5d1e9182b113c9a6bf625e02f24c1d6cd2bc90,
0xda7146c2e122a666b8e1687c3a8d1a553aaffd768ecf7ac08c63de105aedc2b01135334429aaf1d702ba01fa68be920dd60,
0x7fd029bc60cc79c55911b9158332eb8fa696e496764648a443334d3f34aa3061,
0x80e064e94bd1a5b883c5a7146e7a05cad262b39f6f02e144efc488b289a35f9690995335665aa285c1c3aa72952a1657d87e507e51dd5a66cf7f79f92eb7db911e89389c3674b2451f8521a6bf5a6ea979670be8caa0195e4cb2c6427ace413ba0,
0xd27963782b3fb2081c70,
0xd338412045b19a01afe29732e88c39ff6ad144d7da58be84f2e25562d42ca5659f3bacab198be77cada6e40,
0x101c8e0a12f802ce3b74299cae3858750a81ae4e402b08b23d02457f0,
0x616e358e5d887e653bba0affd3461503de9ef390ac022d4cd10480,
0x5871a8f479de30,
0x101d2ba6074bd1a65af3d53304801262b39f6f02e0b70eb1d7c39510cbc393435a2592cc438115337459a653b23a5dd0e70a674d33b5dbd339699c26f9e0c0917f422d8cd00d7f1af0c3568238fe6a678d623074af26593c679d469a2d11f19e80,
0x203f6ea574d3306995b4bd1e7aa67aa4ee68358ee1e9aa2beb5ec378964209ce0ca9a1821c8b82b08b0815af7c123d02475fa670d801c72b6240883425e038595a54c8d0,
0x101d2ba6996bcf54cf5a67cd33052773edee1c1e051abd89a04884c995015a5bb3f054cf154b69f92a24586edd528df3113603afaf71024e60,
0x80e95d34bd1a65af3d533d699fb4cc149dcc5673ede05c16594e1fffc2c13b8ebdbc38f729021f65410e68d2dd9eb69ee2854ce90ea1462d20,
0x30b06f97cd71aa815975332dd9b425a61d46a4dd63de8be2260,
0x4621c3e0cc38afd3414538df3c4815a5bb254c8f54cf1136f191c087676c0209e0,
0x4074b71e7aa60ed3406e62b3981705af4217c1e11f4f17c237d8f50e31089c6df6e0e918694b508691f4d0939e771910b4d9374336730b6600c10e6d12bc950a9790cb3058398f99c2b39e54db0b0680,
0x9dfe0eeba90525e64183360,
0x106ee339e770a3ceb6da688b986514b9e67ba851a31b41ca6ff29835a2325460,
0xc0dc47a94417ba7304836e940dba023d19ca3e46443ade460,
0x4ff0df13faab9878ebc37c6e368c6a888ad223a0,
0x67bcb9e7329838b07d534650a3e6a5fd667f374c1d34747aa9a32bdd6782425815d9ae3682,
0x89f3aeb48545b08b311c2c0,
0x13bf931f299e837ef37062232163946eaefdf250e27434d25519e87f4114bfb61c1a26b2f218760,
0x4074d0de7aa5aed2ff6574d0130439e0e47719111fd277339a0fb78170586e217e34268d3c804af68ad2c6f2cf4d1548f4ed4d213be0a40b54d290f4e546b433659c604c2357422532b3e2215819c2aa14c1d2f210,
0x5040cb9b493fa8f3d18ebacfab082277a5dc0d80,
0x35d11fd966a285c1f8d3c497532c1d1f7e4fc15a5bb36bd4cf1f821d48709cfbacffc8db074d3102259d0e0fe211c90f96974114e513e1d759ebbeb48a214d255a689d09875f26df2cea81ad5b7aaa8d262ea3,
0x44fbafd0f32d7440827daf473527b887c8c1d84534769a32b05c1aa13,
0x101d34b69a0223deaa686f3d182387a52100c1e11ee62b39a0fb78179da084804af633a1f68ad2d34d7d4a7bcb9e42a18bbb99507d53461d461beacfa5fd646e969a72864d6829cd1cb337cbbe045e243d49ecbaa177a3f8dd6ab06d2f460,
0x67bf5f346e9ce9a0,
0x4074d2da69ed34077aa9a1bcf54bfd70ebd02b3982d7c0ce81bb8f2f9ae02b4b7651eb038815350783c381752f3407d60890bb7fdef35a30e5a60,
0xa0c78dff9e7442446445612c3d7b9ba5af20b4c7394848668fa7e69540,
0x57a10bccbf7078476b26c6cbea011bd80989d21a40de8783b7cf283f29a08eead3525c3cada693d11533c73f89c52df22588312c9091f5fad3754bcb385f46549ccaf2658c36ccccb13ba0,
0xce802d04fa76410894c89c333b5f2276a5883f59164c1d4bac4cff310da4ec05830,
0x27e54d490,
0x13b40b57c9824597d9e1ca11680684c5aa790a1ba22cc5ab7492c5f57121616a1211e4a9aa3445a6dcdd2f9d0c485a6946b695355706c049fd310d3af660b295876f46dd60,
0x32d2168a984a93f96e48a409a34d3d97eb4b7a5ef9eb3854c856a49c70,
0x2270694f892de5cd31261e720,
0x2e1c388bc87fd97fff9bcaba9ab31dc378f81add89fa805a194b0663dc216a6aecee44d43709e2254d61980ea084630113d956942c09a6350a413f3c897249a049030f7d66371571]

def stepBlock35 : List Nat := [
0x16766cc075041abc630113d956942c09a6350a413f3c897249a049030f7d663734e1,
0x40607c2a98b29bd1cd75b81810fd7e42caba598d17037204f92ebfe26186fb0de9ad378c2706954bc56ce96f12d99734cb9259c824fdc085205e9a6a628b3747754ec7c1601573,
0x10181fa60ef3d52d769a8a2370f2b49a0fb78172f23ce3fecb86e1340ee0fb66b66f84c5aa222f28a6a6c77569acbe7fbfa9fc6f13f4d6d6ae074cced1fad404ec0,
0x203a6b881fa60e88f9ea96bb4d4539ea9e5683ede79c7fd975a6cec606e0ee0fb4262d5054111535356b3218f68f07e406079d3fe9649f5ba3e3570,
0x139eb58c1cd5a6c9ec8b8541f91ff55328a452f34d7eb2d51,
0x4dcfa6e9947a980e93429e454f33660a89138eedd041eca1604d12125e03a910ed13110,
0x170f15752f23cf65f43b37d35f6f18d2a97932dc8bfcf6844c853cc9c70,
0x40703a60ed351696e3cf54d7595cfa1791e71ff65f679277339a0fb7a6566f6274a574264eb51269e4971345210654b027ca04cb43260a3babf4d4d79a6c09b72ce8f0291e313469a066e5a7b2fd6b7e544892f96f4bcedd7ffcf59c2ea40bd2644c514e3bba2b525a2c32dc90,
0x1019a34a057a60b3a275a41e7d9e92e148c7031d1234d7bf29d7eb29e44b4ac955b1dd0561a2c3d712dc90,
0x50f8f75210654b025d76acac5d0c982fa6a6c4badc5a111e88b89c3e23691,
0x40643fcff7f53faff3353daa3d29ef58f84e38b115eaf88d9cd5e1e323852e499734aff33905a8922e44492b52a1d95928014af24ee96fc84f5c49842,
0x2031c27c062c0a621655e071f29690b454ba13f15814856c69a53c0,
0x30c587d684b939e6e8bedd68760,
0x80e074c1da6a2d2dc69b0bcf40b959af3449f4d9eb2e3fcf3a4c56734182771b6f06e9943ecad1448b5509925c3b94f8f204454bd0a09e997e9a9a701563e07258c2b87dff4d8da6c8d3655ab81d0244abb47e845acc0872f091f0da13da7fc0e5df8a2684f5366688a93bb825f211e84d33588ff919cd451f5fb1f58f24c1d6cd2bc90,
0x80e4f8163ddd6906506edd526538899576ab21,
0x2bb8dd4d04a758b38c90,
0x20384d089c333b78b18384d0216674fe11151cbba3a182b0547ddaf551f8842265346f903efda6d0c6753695a882fb4e664b9d94df32180dc5307cc490c48483825dbb2149ac460e0,
0x4061340854da915c77b5abe0050dc00812ea6bb0,
0x80c1208001506e168896bb06ebb537d26403e078ab18d2626eff9b34a471,
0x10180c62781a7fcce1bc10ad38ac1529b5baa99ad4db1dc668ee7a91d0bbe19f16ec99bfe2184673513261,
0x101deef18d6297d278817e66238ee3442541d07bb4621c02647c65a5d2da4672522b4199d451363eab8027a4002960e15a5aeb3,
0xc7721efbc413451ba29b72bb0cf533140100,
0x80e9b6b89eb7e6e3574e28e870f83fb462d6644b80cccede1c66e27e3bab8536f55f0166bc0f1d609c012c66fce98cacd50d5c679188041c0951e447bb201,
0x80c166bc0f18f82700474c6a833c8a0e71fb38953060,
0x80d7609c01253017236e5b9678a9ba64ebf50484fb2dab803ca2cc68d1baa2632aadafaec3f131df415333b3bce3c7efac01,
0x80e97fbc5f579e23ef9e488161ed267d82b41b5721ca6a33a47c412ae07348b6a24910316304d57fc09e8ce4b06a29000c7d3c81,
0x203c4e0307c40594dc16af439a1d52473d5383948d1f332e6c62e755596accdd91213f4dc53c47df6b54dc90bf33258d143cf4248aaa9b9a1d121b102ec9c339866b89f50c066bf02a2adcd1f887bdba58eb919d97c13cd4496086124310,
0x20313e0bf331c749ec248fc82016618fa86dd0a01158c8c2bb5cf2441b26206036a2,
0x57242f80fd8fbe9baabb04f1b0ce0b963a999f27a145508b687314068b3141bd05e40941833d1506b93013e965a832,
0x406d9c4feff43a20435a3464a2a2ac2f1301d493e87bd0618c7aa2727ac6fc4c564b3332f61,
0x40789d538395a72f4217274100bfec6f4dd905bac0f0d782706e883933e4f42221dc418ce9bbb6e139553060,
0x80c16ebb183737ecbecac8744451003b9024831ee337520bc0,
0x2bb0cf533140100,
0x203010e2f4c98942b4199d451b6b81cd222b147154b08fa9000b8e1,
0x40789c0f80c1a25971fe27cfd94de57de7ba6f49e237405f99d37b42481b00bd4f84317001a9837f9745a2a5a32046b85708843582704306ec0,
0x203a60ed37a58e82608fbc2fccc96e450f456e86628796c3654aaa2ea486393c9181a6f6de70e30132eaf4ef8093942db5c74b0ae00,
0x101edd02dd74de54183737e5aecad72670ca0156b0,
0x203d9feac5c830d1865a1e4824e8d631d40760a39cfd05643467513f505cf75b6b1e652584401db1,
0x203c4e030fd93b5a29edc8789f31d0662a27810bf303d083bd37c69bea0b75827b183737e5204c066e5d54ca7f605faada57652a57352fa1000129bf2bcf1faca6fe9df91f6c383b144d65b135045bfcd693eaa982a22c92b6893ae89df062e856fb0,
0x6ab9af9b0c9e0,
0x5760dc140d6a63169adb9875ef0,
0x80c03c380974110cfdff4e0925a9854e1cd7cb00f4a60b00,
0x203adccc96897165a6c36d59c92cf450923db313685a867b8b803c0182c1745a65cd74408eca1884f78071e93838ef5bb0d610c0b8b8d2,
0x10180c2f4217100c1f18443de2a24bdb9e046b4ed20757742fd14f421d4a120ef4e0126e5b011ce1004c05df74e0d5d62ecf012d8e6883fe9c22bb04e0dec6ad06f0a4197e05fa874eb1eec68d155a07b6ed92dce631eec8dbeff3d30e0,
0x46789f0b02044a64542380,
0x4064dc3d02381a8b63632ff8309214210165f67e0b3e82edb0926084b1df2503a15390fc5916cfcb5386417c114b6f61c1a26b24a18760,
0x309d0b8e329f13e06c3be03cf723f9728a70c8ea5c705f24319425d12a580092db3c21,
0x203b98aebdb4f0ce861923132081a14c440]

def stepBlock36 : List Nat := [
0x40789c2fccc9685df798243d161e5a554fd88f294af0c36554c29c4bf2d3afda710f170,
0x1c4e0314e15f6e43df7a17c1ea9dfb04f8910f71754e1d5caa714d38957690c19ea79b001ca280d196acc0bc81089c233ceca759b04a10,
0x101807dba23241aa322414d6a4e9bbfe1ac36e139896beebc91,
0x4062dcdab373dbc0a4b9e49297a307ccc8cb678ea3f1a59a871caa8db1e9c03f586b5e70a15bfe100da29bfb02dd0,
0x80c17c1170794e6c38344d61da62a32f210ccd3c672b9c9f19b142c11,
0x101e2721f4e2da70a982217c1fc680b35e078a9c1c9fb1c609c1bd8c3c0cf99b01a9fe28695cd864598004a7188285575e4a71a9df81a91f6d3a13e1ac66daa26be01cfbbcdd4e39df813fbfc810d6915140a22ece83987e8a7d519142a12f8eba354c2ba6c8a40,
0x1a71ed3854d12cb9e71ff4de10,
0x101e271fe6881349fdbf8211cf54e2bb58400495c04cd56bb06e6fc308b98f66331419941917f1b5ea15b9cda13037fa7d1ad2b11,
0x203dba059af03c39806f4e310,
0x1100378a9b2701f3acd9c908cf7c83680,
0x20300ea9f13d39159682134084dfd3f8aed607c100c894e492eca7269fe3e82ec2c26633e1e5a6d123f950a0,
0x1c4ecb65c1e6fd2d51ddd6198af95dd4df51d40,
0x80c0f84d2b70bf33258213e9198742486e0571198b80fcaf93bc90060cc8eefa02706942a4160f912ddada3ac39e981e901c503b64dd9130860e31553c0,
0x203a72cab74febb06e19c1729bd353cbe6293bc985eea956aa3ea0f9eb4707a0,
0x101e27a720af408071a04d02113fd0c15beed607c6eda74c8877ed50b903bd394402a9caa6894e5d05bac1b9ae65f0,
0x2035db8c1ba7f80e0086f181f2fe5121d3ac1a345566ff0c23bb5531a34745adcedf19b5e0f4d92d4e20,
0x40607c7f9a25973ce67f35938a301d6b7a05e9cca19933258490dc6e3483a55f074173431ddbb2440d290c12d25ba9e5505742f900f1526b6cf4c0e63db256c8980,
0x40799c109a64b8ba159550dc3edca15f003c7712e6348f80,
0x20360e89ed24fb98e53a720cfa0c1ae4fa0,
0xe2702c85cb50c309778f371c8340660a14c611c3335af6ceaee727eaa60539c617abe577008538357caf62,
0x80c0388a6cf82c09457e598630,
0x572a374e750,
0x203c4f99c1093f84419f02c8ba158c9539a5f643b8fb1c02a9cdb2d40ddb7aec3332fd3e1bc1ae00fa73cd39f66d2fbd3816aba60187137c9e94ee2d36450,
0x203c4f4e41a730af408019fa7408c92a73b8bfe3363ee4de4e83086e1764b0,
0x10181fa742e27018cce0849fc37b2e01645d0aed3d9f91c7d9f72e4a6d6e6b536d69b6320e10,
0x80c175bc138f83fb6033a609f6a8a6e2d570,
0x713d3a269d0a43fdb81656f652eb572bc03aa1c91c1f06676b2d369d1b67c1df873f6fbd728bb061a9ba2688464ffb174acbb4769c4b3ea56c3685c0677fae5250,
0x33ab56e00,
0x20354f91190d133d8aa02cd74208fd267f8b355655b257827ecf8bb281a9d2afa04254d49319cfa84153551cd21bdb94c13ddb197d45a14b06a28eb0afa0051,
0x406184f280d8bd56b0,
0x40641440d69cb00a9f5d32529d338dcaa90bc67b44f9add22bcfaf544c4f6c1757072ec18639e69e080402e9df53a75ca4b3ac50,
0x80e30b5d10b847cb86160bc54ed28737caffb0af1ee1795572850922627b632f946a4111cd2fc158cda582b847584d617d0ae0ea2,
0x10181fa748e2721ea391aef4d94c7773dbcbf498935d04a0d790505f6aed9a12aa7df15440d133d662479493fa750d3a96b7c9915e33fc47c199dbe4d67c5d81d192140d68c04d4e959880,
0x101ab7e108e6c0f9308aa97c8db27968eb0c4c28f5f456c53c0,
0x80c0984aa9cdb2d51dc3304e0d2a170b4ead33f71cf3979407adc85dae078e6c98db27967c889851f1d6156c5f453c0,
0x101d3a4713d3aa546c5d36531ddcfcce08413414113858ba15b105ae9d62fb54e73c201478cd0273d4f8e6398ef0cab3cb2857f751f79cdfab020e31d0d41df6442ec0,
0x203258efa8495c6d4e0dc43f16448321499250866336658399c9ce19c2bab972eb4132f1,
0x406058a9cee3220e7b7f0424fe13424866ca3c1c02bb588723408036829a8553ae616bb0680c22e69536948066338562a73315160e0,
0x7138c378f12e02c14208a98c2b6666daed9d519e4fd51aea738ad342f0,
0x389c39a771b33f47713ce0040d0114b1df62014ec108400f365d1142ec9b38f6813040dd602aad92d1ae73c54619c2320,
0xf5823600719ea724cdad6009fb6a56cec96b3,
0x108fc6879f7aaadaaca17ad31ad6ff9b26ab41,
0x1a75ae273cf477133e0de16dbd7723e5a862163d3e18706615f5e81004c0cbe6f06b803e9d8b4ec971aaaf4ecdc9e7e8716daf36450,
0x4074eb5c4e07c1093fb0709a44e36e0582bb5c0756e49d67dca8621439e704a100d5230a61d3af402a9da2d39982c963bd0f2d1b886e2abe4aeb6aca3bb3b66ad98d3721729f71f09181c5c12ebce7c3a80308a00709401f1b290b0b143fc8dd0f1c0f552bb41cdae4350,
0x80e9d6b89e9daa084c1d138db81628d365315c071c850e14079d870c2a3742a3dc7940d4ebde6cab25208e74d5b3495173ec4b803a791762304516970,
0x203d8e1e8e11350737d80712e0,
0x407b649b298eee7f282906fe11a1911af20a0bec380b01714edd03eb46026988ade7290e2517e0af3675f95703580,
0x80e9a8a17c460b258e3a69d234ed502c7de340a1dba00f98768c04d3113afd15b231d7462b31b14003bd0f600fd050a87bafb7e1]

def stepBlock37 : List Nat := [
0x101e386cf2e4a1e58c3f41ce7482b0,
0x80f1381653ad55be4d43ac7188b1e95dd6c614a76942ebd118494a91ff0bf452bb986c34243a94ee1f04a772d37a41bc2db78272beebcbe0d14f9798a409811f850eead9da1ca7f605fabab18404bea6fcd3ba4ef8a143853a6c044d4116ff35a5a64faaa630e0a88b249d745d4857b55149b7c9faa63cd9d50,
0x40789e9ddb4eb502ca76c837858e3d471cb23db1163a5703418771171a0ff8ea4a80c2f915aad31ad6ffdaf22952f8024906e93f51734574ed10,
0x80f13d3bb40b29db34eb59c272a6c450e31095c114cb01e84dc23b888c294ed294a11fe7385fa295ddb1df7425b3e9dc34e0d0,
0x40789e9dea0594ed9a75ad3bc5b11a64be225cc57c05827a0,
0x389e9df20594ed905854f4e1d0,
0x203c4f4ef9a77ed3ad40b29db2a9cee34489f8cda0785621dfb0860bc9e88f896068bb0c20,
0x101e2702cc98c47c044d15fdf8136dae39f9454dfe9806b4a0514fa17687e885451914eba297c2baa68a4a6c0,
0x20e490d65d23e27598aae661d02ca782d8f58e3757d885cefdc319f4ba069dd25d9b550d992d02dd2752c0dd59c2b03fd73c35a19c5462320,
0x713d3ad413d3be69db2bb1c7ac2dc60dc0b15383906103457f43e95cb1c3b9ec7fa17a78099f50d6629e1222801e9c9339ccb41a72686703428a0,
0x101d7b08a007b984a5ad973ea50,
0x80faf8373170506a8783b9ba1867e98954315a803234563361,
0x80e9e1b4eb5a76cd3be71380c05f9982c974719b4e7de95c310b1d43e371ff0dc51a042ec3a78081f64e9e220114f153be38c9dc97467e9c4abceb98ac69b4f0eba3a9e4102dd1fbc022260,
0x9312770e36fe25d5091730661561,
0x4079b0e521ade15c511d7e74ba792303831,
0x203a75ad3be713d3c65bcad3946531ddcf4ae18858ea1f278df5d0d790505f1fe34085cc280202e28180fa9e3a77cbb29e430f9c5c1b81b2bdad7730,
0x101d3c969d6b4ef9c4f4f196f254f9105350e1c06151ba12340580f408e080136dfc454a120,
0x40708989c2808d0df3b9ec79c4691d473593a0580c4b184703553b744db6be776fe22a0cf8dc4c2600d727d0c01,
0x203844c4ec5ca6a9ed38ee3220e788dbca270b7fd8dc38194f34f2d13e93eca9ee5bf8441b733610e6d0a1528d1959886630708633856772e5d08a0,
0xaa70723b8c8839edfd3f9b753cee0c0b123eeccda866e94ed2fc43b824625339fc608da273b80154298fac3cc5465cbac1cce150,
0xe8970919b2cc4391d02f8880,
0x203a798c2262702c54e0e4770236c458ea1d23a176184353cd69e720b04de0a7a11c0d43045485dae1e003ef9067c6e274216035cb311d84c2c0,
0x8cf13e35c545b08b311c2c0,
0x37c94f19a1e811ee27431094f417fe0be08a73cb6f61c18f9a26b31518760,
0x608817c384b6f65662d1358760,
0x101c2262733f4f3d54e0e47702385c192d8cbfe48e66dc3965f468310fb835414f4c106ea9dbb274c741e054851d0028b1c6e52d34f4562e5389c28506fe53d262606789f1ae2044fa4544c00,
0x10181f844c4f4f4d33f473521e25032423f506ae5b00d40a83e1c455bc4f9fb2bbb4504033dac63a89819dd1ba58e9792bf455143438ddd2898a7a4a7d0cf1ae0,
0x20303f08989e9e9a67d472362e9b29b7919d7a842e44e144a1ab8ae9ea20a8fb0a012a8ee694d2425c01d06ae39e72f280f27798e675b4ae6847424425112d17d2a8331200a963a200e68d4420f98ce7fc0,
0xa2b15322d5b4d962faf9116530e10,
0x5f6962fb2c8b89e08b295f460,
0xac5f62c86607434da5f121890ecda54f5d0,
0x2037347e21ca212c1d0d7d4b2edda4e33ecc33fd2e9ec28b96ac66397446d88fc800298dc502d7c22b243f5c52c160,
0x40607ed38ffa7a6c221e70e6a60e88e94013807c078dc1e53d94400260549ae1c029613f3f9fc0951a54770,
0x16b6700a4ee08142842a0ae42c5640,
0x454980807d3060e6c293ab267f0b80,
0x180e1e5dba7b8b5c52f3f89553db63bcb734a0,
0xd3d36112d3e2703e0583fcf3eee03d1a05b1a9ed2d9da3abb53dd44005997d6b4f650,
0x80d1b003c160cf6cf57e598630,
0xc2225963f53df6050ea81baabf8f0f2c9e01e85885410c46ca79d7ff43f181135b42fdd832e50e0b0689ac819582afb2,
0x184494f88433d6616035c044b31132e3f8c2c85ede51d846b689d0f8ef91e88aaeb130daf54fabe04c007a0,
0xe2748ae9d50372fd53e14fbb07458ea17d7768143850e088088679970582f91,
0x203844a7a681fa7aae27823286f04208809a60e67c47fe49fed38ae6fc2e0c90646ec150861180654f7900a304b8fb1e5a80a03329f021cd1b01f4f8900fb3dca0fba5716538020cf2321ae5460,
0x4070894f4da7c6d3d57139826c733e23f6f473521e3a0050c1d9de693f0b8324c1d193a63ad9f2f8926e5b1c69bb85f5dd633dcaa1647da01e1c009bc380c89f08dbdff8f822f424ae2bffede01e33c2e02c1b0da65dfa091c08a95134f455640,
0x80c461cd1b01e1302a4f44d714b0,
0x8a905838035c19704ff78022a5449a82b27ef0,
0x80fa609b0cf05640229224100,
0x61129e9a07f13d3d569f1b4f9133e05843c7f9e7a340c9ff500c85ae2b570f42d8bfeedb9f0cc054f0e1f0e22c1d6f85fbb04712ecda7ca8795f7a7ce9870a93fcf5c029f3213dfb2b4a890,
0x51b003ecf19e2cc0]

def stepBlock38 : List Nat := [
0x20dcbd01d9fab4be02400c13addcbfa220ac31,
0x40715ecaa1d6a95cb1e7097d0b2fca207fd3be713b4e456b4f9d02630446c8ef3b084890aee12ad5d3ea6c3c3864f3f441152a2467a470b032e0,
0x3dbdd9370240580,
0x32fd63cc1a750363d3e940b8130806ec5577ce1e4d35dbef205530ea7d6b701,
0x8d70582d32cc44c3b0b36fec257c44e85b5eb7c855750,
0x4074f4da78ce27a7d0d1cd6cbfab08ccfd3ec60bac750ed88ca7997e40d184c3e228d60266160cbf8617d7768a2eb360b3b4fb51d42381c00e69dc6fc1148b203c2286197ebdfcb9361c1e89bc934fb95e3a8cfbcf04411cbb98841b0b377a022ab0410f466d20,
0xd3d369e334fbdc4f4fa1a39a807a7d8a342572c76c4ddc1ff185c443a9b1d7a3ac2c185fe0943d19a8bce3d4b377a022ab0410f466d20,
0x80c461cd3b8de8928758e03c261862a47f0470da4f45e36b6c3085f5dcc3612cc5a61d414e1ae95ef0419f79fd1a53d582ee3bd06c3701,
0x11520b06b63fce381ea73e0,
0x40601f6e91b04503c8e6067b639194dad69f4bc8cfd9556431e180b626fa7e480fa60d7c2c41ea37c0,
0x101d3d340fd3e8713d3c669f826dccf81653ec4220461bc10913983d2839559f1c846850f2fc5737cf3c8f10059b0c098c3808a5a83308e29f8b4fcd0f2aaf5014fad85f56556cfb03248b6e4f17209740484ea8866acc523ed3da4b5b3ef05b0dbfa0633ce4e4a0c0,
0x80c10b3f8ac4aaaca3bd5b1a53eda48fe04b826294331b0,
0x101d3d369fa30894fa1c4e9b298edbc84695c91c4c5f1d638ff02642e201b1e9fab2d427c1984694f2d058cdb12082a69dbaebf9dfc0,
0x2f45bf9d446b2d0040,
0x19598cb2f55473131290967c3febb44467b65c1c89ffded744a7e88096d870,
0x203c50a792e27262118162b758ea1d2bbad90b9914800ff85f5dda2807d38968c3a870019c0986784429fc2f454fdd6b291f68696cf690915aa691,
0x8f775dc719237e41a00a870b5c1122309f0,
0x203a06a6a298262853c944a28e6aabe95450c4c1446d5cd2a53d31311dc4a95f3450f71155b1bafe4e0177a60082a59f228daee9d3fe6cf0a7d66c574fe95708df170ce90ce3b91ae02675600e33e0b3a0248340bd6dae3b8e75dca2961ba43a9a8c5783e04fb1a9a0,
0x20311867a58ece30800f856f0,
0x19921ee960cf9269ba5a2d25719e80,
0x81406e4a146ed21d9707329090,
0x80c4a00f1cd084845a2a9d0a971c05676b0240a9182e034c896316b1ec27ecc19bc3ad4278a9190e2ae17192581358a348a8bd6944a7fcca153fd52c1efbb269141c7d2a01,
0x101e2781d3fb69d539b94fa16ae5e43fcd1046e8440c73caf115685a0f109c01f8e64ccea7f893230ae7889d6dd5fed0bebb8df8e000984429ffa85e487a3a9eb0d646bf5f547af6ba94650934eaf31b259b4b0570dd23585f40,
0x207dc3423ddd70044c8051025988dd5288898be932fd1a4aa067e711a9dd488332c56cb328710,
0x80f14313c2201624764d5bb570c4a7f2894540043782104d6670880a015dac1518e84aa39a4ef276898efa334abc6138692565caaff50062f907383f059428c6754016963a2012edd9880b5135316b117d28bb74a5432c1c1c127d90,
0x80f1429e4b89dbf82104d411942233faa756e2315dad8e8200ef9cf20d1794aa26e3a850f72c83688d94c0cf2321ae5460,
0x31ac0d8ba1dbb00125b60,
0x101e2842262702ce2ea9c71846d5cef8678da0d3aa6302d01792bf665512765174db8e7cc408ab942dd213e96150d5011a8e1f02bc9c69c00,
0x6470af3db90687e2e3ba30f7e6467c63ac9c034d1,
0x506a551371cec8f9a5087b9026e944509f4b009e0,
0x101d03182535161129f22058a9e2a95143130511ba1357b0f13150152063e00f0750b1d40670790854077839df7ee1c60dc19211010c0cc3fe9468a2343809f8220,
0x2250331e52c673512fa1c166512f5a9ff34ff50,
0x80c0fe27c50a7928942a79a002c11ba152e2a9abd4036a02b50210f02f234475039e5788ad02b458edeadf07e3c43998348993338e01ac9ba90be034c89484a0cc2e6827ecc10299d8278a92a04a2b4199d3a9465083f72960ff926918ce8fa6a20,
0x7afa874ae58e992d90062e0eee0ea3484e21c0069067483ab590cf3d153f859b1d82,
0xe010660864acc64d222a4ae2c89d9e80,
0x4e029fc328d13e60,
0x101e27844c5051aef62e9b298edbc8828464c5bbc9b3344e16a01350299a050eb1db10c8a4010b9084e2540b433c8fb4ef8cf53f7471a260443d8aa06a8a819826c21821e634b11413d50310,
0x76ba575e46cc69423a452abfddea059e83c13a6012d1915b8a62a3c98c1710,
0x80d0280c83016419c856199503d79ec15644274b3d4641ea06c24c9416d1,
0x44f9b72042a24544a62380,
0x62906716310bcc020,
0x7008b5a5e4339d9d9f99913b11f19e80,
0x80f13c226286b940c509a313c1c039df68ba8394d001608f27efda03ac501814486aae38c91d43d8f2060f28906586230cffd403110f40dd4b40435410686979bbae8c408ac5ba8854546541176bcc695956abb9fb0d8d0622677aa826d5811c4b304f38e39df259f2ab190,
0x8542dd642f0f3a59f2748ef829cab1937cab01ea77a0,
0x407bb4ef158228a005c943456ee141fa51f3a4b3815b210e70,
0x20dc5c8bd011ce884dd589d3211be7692cf0f575135939f00259c1190b67231571,
0x46789f4461107ce53fc7c07af70b01ea3fc0,
0x203c4f0895051c50d72058394d032d072234680b15bbad23aafb5325acbc558e95ca1ec7a277ed0baf4080317047feee30e7242cd44707cd5055a82cde43230aea0baaa88d88c550617be05e54911c8140d8108cb0]

def stepBlock39 : List Nat := [
0x142e20183f8d08422e83c80caa001b95511b118aa0c20be2381b1961043d1392140a7be2a40,
0x9b54c432f2402084e8c1ae3e622fa460fa2924d2cd892f36a1,
0x45bd3ad4819d64fea0d35bea48af00e87c0f983b8196b70f50371be1fe7580e0541b54fa8cc6031ecfa424fd3d4872b75482f49794e0a1a0b2497dab40b560,
0x4c102a8302a0e3c1c039df7eeaae38d0b9120cb0326220,
0x48b3839df23616e374ffd7982a28739d2998f8a8a598227e1c2088acb142,
0x4066080b75839541d40b087ba8247beadda77b18626af93e228bc87b5af4fa952226a3067507941cb9e67b9f31a31d97d652e2108112c04f84f33b04310e60f1fa03a0,
0x4075bea480eb769df018f984fdb820c7ea131d11d1ad5b33ba4962fb3fd712ab2160a31652b2cf9fac09e558ca583be4423ff0,
0x40607ea0cb4fa1c4f0882dd53dda5e277d720729a0a39a82dd7abe4fd742476aeea07b1ef507db19040ffb2f50815aa42ebd0a00cd543456ee14472b56628fec94265c059c20d5729c9c95049a0c67c0,
0x2220cb082f58f540,
0x4078a189f5c8301d685ea11227cc9ca7c1b0f6d7003df3920eb11def1afc0bca59574e192faa0cb384e494e0,
0x2e68fc58344dab5ff78b5625e7da3060758e291591,
0x101b270cd4662c7dae1b3d4310952f5f8019ba957d18db10005a84882a54f4668f2290419912f2db0682663ed4065fe38e1,
0x2ffe211135b0256ac898a5157da37589d81,
0x1018b337512f13535f5f8559d81,
0x4075085844c4fae54fc105e6e4d02a7a8328603adabba8103541d6c64fcbc87fd97cdf508d2aea92c86374c9f347068e20f5b84f8cea12acb988952082062622964682a3373f1542642e0c1aa13a42489881502454930e17be0,
0x40708950a1c4fae58a1910a9dbf82104d27f088758700af432d6f9dbb7d9bb2160881df42a64e2e4adacff4b6b81ffbb88d8aa8a1550613680,
0x308950a5d727420eeebc8faa216975015a806b031,
0x1072c883fc48f4ec5441614319f12993687c850a9c90c21287e583a96ce15cff2ca5a4e9fd830,
0x4da0f7142a594b084ce1560e0,
0x203d72c4f8a150a584454f91073dbfe67eaa4fe1be08ca1c0adc399d7f177d211ae736ae9970078e341c3aa46ea15277c7aaa15ab403fdbcb34f958989cf9fe4fb349f0750b119f4b0d1ae89d0a7d5f214db4a90a198dac54c0be007a0,
0x1f6213e7e628a3df875386623e2470cec0bc27a5b7b804c89d8429e80,
0x4dfe26e8fb51ba5bfc5b680c0120,
0xbab79e0096b42db2ad9608fab249a2ab400d04347da0,
0x80f5cb13c2251cd4e7aa7a8509791160ff11b570e675e47f8bbef0cf81440c03d939d51ae168296de597a2898a85ca171f0212a929c683329f34536b739a02a340199542f7092a183398db15f97c545405c5f740,
0x2035a6ed4932e15e50e08d001d52139821f32e7540127d13add71c465720a8d4b676734054680332a85ed4307090f997f2,
0x80f5cb13e28542d61128e6b50c507254f50a111b5748e1ccebc8ff178dbef0ce0b890c40c03dd506601c9fd43250b88060fa8548f52d01fe30f4060580090cf05f1104755a58d58dd392150fcbf752ffea9f2b50b90,
0x5a2817ed730e208ba2588882be80911d37b5692f7c6a0d8c6e5dc61e0,
0x407ae589f142112a19a0580e550a5c988cdbd4146c7a8758e91c39a3619d21aa18b815392142e03e7120c2a51520150d16f248cf0b01ae3fc5461ea2325ee338dede40dac50,
0x407ae589f1421100b2a1aa1ccebf8bab7c988d2bac7ac7a520268c201fc21070fe089c19c7f94532a5427b2cf596cb392182ced4345bd867af70b01ea3fc0,
0x80fafb2d7446470cb4da1e915afec27d4156a0b3790380c8dd602ba82eaa01,
0x406881d0c01c059e0c41ba646ed2a6cea2ea0159a84524947e87ef6c36a4a6f8ce192af75,
0x18be330bc8acc6c968ede0c407c0,
0x80f5cb13c2201654367142a1ab63d2b943ac756eebc9d29332e47fb0e65fabd1d6c89cc2c1981cb3568a42faee67e23837e1d45d5881300532c4eaa1ba28477e47dacb3d5220fbfa870eeea1ca2b79e79a4100c47b2022968aaca1c564b3e42a129aa08a79da09b5ddf3f6bb8ab190d8ab077a0,
0x3ae589e1100f816543a4c129f2350d5a9eed3bc9fc9eaf1c45e41143de8a2d7a7d4a9112471518150f3c79cf354b0c4346a83ccf70,
0xbafafd41a596ba0746fc064baa902606e65f5809d0e036a1,
0x203d72c4e05950e905d4297143669d6ea163a876860543c5967bc1d7283070fdccb85c6220320,
0xd294ed54226178131bf37c1,
0x218006550f9bd2adf32256676f621bf2eaa409995996274c44104381025220c0cd986cbdf2f69661c2dc4c171e4c0,
0x1a5bbe44b2ac6658832cf98760,
0x80eb7bafddc571ff3225666ec62d64ff6259809f66e3de8f22ae02b419ac1d7e63e87ea13259e32ea9744746b56ccee929feb88518b29509ea880a063f31e7442447c74592c27a3eb069b892,
0x101eb901f05d42971429ddb89e8e6b50f5a874badab8ffd9eb2eea1a1d63a87eeed3baf628736b924f8e22d51effd87bc2f23820837ea8828055292f428033522b76861a404461c820ff3d79a79e15b85a62fc5003e7efc920,
0x407ae55109c50a86ad3bb713f07e34a521000e6a7ca88c07ce78980cf50b90,
0x10180556f66768f847782ce8745c709554d2fc5c81ed574b2386be79cfc4c7750,
0x101eb9628543569ddb89e8e6b50e9a88488dab8733afe2ecfe360b890cdb026e10bce00f2d4f9c27aeaf4332a222024201510d0987ee1fe8347f139215442811077ad21eac6a5a0c6e61e0,
0x14108ee04425543d020,
0x4062012edd4da2b15cd2b12d5b06b17da4f2c99fcf92974ed4f59894cb0701e1,
0x101c0ea22b8a150d5a776e2702cd720de134adf430461109ff33b57dd82a01908828c647194f84f01f511913885e694c692dcfe133f2e0814f6a88eddf15209868f4f6d5760,
0xecf1ea37c2cc14e0]

def stepBlock40 : List Nat := [
0x4071dea233860255bb013cdfa9e36878083d086a83b9d05449450943bdfdd73420,
0xf077cca14236192824ae0f6658c89e0fa7f0111970bc1,
0x203672ebff65b0e0f210a896c618663933508354b0b3b8f4b404489ccb93f82c30706959f6294cb7810b21ddbbbb581,
0x203118733af05c016e2f8b89b8701edbd8e5414cf1de0f1d44c666f3329191cb3e0451861a188c228043d41976cdf42320889d02729fd3ec5c1b4d1,
0x6cfb3fc5003639378c30cd0b6c19fb6a4c897cdd4be910,
0x2ce49672cec712f35131c9d9f18610ce59d2c7b7a89481152d19716f41480e0b00ee03c7abc39be0a721900500876e7ea66d2588b29ddd0272fa110,
0x1a7e885720697f65f2785513f02f0295139084c1e8154a2d0,
0x4074fd103e15c81aa388fc9e0ec1544fea2722001e5513d142e0e01fdfaa53f736ea283949db8b078675a14e0152de134221d2c5ce968698b79d04070770,
0x10188e2a3beb2de62854501c19e861dd2f8089faa399a23c27d0f75f14250ef7f75dcbba68416f53a08a01a67118b581,
0x5ce80fe4f45811f51c2b8bf0ce32f51290aa27ee1ea26a8f52bf186e3ffa8a2bacdf9755204c0152de196fcb2c4e8701bf93baf208a2314ba66a2934b5b3a587e803a0,
0x10aaf3e93dc3d44d6309b68f549e503ac685d54dfa09d2771c00,
0x101cf762814250e19fbfbaf733421a63a00,
0xa6647db60317552cb13a0,
0x406e7407ea29a8dc47d474580ae43c4793c5fe573ff51510e08effedce8af9860255bb1633da6011c3a0f5298f3a9649d510abcc68c1df66e7e9a8aa8c735749fabeddc3f1c0a8acce35072a2a18114733427d0f5449450943bdfdd772ee9a105bd4e802212c94e3110,
0x101b39c62deb16dd7ae14200ea1dfec25404defceaaeb9efea03f0d088e3410f396649c0896ba399b311938f299dade11e962c3d2d76780e0efdbc7400f8c9481cabac41,
0x2031187302e00b4ef63eae57aa2c351259a80eeb380e0228e669c794ced6f08f4b161e96bb3b581,
0x767af4241b809357bb13a1c00,
0x203f62d8f4fa5aaf1ffda8b4a875d70fc4ced048ae59eac08a399af34f3c179f7f770f9336907c59440e354040d61b62eb3,
0xd2c047a5ac9bcf0,
0x101b9d64f03e8dc47d474580aecb3d1423be2317eac51df783dfe2473a2be61809568a6ec58cf6a1c98047175d3e9298f38d0893a3e4c466a2cb516d1c65c88b2d7552274381bbfbe17833b98d31d007780ea8b8b3fc6b7cff3ff46550,
0x80dceb2781f46e57c23ea3a2c057a8aed45d446ac465e3bf3a2be61809568a6ec58cf69813bc8e13eb32b549298f3a61933de61c249d1f262335165a8b6bafaf9bf50f423b5755204c13d96820274044ad891c0a1d696166eca8a6a9f92bf7d9b9a91550558278bba642f0528a6422671b996201fd4698d09b98a7401de03aa2e309392bc9ff46551040,
0x406e7423ea3857a8aed45e446e1c36a37fc16a071144e94ac01b1299c21a020929f10227da6de59dfe0816824d412b2875d70,
0x7273cfd0,
0x1010c665d548055fc3869586e2319f628d32b01,
0xce7990c8e508b28750ea30b75c08bb734794ce41032e5c28ae92287c0,
0x101b8700f55e568f454d4cf1f189b54625fa307847b1ea1ec38e430f56b3086f0e044511db010a438cb786e73ec51a60,
0x295ca1d8b82c32380,
0x2e1ea31b4a08f54cf198e4f8ea323659387111606e5e80d461756275db1c00,
0x2834c5c16191c2fb1,
0x80e32a3a8d32191ca50e6678e6a50eeb81126e19751e45730e0c8b3ec52aa6a04e447b1bb6c1,
0x80c46e1cc1081aa30283d1eb500a9a99e35195458f198c4d839a2728f17cbaeac90ae381454664f862c29199519dc1e11c91143d8708c61f672ac89ececc51af3583,
0x80dceaa2fb93c0f88fa8e8b015ea2ba09089c6dd588338cbcc8c694016b123782a3431ddbfa7fa88ca0e6180956ec70f7691c539bf2cca3a32e02014e1aa3423a00ef01dd9e8e35733695940,
0x2770a9d8384d37f4fe6dccdb21b87bbece11c442c38c16adb82b02,
0x21e00d490453367e80,
0x99b48b09b0622674540fc238d044a60,
0x142e11c4fa9f627b97f51b118206c08ed58a20e458759f675d0e1c4438d1,
0x19880bf14362877ee14fbaea441f87eda08b30,
0x91b1ba72d0062674ac0fc0,
0xc4f8cfd5d711f6aff2a372b5c8a449ea37ac33dd1e31d4873507053b211,
0x4064c47b6188e8af20e14780a9045dbfca2a7da0d00,
0x351bd3ce4542380,
0x20373a03e8dea34a23c2bec71199f17eac47700e473d53e8d5c7a8d4a47a8dab2748e50ed59712c84109f07c301aa382d0fdd980fc4dc522a8e2d4726739274a647cd0480c7e259c1734fdaa69929af9570,
0x173a03e8dea34a15ea39a2fd588ee01c953cbf6b4786a8d4a47a8dae3fbe859b2e6430b34705bc2cc48c14cf23dba628ba2430,
0x407e7e37ee621758a976899e69f86cb994f1a65223f60,
0x101b9d64f03f51d146f51a511e15f6388c5f8391cf54ec1e15c90a47bc067a5a6c87c44db61e1e3c609209b46d2fd679398fe8f8b33325475644997023a87b1ec307f51c9b9ce71a663e3f69664a9143614f0,
0x80dceb2781fa8d288f4580af51d94bcc7e9dd440462fd5881c8e7fffae86fe16611448e19563fab25e432ee93ff3cfd68c22f2ed19fec1c586ca48ccf729f7350e5221a6bae7ec4acb3d040,
0x173ac9e07ea34b51d9a8ee8bf39fffc7003e2908329b7cfcff89d507117b221967b62560,
0x80c7004ea838302c88658189ed8152123b31017e22e7accda5afaca15764a0]

def stepBlock41 : List Nat := [
0x67392763e47c0bc9ff46650,
0x10188d5bac765c994e88248c15aa3282c69c1c28bf2cb3dce1c7c7d479497e3f510dd8b37df976899e0864b386a3d31c258d09f6291c51f1a663acab35cf9905334fadc1,
0x20313680e4540ef50e53a03bc5f60,
0x5ceb2781f46f51a50af51e1a8ecccb54038a11df6aa0b00945fd47b41ca6815b8e37bf37663ac1e11c4012382c32cf610d63c210313c7d41065a12f3771595d0dfd8812f214ce68551f179f517189f2cc96769466ce70,
0x80dceb2781f46f51a511e8b015ea3c351d9a8fa88d804a2fea3da0e5d7d9fdabd085f0784710048f43d22b50cac34628cb35313a6a322c5c99858a53545c645b6bc072670ee3d46f829c7482b0bca116a5a7dfa82c87945946a0ba828bd3d0b05f0e80f729abf205c756502262c94e3110,
0x80d9750894bf05930b1f6257f33690205941aa0,
0x106c80c88e4cc6174c3f0,
0x218151fd0,
0x406979bb4ef7a927fef88a22c4f7a444cb3865d0268c33a5dce384a34d3ec50,
0x113e1ea3d9fe54826a40b520102eeba116ab51,
0x8607f501942e25c1,
0x2031189f1ec21bd083bd4834038a11dfe0e90d55dc18238c46d120dffd7fec4539ea422c7dbb93ff7ea2ab2cc90,
0x40685f0788054854269bf84427f042e1eec56221422d53e38c1e43dc079df414028b8f51990b04a60,
0x2030aa54f521991c994895e43607729e3d49b07f86f955c7ba9048600e03230ae845aeb4cca836c0634d1,
0x80e32ab2392f933694e81c09fa68b4d44e5651d627592084095f489837b93752c412f1ec1,
0xac791c9948c6544af00e8371b6cb81de7b8f80240f51a37541be52e7fd48841993b88a5fa1726340fd1ec871a6b722,
0x4066d59489dd804b160b5555d2e81a5886ca5a29feb52283c69515234687733f61a60,
0x11101c040a13a4af645eb4460,
0x19ee68d4bcfeb5952290,
0x41c8e7b00942a9a2aa43a91c3e0313ffb3d36ea44aa7d0b88046f084a916e52548c62c0ef8290dd0f950f66545eb0,
0x59eb6303e226db0f0f1e0d546c66cb32de475c38880,
0x80dceb2781f46f51a511e15ea3f260840c235623b807239ea9c2a89feb7247a91a8e85ff3078594f3523933e3250b9b3336e1c0c43ef41c6ea39a867b2a2a8e4a534e70,
0x80da2ea3a067c64a1736666dc381e87dc9b804507080dc60c25d92c132a706e017881353a2a07e48926eba8730e1,
0x2033b839ea9ed39ebdff63717e65f46983c24fc742a482caa10f86d8c11373365e62de5d5c37181a02d782dfb4b1,
0x4061f001cefb29767e81493ba37a0c28f38e320160993d5933f482f5cf53e9e12b48226eba8734d1,
0x101d04f6761b73af60,
0x80f6e9551062add30,
0x407d7ce7a17c1fffc40af0237cf73468ba6aacdfd493416e3c0e81ce60eb6de18833463aa4a2bd01974097243657d14f7118cd20d37af0,
0x4060b53d082771ba657f6a89a4462e1a3620,
0x80f2673ed3b1b80454926a4ab329103a65c86c91229e0613fd1f2a4b3413d5cab98c357b3721,
0x15ca0167df4e250,
0x2039948d0e465440e997366a1b2a4c2fec53c166bc138023a61193543572a3257c4cf23e7171d07032d0821ee3348cfbe178b10c941f723344204c9b0903721,
0x407f7e4fe0f10010c9ee7644082594b513e96222a5d0338a9af6b9ab11,
0x407ec40b75a1716e84e04e67d52696460822e6158c95c73fed9cc2c60b04b21b15fa2314f020b58c60d572f0,
0x1a930bef8ba7220,
0x203085f0789f1e01ed0391faa4e2079526d0,
0x80fd8aa4cb5275088042cce134c2b515c5d5aea4e2fb7581e0f72e47ce84eb8e8d9c7e61630589be1b0080a78d50c672f0,
0x80c26810ad62b0,
0x80d6419c8567fd6b4460,
0x10180c13fb4e0aac6f5245a92eab7c9870004549e4eff07653c9bb0e331d31404861967807b0862ea47e5e6a938ecc1609e9d0cf84b0812a5028a9f7e5992178b76150e70aedd77118d100d36a70,
0x20300e28477d9fabc1e47326c5b163aac614082543a9619515e426ec38d5271940add768aed2d2eaa4861960b4be04e0dea9af329d0d684b253ab44103f5a940ec914277efd4125dd3373fcc1a6cdea70080,
0x203ebf18583e3bcc757763451aa334b0c741e74a5aa93882dd66bc13c7db6f300284b0862a50352690,
0x2038ee154031bb1a282547814250255528a944a2c75fa946f3a461940eb47526157005bac0f013c7db5480028e26b02fd218adefed386149483e88fd5c741b2719fdf0bc0,
0x407d7ea49a2040bc0ee30,
0x20373a2ea1fe0ada8148b1c9ee6463b9abf1a629c0,
0x40607dceaa47a7ac2ff2b99756211f93c2ba37a8e4ff5b82a9a2aa50b529170e8f5f05a81529500e77f83b2a41c264e25bc2baa950ebaf52992567182c1321a5a0bce759d4f2940119b0,
0x101d2f05093f429136982647c02f48d8543a962ebd2d07d16ffeec14fb0,
0x40783dc3f0700f6ff500c50c666168cafce69318ba950aed2e1a60984211f00bd512d91b094e3992875d70]

def stepBlock42 : List Nat := [
0x102e04dd33301560,
0x80dc3f0700ecff1d4047ac7ea95298c1755e56afdc73841b85d481d23d8a179a03ea61db342e5a618e5a4a954ddf01078627c00a14f17e439b7329c1a60,
0x4060b8c30cc7268607b83771c8f67c40ea6a09870c70782d30081ad54aa5db3a17820dd64a088334cd0249326ce3b9120409cb3e1,
0x80d939bc36cae0250779a661d1b5a61ae0,
0x80f63d0c60f10098e4d2c52d16fa958dbf31401033002ec14fb2e4114a95aaed2e1a64203bdd33280,
0x2030aaa956ec770f431a8083cc68b0aff7820b2506b2c25a95cd9fa89cae63d434d771b9be4121660,
0x203a7d0d4711f1dccfec757c33a85cd9e4f42b25bed765c9365d0,
0x40607dceaa3d39b63b8672ef0c0140df87d0107f71aa0,
0x21f5ab95e39a4fa5304c00,
0x80c960985540bce7f9d4ff900119b0,
0x40607dceaa3a370af93c47d48f7d8aa53a65cf585fe570aa1d027f5245a95ed4b04380cfc77e0e01d84126750b8255860af9bb02b7d8af28710f2faeb80539907e54b1404087d4b35760a01f5319fdedb8d52070200,
0x101d95402e5642a503ec47fc2b00a60a0107ddb7fee81c6a8080ec96d2,
0x2a1cd02450de82c1370,
0x80c1755c0f0d7c2d33910c20d0708c1552d598c0,
0x203a964eae767344b5300,
0x101c770fca5208e254af9a29bb186152d93dd2c1c032352d1ff0ac8601447c02141ea5bb52e10505d92c1309ea1c1a0bc0b0e839d4ff900119b0,
0x4076fc3f0c50042d1aa5c2fde8e1774744bade4f543554ac4520,
0x101d48f69df207c03b2cd450aa3a370ae7ad1dc4a95f345376057943a84aeba5307e54b97413799679a9ba004552e905d5703c7a66c2ec73851e211504c091ef79d5a24faaded492305a1dc9c9b63d80436028ba2014430,
0x203a91ed3be40fd4bb4cfd4746e8b193c479973d60288efb1d8b92af9b3c9f90731889e85629c96434b45d80545946e126cba02152e55e80cd1e6a5c297cfdbd0,
0x4060b03c35f5304e020a41e5efb002b94205fa20970cb1e70c2dd1517123afbfb312ca9408ba1,
0x406fbc059ba057146d0,
0x1ebf3de87a0fa352f50,
0x203a91ed4bc40fd3be6a5a395d1bd470af93c47870477ff612a57cdd8a97c8af02dd687ec6f4cd04f0b67e3464c08f10a902eac6a5fa9f4f79de50659e8a128735269b5d73936d106c03db1ff3ba642f3f31c2ba33cdb88c55c0699c773a9dc6bb93dd008f53d45d10,
0x203206018fff48419563fab173e861ff08f3f4db20c22e22d3fe3b812297335fdc60bc4c80049a095351ff1,
0x149e404db20c0,
0x80d761dcd38aea3aaae338f1,
0x203f6e58edf1d3148cf49f84ca74fa8cc09a9a7244b2e2c2cd177dfbe824f694c4dd08f5163acf3237e1,
0x101d4746f93d162ea02bc34b4c51c380791c010d4002e2d46304856c990cc9f0e54604543acf2eba903eaf4cbaa61a0a14bf561f5255547c8d4c45a661d3b5a695e0,
0x4074ef903f63d1bd473d6b3afbe6d817948456982643ad417a46c2240c9418363340,
0x203a91ed3be40fd4b46a60201e333a15ea3ab1387614de2d402a6b5e47a3189b54c16df98a54c5404023817b1e0fea633e1e97ead7761da7d9e1d6b4b52361a580,
0x59fdb6594b0194c519a5aa6262e4f676e8b0ff7f57e1dbe2592,
0x101d48f69df207ea5a3530170f531d46e15ea3e4f11eac56bc8f454d0d2dde2a98289b6c7b7f35131c93145980801101716a32ec582454c8563d4c364fa32ab1dc0a14bc78861b57f7e76fd6d47c8b4c65aa622fabd0,
0xac71169c8dd01500,
0x20308e0d07094b513e96222a5bc284968c730,
0x407523da992b9d54b46a6020780b9588fa8e15dc3ff042dc68f454c87ebf89b4e702454cb4adaa65231cc50040cc2685b4c4fd6d7b41967320,
0x40607dce8e7e4300710002de185fe4f0aec1e12cf0b7181857f43f3fe8f53179d49dcf974d434ca5e5da3ebe1b2690a7a821,
0x10181f73a39f90c65f53d617e15d9eb731fe11592929265533580089a0956c1329aa1efa0bc93922890e1b39794f18c0,
0x407523d73aa968d4cc4060800479dc1cf54e205a2466c1f0cf4b9214b80500c2a3659d4ce50b8478dea1ec7c6818628f02dcc217c30683840,
0x2800eb65d605cb4ae565ed841ea90164521d348679ebc203234ce2310,
0x80ea47a07dceaa5a35331018a99e8bf0af93ce7fff0cab1fd587fc23cff22f179d47ce5a97a9a0d4c1603a324c435d0,
0x80c821cd0a800458f4d34099fe8a4959de144088254cf75ff8310143abbcbb44674d4930,
0x80c16800b1c13c2c1c95bee808279715055f297654d24432a79ff02a3db4c40688143aebb581,
0x80d00163c6554410788d3a3025d467263baa69b42614867df52f94992d8ea34d5a648248f510,
0x40602d52f98696dcd1534f04da411351710,
0x2036012fb11bb53a7c044d4a4b77e04da612322d3bc8a929cd4cf5281a20472fbfa9d6ed2bed50493bc0,
0x4060e569d5351c6e85c23d4d552b86211a2c7e4c166bc0201395f53e67d53593bf43cc5c19858df6260545c61b2e193ea612253c433ce2539a319f7dd9ab528110f2f2f0898b2538c45ae3142,
0x80c161e00d539111d0b336150e19c234b1,
0x2033b854e184c40f0cce44ddeb85386619b07d2f1f422a764b04c870682f4892797c360c614f0]

def stepBlock43 : List Nat := [
0x2033b854f69c85c2380c54b65438c463761b230ac8647d5361a9b2aec3bb0589609961e1c1b0dc505e3e06c08a670fcd4e01066c5f1d9e49b86fd8dfd77b8d2,
0x80c2bb2e56c960990f7da1aa82f491462f3a8a50d8a1dcb29f75d3603f3d7a562970,
0x2030af6fd20d3b188254d42cc9321d4db676bb0c205066878626328a7afc0fa6d895e9cc0,
0x101d4d16a662e7407ea47b52d154f91134015c47e4f46e8b065cf585f8672b154d76ff8382a6d267f46b2199fe3b9918cd8eaa9b882c0f03c216185f20904d14f23edf23d8d3f345d16d807e439cc3b50b5219e3b53459845fb45d5cee5cc0a819931017e286c08ac94f71888c632572f0,
0x20373a03f53753b839ea9ed38af8f588506d98b8eee7dff637860694d44e17e3e8d398e63bd2184a1c9701dcf2975c3e17a83f087a9ea6da01011e960cdac3d2d7670,
0x406bd573794d3cbca0,
0x80c0fd4dd5ceb2ba8d77b174d94c7623f2795f237458a8f40d1385e5088e69af8876c30365552e6396c9cd4df4058875379668dd452061c5eebea2fc9a84b807e2f077ee70b2b4b070477ff612aa1215e0,
0x80c0fd4dd5ceaa70395c8506da469b2985711e8dea388c380a6b94098a239b1dffda53e2254ebf90a02341054d0e3736a1d75c3f353a5600422902c047a2bcd6f0,
0x5ea2b3b89c8306578369f17a780da56e9d81,
0x5f12b608801342d58efdb5a9c4a5f1a0d58102fde5f5c0,
0xd4e344d823d2c58f188a5a07e57fb389076804537a7656cf926c178668c9410,
0xd2864b92aba872675d70,
0x80750e9d80dd74dc0,
0x80c0fd4dd5ce847857a8e8b08df27d4e0763d4e148506d977a6c77ca1bc02370e669929a6cd8af6443b7e3ca7c7502d78a9bcea4e6204c63b4633039d4e442a95fccde4a7307d2c52d16f60a7dff7a9caca644e3648835d5399834ac164d414cb6584a4e992c80,
0x82e73c34b1,
0x783a8775b5d72560,
0xa17a589daa5af5ab11,
0x2030aaa9d0b87c9baed7a603ba806fcd5195d548134d73ac658828b1e625433777c02353d4e96948a8d8aa9d1488d53a92bc116f1097deb701,
0x481bffd4eb5c3f562e7b1e19447c23ce1c67fd29b698fb53a533c7b690e0,
0x158e39420945790,
0x40607ea6eae7415ea7020b2141b62994d13154ed423d45c543c8b3051912677d8cf2677f70,
0x40607ea6eae7423c2bd4745846f93ea703539dcae428ac40ec36ca391aef4d94c7711cd11c4414a6a267ad941e508946c43b57b251e32af994f8ded54ec586b9b3fd8e02a5f2ebf98a36b3e1ff2df05d62b1ef53d9f8df92d2e3cb1d5756204ce2316205d32c4976a7730b8eb9d70eaa0d7f73bf53950,
0x407c1cefbf706e19d0860ac331f728d9fef53950,
0x80dff93f8aa682a930d4f041b906a5523b7571d063dc66cf824017926cc9413340,
0x1a8b8847946ce4c331e788644f88a0,
0x40607ea6eae7423d1be4fa9c0d4ef55baf471a047c1e19c42836ca35de9b298ec46cd569c0b053540c4c511e588e69056373ff53c56cc090800454d55602041ba9ea79264499c4da45ca8a8d2128d93800d28a369ff22b745753b90,
0x20303f537573a11e15d1bd4e06a77b53cd56e2fc8506d947234d94c7623c8629aa06899e931447357b0829fe2a78b2ae1a9daac75ce0a82095e85f153e98facf89338007ec9411203349360,
0x10185765c9570bfb43628754ed4a7dd78bcea2926c07e72fd7a562970,
0x40753bda87488f0ae8dcafaa70353d1a9ba9dc2a7c88b4ef62598288f638db48d7794c3831bc4797468a6a267a4c511cd6cc0d4f550b84750e31111852be99ed083f35380419b02c6502bd09f37f5a2218e1f2feced4d3b0f010c4cc0cc29f28d986c0,
0x80ea77ae755381a9e881fa9bad4f64ee153da723711e23d8e67c8506d8a70b8675ea18df468648a6a239b51ade1c15ecccda532838041f7d4ec741f814099c812a7328a928d90,
0x32fc1abdf1860cda681285c2383658f88e2dfc30,
0x277c1487187c89598836775fd6a1c88d2719b220,
0x203b4e42ffff1bc6f008d4f53e59548cf786ca8b8c5d34a7ecd56999eb37fcbe948bb74aa883446b5a5b1,
0x4e785550364dff87c54fa6ed9970af28727f8240026677883701,
0x40753bd73aa9eed4e06a47a07f278574583b839ea9c4788c6d94723298ec5f90a07c33d44ca6a267a4c510ed5ec2880f0957cd4f86a7da19563cffce1c423cf3f48bd15e694db4c7d9570a8719e5d790e2567b60,
0x3e44720a5fd799548554e32541da0afc8779f42b01537c18e49b45c62cbb53dd72560,
0x406eaf19368bff59728fbaea5c95bd7ea790aab8c4a82af15f02af3e0,
0x406a0d23058c5ab37a9fcb7c4255c547b48f0,
0x20362e3bb1ed0c82a0b451a722f93371e9d1199e65597b057f2c51665e24f12924054fd5274d553fd8df2d99907ed974a85d72be4ade7d0ada9c0a9be0c71d5e2e30f319b0,
0x320fd04839223a3728783507f8afef0,
0x203e8653eadc2fbcc2838701104a01832c6ee9700cbc112b5cc1882f6d17e438211be0dea15ae29f80afb7c574fd50164bc6f5be851230592658a0ae6640,
0x1a670a47a488806497bf6619c625135e01513c18e0dd5a92b71,
0x8a545f040aa06b0af51e0120e33c6d784f0474f040f8fc458d0a3e4a202a0,
0x1478048442ef8e5b3365d75cd09338e816c2319528d47d4e4055370944c30,
0x3a45ed8a444ac7eda08b30,
0x34ce192f7ec91d0a8e32a81ad78b939278b521ba0,
0x80c2b84fffa2cbb9160afb2788ebbae7b1e19548538717b02cba6742a2f374041057e863b722e17c69ea8024a52f6d65d6a78faa04a5e0ff37f55046e634d5415a670d507523eb029db572c2b34803f65220,
0x101c6f92ea0cfedabd940abce14e6c0290c09381e46bc9f09418f4fc067e16f58a57b9e9f48c352bac18e4e28d207a0]

def stepBlock44 : List Nat := [
0x19f831e8142e732291569aa99b092deb17f8aedf3720,
0x2030985745977547c9f542105fff8bc4007b02dcf1c7a82771c2fab2c786552121f10415fa18c322fe5c2f894873aa84ab38b56a3c02411d18e5b3302d5b2ebaee64b619946aa14a175ef8be6e57380a1a649c29c7364b64da0,
0x101a9730af62d5a8f00907186359696ccbe035e30ecb89e128aeb8dd01525b51018e34e6a7718800cdb9cc65298d2e82,
0x80fdb2a832af5db44ade5c5a9ca4ba9d666f0e30928570abd000e74102a7404a251ec352f25fd7cd21541,
0x40614948993969091768a1a6a5e4784c32d4579bba618fa9004a43fcdfd28d5431efe8dea0d18b57f666f54354af0d0d7398c8105d02cb947dd752e4adebf53cd238c49755e618152510d01,
0x4075fd3b1e594ba8f0,
0x10184c2b88faa16a2c64f2be45fff0168bc36a4008696d2106558f49dcc1727c1320a1444ce860af72f4d434c17c466f04a445daf1354394d94c77124d23484a8866c43d52bb9506a87a091eb33edde5f8add9b0,
0x101d67256a74d4e5f80119b0,
0x4079446ff03a8f7960,
0x80d46bbd36531d894534365a5b3c2c4910ed88669aa44144295ca8295c65aa88af3c6a2a8922e1e7e57a4140d361e81a34bc5130e1,
0x71a2abafd20f1b3d210,
0x20339437e8914e556e483cc555106035218e0,
0x203863e96fd222b8946aa289ee6e2050b545578c543ea410c72e503039c24799d0147a761,
0x407dfde7fdbcaf0da0306542ac20e7431f70fca351f42ef41a2a8b3b3cb0dbc5e608a5590d3e6752486a0f6fa7baae0,
0x767c34aef0e51f2cb086868af942297872e731df60,
0x4060a518656ca65ed1ab71911,
0x101d04f72695f4b0f012933d2e69fd85ebda10aaf1fdaa329629457eb59e7a83270b94fa4e70925294a56ecdaee1,
0x40759f27270830f0a5837ea973e9432b6fd9658e33072e094a49892cf5049497295b9ce139b94a0,
0x80f27413da9d0c34b67c1293b99de1f620c2f88d11334d55ec34c9d516556d80b5e25afa26f00a11b59aa26d2e40237f0ff55176a8c2571eb2a2ddf43aa36cdd0291e85b650f3441fa551a486b03c7fc5ce13c54e8053d47cd21bff5e8c91a28e3,
0x414aa8cad9516ad65e0,
0x80e86a1f5bbbcd3fb5475acef00830ce06351e7a82a690222818e1e60600,
0x4069d434d3740b9b6b6caa64a0bf0096ad034c3724faebd774d88b5479d9f0c7c9cc3039e51,
0x3b3e18f93986070,
0x414a888a03039eb85b2a87b0fa9e151e328b95863997aa4a269955c259502419281319bd630d411cef8555ec0ac61ca64b4a0f53889f01e9aa2a32,
0x70b9a666004b6d258618f3386df0,
0x407ffea90209067d43aa3edcceb9255cdfd5216b3a0f20c53a2551bb7c05573a9cc5f7beef4d0ba51a03eb0285cbe452281555318e37ac6a91239c905022d6a89020,
0x19a4e1a554aaed5037c90439e069af18b18729032d9c1ce0e79c39e5532a337ac5b0f2338ff8d4060,
0x4c2052aa92335453d9e8ba44ae219eed9a9f565c7328f54486080,
0x80f266bc163b71c2c1b82736e068aa46f7f79ff6e1751bebfcaf0527f6a1e74caa4adcd0634d36c3b8940d512b52e39482b6c9ee8b92b4414f55ae44d27af0,
0x15e681e26efd14b1be971c9da067b8a7c55154896a427ed28c4f14e4d793707187bbf60,
0x80d277341f6f2c22684ea1a68041dc0fe66a51fe6fe1af1e05aa4eac877bf8e8cbb36167bca95c69162d2c9756db2a45de528c7ece884f03f4d792e5138c78cbf6a59ee9ca6e0bab302,
0x144baee01e055a51f56609014c1ceb1037d19717ba0,
0x1c68aaebf483c68df2730e70,
0x27991b49fc46c8dd99154a50,
0x203a7e50006023590e8e7277d9814afcf54a944ba9eea95b63a5a453c61246473f1b52089f1d107e9fc8ae1e10aeb760,
0x101a5e63f4ee2cc968dfdf9cefa347d55d85232aa9639d81b1b34ae80cfd0bb8ff950061be71048e7afa2c416cc8e0,
0x186090eab476838c0,
0x20309857c9e57c23c2abdbc6fa7e060175e7c474ce10fe8b8bca5e36aa2295e91f0fd5285368e42a96aafc7032f1c03354b90846f837ae9e502b1aaa1a2e6abf8f4064422c430192632410e7d507fc6ccc04806c2b339f0b63201,
0x1b8863aa4e94d5576d564286420aeb380,
0x2814bbf3044128e0088257cfe188e01923ef5831062fa232aa78fa0eb080321961be1cf54c1ace83d33d2f4d2561ba9728a411c92f2f4d425fbb85d8242ce96149a35aa86f8ed677c27ef9280,
0x18bc8bedfc3fc545431bab780c467007c928d2c8c84a4fdf85e281209c3c2fb0,
0x28bace83d33d06fd418376f1c5fb5d5325ff9c964fd2e91e1bf30046c4f9f6583bbe4a585d292aa07f90f32d2290b3ab29cdbd5928035ab386df0,
0x28baa6682914050f36548714a09f93e2f1bf87f8a8b0a1e0922997b3fe17a4e949830,
0x80f26978a209dc47f9eabd53460e7bebd98f93f42730df0e70,
0x101e4f9d91623aa6ac8e6cd3adb635c91860973d2220109057140aaa6294b852bf5864f1268f2f5bc71beb3cafea9a2e2c14f60648ddf0,
0x9ec09e5840e7b880905760,
0x6a9ba6f4220bcfd7bc2e89d4126fb296e9d80,
0x4062345d5367fff3b07148e36dd623ca52b38d753e48d99107cd5cf4842553854413bfe713cd701cf6b0904e6576839ab6e95a392901b76efe1719caa83c65440]

def stepBlock45 : List Nat := [
0xa5235f1e52f70904e65766dd2b47036eddf19caa83c65440,
0x24f143f44a88af0fb2c120,
0x31a84789891ce5ac67825be772c460,
0x1c2ec2b566b8d53c687510f1d0735ba64e6aa76af7d083caca85de0,
0x4064593d2dfff2e910e25e90b086aca507b960ab3eab0cb64566412441f36a9ca13d613d74b6b1492028267f3798d53d693e0ea9d2a20df1974a0d2e0e0,
0x144128e02cf27f0c4c9f21c6f8290dd4e54cf41fd2e3920,
0xa414b9a70bf392521d62470c41ba83f4339256a2e972ce249f34c2efd5424f21e44e26f90b3ab29cdbd5928035ab386df0,
0x1330ec1fa19c954445a5676171feaa8978ca4f45469844c2567130e8ad4568aef390d11,
0x141e99e837ecbd35062336a2d123c37d443c7efe601fffd911b60eaa02a425ede0ef47ce4331389aa828dd06222ad52395d1d64b7c5289292ccbdc261ab88c638e2522d50,
0x246d370c649a723340,
0x1ace83c3e48308b96a4ecfc755097ff93e2f0699bf87faaa1b834a4c2e904b21d1fa616744c5aef20,
0xd27bf6c19c625235e61727865e23a7820,
0x80f27fff9d9161fea9ca2375b6c6bdcd0605c91a0132c87daa9f354fdaa888292c136548709f93e2f0699bf87faaa2b9ff40a97432483f69618a9171514f0,
0x4461966ab9110,
0x80c163b83f4d51d3ce8d630,
0xd5477275519f6fffe37f3b01822c3f8b502951136f0fd52f68bc871cc9950ac32936f626309e2f417f3bde277ab4cbc2e838c5da489333a303465ba36bac16dd90af00,
0x32dcbeb9d90860af0ab40,
0x2030581846fa2e4ed97855c39955297004a93300a44999d0ba17d2aa5397e06f8443ae9fe9e72014cb1ae92b31a3a41d62e398a4fffd0,
0x40791e3781824fa2e2d551c494398db84238e18ca4c49f7b107552dc7e9dc592fd1b731a34fa25d4f005328fab33761,
0x39fd6b14ee283c2791e1202f61,
0xd54d4a0208c31e429491581cdfe1431e247c322ba0,
0x540294287553960e6a0c20ff191e14212045fb583e0226963c76020,
0xb2c95839bcc483c8f0ad175a307e86cb12639278e7004acf3c73506b24f60d2ace6d6fdeff350,
0x101a8f59e2e837e9ecd6596977e291a3e632bb61905747259c4a72a11,
0x1000f9a5fc8f32d95cf4d54f56a9ae1c013bd2c27e7f240aaa086f5273126da9f084700488872c1bd46c950a0111e3d551449a5b975b2b71d9d85d32a0ffb29086f391293f845800b85dfcfac149aa8674b0a0,
0x40607153a11ae6d591c91847ad346aa924a17341f6fcb61dc1f61fa84c5d609112d53a279424035928039006950fa4adf166185a46ab1c8480ad853ac84229285ccb98d58f3fb38f1648a56188c7e4949830,
0x2e3f286028ef6e0f938fc954ca561ec8550b9c5b51c3d79096b88bf31c46462ca0751ed38f2,
0x26d4d179c8e8310986e553738ac5944798e78c7d9ffd5545e3fdc31d1643210b1187f1521648a32c901fd84ad0b998918da91bb1,
0xbc7fb859c5088085041960,
0x5cc941258b2a10cc891d45be0,
0x406ce591184d2b2a96e7d87341817eded11ffc7e9d6aa3b6b07cb07d9d10a913e50e40509d8ef6f490ecf58595d2aaaab095559602c1d2793eae7fa5d557465a0207f0e7dab30dad40,
0x493cd9245063347e221cc5762f40ae66ac920,
0x144e7ceb081bc500e1a16df4c52add94fd5595d6a9b9ffb7227753bcd2709f834562b013903c7fb890c5081fc5041960,
0x16dc90c080cb901990487eae39190fffdc520,
0x7b69dc7f1d6aaada360f1ef418093daa634b2b3a8fab11,
0x203c987f75cac47552536ac8e23d84343b675531aaa68d765e2309a4ce59eec91a8ae764d736ba5ba00c533f2906daab0a923cdf3d55a442229c3a74e1a17de93be92b16d68fc60c8550de823c3d85615571032cbc518ca9f7040b6ca5807c1a17d23b5e83c7a984f6ace0,
0x407167d2562da31a9515434a2b547f5e85bd5df4f678eb388ecae81fb97fc0,
0x11cc59cfb869450852a5040,
0x80e13134a4e1c4629b9d512c1dd2ee8c0385fc2aaf21bc62500b57fe25051ead42b87af1d18fbf55d2aafaf1d3daefdbd5e8488f63f9421a514114a8b52ea2,
0x2030fff336a4d605bac6bad008f39e6b248328692925be55606390918a48ad33184428b0112541e3ddf4f60,
0x44432f094b643ecabc30499fb048282f15ab846,
0x2f105680d91f85ac68e05be772c460,
0x101ac20292824872949550c5d15566fc6a0d50f61ef0f4b2caad181a7f10671985d55aab1a2215589044ba60,
0x10182dd68be76fff551d8ef6a2074c489189015ff2ada152a9aaaac8a6620f12b56799e78097a6ae5c5fc0388c73f822145837e4795fca84c024c5dffb2377892949c270bd5424f2502a04aca5db734cc1fc996e5e5eae995d57bce5074d15d8740,
0x203d1238a3ef2f4d41e99e1f25db41065edb53a1d9cbef7afa550710e37acf7d5711065d166ef4422aef62f2a06f91e977eab2b55193f0b8e0241129364e66315b9d5939b7980,
0x203ddfc1d54750d2c2ed215506a977dd592d1dffa42aaa3fd79bf0,
0x7d72105d9dc43f45845870,
0x1018296dd0ee02f55aab43c1d559d0d229ed21c546a926810]

def stepBlock46 : List Nat := [
0x41b2382d6cbdcbf0ba6630314f7bce2a9340b431,
0x101e4d1755850fe0b75d3473b0d725f2ddb556551604795f4aaa742a55b611278e8aab3355a5052419ba544206fb559b2a3cb466fcca8e31035afa3daad4f2c65e2403b42242aa6ceab3beb0,
0xa373cff1064017087a0,
0x2033be8d57f6f33614aad8ecd2bee53f4205587084354b0868eb88b18bc1,
0x2061e7e08d354b995f1e439c3cc0c155b55547bc768ab438c0,
0x87472f1f84cc952494f9ee0,
0x4101f12b55b90,
0x203882dec7564a373ff03028f1e60,
0x1482b0faa06a9610d1d711630,
0x4071057341e591ec658487d9e4faae28d324f1,
0x18de40415d1604795f49cc655aab7b55c10,
0x101fb78de0a54441bc061e7e57e1fa6805d57247380ca0e9488355cd0d6398aae8d171cc6f0526f100,
0x203c9bad1755750fe2351aef62e531dba147a0942f6365a6ab5b1beababe7c0c0da99fdaf092bc47b202b4517f101cc5260,
0x37c55f8045d352c1c0,
0x20305a2c3fd47125332f45b8da99fdaf0932d984274c95e3b11ec20904ad0d511da9616a2fb333c8b7a857487310703bd0c6308aaeeb8e5874ad79b4a856520ad10b83580eab871a90b069f1646dc0,
0xa17a2ed3c29994f36c5c5c399b3532a1586bfea0ae8026cc318f1ab19f6a88279e6cf7956901d593ea9a92df69f9482b6e2e0d5491c38b89ec9d92,
0x40645c16610494abc574caaf288fc9f54950,
0x203f3fdfc1748bf6e0611beabb21fdd60b95f18449407809dc70b06e48ce9981c1a169a2c7955e1292aaf4a0c771aa161a8b88fc9f54998bc0,
0x215f2788f46f2b45f9905545e7dfaaecd52645d1e53c2ba8eeb206,
0x407c2c0a581eaa3a0b63c53c6e5123c149557c460243bb914a4ba46513a491ee158c72853078ca8812d2b55512b0d950addf5be68868f21450,
0x406a3c37e47907c5b371f8baa6025be26340e80faca276cc95fa175ef6d643caa809649cbbf2b0d73627c712e5690deaa31,
0x1a8f55f10,
0x1ace83c8301c555f90,
0x101fffaa8ea2ea9020b75d57f491bd75601678280c0f55f553c2b1e23c6593de14920c603a6ee4c0d289d0,
0x15b8eec84a2f64faace3d68850c0,
0x9406076efd353c286323c49e77288940730bd32f9ae11108c37a858f0a48ae8601dca513a39c69812d0a8d61560996ea664a0cb48a4df8e84c965284e2b4407a0,
0x1246284817af4b5ae2ff4c1110b8bd1e3e5f40e222811693637691bd432c9981f698f04b6df43c6d60,
0x2eb24aab06b42307350791e5584446173b2f9cd727234eb2fc8116d17a06304e3201,
0x25b4830b961f8a4805580,
0x80eabdb93ffe1fd160b1eeebaaec8d7b9e0dcdba16e304e67d43ab02fccdab23ccb6447e8755855063b8444d5197e40a55aa5e8b1650c684209c04495868e64703b93732dc55865611dc12a0826991967fc80857459c0,
0x29a476d2dced131367eb0,
0x7e66d49ad91c49303b977c031a5aaa6eb5823f37b8e3110784f482112ab10fda554d49021089e1d82bc05507f3d112b8cb16fd08626ca89980,
0x10182dd69341f6ff99b56470aa9d67c062c0f62ca2681221f61bc11e4ec14cab2522d2482615ed589507a3b0b78da2572a815453856a5986c7f56a2941cfb61423bdae3f280,
0x1969083847658f05f1a77f2acef9e2fbcda1a612a5bc63b2c4610bbb522c42a38445cffed2049a0c698a02ae8428506f22d7863f52d08aa7a23b013c1205bc03e36b4643fcd7f7ab31,
0xe0771e3f4ef56250,
0x101fcda30a6d497f23d587416ebab14b408447b13f6759f003db9b93b55d05369f12920f9b82b0af7ff9bb928558b4e2aac621bc55dd1db62c0a7f9fae8c69bbd6d85b34480,
0x248df686700dc9ad5945a0f339e694326a0a4a954675569f29fc51a1c20,
0x223076d32069cac8ed3d7b30,
0x248d56392844880,
0x101baeac6b561d3b00aaf9e4751c8c76f8165957415c9da75a0983d907929442f6ac7ac2bd246ab2095a24d06378c70eac12def3150d9b5383382d00,
0x101a8c76d286a9106d52a3d8d905563d29fc0,
0x20305baeac3b56453b08fe2f8155ced551daba11ac440ae48c83d8f20eab16cd61aea110df2b4af00e2acf185d582c0e3509cda37199c04f2d0240ab24bb011e2f76d93c1e528e17d1177b641dbe543b16846cc659c387f05813bf470,
0x2f78bcfdab42e8af0126d9096e0,
0x10182f2f2aca3d1eabf8f13c7008a2116c2073aef5c40481e558d599cf8d1722d878cffad0,
0x213e978fd3b8997e713c1ce1209cd07555ac44ba9e02b351f0,
0x406501565505d5964529c609e1781e6698f206db8e4525a2057431d3d0f49ea8b484f1bd5239ce527073838d87173c7fd68ce1e32eb1,
0x171827afe9e8c7929fd2920,
0x80c379b75b16aab2ea4d065944d02459645a4264bd219748d598465827d2c900ac1660fc89e0f6b59075561aea735782f7f443cad085deca80]

def stepBlock47 : List Nat := [
0x26a9610d1d711630,
0x20305205d5474468f509318b8aeb98deed612321155995472362e3ba6801a89ce8b72bfe4202acd2a547b19647a4f78839fcab4040556af0d900,
0x1d10c7241ec35dab208c01,
0x12d08fe41f7a12c16f5630,
0x2034d6d7c05a8c19c1cf1af76eb4156753268cef3d8e06f2ace2830,
0x203c8ea391aef1dc40b6099463b389415aaacf2230ce593b680769da3c46ce54e31f8515af685085bef060,
0x179a8d514377a6e4a09de519ae38500,
0x5b7b8e3bb35fe565b27d55be0,
0x20365e2309a4ce593b616aa7e174a779d7edae35c96ed107694dcab8d4626d9ae40ad27628455a05063f52e61482f68702ab4284fa5c7395b916fa93f832ff17a0,
0x4060b49a0fb7cc5f4c682bceb1651340910de169099241559d54e20212b8cb3cf62697309a038134ec6acc213e97950480561a10b307e44f07bf44bf65acaf0fb44220,
0x40739d4413be3fa6e77a118ea343c4445308de808b0c8aa0d83b05e820fa989609c70ab351f0,
0xf47cbc2ae160e7fa218e483fed186bad848448915e1b3d9070e0,
0x1d6e13e9648056156910,
0x80c16ebab0e85547f17c5e23b0d6ec592b11a276ab268571be144ab1ce49e43fdbd3f628698d460d6acdba3ab3ec668535b23b6c5ab37d5a240d8ce169a3569525056aab46f3779d5a65c609ebfb1e63914968815d0c74f42220,
0x101b164eb460d47706f213157a3867ebf772456a338884ead54c2347720695382d08fe41ea50b587e47b0,
0x27bcdf8d06e99bf40,
0x101ac36cd07f1fa7260c621cab52c8c7795d04d4f51b1dad010174959c7fc5740,
0x4da935b2390f3c411f87945e4f2ad5237956a17243b63b40,
0x101a8c774d110bd99a729cd0845129c6976a06d00,
0x2b682f9add785b1fc411c21dba615b2ed10af3df5aa8ec87ab58b9376f21a2684921a81323dc5b356b1b8a462,
0x643d175867265ca0,
0x407569da104a2c8786d01879f8de93fdba4d06ca5d3396d3232a165791f250c3e39d0de5ab56e5955ad6ad7215cafb2788f46e5dd179b1154710,
0xd5a751615cafb2788f46e5dd179b1154710,
0x20305290ee4c52843517451a8559bf0,
0x80ead3b56bd4580b7ff9f04e4ead837341e5b65946d06ad8a83083cf0159cc61c5270afc6fc8f3e929724c4c02cb19fa4dde3f65df43b2521fec1e174a40,
0x80ead3bced3e09016ab64a4d071fc2a85f32ca3102b8dfab5a8715670,
0x80e0b2bdec6712959b0,
0x11bc3b07380b923f56522c3575308d41f20695382d0ab6888c1db6d71da0521561,
0x407555978f064ae818b17fc0,
0x4064ac5b4f0032c5506380856a8fe0,
0x406a5156dd3d0a6474025051f28cd56a5088fe5048081960,
0x1c181760275a0,
0x80c4613499cb30ca57e90f3c2b2e7be1cd93cc1f9cbd4934188e0a2adc356d9b3c3f2ab72a6c76c49106dc98a9bca3241,
0x2034d94c77dcc1411054c1541e5691b8975dad1b05f90119b2d03380,
0x101d5a7405aad9b56bd499f60ace68305cf99b5345e723b6b075d8ce9a17c470e5d11e63909878956d51b8c94ec872ad0e0fe35eadd2ff35f88ab76f6f1f65aa500a1acc15d48dc7533bd98f1f394b811165a621b836020,
0x15983f484c21a1860,
0x34304e2a2e908b00,
0x101bd739e0e40ecc1cd0f855f6d5bd48fc6d06adf2bbca63b0a03778c4417078d59ca9354491ac7fd1a9544,
0x9970768882c5695ca92dc154493541a80,
0x407570112e22c075a7d1047ae98d8d1c0422f6ef0,
0x20303a116882a04ed68d86788082fcddf9b45e0,
0x101e4ea8c2ebccd0b53f5b1055c26ae0a25e0dfa65cf581d816a2b4a0bd0d458882e6137035f65ca925f91059b9e908046a70,
0x40602d9bc36cbbd36531dd4e8726bd4933ec41d6e05005f11b6b06a8c383deba0aab86a5c25d3ca06f41c15964c02d415b6cf0cb8e50970,
0x897c1e65c1d816aadf3119a6ca5ce00b2cc05830,
0x4cbe1e4d785817a0,
0x20303a5e405a5ca7eb4a46c5ce23119294f9d9b11697e2a2f7606ef8745f69058b8f1,
0x101c59f5a1327546131faeae2a075571d5ca1faab8c98e2ff86221c59681c18e52e2de060e608082561960,
0x80f5834094f0a14c18d288d12418e6c8116ffc03a7d26644ae539b264032e81010a3c180b79b5b8f2]

def stepBlock48 : List Nat := [
0x407136d4c981d15e04ccfdb546111cff5ca0efeb78f5725c0ea771db2dfeab8ce8f0fc341eb43502f22f6ef0,
0x101f5f016ab88e6f54e8727733bc41f6f0985f6988c960983bf2daa8c3d203ed008b983710fddf5d5c87b22adfab09b8c7a0e1eae5283c4be0f32e7ac0ecbc9187db6a05eab7cc5868cb40fd1bd0868b53b20097388c21559872e809fc53d47e0c79293faf9a40,
0x316891a8c0e435b65339571927f87c5faa11,
0x80f37805a82d238e949a0fb788c9a06f07daae627151d8d152d292de4fe769a95c5fe3d4d713417a0,
0x406715e5e3b2bd0b7bf74af10a553888668cb394e4958bf353e6d448aa3392,
0x80c05b37aae5bd7d268305c099d83e00de08eae829b4f907d5cd5363badcab9c86f55cc48fbf70,
0x10180b66f55cf7ffdccef02645801f839df3dfa7867edec2ab628be49c1eb12b64c17b53bc000418f36afe529261ceb267e90,
0x1018db0eca68dde3a9dd632010f319b0,
0x407eff290d0a2c203b413b783b8621d003e2fb45f3bc0,
0x80f9daad9b5741099df3de284459c1c160a46ec38c0ec429d844ac3e4830f00f6c63b2257e97c930fd5574565893553f6ae92e32ea80fab9921714e45f5f63bc0,
0x80c2616c0b12ff70bd085d99c397d12d281c0ec65dd6016ab6330834af7f707072177f26d237ae4c7b6f96f1,
0x1fbcb599738638c1727de8540,
0x3e351e8dd0baeaeaa97422c88c41cc2a58166c5f42e8112e604813d435437a85188d88cbcd7c2f38dd9bdc9296d37643fc54c794536faa11,
0x54f3b299dff4ba28112dd221718e5efb0cf840,
0x84d7a0bd347a0c2fb40403b0cb1c31c612b0b955d761524fa5c121a5f096186397490e9745a512af50,
0x203c9bc020c04fd60b75c8d4bdb4c6e36de0dc13a9046e859e25bd5d440ea4c8bd2aeb2778831dc6a890218eabb0ace03016f0f7b4271f5cb5619ac20,
0x5672431f5ca3f8b1cd196d080,
0x13a0c5a1da2a2e55da5e3b9a40e60e18a6e22125ac34e4c6c13340,
0x3038e690c58331c88402a0,
0x6741320c71b4ae92db2e8a5c133115874d280,
0x1019de20c0e8af2962052f6d4eea2013c3e1fa0ee794e89de5576d5f6808076196abb8cd725606678e438bfe71ba2f4b931abbaab12624639514383efc3d78e392a3f2fbd9f6ba2224ba48a88984a481,
0x10f697de9075d145fba43924c69c6ee13227968fcfb1e21,
0x40767e6b81d54fd7577199e510a59c33ec19b0b0422aefba3116d46fbc11e4c69c6ee132ff44f290fd68f9bfc4c43bca7da26f3222514c0,
0x6cfac354eaf029dfd79494b7d83b1978b005a5e4fbc2a299470f488b50e2fc500895bc03e56c4644947ef0,
0xd4c275779abc2d1778e22d0396b8629940,
0x80f2753418cdeaba0d5d347c82616cebebfb360e6fad07d5d97c7948ffeaf1225fee01d8cbc5802d1514b58665287a6c990e00c0583d2c88407c6360c5f3343bca725f69b80,
0x112e11f07a171c8076cae65db899f81697562b949838d3665b94960fb1109d38084187272541cb3c6a032cd649ec4acdf1dacef84fdf250ba9910b83,
0x153eadfa19c012c45e1c4432f39601882b94931211620e05a60facff1128be65d310e4a6b9c61a83f99576a2ce9615719550448df25c2f3eca284a5fbdfe2aa8d750b83,
0x101e4eaf1bffeae839bd574d99e1f21ee0b75cf7ebfb3440eb0717d699073eaf220745780641dcdd33bfc83d1d5e5407b6d9707056404c0b50c4906d7ce0f6484a99781c414d461ca9ae14526f911ea19c031b382051f1b222529614c2fa9f60,
0x103a116032b5c97deb113475f769b10011979aec121224674b0a0,
0x4072fc44326ba31655ef972230b067fb22e8f49c4eaaf3ab3c25f07a1707632e9ecd64dc522cd362bbfd20e02162268e778850064aeca3415c39ece19085d3552,
0x68613be5233504f939ec584cb64a88268addc2890e91547f3fd9c527642c18e760213c5aa0,
0x80c1629413f5d5e97a60ddc609f2fe0740e67835c43aca218e156b223624be4627ea2225d609722400e758c0908196e4b2bb79c271347fe407a6f5ca461,
0x10183771e5fc0e8746b868d15d60aad200dfcd27af0,
0x10184c4bcf705af460f6dfac6f997076b6a9166d5ea6e677900996c68015f6ab7cff21fb275555a2af5a13d489200a7aeb05987356e59624d27896cff4b0,
0xce804f8b29624a6d330e70f94f0765225f63f60,
0x1cfe14da054ba1d5ed562fa8b91d95c5a6cc8085041960,
0x16cc65c1ca988ad0da9ca045bad1ccd8e72cf846a2863391,
0x2578075525574bed010a20ddc130ee3f483c1d865a6be1f5049c6ec4c2572632ea9abdedae4bef4449a3cd724a0016ed4b722456f2c546846543311,
0x10195e01d04fd61dc7e9d13bcaaf7349d4ee3835ffbfc13dcd2af83a378fbbce831687e0a8b957690,
0x80e872a4827444b0819cef107dbc0107707daaf8adbc1bb8e4cb0397a053333c61a8a4a1a24f7a65d368e185c950241a1525d52bd9934688cb2ad410dfb664abd5a9cb3e1baca1927d5d420,
0x2dbc1bb8ca0027d3932c0f3fcbd02994f1b28851166ccabaafde3441978200,
0x8a574cf6a78dcfe14c9153fd6386391f045a34bef2d6fe6532ee1a1386b76c2c0ae9240,
0x9974c69af38dd0,
0x203fff9bd5741abcc82c04c163ddd74445000a41bd574d90edb61053fb3f5d5e86af6357c903aabe6f4df6a2194957d19ff49d4ee2f1d7f84fabeae1f86807686a8b01122a20,
0x4cb90a43414d4356ef45e0,
0x4068bd2fbd0586b5ae07b6ef9ae3740b472b2694dda99000252ad8e2245565409fc0,
0x331157d72b53967c1a8a8b97d2f6a55731f8550c7de0]

def stepBlock49 : List Nat := [
0x80d13aaebd75245780b75ebe04e3c95f8fc20f78e5bc7af1d1d5f766be1f83aabf088b6a33105ac7e0a5691f6dabf2b662824102953ef34a42a0301122370013a30e61,
0x80c263ec22cf1d8821a9d5130d0ffc65e0e947cd79246c7d2a016f1b2f53d7a448f60d0024f7eba336623728203029534a0e61,
0x407eb03a2bca1c0982e7f8190fc0023c7eceabf4a0ccf2357edd3eb5c3d74b47d180155f766be1f22483a5400,
0x20333c8c569488a4d32ead14f6661cbff5df29ea3da39bf90aafaf0,
0x15a4156362bbf269968ecc3990aa94f0,
0x80c37961208c34440b75b085db1af5ecd9d5fc7d719edc1e25dadd265c851f61b22cdf3a29ae0e4eaa8692b43481aa1ec55fd5071e46ffd7d5fe4fa7a8dcb349ecd24444ada14629aa3624cc446e5f6b0,
0x1c1e85c4bb3384cb90a02d79d41c7075160694a856c5df7584f60,
0x4cb90a02d14d41c6ef62045e1160,
0x80c05b432d60b7de9d4ca1cc12b02d431198a54aa071a5160f25bd1500c04488dc004e8c398f73883,
0x40767c0e8af3d60b75c413c04cf3ec7e0c6211a3ac02cd7ac0488b1071594bef5179f3d164d75d16ef950ddaba4694002d8e83a52a2245565409fc0,
0x21ed2fbd2b2ba2a2cba495083a0025402240,
0x80ec3ab7a9d08ee0fd4d7c9fade02678c7581111698a7f083897ce82d43149aa60ea072021500b781808911b8009d18f61702,
0x203fff93aba0d5f6737aae9a0b75cac6d946bbd8ba6c7773c27d7e7b99a66273a2dd21eaffac20c1c599ed9a0ff5d60040e80cbb3ab01a83ac0a997ac02c569416b36ead18387980,
0x407231ddcfa2c3969503a60022240,
0x40721c96548a2076d4b71076a7e360a6f4c525f9f07e8d3abdf97008917888c9a861f5851c91125c64fb22d7ef10e7f769731,
0x1c7f0b6113417a44f2e134fb51f0,
0x203059c921740a16b04adbc13b8c5cbcbd091af5867706d337aa4438c7b6face1,
0x406addd6bc42f8154130b6059c56224764b4a6c782f8d3b4575f2dec5a92d4628a93f4af19ccd05fe3d58c7f74d738602aac0ea2e18e36e5f1bcfeb0435829bdf07e2f8877cf49d864e829c0b90bd36f5ffe39b8a720,
0x1c3ea2113099052cd722417a9c6ed60962a17b232ea95f90e543b71964aee05a11eb4824c4b3696f668ade5dda0,
0x20ec2fe2c0b3bb02e84b70,
0x213ca44ee83e9bd60d6b0632735ee20,
0x84db645929a153eeb5ee83c3dab0734dd610d840ddcfe759123a3ecc583d6ba310,
0x80d066e8d9af87e3c0b074e0c449150a8074d2ab9583c8c79fc5900a953dd467556640f5d9b10759a3e7ddad8e0,
0x136e39c2bd6105078bfabee96727f2fed7dc6829538be74486c20,
0x203aba0d606737a60bac582f81547612b05bac2616cab1bf889575f683c81c4f801ed072d0a6b5cac16d110923477f00dc406f27329dc4f5d235181deaaa004531a371a2795146a8f8523209e9c5d112dacac1e8db28e463b334c998a5460cca26a8a419ac22a4d065943792659682984afdb13f9380afd445f9af4d72240,
0x80d8b0169341aacb286f24cc326596826386590cc257eda4509f96f29f27015fa88bf4ae6bd35deba9c1124b90010f2347f5f21550,
0x406401445584905cd77af87d319c1a57b876401e47ba18f2661638540659096f22429f19c008c996ffaf90aaac01,
0x1018db28e46bbc760b17c5e262c8c1a84e205aa30d9d916e1c728df55e8c878356693d8520cd6135e7585132eac44282ff520a6a6e6a4ff74907b414a984b4070a951f43a8c453def933363b97be70,
0x16221f69b9a9b120f6c20,
0x99707617f58596e23ff4dec21109ae0215d6b883401cf633c80903460b9f2b32610b66151931,
0x621ac2131ae2073f210483ed1,
0x2130dea220526d8b579ff30a6eac2ecafc3e584f5e6b89d3876568da2b7220fa4ed84bfc5eab0c3e3f9fceb3dd224747995cecc581c3b63a425bbb4d1d81ea004c149224674b0a0,
0x203ac3286f36d2677883268e901f640a6f86e24426a57e9e8560763402def5d899c3af7e420900,
0x335debf9f939ab8795edc890549d7f8bd38109a2fc852bbcf6265ee1209cdc84dbad68e06dd00219c2245165fe0,
0x176e16a31aa5f9f09e5228804f90f586d07617f160bec7fe0425ca39be950f20a7c5b0c62912d484fda51a5bd393b04dc20f3dad61ee1,
0x265c1d85f9382fb7f21ff4eaacb9455a2951308a7bd54d227a7af2ba1e44500,
0x4061376e499de20c166801f3e2dd21cb289a06f2b0e2dbc13b8ebfe5f561d4e19ebc5956578b938748235e80e6aff2fc84e512b94c3cf5160,
0x4060b10c6dee3b5868b4b830b950957f85452880e6c9ef5110e507389e2634eb2a073718efc0f748906bd32b9d99713872def764251db27d59f068850c0,
0x80c265000bf3f35ce19eb9ef95f444dddc3e1fac3ed2d3be3f510ca4a6f586d0,
0x6979489de2c29bc084b94575b37d2a0e73c829e9cc681078d2c4aae3c00,
0x4060b04f0b71f9f9728aeb5aa57fa54798e781a294f9748ac61ca40cb6039b839e70e1dcf3f92acc2deb97aa19c4c20,
0x10185d79f09fb7d6f07a517c62c5e221e93c1637c1194ef2abac2ad61a6b0f2ddeb10265c1d85f9ffac42b8eb1135fc6f070a6e6a8c4a7b53625284440,
0x10182db782771c6f0baf3f4fc0c3bf9bb9c804c2dabfd475171cc2de03ae2e7decc4b3661d32691aa3869bd428c46c465eafaa70cf5e578b9387520b4a4f880e6c9ef59a3b35d28ed5bdeb871711af3f069f35248c18eda88d24e207a0,
0x5b914f7a914fc0d0,
0x522a9791d28550ae880d2e0,
0x407edc2616c0605000a54fe378a55624643d4727761003a9ff1951bf4d9bef1a04b3660f671e69163ab12a8975e1a70ef5ccb9b11dfc5c3d315b9f72b76588ac4c9e003351f31056646e14c0,
0x406130b60308df4fc167788312ca1aa8e1dc1fadecab52cff6a821c8f64b56ba62a5d51692a0a09d171c3ba23d7ef2076c5a5f60,
0x80fbf8d8b488d9386ba3c1e34582c017f4ab10fc9ee4b2884090]

def stepBlock50 : List Nat := [
0x10841605f6eb874d76c76ed36b1,
0x2130b6ac46a4f8df4fc5aa8bd473782c336e32b3c5db341df6679543558a1ac4e81953779831138026b14a65cb09eb89d3878da2d62a5b93a3b7c49733ce9e428d3e94fde4258ac1a0ae0,
0x10182ead3aebac2481824f8df4fc2758adac46a17a2e36ca31ddb13782c34ffe2e882004f101f8d9a53451ba86855a3d916929fae1deb99721436229a75688303ff16f28f0,
0x80d1229f94c76cac98828b46b7076b1b11977aee1c792ee947e077960,
0x80c261b4061dfc93e37d3f33ba91f90f45ead72c203996c4b0c788a455d98d169109627624a45c1786ab16adbab52cb71f692e438a7bd18e70ef5ccb83b2f22fb39c44181d00b7947ae91,
0x107617f1607fe47a33394a843453d2486a22e0a7baae0,
0x101d62c6ae83edf3788786d24ff3e0a402d136da4ee67788399f48402562e75bb160de4952aeb17af5dc38f255cd46a086a3fa2e48cb212de53d2bcd229c7af0,
0x203ac58d6306b09293e37fb7cde21e02ca35de3b23eca5d0985b24ee6778838b16de5562e58b06f146156fdcd506a0791c3bd707617f11055f63ff15f56ca0b9526d53bba02ab14495f4b96f5721700,
0x72b8bf55027e6c16a9c9088510,
0x101d2f09b160be5a82ed6f7baebea805aaac6fad424cc0358c99ae718e0df190bd45ccd5953ce1be5d4b7adef69e1daa28aa0b4bf472b90b81ef1,
0x1696328648f2f8859a4bdc4fcb7d0056c6233a951,
0x406133df35e89a276a584e3c5f0bb91f1be70158d1fea3d86ee788bd4778734182e3ca459564b86f047350e490b1561c2df2c5db5c34400,
0x406e5c1bcc8a2816ee97e1ab916f1700,
0x40636ca391aef4d8ee898bba8c7c7200b7ee3cdb3dbd6336b1aa42995c5f94d44a34b393f6cdcdaa6215636782187383047130,
0x80d3a08f8272ee26a75df1f060337043695c940821f66f83629e445b63274f29aa8d81642ffeee558eecc851e043349b8a720,
0x203cae2fcf5b5b9773b017c1be47c9f9678c20cc66710ab1c3229159b4c131740778178ca1bbbdf77191454b16c880791c31d8e96f5721700,
0x406d3118ef2f777e7979d00,
0x2e04680af15ca847e8b9a112b059892b83c5553a558e0550,
0x18262b6a55a03c830b8ce23f5165fe0,
0x25bcbb9d86b7cd2982ef044a132ae6973a0de5102a14e0cd31f1ac7896414c2f75166265feac76a3f966ed9b59a2ea1,
0x9772a0e99fac7aca170c2d23381533566c61940e98e3b7987822f63e7d8641f10e2c6dbeda95af80,
0x3c5c2758dd2efadc5f28985a93a08f8171bf154e3c13aa1250ab1cb8b3d838c02a9ae5850487002f0fcf56efc18e691696328ac74aed9fa1b563e60bcadafd2aaeb92008360d8a5bd0e10fb8719dd38781101af02de616c209c7c9cb6882a2ed857c0876df0,
0x80fa90982db94c5ef3578a8b08716fb0ce1ea20f07773508b370,
0x36dcdb2f7ed30871ca586777d440,
0x406cfe77132ee761ade63a1c48265c686cdd15c11e89722966ae1b402d64aba05585d8c7a8fd7fab2028e8e485bf868e03c0f5e53508b37ac8280748b2630f323fbbb7c84e50fbb699099aab572,
0x3fdc2735d4f22b021f517fd62d48a73345b28364441206ee571ae8ba3,
0xa3805a70e6b90c8fa4113327d258a2bdfc0a8692b21a1ac3658781d8435bdd2496a17f8bd3211,
0xcbaa597c2fbcb51400ed4beede1ee6f30c57e0b34b360,
0x6802ee1da865387a471330c5b36b340,
0x90e6bd37982eb160be6b76dd6444b7fae4532cab982fcaf22546883877878fa2c0f30d64925725fe2e02f5d1c2695055915e3202a53abe6ac8cbbf5a86cc7de8200,
0x66bd6475b6129cfc77a452322999154bdd16f62d4b8323819a3772668361200,
0x80c267bcb0a6bcc1745f35bb6edf8df13abd4ac84d6da733ac909cc0ba192492ff17a5a8ef838c820615eb662f03bf0,
0x2036982602f0ef04a53799c3c43600ec550e1b9b84b7efb0b86975720,
0x203ac7e84eb1bb44c400e3c5f0ec1d7d2f1bedbb7fede63df4797ac92e5717e7ac4fcb3c8a46633318415e0ac94bd8762723e173b722b5499c6428c0d169b99a41b79e26de4d4c2df31776eee4c1d9900b573cfe219c7aa4c20,
0x20309f4d657e9c71a550360799cc2eb2615377aa850528444805ab77260466eeec851776334e048361200,
0x203983ee570762ee2f9add9390c260b16e7dc1be3bac98b8d3bf6f2929b94801a4582eb386e7870215f439cb7e6f80ecec3404c22c4c2a8c816c0,
0x4060ed593517cd6ed3098b71de1cc6fafb74872a2192f84580a7e9c810e9acdee33a014e3420,
0x3ab2aebb83605500,
0x101aca6be0417021e44fd3bb1a07772c40,
0x4061b91841643696fc42682936655cacc70853af855f92b282db5152dc95201c5a5c132c3ceec681ddd89b8fb9f2e10b62ea1,
0x4139b687d8c8fd48f7d0,
0x4060b0aa0dc3b017c71e42995ccb8bf56209fb70a21bef78505a27f89059e30833199c429148ace47ae8564e40f25fd64f5a08709786a8c53f9d15d1def93096e3b8555945e1cf622025456526b2823d0fc8bf91f5c0,
0x79f8410f45e403a38323f7ba0,
0x101f1f481eaf710638fcb1341f2dff3f873a0881a89fa9ddd9b9de1,
0x2e2c20d3ed07c243e7f779d0d440,
0x80c370ec17881b828a75ba3d6544139b687c2f1284d0070005585df9ea8f8547e433d7027e1cd65547098e0b7c67e1ae22207ea337acacee25ec6a22cfbbfbd04814b4fb17d3571,
0xcbf5e2982e95a0174852a2d0875657756884d2ae7296d0710671b1a009e1b0030e47387604870cb7af245898581cfba3afbb58242ce9614449fcd3ecdf5516c516c2a0,
0x4b7fad46883873bbf0906cc8207de5a817ac2644f2d1f9f60]

def stepBlock51 : List Nat := [
0x2034efdb2ef305d5e2d6e4300e786a6f4b8c308a7acb287d05a70d2bad8440d001b1ea51b80a9c99bd6097bb8481571,
0x531a0c62365424bc5adc7387622624e538737b9da62dee2d4f0451581a2e1539e28b0ce1711,
0x1c2f66c8cd668dde51dab7bd0,
0x10182cec260bbadc87fc159690a2beedbdc70b10e172a12e9acbe2ecb0cbeee9c02acdecbd16f4cb1f98f88a7acb686b2a01cc4fe0c70fa5567aeacb8a3f7ba5fe706516805ab772df5905496e1b374038e8f2591,
0x198f8b2f6635214a1733fd8b245581efdb4c3151fd9a59b3271,
0x185ccb697f65b62c0f65c1330c5b36b340,
0x101d65342735cf79611c338f17c982eaf16b705a9d97dbb07146fa0f4be7eaacb0d65d45b9267787302e4d11655e548a62a192f835a0a749268ee9c59aff002e9a17a2247189a2d40a72fc85767268068495d200b7fad5ee2c4c9887859bce9ab2f3c65597d1128526cc8d48200,
0x80cef0e60b8a8ec59564b97c10c9a38008892152c29e224e83040a193d53e130c50,
0x30a8fbd44498206cc0,
0xd6627929c69da865387a543330c5b36b340,
0x80e098171046a9f1da38008892148e995c32b2019aa8cf598df596f47ecd715e44fdb3ef17142a1af7254ec3b50e61,
0x151acd21c264819e0,
0x10184e6bbd7982e8be2f102c1baf67c78f028df026acc2be7acc89ec3ceb32a5bc6d23385a1141932c8058a1a74c054448004d1cc912939bd862d4cb619a38349b3771200,
0x10184eb25a5dc5f289a5637c17c30e3eb303edc6da46bbd363bb9e6699396f8e91c6d95999214cae2fca689f967c4238264819e1c26828263600ec550e1baa84b7fe50b86975720,
0x407f1e214b46d3186a81305b120cb01d4b8c6439b83d981a38b7ddf33660a4f63b855002671a35c0,
0x8e47143240a719e4ce0,
0x6edba7284240c6c19363340,
0xb781b20fc7372645364140,
0x84c2dbfbfaeb34a0d4c481e0e35297196eaaa8566a6b35a2acf1e2f9b728b35730d256d1539594f89dc1,
0x2039b3e2e0,
0x80c264325a0dc088c5f59b131bed5fb4114e566856f2a92,
0x80c260b1b651aef4d8eee792d06e62414d44414cd3291df1cb7b65064e93e7559b94e5a9cc0103d39517c10ca2a5ba3ccd853c9885d542f1cee19d5204c6b9e589ec6b2dbbf23fd68e9ef21bd90e6ca114e3ff0ae28f0,
0x3ab032bb860a5500,
0x80e2163e3d88b5f02616c104be1d973a9b11894fd3f20f50ab2ca23770227b3bb2d07772c40,
0x101e8fb3f699c5188413e1d5fc1e29d6759c50f26d80f4149422100b0d527cc47aedc938264e2c252ceec5f5ddeb38240bbb5e2,
0x6d323122c6c13349365152d205c936906269b41f1067cc5c2210fdef1cd41bc1c1921ddabab02,
0x80db603c9681a9fba5086f81556734850022c19ef0aeec4c87169414b920b00,
0x5813b27515fd2c43e54ac2b3dd1d3d8d91e38bc1,
0x40607963c9fe8e4bf09f0ce0ab38205ed759c9bee0d55b0e35250aa159d1082cf0f1e6253f5a6c5fc5583111ba48ab3aab84fc8b29c088409776f720088c34dcc5ca3c78cac9b22c474725e1e8a800,
0x101a40f51e4a30c90594a5cb6a0513e674d1eaa8f5d4834f0574438d07817f46209ce3f13f144d6a2b165c0a328d3ef65e96cc6601996cc9965faba8ba9461a663b33961eeec97d7768f7af020903fc1,
0x3708130b60506e0442ca77b86973aad7e4d89c60dc9c2b3ba2ac31c81d204f1dea347aa91,
0x213d1f31a93362f478e77197d038028888d72516b488971ae9aa80ab3761,
0x4061303c0590c1bb8eb3ca4ddea106176a40a3742aa031c75c2ac145d309ca44497a11165f0,
0x696e65ca50dc914ab76d2e48a0aec920,
0x4061325a0dc2182df14a0b45befbd6c5678579118ab3d3dbca429026ef0d160770971a70dce8fb4c33614eeec5e8f1cee3bbb350053ad1ae30127b5dfacf6bffd2ca3ca3f21cdace0900,
0x101ab16570760ce17e4280b32f599da269584e4d09f8e810006e12d6247b72dfebacdebde16b3b22dd59f13bc39afb74807a72a2f821945868f72a33614fd3901c5e923cee03bb873a034214e06ee3cbfd34d54e6468a929c31abf0,
0x80d066e95ba402a97c51dd1314a664875aa559d39442cff0,
0x40767c0e89b87a72429074db0e6571b4cfb2e2acfc9af2632a04fe07d0a75b265e896d2814b604e6176060a20,
0x10a294428ab0c24d72d937794768a75bdeaab3051,
0x84e0e640e16d74e18853b153bf4c7c45fa3d8b3cd585c492af50,
0x255831d5a010,
0xb2f47513bf053d833d42ab1324811af4a276760adb3f2,
0x40767e870164dc3d01aaebbb61a44b4008bb4736f4c830d5bcbade456de3292654242e45e8e05552880aacfedf737046c1602d886b40b5a094f8c2f5a0deea96cb0c70634f4bf3d51f0ba37169f611e14c0,
0x5c784109354946d162152c446257905813fdc1a5b197a331f1d4414f60caac4d5d1d7ddb31156a72b03d71218292bdc56748daeb3f1,
0x20363621e46646eb06c2e299a3eea11e0,
0x413807b6c5e0848e024a1357df9ea8f856eee2c20d3ed07d311942b4321448f5509c901a96d5610a717e0,
0xcb643138340e3770a221e0,
0x203ac5884eb33b59f59590012d1ef9ae58470c25c373dbfad2f8af2cf81d3f503507a74438d1cd450651f65c95a11032ad0ad6875469b1f899bcb1256887752f6158320557492a19942ba2874312d289ff31150]

def stepBlock52 : List Nat := [
0x37490e9745a512ee50,
0x24006251b67ebba84412436a080ba11c64544a86560e35a2952abd80fc862b0c81cf848262def2c60,
0x101ca544800af08fc59f47e0e00c6ddda5887ab45a235eeb3ecc28e40c314b5b60723af25bd40f90,
0x203b3e36ca34d8ec9bc4ed589266f3ba95a31a5f7d5102dcc270696c0,
0x65b2189c1a071bbcc721e0,
0x40723943807567da7337dae60d150c568e775132b3df923892c002aba487470f4cc95d1694385b6622b3fdab9562,
0x9415614ee745f8539ed1,
0x20346618421ec2e31d60ddd46a5a311e0,
0x158f67c9686f93720075ebb54bfd727c652b47b1b89b3f71a0972f37421b50955f805ab7736cb6fb4d7bd45202ab48b31efcab48326c50,
0x3038e6865e18b0731f12385ce8e12ecb4f35617124bb95b5afc2,
0x3a897b0cbc9b06b1614e439555a10bfe58eaaa9d9ae966ea7a1,
0x203b10b3e23f1b781c033fa340eee7598984c54379672a152035a4d066ad28ce8586504063528707c728b19b52a020daf8ec8dbeff0d5140,
0x32f967dbc0172a7431b89b3f23ebb0ef053d2004126e8e5cf34436b10f1b7738c1787ff5a5502aba47366294c425d138325199c09b2c757340,
0x387d32b35a2991c4ae81,
0x2030985b56894f78972c29af44d599d25ac581d10c802cfd68d727b87317b2c0c35073197f57f1751ad2491f4e8380a8401e09d4c8ddce308485e1a5aafd6965a73311ae64fa857ba457289f752b4bbdf90c53a10391c812de0fc06031679c0,
0x178e5bcb38de00c01dd13d5558b40ac77fb4d875daf414345e427c8e51541,
0x10184c2d83e1a62304ce182f7da2e614e6efad3284e10855fe98a934b2f7661380264c686246c353990,
0xf610df4dc7ee0,
0x12dc0cc09b25569ca0a4b370536dc1df22a7f4e7dab3890,
0x1060bc07a212009be55507d69c42f08e3a7e120d85755c941495b48b18fe20f91e2f21,
0x10d2bdfc1c58de74da8d6f38d7c6df0,
0x20309c09d6896b4c202d053d7fe3c65e2c01cabeebe271bcae42865c7431784c11f24431d69e7a689eb4eb5b1c08eb0eec01118692ff5a6d9d42d1e41256e48b19b4a0f9fc11e3371,
0x3a6cac2183ec3c58d38104c59040,
0x40613acced6896b4c202c4b49d12fc8fe2f2b9eb1970f41d02d8a0e03ca803e2a1249c275d8bce7a0f31abfad34aee27e3ad3e83360f2bcad4086258b3695555c92274fe0,
0x20311f8e280213ad12c6dff84c3d1569d4fe3811b49ddae4bbba8a946c28f192aa9b905252c80,
0x80eb50a13acced6896b4c202c4b45bf47da639519b0e432ae78b91fcae7ac43abef1cee16629ca831790801118fa689d5fd6a2576d304c1de05e32829c4dc0,
0x80da60983bc0bc1285381f4e65fdd249f78360a60255075abb80,
0x80f47d9fb4c72a94e66ccab96d84cee0401e3b2f845398a04256a44ae2271b91ef61d719225700d72075d944b26de4d4c2df317763eeeee84c729b48d3598b5e3,
0x101c2709c9592255f9ddd95f904c0c35b72b82ff7bc6bab6136f2eb06a618c34bbb0041db1,
0xb8dec3b138d84c2da853112b53383e63d0e4820023d426586b61bec37bf6fdb731eecc0,
0xdb11b20d173726a5362b80,
0x4141b8003ad7e68618d8373066972906dd31200,
0x80c275a25ad4680b5698697d6674801d7dbf21e5717e7acac465db727c96bdbdf462f27e0b45bfd798463c4857f5a9526ee11f01770fb5a84aa81d756a75a73304c5cc05e9170d6a87fbbc7ad5287d76148ae6e62e53a7324240c6c18363340,
0xaed0615f552f19455096eae615db3524548189055826d25a3cb81e3acd1ef1,
0xd9f1c8e28fb864814e4209b9d33280,
0x406de4d5ee85c6d9e639430955c527d4d2c83daf23d3ffeb94c1e578395dbc8bce5f1cd97e01f1,
0x10184c2dab44b5aa9a26ad30d66746d94600414d8ee3c0864016fd9a32b99721425a29ac5e0b5ede260bebdde63ad56abf23e5395095ab1ad369d73125b46615cc56ad446669989c6fceb83834ab61d61ea0262412afa2709c0602de0,
0x101a6c77f1e253abb4e5c17940,
0x40613ad12d6ae6b33b44d6fd7a8ef0567305c25a33a0f4e544321196fd1f67c720cd853b0e3c712e77195c1d8c522a5abed1f91ad5eb9b840bd5b97c49248509cca7bf2f14e3a00ae28f0,
0x1484cf7b48266b186019c7af8530950,
0x101dcce605f2dab58b56e5f12492168248ccc0,
0x406e65cbc538e80afd47b5a1,
0x40751f2797707d22c0422f07d3fbc7de5cdb23fc2e0cbb1ad66a4960d2930ba3f8ab2c3d392697df60,
0x80df48172e62b39817ede4b1df0086741e925dca978486514fd6b4ea42aad1ff314fc32df5ad1ad64bc70,
0x5080bfdca7315035a100afaad6d0b9a6a096e1bf60859d58a40,
0x529180b0bbad23fef6fb61807720,
0x192ee9472da1eb74ec16a2b5ba6891c1c36f524ab59328152489426dadf09261a33a3011f050923590360,
0x10000944da57e29cca197c21f5d37dead6cd6b87a3a80030aa09a7bb52dc75f2aab351f1237191a8dd32a730361747ff6c8e9824e495e50cddb9a0]

def stepBlock53 : List Nat := [
0x5175ae557ed16502a1beca4a749317fe3e24933235154eef60c218092eebe14a056612a944ce3d5a850cef80,
0x40751f27a2c17722eca92d17a2bb10f6051f43be8dff698b87f729c6141a48756c3d3e9d5f6e65237947ebcbd492c2feb5830c24a45a80,
0x1018a7698ef57e3bc1281f55aedad74bc70,
0x15443c6726004fcf59010,
0x80e371393f3b40ea14244f3c510692474febdd90902dc49b746b2b5ea37ea3a04e569b1bb7ca7bb9f71ca2136d216b1,
0x80ecfb953635a60e468fc9c2352ff6614ff3b7e8b93edb46aad6adaf1798eb5e33b89b8e1723c22b97ab801a18daa2fc05506d5af9f3c78ec745a8f85d6991f9a8c5be528e9034dc6fddc983b32017ae788fbd19c5fe5160,
0x406d8da3e630383f1f9e3b1ef58e8b31a9f9fa72be11e5dcc895c2e6514bc3e914a547e2e0a2a587a3fc61439188bc1,
0x80eb5fb67dca9b187221198712e006176b314e9d14c1f34587c58834c77f6fcf41dead8098c8415ff4cca1373d386414e24c23f1f48f80742ee91a881720f3ac8dc0,
0x8644b017d3c12548d93411fcc6c5b503832fe0e92cad6d7aaa7f4aaea358b389be4d3089c4a4f1931,
0x1018d678f2a21e314c0ce16479036a35268ba2,
0x13b07ff57fe683eb61213047925093f8ad36b7944f6263b3060dba6ad8683a2dab51ffdb31477048f32099b2cf50862c80d45eeab150d8d08998ca80,
0x3c18591c11052548ea2a532e0,
0x53703228f11f99703a2471ac8520,
0x92242322c3e2a10b7a2759bff38c655cc6a0a7ad88d47ad8cb3924a9b833821239971d627f0171e603a1141a01,
0x203c9cc60747c0f0e45a65bf84645acdb18b794511d7ce6352cab9ad6ad6c16d6230e6c5e6e6589c6e77ab6d80f3195072e0452bff19c656c771f9e3b1ef58fb20a9e9ea3b2254cd24119c931c55ad8ab7d77748f8dccb8eb10272a27d9b8a8a0d432c0,
0xbaf0e6a591fa5c676513ecb15453c214cb04d9a1a8266d0860924b1f65c7226688099a729b80,
0x10191f5da8a95a6f7dd1de3280,
0x406e559398c0c0f0e45a642356c86df9452cd1713f67c30b4ad6a91d2f30c971807668f220314559400aab64a3655b290d6a5e37cdb2b60941de699b971f0f040524f3511bb27350,
0x55184086e99c1beb3f017bf6fdb731eecc0,
0x101dcf06f138dcc78ed4ea500247aa64118588c190daf5106c69e9f3cd1d6cc447bc76dc8c5cae948c2459047a077a1a44c656f8cc02f7b311f7a045db0ebe271c0,
0xbc71be6c8db922b95b2230eae9981842a82c4676a9d80,
0x4078fdf70c7456581f241e26f85c6becf73ab66ad3998ef5cc1a226a1642b8ad9cd472ee3301f45025362300,
0x91fc5a2ea388f46e5dd654660205f7c7d153a4592b6a13782b8536230502c2ec0cf99d3a141206324c1b19a16b1,
0x20a11b1e1cbfad8864573d5ee61e12e5024ba7411107e14f22f1e9e3142fcc711f6491862a1d492b6d941561,
0x7a6c51ca437d8e2322b9eaef081240fdd3c62bd924618a87524adb650558030c23,
0x19c269f7297309931915cc8d4646e323ca9d665ee1300ca4c0d30d5c46c3c71293469831,
0x80df7c31e1da7331de3e483c4dd733663055b41ada2cc656d34db3a6c51ca437e4573411191788a793528bf1e066b692d6d10,
0x80e1d0269e1f846144e8d6c8b69909a55126e518a1ac44443c528eece846f40,
0x11bed3cf19b5ab6aadf8eb029fe62fca88b7035926dd0,
0x101f3c10042352f21fb793ee1011c4dd16dbd9da80616bd56cf569c35b518dc4dc75c1cbd42848881c0557e5765253dfae2c85716dcdb1867a13035d7bf6921d529915004adacd4711e54cb4d5b312283518b976371ac008b0cd440,
0x144fd30606961e65ee228a740749d002e0,
0x6a388f2ee0f8459530816c40fa5ffddea74055df95b61aaa680b16c2f4e83756783af5a8856e0,
0x80cd3b38fcf1c6f90778e6f0915cc0f63a6d0c3bf57aaa56a32febc258b472077f83f34662d40e90,
0x25395a6d060915c8f7b7ababa3c22ce04955f07e152e9ee011fd1c8156a2da2a80,
0x2e00b042a4f092ec509284259a977e8f32dc2b01,
0x33a1f4805d5b714c98c8ae646e366523ce253012efd0,
0x101d6cb6119179bc4000304dc239378b603fbc0017d98e9507adae98e1f1f412e176afc3e3341a7331deb995b65adb4a0f210e9a276965eeadb6c6e7473ce54118b2ac07e47206b6ebdf899612c068bca7455801325275923510,
0x406d1796932b9b349770f80a16001508e2119ea56d18d6884b0f342759542bcf55fcae0c1a0f6812d6c86092ada812c66d7adef83e55756d65d0be443c55eac4e2664c3dbc93d0e8fc9968aeace26595aa9fd0,
0xf6148f0b40df546ca6e4c07bf2366326cb2362a03530729011ac83e977ab881,
0xb010a960eaff2704e26e16d0a70,
0x1846030e168252cb0f432117fe883058de383effc8f08eab70aabd50ef1311adc0a687a7f9b8004f89189fc16d04c04e55f0,
0x5f31d61680fe3089bcb29a447907cb19b51a020daf8ec8dbeff356d60,
0x213eb71a13157de38272865b512310,
0xfcd35ab722e00c042a479889b5abf2ec55f42b904864214bbf61696e0538bf2d41,
0x58ef334cdb5830,
0x1c1cfca67eab2efd0,
0x80e11a3fa0c910f403699eac42b182a41d4592d74e5e9a83dfe883fc7053d44effeb6fb1d15b896289284f060dfadca9ec56762decc2b60c1acb51b6898ec9583532453f042af36b732de510ef57eb61a7941312ef55b56ad035f64165456e77421290c42591a1a9adcab15967a9931,
0x21b55ba11aef1e07bc755548258b37d04f0]

def stepBlock54 : List Nat := [
0xb1d1607e17aaa904640b169c055fcfbf0,
0x80e567a1abc231ba8dd0e0fa9e24b18a65ada8d8266c1496be25143e790685d841ac6f34d866df6701a4ac1c7b384,
0xea2461a630f2c6493b2334add6f044e824702e32e0744fe2283cc0,
0x10188eb81fb943f3c183df63847414f69780aa971bd99998513d6ec40231b9a8e502728780c03593f050740,
0x40708d5b2dadbce6f22c3f96c13708e0f47084de1187356b54a83678bd729f71367f2991b6d80ff198fbe9ffabfadd2d472be11e8b1655b1f782b75248889eb76b2c25824a91b16360e0fa7f0dd1970622470,
0x10188e3d2271b49eadd48d612203a2272280601e60,
0x203a8e57c23c05a559ad157bbd17a1540c2047454e8a757d405447ef603e0a9ab77afa16795b61680c2f510c80add67d9b72f497e1ef1,
0x101c0faba1aef1d07bc753d59e64c472063702e93dccff9557d5740,
0x24014bc841f43a689da597ba39035b6d0fc79c3160,
0x2035587a7e919795891cbae61ceb78a4b55bc94b8bb2beab94a74b980,
0x80c46e84f089ad1ba03cd2c74e7b52a5d8ab350843cd2efd5b80,
0x6b3f3b2afc6da254029a55a6d91eb329284cc041254b1af7b6b21e2fe0d61604bbf6f61c4be90ef1932,
0x4075bb9a264de06a08e70884651c8d77b174d8ec9b90007a16c6ce209729161ff2bbb39890a81961e00e63a541cc6afeb7835bcd11f8dd0827c6e26880d67a8f24a0fadeaa6b52c755e2357e70281e32085b503d58835bd19aa5580,
0x20311a4770448f8dc4f8302619e8320fe107a3f4d26d607443c1ac0,
0x90807c74d0799446e7a76924980,
0x203a2684621a2f1798d5fd6f852e2ecad40309769a78ca46e7c63495172cd29d3e575f2aa054b7455b8eaefe555a3a035ad9e000,
0x101b504cd3684516970,
0x80eebad43f6ab7d237cba9261e595fa8f0,
0x101d13423036324448b5e3d5f01cb7e8b14f5bdda0ec38cf15be5892edcc567341e5b19d65956b17cb2b7da47c3b9fb8f606fb931,
0x368d4e9d0,
0x2032105b4cb6d2e1778611bc1b62a71984053581940b0baa71,
0x80cd7d1342356de6cfb6368f72a81e1c832f2f287c7b7e8bb2a0026aef29e8d0ef439b58721d5aac016cd8b96e51e326d825029ccf929e24e99adfad6fc72b0e78bd1638663913096f57e2e05389b859065104fde9d6fe58e8b85d1fc4b161ea9e34bc5130c1,
0x203addcd1356f66118009aa35dec5d36531dfc781e1c86c672ad1e8b36c1288916fcc53d3444c7551435bf15478bfa5472beaeae50d0a9566cd8d6ff49d322375f1e91b8991f49ead8a8d606403a23f0,
0x36b7d86b1c83be455f94e29d487340a9a386caef87619855470dc36385cb783f352085c1c81aac192b213,
0x101c55961eac3e97fca0,
0x20333f08d6543900b8912b24448b4ca067853a677f7ae029cef0be2386ea992de2e15c0947f85eaa2efb47487364a12538ffcafd47b541,
0x3d36281206324c9b19a16a1,
0x80d46c5d363bf8e7441b80d8667995649eae06a6f03504731207a0786ce52b27354e330ae08b036176405021f82302645364140,
0x3e1dd49242003df31cd2a16020c168532e83ee5b91ba0c40,
0x8354ad6d421e48295c193126db030b078fc2f35c50,
0x80db73f5af42c04d437482960c1887f719226145c258825e0,
0xb8f2006ae0d49bc1e92b0f0bee20466110cce15c1d92863a2c0fb9ec2ec8658cb8b2028149b07737aae10a8a96aa8ff2c59c18237507cd4041bf7ae13101,
0x80ea3a3711e3df861160bb8164dc1a9c202399f040a59c2f60502fd101e0fbd9b382d3a5538cc1ea0a999480a931ab84bdb7183790218e1566e622834c09643cb0c351cea26370080,
0x4061b8b599e9b733e63ee6498a3a0548fd318d302595010f38f9a8e7bbe370,
0x1e9ce9a78c940aa3f7c234c8200967de8540,
0x80ed3263021b95c2d21d70c43c0cc153981994b0b81523f1b20d63981be406a7e5fef36947ab041843f3f4a0b8fb1f67bb99a637936409c8902461,
0x10182c0f1c60ddca8b9ab86b23ee6739b633b4a5074e04b74d1a63c623f0,
0x101dcce7dbe01069b9510c87f9bf8538a71a11d00778ca5442d1f2510151751,
0x29dfb6978bd806c8e8dfce1b151aa3e80edf4afa1cee0c5998cec2c44068c87fc68b60ba1,
0x80cb7b6c86d0858c24d71067ea5f8c11982810d91bd443443675f17f5a1b0fc9330b285888139eef8dd7538f2,
0x101d7115b6d085b4c98c0f0d2b81a07644463d76c6c8dea7ea21821248ac3afc6570a9fbd738fbf2777594c6e81390,
0x10186331d1486391699318181e543e9276286e1759b1f648f88e80a91f99a571264da2a9454b07561ccb9100ff035a9f8e282e091e1fbf398c6e5be66145bbbb133fe378fb9f0b62e13541,
0x80fc387c2e77ee21084601e54d994dccf988f5d45d9511403a0171d61c505c1238dca5bbb97d0485671f21,
0x203ea8e9a3d95443a6251865b5de031476f4698f33200dbc676d9d2cc6f47fbbd670481871,
0x20334cc2ebd8a216815509483b6f72e0eb3dafff4b393a8fc8736b382405c3ee2,
0x1018a721b2f86d303712f0919f79bf8edb2e1b1854c6fddeb8b28feb892f194b0,
0x80c47db4bc1fe0106fe0f080eae2eb9b01530f25176f3ff48a0,
0x4dea5f8c11982a72813036170]

def stepBlock55 : List Nat := [
0x40613a8e8df27a2cbb8af847d13570043fd953b645e6c46851b56c720005cac7b3b7194f3edeb82a1b95a95c291c8b4cae1caceb87a474434b4ae2691f2da843cab8a35c556d9410420a557197b6068f0dc3ae3096f0,
0xc6454602f51f724bba76c97c28b24cc256b199c7ac9dbe9553,
0x237c5a152bdfbffede48a0,
0x12943ca13c2485de1cf4b2c4d2c0,
0x3936c6d1f03df34efdb4bc21bc7fce47c51d5c6d28475ac6c6020ef5c751bf5c7162814a0,
0x24ff0ba7235292aa2ef93e486174b9797a15d2dcd86d126fd01fe8a4cb40,
0x46f97fe6aaae46de3d33b06850064bda9674b0aae3ea3fd50fb69ca9d859e96e1260,
0x28fdf8073bed978ba77999d81cf2dc12024cfe6d59e4f60,
0xfa864db1b47d9f29497ef1eaf897e36084f99bd664572170bb033de78f5e9489e2213449873aef2cf0481e575127b39f0025671e30b63feb52d9572,
0x203c9e8f1c8b3e230fc6dc9f2df57d6625c39ab8f2108625e612fe364a6f4fff8d860ab912d3c6f97fe6aae4091e11b78f02ae32c1a14019251571f4eb2c2a64c2ce8c12160a4af2f5800b30950,
0x1ddf350b47bf8e92f6f4ef51f4566c36bbf7e80c52725e21ec1,
0x4060b193ae46d9f6c6d1edb02421a3421228712ff32f40e695e2fe99894e733518f082f03b7f9d37efa20f28475ac6c705aa2f373b2b92227878c7955f4ffad5de16c2c4c920,
0x101a87b1f2bf0f620f998bd868f2df32d5f1c18cf4ac394b1ec245b63f8a5f5cd53bcd86dfd04564e46dabc42b00,
0x10197f91ee6a48b6d573596d3f64f47f16601989f0a409ad86d18002efd023c3ac2d665f7887b494e431af71,
0x406219b5495da3d1a14382c0e46ac07f4f4bf57d86b3b0edb41e42a4916d6fa6d727596d27b078c7a4ffad19e2cc31e1926f6b6e3fe3e3856444c68b62ef39f1e50bc1,
0x80cfbb4595131affc0302b195223b04a5de53f483a1e53b20f40777b852168bc1,
0xbdc55b2a755932f0,
0x4075ca9ae5281905c1ec04a2b21e916671f31a6f0,
0x5840fbd72b47a253af174ae178f356cbd31ab212665e5d0baa50,
0x28d105d0914392d2c71c881ec982c36355f44e25d6643f9879314e48f905133b0896b92b5c99ddabd08808657286802ee060ba78b00ca34f37aa608d4ae5897ff1e06556d5ca9ab215ec3819810b2f5f98c3f5d52b3a3b517446d76760499ce181a2c16d0,
0x747d9f1c82b4abe25d672d42a4479d3cfe1b6a1732f45e36b661c4cc08597c3fba63acfec02e60007447f331f541b1825195e00b0b50,
0x24b5a3ecff671c80584428a87abe25fd99678c0c30984c4ae5c95d0c020f48ef846e8f058511cad9732c7494031dc99c7afbd9faa47fa0c0e85ac359314985250c8d40,
0xa2a751342898d14e48fe32cc2ba6b6c320,
0x80c464b40b0e5567f47d72d509062143897abf1b9dc4c338733af44ec309808ac5e4402a20b4079880a957306b97acf5621e37a28e02cfd55b6bea91591fc0c4ef03a40b4b9946b264c2c8c5a349e65ce0,
0x40763c3900b0d8d67f47d6ee43984667d6625eafc117407c6e580a191f30987c247fe9c6001d0ad08f00b86b25a8fe1afba7b7947dfd72e44a17fa683fa2a9a4bfb586985a224f03d44e26f82f91b5ea55750,
0x1f1e75555c07e4f0172161d621532f2366b67ffe30,
0x80d1095ebd3cb014321f0b5b0602409a4795ccd2fe7a5175119e57e598630,
0x24b439103d930586c6b3fa3eb98a5bd664312ef1eafb2ae48fbe629eb91a421bb8ba110032ae648795734657e1c371f31b9807bf7314746feb61ec48134f480bb8fb5f2f73ca0,
0x96f3b0accafb34c6a42893118d92a3aeb1911efa3d92085c040,
0x7e69ac991b619bfe7b82e60f9a80837ef5c20,
0x14822a3c96b9ba94b9acebbcffadb688c349e52cfbbfbd71f73e5c216c0,
0x203ac88fe5dc2088715449841c13afbc1d1ec22e49c24438358e62b9b278db31b42a81ecc648b64a876e71ff519bd7384f4be75cdd8de0,
0xfce3342991d0124445855c20,
0x406c186c055c5d1cff5f17c8498708f290543378fd48f251e266f5ce94a5cd675de8c349627770,
0x407e603bf9e2f91fd101b7913f41806f437c83d73b4942b1822c12fc8303b1313862245bd051c3a48a635318495e44a45757097fc3c7fbbb379bc8025f27ea2e86014b01559d3c1a36bac16d0,
0x203c7e9dfb641c469d5da01ceffe71869e02e3a8a809076227e766e0df1e7297f6a1109e7778b10c5866bcabe94b422a8b0b58107062aef6761621e34643feb45b05d38f2,
0x90f8feb685dc5f35bc6208d2210f71bf4b47fcdeb1835ce5628abf010db75cf5befaf55cf110e0,
0xa542206320d874f0,
0xca70dee18da154158573f4e3f045b47cfacf07d358b1a968304ed8300,
0x9584b2f5b6908835259eaab150,
0x19187f4fae5ff650b9d1c3d0,
0x96e413b43fd7414b234217be543131a034c1,
0x10188d6d087d7356b9f3adcec23f97717c44275f1367f4b06620f189c19cbc37c8ff7d23fae8096ff5e694c6a59572b314e9882fc9518c9d3d6e9bec95d0d7f4ae84affeba3100,
0x6b292fcb2f5031fd097aff0,
0xad83175c1121220360d31798e042a7caba2be9e5cea9a1230c32b06da0,
0x6ba32880d24283444e620c32f04d09f2f4f5d150,
0xd8824f9ecf19b315432d158413b7d3d73f4b1be671e0fa647cf0,
0x83345370f6a60380]

def stepBlock56 : List Nat := [
0x249c909c996b7b5d21e9fc3ae8ea4b1,
0x1e1c677346b4f9ecfeee40ae7ea7e21a1c76f309fc26911e416560f96336a14042b5f0d841dbeff356d60,
0x15688bc71e10d743424c0,
0x40a8b012897f274ac39749c70342f8a8a80b8ada850,
0xd74d497e1e47406a2d796587b04a5712a2a967a8682ac5574bd29c80f0925bdb2,
0x10188f1785f4ee36ebe2663cc72fe0c88fe2f12133d61106d15020ff195a78a4d3574a4b78bfaf094ea97ea86e2d4d5d2df5d74c52a1bea645241dbca366503e0cbac5d5d3910a61c6d1bfa678974a74944fac01515e013f290,
0xada4b80387d21ee78897c6d2f91,
0x65daba83045d24ea2ae140d09d25d20,
0x35d457a2c7ede424c7f44343c2f4a563ecad965aea0e07b25f1b51bdd9e2639ab4ad6799089739920b1c3d0,
0x3fe599ced6249d4f42c5c8d471c428568fe2ba929a4b38e42da94cf3880f104bc2e90064b0f50d0dd0f0987e94a9354a28e8962ece9160332b77917f143214a350c2b822,
0x15aeaea6a2781ea9c924c3c24340,
0x124e53b6cbc2cce202ba53a4c00f61e00328b7d1a91ce50,
0x1f9e7101b525d22549d22c06000,
0x68d8b018017f274ac39749c70342f8aa680b8adabd0,
0x1aeacacc9e2babb8784a8b92dfa482a6b8954d5b70687a22e97a53901e13db1,
0x2037deebf8bdbf4e81bed0192fe236dcd5f673aa9db532fd5754787cd356e66622305d065dc1c5350dc6cc8f6126fa96f249878c56a540e91c720eaeb09fc0ad29db6baaab3ac623c0,
0x17f45b46c131607f4f965ea1136d2a9a4f7a60d0c0e0300d3c93a5e3c017f1ac127ad1227120f57c97c054856d5eb0a1,
0x403208bb2b6524e3746d48cbc30db57b2c3d2a42c745f216044e257f214927b4c16712ac7d549aace58bb1a8ccad50c0,
0x2035b40703da9eb497b6d1c06637bb1b48ac7141e209e2c6ef9d596bafd26a231cd4b027997f173a8d0ee2f92,
0x35d7100c68618069f5d6d0,
0x1018df2fe23aeb2baf9df0e33a3844fc5e5fa9ecfee7af2cf21d518025421a1a3e56b8e3b79861803cb24eaa193f87a24d27f499ead55d69aebafb86f246026749159802ba8a5816a531f10,
0x80640792ff361fa74d00,
0xd75f41c0118f7d5c97a5f40c0,
0x80c160119b7960b6c3af93212fcf250f9796e91fb9e5073ed8ef6ab01,
0x80f8713dbfd760493bae4ff15661b0212deb5337dbc7cfcec10e3c6aec2c07f9fa75de7fd6c5d44538b30c6e2894de11312c416cc160,
0x493a03f09107f9ace5cea845e012f02b526098859822429d0b995defec3ca585ac6532e1,
0x6b2179dbb1887c93f8c6383198a7241d338532afabe87f5d8d046420254eae7093e5f492d5d4d676f5959bcd0beba5baae0d16960b89269382365f52d139f9f1c8597f89c712c0,
0x921393362576256b7b5d91e9f5d1df140,
0x10188eba233b75f1be2e47e26cfeb98b41d5c5ec605cfdf463c868ec4ed5d3de6f5d79aecab9370f9a69888ec601c59678a4b7b68e3abf8e8eada15798759c6112511e1201c70,
0x1e1e760c4e968c038b2c62f08c74ce99c7a4bd313d8360d5c5c50009343f76a2e8602ab0f1,
0x101f8c93a20e4e393b017edf37e8e18dc9425841c29a4c14b96672c538679d21778f484b8f6035b570f933319a2285c3bc3441,
0x673f8c93ab768453b6eaf2a5f55e863831be6b320e23449014d57d0febb42224989ecc2b541fb3cf54bc31f20c18f1fe58ffeb0c4d1a5002142,
0x1ebea340ce7a5927276eda9457676bb12b5cc9cd3fffa1da35da5046420f56ecf5d912ae9384f3f04e0,
0x1aed4d1a06bb03db0df99c2208388640fe9f5d9d0,
0x1e38ee4074a83ac62e1c8fa6c8788d524e8c25e71c7787ffee290bc1,
0x3c3eb73334c435fe89b57205d20d01da2d76c55d33f987401a8e91da858fb6e30c29212f20e1,
0x11240703d98830bc442a83f1031f8f92afd1,
0x1066aedc8062bd54f81e41e68f21bd860f698fd070,
0x201849d25e883324cc30ef015c1e0850d3fde9a1a5bccf4d20,
0xbbc30c07834f23c6d63507f9afef0,
0x80c165fccfb8ee3833576f6abf0e33b7f5c453d0adf38009c7aee0f2c1c1b7bad8f681d97b8144902bb8b3479106976dc49700,
0x1018ccbf90f63b67aaf7dd9c2bb6b5dc90663732cbf92daeaf952b8200c3c06e437fcf0571051f65fcb24645666428477e8e41ec94ebc44e40,
0x407bbed8c54c71c4bc4f2a65fcb0364e42842ba8e448f29d938cc947ced9572,
0x2339ce49f6397f21a940632d755777e11a3aa968e6f5dd197f0f934790b87780,
0x2564c7fa60830569863711b73572f0a491ffd25e6000d09d25d20,
0x8b21bd1b24ec45c3b543f0,
0x10193504247e29218c979afb6b1,
0x197f5dd91d230f475471ab87ca000b8778aef08b2577757d72e7024d2f212e80]

def stepBlock57 : List Nat := [
0x133e4319d7666b9ab5d11beed9cc7cef10e276aed6a3fec22fe9b955d785b5dcdf1ce7aeeaa9470f63b4c1734644faef2e3fddf6c5913fb6e2afe9828e0,
0x1c7fbb1647ac6dc75ed3e8ab5c9c58a0b86640,
0x1b52455ab853324302c536e69f0,
0x1a4434ee15c28088cb8609d28e20845d26f80d0b8a58a6640,
0xae037c1bd5c53f033269f58a0,
0x348869c9d197ee008910a98e224a38f5ded88687c0b8aef8d77e6bbea2c010931ed70e5f46af686e68ba19d3c2849a36bac0d160b6b881,
0x80dbc922345d2205270f63bcb1da4732622208819e27c71577f45692146650,
0x80d262b12279e59879a2400,
0x1240c9c23c0b88e466494e0,
0x80c462d121fb08bf9b505f58f5cb64c93ce7f7f3d61aa8e98f52818e99d5e010c65aeb1c11a968a9e8ab559c8faf02c5f19bbf1d665c2e23d9cb8a0bc44e4af04a4707c2bada26d6fdeff350,
0x98c25f58255e8baf3b77ac5de18481075c0,
0x1018aebb92734f63c1c55914209af08b2c63eed4443cfe219108a55d41c36591d7a535e0126e98de8932da5627974747602a8b038730f1,
0x577a637a844795e15194b0b50,
0x19f218eac89654adb85a27328cab69af0ca6b56566f3e68984b8947575001ec2,
0x10188e6ca9665d924f0b619cf1d95e0d56f930e20a4d6ea50d015ac82540cf3bebc2a920f3c3364657879a49a883597a642af45d79dbbd60e606308d578744892bf9429c0aa477b4e7dab30dad40,
0x21c5020c5e9d5698de8aa36d5c52572b08a691831010a0,
0x1e209e20668e429bfc65a17484ca2b046851a5dc24a13a4000561c2987fc298cd33f290,
0x44cabc0b2d0b30,
0x203498ac0bf6f45d7885a2b26adc9a1e781096415e3578af31eb68f3461d101a180cbcf64bd44396a369131a81897d77abc4b21ebc5a2355711c495e8cca39c3987995e2931010a0,
0x203b1c3acc9d64418b96db81818fe8fd78a44c915a5a1b69156ab32b066423cbc48e44e494e0,
0x80d94ba4bb9656f5e35e1e10c3991c514c89b5b8a72091eba469f90d03884b8e2c52cdfffacc8ebd8a4f580eb1ed20,
0x28baf10d78c6c78d3b4552205f64eba2233a1048c765eaf15e1344a4910f9cc7d779526ce8f3de7e896572b29e018778256e11850fea261490396a369032bc7297e43eab2ef7e7ac8360af12dc5319a5ca7314cc551a8531006226e0,
0x2034588ebc7b5de9498ace605fb782e13413f0212bc248497453165f82c32faf16cb828818f11a30f1c52ed46651cc0,
0x4730c7f89287118619ba04340b1e640c0e70af0,
0xcb7c575928b11881661b2a4040c1582ac0af5b863f8b9c4fca56bb072,
0x145f0f1e22d7915101aa21d826ab7360d136a6e9dc8e4083ebc93e59e247e463da30ac2432461521561201bb3542,
0xa4785cce8f3ac2bafec4a44a296f8e17ba647f331f6c1b18251955e4b0b50,
0x40623f9e8bfc022e29dc3f2d997d48da0bbca4801824df9cef72bea9cf45e8ca57318cb57934958b7c7f7fecac9f122364c41185d60e0d202bca24811cad78223c1807c277290c2cc2562aeb1d25fb668e671ea416835dfc2e3fd5512f1985250c8d40,
0x4600ae9a7a0f6678dff0dd5a95634bc38244dd1596ae0453884ae94e95fb2511c657946a2df47395bb0372,
0x209cdce24ed5e5997e478a207f0481395184dedd2527468060,
0x38cd00d7f0438c30,
0x28ba2e494a4ca492ee138ebea9af2ea570,
0x40719b51be6d514d543211b5a65b7e030a4ada5660195e5578f8fc0cd5e61044af3288d0910992a530e4b9881f92941587b21542e71b3470f7872dc110aeba918b2838e0,
0x543fb141ddb862f8b198586db4b9c6205611c3deba918b2838e0,
0x138f0b9912c5408ff64b705561616b5e6d2944dac44af24220,
0x1ac8af3890711a1122401324c4f58ad49750861e222a532e1,
0x4079e8795020638ca1545484ae9015e4d78e0cc4ed5e61252044af3ac611251201c70,
0x3e242315e512400,
0x20311a4ee67d80069159cd0605c753bdbc17117f8125dca8864d684d059596c0c791f680508297cc539675e6900c5de65b4c081e511e0aa2a40778caaf3ca574806d70fa13ffaf3eb3f563fcc1f483c15b65b635e750,
0xf0f20f8fd3baf676de18038199dfc9b975e996d3f363f2db18a8090711e7be6917ae66721751d5daf3a9f01,
0x12886df3fb1a1261602ae2e870ec8ec055c440,
0xae70624cad5a5f3d83d20,
0x120edb18fcfebd0b41d2fcde97a624195e89b200,
0xcbf2ae20c3600ec0,
0xf0f958330512a2456c1db8c7af46b6ebd23cff8695ebd2b8ffb62a801d021f35de0,
0x203c7fdb13203454a5ace0261a265634107b3792f47ca10d9a1e00d8aa3bb0ac1bd1b6aa62f416732c2,
0xb0c53131fb1ab200,
0x120e2344395f377e0af4c8dfaf50cd1e5dfcbf20ec7f5e9d1324aea95eb61c970]

def stepBlock58 : List Nat := [
0x167f693a057c7e9dfb657105ff38b223a2f1e5cbeb836e2e597f034ff4c2c23bfc6600c6678dfc14230e3400dbb9087ebbc4e40e71218ba4a906ff14803cc5585b80,
0xc9e0e623d34c49493c3a3b00f0,
0x2b9d44220c4c6d4c58748edab10a5249e225e8ffe8683002e94e92a11,
0x12680849998c3057932936b1,
0xd7ad4591be1b7215b4fc3c0a634c1,
0x65e43bc510a92e854e8861266526068815305b57b431b5d6740,
0x4062321ceebd535ead97e0cc144a4d5dd9af588e936ca226453401c6dcfc60a21abd7b5eb5af5ca21d5be1c82159748af83ac4d1d38a4e38fffd0,
0x1ec21be000434ceaf60f0d2bcf600355c0d7af4e8b54bf0,
0xa2ff02bd035d9922f2bae88d7354030c793b23faf52b3fb5a300e050063bb7af629e92ef2f486040f62bd83abe1a57af4a8aa63f0,
0x1ae6a83f14089fcbb7b145de8100,
0x20345fe0117af64d2c93c2d87c618d620541ac0d08cb69f994912431e30a94a5046173b35ecd159cce93cb2018539d11779c83c4a043a49a33daa42985b78a519ce156d2b2450,
0x1c245c01ccd1e138c8c8fe8c80c1a30d99d1199f2e40525218ba4c79214c2dbc528ce70ab695922b541,
0x2035530a2ff00567302e9adefd514245ebdabc2463e8bacfc488ea3788c2d3444b11e18f094259b25245ac30158cf84ee51d25d0615ee70cd715be68893eaa041,
0x1af64d7b44003f0093c2d8673f8e6c85a0daac403194a3dfa88358ed36882c913ebdb35cd531f5ed56dc89fce1069fb14080cc8622e390198e487eae39b44fffdc520,
0x4065702b425849fc7045d6842e238e31df3a488cb2a452bda1262454c9d5988e4240ffe50868838e93eaadf20e1,
0x54e0488e7dbe511ded0,
0x20311d7b76bd921fc83fe008d52c93f8e6cb5b853588150117e129deb7c3682e880a9f818411a5441a01cb34a5ac9344fe75ee1248d7e95dd71661b5a95ee54990c5281ff1d24514a5bb0b40577bfda20,
0x203119279cfe39b268453b6c1524ddb1c12a9952ad3aa2294785994b87a5bd4846277d3f25063c4a5aaa8f4a4abdc35a857495ebdca91d27491114a0,
0x196854a5ac59c6820f07c23c2400,
0x203292f1e5d6c91e6630931a81c92cf7504e548f8786d6fdeff350,
0x2d7810ae4349269600,
0x15b2aae6765f4b20e55f3a866758292e7fd674f3eb0a0,
0xe1f986ad7bf582432dcce824d6145d0996dcb46648a494e0,
0x3cc52f85960b9a59e96e1260,
0x1ffe6ec38c0a4b9114aa8beb9e900c65f8faf78899254380471f9c70620cc444346bf4902bdeb1c883ebe0a6e86388515ef9af8080a06280d4253be7c5247215c472b99d96e0,
0x6bdca4d15a82a8b30d0,
0x190e37cda8ddaaa3b30d5f090,
0x4062345d7ba7f02c78d3917a440bec992608d4626f2505a7ffd63056b32cb252af86adba79fd7bb526ced17ebe22f9d51221c4230edeb3b073535b23a0f7e1e95703e63f2401547600,
0x1ac80e28eca4431cacf3e52f85ae8ad651287da7832693894b7689cfcf96e0da90961c70,
0x10188d175ee9fc0af8ad8f1a722f4899324c11a8c4de4a0b4e38563052bad665964a42c15eed13200c5acaf8c8dfaf88ad725529264a0c31222b03f20,
0x4a4986bb075523cb005993c0682e93904e91e170a7a54be17d11c4abc1be9912,
0x140230e4e94a5168560fac1c3798a5f0a49cad7daf90d8038920f0d0af09605d2f44434f4a3c20,
0x2035d281e4f8f7b730f4a458b90d0275a966b6c00530e213070d83aab6e764996729694640382c1fd4afdf179f38e5871d91,
0x1af92da913c7cf0,
0x80c9d291326add26d629edf2780896590506f318bca9255290d7acf2ee1e59c72400e2f7052f6655f2daf9098e33bd661aa9453a4ba41a160029907959264aaeba528857ca5c43442,
0x71fa880b257ca5b725dc33a5a7ecc9288b35b5f2d83facbc3eb1,
0x35df96f8ec6e9e9260,
0x3a3cd3d8f57cc7d62594342b5658cb38f59f9f87157cd621abe721082c10c0e1ce157352f850,
0x4068baf74fe057c748bd2264cd385f56307aa0c7d9632c730112b386345e5549a103a35e5a821c449f974fda3ea37c0314b92b4975cb0b0d20152abe7b1a394af19d0a13571fdc84f9af8699524ce30102be232e090,
0xcbb2294b82ad61f0,
0x203a44c9b452b73cea4e702109a8fe2bcf0112ca55d5792f7828dae5aafa2a670868a66763ccb8a89e39d69522e56bef6c7fcce462497947dbf9990a8962a869861752,
0x1782c9c2a20b8a1a66458a0,
0x4062324f39fcc3ef8c72533af10c70bc9d704612280abbd67d77a675eb4ab8a6bf5f4d91e71c1f04b3689453f7bfc545d3682,
0x1ddb394432a61ff3850d961f0,
0x2338bf5f510,
0x101d7d6673b43f6e62b4a63421a679e3a079a8ca522a3e3f6c3eb3e140,
0x2038ec0a4c9d221a7c9e15c4b85f34508d1b95f0678fe281387165c5e0afa5eaa10bb7f1e4a5abebeaa7b18ab640c0afa488643f4bc24edfc3fc8f95f5d4af13e228a0a59023379eb2e49bcd5d75385223423a03f68ca59d1f70a61f0,
0x80d262b02ea70f3d13f56b479a87eb35223f60]

def stepBlock59 : List Nat := [
0x6d4a2208ea5b1aa0c418abdab2c06000,
0x407194fc453a007cfdc40fcb0,
0x101997c4161058438502cb9293aedeebc8734d0984335f6d87f47cbbbd2c07e4600d5c3e2ca03e7ee207e5a681,
0x80ccfd7d940181fc5884a0bebeee5fc6c95ec2030651af09e3e7d7da4e3ca67635a5f935f7152e83859855c538a73251a157db68f8b0180356b28108fc8bf19f5c0,
0x101b3005a70d2bc4f714f192711f648e608f8eb9b1ebeea2d44040a5781d511bdad25902fed3dcb338e53e9222a442947ec935380,
0x203402c9e9fd7339e0c6993a90c8dd0fd8cd4a29d1e053423a329d03de543be830af590eb0b2c97716bbc9d1201a5b62ba21478480a670a912470,
0x7c649e6ca73d2c8011611b857a8f6205408f8cd894d4cf1d60e12e74f305106c97f662335f79464bc014eb375e5708dc8f19926afbe90fa6294e1b148ab760aec92da2ae18bb74241400,
0x406f5da6db39f76ebd3bd3ec53f9d4f5db3c2129862bebdf710ca36f6a3ae08877050af2af694abdafc7057d34838e38961871,
0x407cfd6521f19281f0aba070,
0x80d080491b79104b0ba138e258d0fd384ecec2e951ecbb787ebbc53427e4afc4ead800b028fa329f88a7400f8c9481cabab81,
0x80c5000e19e28e0929dbd1d46b1a13f114e801f1929039570,
0x101eac07b0001716003a51f23f8caafc8e7623406c2034cc3fe34538b30c6e2914de11312c416cc160,
0x2ff8d99816c2c4c160,
0x80ec3a7404a78fd7c1f6ece7305991fe50d851631b8a4537844c78fd7e651f83a4c70f42b253005c3ec1,
0x1468afce95701940a572a4210579bd2813561,
0x2038ef65491ce3a8f1d619709657e56bf429d1ed40702bf9f8c750287c37a0b81607785fd2a0a3f212f57e264c0f672c1f1bf7508f3f01,
0x80e73d2fc649d103a882548eda471e17335f414585215028ec546c36d823d1b857a8e8b0ce493464a67f64008ef30c9e7499189d657de55bd35f8d41c14f5fa55e678ca908c61251fa93562b81d17c3a99c05cfc803f1829816502e10272ac98df8ff770,
0x1a908cb0343222ba30b28fd33bbb83a71f1ac5640,
0xa740c157e87da80e0578c7502eea77837a11e0b025e4140,
0xeac07c5730001726716003a35351f23f0388ca9980d80,
0x80e9649ebe8339d1623f27a370af51caf9160d1a2f12d1db12990011f2caa99e34bd30c9988cd7d84b5abf035f79dd4219d4f4cf94157e17cc25fa8925ec0ff8652bf52d788210a4fc1527838a0ab0042e3e7e37f7f5f69ef02a214edf4f055fadafdad7ec4be049057aaf0,
0x101d7d0498a73d7ee51793d1b857b98ad07dbe2f1db10006999187dabec25ad5f81b64a3679e87eb379a5223f60,
0xdf419fddbaf4bcedd3ec5ad2e09209b1e750244fedfded59395db915f47cf3157b325a53c135f2a258aa1a0,
0x120ccf023a1f00,
0xc8c147c16298fb3230c17d36c1,
0x1019a702e8bafdcd7d04be04910581c0161b7b861a6f24311e8dc57a2574f771cf3957d46f4e042e0597824522ae0c41afe2843207296f143cc6f4ece15a55f76bf5fc923e23a3728e03507f8a8837ef7780,
0x118eef0c30411833dd76f58fcda41f3360f83f9b44f82b983a145443824686645769f33,
0x101a2c475fbdafa0b4e26ea10091bd4711e57d93da652ed879d1de97b42abec2702953e499f2ae91ebf832fc0bd7f346649d045d41c57a52e01829cdd13725490ab06c301e8585e0b01479d9c57dfe41f5733353f636bfa33b6a66faa8860f2611ad41d419578b017f0e993e127a26b2de6986108682c7a68aaa6a58fadabd66cbe007a0,
0x80ff02bfaa8b11d7ef5a7128dea3bff21eb69305d3ce8ef9fc22333a0e2210e429f24dd053cb0143216691d0a9f0b5b1c1228590412c8d4288d4852ad8cd542b25df0ae4649260,
0x40649c83888401823a20c89f0a73746185061f04dc61aaf31fa3c2c09ddfe2fe3351d30be1,
0x203fc0afeca2ebf7a57c8dc47d470ae16919f8713e979db0f38daa3ba0058c37f676afb09c0a7ab95760f0d7f741c0f751bd0864520,
0x22d5fa95fc50486dc63248e95982b383ee0e91c82c63509832d7c2e76d42b681,
0x756db600513e9605452ad19646d06a12f0,
0x35fe98e02f87510e9442d832973f02a8861b20,
0x10af5c690aa0,
0x65f81716a218241b311f076415d617abfca880ca15fed0,
0x65b32b9e123e70ceb88254e0e8232a8f80a92898610d370c7d9a723340,
0x2168e2919f8713d2b917c7ad1e5c467600c5448ca305dbd7fd71ff6c5905504d1e19bb80d25dd229cd0abff32fbd50692eabcc302a4a20,
0x13a03f60eea45a0db302bd451643a8ac5616ef2c5a0,
0x13740862a63cc2280,
0x14a2bf802ac6655e23e5060,
0x101a2a75043271bb8d09667141a3f6001c6e34d7321d802586899592e6e90f1eb8162a281878215fdd5600511e52614c0,
0x40760093b6c907226563431b94751feea87811e14c0,
0x2035ec4ee1cd8fd2f3b79f406d46c1e0570dfd7a83fcf0cddcb34826a3714f6f079d600d38e91c4b14f9254d02c26d0307082bddb9141a17d73cc5b6ca7f4a32375395804487731a63a09b88ca61d1f2510153561,
0x132e3ac53e0a8d84a98cc153abfd35fedf0ec85d3121560,
0xf87afe28c146a14a21be8cc153982194a15a44ca960d0,
0x2e09123a2967822faeea87811e14c0,
0x185c6cf2b9df4c4dcc3088dd6021a1c1fa881068e00]

def stepBlock60 : List Nat := [
0x20311d7f86bf7a8bafa0f8b551048b95f22c057c9e23ea380652f20045e59557ff5a6db601597f601902e2d491ce28243f5cbef6c03b8dc8f95992db66a5ce1f1de40fca9a0584da063b38af228b0129e64ee26a9b96a6aea6faa884c482bacb6956707ebfcaa7612c66168292c1295b50bacde792851af8f00d845fc6f34c056df3720,
0x80caf8bbaa38fa19752f6ef12006038a0c149513e37a2a11e0,
0x543ac012f5ce9b82bd7f83fa3c83e1e6b01698fadccc8c26079f810f1581,
0x63fd6ee590b762,
0xca065105bd1047fdb00b8b57ac6bd80c4691542,
0x8b52e7b501aedb91849f834e1353e4b45916caadb8ed43cada82574e8e59c0,
0x112e43b01efb837763311f107241c694856a0c80da5e2180a12ad194ab1a606b5e5df0b7d26150,
0x4072461b020a4ce605e0a2bcc306490710,
0x40693b99cc0bad4414505402579857442dfd1f5128a4808c5a8d724a50666f54350,
0x2b5160090,
0x101e7518542d75c665c5ca612e45e122ba82fd6da60b1dff0d6fec06ae2c5e0a1e50337f16039eced0fda5f7d1704fddb6a1f5f2e1f560455998f2eec9f51f6207d2caaffff79bab6cef8b02490c359728b604d0c233054e1b265202a0,
0x80f3a9c625ec0a245e1201793a44cdeaa20d08254b98f498224140d78324ec8000,
0x80ce605d6a2298b5e614a228a02a50655e0,
0x2b50ddd60090,
0x203cea30a85aeb8f29abaac0aa45e1202fd6da60b04c1de1688e119f8695d90e2a5fe1a1fea9f414f649332e268f43a561a1bfd1dfe1fbad7c932af16aa20b0c1c6287affaf7c66a52fb02cbf750fa90ec0ba2d5bdc6b87642f48c6594acb80aaeb8d907d06b7f70,
0x2ca55dd519a61128f56080,
0x80fcf04807807d0dc877def0,
0x101c0543a55271a70b0,
0x45ab7be771ae6cc1d90bcef25b03283fb3a940282b6eab4e6d606d745cc8c643082c7d9734699a581a60d99c1912,
0x20343fc5843230c5f60716ee78603414e47ce6435d41abf86d05d2af03f7367b490e8af8cf714f9a4f5e3e83be171349c0f235e0,
0x101aaf28346fb4836631aad25b3321,
0x80c165950b35e49c0,
0x203499ce9a88014e3952298b78429e5b92e645396079736b03ec3436dfc8105ce625153dc35ca7d7f0da9a4740f5ea3d4b96f1,
0x1a5f607528c0,
0x2034f6ea1fe2cb04090ec10b8bc0f08f8772ecc61f093eb6d32a61ae4cd0e9533e918cb283001602ad25b23414e5973995d70,
0x101a1f8c2e1259b0e582242bcf655c0d782886016aafe174936ee63c07e524ca4301284d9780,
0xc7ff1625a0,
0x14704af13f86e2960910b4b030917c7ad1eb046e4ea88263e7b2ae06bc3057f70ad5e0,
0x80f2748958c1b030917ea843f54416198f1cc0440c61ae4395ff57b281c28c70d4a181cda0ca000170bafc49c71cb0e0,
0x406be0401ef80b95c8f858a84e43d30220e60d7a528e28bcad7fa7e6a01e5b1e4cce5c714b9495875634ad24e5b67d16a12df49f541096f2,
0x101a4c00d22b39b7841448e765dc306491599c2b04e82e5bf8000be438e2c18cc7791cc7ccc228f24c18062c628caff9808ae8c4b959c8fd0fed2bf1,
0x2036678bc723c67bdbd000d859378a0cd3064e703ca58006f52c6d5d0873b41a6b3818dd1d2783995050de5e9adc44fe5561be8be2,
0x203b7e436eec5e63b0528d71d20daa7fd306182b4db92f10c1284d6520,
0x2efc6b90d8f90774c71d05d7be36e3859666730c1284d6520,
0x203b05490c172bb056c2c1bb33c5e381105429e8a13d02721e9a077a06c2c8de99e4a1ccde26dc5480c6d3e9fc6a421502059f89e2022efd15f124e38e5870d01,
0xa3b36e131374f9b61a94fc16b1,
0x6bb94a26d1845994a135706ae2529050,
0x101c1743e0b95ae00a059671b42c1b924381145429e9e9a077a39c398c7550c61ec310b05a88541429274617138e38758779b24e4a3d5cdac1720fe501df98aa7899323256dfa2b280,
0x40618d03cd48610878428fc2789a7268d9dd7e2fe38e5871ed1,
0x4072800fcc32ce8db27e2c18281cc77982e5106c180f7b45906295d20ca46167236ab0d3a82e8e0,
0x40654105d0f8b530e97f723460d7371ace748c26645360bdb062921580f626d30,
0x40705ec0c3609901812f60955c022e8fc0e0501a32651a87f84986c38b3b050d82c4865402d58bfb906b98e461360c90ee5db4cfc0bf88703583198020bab7325ac3ded91857455859ca82e8e0,
0x191b8a6bc535c32351ba6a823ac8165586008189e2faaf00c120,
0x6ec0c79a24507d871884688dc7dc36f47b8b60d16d08f812ed822fefa756a09dee8e558a820,
0x80c4b91703c23e1dcbbe12cd00f849ed31dec3835fd74a1c51f314f60d5732a8e5dd65454db103e902d7fca720612d857aad1141600f329a1bfa5f09b8b4a4d5f4a0,
0x4073b413a8e5dc661ebb2a2a67b4816b3a07f2810306d96dd56857cfc39b1147d72821560c664329a941b090204e47d31b8ef11e85defeea49c51480a0,
0x80d86db02c673541ee44315030518efc2bd1d32091582298a96e277256d73869d9443ab5932323710,
0x80e1e91d360822a3e276d30]

def stepBlock61 : List Nat := [
0xec003f0778acc6c0,
0x40707a9b074f9247c58395a70b9ddaa4ce367564caa4fd59de4e4456bc483018a0,
0x101c1ea51a0ce6bf9d2dbebf9258385b4246a360ed16857eacaa15c99a8378a77f44d39e2e8e558a820,
0x2032a0b06689716ab030d8254d3c6e87e2947bd635d0f90f8a2941878bc53fccc6e6560d9a5e18539d60dd31e5e963d092ce81ffd7929a9b6583c4172b85837068cbeea4efc8ad3bcb712655953aca955ee1209918aa9c69932610969e6bee62a0,
0x2efc75b94568b24cef3264654eac8c50,
0x20305cadd481be5f0,
0x10190cc797a33400762fb1e849f33183f929afe789f8de061044fe507c6e14228d35d6af531b2c1f21dec1fa3146735b078c88e51e2284c7ddda1539b0025d036dafa73c0,
0xf4febde040b15340c1140af0,
0x4ce6ac5c43c31c7e06a4df299f83ee4260,
0x80fbaa464223d610907e48513698ef3f01f421c06018e0,
0x24395e51c41dd3160757e00,
0x80edf90d214276d9b086e370,
0x20312f60f5b030d8334062c13360952d47ae6b497ecd087f27087610161e2fa8e5dc63b2a010b082d8445091f73da8500578e70f358454161e10b9c81500,
0x40753c2a11f8b44634644b62a655a0,
0x80c2751f27d5345e0d335225935280a71de8afa4e04b39b1a62af05628346fb08e9c20f709b0b815343d3b8674b899c5b43212,
0x9494b7c5b59aaa05ae990f21b33030938ab12a559e2c12fa20,
0x101897b04ad8336c0c20b03cb04cd84641ba1f85d2fb99f61cd0736dca8be114c51dc14e904d4ce73291edb11b090950b72da8b98f2f48de3100d163f2f95f94035c5d6088c24058496322a30083f1bbe12320fb55f4eb2a759086c83f59c7aee52a5547e9e06989d412d2f19cfe50c6880,
0x10199da4bd0c7d8f30cc2267a8f24a0fef6f2c75af12e92c6c1687baab932be377da77b4baac3685413507471581,
0x49119ebeb95340b11440c0af0,
0x406d36d94428c7030584c4c31b51d00329478af1e61ce0,
0x101897b094d8336c12a45ec0c36119b04ca1f49dcc567302fdbdeb803adfb0e9aa01191b5dbe7f9ec25b51f27a2c00859545e0d3434b5bf9cdb361351fe9050aa1d6bcc2a64157cea3547d44a2b66231cbeb12c50666e1b554350,
0xa1919da5248d72502af18490230f8452955f918063c2920,
0x492203eaf185288fc5a0d30259281ac32d2292a609faba5cd9d527c4e207a0,
0x5523d0a01faa34dea48f0bd4fcf83a66b0a091b0df81013c81b68e77d9ca45d408b49b2a4d85da4964cc0fb5cf0258671510f18edb622,
0xf8f261289e1b60e7da43940,
0x97522647cc02aaafbc71bf3341e481d31d981b6d8526e9b439e7f9d22da7311b078caaca89e6c12c6988fe478ac51dc12faf29052825c1a9841711,
0x40625ec12b6139b030e6f16ff168ff6035cd2914cb2ae5b1b4782e566bd6629fe65e8f1e160de47f9906e65fb07ea0703412860c3bd84f4e75c316f4cf2507834f23cb0a2d8536502a491614198d8b145334a2f7a72dcb71d0,
0x407235165f1f07b496998c1bee74e4096b44bc46b00,
0x101ccfd4c1b84a6a92c3481bb6b04b21e3c31,
0x3f9e6304b84f0db2d78b436756c2aa4fd50,
0x1019732217a702e6f1d3e17007bece6ac2b3615d0500942fe599175131abf0,
0x2035dbe812c0b8aa8b592bd322390,
0x101821667218442f4e3002b8ba2842ea7dcb53ae77a7bb006c2cb61610367ae668fceccd6bc4b84f1b3ab615516827eaa681,
0x407d48cd01f56bffbb250fa1571dea5c1bee7d42096464cfe0,
0x4073181f56bffbb250fa1571dea5c1bee7d42096464cfe0,
0x4066f170803f1882511912a023bcdf296983d6e74e2b5ed92d0,
0x20327e44241cf4f1c0915c2e0a72eaf427dc07d6c2d351d1b977477b0b8a8f585d576fa04b02e1b8964d4e0,
0x4071fc4bada7e13630e464c87b957cd1090700916799fd38644b01453a3f98d8be126e1a603a4b2b60817d0b617915ecea71e7a42434c77abf29c4981f48f82ee91a88c04cfc320,
0x3b31602d0,
0x4062bd9d46150b5d7199717299439a0e1090a1d602ba87793d2e727e41c52e63c578a72ee83e4dc1f41e6a3cf5f7f89b053ec303c38cedfe17dafd91da19ee0,
0x10185f1d4f733f9514110fe5b0a85b1114941baf8c0b63ae44b27743001271602af2471,
0x127a24e7ec55e5060,
0x80e48db9b49edd0ee5dfb76c456c963beff93343794690652c31303e4402e8110866046002c0b0c6a0b02c12a7e459766eebb8c07e6a70,
0xbf7b84038c620580,
0x203b0bed83d6c30a4363beb148613a1fafec3b0c8973677dee7fd03c749fb235a5f936195fce8e9ab39a53025b3642cdb8a793e04c111ba939043d939ab9b13275279a3656df8f835903d571be2af65cc9575ffba6734e1,
0x80c173690b66c49c4f80,
0x406eadcbca787d19b077ee70,
0x101b34377617506062f32b5fedcabd03dcdac33a675db0d08c614f9ee9100c37953e0969390b0]

def stepBlock62 : List Nat := [
0xc91b487f85617dd1e6fe9edd230b0c28cccfd8664dcca51c47d61a5024faf2805055f450,
0x101d86a7f09262b3999f27e8a0ec5136298a4a95f45736244b03ebef0,
0x101afaf7260e893b98ad64069acb2c929aa27dba713de17ec4c3435508d7817607d04ee6d2b5e5cc72db160afc0c0ab411499c25902ee71b2efccbaf9b9172b8c6a70,
0x1940fae5055f450,
0x101a3825789fc3d9d82542d0062c2fa25d1fa7d271e9bfb4056c92c30acfedb0d6a1fc99a756e17c68d310cb8eeb0d88ce7be2080c500bb0da827f32062f2f03c9bac33aed0ac0db6c0,
0x80f26adc0586663c168de1609c543cbd103db2561ff2290861413d337d1,
0x20305ab79b610c858274a0150f2e938f4d440e6c959a9cc71149c61dce39bfcc0,
0x101d85f44bd86e7f0ac30b1d81499356ed1489cd0fd38443e63c57aafb0deb0d1be4fb99f60ae2f069a28dac8d61c16d4cbef226cb9a867bc3294f594659b75e56e59eef49412c0,
0xbefb7ec5c514534924a48c0,
0x80ff0ac37225ee67d82b39817b0e2c4fd41089fa298b14d56b487e0b05f04a9c40b38aa298f15ee6c214dae146f93d57c15d628db17834cda994ea3f6b7e8196bbd587241736d0baa66a40,
0x267c092a5b231561b514010c4661507a60,
0x80c164a8cc4c779124cda3985f5f72f885b9b3063b61b8496f61d022bd272c33a67c966455f694d61014692158a2aed7d7eb8f2,
0x40757d0fc63397b2515752f1ad9707b0950695eabd694e6d619d0,
0x80da6dbf1dbb8160c4ce546c434ce0210b44f2c753fe0f0618b0ead8765688540e1182a9fa3f8afb47ef84699041616d0,
0x34fcfbb0b8a3f34c0,
0x80ec3c2c3910fa7b860a666e8af3841505a28d655ea5e028aba4e32539b7f71b20d60,
0x40613a8e8dc4797702c0f0863376c8ef0bbeed9ec3a28c9e645cd9dec32a7fca9889c4518a7355d33d87743eb7baed507194514b0f289217c36f0af55f014938e6c36501250d6b6ffdd03b251570,
0xadfabecda21e0d1c45619587ecbe6042ed487974c93812c6981588e92a551bec120d6fa2b9a0,
0x2af35952aa3a4c92582946be8a2e035a1fdcd3b534b1,
0x5a7b07b0f8d72a51fbecd32c2b3615d0,
0x406d3199af03c6ce63db18e6ad403084bb3955f78f0b06e68c906869ff3e9e1e4dad61edb0fad865414110b268a12ffd14633c64deffade3e465d5646bfc90e1,
0x25091b8336cea34d03635cbd465fc954ccd5561f186cca3f8b834c60c0964a00,
0x80c4b8ccd782ec3d25e8f1e8b90f5ea1609c1b98f28223ea50bee37597c1a11a20f5352d944e708ce561f928e92eef52587f4601a7be13b90784995654eb2a557b86a22b38f5d91533c1262931f8550c7de0,
0x203010180d5e249d3c201f09dca4caa1153b25d4e13d48966447358ca98f702bdce19ad2b7da9d27d50,
0x40d9d6997e3655936756ad9f68e827825c8fc5a0d309fab61550,
0x20331f45ca2ba782c58824a38a10602c40af85125265527a08a25cedbb0eb2,
0x9ec2736a35b2e100149a2f633dd2bd986b69526954f85fc0,
0x80eafa1f8c672f64a1f42ae3bf73ced9b2c422a5cbe25f122be4d1aabd7f0a393e083ad284b1afa463fc1,
0x2030018b6497da850202b2e00515e1cddd4a0423c46126ddafe53666c8b67959287d0ab8ef52f0bdcf16f949c464cfe0,
0x101a8123f23047453608a1f49d8ef0,
0x101bd73c37c76686ee67206266612ed36d21d1b5bf00e14f6be58ea89eeb3e7f9ec41b51d1b97747701076c3fe3b6caa6588571b84d307124ea62b8b10cd8874579a63dc3ee4cab616d7c28200,
0xc0a0773391ff1bc15c58874579a6572a6c2e2fb0,
0x203698ef3f01f426a5362b80,
0xb39307124672ec773fe0faca0b112fb50a00af5029190918588a6173b0d215095e5a25a64646f94ee707ab5e9c4d9250,
0x80e2a8063561dc25ec38bf851dec39b61b9b0bec99d634018b622c402a3c89ec442c53939a0c25dadef5fc54ce3283e01f5622d7ec8d653025f6e4ee5793e8d242def12aea5d0397c5b715f01256c92aaf5fc816ac0518f1b96df0,
0x4079b1d7a9fb7e47f63a04549aa640f84d2fe0,
0x407617db0e682c11797a8a0b17c586e6c38b6185038b0ca8aff6c21aed5787e12c77b08852b07d21fa296a740eb11ab8c2b712a6ef2c0a0ec001d0c0864122090,
0x80c963bec31a4f43e97fcb018c8fd94d3663fb1f09aa4d50,
0x45a80bd85f6c30b6239cdab0dcd7fd8853b6acec47abbb0caef77ec1f00,
0x2bb2bf61954640,
0x101d85f6c39bf8561c5b0c289746f51cbb847a2c586e6c403b111df63ef05888547ac4636241a3a124d02a38a181c76772a188b122b4c963bc7789e87d2ff84a39ee45c26e80786726db34bea743d4b223f02e0740,
0x20365b4c778cda8c028f30a3e14b24b995f4eba9cce3d4f050cbff24990,
0x101b5b7c51bea6c1aa630,
0x4072b8d60ed39992c77a1fabe63dbfa2713d30db1ac38c47147cc680250078a958947530601f09dca1e2bf55b9d624d07402e0,
0x101c2d771b9d95f7245e1a83458654140de3b40d1421dcbf98cf2937c0db4981b25b014d73c1ac19c5443c60,
0x101d86e6af98fa2e25ec39bf85617db0e282c3635871c8188468b0c2fcfb3b0e58806c4b24bb12a93d3f63311,
0x20305872a81e7ec27a25c2c1bc8fb0f6b6b3311,
0x270961f50]

def stepBlock63 : List Nat := [
0x101d8716c493f85617db0dc897b0e690de3d1731e84895d618523e05844e97ec40341ec443625d0eed5da80611731cd34fe9f6261b132a90941a2ada175644bd4c27a0,
0x203b134d8716c39b61b9fc2b0bedb24274fec3467c8752d919812586161fb5a586d7da8c7d880463057a372eeb7fcbdd5ad2a4412abd3e99287d12b8251c55c7790735f2be258def148c3eebac4260,
0x57000913faaf97028e976e982826dcbf21640,
0x10192567924626224a0ad1904bc12e4d1b3bafc5fc71cb0e0,
0x101dbf6eef8f46c8e83333e4366885cb138e778d48b3340fbac82e93cb13ab33c4c3f7b2274d9940d859378a0c8d91ce2370d058b86992e7621fc3b949ebab92a8322810,
0x233339ecda1902981356a60b24cf832364de28682c5c39c4ec6e43b538f1,
0x2030afab0eeb13cc27def6a01847359dc749a7c0f30f05d279627d25c2c1bc6e762a14f5064b4503bd164ed09b32b6496024a045d5fcbe2b0e71c0,
0x4074740301bf33bc740fa1cd3420a73d34b0c7f143de54d8574a8259ce8e0,
0x124e27a978d4cd4ef00ac6e6c5be0,
0x80ec4da25e84136fec2fb60cd5c0d1e43e0a0ac038140b2c68cb140f57a387eef5cbbadb4c97f0d628592309871d2a5220e0e899e2b5e4c6414f52793a503d801ec18b8b0065042ac5124a927408df490d8db32712c7cb6e0,
0x101c27aeecdf70621d281e61e0ba1052b4468a986cc98e2e1af9b241429274612f38e3bc3fff5aff2467d0,
0x568a6ccb0d991648b83640,
0x11990db3df7b148b77589c59a018a07c174c446c52a61e38a948d402a2806ce382b450961d2f158d2b49396d9f44fbcb7d26150,
0x14766dc2626e9f66648cbac0,
0x1b14e83143029240f70a2e29888ab05652cae1d664e25b212a1d0,
0x8a822a94cfafc9e9aa385904336a9b7062b4fcc545232055b7592f0045dfa2be249c71cb0e0,
0x80ec4da15ec2fb628d03cd1f60cd059af038140b2c19c2c1383718efdff3d77150f2f4f5629958281dee386860716b802202012558a859e250056ac54a3983092ec2152e13c529650,
0x101d89b6c55215ec2fb60cd47089e33fe89e4aeff0d61cc74d81f5b858275da4e797ceee6d2800483144a8efd29654569e20,
0x4060b05855eca4838e1609ecb0543cbbd32c10e60230634bb5995384b80852b05652cb8f8e252a1d0,
0x407626dfc2b156a4c57dbe0a227da0844fcb210655712ee130e95c92ac562fbe0011eb2928f58b375e0,
0x203a143d011ae1e7a8e15d0632c3eb591a285b0cfd98fc9cfa9b163206962e3f224ccf5d08529431cd69338820c2125b25552e8ef126ef2f11,
0x20347acb9a658ba52b52842b36d354906b0fa1d0,
0x4cf3afbc092d90713979080be0c60e1057d8ae5eb9efd9f25c14962bda327aca9e75ecdeabf50,
0x5eb9ef3864a54a3bf45c808b67c831af27c46f4a5365df31a42153c54912965f9e31cd288740,
0x101d9f57827ea0ad6e82c5f12f5142015fed87093e4e6562c10596524836f85827b18a87979def4cb31ceb162b2f11a1222d25980ea94f28b45650232c124c1,
0x203b03e82cb292415e09fa177ae6cdbc139691af70512a7974f40ea172dc42ba1683860e22d065eb0467097f36995f98ee410,
0x40667077c5a07f512ba1e25986d059b504b44870,
0x20365e97ec5a38deada319150,
0x80c2bd8ad5267d82b39817ede4d0af04fd13f5590d5e5f0b690fcf62bc63097b6b86c593c34af13eae31e94e0a304884cac59a268fbdcd32484631b7162d54cef5cf7bd96cf85c28077970a4a2094ad4f9b5120,
0x6138120076cf0,
0x20387cd59cd76f9214c2db92d03b6fe58b91a3c53e12c330704c85911566,
0x2034166de5db6f04f636e0bca172f2e5809f1dc04a8dee93478d8672c43903edfb6e63cd9350,
0x80c1c367a0b09236f00b00c1e07ab00730b26c5c287ec5cb5b25c3eb499bbfa98467aa039a5c4cb604e17843e6506bafd44cecdc3f144b539c71,
0x4073514315b6992d663bddfc9989ea6e8250a72db013b5385e1812590e00325f97430d15c0,
0xd8bb5c6bbaff79570809d39950940,
0x80cf7c68f4e18b0806005bd99bfb5c44cfd8b74649f67b62e980e83829d372c5e30f81f59ddc11549e72675e48fef3d56bff7099a083975b52edbf73ea10b92dfcfe0,
0x101ed642c0903a8c013f0d1f3cb52f864d5546c199eb7ed7c8d45b24a8b49c4df2107a0,
0xf272665f2b04bd40,
0x80c9fa039270120776ae54be65cc0c525ff3f4f26eca060c360370168b17ed6e1762f99d87534f41e3006003052f068f96689346f2ed7afe297dce7b31b44bc46b00,
0x5777080a18c45fd6fe6615f0,
0x2036a0ccc6d00ce4e970,
0x80c9fac60301c87f3f4f6305ad92fe1b9393313d12603f04039ec5173a7b4fb184c7f6a617f3aa5ae6b63800c97e5aff56a7f40,
0x203ad92f6d39393332f08069e5a06719b66e3af5fc83888b9f852a21b6a75497cbff570460,
0x80c87ff0f5d631108e04ebbb1b3ff2e0a13bfbe8bf9b80232c125f43acfcbd480b6d825b7fdc40fcb0,
0x203e485222db7bd440f609cbfdc0,
0x101d8c66b79e0304bf56369e600d5447868f16f74b2fe5c0bd503db76c92c0494c797f36fa1e36b1dd1,
0x4060c51039672000a362193754574f60c63f09b858bf6b7639dda258c75bb99a003895199983a2581758cbd7f00d93e1ac0a10d1e3788575cb4e4df80,
0x10180b3ef19d8bd43790f33e43b186a0b4bd45b7ac62b2655a36d59dea5872c6423c438909d86bebd8b7597c96d4038eb328f616d0036e20046e59421db6515b9a8aea7abb0616318a6f74de21f72722136fc5d62d01]

def stepBlock64 : List Nat := [
0xc2728c92da80754fe2004645616877e0ea7520,
0x2036ee00e03425460e8b1f73665ec3093806ccc4878d60100cc9788e9129dcb4e40,
0x80f861109b3848f3d0590c6657e47d8ca41899cbf809bba7b065a21b858cb460ac632d3cd816b9adad3479168eb67780ea65e9f8ff356c209db1,
0x49b9c11da1c2a542aac150,
0xa65479f70e92fac10230b40753a93bf22b4f17104a596530a4a8c7357369e649c62abee0,
0x363350be0400,
0xd8c66c66355caf9dd2,
0x406dbde5d6d105b7901633aef63b19cd4f10c26eb19ef4f60c21da21b85f710eb196d8d07c797f046758cfcbd480b6d825b7fdc40fcb0,
0x2031982cd781e38c1386f11a6cf0baff63455bf01d295bcc58c4add5e8093283e723ee12a78867697e726ee9e6c155ed105a2c5f21d56545751c83005a46015dc59786be49a3c63ffacc9cb1b294e7364e449cbc46b00,
0x409203c93461854bf63031777d42984704e3f040aa53d51fe50,
0x1f5600eb6f62e5e480,
0x101c4f4ae168e29c38ce8e162b50af62d99e49ec006b248b10e8f37f5c44fa4ff40cc87d8c95b3d7705f4658d24d7adf6de09deb9ef3862c2172f2e97c9f10159fc68f93508f2d9bd8d35b7b67a0794a6d8d442f9f3b2b38254f4cabeea4c62ad960,
0x1a4c9864ecb7cf3156c75f73876d51711af3f069fafe48c6cee89618f28a6df0,
0x42b118978ab5dec6b2cacb5d54ca79c1254f3bd0a631de45c11f8262526bd0e8fd99d2870ef9ed8e0,
0x44916d0be1081eb9ef3869ae2e47085d80442bfb3ecf0bc55e31e529bdc1014a81635d7ce17d7dc0394537bd070,
0x11245b4420f9ed9ebbcf9767b1b08c7de4e1f1dd9b19cd4f44f1a46009e81d42d008d590b044a959591e52cb29e59596b9c14461c49f3b44e42fa5fe333390,
0x1019078c4400e1e33059af85b6f02480e49c884adec6aa1bd578576cf1dd9062f990d13fa78d2abeb18298043ffce1d42d0afcd81b6caa144f0984a8441adf457352f0ed42b5010120e28e0,
0x120e63efb82b50a92be7a9f7a62532aa550c9f00,
0x2f716a8ec92a3d61fcb6643f82018c7dee4a8540,
0x325fdb1b6bbf28eea6b1b895c0af2e266b49af3ef28142a45c72543f18c0,
0x27b998fc87e4c953ced46bd2a559d80,
0x40663d426beec99d0aa49195824eca6620,
0x80c16bfd637d8fcb1bcebc54f0e634e115c85c1628bc2,
0x15d67b83c879bb24a8f587f3323187f2aa576ae1e0,
0x8c70df638515f6381b4a0,
0xcda537bee3d5af41f51a49f16375b50deebb541c651451312c7130155bd8572abeafa533b303915f0fecd9759daacd1e7c3d2aa50,
0x40633b3e6bfa1ac6d20b6ce048af501d0711095b84cb09eb9c31ef6df0b062881cf690a72ee4331e97c0142e45d9514e0bd9df635590644f638d6e07ee8859b840942c0ecfd158c4599caca2c63c2a4de465de3ed7f99840,
0x887da024c80f0ba78c8c5782fce551b05474a4a3,
0x4060b80e7dc781bffb35f71806122b6f9c3a86c5f25092aa518f2a8d3d2e1e5d34b1f24626cc082860b20,
0x42ca100150e21986aad9d4029002a7a0d918013744a1591,
0x407639119c0c6408b8050166bc0f00915ea039272b76cfc3cf5083827719b742db78316d57cc861bc4c23ab35fd6ffd16506313564bc5c27e7b1cad5705f6399a7cb1ce94341513629763fcb77e1d8e90c1934f90,
0x5bb9727bbd0fd650,
0x2441874ba8c6bd5ba0,
0x231c67a7f2c790caf3df73e210e6fc0,
0x56d2bbc0c6400538789812a58eb652db63a5176b1d485f54f7cf63823172cb04abedc8f29ed79e930321391e31,
0x1018cc170b5db6f36e04f63a135fe5cbe16763b115fedd63550af63650,
0xd8eb50801616d04905004392a02357705f296d8156d8e945b8f058ea4ddaa7ed502040f76807890e0f254251cd3eb155fcfeed6cf288718f6df0,
0x3e8100ed1666660981b0793679597aa14d9254705034fd7f2b01,
0x84447565108b63a5b1decda4c7c6fa9107336116a9ebf597e8ae686c96ad26610da185eb4536491501400,
0x90f6b82fd203a828626c0f0b1e08c7e8acd44060,
0x3bd0304fd8d5e2ea8155b19855942f0,
0x59fda43627483c757bee3fd418dc88f88e8782c78a21c67a5953c17158f2654baf5c51dd788e816556c50d5644d8cbc3c00d8b8a682,
0x20319d8ed6c55ac3c6404b80a02e16bb36e04e6bdb38cd23f8eac8987c679767f6c6513c2c158ee40909391095b8312af06410e07d8f36f715c5bc1782e2843ca14003881b68a873f2612d8a54c38e95296f70360,
0x40606dd49811f9c2c9c98d82771704bdc827a0,
0x80f57f9e801c98d8004a771704bdc827a0,
0x10180c2b78cdcf0964e10ef71b8509f3d63d5b1ecbf73d85dbcda64b2fe27a3f09098c8c2667d293731,
0x80c66d32dd6c61245f7b8ae2df4a9f78af830d1f328d8ca681c47f1e2aeeda1e9d342c7ba84008c21d609966bd5cfedbe5cd3d520270366592db08c8225244124dcc75506218a0,
0x2030beaf40a45b40404880cf5ddda1c62b64baa4f863209a28949104d86d49bb3b8ba1]

def stepBlock65 : List Nat := [
0x407abafe2c0494e69fdadba9812cdbaf78981b90f03681,
0x40709cf763e9b0c4d865607aee162a10c4b96232075c8940,
0x406330704200585b42f841644e9ac01419a190b1e8b0f22e10f194d038b2c73805e4a963e1b1f290d727addc1ad09cef225fd63ed0789a281ff0d9deb6bb0,
0x2039a2078f8681f5bceebb0,
0x1b9ebb36e85c6d66c32afdc4c29700e0ea02501a062101a069a340531da04c0338d93d73c0,
0x406048adc939108322c7eb07529c861acabddf8094bc65b1fca8358f461a0ad32591f3180ef13d58635743a128dfc04a972b8b722588fc2c51d88bfaa7b350763aa1e1e8c2b60947a3e23bb1a0d21,
0x80da64b27ab0c6ee437f8b8ae21b23f00d62fe0,
0x80c09093b1763f594eabddf963fd5060ee2b6cef6a103c04ac8026dd0b91f3b1308eac9b961e0450f006b404945001797f1b65af8fc6cf2ee731d7f33635f29e5d80,
0x1474d5c17a582860878fa66160e56340,
0x40694b544cc85f6988c164b7de49c4fc8007def6c36621de8f827ab0c68250ae6332128c68c1c642c7fa03e3bf5e0cf0b03740b2b14dc80,
0x80d108938092c7eb64050c8efc19e21f2ead80bc3aca5fac81261561d78bb2e4d230c5cb206aee47d8656840d153014d3193026f0,
0x80dc914698292ca778a87fc4b87af96d82a9c0,
0x80c6426b08ba0763d101461e8fec7e2e70cfed24e80eadc092c7c2abddf97b079edfd8fd6c822a0cc39abf8bf5233414519f29e14b991d2d7b3349777a98a391f2c82aabc43b37a63f33640154836e91f3b8dee7a3e13008a6a663066c6cf28a02d149bd4a7abf8d15317d931b5f0,
0x80cdbb73cef6b04c16fe1e2fd35649a54c01986a68f90b2e5c152970,
0x101c03d5ad335a20dbd480c56bec83b5b25f27d3212e8940d626e1b20,
0x10187708a6f70ec1b20d680928975afe4f641dad8ba1,
0x80eb6d325c1d1270ff60eab00957d4b435d02e499c9c9eb4c835bbf067aeaf51712622504b87780497a3a129b9179e972589d72c50e00325f96c3f7ed620,
0x49380907fe2c86d389efc05f6421b212c1d2f415fb5b79d64295db8cdba47dc246d66bf8986316500f02df6f90ee707ab5e9c4d93d0,
0x101c1d2b7612d0f15c5b9f768babdfb1dad8c157a0b6ffbdb330f60966e1f503412e7d27a909884a4cf376ee0421f05958a6e43021,
0x10188d1ea70f80e048add10983fcedffa7ef8b2168b7aebed7fb21887758f67f3e7728e36072646a26e9d89f25c4a6993211,
0x10185f0520ec101f3867768118259f369944a13703118c0c56ee2c14c717e7e024b75ba7605d490a0,
0xe2f5627c1c13a2c87224dd5d727a01d01257566ef739a0fb2db70ec9cceb064c200a064e2a870fee1d266fc2723e20,
0x508176ad06dccfe36831b0261df579cea1d62a7c4df510fb2b7e6df10e0,
0x406c02941634e569d5de112fd910497b68a610db565e7352ddda5cd269622726baa160,
0x1d0e8be2b8b7339a89f830046b21ed9115eb99764390,
0x9477175c7cbf70,
0x203ad92cecfbcc43710f7de4fb68a60804a5825c1010bce6817a2e2eb369717a2b2c579d101ae8f8bf528599bc36d726b7713bbabb021,
0x6c89a82d0744a869c35ac8a2bb04e6dd6367f1b11b59f2e2612081bcf02ad3e26fc10ebdf6de02dad93dcfc31e300dbedee90,
0x20334edbc82c734b93d530809286b12edb9b75ef40e26021dcb6fc7483e212ed9e1140,
0x4063301881d8f44051878cd1174d60c8590651f99cd5ce08388d1ea70f699086fe6e43fc0890ac86a0e08404a82bc21d0f82fb224dd45915757645928e6eee020be0a466e08019dc61da2b64be4fa649dc0fd1287fc4dcc9590625d431890addc6bc5827e0af970,
0x101c96d403b88367b0744428f7b2f3d4e1e06c100ea9c9cc02b71a5630,
0xf0fefa3005facfcfcf270daca0,
0x2030eecefabdee89ce6a83c2f29812e3499fceec8ca5847bd0d954a02b921452dbdef0,
0x1019613d712e7bc87b3d05acf97c0922101850050376ea4b51457aafecef3682ebf72fe5dc3f79356c962f11da1db43206508b245c9104fea302337a7051210a9e2a48fa4fa82547a0d28eff0e924790,
0x203416b22e97c0922da21003858ad6c76a02c2bd578af5bf21fb721f0af6355b230cf976750ded91a5fbd91b5770fc7a9c3eb64b9384f27db486c684032f5d4acb75508ab2adbbabe3e02308517fa703aa5ae0,
0x9073d4f986fe4ec640fc1002b4258d3f53267a842694b2f65ceb0b857f43aaeda72beb5b57f0,
0x101b194497b30ad4af8cc2cf50f14b095f52b2e95a186a794f8497eff2c92479d4e50c0,
0x407645dadb4c164b19d91c6c55a02c4f501d10acf90cbb98fb1aad91d4b09eb9ef57c06e9a8a1895d6bcd663bc12809c2f164790df27c7e05fd2e2deced9932312f0b6083dcc104ba54c2a1b6ba9d4992c9f159e8ab063a82f24e8e5721700,
0x80ec8fb645db238d8f46c55abb85c6d9f92722159f6e0b847ee82463cbb9606312e3e6c6abdf941fb3c8f632a78b60cba345486f81a295f31907ed04de5844c179486d01456c9af7739e03a0ce23f5165fe0,
0x1098574000,
0x2038c420e1dd01c0937b86ff9d0755ff9d8c89eac8d24b91e9db9336b1,
0x40605c3bb7bc8f6df0b9de77a0ea282e45d830d338e4889e029e7c902bce115797f1b65af8fc6ceeee731d7f46935f4f8b4a0,
0x101877592277bc275da80e70c7be838ca50c59235a64b27a632d4e0deec927caa47e0f32fe0,
0xc9f1f817f3cd549d935392a4304122716cc50c89c9f00,
0x80da64ba6f01c9eac92a1bd29a2c651242b52be7aa441326757045520,
0x2032c27ae70c7bf561dd4dc006301c09002af2818a207343125fd44f515649991edbe16cfe77b9c5c8bb061a671c92349c17ad9dd933a8af3844f8a9eafe9eade0b4aafc15a9396b5f87cca8a24df4c69f8980a8fcf020,
0x1dcf3b67f64658d20,
0x4076471b22ed8f4510b1c20381258ad475887bcd648131e1dd4dec6ab9dec92289d9a199ad7d9274839ea7cddf9070747b30ad4f959286b64be4e4f46401012229010036f68ffe508d4e38ee6c5be0]

def stepBlock66 : List Nat := [
0x101ccc96f38a6062d20e1a200,
0x10180b07f0eed5d1b2ed1cd290f5483b31939112c21942b89362dafb6fcdd4dae8a6bac953749272ddcecfef792a24df5a3a1b43b4537439fd61916f9f8440f440ab4ce7c890,
0x10de94d55a20d29bef842b8a114a9b2021,
0x101a07bdeabf843e4487e2670,
0x2d1ccf075aeb8b0a34aafde5592c4c3c9840b3517b77d92d6dbc0515b26b37c01e531e6aeec8f767f86edf5140,
0x80c759c609d760ddb7c6d9f80b73e49920919f71e4dcfbb8416c73725a58e1fd5e4352d9a1cc0fe9d41cb09ebd92b401113b3c5e521b3700271601cd12a5861a7a74764b9530dceaf8c656be039a1bdb26b27c9c41a40f4df190,
0x4758378dc6670160fe39494b19070ee32272c2a19a7656c83f1726b2d865fd31619444c79cd4eabf5aa106004e1789649d0c0f9313e910,
0x4063ad64bde7c0169992dc79373ee5b067c9696387f2bca0f64c12aa2c20eec647b55bd4c0f72d8d39aba204eba4178254f948b29d0e4edfe4dcd198b22f3ce6ef0,
0x101d0c26b25f6b8700bfecdfafdc9dbfcd3d569b9a39fce98b3ce24b1,
0x2039150b0ba58c8f68f02768c3a9837b54f6de4965f57ce68078a959327d3f572ea0462ff23c25d3006681a9c96d2c77664472abeb501d00ba2c8b58eb1b68e2828ad8de78b648023e925b8a4a8f40d15d874bff24990,
0x406f5c33b24080c39712e67cfbb844b475378b6096bd39f741c74a07d93346e1cf5327520e1d8fd5eff96c83f1359e11a7b0618b5037424b530dc1e7303b5b5825ea2f900f152abf278b3819f15747fc0,
0x80dcfd3f9121c18b2cd8172b703a2af0,
0x20311e8dcbb89b84726f16c6c7b8eed9b103e8f605d9d0793a63abffbbc46a603702bc7b53439a2ea2c001e4a9f4964d52aa86e28562670740fc02ed4f3a05ace35d7628b81641c7a0146820f3,
0x80c87cf817da733258ef1c7499f12e4dcfbb842e63eec9b364d10eed5d1b0616bd1cd34f23cb254a9849d4838557fab64a43d60cbd4370b040,
0x4070bf0c997aeb36b20743c91aaa45755635868c9936ea1d4c06ee48f7e77260,
0x101cc629074590ae2d7db70981aedcf7bda3b5559385a788f46fb1d3ebba37e9039570,
0x80f4b9abab5a6f8ae06b93e9b023bf59cc55db25a81edb8341,
0x2887111e8dc9bb8404726f3b67a76c7b8fb344f2754e9dd163f809d027cb274b14e42b1339a603a07e04b01735858637bc7e12f7edfb6e63cd92d0,
0x10186146b30a87888c3d5f69ecbc260de205ea87468c9f7655a07b6f014d6c968d618f21e6df6d60,
0x40764f12ba68eb4537c2c8130d5487586468c937eab0,
0x6c98a02d62ad33ee5c4bd93749b9f770808e4de2d8f4ea96cc6d76e304e18575cfbd9d071d281e5cd81ec9ca0a0dc05804a964ed69e5ffa7c6e0237574bf64f586dad8c00aefee74a5cb196a6489664f2d7e514cf6b6976ec8d44549169b25adf194e207a0,
0xc6d76cfe0cb3bef78da0f7d0b24bb96078e9027405b7ec22f5336650,
0x101e09c8ec87d2ecdb14c08dc80b20,
0x203bdc57612d0f09e0bdb11427d4593f42fccc963445541d043d8303a503cc3d6e655d97fc84c641c349e67feeca0342c4d4104d802c86c87bcc1b413,
0x19070c9d2d9757502784230092c5c0,
0x2035cee9f74de33f65090acb1a980dc15508ce684f957d2e0af2e8165b5b2c4461b398b84e412542cf08d75e9cba8683312,
0x119f82827fac91aaca1b2dc503e53fa746ec34003ff75cc16142c460d758b8124688d94cbcc1e4f424087b3b22360,
0x63584f817ae41e01df4b6f4c08ba9a79a74a76412524110,
0x20301803e53e38cfe076896ae340c8803e973f7a3c18068a86962a167620eed74e59afc344ab0e821e5d0e8f8594541500495d9839bfdc865e7140d8a365527344c18494a285669c5da60cf7b683,
0x406aec090134c1dbf80c26f59434839f79070a52c64eb723e724642c802c92edd34ecec7a19f807726a9208d2e0494b12cd35d42d58a6bf3820693aadc09a3cd28a10,
0x407358031cf83312ec3c6682fb4e664b0387db57ef83eeb98081651169f4d9464b6137a5a3a3e1fe4c80158d1090540ee5540c9ab142d830b955012b28ebf62981cd52e4b135d42d6bf6ff2af4765150,
0x501373ddfb1a89a51f5a8fa1b5e89c58947ec80c6b64f4993b871023560f20a9821eac85538a46420f41a4df190,
0x101c5ab6efa53763f0dfb2f0691352ad9c0590d192d941303fd0e95015d2,
0xe45427d4a24a3e26fcb292b4766c6ac82ab29482f816e8f01b95efb6ed93d80a698f4df6df6aef760,
0x20384e25f9f2c9f38b19b973ee028c3c66a6b08b8640951e22db9728afd35040866e86b04559416ca4363f536e5d82771c6c4c37bc6d66a76a19df5287c297137823804a0791819f6e7056207002594b467f590b062e49b96029bb396bedb9396e7bde7c4d1dbf1ab19c20ab63a071feabb800,
0x4ed1d88ed9cbc31d2999e6ad3fe1a00ccba21f0,
0x80eca63cf964c561f0319a9ac22ef6e20e1fcf51e22db837b8f04053f537f003ea5c5dfed91258ab73325fc772792a1a077a080a166bad7e55d94d5cb1d283b4027c3363918c64e7b596eeb2f0,
0x40617c1675f7fed062519cd40509618b9cc439181fe638a9ad91dcbcb41750,
0x203818cd137d5e3365d6e664b20e1ff879ea05332974c6a4ab4cb93d94f417b9644a2ae1da7eced80d82001016a0aed06044dc3680c448588142cc6d91a05d43f490a2786bc0,
0x126fc5cce6b2a515c5bcf584a12832a06db5d979771c40820,
0x1b1ee790a4dafae40,
0xaf0d5784a3895c8c353c5998e4c2965fa9c604b6006d631b4754a0cc9ed1,
0x101f7c3f7807ad953498193977a128cef3009083478edf72d3795f1,
0x40633b27cbefe7cb29ca5d00a40c66a6b09bb2f8787f24c20e7a86350bdd77f65410cecfe77c7c09f6b3be39811aa3ea387893cdf8c040807ac9857f627c35aca920c96545bceb2a8d379352c55e66ec2100ea8e90601cb6f749f7213366d563137c5e2642277977974feac7cae40,
0x658fa8a4a219302ae40,
0x80d57cf7b4a38d193eec514ab3ee94d2b5f42648c6cdab751,
0x219e36a41598cd5f8f526f54742b61669372c8f864082009655966c29e5d8b2aec9e76ca52cde982a0,
0x294cd6ff6529d2082a0]

def stepBlock67 : List Nat := [
0x2037de0cf3b8db5635708ab2b0c03d64c3b399d9c4c0d9b5298b2b2a032af3a828edae5141d0fecbf0918abafc6bf0f915d829e66c963eb1f660162c465ae40,
0x18db18595a62be872845f5481b0b24617533ee1851,
0x3c5c33c6d20a209e166dddf1a95f180d026008100f5930a9184bbf6ca92d1dab2cada33c4f9d7a1046a8d2164937294736e75e48ca7c0af6164990182a004b294b241,
0x51393fb072aa1b864ecbd27520e16cafd9a250b04936062e2811182581,
0x27dc6628dabecaeb80cabc810a3a0ae247de44adcd3dbbea702487d3e58d11d42352813b20d00fd7a1493e31015819c9f9a98ca88795909aec7d5ba2a25d490a0,
0x8fe7e7b5ad262720,
0x3321524a2a2b2bec6c5e7a166c008218a90ac045d45ba0,
0x46789f3ae33339eb9726e9d02c03082c9657916ec248bef61c5bbcefc6c8b0d05df6b945551599b2c0822187b5a7fd3a64ffb6c0a160,
0x101b304a945716f7b61091d8cc187228010688aaa8582f90e13560c0630b24f2487e4d936508d42d80ba81043889fe42997987760817a9252461ed1,
0x4063edcfd888e606d0668a5c38b9417dee58488cbd50041a2632c85f25874436f4103061da09b9b01552253650208d108d42ba8c35214125d9cd78d3cd9b524a48c0,
0x101b57f1e3ec128210341a3a161883beb2c69812d416b90101938740c90d13963711,
0x294a968e8f014164794cda77c23516c045020508b4ad83a04fb960d13711,
0x12aa1b4a1672c6c01a27680e80400,
0x2c9ecb325cc310159b5c6811d00fa0bd20803c7d7688cc3fed82f96a9c0,
0x2abc17b2c66e5cfbaae13728e6affbb2c8d96561b1a605659d452244fae5192209d943205d40e890a4886bc3be27849494e692540b55a74ad3c12524113b2a1493f38b5daf3d510,
0x80df78cf9f2c9f2335653965d9557a19cb9f726e320c3e0602845dabc952cae333258efb2c2d9626cb43a056575f401640,
0x90c37f286d200,
0x30b8d80fbdbe0645f8176494aaf02dd5549c2eaa41,
0x5d6d5d878c8290562384c05983ca6a4aa84548a3875913ac4adc8590e2ba84403df6aacb5a159b5d1d2069a7513d514066cda8ce39e3681,
0x203ae40c050e6b0d7674e76802770580e1810af60e1750f706e8a502293b2220c3854da88f5d4d640,
0x406320d5dd633433a9c9609836757aa9361ef596a41781a596c6cb6a3ec0c410473103d0199b0ea0a7b6baec596b5da26a4afd3526425e5f86beab0,
0x251deb129bd89269b9751195507ffaa0410f7fae440c84d5d45ba0,
0xa2205eb814110b31b1c946b895565bd6f50de70569194f8132f2d337c74220861b2adf07b9430ffb800b2dbeebc6c09372a8116f1,
0x21344309fd83a2206c498834e8ed026ec50c104cbdfb0b26ca064ebc1ff26a59372a1d48765409b012c3732,
0x2191175b38fb2720640,
0x2e5c6688b9878c80cfe323b524ddab898596e6561aeb19e27cebeff26c2e2c0667818458c6e5fb2e0d9717c0acb7b29bd816ad571769ab0d97242b3e691d16306f8739751,
0x250d15210b2036c080,
0x20372f65cd26e3319a819170c87c645761245f7b75b67950e89811e7cf3bf4175d226c956ed9744860101f3987d9011824a817aa4a3a62462fc3572ae1ba2d7d6cb305c104c74d18a0,
0x10149ac8191730f19072e7dc6713590d8254ee21306cf2b0db2eab47a9c276f7b509b08b5658e97a20748049afab3f86e505579cf896c9bf140bb21fb1aff15264f028fc0,
0x13b44483b66c22460,
0x12201ecb585d465eb7529edc040,
0x1b2ee9da0c73b6176817a8322c60e70,
0x8ce2ba2f20e1fe312371df83798d38f55f65e18e40bae3807bfeecbca5df6b89fda020ec8c7cf29ed1180,
0x1bec8e408c76ce13ba85e58fec5d9f111281926ac2a1039ee19632a7c0bd56e429e90df93000,
0x101cefdaf21165dd448dbe37e7680407e9a84071f7484dfcb0,
0x80c6418780a0cd40c8b8fb8cc1781e3b53f191d598eec8983679586b0b13c46556a4acb6cbb3f74d321b2f4d4973834e262742634e3f9bc7205d6a39fb542868cd97b522bb65f12ee1043deb91868880c097506d35927872aa558500,
0x1000ae461ad00ece9a68d2160e2940da7421817405b6466865695118538a2,
0x406fdd10c20a037965dd3982fe57478c9e8f546006b01878c9a3e61c023c5cbb2fcb279602cef43a4bf17517fd6a6f6c38f1f3060,
0x16c23602ba2224f40,
0x10006ced07931a76e84e3b4de4bec90e76d65fd03647418f660126ea9f1e3db863ab4d774c61b454030295ab6c0,
0x11b24c626e3ab4d4fb860,
0x20305ba842705a0eb12d6ce27a3871859218d4f23d795951b7d987ecc1366057ae70ca402e45749f0a8068f918fcb4486c2dae754ae4a71f5664dfcad20cfe392ee368ea514501c40,
0x471030186b4024aabdadd9c3ddcb6b8397dcc55b2d491f3dc493cd32b995f7995a4594cecc7ac20,
0x167820e44694cebe76c0988ca67f9e556d8e0,
0x101c9f520441cd9855f884b1251d317e1ab957100d7e04923195b6a201daccc819eeb883,
0x2034945d05f895eabb4a2de0,
0xa90227b30c9778d2963aa7c4d759877e784b0839119f3b606c72675560,
0x5eb910b2dc11b0f3d481df9b97466ebe8a2c06cf661151664e0c55bc89ea2a1c5366210ac628cb14e60bcaf986ca6791d6bee59b2ab3e7b34d8ef9e0]

def stepBlock68 : List Nat := [
0x16e07ae442ca903cf1d62c075f4515d17a42a28b2ff59894110c3dad20dae6cd0882847de7348c7db6081b32406b2af544c9f081250c986c9df1,
0x84d06f218620fbc2847de3b7c9da04dd0313098fb6c1029195b324e6b2af58b30cf82862581,
0x2c9f3bd6f17785ca8a7dc38a6cc433f8a80d5098ce99749299dba20,
0x20319a6cb7a90367a78b3188771c492aac9f1ef3257dc054c5475e18984ecb291969224e6bf3d1661e249e60,
0x466139ae70cf5c9b97a05e0b92903ae5b95d42a59836cc52f3ecc5b4f061ddfd98d47ba0b98d53781a2df628d5c30e7daa58c8166ed42e839e4af19c4825165fe0,
0x1cc2e6f4dd4697912f32e2710ce472d2afa659ea7a08795d93a9d9bb2b13,
0x2f9c10046364253cb2a1d4220,
0x645a61223ac41d5aea99cae9dfaab28259904a11f7883891a3f0bed0a10b7d2b2d0,
0x80c75867abc162dc4dcbd1b3d98e5d62341fe3bb3bc9c3ecc1a634f3e39034f1663d81a2c6c290a683329e90a0ad75528950abbf59914bb8410e20c54c765e30929e510a9180,
0x80e13d4c4b0e1b3bcb60b922744cb0ce6e69e1d1d92e5051fb0aa6c20d64b50,
0x80c758667dc17264d9ecc925e8d1d4ca802a641909cbb57dc239c78ca6ce0bef307fa0fba870ccf02e59fda84c401981cd99361f92a3b5568a61d17ddba512af50,
0x80c80a76a4c185e26e954192e391169758f2103c5f514e1e61d9781953798c45deaaca1115c37b2f443c0368080c0384d19397c25ac3da8746987dd2faafeaf29b504698091e0,
0x20341c5fcbf65a528435c6aa75cc08597e197b821e5856503a4e30b2ae556bd244a9701f4897fab82348f5994c03894ac35252682,
0x1018cf57d0dcf965a52b284ea654015339a0c2bea5180b67cfa3eeb8f5655e82efba6f34f67868efb98c520e9b70376df0b6d6514b6f65f5b328a53145904b92529359956ccb25e8b165956aa9485a0326c8db827934f18b823084287f2b0d76a9d80,
0x69e9b70d9162cb2ad52305b284214f2b0d5569d80,
0x40633b2d2c27e7c03c35ed9c179f47dea709d7d4185bdf3c1a39b70376df0b708e8869f41c8f1312cbeb66517db6b599749284b9cc02846c17f046eae97ec9eaa4966612f4cbed54eb0874cbf0c8d1a2ff3555f642075641060,
0x10191f3e7241d6380200a1198957c7259c1a64a704b2a235825fbc4b804e455a481,
0x593ff017373517a517678e9f97ed10d72ccd20816bf58446f546c04bf30c14cea88f7974caad2b53a9b212a1d94dae091db1,
0x10508d878e5e945db394165f33e12cb336ce7680494d7eb9750f775277e456d925b87cfeca756536ac8c5eea86434c81a096996cdf74f331516d1,
0x112f5c9a01ee03dde98eb228cc309d18c75510a71c1ecc7cb0e77ef3695a64c8ca3f6543b650c551edd0,
0x20312e0b7501982858cbf9e3599c665424ec61e0b9253a6599d5ab993e773468c3725b0207aad408d92105305c460a48d7fa30979c70c19fffb830467d0,
0x34f46c8ccf1956ab601422670365045080,
0x540a3b532b0d66b8b603ef437264c2a874b7d30c1ac60,
0x4060a1d4888598d812e33dfe75ae5a4bff45367d19e3599e42686ba9e34861bfb0708853cea7fea698a48368860f7666164e9f667dc96b442f4cbe6b8100508574301bf0ee5204db3409a604b2a235825fbc4b804e4559df1,
0x84d10c3073b689420786b829117f3b9b372d0602f524e1aee4e7618424a0958684b2581,
0x1376b334c873c60,
0x35bfec0c3fb50df7997f53acb99982f7d3c4b2d12cd1b6b446f586c0f544ce97c3ebf3cfe09e1df0727a47b2d2602536a4a53a8698a9812d31494a05407edca634b743a2e995a2bb29d50,
0x406d9e2e91d24caa0b75a5735f66b8009669193ff5c7bb143a90df3adcbbf4cd09e65a22b290f7f3ec92dc49c3653ab084d4450,
0x5f677c1aaf2655cb4c9e984ca504a755fb72ba6596e0,
0x6525bf01bf0bcbd8a496ecb4a664a00,
0x158cbeca74c96b8690fb5533478d036d19c73c0,
0x6bb8000342a228ce7f3a1e01b59a646f873d9a86525bf00b05669d5e5e82315d4a7b65b85a25be2dacd4c9a66b19ca506d565a6df8a431e27eab6755edb092,
0x8562aff9aa7e816a8df2c60e70,
0x49b80e17a517abeeb33e78eadf578cf2f8791ae20714123d94462cd1231d6695629ca572674be1f5f9e7f35c2cd536b34c096b352d9a658632c5711be8172ca4b473ac634f1,
0x17a66ae1ef0dc96c00,
0x20319d96979f00f0d7d9995b382de7ca9137d5e65c536e06edbe1609ecbeb6651a7812ee5c3bd9a15482b66ad16482e6c8db87591b358ba61251874fe431fd5a75667d0,
0x121860f3286ec7681c3ed9498ccbca8069812c961871d93,
0x267cc2a112c2822048ba3b27db1449fa940cca1bb11f61f6ca28e4c665e54034c0960,
0x366bd24a74c6a885c1be3ab49591,
0x16a87a660a10c3fe0,
0x12e6a9409ff4ca0d961f0,
0x179e4dc66e5ecd72d9ecd8284963ecd8ae9825966a934c096540b364fdf10cb86beebec62a9496ecb4ef3871,
0x4075281446e5ef9cc95c7caba6f0,
0x101e5d48b1784c24673933b3155332cda22597992bc2b1a842bfd2b52a15768040807af2f26064a4de55cbfbfa2,
0x8410317a744e4f957cd5d0fdd313304b111acda251dcacabe418d30258ecc122,
0x2034621dcaaeaa858083b36c8ceb924f8f76282083b281ac94302864566b6c95f2b4450a88bfc9f06b298cb88a630a2c416d1,
0x80ecd9a33462e8aaaf0cf179e4dc4bcaeb6549b396028b25508a2aa2e645d66d4ed88c8d94f7966d5b36ea7f60e104cbd71cd309f025a419ac395b7e95f9570,
0x101bf6348c04194d903b251570]

def stepBlock69 : List Nat := [
0x80ecb4a3303ce7c35f66b505b673ee13ba869c4b8e160ddb79b702768f81da65365f546e23ea397722c3b61b55af3d8179d2cdc2883918253fd10661d5e0e13dd0ce1250f50462d9be2b82e2b372a811a604b3586fd36044abab22071060,
0x11b41923021ef1e3d0,
0x101d9696cdd2330b403ce7c35e0b85b8c1bb6f36e04f65f5b328ecf8713dcbf1804744d32a35d77d987e23acc121ac37c73089080c750bfc2612b4ede5b6c1122d9bb5da043cb30694686c4040089891f38ba67bbf70a7f2f4cc0,
0x39df3ea07a071ed1,
0x2c755f453c040e0,
0x2038c56cf7329e4cfb3729f65c9b175fd787e6a7718661acb116cdf2468a5fe2947bcb2eb1,
0xc6789e039c3d347e3ad476fee6118ed0c77b37eb0aa44f9038f00741542,
0x10189f3f60361e013d50772c097c6ef15eabe05aaadccf19b2fc0,
0x47594b074a863223c3a363f93398463b4366fd0,
0x80ccf88f46fae96709b8fb1e239a27d67053c0f8072c097553a44614bf133e6c3f00235396e1,
0x729aa220facf22f8ae5b99f12aa41,
0x2031d633e5dc57c15c47a37a8fae9ca195c3e90c0dd8f11cd8706c776cd8b5e25b2f2d811b380d9c355db28983e6793a51e44e7dd070c2818053d9c453705794e2c06212bfc9c51ee5b97960,
0xb633e14a4c7e6300c39e9e373331a48bf8973531,
0x13eec49fa527581e41c3d5f6c9359fd2176b406dc900,
0xc7f2aa85c9602cb036ce32fb0,
0x40663c070cbca390a1ec3f6761c30a7d89b28f7c571e15358356370c6d247b9912eadf497f0,
0x406a1cda7ab1fa93a7f74d30370008cea789ca653c882ecf38f303fc502105d24fba6c0adff2c51b1cf95744df002ce15a1,
0x85006f218042cce6bc058cbcbae903ccf8dc59ca6ce3a63ece434a0a1fe66154d1672551e882ab2ab60,
0x37057d41855fda7ddd46e32fee60,
0x4c7d170587ec27a0,
0x80fc9ac9f34f523cae0,
0x10180b10fb39a98733e4382e3a565841c1d1d5c568c82ce732782381f632bf27449d045d978a2a961ed7e79f38e5872491,
0xcef45ce65ea27ae132eca5722b1a2352fe1b2e6757dfc915c89717f0,
0x40602d673d12e67cfbb97708968e96c3ee838e93191ed4ed58d9788ec9ba2bca34d94fb9ace822505d5b85db0c1d94dcbfe52a69ed291b85a05f86719b0,
0x40625dfe9469b298eee7d9cb42f9561,
0x80eaf97a04d0dc097016b3a4be948385fc032742366a58eeae39358da22144a1358dfa9de6963a35013d4740cd0,
0x2030163ee6dc6e333d9d3641c2e7a981f2781f977c33e262d337fc79c57459c0,
0x80c05acea225c6e23f95506fcce67e94347c5d4b017e65e8fb7c2f4f6749180cccae88ea617f4dccf12e4d26920,
0x40663cbd2ceab67491881195f0,
0x10180b59d1733d9d6607c9e5df11d9376ce9323cae0,
0x4066de0b857f140de65d920e53fc0b15a8bc1,
0x5af9bf7140c5a4422b30b5218e40664121fab8e60b3fff7149b88ba2,
0x4070b9909f676531c7e3a23902e948630b58a2c9161fff62f61,
0x80fe71a7db03e3f897ff425b47832a1d6e660bb6696885917f8234df5275dd9da6818a99112310,
0x40799c4bcae3583c1940f5f46af9f65d8b34c13967611b48fed019d1e7dc11babc214bbf6cedaa3298503ada64ee220f90fc7fc52a57469459c0,
0x80d4653a58e85026b31d7570,
0x112e1887dcfd2246237540cd0,
0x2c1f52aa22867dc23937acef3c6491c2792a15d3804a596604208d23d665300e252efd0,
0x20312e7dda7677515268f1b0986aa65f677d0741ac02e43c3ac6d648ed3ecef37fd4363ad020,
0x20369897b3c099f8dd7b74322580a1309b47ef8466010741803f81ac6d64d243c0,
0x80c9799e571a134c1c4bbe95075513cee371a567714a6e98fabe5e81a4114131674966aece8885b3c29b72f0af6ea8d8ba6ca666010a03f84d299eeb7946468610688c06977c2772896abe9d65ccbf552a614f0671eb5134e8a8baf6a5653214550c7f20,
0x1e7cce00,
0x4c7d1713e0582340,
0x927297978d42c32f00e6cac65be0,
0x10189725c2721f8c48ca773ce5b2bacf2265d944429879f96cabc694874acb3c52679077579a615a5268bcac691a3a796214e3961cbf92b858032967956de2540465c8fa4b32c7c712b6e0,
0x4067dcb61c225a3b053d4de71e4b6274bee77a61321591b4be8ad2dc507461fd5ed106b0119ac10f0bfbfa0973d16fe14ec9f2de49a7d8e300171d62470c41baa1ab5156713a6093d1389be42a42955d5a7b6bd5b5abe36fa491,
0x4b625a3a359e8405d3f650eed7c759e9fab9c887dfa4723689c4b97762a0311ffa4f44c246ea73b9906865acb38998a4ab5161d25b8ad15d0,
0x4f61905b010d67a107455f2da59809faac8f52c119ae3aba5f0]

def stepBlock70 : List Nat := [
0x4072c050c875e4b2d88d84c6300a959e9546c5ca74b1d8f432ec89426b3d17a77f427c4d073eec8f4c04b6955783a0d648335824f4743a10656530e88acd15dd9296e2a491,
0x20312f675da104dbf25d9e256f99f8dceecf325b133dfe43a503e768c389f32fabe131679db3d4bfd5cf0,
0x40602c25ecf5b19f6603811dfdde3195d230,
0x80c4b90fc60a7679130e3a4c7c3a3712c0a69a07cbb54f97057a0,
0x80007805625734f0744bfd5c118bff8faae03f2780b8418eb20f91e1f21,
0x10190e34900a647907c4195902e3f7bff350f780,
0x10180fa6007cf1ebe481cbfaac11ae03aba5f0,
0x203b3d8d9ed61390c4b84738f4de2d806a708658befb31d2cee0f08d69da13e30ed3d97cc0873daafb6b2ea94a61e4ff35b374eec0c8ba2cf7367bdb3e0a4709e2a4758e0005c08d2055b32d9c0,
0x10180f02ef0e3dfa136d0772d63cabc46be4bf700d70abf784e429694e2fab380,
0x40757e8bb4dd4878353300790364ed09f20a241f6d71f4d7ce8e065e07db24abe19091915b1e0a1020193a392cf92a3299cf19126b26840d3881,
0xc0f93c9a682e6be89adc192f3907bc1832e903ac7149bb1592,
0x4063312e6bdb3d9f35701bc0c39250e928ca6e3ab991dae408c149297d184c8e383f0bf0fffd51aaecfa353c6108223c7a2144bd8f81a11f855d27b09d20,
0x40625ecf8b67b175a9f7f0b121c634f21dcb9ec30812d59f56458bc12ba0ba674bf57e8ba821e90790360cf3e747019171f77229af7902680f3ca02e6be0,
0x144e01e8542a549c21b409adb3ffa150d97d2c3b92035c1e511e25f1fed7c30005cee5204d0,
0x299e50d2a08cc895085be1d40,
0x80e29c238c69dfc1d63de56906d53f2b6d90e6dd1072f9ca486bd0b2cfbaa3298940502687a74d639e08080269e48cfd5ffcfe5cd967e14dc6c052a60c694370b040,
0x2035194c2818ea4ee3d5c3f16c93594a9830e79a50dc200ac11fa99caa02,
0x108812460e1e409c03c3112f9b54d449c24549ae2cfbb4b42ccfefdad68680299f4f6d6924d20,
0x10c43ef67edeaec74375a05430,
0x80f57615202eb3f8a4744bc9d635b32f0,
0x197e4017a85d1400c02960c6748b85b28daec3f97d0bb52f94580aac16d1d40,
0x40710a9b3fc84278f9521265f2a602ff49dfa811b3ff573fc085c25fd1ab25c01161556de86ffbb30ca679ef1,
0x7338792da54fb8353670f068ed3d5dacffb67f1b3fa80f09f204d15298070091e0460,
0xc27b3ecd9ec44b82166721808809a3eec1db3c0fb3f283507834fb3f4bfd6ec0cad00357d49122bb67710,
0x101897b3ecd9ec63f8446676fe3de2e8322580afbb402f8c3633e126ca7f3180acd28504fe3431e94cf12e4d26920,
0x2fb8fe28973e13490c02693434cf0,
0x101f4f6efe30d9d3759a59fc3d2b406d5b55923229ee5a19fd251d230158ca98ee4f702bdce19ae2b7cfe521450,
0x40767b112f67d9b40486f60e11199dbf9b744ea50864088640ff18f994c764682dd681131fed4d18ccf99a6686b0299e4c9bc4a48e708ec6c86f51713b0a809eaeaea0,
0x101eaf09a4fe14022053ddbfd38f1,
0x6d02a4ded03367b50,
0xa12056417faf66a998c6d175005b88ac45677e0,
0x58722478efd438ac5000,
0x65a06ea2b28675b98b4cb41fe0,
0x86225fb414c87d5613c62f48e777e6428ac500456ee1459c51f0,
0x109e0f8b04abcdede8c34fbf1680,
0x1dda5e5a0860ba574af34ca2f682db400,
0x97476539b8fa02650,
0x6d0731499685d024d2dcbcbd98d6c8a75800ac84c149b386744d1ad853ed1,
0x46ea87169683d0b86c24bd149475001e1,
0x321f558f297a62c84e7c24cb3cd65d456700082d878cffad0,
0x6391340a99f97f9aaeb2575b29915fde24cd86d2e8fd0cb48a40,
0x115f2bdee2d082a9931490,
0x2034ae82ed88a1f5633e2211bac3e92fd5fa2f245501c61b2f2469fcfce108f3f5c22fa440045a0c4312d06b1b250324426c3e1bd06028d3052ef7693390e73feb422b6d0710dd7351a85a126d09a159228d98c6f504ec2cf4b70932481,
0xa121b74ae82ecb7fa25a4bf57d13842314e533da1453bf8f62211037a7bc5e32cea0564af0,
0x21800646f42208b65d42259cbc7c42a52ff4f2febcfd7bc62eccc304ba2751338934af5566068afce67619d2a4236bac16d0,
0x559caf04fc6d07c0,
0x83e247c922ba2846d68a07f9afef0,
0x80c002afd172f478e80033658795a07421235a7699a8a09051d6cbe2e891ad0b2fbdda7793e757170b4b142ac6fa0713c5aa500a1a2b76de2d0c31cadc28240d92a3f6825456b388e477e94e18a4e4bc40]

def stepBlock71 : List Nat := [
0xeed3be3f8fe37df9e4fbaaf459210b949c2d20df16dca90230d3e7591080cadaf56e05f86587f2431c1cae40663921fab8e6473fff71485d3712,
0x4d911d8de9b0276133aab3ea1,
0x80c3982e1f79260cd71686d52426425e5f86beab0,
0x2032886464bf0842ba90b438bff44d6c4645c816cb2ba53b06ea92300,
0x1b40ebfd0ced02a25dcbb6775b2ed0324b56855952b432bcf30eb80de0b0db34ccbd24aa8ee320eefb13c38e98c79568698860c0988885484103140f66c82eb43aaef2f3f7d3e4817441f64c18498b3624bcbeb95240,
0xb1717d38f60f70,
0x80cc3ae03786cd0fc367128592665ed477190777462644d08e85dea4ca48d96963bccd323b36e408b60d0de8795b687d57484259ca906943840adc4ec2955750bf75772943204371beb762,
0x28349adea873cb41ca4d3cd64f9fd0d2d92b7c17e8e452a2d06940,
0xca13f70f7e52c44b43ec0d6950df6e617e8348649550adc32646a4257d9464147b775698637d2,
0x80c4b82c4a164896a2aad102c7145de3befd62d10a4214d089d5142aff97f452ab44486e0647a710c4d0e9ea985fe47a51d2e153a955e603dc2cca63db520e2498d1ffd0,
0x1018ad8e16492ba3f8b4fcfb4bf3bc1587a48ad2bc4ba0d27537f1531fd0ed0b82,
0x80c56000a24910c6725b42c1a385e75a82e8d50e0331ea511a45645f681d03ed929de07d6b8e96635aa7cd44564629c164e8a52132b298f6ecf33150c21,
0x1dfc7a24ee6b2d560d26900,
0x8af95f68957b854c0,
0x651d374cefd8243d9e150c81b9aeae0,
0x80ed0f2e5c9684bda07467681505a8d8ba6ca63bb9ef3ed0339e5320c41139d2625925ec742488118008338b446a1225728782e97cc8a8bda264679fd154b36891aea882374ac4330562a5a2778c920b512631b68a13fe45610c5b86e60,
0xc535815c547b48f0,
0x40768a5b40e8cd5b89705b67c9b452da09278c18f140b2c15f5de46c5ca638e5b9e61df872bbd95d139d2625928e257fcac62655e368a952a8cf07d34c9b8c75552681f2ed1a553e5c042b0e87b30fcf141a319a7c299322c556511edd0,
0x1b456da0544b80b137668f188f00,
0x1070bba72b2b2fa70c3696eef5d44717010ac3272,
0x111a0fe499c3e8643b6c6635d7471f0bddcaa96a7310c3eb63b93d3d393262c1f968b580e4f564750,
0x80fff88d09d957bf934357f95e6ccfc2666daa693fa42e155abb6b973e250,
0x20311a0fe499c3c83a002ec3b947234d94dc780d42f772a83785f25a8c50c868101f917a2d78169fd3ed17319cc98b423fad17a82c0e1b682bccbdcaf3dcc6711b99b2fc0,
0x6c600457d1e1a82d22399cafe280f2cc5f4f31c90,
0x80d10a0391a7cda18f69d6e3e9e5ceb33d34142041a22b5a5e33b681933502001,
0x101d0756d162337de67c861fc93083b8f2ee1bfc62469b2980d67959cc4202d182d3c4672d3b4345fab46297f9df68c9420070046bbaeaecbd2fcb756ef2b29d7433e420a98cf9b3263382d00,
0xe7b5dd67732f2460,
0x407232980d0404015a345a7bf50381ed7ff2bd4077f2a9ff3e6c9a2ecd18683b1f0,
0x29dd72cf9d5b1ce2018410a0,
0x39909a131bd3d229488bea1109703ff0a0d69e2b9a10aeae1848640b732471,
0x124ce1f188b253e5b6c03595507ca9b9802b46cd754876592da376b2323a5faca79a651f3481f531aa7b0647ff49b9c4a5172d1390,
0x80c67e3168cdb458b679194c1623441f879266ba7370df68d501a3963b4e90f7ce910438023fa8d779de230670adec7a3b1fa878863da38633cd174c9aa796826547225fa63cb684876a00,
0x2038ce95e68bb5deb20c9801bcaaa7a1015a83978749947c511ee2a5f6d00,
0x10ff189c3c931db9649b3da3a72a806a77edb3cf83e54dc9785755de19125f19eb46e8e81,
0x101a8e46bbca6330fe41e3138792628c3b706f55ec8195403521d950b07cd97180207e7eae9f68edf642ef228c543de3dbadcc3d96b03085512e43689a92a7110aeba918b283e60,
0x47b9469f9d27614dc7082893bf1f0c05ee0c4c4ccb8b664e0,
0x319a14d6e80cdf530e0b95662962fa0,
0x2bb5770f60433d7027e1cda3e4f4977b8f9e52f70,
0x80c66c58bc45df5bf373ab08f713cb588f2290432f87e48c99968f5683c8da59bb4aa1767a3d9147907e77e64aea0a86f424d878ad1facb882086055a66acb319a10,
0x80e334297cc6103018b7649c9ba621d718302e0ba0c190f97c9fa9054245851e2e800,
0x80e6203001889b9830d80ba0ab97cb5f1d20f2b96bbc9bcb11ae8bc2,
0x119eaf6587fe1f18921ebb9eec9097da4149222ea369094efbbc7ff9feba96844f1c2e35e191cf5f466192c43c6c8e7fd68b62001,
0x4f4b321779ff5a9a117513ca61a6f7028f1f73e30616c0,
0x10192d351a627ecf8768f16a3cc674ae3311ae1ee3ce28c69db8ed1bfae200336731c7584f90e76cb7e2c436901240aef3bed21b3fc551809273800aa244f61130bcb799cc1e35a4453592fe6f40c4cae44705c92f42a42842c0ae3060,
0x90615900b3ac569938138919212b2709508903ea696aee09533072aada5a7aa09,
0x1018ced19b68adb472da3c5b388d07f20fc3e311c79c518d3b73fd347e6f6b8abdf81d721e382b22d22b690179fff130919162f0cba1844cec35b46cc7310dd8332d71bd5a465974dd3102c0230170bfe15e48b8718326771f4dfcb7488025f27ea2e86014b01559d0f9a36bac16d0,
0x15e1af471e87ba0740ac0,
0x8f774314453776932b03106d24231d7912a3488451601ce681d1d9098997ddae7cc121674b0afe6b8c6faae0d28b0b66152a01]

def stepBlock72 : List Nat := [
0x1ff8b4928cc6113beee9bcc751aac21cfb2cc84c55558f648b057e06e0d51f0,
0x80d96ff4635cd1e103309f6929aeef3e27a570b4b24006c7a55f469d6542eef1fe1f940fae269cade54f65cb4582bf03537d1f642c1a0,
0x31d1cacc34dee051642296c1a2fa0,
0x101c6789eeb849d710e003cbb498c6d61d12f42c42a0,
0xa5f0cdfea0bd77b496b8fe68026b1283875a9f4852be7daec3e1ec09cfb82f087d2bed26a158f3dc098e18987097bf1f0,
0x4ec0bb8f7b580a2a4818410a0,
0x1b586d8955247991ec428c43de0198a5a0b8be9afe0d2c517f1,
0x4d7cf650d5a50696cd15a9ecc485889f0690a9628c41af83345ea5f6b712,
0x92d6ccbb8da0f7450b580,
0x4077dc0294fbacc3b6ba3eda09c1ec2f041cfb81d171d2bd7e2e415769450,
0x4449310871b07c41a613f785c1a83fff780,
0x407691d7fab43cb2c02c6658470c7bdebe6d76eb7a5f6160133f55a4e5a7ae795214af9ed293d1d16ad29ae3cb601aa5b1b41f3bae89450f6a4c33dae91fe1b695125409f3a02f009cfb9526a07c5f840eab0,
0x80fa18302368b469da6e11c40e4208ab195aa2aa423024c4510a96328960267986cf2b2ab2fc1357475f76dee48c3581eb1ecc14945a674b8cb0a0,
0x11127e06d1f4c4c1aa1a58a0,
0x28b0528282e7a66bf695d74c07c12c92420e5148a07f86fef0,
0x1018ced23b68ad7fa3df6955059614d73867af9b55bf57bbf65a5f05e6161ec4e9faad27369594efbb1c493f2555c309721ee757199270b49d5a645156054d0795d640e98db3a6f0b0f648b0596e8b5696198ec79d1849ae10af9ea480,
0xada7663d1a879bcb77e07b21340,
0x557ea990fc3d07c0,
0x71feec66f5969692820,
0x4070b5501e7e6a3472c2a26d6298198f30774a1ead91d91bbfcc16f545dcdc57fa0e71033d745eea646d848af40c3a6ebdfbf8782f3b29c3ad2e39d02c1d1f4fb6e3ed1,
0x9bd37c3f05c569f4c9ae747653ed1,
0x20304ed5eadecdd23368a0be8ecebe7b5b4118af8be70923d5aeeeded2dbf3dd7a5bda5c5ec8a21f72a55d1b45a34ef6931fc662525586a0b9d69750b8b4bc8b038770f48af777843981ea8b4c149b8c674b0a0,
0xd9ba59624cefd71f3cfed2fb2fec5bbbb0,
0x11e820c074a0eabe4c2179548ab82539f9667674200,
0x208c5f08411bc2bfb3b1f55e31e83b2841226208341f0,
0xa550ad5079ea63f1fe54822b211,
0x1b374a5f3f55a607b604c69d73cbd1ed30bab04e06e1787997fb4c4c07b4c6cd44982ccb3131067994070957aeb0af0,
0x124e80f24c019351441992eb3984f7a0ae4280,
0x203d58270370bc17f65060438e49ce0036995e5b6f0230382078dedb04c83d8837cf7028cc21a87ef0,
0x80db7811a5eb2bce94c8f5c07c7e440eb29cbfdc0,
0x3db34f09d2f866437ea6cf7dd6f8875a66449b5e8188dc72fb95f9e89dc124bb8a2a94c6c4ab8bff3f0948fe2da676038064da142e38fcc234a1,
0x1b4b2da2b7c6066ff55becfcd72c23867ae7bdb3a6005e6165e85a64633c4f0b45c463b4aafb24b4d0b2e8d3b8ff7604962ddd9f69690,
0x6640dccbf1db09223afb60289267d4f22e50,
0x101c670b4b472c9236347a0b326b187ae7bdae2264874cfb3d365e9ac7f35c63d855024aad08b49d9535aa8871a996483b69a991be9a7a2a88383f912720e3b25ec0a7552648798cf7f74ce0,
0xabd407234a9ea7893da78ab4c6caf55283e7040,
0x1018ced34b68b1b48e82c87d7791a6ca63bb9f5be6bbd73de72d69ad592a04380b4d8ecf0702f8cf6bba15f9ddbb11bc17cf9d22195944aa92c0a0f9c10612a788547b1532a922931f43bbbc6b0d4ede24324382ccac2652133cd1edd62a0,
0x42b2631b9053b0c55d5d7dd0c810,
0x6b0a6233b2dbbcc55c3d7ddd5d0c810,
0x40705c1722c5e1ff0645cd1e1099c610679a413387091697922c70c157185c504d4686bcaad1aeab4deda6e428a1903769d5cecdc3d2901ddeb36b340,
0x4ec0bb8510f70,
0xcc90f7e5202a0a28f628bf4aae6b0af72461bc489a359e6bee62a0,
0x195f85d6484a14f9a017d0e0b369c55838a955a724372584b0257691d15157492901ba2874bdcd280,
0x2039996fb4e6bdd0947193204740fc78840910f2370f7e52c820a262abeeb8c45a8f69186d0d5616ef17e69452a0,
0x40633adeeb7d87b08468d17ad3a2cacf9e3eda1d1693d1f82bc0,
0x20319ac93cf658058235a705ffc5526831c257d55a2d3aa5b12d45a0f45513da0,
0x1018ced36b68adb4b2da474175bdb38db28e46531ddcf9aef5e347b9b4ca5d32ecc4ed4e593002f1ae2321ed3b2fb3d25a8cfb30b471fcd163064dc60eb3243a665469ac5c661f4092a2d5a525a42bb9914744a0860499642cac53df3a6672f0,
0x80d46531280a01f88e693b893261f4148e881244ce6f20355366cc69450452a0,
0x546c2eb7f096fdbe1053e881d736aa41b5c10203df81a18354142120b0428901ad276cccfea08fbc94ced7492cc0a103]

def stepBlock73 : List Nat := [
0x17040c48c43f133b5d52f3fd2742a42842c0ae9840,
0x82700f17843e212b4f4a9dc674259095260735a290,
0x20336f4cc1bc268860fb84427f0426ff6819d9e394d9127da8cb8f51ef369c355eab47b4f0abb50dfe808b7606569e506add471a194b4f68934a93113ee569396067f2540b896c98444ce8e2c04d482960c4bda311e0,
0x80f9f84a6be16676762631e5d4cc26f2c40,
0xe570c06fe89cbb410ac881cf0ea2ad3ea55caa4ec8c3f9d4287f1f8ed44c84d48286f4bf399d86747388daef822edb590aba2,
0x747e67a00bb888408935a714651f72b1b45b4fc8af0741e8e8e6c8899170ec90fe6072ed4beed89c91d6b03d5391ac149b0a6740,
0x1018af074682c3498e1c27ec28cf71f2cc4de630,
0x1a3a964a38d421c22cc19e0,
0x470bb3f1f516626984c2a73e16c0,
0x80cc7a843dcc41901812e0b8e1d90322d29548f7f255c9bed41231d8e2c6fb23d50,
0x42239f0491bfe670de97d67ed033c3eda27b4e28e55a7f687ab04e01e0dc2f08ecf3b5009cc335c42b2d40ae059e9e3b506a1560d8685928b92f0824972e8c70,
0x101da2b6d3bb691d0880def5cb08f7dda0e525f5453f55a7c5579367cc7da845365364839c0a019e12a1c295d697f3cd549d914fc2fe5290182050c6cc9f089c0,
0x10188d23a76cfdbe9a990da15a5c5b0a457db315c33041354fe49b19fd0d990,
0x101d3c17818571e7c545126c697a82572e8e1700,
0x1018eb37f4fe1bc6d9469b299c522118fe1b33e5e3a276aa30738140abc92eed0d6a1995d6b0e1979512f36a1decf64952fea8a79d6f0370773371,
0xe1260d86a9d1945cac01781e14b974579d335341f44d65be93e0341bca31a4554d07a6d7edf03761,
0x2034dc4f9bf904cd7147f32415cece08d45fe702996ad1a097852a1c06ef1c2e668e829a5928e187f32e2decf0fe6462c4dfd92e95cdeb03d0,
0x2038232e670dec1c491bfda06475acfd280e522170ed4433505dd13d999566230e69db3f04ed58c321b0bc5a896d4522bda0a5c5b32316cc974ac1046a3c44292d3d61733514b9d469e396461fcea143f2ccfec14e581e9a066f3c80,
0x1b78964cfeef94b947ac59319453387e7c2448c6c30310951b4ab4536d930390,
0x2030de430ff4137ae7bcb0805839ad03239423edda8b5c780f04ea1b3f3efbcc4242f086dba957ed4630d59e9277153b8c731eba46a21a34740b90,
0x1018ced0321bed23b6815dee6fe394f5cf79615a8d405b876a2d51a6ca67dd57aac4814127718e6c0e1f92d987d4a913281f2b079abf3e91c98b3c11ba133f8a84360,
0x10188dd0ac6cfd0da2a241960e30dc952a17e0,
0x80c6d9469b29c4ed68104a2ee99e23a2922d47a2bdb848991ed817ef8e2fc694cdeef45e0,
0x80ed163691d3efbdd6a393de585b3c05ab7e6d19f08e71e5b0e117fd2d8d82fb36f0ba29aea0eb95749f507b4c658796a412545af2ae4b5feaa28650461cccfc1390d85e274282031a8d793e690,
0x1a9a2aa6d076d7ea8a57c6df0,
0x2de4924ec096a49989486844d64e98f0bd29607aade5cdff511309d288740,
0x56d01c36797c2101ec61a0a8a4bf75057b8176755eedd94202a2a0e3a647cf96f6a4da3440c5cea4cd960,
0x3312955f6f1014ca0a2871c56a14a399b3d51a92e9550c9f00,
0x2018acc596477c24f28f560461fcda9561f8af95e699339970ba16812e2d2cc1127e328a73f085b48d03fb2db0f2260739becd9607b6692e950,
0xda9446184799f81e80ed3eda1664796a593da92e2b4c39ea41a9612b371,
0x201901e4bdb430d668351a92c258209ea0,
0x1018cf7b9fead163691db522da8e4ce6a02d6fc398475bdeb9611ef21e48462809dab9db3f17806e4362ff6a5d89e169648abd811940939c7a34852b5308386cf3deea12f5ce40cd96a4c0,
0x80c1c367d6e1e079743ee579810697e267cd87e2896a70,
0x101c6789e16867c8785791aef0020a6ca763164864864d11a5a00aa79365c4187b0be58cda9f535e06d4d301d073282da2861a29ebfe4e26e76d14e3cb0ae28f0,
0x301c8d2861a7b52c2515a9ea0,
0x90f33f6a71070d9e8402bdead2d45ece87de65fd779605e4cc645a708ee4f5d2b41,
0x41c36797c21020b3726ea0afecf63958497f4efb0290683e4f88d210aa48a4cfa8bbcd288e88740,
0x101da996d48b68b1deeb51cda476469b298ec87d6f0167ae7bf368b0be3d020135a9b76dad4ea23a00a93133f9dab3650da411230c5fde76a7980e4687b4255454915a95d6cac267aa5d2b3e0d4ed50cbda7f2e6c0,
0x406469679152ea791a2a4f2e698bfba40973691,
0x40623334ca6c46259f29a21f67917a8acefcea8e33ebf53c83052abb2bcf8bdb19e036d5020e05f09587c04545fccdd60534d28a975ec98034d644152bf52e7dcdecf5120,
0x407cbc1c10812b184427b3c010e4550fd77b96273020b9ad98126d4d4d507ddecf08bc5f99b0,
0x406004d1b651c8d3653016f1adb6b3c890c3388505fac7f4c3e8f5c088f294d50228c2b4055eb3354a549b01f9ebed50b0c25062c9f535e46d512468a5cf6abfa8fa0ef2c1d0e619f260,
0x80c8d21224f435fd4be9138d360133d782f2ef1,
0x1019d5197d6b7d1737ced8c152a239624b04c494d2205e3204d893cf5eb5ca5cdff3cb71e604f7b7c4,
0x101c9831929727a020259a50676983195e0,
0x101dbf02441c4ddaa545387707d6af3bdaa6513896507d9820c18c668e5f6bd9981786aaeb013008123373cedafc692fd3f11800d01,
0x80d07110bd391617f33ae8a7b54ed472e014559cd68392ed53363050fa0,
0x20368c5c0a8ef6ecce14aeb39adaa64961f563050]

def stepBlock74 : List Nat := [
0x406675d18c7ae77fcbd1a81785681327aa7726751860,
0x1e86cee89eafa1fdaaa77bd07930b54c96607d04a3701,
0x80e0381220e00c5aa4453c42497e1261c59daa87469480aead54b5bed55bab06e2fef8cf951258c44f57084b5db251,
0x80c960986400bce821d4ff90a259b0,
0x101fab00707e3ccbfad56abb7ee1f5c91fdedb8d52070200,
0x80c830e685114c17409702cd9dcaf2fd260c53f1bdf2fa97bf6fdb731e6c929d91,
0x406675d69f2f8fe86d7af56699887d51b5aaf46319a2d552efdd5b97caa1578130620bc354ff00980416385b3737be43a8fb8c01099f8aeb1afa462bf1,
0x203016f1a3d64586765732efbccfdaa374a8862fc3800a0742d5620b05f11ccdbc82c84011cf80f6d0fdade1f8c2214ac87e454e4455889ed57208c5fed583ab7ee754bb5ae258266aa02f190588d43a117a83eef0,
0x80cea97e92a0c00e3bf129135f3f60201aa0,
0x80da7ca230b605897a883817c36f20b58da33db0f72a55faaade1f8edda9984429586850fc8a8ab19ba299df259b4122b96706452aa6dab24bf8234085a5b737a073a00201aa0,
0x80e03d1525f18031f29df32e25994b9664080100a766f1aa3423a00,
0x9d529db40312a1668ab524eef8988ba071d6ba59b662be9baa96ac90,
0x106e91cadf04695fab56ad175e16c9753c8b0fc3a69a8f0c03d22d010d1f68340aa9a29953506459266d5ecaf2dfbe0f3a07a6f389f31,
0x1018cc05bc6ad58a43ed51b5f410e6aee2fc8534a833847ab9dc6ed59a839045d14e9b96ad12fe2d1efcd0ad5b2d1951c11427d1add9c0314bbbe0104b30d54071d00770,
0x507053a6e5ab44bf9d52fd2d721a127b4000cf4892f478c30,
0x2d17568b2807ec23aa0fc5ae4ac2ac22a0,
0x2dc914c81855951bd22a0,
0x203633090f33e3a16ae18b44c7317c1ee3a8f82d5ca4bddbb536cfb574c8724eeb93fc581096f9bfe7da5b5321039c70207f81aa97f09d06921a15d70,
0x203f1a75f6addf0c33e0002317e65c85033b8bc6789e038439d8147f74f22e062f5abb46da465339601ad344340805fa69e5fe8a9246977511552f845087e4556a85945487e6925d70,
0x80e4653bbaa1908af69a34fcc045022a0,
0x80ccebad17568b2807b572f616ac3ea1f03f35ead57a958c22166822a87ee44318518eadcbed794f02f3370266e70,
0x1019cd03173f53008cb18c92d9bb2d99f94f21c1c71,
0x80ce716898e6dc62f8b57ac65b4f80f60303c56af97d56d8b7767a0d87d5aff8039ae22f369efb3d2feb57eeadfbaeeb64b266db432045022a740cc8867f234933775d4483f353af71,
0x4060dc5fdf19f2a24b1889eae1096bb0,
0x9e24af2f475e63c09f617c6feef944ccfa8df896f8ab821,
0x10180b24f65821d0c5ac16d58a1f50f80396b09cef3c830c1193bad92c9989eb4cb97c49488645129537b94f18c0,
0x80eb64b26686f6f2f910c8c652a14f0,
0xbbf6687dcb5f6b119dee795e66e29e0,
0x80e1f03e9279cf56ebf3bbfd0462b15ac5662636abddef1252da50,
0x101d1723453b680c2ce792d63363053aaadad735b72737fc9ab72d4bb7e1,
0x2037fa41c56f01c0911080634a85fa2c3385390d372d61be9c03dac764bd7f61c2438e8f14bd6fd2099a3b7340510,
0x203f1ac590400b5ab76d5e243c5fa2ccb90a1eb2b106710d2ba3846789fc325a66001c08e3a18915710bedfb0fe89e4b580dac846da476af529a89aad7f8edcb98667d234051e5a970,
0x2031b64d94f7f2230a534c4911e5a76ea67cc272c4db407e17e6a7cda892e91,
0x4066f02a4bb70004c815c82f0ebb753a893201,
0x2037f0b7f6b2d7d02b801f7d0735984a61f004b8d84c0d73ac260c7e11bdf37bf6fdb731e6c969811,
0x406d702a403ce694c0971011b43a0980,
0x4061f5319fdedb8d52070200,
0x2036470ee347345a25c7b8413725a15ecbeb59ab17653387e5ace6d663b3c038970282ec960995380bce841d4ff900119b0,
0x80c960985540bce7f1ddff908bd9b0,
0x407b8d1cd16890162dc15e08e219372d870871f97d425b37ddaca683dacf6aff3730f05ed682bbb1c403574df15c405154dadb8d52070200,
0xabf40ee2c907c0884e0b7ef0,
0x80c461cdec91b8b44ee360fd09e17203e2103bbff77c9660b02a2834abc0f6876f1a6d5b018925091ed692574040ab1aa5f833669d03a277962d22e48655f14c6958f6d66a1302c39be462ecbac4c084e7da99f67ace74d08509f99afc410,
0x10188c399919aebe36cb011c4dcb61c7c7300f8b44ecffcbc38f689e8391c5ad358a7305d33d5f0fc1520987a277c96680ed040ee188e01b3c50bdff6f1a103e1d02071aa0200,
0x203629cb8f26ea1bd09a6758e701d3c3f04035384c0043d166dd80220a90,
0x10180b78d22ed64a67c239379c796c3843bb94850f58cbb9f0ce658f4ed9d4b645104c5a3a0051b8c89e83bc510222a3ba67a7dad1447bbb5a8d8e3636ca362e9b29c4014d44e75890cbb36b557fed5cebb11054e6c0227d3ba9e9fe21f8aff952a0,
0x203118db14f3394d19a6428113f9d4733ae05690fbddfb425a26a6ece2e066c770254d5413157f479775722f0d2e20d10,
0x25e0a1fb398f6a678e6fa0,
0x69418eab694fd2c1ed61b695ad858a2a5bcbbe2119b59f599dc08001104c1fc3071]

def stepBlock75 : List Nat := [
0x80d78b181296ba3eaf8a904c158f5adab9827f047e1c30342b5a49d00100d52a21,
0x406d6c94b5c30ae609bf3420203a01aa0,
0x80f17849318320a27f145ad945380629db68e9df26c9674712cd1016f1d9cf802c0cda03a0d2a7701dc088c3b3b2d6db6b69516152c34abf05cd030a8538b30c6e2994de11312c416cc160,
0x10188ccebaebe373b0dedff33a20b78689ed6bb6b713ee6de2d131cc6fd4f1a55ed69b17fd0,
0x407b8d16891b85a237e4b0205dc6cd28337c98312b81ae0,
0x5766f123ec32a9529b426f98ee707ab5e9c4d92d0,
0x80ecb16d2d6fb01d96c66992f4687789e95f0251ad8078a925a1,
0x20362e4ca054879725ae0591c2cae10fa98c933aaf47f7b5ecb911aa05e02004c37e0df73c5b872fda13551561,
0x2030fa98cfef6bc6a8178080130dfee7c32b426aa0,
0x203c5ca054bbada65131026cfb953e10c001242e64f33914401f76b8500ebf56b89b5be9d512dad89e95f183b232,
0x101e51395092080587b5bef676992ccd87789e8ee02515f007b5b0a92001,
0x10188c164b04c1da743fd0dc02f00072ffeefbab6ab257cd4c54ececd0c218c0,
0x1956aa7f08e3116b910fad5dae541bcef2f8453ee4cab6b897c21800,
0x10faa6f2bcd4c9b795a26f98da16e707ab5e9c4d9250,
0x2bb9d8695ae768e2e13b3e315b05a115f0,
0x203b601700ce4ab96970,
0x80f33a7f0df9ff28a8e9a10380fba9d9513dae36d733bcd27d6ba131ed3258261f80dc02f39f06d74a16b9ecf470e52dd5d6f1353b315c1b229b7370,
0x406330e0ccf6ba94dc44f01d9ada8dd08eb1587835fee337e098e29905e06029c1202de7caab8ad6b4e2e68a1e51b3328d0,
0x67d22f1ce5c1c280,
0x101dad67c68850f595891619d95c05b3386f6fe43065f4a8380cff0c0a0743c1113dadd6d6f30c253ee83829ed75a9b836c9b29dcf29a894a91a05f06029c8dd0b5e46342d76263c72143b0e2bf72e0a8f7960,
0x99b28d27f420655ca5357189158a77029ee114829b95d59fb5c4cab572f95b1,
0x80df71004dc7422d135b06fc0806a94db9b9b217a65f43a75862ececf4ce01ed673e3cbc9572,
0x407f889fc221bf90c04d78d3272e6adebef369c332e00019da5595cf5ba7bb30140704405a12d10a84df1c215c3053eed7727dcdbdaef5d7ae0a7e5cebf785e997d0e9aaa0b18702afe1f8102660d572f0,
0x80ea3a55aa67c61f2f8965ed11985d24096b87e4e0999101cbd0e86aa0b00815fa481,
0x407e3d8898e35782da7ca33973ac18b4d8ac76bc5adeefe8ba230963a63574400141380f764e138f4d6b0c348cd14594502610f674a27590da5758386a506c9e824141994204c6547dc9620b89df2,
0x1446204766270bb49920dc0,
0x5ab9aa11e7aa3475690,
0x466eba9daf2579118ad7a2e982596bcdb5fde6b817a11165f0,
0x2035212c41019252e52962a65400735bdfb6eabd7da2ef4778bd746aa61665d0fb2dace49665c22127c4d1f56970a677a66af26a938b2596a2d2318f10c56e4f912eb0d1d17bcea9b65f956edaf079bd6f5ceebfc1,
0x10182f7b9961e7c2c1bdcf35fd0c09c6665c0032b80f06769553c0776ceb7ed7aa43e181d006a708e1c26f7de2d135b01e0e3541dea1a7aa84bfc66fa4deb6bd9f1ec445fc119d632f97a2f44df579bc05154dadb8d52070200,
0x20332e0ec4e0becee51ddff988bd9b0,
0x81d56f6a874c12c94ceab2d4812d7c335d74470df3d7482e54909b4a8120cbd9986e48cb0bf2501,
0x80d1918b3c20412306a379add12ba68b9d1cb9857903b8597ca2cd3a91967aa17e4f4a4894feca795f43bf3c8a12e46b16684e12291f49052ea9b360,
0x101adf0b679e8f31b5f4a2576d7ca65d9a8e956a8972999f65f32e0ed4312c2227525f62045e8ca2a1380cb3ba66203f310eb373dc020efea71baa200,
0x15be0004ec895d34c95e5e812d0c979997d280889d4a5e3391c942069ac0ba89f2d12502b20c8ac9b5b250e929d568ae96d1,
0x10e2a7491ef9a9800,
0x80db20cf89699973124d5672ab376536aa7a130f1beb31eba6d85ad7ea89b52f4f1ae9290e8384c2945e90cba47239240cb5d36e16090bf4a8771f0f82d72,
0x114024a58674c6a80,
0x2030596f85837b9ee335f6bdd04edbe9e00bd7f49dccef0568326e7b2cacb69b6e9057889f699d2480ee23c36c76bedb5f8c776557dafe68bdaff44683f9690de6b7b5f4a7a2f2077090895aea32c2fd2a1dc7c0,
0x20345da4745673490a080f4b864bf7d8b05f35292d0e20ac9de16834c4560ea096b447526b02500,
0x4067782b490b86beca2031a58e25d7a01db2fafb3a96a777508047e666d75b822,
0x101cab56a39d613cbe67cea529cdbb4766446b5be76b872f2221aae3e0409bdb12482,
0x1018f74c2472e9d616c99909d6c0dadeb1e8b98d34ea6fb2e1aed1d9982a9b8e174528b3d527a4a7f5b09f3c03b7979300d526f0200,
0x20305db005961e7c2c1bdcf35fd0c09c4dad807ba45b2e8afb0865339eb86d80b0fd151302f42d8120fed2ca17819d6c1121b8f70826e1f97de0bbeed673f085e9e3f2f97f7580460,
0x101da9946713465c3385fb67aee0507fee198a53869308172266e26e29e3001744f4821295d13b35b09631f3a6f7dc020a541aa29fcbd331ab9d92,
0x4076c19498acb294e15e1241508b4ae185d13d0328e7aa5747fcb405fe3d19c34d32ffd63860,
0x10182ee7bd335b79afe8604f6c158f10a5789fb3e180e12d3de76ae226a308a11d3d93c8edd7d9a37587b487b60eba85a52578ac657468c14f42d27aa2ca4c24993fb5328bf0,
0x9c3407e5eb8b94a135482418d795022b633bdbd5239c1e963138b6a1c535d2]

def stepBlock76 : List Nat := [
0x101901754407e416ddcc216c1519a09db7cb36463ca3d659e36c25c8e76c44556610,
0x10182d962d8430b04edbdc6401c2d58b1280a228de0a487ec78650f751790f183531a3fef3ced2668a53462fd2baa27492203fb87eae31e94a136ad852932ca5382d235e4f41722ba3862d03b63380,
0x10196509129c02cb4950bca1c61d42e9b842d073d57c66a07ca17f8f4d35fac70df32486d0294d2e26710,
0x17de3b64a8665a332b528250db4ccb65596e0,
0x10190122cd7db0b6af82c2e88bb1f1d90f858277183f6ef60cdf2f5fd0f9286f249dd7579a13283e64905282d01d46b85a4230dea963c3382921802ba9789426a6d39b24e42a5b0d5ac086b99d96ea664a0cb48a4e84df8528bacb444e207a0,
0x42dbafcaa14f78750bf2d270c98e0,
0x3e7e8f52f94c5dd7c60,
0x203202f3f1bcd7db0b416174ee1163f45c7643c8bc2de99ae36df5711e21afe87def3bac0d0829dccad86293e0207ecdded2d8722016c3d21db1045f9c31ef1729ef0a928357de9ea8200,
0x5578acf08ad907feb80e494a4f7199174834cd27350b44cb54f7ccf143aa5c120ec5a46016ccdb9a7c53123249aeb2d092aba9c5fc80f4deb90,
0x80c38baf8b41ef0ea076300fe45f65a4f5f17cd52fcb0,
0x20315ef940ecf8cbec2d1ebc3a94b9a234c039668f10,
0x40616c060174405e7e37f7f53f60eae500ad02d8fd47517d2212c9ea9ff34871ed892dbcef0d0036c4d9c291f6c5117e39c70c7bdeb8b9477a4bb1ca13c9c3c2a1af4aa94afe7c49ef65df2d4ed5bfcb9f0dd690a2a9750cd420,
0x80e9ff9f35f6c45b61682fd9995323b4ae5c4bc8521e45e1609dc6dbe330a2b49161f2f5fd0f8f16af3424bc4f54a0d5f52b6c55000f9c7767f08468b483aa550aafcd422fa20,
0x4003c62c56b62d94000,
0x80c166bd267782b39c2c13b8ee7ac813413f248021797aff6c5d53bccbd45058161081666f9d08f62c9f6cb19c20bf076a201505f64ac7a6d4e4553fd9b9dcf2601f981d59b1685120460,
0x20305db0b6d8b243e1609dc773d05a5ea28400b0dbd6c6143fe5ed8bb63f6c384ece63ed36a33732a2015030e19c2fcf5ab3184329590fc8ab3019b9198639e9aed1d99ed8d90876ab9befb3c5083a8c00b493f20b9f525b4ac7d3318639792f0d535f0200,
0x101a7e180253251b929aafa905d9042887b0963ea5d330083978d515f1,
0x101be31b03e53cf2e3fba971aa0200,
0x1de6ade63d3f2d8d26a010,
0x20305db195962d8b26bc0f21773c9f95ba0e40757ab630812440e79f1b390c53d4f0ce17fa54b7efb846227766c6266eabeb8487e1f56c6d1680eab638b4654703446b1c229760a0207d8d57f70,
0x1018b713f20e40757a024881c8adb38a7a9eeccb7c2331899bae10c003e83aad8da2d096177b063,
0x4064316e3e03a9a8c7b19483104613733714f1800ba67e075410945a098ea08c6c001cf3def6dc51103cbf840834906aaebff74ce0,
0x3660126e9c02d4f0,
0x1ff889a3e0b63e8cc6385f3e7b640f61487a20b61ebdb3251,
0x80c176c59b61681e42ee7b6f71827b63a90ff2eb3b62ed7f4af13c072ae2792c6aa65f2b8670bfb6a0e0b63cc5a27718be2c76c85498acb294e04895e2289a5a4b301d45742d08a008c4552c99773ce927e65d7cdd102896a70,
0xaf344d58fbecb860,
0x10acb1f228d3a46900,
0x10182ed91373cdb9c609c1b84f2788f1d6afe8b8bc3dbfd58ad6e62b72f36c34c9d492113edaa64a0954478689804b4ad58ddbca6996d8212d55e6057e07655a0eba927cb648db235ab8ceb66e98ee4912cfccddf9b56e0,
0x4060bb64adb226e7f8b0b504ea85a3ac8b26f61290,
0x20305ad821f4180990b0c7e1689a3b4a24b1e76d020d6ba10472ec7828cf7c6406684c1af24205da7783258e580b48b29bd529307a1ce9c4b18d9b50,
0x193deb1e04d9db223050cf9d8738e2,
0x3a21adc639ca0bb0e70640,
0x34b7119019a258608130f8c68826c29e80eadb2871cad94a1fdab9254873a60792a128e69f14c48c7f0ab66d5191389b2d20f4bccdea12166a80,
0x54fbb6cd28fd5bc3ba770ba09ae0,
0x101d2dc7e39103a294610ddc5b82a0776ca977a7beb5ea31d387247f24a63c0d874c95d8db2b6ad257a2f7955daa08586f979a7aa303551cf032539495ac1c9c1ca502a239e37ac5b0f2338ff954060,
0x80f7fb0f590acbd3fc0725b33a62502753544ad19510b2b8576f2101572bd9bb00,
0x80c391eff7a39f4a04ea8ff4fd172595a9718aad5c2aee1080b792bd9b66bb032a0,
0x2030981879f8de1754fc80816c7cb619615737fd7fd7ffbb64edb2c5277341cdb0ee5b2d6d972320334260d1053d01d5dec2165e63b4dbc3a83943b65594c31e2e42031ab47f12211a0,
0x2320028260abc53ca0c8f5114657aa64e9692d34e533b44afcaf656fb563301,
0x10182d27738df4fd83abac006013ba8d5e2ca9b613fafed9821c8f7d6bf7a02527525041431e4dd24e4aec560db2ab53de5607709774b53a6e82543a7752bc9b660,
0x4d788c12722bd2b0757703de5600,
0x3160151c6ce5425606a43de0,
0x5ef8720a002512544b3294300795b325741b6ccd148792d3fd316cc6a49195fc4395e8a3f40c96eb1e4256938a074a940d48deb129e07a66e0,
0x109c6f202f3fd514fc2eabfb1f13e7bd7f8716cbd21f03de5c8b92f59eb03426af6501e7346b66283fb6688c800a09818e26d13610e50aa50ccc350b20,
0x2ee131191f0c06e2c8bd4b1f37ecf88a908d25d033f1dd3361,
0x20305e6bc17be137e23abd63820e1275575ae2906ddb5553c86095de80a9619d5836caad4f79582d9b3f611ac6e447ca5c7823803b00d0abcd8466a0afd8d0f20,
0x80c8fa76a35bec0c380e02f41c57abefe98068ba2d0ec85e598a5c26cb69daa10c3729b528cf04a1571141e07ecacd4143c98633e2,
0x80c179af05ef832c63803f09a52d4afc2c13f972185d4a93dfa1eb5e47abd01220e58fd6a7db3741525e82319b2d9c2fecccb5afe29483340d23335515d615748c6bf17c15d86ce29e5606a43de0]

def stepBlock77 : List Nat := [
0x80e460a3e0c7d863e419f9988f88691990f7aa89629a90abb5f29e5d80,
0x4238a002f19cbd13b34214541b3db54b84bb3361413d30862a638510e70afbdb3a48fbec0dc80d227078060a6d4bce8d49eb4fd6d3de44a0,
0x4066bc16339c22184e166dcd9defd0fb1d2f7a4b8307e65d8f919b01e0a093e1e99270432d9d2b06d23e3de0345d129f14da9572dafd6d0,
0x15f78c304a535c28dda244aac15b6a372aca854661dd250303018a623303dfc9d92,
0x56da91ad9eb15e986ec00872282b6a70470a0,
0x80f7c00f0166bc17ca721e1304f0b36eb9e0ddc7e5ed9aab3afe87ec8ba3337cef7a3a75af43defb67aee490b0533c9f2c48a56df9c63db394160be25ee36ced14088e2902a16cf12300beb960409867925a96db3e61015c2b2b4ac154f897066c9760,
0x80c87ef85b3f41613402dfe21c4f9b75cf06e8016c08414fe4c2c83257d4bf7a50f2aeb1fddfa0966b00,
0x80de825c326a5db36ee71fcc0,
0x14552bdfb2c1408283e4ef40e45821504a04ea97b8bd324e4ad2c1b6542a7bc7c56d05b6a774872c0c86e977496f1,
0x11407802d4f0a35192296bf66c29e0,
0x20305ef803736e85db405c609c8784ee7db35527733ec15b58a7cbabc13f44fb4b2a6d92422cdab385e8400b082cdb8910f6d09b18cd0c800a4ef3021302548eac9104842a12d33b156328a752f041b68688d0a646993a223594aaac14a7f5a44297e58b3049d0,
0x1daf3bd0fc4d5b236fb1cbdc33dfa241909081300,
0x427751fb1dc19a190a24f8cb37698109813c10b4840f00de0fd13e54924a1d91255976b22220,
0xccae70422acaf192e312eac0e9e0974cb891,
0x80d4fa190efa06b36ee49fcc0,
0x80c160bd572e62b41f6f89f684ff736c920f3d13f51dc1f65904786bcd58e176d15f8e93eef56d1974fde87c8f7c393f3bde15cba5027506c4ad5b484e2aaae15950ac0c561016dada3aff11d4e98928918d50bf12e495599935f2ce0,
0x406d5c0bb19a3049f0d192985e9ceac23dc2097588223c8af4cd51afca0919b2532033395991c853125906d2c28b1119898cbc9d419979c2db42034b1,
0x18649d481a54c62810c0dc0,
0xbfc13f74cb694a761,
0x19bee7e23b6760f2f9aa0190cfed628aadf346093e0f7b43ea257501bcca3c7b1e456e68a3caff1f21414ad2b856542b080b6d80135d1961d184164c3324b23930c1,
0x417db4d6f64feda6213b694db4b66f9745a06911ce5d361198e7ecab681,
0x80e13a23a3aa5ea959ee0a427518a33ad4fd196056d5208c545bd9870f9c3df4205234c3403f4690982a89379570,
0x80d8e83b783bbdc7701882789864ade1fa33f40c546827aa2b184b7e84de19eab957c76aa2a461a49860,
0x20309ef801e1afb68882c178ed571c60dc13c2cdb9b7feebffc75b356da4b65f577a19ad7a1ee9deff7a36763c72e8c81b0d5eda73b5d2ba60c2d888d16d1508e89a66c10c53eeb54c034b69ec474f895a570ac205b504cf88facd5208130d55de4a91a542b8ed82130c9c0e0,
0x93631b65750880430628ff96f8366d144a1760,
0x5d76d49fdc7205eda526a7fcc5a510c5ba2205d40,
0x1019af4023ae33f7fbcf13f9740b098cc772fcc5392e206e09cdbacdd295c6b5de943d5f963fbdb812d0fe16b0870ca5ea58c236d4d21937dd406abef36116705649286c249901,
0x20363413fbfde782edaa213666e8f75cf06e09ee62b33e9b63a4a19fa7cd05630fd8a0e40964a00,
0x80cd6ae62b4184e6d8ce877088acb9d913e6a84845121396ce4a6f557b0fd8a0e40964a00,
0x10184f7c2da8b6d1135e0b40213f82833f7f8ec1b827c0658c6d3f9302046322e2cbe6b4cf13b56394eac2f5a6b6aadb5646766e9a1ee9eb300799b0bb150c96d2d09681ab5b5813e6fd6974841576c08abf40eac9b7c20dfb06ad3a0,
0x49b96c58b766c173bafd850,
0x101be73af8280b65619dece20461a77adbc6105d00b2072e31ec07d9390320bb2311b10cc4090f70a22209b64af61,
0x80c1643d9637c2daba6bf6837f8cf13e0dc13b6f16f7b3888ae5c4408c646b4cf008c61e372c729a524ac8c94f6cc716dac2a7ddf9072235b594568357833a1dc65e059fe103ec0172272540a244849082708800,
0x10182edad3be16d5db9e09f6804f8b7bd9c445767882e61e37092a8e8391800129ed7fa65e2b5780,
0x6da2aab9fb0,
0x80c176d6ddf0b6a29afb9ee304f0b36e6de0bd9805bb091c44579830ccd0ba46e51d06554bffc001f1845cff52a1d158eae6ca92920af04fd3bedae2cbe5ee3211e5e53dab0530b1d26a08272a240,
0x80e9f0162b418ba69846e7c73095cf49057833a1dcf9e77a4786d2422851258e5d06d242225b242d1016bfd1bc2700fffe1031724845400,
0x20305db5b6daea43f7c2da8a0786bee782785b6f05eab8cc00382df439c4457fdfd85335b5e5fe80009d00b08b00e9f65c93989b709840,
0xbec7390b1ca2f33c71,
0x13906ef39edb6c0c56868f224a023128d57cf65d10,
0x2030590f174d7eca5d29e65d6db61526832cadec2165e63a83b43943b6298ff081a610b913f35e1480,
0x5f29f19dddad09ffc8b8651ff0,
0x114800035eff01720,
0x1954692460466605915f95ecadf6ac0,
0x13b6f99da3421170,
0x1174b6c8aa13cbf6db1af04113c8ab31,
0x5977b2d49218591433571,
0x4060b35fbe16d7d0ba8df4fc8080c2daba078dbdc70b04e419e7c3684fb1f8ae8bd8485b9c457f99a8dc292c36174f9e93e2b1e40735d6ea4d96d8975d0ed75b0b6cadb66463ff840c5cadb3aa80dea92ca48449c4b51cf41f89e4f796248e7941edb685a1288961252dbfb58ca354ed42df4e207a0]

def stepBlock78 : List Nat := [
0x200439457aaad8d931146b7102ed5825bd2b080,
0x4c68e295739a1f106a0ff84ffdade0a45625512d349edb52d1f90929fb213dbf632a134a4a0e3f354a0e70088322140e70ae642c1a0,
0x2035be94a514a07e72069dc8587dcc45281c40942b843d52e3a53ab76a4a099205748f57be95e959bcaaf71,
0x20349e0b11c0baa7e40406003c69c290b60ddc8c063b8328e5b6c4008728af5559b222464c451aaa01d356094e59d2a46db16a7d662297fd6855dd7d7b0b2f750,
0x80d2782c4722b80022f16e7117b823485d53f030f3f05d6c0528a48b708b34c23c9bb83f13e31c791c1911258121956dad6deb6dabe53863e34c761f41c156fd8000169f64c51c5420,
0x42f8389f3d67118c8f300d79e9303213937f1,
0x126c176b6de90e378a18a13e616448d30adc080,
0x16deb6e09fd2022df9df87d991f30,
0x80e2ba2f16f7b030202a7f6db90ba05c172925b063e27e064b045cddc1f9c810b0c72502941e4f06b6e29c52ae1da7ecedb31a0eaafe014e67f468e764c0641760,
0x80cc68e2a306aab876813f47fb3b624061b2e6319c41d562d9a694ec0fe012d04e61a845eec4fe8d80876ec997a4f486a8fb03b5eec545c2f73,
0x21c559d3225513f3f37cb77d894f49394c037499afb7d2,
0x40657c727a004b1d3656340452e94d94ecf94ccc44cac88e74d0fe920d35e4a889f0653d0aa13b738f50cf48934a32984a1ddb746379ad3e6b3985691e2041200596041801,
0x203292a7e93c0c2064b002845c37827f5f90b5b7348bdb7556fcefc3ef987166421914a2680a738f2ef0ee04186eb925c938061841,
0x1cde8b97f46ec11340,
0x101e894ef5bf87dcc41c4f8c094864f95aa429c29069da90d34b169b7e53ab6ee8efe3b8f3aa44a52675a2b8630,
0x203b6f08e4f400a6c879113cac984489d8360a846bd50c291094f95e903b7c6b408382ba75804960681e21,
0x2038ae8bce22db934fd27f9f2020300588e0b7bd94969824ce68313eb6105cb2adbb20004e845873cb72dbca45f858c6b9a032a581213cffbe20a42de34d1af53b4dd5c611222d0013482df909e9950f228f7fe75609aa0ec758b2de0392a7bd0,
0x20365eaade2423e22f3e64cb255d04d38dd1daff0,
0x203e425e262cd6e3854b68ef760905590b3720f2527b6f6c84f4ca9a685209fb411aa0ed7baff3c81b07620,
0xa602df21fedd2a0aca8545ab6f8cbe01d39f1fadcc8f60,
0x20305b14d4b7206459edc47077167e0fb6fa8015df9b2b1b266f65b6a6e205d8858522f4a0f6a7504fec21309440a606713980dbadbad0,
0x4060b1c9eddf40411c1dc1e4dec3fa9b21a821617645069da5e91961db1aa3b141d5476edd399e917bbec3061,
0x203629a90ff6e9341acfb6fcfb25b7f56fe634611db07f3b41bc2160,
0x407edc87d3ff3e400b7ed11fd1b2245cdecc696f089f8c23b60fe768bc442c9a983137c9518a6e518b537f1,
0x406c38da7e93fcf8187117b721e45d032580588e63f1282222ae09fffaf06fdebfb702db804727a0056dfd9cf6b26227b41906c05d87f063a7744874a4d41f851b6c5a8499f5a9b8ba3ad046180fb300d0,
0x20311cd90a439fb6d4bdd0c70,
0x101eda02c473dbf4f16e5b8058a6a004b3d932dc1ae1931ca8550ca38df10956df9a3c889e3591,
0x80d78b06024073aeb2f0d51226f929a9d1c7e07a146db0,
0x407b98ff04fdc32313db8e21c7b70a84eb5735895952081d22fa4f8d03f17e8a36daff1e870048d80aa21428e05769fc1a58a0,
0x80e37a4f0daf3e0601750469a7e0b11c61245f45c5b9c4457d0f6de913f7b8399a605258fc43f5fdb806618b1e429539ed6ee6103c96e09444a8cd2a0006466b4655a64ae0d6e115bfc8494fdb70cb9f7bad50c0a18e1216dad1cf15790,
0x237cbc391cee209090afa56616c0,
0xa5476427b226d5bc3ba770ba09ae0,
0x2e7c5208c1ff1af75aa16e210,
0x355d7ecec43fc1b0e01973e0,
0x11be2167fcaaf36e50e7a58483f8755985b2dc5a7807b2c437e4aee1e41931,
0xb3b2521e073251f14c5660,
0x80c528667206e1edc5a9a3af405964fc1495f9df44eff8f345cb0a13b2035b8c5f656d7e8064e1e18cc4e3425e5bb2c40ff5b8d493a4523e6473360573f9d5231f02,
0x40693c0c02ea08d31bd6fc7908e10f72f6bdafcc209295f9704aec6a30e39a2e6dc4a80d5696e297bc860aae1e56e39a8062e744d3059c694dd3fcc8fead14c0,
0x101a8d8b8edd08e897b2700691be190254b330d50d49590060f2698a800,
0x2d517e955d3bbde37c46b37962ad0212a1a92b2bf35d6e6e2af0e4c5dbcab71,
0x7dbf9fa7f6e1defe20249e2384ff1a19aca27dabb1f67eb720b6c5aadc8bcfc6fa5c9361039d9b2a9789cc3fd077dbf60,
0x8df4b8c5787239ddc03c93996f0d7a0eea95350,
0xa4f16a6df2c65e443e6918211e497de330359ae8cb0b03e50592c145c586e20,
0x80fdb82c472dc3a1754fe3790104cc204fb1f2f67be1c8e9d6bd4647f370246a6c056b71ed8e6cae23a7912db6e4934e73e2904616e4d51c6a84747baaae9dead102870187eb0dedca2a391c4b169a0c9254837b8ee12aa95bcc7667ea461a49860,
0x4060b11c404bbe393db1a54d77b244d3d3cb90c3f59718d871a886f7b8ee06a92e995bc1dc1dd69d939a6e97bd6906c6354e02c107dfb061,
0x4064ff541e320513a89f1a3a2aca2914b9718d87bdc770354974cade0ec212782427a26964d7ecfcc7b9540,
0x4dc3203b7a754020ff5fb1ee80a551539afccb894be945e68ed290b3a20fd28c1,
0x20398cdec7564f323ff16728f2e00]

def stepBlock79 : List Nat := [
0x203b70e82c4723781853fb72aa4ff6e43c26ca5d13f7341ad774e1c8f7cbd960b5fa754db65947f09e9416e595be694db72ee6339f95d8e405b895302b227db730aef1daf644395b2736e65b0e42d5669dca0,
0x406c2b921e99058714b1fb56fa54b5fc2b5a11ecd203f490561c85b541e30d50242963b9f66ee04970,
0x406c2b90588e31fb7db87f8e2b736cd92025df1c9ed8cfe9141bbd8b9171065890561c8586a2c21d8a0f5a6a8750a201b03b4065ee3389cc06dd6ddab061,
0x80fdb90f49a0c277516e7172ec58379ce0ab2161225c83b43563b6b6fee632df0,
0xa4f0d416a6d9960fe277e7f4dda212dd9c72cc60,
0x2038234bf8563c8241720738325b9e5472351801a4d43563b4cc63b60,
0x101db876dcd206040493e3785d02c473db90f0aad6ebc413ba852c40225819ad7ec7d61051a96d11fbdc0b73ad27b73ef376ee611710d1d4702a1821010fe9141a4d86582a98fdd2ac22f485d863e8822463926a30df54621ba8d7782db7d60,
0x66c8cbab633df4f63437c5fa2770,
0x14eee00908237af308b04ee069fa4eb14850d84d0ae0,
0x2030588e7b7030f3f4fe08d31bc2e9612dc3b6e69b74092c09ffdf0b04c669abebf688a670c8c16dceb6e7148f1e42946100c837cb90c109d921c8909a83f0a316a658425ba161c52b7d2a5b214d7f0ab36d6dd123f97e8d798d0fc15dc048a0,
0x54fcbb80fc1548a0,
0x2038714adf6202b39252a5b98cfe153565ac01a132918b532edcf2e0110644281ce15cc84d84d0,
0x20614fe08d2174849c2c45d6102775027e3c852b9a25812e5cc6bf6f89ce0f7e55b213c4e39b8cd12c0c828e344430a5722dd2349edd2a80963450a9fd5c41960bb0aa5e963fb080,
0x1a245f0cb0855f5a1bba514363f218aa3c828e41c574fd8035d1,
0x115416451c146d3ea0d600abd070d0,
0x310ce952fdf58c73ad25f1abdfd0,
0x31bfdbd3f8e816a6584eea00c208d2b6027e094bcfedd3b6ea559fb3d8fd8bbb6ea154ae701320,
0x80c162396e8db70ed3f0302020ba9b22be808004393db1ad809f63e6108995f94450ac89a4febe592d912da31d820cb06685d89b1c572d38fe56e99714adbaa6463b39684aa865420f290e52c01a49835662eab0df567c3706428679be7b2e0ac204b4d4c790,
0x80c0c208d24041740b11cb746c6fb70e80a0cd12c0c847903f14a5b06888614a6d0c7b756a5b5ba656fcef7f0af3161f48715578c70f3b30d541887994164a59c7493050d6ec03415d236bc68b52452a446d19612f0d40,
0x16d93130d28821086ca3fcfb99700ca0521428e05769f66458a0,
0x2033448cef5924ec8e26585be21c61124dcc5518095aa4ca50c16eb562e3b3a284a32a34a6c9b46427b226d9ee3ba0,
0xbc84b504ddb268101e81e4816a606b0e4ee90dd8192af90,
0x80c272362ef7d6bba72f6cae8f43a2246ace93c655e7cc64d59f6ebdf9021ee22b00d245484129dc19fa61ab2af93baba00,
0xcbff90c7eac02c8ee115e90,
0x71fa5e0b2299062bd31651bdc0,
0x1b762b32f46b92532a66891e40e3b085641bbde10ddfc13f3dfc9b5a58d56ec99adac4304224243002d3853d91,
0x6dd9aa38b3da4d2c6554b26b292a14300793141,
0x4076eb1b72a82c80a3788e411a6dbd206017493e9fad831f8f209a120a503f30813e31def97b072397140f6aa8cb74c925462b4dc1dba9738ecde922201925edd7257edd830ac899d6d8b573fb7689de649a34f86b4d6d4b35a90897907ed1fe4a20,
0x5e425a83de1c29f3c1689e21cbe821ba606b2ee9774c0c0,
0x2b9e55ceac0f15f27a404d5a54d7cfa44d2418c64d59f6ed9f90dc46b456004a59bb84c3566ea25032ee9a76ba03ba0,
0x406cb049485d23dcc5683ede0010089d44fc3ec28c3fd6edd5069deb7f98b85157967aa5ef53749451ce5a767022caf256f24bbb86e04b1e49386328c1,
0x80d6f9a535295b226d91f1ed09526d17578cf73ff1dd28f909ea9732a0,
0x406048cb103ccfc2693b9bdf74e5ec1c90509d51c518adace94028ccde99c36ee11dc40d57b221cb5190796ee5aa62bf35b54b26c9b2567bb84372b043964d02d3d01f21,
0x4afa027b78563fa6f8542a860,
0x18dabd7b716eb776b1f8622927adf6290c6a370fb989701279d578c7141a5f8e62964d254aaaee2,
0x1617884eea277adf01f78587d20dde6220c98e09e765f0aaf18e6642834bf432146dd8a70910990121be6c02a534446530e8fa4bbae6e01270,
0x427750fb14499bd842b2a8986f59d021675d92d10715132b001460d0bfc92c66a74e0,
0x101a3c240c3cfa4fa7f1bf4492673654c89f81eb774ebf25819a22e1900146888614dbbc4764d16ef52be8093648995479aa2854fe80315112658a79976e71de9126addf2b3f6798bbaa9426428ca0d7f8abccd5070d74eb0092c0d00,
0x1cc6b6feb470,
0x203b70edbb540c080add1a93e9f82c4702775093b99cd0639295b063e27cb2a6d885b5fdbbf78588bac258f0ca960498d48a34ed29793fb72e13ced8edabce0f7c90169a22445a44b0334150b316f016883569605c84a92a8f2af5a0ffcc94d20eac135469aa48e54772bd9848ad25406c970,
0x80eea1cb8ad5e186ab9229598d2f387dd450f597fee59535e052786bc75c6ba24ec6d9a24a023a4958690bf0ad00,
0x203edf6f0961a4c564d0ebdf3d9195e227eb13ed7ac2780c065ec411302d7ed78b9ceb849c219f7ba8188a547c7f8a3091578b4fca63ab22b54a664c0bfb862412d84d958bf00,
0x175e65aed1a15eb2b209389a06369030ac13692f899c6638baad8081add5ba746ed016c34ac35f1,
0x406933ec15b58a7b784fb786b0c9a16415e22cda8bc5bc5700065edb896da04622e2403e676090a6ba15429d4bc106de22ab9229572ffbfba636cd1241316808e935fb483ae568127bf09580,
0x101ed71582e017d5e9207b25f6f1582e0b16c91b1f7b55cb78ad0db8fd93c5f831b65af0ea280ba8a561d4a7385425334c1,
0x82c5b246c7aae5686dc7eefc18db244125810,
0x19146aae3487eeb418db37e125812200,
0x101cab878780d450f53b9d4b2e30f319b0]

def stepBlock80 : List Nat := [
0x244076215026df827734dabb5a0f5b57b16b4828236456b6f25cae91cea966bc2295191081f21,
0x192c0a8a9644fbb28eb869755108a9c5432e31,
0x20301419a925691705a40d262b39b58a627daaf09044a8605e14f3d14c58b36b2f79a3e6b52b78cc8c76414b9ede5b6f1ddb84ca3a42203b10dbc87771409b7e069fb72b40d9cad2124a5d563cf6f290,
0x80c898f8a0aaa69de633793554909546526c9210c000,
0x80d2c9a57c0b0829b5920001c943def99d053a87b1491cbba98451ade6bfb4ac4ccaa2948f210a32d388f688f1c5b980d8a7cf3077d9b2e0554b61724,
0x4061fc0b11c4902cace251c8d8b94c7642c414b9ede5bb704416f3982e0b0d8961c07084027a7143cbda238f61d11ff7530a787e54666970,
0xed782f3061058b1ed88ebcce837b655ac8a56283a74810d36c13fd8cc0a750f0e4d485dc1ec4a04ea1feb7e4cb6e833bd4c7b4ffd58447c103ccc0e9cf2ce15550b301,
0x249e738632aa8658f32ce189c0,
0x4238a03978a0eedc4aa1283b7198226d4898f6c8b36dfae29deaac2de8b14c560fcc10d11d9866c00d189774b231,
0x8a02a3f7969dbbbd127b7e0c6d48963cc394372a71,
0x80f6b82c47127733ec159cd06d62905f9c4594921785961166d79e89f6a3c35e6ac76f313e4b79ed3b76f02f008b21abc300f76f4125f9b8f7dd3d0f0e482814072e3d89d43fcede5526e967c28ebccbc57acfddbd3489a892283b6f49198d56d4898f6dc55bf3bd5585bd16298ac1f9821a23b30cd801a312ee90,
0x8e147f02c2167bf66ed19a0,
0x1018ee0cd40c176e8d05f6d7db7aa98159bb43f90b0fd10e24a13c35e3ae35d6ca11b52e808eca562fc2b423da38a467a61d401a74ab552e910,
0xc4773f6e5d78c9da6154d2c218f30bf3772,
0x2560ffe23b246da313c12e990,
0xce7a5aaa8625892259c2ee92c29c0c0,
0x5d108725523b4bd28b88b29554e2e3704f4b106decb6f617e68660,
0x2e9e8787222cbdb5da28ca0bc87e716592755bd747fada42694d3ff323dd060ef6fd6f69a32d7f6e61c80913ea6054f826b2,
0x80ee62b418ea77b78170582f11c21f6e8d80449033a1dc1f68054eaf55c1c489f6bcf23c36deaa7bfdbcd58e892222deb36f6d09dee2bac348d2280fd24a4b77607b26ba8588844842700,
0x4061fd3b49073fcc8d0111413c9613c12691933cc7d1e93a709c57d8645a8f6dcc38253e7983becda6b1,
0x101a4c567341b58a6dea20b05f6e8d49033abc25f01dc8b36dbd56dee313ed7504d94c7763cac12820a8aa7528ca13f75bcb6c39106f60fd45596deea33503302bf00fe7655a07b11ed0991c4d3c0d877cf319b0,
0x44f99ab301d5cf6302cee8e023e0404887683be6c069e62839e3b22f20,
0x20321e05e0b592b7be8e947107447b0205683b45f81373606ca0f792c091034b1,
0x80c66a060bce2b37687f19b9626a2c90027880fc2931325be0549117dee2bb1da4c39b26ca471360496063d87ba2d1106c326b1,
0x2e7e2386440d347bca9064d1b9ac98a0b000b63772,
0xdb4847bb1424b4c8f64d07b219ac9a28f33c1a312aa90,
0x4178ce87ba70002f61285923a288e2d3417945524b36786c3dbe25f76f8d5340dc192b8e2189a928391f8264a806980065d169525b4b71d96f83323daaf28f1890c0c7740,
0x16c02646676b614b0b4d91f3b9cb43a03d8511cd92f1545510,
0x80edef243c17dbb5416a35dec5d36531daae0cf2b04a082bf6d969d62b7c2dbe4427a557b16f15d981a64a61dbc18bc32f83f0e7c8793b2df2a3dceae33241451ea55584e321c47b3a4e125813be9442205f4d8653e45adcc8f60,
0x5b6cb50fc9c17bc6e614b2c517d60d2aa1,
0x80e8c07b8cd1e1b6b01355a3bf4822f715e239141a188a8f68cc14511505db28d7d75088361adf3a10538210c00,
0x8932776229beaf471e870c6c251b2d374b720ca21e8a20bc1,
0x12d806a1441065d04d1acc21a83fc77f7b2a1,
0xd2e889b720ebb8e88e0,
0x1dae88e6629d4c1adcc58a0,
0x80c17a204972ace2c4852fbc44244664dfa2dc87800cd0252c45613caaf0ca0ba2632d7d03dbec4419d73096fa9c908a80,
0x36f795b405f9c423813b7ccaae695687bd8b78aecc0cb51fdcc6f5a64ae214ccb0c61dbc246b029f61ddcf89e0324bd5be87d403724f8466ee83adf4acb04e02643e7cf6fad7ff6fb542ac1a167876d731f0,
0x586855835458a16787383058fa141830571751,
0x80d9603ee380bad62895017de2d32e1f50992221fe3abf0ab7160a07088483e7efc160,
0x10196c0351375caa8f86f457f15745bd10bb4d3727ee6c442053fc74d01a4d5544bf055dc58281c22120f9fbf0585e3832,
0x80c17c6b46f0c0a0e672f1f2f56fc554c75c474ea2e786647a1088145498ed30c98bacb03e55fb0514abb7155162c3541,
0x57dc21097b881530c92a4c760,
0x20393f0b81b83242396e8d05ec3fd3aae7ec391f7bb9b48cc4a6a03217450713e077d2eb7de91b3ffb909ce5ad6fc1f1f10f9b7e4dbf3474ba3b755c731f26a9885f80b83e1498330a12f2c42d61,
0x80c9219ca96a1cd0c04bc4ee3fc56df9e331277d18accb0a4f02c404f5b8d535b6a2,
0x10194db7dbcdf82e059c586c0f544be4a59773d3cf017d466247b84f2b32c44450a63407321da1,
0x29a919890eeb10e0c114c2965662fa0,
0x4076f9911cb74690fb7b893fb7dc8ce8787f74e0005ec1c84ecd9eb50dc16fd365bf458a0ead275711ef324491035687d1be2089b10d2e190ac1fe2dfaacb1d56bd810cd5af9f8827231614b7ece0cf72228a0949adfbabb944950,
0xdbf86df336f7111cb746b9f198641d5a47b8df1044d8869f91d38fa775ee1801b0104e04cb7b00]

def stepBlock81 : List Nat := [
0x80d43f2cb33e75711eee16978875aac8223c7b1f8570dac473f9181336348f8f68a51c5ef042052cdcc5f517c16c26b5f58a0,
0x4063a51c41d0c7d7e1fa6aab6626bed84d58a0,
0x5101219a10d7ddd71762dfda0d86e502d123a88e7f8e90e160f88335f542e3f7bff350f780,
0x101b3597db88e02fee20585536d7b1974b833aae4bc44b102024336dfd3e9c1b80a96ff142a3da1609f3f4d47498faa81,
0x23a51c4419978ed0d8121db7c108bf08151ecbfa9ad07d6bf074a0,
0x1a844e5e0ff7685540,
0x4061b927e173d4097bb10c032b7fcbee77c7dbff66d4b5fc56beac444912c41,
0xa805a1748f8dc887eb140ff1d6bc6fef0,
0x203b746b3594162380becddad5fb8adfeace8a2753082160d46cefb064b800b1419f3ab88f770b484129f55c78f4300a38c0b5093ba291d92071fc28213c6bcfaeb548b2db4aad06bf700524a8e238eb14fc156c26d1f0,
0xdbe66dd1ab696f79b7f288e02f19aae12c0cd40c8ba6b06419ab3fb62ab37687f1d48614c6110b5c025f7a1ef715c190c38e91254714c8558f9c72462402b4760658fe0932772e88b18afa3580fa7889eb4d3efacb14e94ff35d860,
0x203b746ada5c036def22383302cb7aada714bbc7f71e3b953c879efbac822d6066997d9bb491ad1ea9a8a31f80,
0x10189f05aae26f3973b4fdbaf879db6551231ee36113736054fd62b7909911da1,
0x116e8be2b8002c90233bf5c0548b81c2eead1a2cbe0b42d847cde44a255496047b84dd53d3287b3772638baad808e8895ba746eaea6c311035d1,
0x80eea0160e19ed114dcee302dc40be040488768718aa4b023dc26ea9e5049948a5bb83fd4b00693b81fb55a63ab1ecd10e64c4d68452a6fc0880ed1d82,
0x101ac902c0506682d36b8562e7254b80cdc075572e02a9bce5ff6ce4975f0f24c246caa01a3dc0800407686c026ed62a9e6456f210,
0x5b9a4d07b084219a28f3801a312af90,
0x3cb51b4a96983ee3449600022619852c98f6c486085c0954d0432a7ae302a2254a2256f8381d28f10,
0x15b0ec79d40e171aa78c753481f121288987286e0,
0x3ac47c57029c9a7a00,
0x40e223ac94469463dc0b4f72e063fb4ac7b645226e2820,
0x10193102f6b8160cc8297b2e0435ddef80017b07250f72e07195ca587455a86e00e031d25977ee067b5a345b4127c99dc76e167ec6e34877c4353eb81aee640f7695ad152a9918905108deb29a54349a3b32e300354f7b669808cfdca28512ae71359702,
0xac917b1d12781ff88f70313cc0,
0x80c16a391b174d94c771e1b5c6777d9584c44157039952095e2876f0578c82c33072d1912ae4c696308a13ba819efdb4e9746fd161c6fa024b8a9199b05bf928e99468dc0f4050669a0f23656f213fe10c0,
0x1d5d2e32e58ac3bc43b13f43f4d43638faf70,
0x10182da0f3da5bbcbc76844818f61c6f9108b1afd1cebb8be216420d87d673e74a4ee6df83d6d5b09a80c2d8ff8d0,
0x464005066a6b1ca86766ed4826c30a6e08b31a542453f70499c5a860494f46f9913239e2952c85214d788b2d7e0ab61368fa6b1,
0x40629111dcf80f45c97eb9e66d7ddcc41bd05c0421832f0e57de2fd0c11de3edc49bf160abd513681,
0x101eed9ca621531ee1f6bc853740afcd4361b89773160b12a89379570,
0x4060d51343b53fd309f70513ff70559c5a8600c50df25e385e4738ff57d6830775dccec2c44c2c8e7fca8b62b51,
0x1b820ed705882e95d63db1109163cc1851a143aae44d04748a56f7c58c3fd84f7584cdf821a2222392fdc136878725c16597ab06cb0eee0fb5bc39867e4067b07fca96b35f30238167dfc475dc3fe1b1449573e30616c0,
0x2035c09c2edff1f56d085916690e2425c18025d8b58eb0219c0b270299cf11d948e52c55d9d98f43110bb0d7ebf9247c4746e42886a0ff1da542fef7780,
0x9f15e939703811cf9018ec7d23aafd6d1d2905e8837d829c160fc4e7cfe74ef056f4a470,
0x105f6f7911cce2b808dc17467704102c6cfab7b3eb2e8797b2d774ef7da3d6a66333f55cb81c1a707018e43b8329ee70afbc8b96f3b49a6e0c2cbcd5ecac479706009766040860,
0xcb84bb0431411e67d7704ddb8543e4bf0b89b07782b2a89503774,
0xeec18a218ba102a83a07a42443e421112a63dabef18bd4cc4673e181f38b0c1456e20,
0x229111c1f8723dfb83691858e954702f8101e49978bfbb8388607d7c40c7e50444c2c980115e90,
0x406dbd88031418075c1c7e55dcb903d1975199eb1d79588bde0fc4d07c0,
0x9f12f25c1e776ce40c541ca98118894b96570a9166dc537c5430f42fcd6e71b8a6263c99e14bdc90,
0xeed9ca1f1531c2a5fcd857f15de2222488ac96d6eea91512a06,
0x123a37223e8887f8ec5003e7efda20,
0x203b7bcdc046ddaa2380bee0d3b5c67705daef2a4d9c0b293d0f7be280070e5ddb8c7e7edbd7075a5697a5c0b83efed978b706d466b8408c5286f5d48a180518f5875c170bc81a037c5761d78abb81f5156a81dafdbc5c21492a388e3ac564e33251f0,
0x6d49583a0f8fc450,
0x10c07acc7e759115451c0,
0x2814df0a39715a7dfdda995dce8fded87d0,
0x23314091ce81c39776e31ec74a17c08117dda2e11bf3dd789e1af2e123bbed206235081f7095ae60845f4ac8717403c0936870,
0x12e860c448e7e55d91f55a638a21cc07dad0eb4bf07d674a0,
0x80ca201fa8735437b31e5031fb77385c4eb33cac2a817d141cb6bc8be9bd165a4f15a1f3c43ae11afeed2c4fded78d0,
0x1b1c34f97972ced1709d26e5f25d87480]

def stepBlock82 : List Nat := [
0xdc287760c4fb9db85290e5febd4d87cf6beada94911591,
0x1dd83165e4c43b422413773f3dc8d7ed070332f8841902e1f5873ba53215f8361352835d2,
0x10188c677099e4c6cfc3c46b9ba8e5c2a557226823a452bfb09ea7ee15a18131f1031f9d6676f855396d789bd165afc15642a3ed84d0,
0xed73b408e72ed90cb683c9db3ac93387bc41233f4d4ad193a692b15c7fa6535c21612f42a0,
0x6e0236f7911cce205f7089daf704119dc175a7fad3ed19a81cd612c00a0c8117577ee22548614c82d6e16370b5d5d2e32c1c20ea588d39ed10087b8871efbda908740a87e7bfbb4870b07c419afaafd650b8fdfe286a0e0510,
0xd3fcdc11c05ee5dc78cf8c4e1e234eb55f31f9bc706edf80ac8de9962c0d3d68a873,
0x2e946f4facbf8deb40,
0x10e697f88cd2b963c176a10aaf0ac997edef01a632b228db1e4fcd0ff28e09e88cf04aa8544a0155e9f86f873b213fc5783ae182979bb6fe8aca6c3adcb4f1,
0x10c436ac28b414eab51f642b380,
0x406db0c00e63ab8c5e53ec5d48a3149783fc75c170bc88645a15706f8dc33821515ba81d37dbc5c3241f2fb324adaab626524a2283f7b311,
0xdc31587e8923421225741719c980461ffd1cbdb1444263fc660392879b85365c33776ce5da54c0a98f713a8064a33d1108854b82154fcd85e71d05643e2d36922ef00,
0x223943dd3d6634fc46789fd1c2e2160864b696c0d11b3143ff93fbba601100b89b05640,
0x34dd6ffd056666eb4b1,
0x1ddf8760e6f510cba0df1f77170d9d0f7b12630e5d11c53215603ef0775a3a53eb1571,
0x1b74688e07f19e27cebeff198b00c21e14a95c3562e86698780a3ed57a635c37430213c9f4ee51d35611fc20e2a28bf685d0,
0x44feff93e18041c785356170b4a778a01fc90c2a2730688905bd552157672eb85d1e26,
0xdbb544730506789f3afbfc438cc580b88610f09444b26fdb85edc346e1c21381e87bd8b78ae711598d3f1a6630e4e8459a616d617587b10745fb872eec20aa4236fa50,
0x84e0693c472896233c4fe87bdd6634fc4b88f68aca998c3c17d1c3da41f43da887aff0db4a8a4724d1,
0x80f22dd3d0f19fb998f10c805d0345ac46d39dff9f21,
0xd732af7ec6c703c108326241f0,
0x8350836ea2b20dd3381a84947ef0,
0x80ee1d382821c4f8cf3afbfc174fe4c0470f6882807b2e635a5c4c6c7bb876858159481b520fb70bd0d20ff1c53b461ef70bccb9238625c3d587e3c5c3c5d3d0f2f602e46862b4d6a16b38164e05311d92962aec61940e9bee1f2eb1c67ced562fa642b380,
0x4078bd8e89278663471e81346b22cd0d26900,
0x20313e0bb87ed3f11c3da42450e95d05d77b17298ec82b3d8c8af780d1e84c5117dcee0983525f03eb5a442230045c406d132c3db2f3130abc2b09b027fd31959146b210863fc55b9b839909a440b7525810,
0x1d9effa8985454c0b1,
0x21910b81b903db01f7368218cd9ac47fc4e579f6727f2442ab717109bd8b730e27932153d2d260,
0x10182fa7e673d57a33968aef68bc4398777e4208e2990a8f65c3f783b010a6440b74b2525810,
0x90230f22ee9aaf56e8e0a90446b886b140f73b2b888b572f2c0639e69e0,
0x113e75edd1a1fc66309711501e74f43cbd8f93470e899fada5a3496b0,
0x80f3884f9d7b87edc414667b4a362e5312818488a6e7b45d6773ec1a842347711909c0ef603c61f4711783d94f97d0e0b32897ad6bcd0,
0x101dc3f5e7dbb56e23a27cebed014c679b8edce5cf6aee861379197e465a715aa7b31c52f03e6ddcbbc0,
0xa592486712bd66e02321064772f31c5c8c0,
0x80c7b9c7b341d4925a90dff2b5734bfed2b90b82ea1,
0x80e5f8d53d82098162dc9217125088b894c7f5e217cc8c68e9856ddf002c8eb49032dcfe4939c9125851551,
0x15d04081120b2ffc0,
0x46789f3ae21e5fa06c765a6e03c5b98f1a382f4bc515a8484792a40b9261e6d23406265ee120fe655a449ab898ace879a4f1c715072d4e60,
0x275f68043e0a4c194ec31fa3faf16b7e72c8ca5cc036615a0cc9fc620bfee26bf34d220e01d2de3b224c263422413cc00092,
0x66423f7414c0cde30,
0x2c796298112bd90b20,
0x3239d9946a72d6e283e39582b0a02c045ba0,
0xb5247239171c73821,
0x8cf13e75c4382132d2ca5f90097d82ccf9f60126292b89c89b0f77df1d236d1880a71a04073135c51737dc4f548ab7149819165fd5562d45463c94b31d73be56d67f0,
0x80f7f8cf13e75f68043e0a36ce5240708f0a5f98e17d83712d1261dac82995c536e24b4fcf6948aabc29fcf9b84fc7b578ec19749d92ff0f4203107e32a412650334c6b5f7932c0978c0,
0x9392cfd26e4e2480,
0x37b16e8bcc394a36d4c85638ae2abc1d448d754b9582b0a02c045ba0,
0x80c810dc6b63c1794e06c3c39ae1c2abc5683b42ec0b84a8875db715956e6af80cd3c75d184c0a8b2e94c76539c8d9ffa4a1,
0x4f903919aab4ec9d43fd375169430,
0x406230ff7161d5e0d879172c82afa907822a24c483f715d93f05ed923ad57bc060d298caa807074560542534e73cc9586426d012dd1ec1]

def stepBlock83 : List Nat := [
0x4067b44097315a0fb79ee0107d9640c42e2ca1381decf90c3c1766aa88945a15155642c5462424b31383be4423ff0,
0x101ac341730e06467585cea5192849593cc2cfcdde922f4046ef0,
0x1cb284c35fa9113a77aeeb5930f4d12aaf0,
0x73ead9221a5c1cd6554cb3d0785b1aa3c43,
0x4072485dff9c5733bc3ec159cd0621c4f9d7119024db2480ee1e13cf44fb49f8d002be0f34841715106ab8b4b17298ee3d09885b882ae2db7b4f66e0304ee2e365f239d93f706e61d1d25c5d587d0fb8808f646194021d4c238d9b7980,
0x28d105c4d87bba58db9d576f7ffdc7be3e683a9243e21b9536ae02b7ed7c40b82d7ae04b0f47e7b85c22d3,
0x101e8f47f73d7b8b92b1495563cc0c0b3434c6ef183c0,
0x20c0b3434c6ef183c0,
0x80d4798dffa2d5aea892526200,
0x6e30ad5d8eeac7650,
0x4182e31b0117b586044032620bd27f0fdae31,
0x2a1c16360ded387f02282da0,
0x80a30f2188e8b8c087a5c656e32376d71891ce1e60,
0xccf4a8567a2c1c60,
0x80cd29a676906ab8cef3b347052881ac8ad6a31a4244da6a8eac99340bff71528f3ba37f213d32a0,
0x2033ae21e490a4301fd8b94c76232625ec47848d78f40a0b8beb3f7ff71990dc1dcacc01e74eb5cbd8000f4beca93be20e8927acba68d6aa034aefdc68727c4df1d0c8129d532d1d991aa4fdca7533ad57e630,
0x3c4d2d2104a432d4814e0,
0x22052d41418f1bf33ffb262369e00,
0x2e9d6b8000720270ff7e701ef88b2e9d41ccd07d2cf49c1e1a0d1689481de8783b7e9ba954b8d48355c6b69382967fa1ea584f346a769614ade6423311,
0xa3c67f65ea5b6535d597590ec2630b7492ee1,
0x4060a4b0823c82fdd125c6d69386a60ccb18096aacbd51d4ff3babdfc1cd641fa9ccd1d7ba023ec1fd3d238c1,
0x101e4120eadcbdbd9522c801a9830561f60ee65907cc0465cb5491f23d970c4ace7f8375efe0fd0ce4aa21fcdb2fdd5a4d9c7a42727d80,
0x4066dc567341f6f52caf20420f41f6b9ee6eb8dca0f4cf6af5c6f7c6620ffcf339388a16796d3c834b1,
0x1310e4e54ceacf2287902da0,
0xb4256760eaf8f23a062d55c71706c04a4d30fd5a4d26272790610ec2d43709e810934c817d2f63,
0x203159cd07dbc930752283a0841e83ec35ee3837b8aec242dde3974a430a4b76838a86c2d71c98940ac27ee16a89027b5d12052e5bb2dc949eadcaa4d30fd5a4c0849a0b24080,
0x203b98ace683ede75c4389fc14dfe230ff0080846743ec1cd30953c21af71b15f072019a01461e45c4b0d109b571cd9498cb48747a3f59a1974e5eee7b541e318a4b307d23a68e492e9a3cc404ab72a7f1fd02b19724749a782408ebc0b20,
0x203b98ace6836b149d710e230428b36dc696e3a205c6220b89b0f7362313a7ef8db95fbd9d20ff14e37cf120565a689530542321ba483f73fce74a680e8e928779980ac61e1c971a94eab7e0,
0x9887270332cf09c7902da0,
0x1c9b782887b030755a130f83bf8d032e3b2bfc6c05ea71bb5b995a848479205aa40b9261e6d20c4d3683f4339278e7f32cbf15693b01e909c9f6182b692,
0x10188d443d817f8d84e3752129021a187a1a9e92d71691a3ddf0,
0x101b630ad07dbc0b95e2c758626e0843ec1dcce80cae3bb444b09fba247d8b8f0d270a6cff0d54b8686ba48490c8fa45ce940,
0x60205d8d88a9ee5dac0,
0x80c4675f7fc9216e2f3733bc3ec159cd0678536c68015f01dcb8a8dc7542703bda2f16f59803c4e971e9d1eb0d6c45b84591dada4e0f4004ebf71e51dc415e929286486ad269583a9adf548d2bed27390,
0x666f333c2ad3fee78b78b3a8b97d3e82511540168d89c6918a37a6522fdace48111fccb2fc55a4ec0176272bd20,
0x407a3de035f0c62dd71f13120a2928484e2cf2daaec0,
0x80c172b03af604ca7ddc7d68c2889610a0157fb6efd30644449fe5bc59cbe92886c50d08c50d42ed6b8b48d1eefa591,
0x275c6784e065c57b16e03d5004e8b0da3d34293a66f2064c4971f90880df01c7bc354734342424a24df557d39bb4c1dc1,
0x4fb84410c31d0f71a4d8f71dd7283967ec845bc0,
0x3dd0500d1c6a0d52a4a3213d933cade6422591,
0x4077201f8095b3e06e1d724ab9bf32ab902dc6744081aa52a21e06602add34966289349e0b260,
0x4ebe0a56600f1af7420a01280005aee9c390bda87f394c257ed99b0b49cbbddcc6e074493d11c54e469791a5366c6aa2260012ef9ad56e4132931e2664804a19e68e4edac486a9490d54d14eb589718791befcb61d2984c7934b1,
0x407a3c87e4c7211fdeee7985da436480c8d508b92b147660fa41d9e433c8f3168e558f33732022cd0ab1fd3491a519807847013675e6ae05932d1,
0x141e16e308e9a413040e70190f32cd1cf3494aa24bc8d2ab3d4944cc2ab8780355c674dd9012d67f44a42ed2fddbd2d9c2720,
0x8c27293732cf228aec2da0,
0x16af7215b9e0,
0x80de02e4326dc6b98cc23a7721d608bd8b71cc044b68987ea935aeb3a56f56934989ca85abb1842ab650ddd650c4d8c90b60e63,
0x6f715d84a698111a1b76949a61fb6b8a90ad21231366041430590e61]

def stepBlock84 : List Nat := [
0x6561b83901403a835d8cbb7b1722193b8c0706ab924005001bdfb03275dc627a77a439d022d1e6b912b57b9e59a39e2f2a928d51d6abf750bb483f5691a3ddf0,
0x13ae33c4a0280b8ae3fb720d0fe028c3c8b89606ba924745c845892e4527dd8384449dc58e99787b8867edb2b5898bc2d81687d5024d623039ec5c0,
0x9b3341f56482829f99ae2c14a34fe58a90f5b05bf8d251306947fc54c2181f11e3d0,
0x10188705dc7b546bbd8ba6ca63b8f08f448e26216eb916c171361ee2f0bd94403f8da322098cf5c8c42b2061878cc2d7a1e5ed12102c7441f0a68110fb10c7b854c0,
0x432a063efa0581fde01ba53ec53fe7f1109ce5ac05c03e9826c02e1591a7b7d2,
0x6508cea54a6c0582211592981ff85c37d1,
0x1a7d884427f2e20999f99e2213680508c90bee47aaec03c2c00b8cb8b59c12339f3f9ba2152142160572b20bc1,
0x407187d6d80f65a0bf731b017345973291ecaf98758713138a0b82471b94b7772fa090ace0,
0x5ffe9625151fd52ace0900,
0x101dc7b5b1b47e4ed30722078eb88719fbfeb3017723569f8dec86b323e2e23c29026cb695a0fb49c133cfc4cb5e878720255c8e4dc2e4834d92b0dc1ecb922b395715461181852953860975a2e1b13b6c8885bb6374bceee3fc94889c5bbf72499ce9154cf1c924640ae5760,
0x3aa0190f18c51d983e9710f7a59e63734a2e53f98098d9a8ea7f8db9036fbf886cccc3132f70907f36ad25c307b6978eb4dfc76d1a6c0,
0x656fcfdc2089fca3c97c3cd8661bd3f14328d2a457d4072c876661cc2a171d0,
0x109dc9569f6363c91100,
0x2036c6058d1f724d3ae21ee3da33f7fe0a64ee46b7b61e4b045d73c5c4785ce4433ce8fdce22a0372511881eecba07ec557259d580fb0f26e1a7e7ec68cf71f2cc4de630,
0x2110c1c078b71b73ee3dd97aa22b9a86e7357ec6c81542d1a858cc565c9ebc6c52de70b224f29f120413ce616b262055367dd6ca0,
0x30361e4b0db01e6dc3fead31b57329218440f493ea3b0a95c986f72b2800dc6e6b90cb141143801d91e70,
0x4001d3ad73ace76eae6940d55c190,
0x10de9586e0514a15c9a4277b27409c81c27086204a0,
0x20311a4a957d830d4f1c8ed1ba66a1bf61524bb203d42c6626c4ef607fe215127949c82ca939f120467f96485a279cd2cf920563164a190d130d90,
0x25c46ddb603d96c6d25e10b0a86b932d66481340bae4da1101bcfb8f7b938dec26e9e87fa72d69cefff3fca1048d98ea5a8a854eb42c7ce0,
0x53f9f71984d4a96ee9388853067f9b00b85640,
0xe8167fc2848a0,
0xf7445a44a0160bf7d314a09ec0d727d7bca4fe3f069fcdfc3f8978e019064b081cf54c10,
0x80c46dfd724978e0196d20320c45e728dd75a1a83eb3a52d27075670697ef6709280,
0x1e9d494581bc7aa70c11373760408bef2472572854fe2a2d2ca183e0dd0621571,
0x2035af43c391d38004afc3b1cf4dc07b29b0eb9255cdfdca065eab33c83159fc679ee5125047539312376ed9370,
0x2b243094bb8ec989137ed96b1,
0x19cb0937708622ed8192c01,
0xc4736f33c83013f1dee2ba2f16effee522b80b0d2345b8458ddfa6fb2e4b94acff0e253f71dda6ee8e22001408917e5f8a724bf157f32f5a2d23eb3a53311,
0x1110e8f73c08841d6b92fc58bebf15392eb47f32beb2d23a53691,
0x101eb926facebdc7b467eff9242e0a5c8d6938db9711e1481b79cae4eb10d9b93ccaee51be1c370277299bda2fa22584280e185c06f05862dcfdf4c5294f8777d8323ec4ffb94ea77b8f08fe52790ccfefc6548a0,
0x1bdb0948641702230aa776952261fb6bb2e8aa11,
0x5612e3723f9fb0640,
0x8881291074bf7641fb17ee182724b48fe6d0,
0x120082309400d77201d453f1e4295d36ef2cc11ce56a1e6b956dca953bd0631d96e5529fcb21d3cc7e36a4534b1,
0x14bc4eeb54dfc77c1a6c0,
0x27989fcc0572b5886b956f8f53f35c50,
0x2cb0c2c51ce2282523122dab5f6f4e89baee1,
0x16af72b9b9e0,
0x80fd675ee3da33f7fc9217052e4bb72a1b91a9711e1481b79c8dbc0c640668051879175c9d43fc43646bb905c9e7c3b4449fb958a0f3c020c5caf5208c7e3faf88cfb1e61569804c6b960c8f5ca944f3b6a7f3c26bab4c0b6512315640c49220,
0xb9738a71ed90635eb3ae33c5814f86f9126152c1cb427ac25ca7539844bf69dc739510320fe1f21,
0x92608d10785eef4777fdb0,
0x18fee412fdec1f7d218db571450,
0x197e1ee28807fa01dbc2089fcd3786ea3450d5f4a9101d218680e60d0b8e9ec1,
0x4063bf0e75c4389f19fbfee58b2bb8f6cbf333e4b88580f0ae593ec05251d972d1219075cb56e59a76130655e2b4e2eb7818c252c079bb833341f672c29fc6208c4c44bfc70ae26abaddb1cfd1c2417e2afe65eb45a47d674a0,
0x4063bb96c88719f72c5b8f6a7f5a64e670de0592fcd0192e25f60dcb2776b8fd7c020ff3ac8a34089353348a64ba2888303d7a0b8795db50,
0x101d1415bf86f20eccf96c89946a9209223b1b200f8b82991a49fa5a182ca67e0433b1,
0x163697e0a2f60fba83491cecca347b1396b808440b7525810]

def stepBlock85 : List Nat := [
0x723dc526e5cb72d58fe2f991930ad0,
0xb151660cb1fd7881b1b21973ff1f4a139a3a5381305901e5dfb8f6be72865a426c0,
0x10182ceb88713fbff682e3db5995959596694bf1e15ac6f3151e6c90804c14ae572e98180f341f53c28bbe81541c683dae5db72d5136a843ae0,
0x1019d710e27c67ed05c976e5bb2fd1d8ccf92e2f8f18c568d515fa8b970caee5e29b6dead8d98e2d38a3843dc8f2d0,
0x40772f53ae27f053682e3da0bb962dcb74dbb8f38a72ed9131ad5ec5e2b4e2baeacd391922526591566360f698068e136c83918946f9cd8946046195a06f75288af390,
0xcbf1875cee8e14277ec2b1c4d86ad581592,
0x1160de8a605640b80,
0x80c4621c4f8cfb8f6dcbe6ddaa7b45c4c652617121b190f4208ec2cc00c234024218cf4e729eec83a5fdcbf60bdec27730101fabb0f4fc8fd87d4050f02e2d60,
0x4061602393021e8419a522993da6c4d1f1b52e46923f88af635c55ca70bc26b332e4c448e934f04810abd8583239561e7c89b5da1e6a65aa20,
0x656240280a7116ea5a4ac5a50,
0x80f50fc786b01ac0,
0x2033ae21c4f8cfdff73052f0119e17df313a63619d110a3fc6b91a82c0ff2e61befe73a537cb5cc4587aaf0ac82baa6f4cc37b3132f70,
0x27992b0c84da025ba0,
0xdcc64dd3372b5312a5a87e5ae2cb923fef39fe3ec7bf7a40,
0x40675c4389f19fbfee60a230fe7b47852991b898733afe2ff9c7b7201ae4442b176acac8c4152ea16173091d230f7beb2b98a8a97a1077b98ecb6b557c3230fc78a1ee9c0ba068b588da73bff0,
0x80ee64227c67dcc14461381d3f3da94c8db3f75fc5ff3af7a1c078f635de6856461dbc1c410fbc3a5b2a1dc5e3b009c9f61e9187a9006622ca972b00cd40536c9d680,
0x42703bde8730f05dc425b2b01f5436ec08a8272944d622709088800,
0xe3c30f1ac2f649e0,
0xd97255fde7dbe0,
0x40675c4389f19f730511bafb992b1910246d9f82e44c33a2017181abc2a35dec5ca7631ae62e46ab984c4f35d09b4d31e84c56b9582704dcca43fdccb474957d7318796d69185efac94d8262963af445e5130764c94fdc4f855e422e6625e130813224de03e0,
0x101dccd44389fc14da0b98288dd7a594bf53f3da8dced9f867f34c6072647640230f9b8e488d4b9cd0001d22769384cb9948bb23157fd74b7765cfb5dc9a531c1bba68429cbd465b98d26204f7820,
0x10188dd3fcecb1fd19f9173e077d7d706fb89ed05a4c41c7affcd24dd6e1c51,
0xb245171947d01773ae1360,
0x26214040ccb74c7d50,
0x80cebdcce467dcc1443ed0468d77f88cf0a53236ebd2ca5f90a33f9d3b89f1f4190d722215119bc5dae32e48e4cc5dcdd6d0a1600712e35e9e463ecd6598b2e7db99ec0c0b24e735985414169e5c5f8efd97d578dc7b4c7134ac6210255cd16e6834809b61ec1fdf1a039a1773c882629642f70,
0x18262cb1f4b1bb020f9392043ec24d3d204f61e9d0a4004a0,
0x12a03d08f24ac72bcf1c370eeffee69b34c1390398386288404a2700,
0x7cd05e2899b9fc29a17334ba500c48b2d361988680,
0x7cd2cf8bc5cd44fb86fde678e86aa1dcd5693a9dc70613dcd126ae2632c7d0,
0x4fb86f8e66cc7c80,
0x80ee6921381dcce467dcc177f80f1d711ded84b43e3c4a646dd79e12e0167fce67f13d1f6c4e208710648885e2ec5c009cde5dca161735969851a6ca6be8c4945c141289f409dd187a8dcd77970f40eba5f0a13904c5963e9637605ef272ad8aec6fc0,
0x6f715d1dab7aa1392ecd2dad26aec2720,
0x406da950c23742a9267a3d0bf2c5f3b8dc0f41e318d725b5cd9500bac8262963a7f12a8934aace54c45104cd964a9636ce5ef272670aec6fc0,
0x16ae5e5d654b1d0,
0x80c475cc6dc312a494ec2739428c6c8c207dcda46b94d9839f765e63a93b8b657eee6dbac57b8ae7c8947693c68655cbb36efccf37ed1f021ab02ca0a8752ee2,
0x40773616af0a8d77b174d94c7773396a328cfb98288713f82875ee692230ff13cd8f448e2620a05ece729dc6c3382e44db4d2880d8fa8b926300d75ccb58bad72e6549ad4a6a1080f335c7a64f212305e26b54f5fc94dbc00752e6e3a3e52628fef7d64c912e4d0983283f87a20c834a898136b6064a2a62be55c3e1190dfb076acebc82a0b20,
0x32e4d0c8ebcfbe0b2310b98ca0478d269ad923c2f32e0,
0x267d838585cde51fb0fc78a1eb5c0ba679d616b2479ce9359fd020dd02cbef9963b2c0d0,
0x1acc69f8ad7c7843c1ac0,
0x43218a3a59104cd0,
0x101dcd8467dcc1443eff3ae233c20e675f7339b9a4dcdd6bd2379a522999dc4d110acbd1ed8c35cb391e114c5c1617beb23ce2a47f9737df7f1e492a086fe340849a48e65cdad738161e8fe5c9b330c4cbdee70bf7c62173190,
0x262149c8db93a9760053cca8e450b3cec8b6abb0f3b803db1,
0x1952c8d703c058759077152098b9c6e0e51432c958266ece16313941f7d84087a449af7e13cff1c00f3b4b1,
0x8d715044fe4610a03c70de07a0f4ac3ffb9c8ded1da69ab7332ecdc19585016022dd1ed1,
0x40725dd5fd58e697de771550643e25caac2d00904f40849a0,
0x22def715c11ab7328ec478bfe5d9b7399518c84f49a240408c080b20,
0x2d6d9fe17d2ccb9ae1238ffb526ca1ba0,
0x2030b0a8661e45c0281fe0e8db8d76a50c2468d7c025dfb03dadf373955743eec1e5f13f38cbd43b9cec6827ac854ae742a771a4e13f0693528a1408964a85975e1f11]

def stepBlock86 : List Nat := [
0x27de08cad16563a93b8ec7fdbec6b12f79082c86f6b8edac527cbe007a0,
0x80c4633ee60a27cebdcce6e6eb7361b9c4dcd263619dd78734ec17227c5cdbb9d071806b91aa97356c5c161d3b9d2ba7000939c80f5cc46e702bf1db996fcb31a0d6017379a6184294c65cd7cb0599ce91fdfe7f7fe934f4915128973a989fccf8261bcb5160a7a81107cb19b51a020daf86c24edf9286700,
0x4073a00b42054e890809d7ba16016d2dd3a928b1b02811f0,
0x40713a136f838480d44a4a704fe37eafef58eb1af9c67141580482c77e37bfe010f40a7573b1632694006f0d42cfa92891f21a050b5a1fc0,
0x2038990d0ef8ff4dffc8432a5bcb660,
0x101a5a029411848b9401e82c204d60a2f0dbc47c0e75ad8f2e9fecfd362b28a830dfabf606dbe7bcb9dcd9705d5706e12c6b49402ed210deb19ab283213e0e707a58c4e2c960,
0xbaf4b15bc2a71e10e54388dd8719103af242de2fd24d59cb285cf7d0f36923f98f0079727b7db092ce1250685ef96d3,
0x10182d061d3abf2d70e431003c35e0de5759fb7025a3b926b4940878d4756f589a8e6517b8dc022e7824326f7df7a030a1d82f99eb4b71d0,
0x101dfffde1df8dca60022b66318996fc0,
0x20362eeaa35cf252591c98ccb64c094dd93c10f399160bd6d61ccad30,
0x80c77e1c609441b83d1a93ea9d2ddd52b2b0374eec98a0ca0db2e2aa491b4872973cd1ae8db4c778ef5ff9160a4b4f02395931541,
0x406030f7dd397b0000722bf2d736ec745ad4370b9dad360436757a129e743bd0ee77a83159d6586e8f3fc05cf154ba4e09bdcf45b603e978580172ee740778255ffa40b7e0,
0x20305cdb0374a00960,
0xa0c56793859652e0,
0x1018003a757e0e419e27f7f80f1d7a94c78d1cd8aa4eb9eadcc567341f6f804b9ecebb07a6590ff434946e2cba5245a5e760e8634d73dd3f60523d0a4f08143db907e973b921abb07384a8f7400,
0x101d272183109452a3c5112c22a676513b2db1ebc654eb0b4b926d6cc89c5a5ca41c8066021b8b8e2,
0x2da839d73e5c1c2427f1bf1fc1a8b5a21a0,
0x40673418fb5cfa4163b8e306f81f2fa3c11132f5976ca0,
0x20305badc66dd81d0384c11e11fa514a4d84a5d796b0b22860,
0x1019000291401e806f2c225c36ff753b9f6f4ce4073879ae7e388cb3513998491a254946a8ebe3e31b373e928e20e0,
0x80d3a0ff0cb8761cce7da113879c0d15e9c20fa120dc72b248bf145f4a2c248bbc01bc8b88da703cd525148c0b7ca4558183c7de72e61980fe0d348b6430ad6ae6ddc4e46edb396b97eefd32cf1,
0x80f0709083d4e107c9fc3cce359a69ccd7323e02498d1e10d12b3dcfe5b6421d3964ab4b6ce2f713953a6ac42d3151,
0x80db603d07a97d730582ec8c1a733c5c5cc8f80926347842a6ace45037528a585ad9cd582720,
0x2036d4fafcbd428450b3cec8b68f3eac43975d61a797c1bb201,
0x101e8920c3c020f2fce619babd9d31dcff55f9881be64dd395ae803e1e502e80a48839c2ad1394528f334e67b38b34b984e4125ab0f08b6573dd0,
0x20305c41041a89bb84241a434a6c330ee9c9e7ec6d575029af0ac21,
0x2031ae8303e483dc64904fb4c6ba0482cd78794adc60dcdb9b7d3828f7c565f130a7c86e441740d759ae13602b14315345f22842e8116b5f1,
0x80c16ebba81dc7183736e40e51ecbe2606b84440ad2e792a6ace45128a58116ece2171395ef7906706fc0,
0x80cdbb570ff73dd64b18db9faa0c3c020f18d5ff2b5795d046e62b39a0fb7ac819d07a5d056e80a39c3ccb340c067e91a6bce0,
0x1019cd07a24cb07dc7703d2022ae83cc16b5fb0,
0x80fc38b00c54a00b23171797a0cbe6b3e37ab0d3872eaf61,
0x101a0c18877236d06343794768e604e47e65b50b6972c31ec926f74216d80fb27ea3b34e5d9ab997155d580,
0x2035ca7d28ff4dd0957fd6e646c30da07cc3f6cafae3156f506366991f6dae646c5e75b10eac308556ca1ba9f8fccaa43151,
0x80de00c6aff95a2eb37429059af95b8c1bf879ae8c70e69c29e8e61a818d2add0f4b8aa84e3c816d3571,
0x5c61a40dcdbb03ac253853d09831e37e0634ab77021be33278164dee595ecb476ac0,
0x1018cf13f1a35dfe75ee7c35281fcdb8d76b7cb0f25822e014190574ba0c8b7bdc57612d0e8bd671619bc011246125241dcf2a554b742dba1886f1e82c210002db7fb53eb94fa4da96b5dec39901006c18d30fd41e0427f3e70b25482860,
0x2030a0c1c2428f31d2521bf71b5f0d40ef644bff1d4932ac840e05bc0,
0x80e8400b82c1772c83bcf92ffdc94dd2cb1,
0x203258ef2aabff21a91a4c842905bc0,
0x407bb64eafc33f7f9bb69d54ff7314e9fd3dafba208378dee7edc35ab98893e1a486420abedf2bf0,
0x101ba719f7445eaf275dd03706fc9655e37bf573110,
0x20319f7435a94dfe75d3f84d3070fe6dcfb90c04432a54e766e957e73ee9e87ad7d8a5c0c78a4e99fd6574392aca4ea79da1dd0f5f42e892c9c17369e9c1b93e1ad04b4843586fd15757e6ff6fa2d23fb0,
0x406bc8a693197fea8ad78ef2ae0df739bf35a46482a6ac0,
0x39416175ba1ebe82ea1,
0x2039606c2e01432c75f61657451ba2ae7a28f18dc6afc77a9d5ff0,
0x20319e21ea537f9d74fe1bc86183f1348a65080839cd10ac832afc03d43d6b82563c341f667dd167ef8dd2e87b74557d02e654c7b87dc9976e8a2cb1d0b20,
0x18181ee81630c67a0,
0x101b4c778ef5ff49253a8960]

def stepBlock87 : List Nat := [
0x406afc03cf7eb233aa9c2e8cb49cc7455df6e44e47c6e979225ce064fdd91a8e5be534298dcfb8d1bbba131ca6d23541,
0x80d5f80796b90e93b1798d5fdd1a7074e0948e3698ef1debfea7459c348050f95d5a8328e9c95058188faa706128e1,
0x40759803cb5c390bdadfc61264532cd85a4e683ed6a7135d1862742095746db98ace7dbe010cebe207f9cdb294983ba34c5d955fd7028f7400,
0x15dc4e97b177d70,
0x20378c8b928643147660faabba3a8f334d66877a3e1248ca18d307a709fcc6c2acdb33018254828e8fccf5e0593151,
0x80ec1cb0f5a01b054be3e176d30,
0x203a94c9e8fa5072a3ae27c438cfdfff3b7f7bb9e46aba389e761e4b08fee8f226c3dc618cf454cc69747d1d8ab0a40d650722af3dc5a6160,
0x101b0f9ab4a26d51f9cccbb32a5df2c0562a63744644786acebc82a0b20,
0x40752875c43eff44e1361ee2f0b60059af95a3cb4af83785f87b7adfa35aa782ae2ec440a5ee90b59803cb5c39254abb1503173d9816b9de003f0,
0x153aea86f40da503a1e0cb1d26c0b22860,
0x101d4a1d710fbfc1603cb5c390dc6a0de453323f628d6ae7b212d7343c21b1a43b26e91bdc90dca189b03c24c0a66136111567cc0,
0x203a943ae33ee89bbff050722079b1acfe8fc9acfac9631bce57bb9eba2e9e7ba4082e5760fd03c71837fe00a840e35a4fac1dd226e922c3d1fc76a5e318a3ac2c925c9c5d5022dfafd24864b3c558e735c99abcd57a7e0,
0x5f61381dee6da2eb85426c7922863ae8be13885d02250,
0x4060b2ac09c0ef7a3d61ad89063e2ab6a1bdd264e6830f4fd88fa7924843ae05a09c8112ca2350bbb02f793956c3c837e3cd1,
0x101cae9c29784e07749dbd9001405115272747585313602243543424247d20fa76b9fe50d288d0b2ffc0,
0x5d727d0d53284d890658682865ed08594df57ff2407a765262b23,
0x10182c0f0d7b8c1b84e0612c5c54214e06b57bc193a68fa7a45ce94c5aba5090c1f73a9e84d0446f327f0ded9c7bb47cfe3e4e043b78c5966e94a01d360bb4fd855503640,
0x434b79976bec134e05c67f1b00e06f4208718f08256a14f501459366f37012b6f6bd999a621dd3b9db40b36c12876920c5478ba2,
0x4064301bf7993f99f39c9f435407ba56ccc96371b8cb93d8689beab767374306980,
0x10185f99e252183e834c1097370,
0x40643199c3784e069fce6675dbd9c4687274d1f6c4b0d0d4e2174b13eeb951190d0330dd974b55db3f8d8025084edd50d90e1049d5db26cd9060f9effe1a34404b2164ab7f009bf6ac82a0,
0x406b084007a00a41bc03013fdc4cefcfd36ef76b417c61a7922838081f6c5a1fc45c90c0,
0x101bc01c56891f739dd074c61fc3d01802708dcc05bd7b2da09c0,
0x4061fe5f3b79de20c3c01f7ba6084e07d20634784a975ed17b9f6d4596a4e1cc5fe5bc36059d16068119054aea1,
0x4078b9e48fb01f51832e1031979820c18ba773ae1750,
0xb175704c709c81c27086204a0,
0x40647ee993ec04e927c9bdd33576a274c8d34449cb0ae62a82e4f7e6132b2551828ba3,
0x101d4a1d719fbfee92a13818b7bde8701e22c274d1f05d61a93b1e362ae952b9574b9186ba5edd316e9a3509e1e97b1b02700f5df4d0f8849a733696e6eb98bdcd308617ccdd9f300b475d9841390b52c7dd58ec02720,
0x2c6d4bf343a6fa10df081a588497b9c40b1cf9536e000,
0x109ded1793a5d3648fdd326016adc139610,
0x1ab849597170,
0x2030999794d7ae60b7bdb0948ae49d1619bc377a20972acfa3fd3d9d74dd39a0c1703d2e9c217df49883242e983539fa0de0,
0x354491a80,
0x80ce683dba0f49f04b9504142024a6a890974e910205aa747a02fc008cdbcc1,
0x406204f014e863b3c5ee57f168d2c53973b1e9acf7a0156aec0085b24883b44a0f1,
0x80ea50eb89f19e03d74d536e59d46bbd8ba6ca63bfd2332e99795890282e9ca6bd7330780015f8390bd9d3dff8872c30161e4ad939a7c344956ba76dd3c4378a008fd4945ca820a174e93540,
0x30461584c0f1e5fbca65c883e1a81e6644060f8e6940,
0xa5c5d946c0e75e71e6f8e0606940,
0x406a34dc785d3e5079e01209900c731967d74fd636a5f9a1d37d086ed2d5ccbdc4611cf9536e000,
0x101dd356a50eb8cfba7a9b7298ee06c3c6682804a03fb440d7ba80dcc567341b58a43d22cdb7195b8ccddb5c62636e239c6f411e60600,
0x161e02971818e80,
0x80d7aae673c9e8f1c881e37d0d3007e3ded8704a2ea12135aff11dcd4e9d72dc8e81,
0x104a0980f341d56babf5275d1861d5b7fcb395fb1a3e5754e80a0ca3a725411564b83300c20,
0xb147660fa3cdd780c0165c011cf90,
0x101d4a1d710f7505ba6ae4c8b8e440f68f5dec5d36531d91a32430e44894cfaf783c665d32f2fc735f750d892690f1798eea22c3d1fdd4544d87bb2e8c307b8acf5747d2a66340,
0x101ca7f66cd247e03ccf070dd0c88962c0e810bc29e08398528f7c571e4aeb62e228a39a2c15a5da480e21eb6085e2cf2,
0x101e4f47e6971319fbdb0e5d47426c3c1295f96b8145ff99fdcca74a3ce5b930a79650ea3d5f8051,
0x2084430e9d5fb289afbabdffc0e07c92d0b55644bd68ea8b97a659dbc5554493ba32a0e00]

def stepBlock88 : List Nat := [
0xa3b378737b3e536f8e6940,
0x583cdfba92e3c0173761,
0x203ba8cb070424ff52821c67dd35456a35dec5d3653b9ffa4665dd740a00bf75211b8c1e3ef20e193ac0ffbca65108dd4a6f7d6413ba96b0f65eae66ca230344c5c0920,
0x80c378215d4c6a50438cf15b644bf01609266920113b22130e0003fd26ca7751d0a00,
0x101a6c7663a048926907ba8a81c0f731c38f07752f0,
0x58e00e1785b9192e7d0,
0x76b8f765d4bf7b054a1860ae00c31741825fba9ec3e52f98e315c3e651a28180901cb752151ef10,
0x4062f91fd8a3b91974759856b4fe70e5d0,
0x101dd4e6ea82630,
0x663539a5229947ed47561cbaa2f39472c47baea92619a7d1e5120e7bc157442a2b311,
0x181b0f6690dd5365762e5dc79c536464606f4c0352e0462a70ca577f1f510,
0x101b8f38a6c8a0b486f69f05f4b81a8cd821a41b920de2871,
0x1019d83164c197ff1561645bd1f99060fda0,
0x1019cd0785c379755999c1ee30cc228f24efb437d2f1f99572fda1700,
0x80c4d96007ba0f73e48618ae5cb89e075df317ccd35dcee97b924e75370,
0x10191f98f74cd15689b4c77af9924be632a95413f9769dfaa47fe1430590ba1,
0x4077531f5b5196a5043dd4d4ebe0a6ffda08d1acbf34ea79c9adf2804d51589cbaa880000f13a5d555a0fb49c45e45331d96fd1aaeabb6bc5e63bab0977d6e76130652de2ce0603354f7a14d0db5d59697b1b2eceb2ad33281de0,
0x2d075e3297e9b64a3f0510334089455919bcb8d881fb70065537d6ea3472839cabb512,
0x101c7671302c88012aeada73432fd849279226b2eb7136b603ae2bf01d9b420a66acffc82a0b20,
0x9c53645270a60,
0x4077569ba98d4a087ba9a9d701ec14dfe0b95cbf5cf85837719675c0d8aa7809693235aa709522c0d1654eb7dc8b983a8ce94c5ababa8d5117bab88102970,
0x4077569ba98dd5e6a5043dd4d467ed002e064b00786bee7c2dc69645c51c39a5f4f13341a82817575c8c11a8ec9546bf617e7361900e0,
0x407757da9413e21c679ed31949810f11ca7e8404684f44fca5ca64b159577fa8defd00f5cc468d3213d1f7b0,
0x80c2693e84047289625642def7a1d848e20c393a511b573ba4b80a2dd2b6dba8a5ef0,
0x40603013a7e7b45b0e3c9bdeccf9e05d614c3c17a605dcb65573ba1613325f607372aa272698a164306ba6eccbe0280,
0x10184f8baee1fb3aaf7a1dfc09687c4e9fb2aaba5ad0b37635d13865f2cf1,
0x69f90204c4700b2f78b30f05eeb1b3afda99833bf46a0,
0xd3f3da099ec5bdd6448b2eb1362dd0,
0x80d469b29d0209433c6e176c17e2cfcdfc722f34a6ef0,
0x20378af3e2381315e02c7df7b5866f082e61ecfaeb3375953d8ace7dbc0bb2319d6172744eb65cd22bc19b94a0,
0x80e529b6d5270f412940119b0,
0x80e8773edecf100971610,
0x80c392878002f55cc5673e5c4ea8a329d2450b6283a1e8e6a18f648540cc31866eb427e975a5298ee239a414e5812e67940,
0x103eb46a74edad221ca4afa052e65d46adfa5d81542,
0x406bbd8ba6ca668c644ccdd9565923a262488e2eef6cbcb960638624d81631cdd6b65a8a3a14e8f405f80119b0,
0x406fa0bbba1e8ef1d7adff0087a00,
0x2031d026f6fc0000790095f806363e3c7595d6d6fa3bbb30807fc01cd29812e377311b9c0b7bc77e8aba07b6ed92dce631e6c24edf9286700,
0x2032e6a9aa61484ea3855ae629466b6d4348ccd54592c55d63137acf1,
0x80d2e9765644bb58d001f1561,
0x4064b1df7fc682eb4292c7e9559438b40,
0x406c561b60cba07e618cd55ffe6a48d662bf07269517b50f15e6406c7aa4dc21a4b0c056288d3e0cc5d6c6eb7375c1badedd90c523e44eb92e6a18f64957630ca6fbae286704f6388cbcc6f78db51f72c621364b2a01,
0x1c143afbfeeaf352803d59821c4fdd60467d085276c508e53f3da632615cc9868e49b764dfafbc578f92eb3b0c8e44e9e8780040d2dc347fd0a1755d6a6eb9327cb99532752d774450,
0x275f7fdd736eaf352803c27eeb0233e93b629f412e80f29f9ed30ae74731e02c1fc1f78af5d676193f6e9e06a850baaeb52d7575c1a160,
0x80f050ebeffbae8dd5e6a500784389fbac08cfa4ed8a26e1e85b0cb02394fcf698c98573261a398f073f4ce1815e3e4bacec324b2b5d380040d0ff2eabae489414eeb7233116405c03ce694c0964f91b9061ac0,
0x20351a6ca7124d2aa12867844c4ee176c17e0bf66fe395b9a5377b8e1,
0x203a9410e75c4fdd606eafa33eebab7121a7e7b50361e45d66e9198af2afa905194c766e3da70d7488d2e552dc70fbaecb97b60d6a6274c178962a6f5eeeb823fe840b99485b64150,
0x1018ef472ebb26f410acddf183d56ed1b731,
0x4dbeb55b07814c657e68681909a7e8b75124d8f789514850ba1]

def stepBlock89 : List Nat := [
0x40752821ceb89fbac0dd5f467dd756ebba2394fcf69879170ace6836b14bef15e55f52067418a76c59b58b8ac91ab4e38badc46dc6842ebc203d642ebcb27d1e63cbce69117e94ab5acdc042b76ef0,
0x40655527c6d08591e52e691a141fa1bcb5a3b20febd211fc84c6bc27849424a28a69e94a3becd95c1,
0x20315a0fb7ac80fb5d7b76b92144d49434e918dc27e91ef127890a6bc0,
0x203068b0e1dce5212e68a23ae8e97d8287a0,
0x3143dcaaceee5797940,
0x3b5da7d3ad577d96175f50,
0x80cb6fbd7a8fb056734187a6bb19dd410a27dadac1f0205e604fe5057555c15efddd7c546531dc40d6ebf3c3dcbdd7f4ce84a193f6c3ca3241,
0x375dd62a289444a6ca2ec1ee6ba7e926a43794dfcb94d67c45195c5d51c513b23840ccd1681cf45769e52c1f0a18cd966410193bc425d1561,
0x20359255e211a356e338bb02e9a59bd52e9e201000f99101a07e08783a2078e920709f0af0e81,
0x10196f5d04a0d203fbef8c255cfddd824238b6135074acf8cf9fb04fa1b1a2bc6045d5db07645f93359b39e56e69e0,
0x203331ac7f92a62c3d472c55f271b43b43023b65c899e6ac91cbf9564b6b75c60bc7,
0x155f124dbb06b731,
0x7f48fb8945d774cbcac48b25761197c4b65a62aa1cca1fec3beeec2a140dff33e0763a34836881f94d67990928a14550e4c47526592a73d3e2559a0,
0x80eebbad3e91885cfad53061fff0dbd1a02becc0330ab407c0b7fab582028de22258bc5c1a2cb3a88510,
0x39dea64dd106d7680,
0x10196e071a5d69feb0f25801419a9ac22e7de7ddae631ed9254bb00bed94c23c2acb4aa391aef4d94c77fa57619331aeba2c96b56d78962a6f1da32ad4edbf733cf9aec3ae5c413ee8f509334cb2ab93c2f76250d5b0e2ec4264c97481ad78840e282001f04032251465cbc340190,
0x407a2575dd44edae174060b081bc7a0768720848b61fb23f133b65c872efdeb63507a86a8435c9c776b46ac3f8c7865925c351a09542,
0x40775dd0da6580ba58489c31d4e43f75b99b042e42760d40d110d39648006d68ed1120358ed86f9fbf6a39775668fe037c4f50cb1c0bbc9e939ab31e38c1,
0x4065b71f41696c838a0a658423f33d3e280c0ffb92a1a830885aab9610d3041962245ad0fe3f70,
0x80d648351b70906117ad1c3932c37ec10d3fd71aa44cc1745050c9116bfa60fe04497eeab74bfb5a74ad3c1252411554f1e3f96b593c4352e511a841e0,
0x10921a259a21c0c60,
0x80c7c9e0106085b5fdcf75cb0c6b2cb94fb74ef085c0a5c905910867a6dd8e63f12515a399c03d40d2275c532c4881a423c18cdf193523ee6cbea133241,
0x203baeeced86ec63cdc97039dafc3fd4d8a6b3b835d67c37bb1ae752e75d8f4148a00f43039c844d1e14f1a5c133654ab2f4a29431a516b23d16ca9640dd8e5a75b24110,
0x80da7335cc1a2d5821e5b23086080,
0x407afc2389ba6f6406453966cdcfdd9166b227c7ce30048f6c92248224f36387300bd0c67a8b6e6d869e9bded97dd19b91a90f008f4cb2951,
0x4065be1869f48473845d927229f7f5db52fca2f824502c93f052dad585cc69c6c2620c9d60070f3aa11,
0x20323e5b69f4d785d8a64fa6d5795d8b6ec621fc6bdd93676c37641a9ebf51a6c771e13b99e51035620b8c4a443047d307f0225d82b74bfb5a74ad3c73d2aa155405035498c1a82161f20,
0x203bb2896f56a9786f18442c55767143e4f00d2d2c4d39987fc8a72c31af72e60d16ac10f42d16d40fa7422809c1021e601c34459a0920,
0x527d2f2d4f0e1bc6e550f479436e078714c499bd75690ff93035ecf01b0d22f09b99842,
0x4060a1dad0985f8d3d9b3be0,
0x80da7d29b1ddc626a66fd883e983fa249a67d765d3548821a82161f20,
0x4063e4f00d3e9216c8a72c31b4cb5729e42d68b687f08a0cb0798352ec7373dd91fcb7d1,
0x1018291401e82c2527d38d76d0253c2a3c3986bf86f28634a2d4949979958b27923e17d26ca01c73649a23a05d8e5478f33201,
0x4069339a0c6bdd5a60a03d0ceea6f1766101e3ed76653d05846d4fd8e75d9a4352120cb0df8fe0d45ad10d3731,
0x80d7a9267341dd9648fdd9b43f90738a1bcd3e0a65847ee35181ff64350b55b5a32c1fc0,
0x406e3c411cbb164950de1d5849d846956e58fde27dad3e9e6e244b9076944d76713561a83b621a35463cb5a1dc971fc0d432c0,
0x3091114d5c8c681a8bf421a08a0,
0x13f449421a1fa08a0,
0x20341f6f2781f653f2dd9e64bb151,
0x20365849a0cceeb76750ff0504946f0abc5bb3edda04a63b88a6c2557f4ec5c851eab796dbced62168820,
0x407570531dc4614d52217a87c6a1ca7340190,
0x80cb7039ac19061e4b045c028335762569feb445785d9557a9262b39dd9c75daecb21e91bd96036a1b1a47fffac2252a7f742d7685916188a428c22c4d1da0823977efa33b611a338867e8913185da254e3b79681340aa19635e06a13c5273f447a21a3567380ae43a028f0,
0x1d5e8b42c974ec0d480032c6301540,
0x20302e93ede6184d09b5769131c55eb7e01ca0c90697368fce0c98c1d004885514799625b06a24c12f2480,
0x20322e43d264051bc36929b293eed2b4c847c764a1bddfbc137c7f06973c98e5678b42a761ec461299b9bc38c0912771541,
0x101f375c626244a96de5da72128de1ca722445f89dd9b7180,
0x407769d43ff1f7bdd74033cb34e28f4b60,
0x203098a3057a5bec14091442f7e21efa77394e4308053e398e44895c63cbe6cbf1af9722]

def stepBlock90 : List Nat := [
0x10196d47235de9b298ec281c7a205b04c6f4194f77c2dd83c9b44a191ebca040b59eed43b78ab56a8fe45f76a50aa068c9fc70c2baeb468a2634d2f60e50,
0x1432b7e9251f990d454832c0,
0x4b729d79a3014ecac21586f76ad0a4c9a9747f59611a0d4867e9963180aa2ea1,
0x101ab7ffe6381489b5abd168552e31acb25b06a34e1964000aa3182ee1,
0x3f7cc39dcbb56c370,
0x20320e2342453fda7c9315c4634b636655a0,
0x10196c171267341b58a48f9176992e2acb166d86c6bf78db8dda66ed52f67d02e4d176b1bb5adbf92ebb5cfcc979245daf46b9455e140369047e67f69521661b47d5a919473eda9e388140188b1e1150dbd30c55ac2267a2a6df6634d2f60e50,
0x80d7aae62b39a0da222acb76c1b10a5f0fc1dd5e8f292709b0f07525d14c5e3c8b1ac56d7e7297130acb261c8e83aaeda8a0ea542e7990cc7f0,
0x2034d8ee244b1035f2f9ddca425f94659baa47180,
0x3464f5953d194ebcac1d0,
0x9a7c9c7f828658a02c85db351eb33de18320,
0x80cb64b045d0319a61e029768d05c498ace68fc2fd6eed8a430fbd5e09f887aaf8f6cb3132f2542423e68a62d046ee0521a7af4b226ddb275776d1590268e1e7a823531f93c33f5cd32c612942a99b6bc71885c6a777975820,
0x29dc6ac2056dbd0,
0x96c2914baed6a638108e011718d5e90e596702e9960fe5db67938494d148fe45bd670e20,
0xfc35294d101b4572840,
0x20361e02976d525822e19abb46d9696071bd57b4410f22e17493c3685a8809859a720ddcc201fb6e27644d1e65c82506084daadcccf632e289f067162b37bb6e90c039d50adddc75f355e06f8a835db84f5393a4c0401244c2b64bfa4becba2e05d54832c0,
0x223840493f7b91f0,
0x80e039276ba11a7cef62c31b5ffd3b0e18522b47b6a3a29ea8032034634984b60,
0x80c988839ea50c64cc6bc9dcaf29dc5f8e319b0,
0x80cb645c0290319a11c2190ff8e3ab505ef1176e5bde61acacb6e5de67eeddad9a92540700588156ae4f457bcb86b21f0b8bbc88bea5feae08c2deede207163f52feb37cd810d21,
0x2032d91730f014bb6ac0c66aed1b76e555f8b51c8d36531ddcfd740bf76f50be34e6395e8911644df0a718826884ed52647b9a84a320f26a68729c9bc44a61c2fbc6ec4264d1d9920aadf480d1171024ee0,
0x80e128e73c98d2236526f01d8f8755f78ef7e028eccfc766e034638e309dc559b98c23,
0x32d613b44b8c2443211,
0x10196f17ad929cdc7a47dc7a206adbbbe3904da6085df5e496c890d9d97ee4c35826884ec42b478fb91ee6ab3b685dbf6a91a7230167af88636e26f416a04202f613ead5a38abdfdbb80b0c10fe3df40740612ea44cc23972c6940960e5990cc7f0,
0x81c0d72fe33e39c0,
0x124c20e035408930ad094b636655a0,
0x80cb7ad8248a391a6ca63b94f7705cd0d5a0f8a5f0dcc221f83b9a58ea93270983a5ee319b87d706b473e7cbf0032456e5821944c707438c97a7bb86ddc260f52a1fc9222fb747d55a6342a60,
0x182f07a946801cf244b6ba3eaad31a1531581,
0x81c0d72fe23a3f0440ae20,
0x4065b4dd77bb8addc64930839ea22e4ff727ae207e36644055a2a8fd44b69662b37498f4ff3d265122728c4cb7f1,
0x80cb74bc3e356a53c3f42c55761dc6112709962adb4c97075840d2df5ce1e55eef2f0b4b3bb8ec600642cf328d581de0,
0x4075b69f279fe07eae23080ec6080,
0x10191f512eef7533eddc9627c7db591ed9fe249e6c02f53f2db9b61a846f7b65f59b8871ca37e7778c4c9541,
0x2030408656f272492e75dca58ccacd0ddceff513bf120f276b11de66edf21eee7dc72884cd97d0,
0x16d9ea107bb9686a470e4cb1c6a91772520c0,
0x19520d430832c6087625484480d8182b0e3b1d330b072b1a1d91,
0x4065b78c0406dca75b44b88c01b4610aacf2a886e31450d77318fec20e55d8577354925ce21a1de512e84534d4cfa56c891c7cc1093cd805e9d413020314c2ea1,
0x2a1e60c307a9b1f39ccc1e4861928160e567a55a6342a60,
0x4c325020c091156917a295a70,
0x80d3689092da270c7569c69b041f80765710bc1,
0x4a32c92ee82c75518a0,
0x2032de2f1ae8f1928a14031ddd16ce8c32ee93b29128bb11ef16bf2155fd47d194d9e5a9e4263203eeed00,
0x40601ceffe61fc4906ccab528096c48493113e4f5b0,
0x20394031855a4be6cdf9eb8a7f93f1a6bf53b0,
0x2032d90edff7c62f31ddc848fddce5b7773dbba69ea70f20f31d6c35ff3f9dcbbaac37bba29436f7bba8aa412f32c0d40,
0x203bb88b4409223fbbac85f64ec78d385218e57a505a4101f3a443f765a9745a1757ab7337681187185963e60d4bb6e99647f1fc3d4bb6cf270,
0x10196e6b2edaa45c3204b0c3c05066aed1b0369feddbe6eebb29c49010a571a1bd83e67b22ea21337a483fce40f51a6ca632567977c46927e97f28b81b20d6bb848344fbc54398528f71e4cf8a2a552e970,
0x406c5d36533a22ceee60a072dca8f3cb65328f3dc2e00]

def stepBlock91 : List Nat := [
0x101aec3b877d1c5ffa3a2ce374fbe8482e00,
0x434a173b5fc15043c5a26f94a3203d6e74e2b5ed9250,
0x101c896e801c16eeed289cfdf3e8b9979356a3d941776d6992c779f813d43816ff935484c5cb99a32d3113800d22612a45be0b331,
0x6c48b3b2b608a0,
0x80cb69c04312b8d60edff33ed799f37cd22b8823295acf2eeca031777118850f77758d0258ef51e1b88702dff73dcc84c46903393a5e3313c0f82656b77695e1c9731bc39734c00315263a2df0642932261b66ba03ba0,
0xa70587d001889830bf915fc9abc7d5e2a9f007c0cc5e79752e0811360752548de45f1582,
0xbfc559424622c011390dcbd8d91bcc395e7a4a02822653af7e0,
0x12e0c809542ce96647e8ae21cbce7e044d23293320,
0x6250278c82928bfa39a277ed3ac6000,
0x80cb69c177795cfb5c1f8d7b8e1f14bda58ea9302cbb0ee858aaf718e0602fb4c963bc7273273933e56a8756dff3e18b6126eefac2977810389bf4acfaa5028bbc4a9d1707bf1675de14230878e70fc1375c4c3440a3c0,
0x80cb729d3806bda7bbc68c947f64ffd439161dca976c395b29698ef33e7624408756dff068ae263487469974df72dc9f04512786978cc0,
0x203698ef1debfe1289e056d19905f11e3eb5c1,
0xd2b13f5136a8a56ef2b3b85c4e4784503479e23ef4ada06aa750878984df2929819c26073cecc0,
0x191ee3372f3680a0,
0x101b1514353091b6e559398bc9465de66df8e74df28a6286dde74a39a63043bd0e65875684a02515b4c35422b04219cb81c8952379f5a0,
0x4065bd8a8abccb694a167dcaad3262f2db024bbd094658245248868778229a66e456d13f1e4898013115b26de0472c7647dec7b860290f26f9a8c71bf77394260813ac0316ef32b885d640,
0x80e3f91f2da700e464e53b0e10e300cf967dde95469bbbe8926e790344df0c2442893f54e2b67b80,
0x3f1c30afa9538cf99489d8307ed2cd68d21,
0x80d77b174d8ec490dc7b76c745dcce3c720b60d9b137efdccaa213a9080b577ada440be5c9c87f2e785221e48ef8de2606aa7d10c52cf2ef90,
0x2032d89252205f052505a43fa5b22b9e148852e1dee6077d0dc6f0b2d7fd4fa1c98659c168521e804d3269289e418caab3cc8b542,
0x80f561dcb241a8c307f7ac87dd7437f0e3c66698ef0c2e368756dff54e070ab2938b158c9ad38b3cfc246230dd1390e523795e4f5a53444a5c60,
0x203adb4e1d1bdfe1d5b231186e89c87291bcc4b52532959303f4724960,
0x25b7c023ed3e988e2c537d970a391e3469d7b4cb7ebc2f28f1246955def6d3c2e274284896748f86d96de7e2f79a94d645252f72,
0x25b288b3a0c236cb6ea9d3f17be1d8349413c518c0c4888fd35913520,
0x10196d382771b23f7d0514cb90b89afe76e31819f5ad7019eab810f0d47367577c5c6e06de800691529937accb57130fc5913a23c1a4518df292443ee47c4263529f80,
0x1034036ae28fb89f810e23f16717004f6bfa4a6d467a0,
0x10196d3819faa0711fd3f91f37e35dfbdded4876fc8faef739d44beef8332b56842af244b5df25a63be1d5b7feef9aa1bd0c251e54e65230c07f1ec9496472b26866a4ad1891bcb831,
0x80cb69c18b1241af59cf3dde448fddea53f8c55dec4eb9255eefa363d0911a3400c301fce2d4a33eb8f7159ea3d9211413d11e05a774950303bec1cb32b5bff2379496d184728660,
0x4162078092378bc1,
0x4078b618a3621ae4d4690a2a5c2ff9254bb0ef282b194637bc5760fb9afa132465d62c31,
0xa5b656d72640f58928ebcb30,
0x70025da48d32e1a3131ed8660,
0x40604909d86ab9066fbdb790580d0abc51e4f92bb8f674a42500ef8661792efba148de950cedef1ad8eff86bfe92ca7c8e52269b26bbf29227d7bbf0c477f80,
0xb853d043064d1bc3c80aa2cfa3c0,
0x32712d4152e8656bc94c0d6d996598777ed05a87277486ec0c9234b211,
0x10196dd7e2eefb243c179578ca6b4601c0f16953f76d0bbf4c66e6f788b85d06d46f10203652e0fe2718ad4ecad8ef66f001f0d7fd8c2688ca801aefe2a0cc30436ee8fb88d22af1482de3b8491a62bd37410c0774ca530d50,
0x80eedf231497177d93ae4a3e440e0abddfd5fb8ee213a4149097bc45c16be3a9770a4ec86084a3780,
0xc4714dc7363d5e83ab57ef7045cd66f58092c70c5532c096fd2e15548bdfd8c46b891,
0x1018381ec57977b96050fb65e6040a3303a12e12ec81d605431988d287419f4471442fc53ecd9df2491,
0x4065b91b174d94e3c087ddbe52784e238b63f5860282fcae3a219bef5af4f995892d77fd99f2accd043bc00f2f23401251e13e93f4c2d547c2f583a259dbe4d1da17308cf73cb1dd28f0e0bb032a0,
0x1848619ec3501c04faf5ac31aa5c9f80a13b0ca925928bc9838259db3a51da13ba9ee0,
0x203d60b0c693d1cc6924893b90c64fd9629c5932158ae8ef79d71a4262ac0a68ee12ea59234b53c6e82db8eea42921c03512d0ba3,
0xcb83d064d4bb1f10435e775c8ae0,
0x2ee90e58190dd24690,
0x80cb718b51f066e1d178113208940,
0x2032dcb844a4bb5e045d0239bfc80,
0x80cb7c5e162a1dd8b7fa5dd13241781c75f30c10ee3c9ce42fd6c963bd6bfc343816ffccf6c08de0246908d8dd1766a025780d97b8c9d43634f925c0b78151d0bc0ede064c81fcda5145fd11d7185122b94f9100e22277c3af50,
0x101fd814511d43701a40b761c8e697914c0973bedc5fc6b03490b7bc4aba07b6ed925809698f4af6df1e03720]

def stepBlock92 : List Nat := [
0x40682cdbd76f9a362debd02fbc12bfb57f159a1e19bb9998f8983f37587bc7c89185203495457fcab8ef6bf0bb1aec35233614f3681,
0x203dcf5f9db93b94c8982e06742e35c74b9819b317910babf98ac1b45b0ebdac2c3871cbcf8692187c4a2cabbb835f5605d83de29e6a40,
0x4064943a41d146d5fc5668b5eccd758919782d258ef320bff21f91a47702905bc0,
0x376f949e07067c876fcb7d5df782fbc10dc15f43f7b37ad7ff2fab0c659de0a7583578129792f0631acfd978250,
0x2034e0c5a4f038bc1a90405205f57a0678656a441733f7b37a92c77bc92a606343816ffbe8b5c28ff1acbc5aa4fd990487e61ba2721ca44c2bc8b7c153444a5c60,
0x80cb69c0e9d5f9efb5246878720002d72f694f0d25370bbeaddfe527de01487d8fd667de0e462016207aeeeafd84b27a0,
0x2035db33064f9a64b9be7e144b50,
0x80cb69710fcbbbc20ae732faa1f01456da73fd5c48806cd798cb459c5705894ebbf97f1,
0x8c94601942cf1ded580,
0x19fea04ae24564de61b352a32d476e4570c914e9361542,
0x101e6816a52f2dc3794f7bd6207001dd0fcde3d5db7706e17843e3ea69b4b1d525d897b8c71cd1f2f1cf992285a9d0bc24825577bc228141be67802b4ab72c1246f89d5ebab2ef6f09accc193e9be7e145010,
0x2030026a6ca63b8f059271e8816baf21a480824cbca7213dd113128573e3b4e6f73f00ecae20,
0x80d7fb0e849069c62b8d369c3f00,
0x203dae5325e7e139c438d3856c8fc3dc515c2fe57229465a799861b072e3911d71377cc6ca5f347bc53c242a3aa042a7b37b551,
0x407b5d998327d78599be4bef0bb39cd32b69dc4e16e4d338dd04845d9c911d4ddcc6196b3308a8afa337681461f72ec21335f6ceed7f28f1,
0x92139118c32d56011555e4df0,
0x4065b4e002c23e4309dbf08f8bc5ba2f388d0e8f193191616e46d06f0aa09d7861ff42de98ebb178659dc30c89d324379ef5b69ce5851123f322b93fc9095c41d9bdd7838e9520b3efa0d80b138157bf92f53a8960,
0x1c591fbc349b70a4c4a3060,
0x12da7f09cec9676c2cc003816c2dd17cb9d5a64a5b93b650,
0x4075b698ef6ac48a864522b652e84fd112c98589bba3977f4960,
0x4db2dbed35ef39410eeeedf918990,
0x80cb68fc58a6fc4e02a538643c63d777978d422b3d9bde1e5e1af09318996f90f773ee394426da60,
0x96d382f07b9d4b6929c26324bcd18003816c2dd17c57612d0e8845d4924b3c9d38bb1130d8b70a4b769c4086ad6af0a2b8d787567f134384368303a8805ab77bc3e93f4c25d62982b62600,
0x2032da705e0f40604925384c0705ba2f8aec25a1c9d34791616e48d388016387ddabc28de1b67e9b71817871610aacfb7f788186eb24bfe3f32ddc6c2849c1a72c2888a90e36e0bb8deed31fc55085e8324fcc4df1e3edf313f8cc4f00,
0x10196d382f10b783d12494ea35de9b298eee7c7804eef9b3b265e52340be0382dd17c57612d0ecc12a4168627422c2dc71002cddabc28de1b6016a970e0c889894891f1dfbaed6f7261aaa842f0f1f7e626fc665f313f4f00,
0x10196d382f113783dc590f0980e0b745fa3cb700b3cfdef05d06d7176ee0fce4226b858945282b95b218074e585f19211f2858bbf8d229d2d444b0bd21fdb20,
0x4069c013cdc16e8bc369f186c1cd1ae80f95b64528a3c5890f8ae77f89653a0,
0x406cf445dd014ba8f0,
0x80cb69c16fef11a0bc0600bd1b24ee67d82b39de10073773c32cccf3a67c54838b9b44a297801298c0552f122afcf7e87ad7bff0504951465901ca4a36a65dc28c95816f167c54b68f23f131a15fd8f24faa65578957df045d2449709760,
0x311c523ebbf63491240728a580095844dfb0,
0x80df781239a8490a52b6e337789d3be8afaa9f517c5fe1c8a8caed9a929c28b30,
0x91747ab6653b2f091952cef12a928e7318000,
0x80cb7530a4b1e658a004782833e2c027c302f8656af0a55fa878720005ff9a2e2c792b2f14651fe8692b5f46f14245e378813fb462b6f14acdefdaefe30775630b0022b09821,
0x2032da7036c8f80c5e235277315a0c170cf3a4d03ec17ef1332d29bc54bdf09e6e0b745e45c389a122cfb3b4d4ec1b08001546300,
0x4062de763a1c4cde2cfa7b110,
0x203298efe3905413117bc5891a04def87241444394de1ca83095543d0,
0x10196d3808fed7bc4682f498ace683bc233cee586f77ef78b5bc5682c40f13f46f0,
0x101a876c4d1f03d63f26e55d2c674d01c30c71eb7f23c26cf44883b53228a1deafcb5e2d9ba70c3bfe6388f77cd0,
0x20333e28471aeafcb5ca2aff81b453b6bcc2e6d99bf83bbe698ef12b16cd0,
0x80cce9a8f1928a93e6660cf64030694dfe1e9005f8fccb5fe5523f6a043379d054f1ef4757c90654ce3f934c3089b08b9722fb7da3f13a5ff623313c14797e2,
0x2032da705e2251380bed7b7ef5cddc93b98ace64fc67692b604a33cede305ef84c0705b9c422fbc62e1769f07f241c5780c66ccc6059d9685505885706c3bfa9d6d944b21f0,
0x96d178b74d01b015c15469c6308000,
0x2032db6d382f11a03178b949dcce689c9fccf3a4d067c5804bc5ede3242925a53488a5d0cad0fe792730b486172b103565a769a6361de33426e9d5f9ef872567bfff0d0503fd2d4132a4a2981aa5b31936f02ad38b3c16a001e41e81ce639352959b0,
0x406bd905035c2399974cf8de15f8392218b7fe21ca290e5412ce5f8a7d9b3be0,
0x10196c4929131c03fad232b0c778d57be1316f3b1d0e2294cdd6e0ae79769c2fc84a729c8071,
0x2032d91fbc68de2e76ba272705e23646bbd8ba6ca63b4febd49339a0ccc6a468e3d4c01cb0c1e7ef04d78d9f8f75c185bdfe220196bb4e04c5b94a0ae407f547a1f7960,
0x406bb5bdeebbf6229db37c9fdaa2784514666970,
0x80cb6b68a34d8ee09a213b1fc5f253ddf2423dfe0f78e105a09fc768aebf3b1d27f5b99b148e14f2e2685f8e5390]

def stepBlock93 : List Nat := [
0x2d152d2927f3b4d14817a1340,
0x80c87ada47f3b0d6e93159cd06d62905c2dbdf8a1ea9d94cf3a379166d0be13d7efde36e347d17cee5e395ecfa5b90dc0b9345e3a6dfa1947e652495217f8d82461,
0x10196ef1ba47d382f11b29ef1db7339a0f2c347c0f64c228cf8a0396fc26514afcb5e29db7ffe226fb9b649fefb2786978cc0,
0x80cb778f14e0bc46ada4a75ea159cd064fd960325180b205a94bffa9679b954d3bca34172a13faec9bec39124deda0,
0x2032d90c50a16a52fb1007ef281dcfa093e3c600a8630a8b0aa680b709bdf5ae35ceb01b1cb7378567929d10,
0x80cb778f1bc7aca7bc46a702e75ea3ec159cd06619141da08646cb01986d7cc18b6f1f293c9f81601c337057a87c5196238a5cce5817940,
0x80cb732de38bd42b41ddb54eadbb70ab8c8d9606fbdfdddf6b11855d7e48434e2239ffb546820eeade72909d7e62893c34bc662a01,
0x406a362e5388d2c4716ef8e8a23b96041a0ffc512786978cc0,
0x203468e2e7fe5e9ee26102520b9456d3c05e062583406781aacae3586fd37bc4aba6f260baa807eb9e3ab0ce1d42610bc1,
0x20325b360674f895c0,
0x21ccee17b8c7510cc5b488462de22ef07ae7ca41cbde4361c0a34122610945be0a3a2250df2e322a1,
0x2032e66c418898308472a654dc280d197790988e2c4e7ef22251419c970e051a086de84a0cc23a4c7b46fb04171b03912a44c2b7c10,
0x101ed76c41889830a87655e84733018504d039d3abf50f2f6bc82d6a5e4578bc2c55772739258ef7c528d05ff03e3b7abd830235f44739189ff6144f08cc0,
0x2032df8e5da376b9b75ce93c17aae46117f7a33bebc80de467371cbbdf0,
0xb977be13a126b8e1,
0x4065bdae6dd96023af24305d092c780e7d79ce2ce2d42711f1502295f8ffc664ed3c077dff0,
0x10196f4488fed770808a9718af0e60bd8f33e2d4d980c33102f24a13662bc4e8ad5fa879ff8a32dff7350a786fb4666970,
0x80d964d02a8360ec13b4d96f27d53f432a21a1e47380a8f7400,
0x4065b4e0f1cdae6def23ba25184589a08e23fa3a9de49527734182e19e772c02fde4a5fbd1f76e72ef7c2746b13be8be2b9e87ff2929ef2c110ca96049ff98cabe24c6b45885216f3bfc3415f45ac6120713c8ca0756f25a531ddde44314d510fb94e46a27c4a3c9cb0,
0x80cb69c1e39f8ce3ddb9cb9c53163df5584cefd1d2517c57584292a0b49e87ec7902fcce9906a28fe2549522210d24dcb112061ad6922b33391fd18fe4bf78261fc98c6be20ec6c240a2b793b4d69ab6632a0,
0x3e7defcbe01d04dcfdfa0fd4577f8c6829249453decb70,
0x406a3d56e81b78e711216c9e0,
0x39012a86c5793d8136abf2e053a2ce89647e39421c229c8fd4ce1561,
0x20333bacaa6402781e85273572ca3f5501b0f95e1abca0c90a521138e30cdd1a2738490e3a023f28f2ce2e00,
0x6ecf27bbf60,
0x1bca29ff0,
0xde4e7db9e846f03033e296d0b925431d75fba757e0e455e2d467e7bff0d251febb3ec0a35f46f2935a52a9794d760a8a439f8682c5595e31ce6211420cddf60,
0x80cb727db61fd0083ecab97951fdbefd5e8f297348d0a5701ec22ad68ad91d07e87f1cb1cf90e23f39114604f2584f0480063fd2bc9964dd8e9c2715dd825bce774efa319b9b5e094a0,
0x80def95e2c703a49edff51f809894441000c53b22bf6b365a4a48792039aa3ebfbcb2e91,
0x10196fdb99f143d017d4ef0af2aaa3298ec82af2b31be0a10b9bc3a757e0e48862e595ff88728a402839504ffc4127810b4665df6970688a20,
0x18823542161a81f20,
0x80d363b6200feb48cacbcb0d87ed66e08ab2c7d39f2cea7d79877c5f99b0,
0x80ce68397c03a7804180f473eb943f463596ba6290e29717023f4a2d6230b39a83a0b51f52ea90,
0x4065b159cd06f7e5f00e8ad810b5d83d026e7d7287eb2286e117dad0fe0d82ffbcb490e527dc63d047e7306d43680fed7ef90fa520017364c7d3a016728f2e00,
0x101c617560b467e877c4346d11fe9c840,
0x2032d9673b408272e010c0fb00e74b04f5d9d38720dc7e71fe4ea8b453ea1de5c64ea4e07c9f488583f9728ef9ce139b94a0,
0x80cb693b98ace6836b1482e6bb07a19dd62cda17caaaa7795d8db8de595ecfb0083ed796dbcba8a439f9bf0d058ab2a0f41cd5af921149cc45390,
0x66fb9f28e839aa0f43c165b2247c9cce5808130c39de4a9186fa606a56d8200a181d8ed24190,
0x203ba6aced853fde1c6a7afdd387f5aeafd43c3927727a5a35c0d8628dc21bccc779db84eb930f25bff8dcab9bf2e032a2cebcbe9679892a9f1df07f1b43e95ae4e23ee234990852124193baba00,
0x406d3998ef1a25ccbfe4d522c172ec766982a40060,
0xb8c012409148af515b310,
0x40783c244b80c254e6da8876f312c0cd3998efbcc2cc4961d5a3457fc1422b324d4a68bc8e5cee8d3181800d23792a4f5a0,
0x406a7c60bc73469538dbc271dd1b7e7998ef2da7020e4fb878468aff90e29a23f49a36e7a2c0cb88da8e16d9c4cf4a47a06727b2b050,
0x3a35e38678576e36ff9ef3225b809684549f8ad0c6e276dd483ac614297be4deac649670644ebd41464822a71,
0x203fde41b48810026376141ba008588f808c38cf004f59314623930348223ef51f9ea1512f3126a4ce0df596cc2edf31e0,
0x12da707e35e3c52e026db93f7935bcbcba75aeafd43ef30231411c4dd37babb8470c3964662722b3c0309cf9e77d8322a75e636f32aa201050236bcc2f1f46e2720a9630bccc80362c34c40635cbadbcdf5ef7a86700,
0x80df9eb00b56eeb806d96dee99bb4c51938199f50ccb4cdb7def1747d41e00,
0x101ade05110b9a0c0239c7d4b656c1ab6295b2898f756f6567eac34d731c4b7c2]

def stepBlock94 : List Nat := [
0x25b4e0fc6bcce9c45efc708fde4d53fc9f00045fa55a1c9d161b8baf2f378718da0cbe70e64562df64dc801cf8a20325e695449b79a10,
0x3f20b657d08894e88bfab84dd38d21,
0x4065b4e0f1c23f79a9fc6bc9aa8d36531ddcfbcbcb1219795648756b76d102d0bf8b5cc390d7e6fd8a6b796159e0a08851d58068bcd6c4b16a79b0e7e629d39677bc9d40,
0x414110a2f780d15683f07b554ec0,
0x80f171e0004d51b171dd08b715986897bb00bd0104c795464eb05f30ae9cbdaf36a74504c6e8d882814c542163788cc8862a780a41ff0,
0x64cea56d0281146f043426892579490,
0x80cb6ebef7836a37e054be44d3d6b331df7fe1e4b0f0572c91d8dee3b8490656f2f37a52161c1406911231da61b86a91a1bab11,
0x101d6e67dfe1e0a92d23b1472c00b260,
0x8b139f88e290ebfc71e33543eba6f5e706a6fbc66c355c88f29244bce29f204506729047495c2605fe2984060,
0x80cb653088058f24867edc05c40619df44ae2a243ce4d6533c0c2813cb6c5190808cde708fc7506a519895880,
0x407331df0f25bfe92c8e564d0cd3c1a3124190,
0x3d9c4c183979cd0,
0x4065b74eafc1c943d100b7050359907c0b942b86437018a44c4daa4c8f63d9379d10cf1bbceacae3187e72b6520aaa21df463fe3198972c937ab0a31924011621913adf5928c3ee46642647ec1c3520,
0x2032dbef19b0d28734712d92b9213e2c179d5c51e634287c8068ab08a290bcec84e75837b8ae60c0215274450ef6f7422a6d66c1346a6a63b5f7e20,
0x80ff39df45852331620858d4afd204db8d12a87b0,
0x10196c8fa7078e5e6c7f1af26acb00be4fde5e7862f37379c9c5d4ef3ba4fe5e80c02e836bcfc6f290d7e721135c2991ee401704cc77ceb05d3abf0727b843c96ff9b8490453c0b386911fa61af3c20a0aa9c350deec29193b31d868a483323b1bdc0,
0x5466a19c012572719511ab9beb24f80f5b9d38ad7dd51541,
0x406e9d5fa878c97a72ea54c72c80facea3fc4c8f6f3d333258ef1a22aa8702dff26a90d4a9a39734c0031523df2df0643832261028c0c7740,
0x80cb779e561ff8c0bf16031532e664f9df3ea5e9960690b8324118520fb72cbcf684e7583a1e2b9f505f306c8ece69844388dc6fa6af04e35d56d43fc3575af48c3468ee755b3735f29e5d80,
0x407a1ef715c060b687d6c4de056932cd743441ddf3ebf2760742ac793c3a5b7a2888a1a58d41d53ecbe4302709214b891,
0x243c1d011930c59d0185c07f813d1d499e00,
0x4065b06c37e4e75465b513126fd12ea3c855dd85e7e4689cb24762ec57b901924190129e05b60,
0x2032db0f05f93bcf880c7e35e7965e9570ffaef8bc3f43e24f0e0fdccc963bec38ccaa9f742c211a33bebcfa84dd397b2bf43c96b52ff9a224b29f2781950a24c8f6e3ae42f3fa7b8480d4c1dfb4a404f71afa0a1a5c072312ce61408c588a2a0,
0x20374eafd0357fdcfd2a7df9077d9b0,
0x406bb87eb6bede804b70c912533258ef96b682f2aabd02c876427a1ef3ea87c77d0b5a3dfe0,
0x10196ef11be7eedca1301826e0bd8485be87bd9c4511b689b31b412582736f9cda8ba6730f0364d5f52dbdef0,
0x80e02aae5d6dda6103d511570,
0x10196eedca0bef403f8de3979e52d826eab811c93c511745a9a99711250c800c1def4137a0d74f43e06af42337cd5c4f97a05b18ef0,
0x20d950119e02dd945648332e05c0ec100,
0x2032d80c5db96f42b8bfc6f1cbcf2b9f6a028b10a43f63527bc66054be45c94322307ad34163020819aad93d0a19468f4a977c5e162ac8963f5adcce4e720d1dfe1e4b0f0570291d8bd85e865766b7b8ee002524195bc9e00e05b632abb00,
0x312c50c80683286440,
0x1628328644068bcfc8fc2471,
0x157f7a25f50b8e1185d4e2c12ceca6717a9ee3541,
0x80ff4af4420005ece9ce8a1e4ae7cd129a14f8512f452a3d57b7917454d42eab3e79672f48051,
0x10196ef43b32cbb4b8e2f788d4e0fc651b172985f99a4f55c12819feef45b7a2109b9fbdc57b626f02b41a2b3e7cf921f1c1d0d282885a0f14e39953e71e69e05dd2fa30fb72fa3ad2c6c10,
0x80cb77a1d05f788d4e0fc6bcf294ee7aae09405ffdc555e92e308468cefaf4639b0c9f3e9d39757a70,
0x2032dde876f46a0bef11a9c1f8c9b29dcf06a2d84de08ecac1280bee7d350512cf9e2af33240f02fa3b62f4625f877d9b0,
0x2032dde8e5382f3cbf8cbd42b41a4f59033a578373ea87e7fa993d87794cb0ed84d415eb3e68672f4c57a6809ba70,
0x10196d7a9262b399b759033a042372ab272d40de6247947d041ec98a8673f67916152cf29d1382bc20,
0x80c37a2d2bebc0b46309e8eac9702fa1671811,
0x80d1573fa400690985b03416cd3b28bef6cc01defbc1a5cfa646ee17e7d439201197a456fe49d735d348c0f1d61c285f4c982ce9f488d21,
0x96750e096ef48270507125b91c6b5b86840f9912f492e9e9a39da3a92dff210da0741602,
0x203332eabf3a7bff4d1d5d4f9cbd34e96785f86919b3be0,
0x5a5b0817ba39139857a490,
0x406a35dec5d36531ddcf0a0fd22ce5bbd20e0f19975890d785fbd2684710d352cfaf4a3920130b645f7b660834a646ef3ea1bd2a84637fb9ae9f73488eb0e07c285f4c982ce9f48af61,
0x406bb4b887e0de9992d0f8378dc42d4356e46e364c43458a3766074309f489672b01,
0x5a60b3b161cba031b36650,
0x80e664b4301b86ecdc61d00]

def stepBlock95 : List Nat := [
0x80c26bfc8fb86f0189184bc762cf882330a16caf4ba6c99f5794fd85e6f81c1398c32897e6b7a61bd32b6f0d21746fc6f8cd6c0e80cc1f185566fe0a9ab1a3ee707ab5e9c4d9350,
0x20315c17bd1ee8f61e1e98bbcf296ef4b2b955012bd34d2f0dec5ed2cbb87e31af734e6687cb993ea1d5808c2da85a09ccc22de1d02ce6ec4300,
0x618816a23ae040e37616f2181673261,
0x4065b4e05df1787e7d082f7a3d7f08382cf33259c121f5434fa84aa86e1743a11942c024d75b91afd628ab37f7a71280c0ee2810df94d0d47b90d0e2f56ec2ce4300,
0x10196d383f1bc72f3ca130b6bd1eb3022fd0f7b388bd20ca9065c62d0396818c1a38862ecf9f71d496884d32377bd2c83266fbd3680c5e9d6a79b0c9f3bd2f6585f924ce65646beae3875504637f174baa6309054fde6905af006bd308cc6e73e30b4755b561bf82a0,
0x241c6d15c55364e6edaade9fa9b211320251d74419be0091b72e879c8d62a23361,
0x407ced33dbf90c1a41b45e9f40f8dda87908bb7d064498e2c7526664b1ded7d0f251b8bfe05d24199098cdd4bbd5a9e37412a1d3ba90a487037f1,
0xeea2585253074645b3237905ac0c7740,
0x101cb47423976fa059da2129a8d3258efa860eeb990ead1b8bfe00d22c1d5893a53e6988b46a0e4bbd4c61f0afd4eaf50a13c5c059c11955562d4e9bfd679a33483be0,
0x2032da705e9e7c73f1af3cb7a3d57e6a48ad7a1ee9ef4838bbd2cdea07abdea26979f7ee893a37e370b4455c9737dbf51b72e6b01ac0,
0x14e0f1cbcf2dea36f47ae7e6fa0f3070de0,
0x5383c72f3cb7a9172e714f7c3782747490,
0xb641c506f0de0,
0x101c7f2efadef52b180f7c474b75eb3c271367e880df3445fa1da3ebc19068e2087c871401517843676291b281d33b738ede617a48a8e087d894494a8d762f71d082a2b7e16456c36a576fd7c3061,
0x4262df4391638821c5600bc41275940b18e3c1f49a4080,
0xa01c5006318c189c86e8c94c3952501411325172d3361,
0x10d461ca0e6f5928a59da050ee90e58190dd32310,
0x2c1eaf2f5325dc93b0b07c668437bd50bdf0005af43dd38d7b4e561e9c1b20aeb5fe5650513eb005eaa57b1a4bc21a23b379e36b96af54a33044d2a92ea5c007e69918c3368c1811,
0x2032ddea566f9a70b139f88f16ad478118733af60ef5dd31f8f8fa82d20b8cfe7713f8e8805f340f81e63cc9054a6f10f17976253dea7573deab646bbd366651a00a99244934e99801ad9a95fcd0ebd8d09de77beb5c6bc0bd653431390dd2a09872a4a02822653af7e0,
0x25bf142f69be33093c7b8745e7cbf85c0a7459c8f255ecafbf04652b66f39132dc1,
0x4065bc5f50863bd5a84c5be87710438436852fa03ae65a824e8ae16334e5ef39c7d43481e00,
0x80cb6c5d365311c7a2471315eae5bfb791a43df6fa0386a60,
0xd4a37fb723487beb5c0e267b5351c37d51d24753e08ba1,
0x80d2594faf00e7b32d4b3a5520a1a5ec1197aa9ad4a2a3ac11e38a0e370,
0x3e7d9eb9718a2aca954a25440c744ace7b32d543e701d61ee00a5eac523e4037d1a47ce11d2b3860afae7107ef68b1a2fa095b050d6d4291323ef6be2f3a4f4af379a47836f9b91991,
0x2032df8def80017b2d774e051e29ed4ccbd038f4e7b8d4c5c1900fccf985bd62deb27f794ec31a0c3e5a44cae37bc65995604311d73237d24792232e8788ae14cbce23c44d18c1c000,
0x4067071a0237f4b59a590e2f9550,
0x10196cb3ed724238207f4ac0517abdbd6095062ff198ef59a1316fa1c8b1c990f90e3d22562d01d3a4b2f5a21a0c358041a3e0824e95535b502dafd0,
0x10196ef52b7ab175e23e2e47e273b67fc7c19c172f5338bde6920a90a421ca7bd6a8c947f27fc18f7da0b1082705e5e0845fa1dbca291d06887c8709b7623a83c84c25ee338591e40da950,
0x101cd62f30c931515a7e34be0cc80676e087e648e758a27d4a4d065bf6c14371197735a0b2312187bbbe3763755b2fef6124aa24d1,
0x101deb7543a3440c30e058dd00327396b6835df2ee6760a72031663fe54c6e2914de11312c416cc160,
0x80cb63916980b1c4d29e62f3ad8cc0132f65af43ef5c2c5d36533a248e2344f0e088cce0cd2e324a1e06041a302ceb790,
0x2032f65aee9d16744dfe67c5d169a1510b7a4127c155caaa46b24fd37617412ef532a3ba0e00,
0x25b6fe7dd957a6d11ccc74e58f919080090f51941cc3ce6f5d213d0ee2087086c9dd18a89440,
0x2132dad0f7b09c7104388262a1b37e1634545ef944ad805a0,
0x10196ce66dd8c146c5d365311ba10030942473120506b15765ebb4f431787c0f918d353dfa702410233a77af12f65aee9ce88902b3a9d16734c4a544b825dea13d3c1494c512a09028c0c7740,
0x1904aaa9c0b16f7eabf90,
0xb4c1674bbd4b80f7027b0646d11d99549e07e6de0866d180,
0x10862366769e009e0,
0x4067a0a38b5e87ba74593b0f91585674d40ef7af905408c5b6adebf75a3f7b1b804461c6f6038498355b29ee2522c105dcfa758e0c11322a473500c41ba0,
0x4067a05405bf3436e59f178f978dff9c118d352f60a1dc26fb08bf43dee0d1c410e10f89d05e1e93d22e6a2de59b40904aaa74eb1692c09e1a0df5454690da9582be8f057c3ea6df0,
0x7cd027a1ef6e2087087c4e973590,
0x80f4514706ea5ee3dd00a41886fe3f13fa472aee89bb3acaa28ed2a050175bf74a4bbd5711652ab04156f4fbfe74d48c0c7740,
0x80cb6c618c0232ce7047c0bc75006bd72ae876d6906dbce0257af5bd84b7fff23ee6906d15c41197b0d55ead0d322ab5e87ba70ee81000933ef62390931c5582879cc4be427aa235f3f0749006b257129225032ef5c19ba67f7de49244c326e81a9e27756dd4ed12990,
0x19540867e6c00b260,
0x4d3835309185af5956caeeb59676ac7444cdb820e0e973ec0e0d8de05dc5820fbf0,
0x1018c9315176f26fdec759da808df837b197df286c201c57719b9627770,
0x1bd90c476c450e79810cc30]

def stepBlock96 : List Nat := [
0x4065bbd6cdea5446ebe771b67f13e3e05c4402f1708a63090548032f1d6f62afc179e6fb9f5e26c5ab51e183cbe60518fc67a0cf518435eb3a0f4a798bcb950e45a648f37280a47de9842dfb75a2f64a9b1d64c4897b99920128ca25d4a325820a1f03a041b2a09226a4a0,
0x105881e13eca00,
0x635aa022b913c07c92aa99702e0760816c1,
0x2032dc4734e73f2f9814a391aef29a4f1193144b169a0c90e5b2b9b41311a59520a6a1d313646572f65abb351f208e012b85cce202e4800cd43ede0c92ad8a2f6637b8ee12aa95bc9e00e05b632abb00,
0x9ec3504fa4f837ad050d96769642f70d8702bf60e05bc3ba770ba09ae0,
0x1496bd9cdec64dd223b32a935db81468fcda307c92b90cd2e050,
0x210c6fc192f8001b11ba55b676201280c0,
0x51f7aa27d3a69d266a0,
0x4b72f917250c878c63aadece6965607997b3d4164c662632c37b410,
0x80f3e0f6e3cb3e44df05b56f60,
0x14deb90dec7c905b50,
0x80e5f327814233feee035d94bb7b8c1d5eb601e88e2fcd396f261937089a762909702b3f454b60b6b139e96cdd4276a109d4f5bdaf68b5a57b495ef8d530910d85820aee7bf0,
0x9f76280b9f88e69d37cf5c2c749f9a4debda6b0b46104fbdaac44120220d41b15992474ef1d707493c56909e15cfbe831a83625c0b331821eff039608330c90,
0x10196ef6537a3d73e29111cd3a6f82f11baf97c8682cec1722619f8f9100bc5e3098c022836af68b20a9bd9accf5e3aaf1346779ef6928d095c310d8930612bf790d5d9a8095ed647201620796649d1ac474094598f052ea514e48f82133181c1b1ce8ef4ade9ab00,
0x6f5caca990,
0x2032de1a2c0314675aa60c3b5cf5c211d134cc138813c272014ed43e7396b6833d80172ee2ecd6f6a32efd61e0122af30e1aa2c6e9bac6aad20,
0x101dc74e35c852cac2298e0527b855f202ec0b81f9a0a1a59d2a81187ba2aaae0d0f48e940,
0x101ffb19524b5eda45114f9996a77da31d76d8340b45d115a1b1da55c4e940,
0x2035c0e1c33fd5ee673edc179571f0144f0ef4fdd081d5fe0c8d9c582ffc1c4211099ce5ad168e085888b7807c372c167f8efef588c80d0aed4,
0x5ffdc84e7b8e2d61448b40,
0x96ccbab25cdf82dc878046c8c81b10350c828938d14d380559921cc8acc298b1119618cc4ded04ee36a2,
0x10196c9ffb70da7beb5e8793b17b3a7bce0be67d6a1f14bd0705edb6a8906d3fbc55d8531babfc9abdb8f0804f888bdbad2ef6f3833df873c55fb4e34e935f3357bf8ed2ce026a4a964f215e6232505f5a905efba5324dec59096105b5f74823eadb4ae79000924f3ab379a4ea067130925a472,
0x96fcd05a8f82f382fbdb0cbd1f7bdb2dedf426c25a1ef715dc410e10f9bc0ad05e3d203bfd45a03ec3a73d2496379658783429006622ca972b17ad1c19efc38f724f8353453d046d6d668a65f072103d2df0,
0x80d7d0e8a510bd98cca13d0f7b8af4cc8716c4de05697a3d4c18a77464200103b8fc7883e77426fb09ad04d1a236cbbc3a13b1bdca6949559c135b3023c973294500,
0x84f43dedc410e2d890d80122a0d6ab2889dd10,
0x2030e8a9a5f827d8aae54b2d7eec0b396d8cc8743772,
0x4065b05f2f4251ac4d969bdc29955ee24bd9d3a4f5344ae36784101766b05b5012bdc68a24323c529f40d1df3aea73620a90,
0x2032ddeca6f47aebf8bded748f82f11cbd24f8db3fe3e89cec3382e0700cd8c318241538bc114bc753e0bcf7b81bdb0a8d77b1729ba147a1315ee4543ed790008e9c40,
0x80cf8b26a39a5c3372ec20a975e8b211,
0x2032d82f97a72e071235dec5ca61c0d4d13558f43a288e293145324f0d23d0365e57f17b1b79ef733940838f1527d9560b6e6ced660,
0x18483da970700,
0x3781dcce086f149ce5acc01c28bd8d5622de73e20,
0x10196de8017cd608e5e9700501cb9950d21eb54129dbdee85766a6fd1d4858e012b7e46477abdd2a52b784a47accd4cb3748109b79a76568acaf1c75c4bceff1d29561e04b2490,
0x2a5d0700332e0f61249e73a3f25345f062b9b3af3ab01a31,
0x10196d17b0f11c9709deeb41622d132e1708940f2ed3b086f149ce5ac94dc2901915cb3012bce8107c5de0ac4d07c7e26bd91,
0x25b89a4bb84963a72b04af5e70,
0x80cb60bd7026784c5000e23fb9797e994e85f4bd3b76a6a561d00e0028bdcedeea7f7aa8b1b9578c049df5eec6f7427b61fdf60e359b7afda50a3e1c839045d9d266abdda8681c404aa9b535454b3831ab6af41525302bf97c1064d49e95e6f3494f03d3361ef1,
0x2cd57bb50,
0xa9741c24e8d6bdde8254e95fe01425145730ef3c9756000c77024f17a90c60,
0x80cb68bc5002381c47f72e4c449e7390019f7aee5aec08ddbad72f6e7e89cdbc530c675c2d602f7069a5c5c83e7cc5ec62f52e2e98ae7b0218679dc9ce4f91add365d1381109bcf2e05bddcbba46044f8a34423a1a90aaa12094f0a55813ff6056ad9ed31e0,
0x4079b8e3cbbe7c50f7be001cb56a427cd0646826f7837bc5070f143d84312f9768da9701981d00,
0x5cbc7f838096d5a8978f30f656831762f78b78118da1d01980,
0x3c29f3c7409e21cbe821ba5c0b3119774c0c0,
0x4062371edbc82cbb3514097b8dee86c6024edef79bcb3478c5e54dff29f00f0c08bf97bd15ec6acef3a041f12b137bc1de8e3dbf3fb6a47d84394371611,
0x123afb06fa89c48fce8ade90,
0x45034500314edaedc93ce759ea406316b4dd5bf03c3003bd2f6365d4b79d582ac2f7b2ee0fed311938e4814ed12813baba00,
0x10188cbbd1c658596bba77be000afd43ef79333fab81c76e0d23535ef5507093812af7ba05027d25ef77ac39d24a20,
0x92720e4ab655808d01284fa4f832ea5770990acabe5a9e37416dc77527d90e00]

def stepBlock97 : List Nat := [
0x30e4ee90dd8192af90,
0x203bd94dea56f72a2375fc7c0b819e7713c5ee2f20a90dab721997b2d774ef7c001a92343e67b978fe69ebbf5721deee6239a75ef8646bbca672c64995cda0988d29d30d2136457f17b1b79ef7ca0e12f7180ea9f24b816f7d23a0f417b990,
0xe5759675752c8c348b70,
0x80cb682c0e024970b980e6c4a02e082a65f136380ead773af74879b66c9de6046ff1718908452bdf8cab640693b8203abcb7752fe935de1396b10521,
0x9ec25b790d0068dfd246968c535612e5bf33e5cfad5981127e90b20,
0x80cb694e121ee9d5dc2f9db437bf575b292740713e55eefcf9a8348f35009a3e796a5ef7f2a5849915e94b0ca67b2e1,
0x2032da8e46bbca60bc4672ca304c4e9c9a9e28eda13dc6cb888384a7af7faab8e5dc79da7ee48932ad903e3b6dac43401a32299e68f9d62356960e5c8458d722779810da1ef1,
0x25b33e884104bfcf6cbede05869e51a2fe4f117a99823a8205c2e4b20cebabddf61e93dfbb79fdcc5b4b52d64b31667a696044b70b24080,
0x116a2deb72ef4bbe02cac49737e4d016e03723ec2dd1815773d20da7bf8cc4cfee505432ddd3f2c042b00,
0xbc40b539731a71e5b24ce1e13f981fa428b8935fb92cbe04ba76d76f30bb11da3b73b67a47d85eeded05956d6abaa32700854c016b9af03d8c49cf01fca08eafe15be05be0f45fdaf8363,
0x32b11b5404c6bd5ba0,
0x196864eeaf2ddd9548a5fb8aae6f7d80,
0x16de2dcbe26f7432d5d82a6da912ff9f7c1196ede4924f29e9be0ab5c2d725ffbaeae07008c2dc1e2ff19a9d3a4b0341628aa9afeed6d8288757c6df0,
0xc6106312003c11e4570,
0x96c17a6305d7057810f02205f004e3df0352688785f2af64909dbbd25f06493a03ca5a557be6b323a7050a04283059330d6588b28517022c9700c24eeb97c1d5d8e1eb5ce90754b312e7d240c080,
0x5bfc119437e67d2034820f4381e070810d4d470935474de51f1c531ee2a5e4a799a99b1d381ea4b2f80341b60a554d0,
0x96ecb23880e3d3955353403405bc965a774ebfc66a0,
0x406c35fe1a823558aca14651a304a52c66d40c1fbdedb0540849a38ead494408750df0a66423344d4a85adeaa54b317d3caa4749b379393ec37d1,
0x66f2689a7e52e7d2b0c040,
0x12dd7724e7549be16cac1be6623e24bc21a809021f7bb1b4818b74934fc0907c55a4be8808a532d7c3120f69d8eaa8bcac1b692caea2,
0x12db8f9348eb64a7be12b4215d88a83343901dbf8e1bbd278a41f5f0d63f9771b48c099089261542cf45c7d892c5eee9c590de618276b6a77193f88042a9509f8d78138ed841c9cbd882a6bfbb6be043b6f8361,
0xb14d63f9772dacf956c9944a701a6481b407eaec2a88276b7e1630875ef0,
0x2032dcc84655b2ec75707280d1a4000c41f8d99b352ab455096d04a59662a4c1637a7bdf31c9d2610eee02726fcaec0,
0x2032d9d52708227f29358797c3d31c37766cb8796bbdf1040e06b97f1ce1a40f01b31b92ad5ef82529631811,
0x2032d88ef8437a9994e69e95af873234d94d23898bc50f72f88ac1c37d4410739c0382fe0,
0x6538e43954c5e4ea192247b307511941fc0c91a50c42d348415f87609132325252be1,
0x9f760f99da3b1d32f40fbbed9521f94f66605a02f20,
0x80d46bbd365369f4d4908dd092382806ba4d49fa7079d9b2d597c4d7622df146bb0a01bf1078b6a54b245140f19c08116c821ee02a41334a793d8b19682f7caa259c2b3a471,
0x25b5d8b1675caaa81ec76960245ee0079db1a032,
0x34383e69058c3c1057d6d4e9b957c6df0,
0x2032dae876c4037bc78bc0487ca560c69a81ddf61e93dfb7964ff2f8ba81093413ec5aaa96dabad1405833dc29e2e0be2ca491,
0x12d8d7be30ae875bf9f70123483e2a1c2d20404f49a0,
0x10196c46bc75a92bce35ca29743a0257c55be32ca747e3913179d1e750ec505f559b305fe20363620433514c24d3a73794523c960ce19706879042f6d4eb5b51578d6dab7385958d6850f404c30,
0xc0f3951b948f0,
0x2032d88f6ba8708e3a882fab0d01ae61a530de496f619c6d6af903ef1,
0x4b65152dad05ec2a130fe9803905754400866f65005ef731d0,
0x7e998fce35c733596f6bb7204b14b5cedc08a630254cc84331d55148ac1abb6d22f0,
0x4b60be4b90ff0216a440be3cc610e94b6b7fc98f2f8eac2a9fb050008e086660b98ea6a0770,
0x2032d88c17bc4335665e878230af8db33ef8e37c7d3de0c4f9a19fc8f7074a2bc11d4a7a719abdfe3353a749606854d51536b54151b5137c0cd81900f4c80de599c00,
0x113e7f21d2823a8740fc26a1d40c920316414c3731,
0x20bc4a2f90bac43c0897588a6c8458cc089f06d0ec93507e03a074a5b7a61dac9a74ab412aa10,
0x10196ef52a1cd7bed75e2361e028335039ac22e25869fef1723f3b05c8df1f06767f13c3c49e6f8047b65e231798c1119ae779efa0d6967a9840204b17d75f126a486faf8d2bc7505e17579d100782f90271ef8daa329ba15f2276ba8708e32203e0,
0x80cb651c17e715c2e603ab7658653cd3ec747fb346b09f4bfbdb0816611a03604cda8678a6ba2d3d27e840a814b0e109ab0,
0x12dd96a75710c06402430436535410,
0x36291ba50b89627dceae81,
0x20357a4423ee23e7e2d94797c0c8a7d8cbfdaa72ab2d4df257b891a1438c400941d58748deb0dfa1eb6a33c80c598ff8d31c151197537f1f6beadf2645b1aff3c70897973e454e86c2ee33f1,
0xb0878f3288d9131b60055dc056c6c75a0,
0x80da0f23108d0d88a1ec7f0b16ca3f3f30e574c48f25c3a7e855ab0e37c6cdabd20de895ecdf286c528fa32b3b0361019771ff1a29c59874863c204df5f45882d8d78d0]

def stepBlock98 : List Nat := [
0x4069bc6fc94925ce1c80d84327deeaee3b11ccb1324258873ae152e0df6f415b7522a71,
0xbad2a402b14319721924768e49a4043fa0,
0x6b49771100b3f51a856d86c40d258226c32305af84c355c2228a9984913fe548f3a88fe1309f62,
0x10196ca387fd1e23e7e124c9b630e477123f6996ca7bddf2766382b3be52cad8a2abcdb95180c5c5a5b08547b2f9530dc3527d9a810658120ec4edf1b2f95bdbbe58f87d5ab822a3eb5f9fad8157160,
0x17161066c0ac1f14c23a11e4409960,
0x203b1050e0908787aaad5a06c02ea4d62c6108fad7e7e90f58368ef97311d32c69023c738298e0816c0a94b17d0b81,
0x1edd006786f429f9fa44028092042e12d94912b104311281f62,
0x2037ec1190c74b3e78be0816b7df4d73d2724f252e090fe1160645b00840b497f6e8f2200fe58245a84a4749ddc01370c13503fabf06c0ad687ef3727f8aa521,
0xd0e0fa801c92d53f9b6cbba31fe2027bf3fa7a40,
0xab124278fe10e5a76626df3261201910206e8799268408feacba024263a32cd66734b1,
0x4065be7e99e11aec31fb427a0f0f910b6450d79dc640be62c370ee837d81f61fabe66a2fbdb1da5e3949a86e8c8110e0549a64c0,
0x517dee0b9619e394987ea86e8c8110e0549a64c0,
0x50208ea37a4d4441fd4cb07f202551d6019d1acbe672d53011911,
0x20311f3f44694352120b635ccb0df8f31ee0fe4ee032437be6ada7be6cd0ea2140241fb07355aa68e9cd65d0117b9fe1fd3ec7bf7a40,
0x2032d9479588f9f83f86a60e120dbca284f71b986bb1d56f58cb07998a6b3b8c105be5eacf86edb5136b3a3045f3055209baef04a19e41f5a16827df346f9ba9dec38fb08820c94af98b20fd0,
0x8a55ad229c342d78db760ae0,
0x2032dfff280584a4eb1cd3e9fde7f73068ed32da24a5ccb07f2bb35d551d6f9cab21d29439a0d85892201a5cf2e89098e41d24bb99037d3,
0x8a61c908f45f99623e0340,
0x1019371aea7ed450a96f9baf9d24f1abd33c3e4475e3216c8a7deebc816d1141e604310e2935830fd68d077ced6c0ac9151f7821102520,
0x3db512eb6e350b7cc16080,
0x4065b28e1ff9fa5623ee2688be5ac82d46b9b7be7086e2e726d5795f3c7b65417cf5a4fe1d919fba97007cb15f2f51eab114dcd03d492e4324515ead1523b2bdb801e70,
0x12dd2e3ee766d4a170d7d50,
0x108809a6fec1cf8a93ac716ca3ff976c7b88669067fee281f7cfd674962b1485a82a09e3751f9727d6ca264524b3eeaf61,
0x12d947e7e0b419022e19a01481b4ff66b0963b8a18537cb50ff7cf936e7decdda9fc222cb52c1f22b77369cb1f38cbcd1e877d015763da1529dc50b1c102d7d54280ae0,
0x25b28ec3edfc27b0d4c1a156ee6d21902a771bd65108a163477040ae016a19fb2aaec8517b150ae9840,
0x20328e08407824915f52ca158175c9e407b6a1,
0x96ca39f77bee9e87ad709a6fe9fd8396b4df5c099ecabd348dda6a50efa1a1def622a39d5d029d605c906da800,
0x10196f9f8269bf82127f088ccec1ecb521befa0a6dcfbae3d5957a6902bddf2c4dfc8aa19f15f42693e7f9cf4bbe8884ef61ba1ef7989444143e86a17885a8b2d361988680,
0x34ad7d058c22a77b0e7c0c00bd9dbdb0af215029f426864ac319b2e86,
0x4b651f9f93f844307b2d4df456fa0bbb1efc4dcb0248391699317994f37c6499814384d8743d6bccf374cff47539cb5afa33ab87cc5ede80b87780,
0x203cfee60b7612a047a9ce1fc0217812bb12d63a470b283f14e70d8dcd7720193ab419d126ea656b1da5e945c4594afa32aa8657932ce1b66ba03ba0,
0xdf487c66e8560ced02d11d9d7e13d031d5549532b58a90aebe65bf2e1a57120e8c2754334aa3f32b01,
0x213b1fcfd7d1dbe82dee54621b10b61c943d6bcac2191e4b4c43d8fd161f57bd006c0ad7d25be50cdf4780,
0x406b1c13be8edf416f72b7d2974eb5e56c5455e6dcaa5a491bf24d182cec8641b080d7b190865dc7fcafef6007bfc6f64cd7ddde4d0b1144fb3f5191db4ee2d806c56ce1b11beafa0,
0x20303697fd4897856c3fcbada0c1dd7733b05390190c9ff2a7370d88e7afa2c416c8c80,
0x19fa683cb45e5b6cfd5de81825c254ec907b85dc0320d8d7c0,
0xdf47584363df414a3ad7f9acc392577d31ed817be9ac55289f6c39d635f3edc123efce6177101a892a1b0ff955c273e16c0,
0x3dbde89fa5c29220,
0x12d947be8edf416d3262f3931c881e94f2b6605991d04efa5ab5c98835306c3bd63dc50f268c535be9cacf628a93f9bef04ca091d44fadbbe9eb7701b14702511f4c3550cb04053b0397725bf21b0ade977aab00,
0x3694e7c5226fc701bd30ad507be6a0e6b2d910fe4ee13d39a5fda8e9f9de097bcb9848e83609e2b49773e831abdfcc0d560838212e99c0e0,
0x14ee979f9c7fafd92922d2624b4388889409b46424ba65a9d37415e07751299a760,
0x12cec74a7716584f410bea488807f4ea48415ef2e23c7d8425b1,
0x17dc5f70f083e4504647ef0,
0x4061fd964dc6bba75aed4910e40002460565cf48425f514b3df5347cab390b26a4b504dd92a83bf8f0324bc1fe4a48b49892d0ede06e99c03124a123df546e6834ea1fab7e7448ed2f4a2e22ca571b95bd3cdd2df905ac0c7740,
0x8bd0224353c708850d3be9b42c43424236d1,
0xa771b017a8581fc484064a401fa61e7467a400264c0,
0x2032d947bea0f3f5f415964c47bc1aff8486188cf709b9b72e09dc629abae1bacfbeaabc804c2d9a3eacecd01c66045ed1956f05861b02dcc0a0ef0b4a90e7df6027df565778259ed70449f597420f9c93f9d6faba064e94e009d8664c35045a9f67d4fdeff0d0,
0x288251108880fe0]

def stepBlock99 : List Nat := [
0x80cb651d0613a3c88b713c0,
0x96ca3b0fbea0f3f5f475977d61099372cf2b01c45e2de2bae02c316e36d07114929f165bae85f596fad2fb1fa74421c8ed2a3f5c7959d9538be35c40a6684e9486aa228fa8684840,
0x1a4e0a59fdcc2966d04919092c290,
0x80cb651efa83cfd7d1dbe82df585d393736fffefae2eb418acef01e3ee496a098dffc37681cdec04b7afaab28850,
0x6fa0b7d7509df5b45bb9f22cc0a0,
0x7b6dbbc8b94aa9f0,
0x1b169d0aaa04a0a227009c0,
0xb8b0834fb41f14c5d011e4409960,
0x80cb651efaf3cfd7d41be82df477b61336f2bd0e2def6cc08bc371c408b1841619bc1a0725b98159140641de4cf2e7efafa59fc39c04a106f1c10273f3d51f0a87c2f17d81aecdfe2dad184e0513407325f6141aa23a81fb32ce08111e29614c2fa9f60,
0x544fa1bd59dafb9daaa87c99c01aac593524a06e83bc1f70608831a82e17ef0,
0xb6efa7b9e0a7c313ab8dd1811,
0x4353077ac7b92691157d8d0,
0x12d947bebcdf626fa821fefa2b7d05e7e02ee9d6b8d7959500365aefbdf647c386f5f65407a0f56737d0b9f1ba0c4b1648f5547588f5502ea800,
0x80dfb837b9d87c907ab387a03526a39f94a89cc3c07e2618a4c92a09a80f5a6982a40060,
0x80de007cab398d35071a52a25c03f01e80d459c4c873bee1e13125a807db3834c29a0031523df7ad4a5a6541322cdc0c7740,
0x4077da151809b70b4d2a93f4d00a5c305e531c575baa26238df9ff8da24c02a3f210df970499e6555265459db74d4f1ba09892a0ebc0eead7153967e0,
0x43fad774ed4912f600036f2b3870a8c0605ea74435cd283733c2c3df6741b2edb5fdf695cfcdf4de8e0759d81,
0x4065b28e59cc4af2016705afd1127716ca1bbae0e1d513ab81ec4d8ffd0d4c98a3e1a0008b82511d197d3990b38b536d2,
0x2032d94795df6a416130b6d0e2def6cc08bda64b4ccc20de05b92f99143f0e7ebb2fb5a1bc7005b48f8d09c0020a2746680e640,
0x94709a2f64c2dc4441762244628a83629440,
0x80d4fa750ef9ef336eac97980,
0x10196ca3df6c4d7cc8516441b620eb7d650588847a2d345e48d2185cb210555cb4886f2a1fbbcb0d230015e9587beda87f74e5ec35d779278e8a5b229535bedccc0d4b3b9fc10a7ec0eaaf2aa9c760,
0x80cb651e8b220da220ed04a40b0fe044907ec5ab55725fdad3a5950bcb0fed012f48fe85d8782abb592aa2d04aa85922a12,
0x2032d9474b848e0381ae624e3d103505d8f06cd7ec101d8c535d2034859fab8738f055d8cbcb64eb1c6b8c49363651701fd2023a3293488965902b34d3ad39e9550aa11,
0x4065b28e6de577dbd0586e05a0cd00a40c962f603f8d7bee08362e3d6fb8a1bd2509d5a1f259e8fad4d4aec4041f82da7462285266e62100,
0x25b0b481a6b28107f39e230524c5c0,
0x4065b28ec48a7616cd0df725bf82127f08860e7df480da0d20571543dc431952ac751cd27e97c839c9348e4245c4a1449925073687d028bee6b9f94474f500be813698bdf372749bea9dc1,
0x10196ca3d5937f04221808860ea7b993e0e900ac431fd24fd2a99170f7036402937cbdaa02656a744d3034800c549eb4b7c10f09478b3f5d01dd37f1,
0xb087f0495643e22abfa9109b71fed2059799133ac5018182be42132b534a6c4504f5254a825a9d3a31227586692b8c9a3811,
0x2034f07b88cc54ed2eea99fca0,
0x93fbeecd8f2880,
0x10196ca3d875ae0952bee62f6a1e0b89ca9d10f65f776fbc337e23c53b6381b98e61e0849180c51559f30d544ac10f5ac0e950496c1,
0x126c3a80f0ea23303f834a0,
0x80cb651f9fafb322351aef62e9b298edd092382805bafba3a3e62f39381e94e3900392fc1b2efad499202775033cfd037cbc39ab6b0e1e510d41d7dd5bef285a00a12c3200d90766906ae5f7a4fe9011a3b72ac7b8f2d7d5d4921f0ab55c092a6d8234a6920,
0x101947bef6b0402e1773dc68900d005e387305e99abcc0d55b2fa4c1d36c0,
0x80ca38a44df864082dfb1b779d7e7e8795462fbc555aab885d640,
0x80cb651efbdad371914a84c166be1773dc7bd03040d005dfa0af98fcfd7e7aca9b50902a1a74abccd4b12eabef892c5f7d56bc752a76b63dc3036233edfa1a9e273155f78101b1d8ea1710a8a45d640,
0x40703102d780ee1907e2671b9e974ea8cc4f00,
0x40777c1c8b5e56ddc06ca304a0f0e9ce9a5e661d8fbefec79d63a95e6a44d37e556a8f18206e981d4952df90,
0x4065b28f7ded6c4468188b1e10c0b06e96c57f0e1569191536a54dac92df15d4f2c07e730,
0x2032d947bef6d9fc9c0f4c5e5cab47ca76c6610ce201c05cac1b827719b742c2723ee7df7e70e0cf81a159faaf5d7629536c0d56100f79a74b2bd9bf008c800a12c0981961d411035606a3fe25018d152398529831c666c15f81579ba68e53a71b2fade9973c19c0,
0x18bf6b7da1707f45725b2fb02dd1e017631e3726f50edf0,
0x4060be342da41e97ceeb037e20e1142416e75f83656dcc00883d7e67911fa29e21c0c6811aa7b2171115efc8ece159c7d37f2,
0x10196ca3df7b6fc139c52b0b419019a81b4ff4960160dc13b8cdbae78987c607f6996c70e70e09e03509b06b91d2b3f61020ba32bd92862970b565f84693b4793a47853c68e4f6ef92932f06344a23d76d6d952c812e0945aa0da75ab352e9184c0,
0x2e7e6fa0f23c6070,
0x101dcd069d59646552e99b66ba03ba0,
0x4065000a549d1ea4f3aa78d73095d8b37a51f9957a6d12bd921672cc840049614c3ce62e8aa88ab096bb09582df877a6fb6068accbde2461,
0x1e9c5fd7e85d02350]

def stepBlock100 : List Nat := [
0x406cb03e4f0083059c16e3ace42c6351e3765c90cb507dfba5aabb544815f8951fae69d573d99b653a2ce9582a50170268d42783492c29299c39ba5bf322cdc0c7740,
0x4066bc471d3ad70000e4ffe0b53fe1c0d8159c60defc337e29bf10e070a00,
0xe07a227307c83680,
0x2032d947bf04e717ffbef682dd63dcd781e42dc6dbc1b83461c2bd54f79e42892fc2b7e2d09df5a6f67103b8b0d6c5fe02e8d500082e4df9204a809089dd187a8c3d66fc628305b52f8d09cad88112def42e0,
0x87a30f74e51efbf577bc6706067a847e9020,
0x80cb651efc137e35bef690067102e5611ce101e84dcd781e3c038fccb229cb0e6630047dc3d86fad20c936190fef98fcfd7eb6ebfaae5c17e39bf0c92c3042d926625ea240831a58f2b34cc135c90,
0x80cb651edafa6bc0f11396d13f90c0440ed4fcd867d53814e7368ff4d1efc32b4537ce5d31cac8fd959cb89523a7c76eaf2f710,
0x4065b28f6d7d35e078134dfd3f90c1f7058ed71eacabd368082cfa39df9041383772c7fa7d937004bf0c9bb3af211f3a2b330f39b7074eb5e5cfbe9d5100da619212d2b515216a78cac16e82543a775153967e0,
0x4065b28f7e3dbef682edafa6bc0f2fc8b73e160849fd83d9f98bcca7068159730415906598064a6f84c6223aa87ad754c99ef7162452b60,
0x20328e3b16d7d35f7e450581602106f1dc2c838adb3d90645016b8a84cf5a24640,
0x251d3aa6d86427894e9281a4c3efc93844cb0753de0,
0x10196ca38ec345e42223109d8b3f973fb0722d7036f4067eac7f14016e0f072e43e2a03b61c4b4e43d311f07f4b647e9a5b62b6b1e96b48730816ec4e39c18d47a5bf32cf9a4abf28dcefc4b17cab10b990a3020d26b2c09d67e18e1be6c63d03ad4a06a46f588f06df3720,
0x69131c1a28a503883f89fb420f021f7d480fedef42e0,
0x4328a523aa03fb5fd83cd9dd0,
0x2ba93805d945b6ea461,
0xe9fe983f21ebf0cabf2e94314f47529e372889b2bf91f9bd32d9dd66e4e207a0,
0x10182efe0882fcc37e6539af84034e442a34e42b3c90ae15f65ab423ae0,
0x4065b28e3b1d4859e53fa002e9bd2b3970c7bf2acc704c5ba2f38899ac36ff0174172bf2cb562a11d44e128e48f7d434548f018c3fb19afcd2bcc4ffa6ad5130ba72068a530de9939419cda673c0,
0x75b93f394b544c2da681a28ce39e34e1,
0x25b28e3b013a3c8df5a45ba2f3883601cf33586c2e8e1844075131d7e7154243f7e6151cbf328ba1,
0x25b28e3b059ef33cb91794f4be56acfda5684095ecdf9b46094fc270176f4cdf9d63126c22b5e3fd312a721f6528960,
0x4a38ec106220e66c22f7e17a9880e194863c4b3f59521190a6a2,
0x1019471d80e47beb5c6ba3c45ab63f99f28f18d0fdf9f4a380d88f973c32d910f289c86e35e96fcc3924e52544b40e36fca24d65b9a1745f0,
0x20328e3b17e79f2f2b058a44dfbf40d5e23c04c23df5a7e285ba2f38866608ee43722c2dcc36ff0174b6c8d600b916537aa53292737fd77ec7e1509b1e48a1936f317c8685c1c5b4d37b9ee031e6c28edfdb010e0,
0xb641c50536070,
0x4763bd2fd137e850,
0x80cb651c7625382f5bc7f8c01b4e9a53b2cc8479c1efacf2a877e028c7fa70c71e42055adf821d7bd0b9b2fb024d31e850dbe5a4dea90,
0x2032d9471d856fcddffdd77575962082e2d0babdc4d1c017d02053187f21725b0f01b35ef8be55021c6e4936fc1ae594f21ce05a42450a093128d5b8aab5d1,
0x4468838913bf4980fe4b636655a0,
0x8d71403721501e09c80fe0,
0x203499cd7c2fd3a41efd33a7c630,
0x407abebf9b994b651c763e2912d3e3f2e1d82e1bb6f36e06e50d8704d97e8d63e029d4cefc838a00b20a80793d32a128e69f3ac8d7f03f6cf2a6d60f408145f35f2,
0x80cb651c762fd131d612d495f5202c492fd224414dd0f8c7bf4ace100748ff99245fa84878bcc77ea553c68536512a6d5441a41f590502fd3a2c818cba8de990f2e9aa16bf51c29ed3ecd95fc0f4d9e54e20,
0x9471d8a628102ca154920a53079a38b5ea116ed9e5990cda714090eafe0f222b0b7d1,
0x80cb651c760d781e08e5f934163bf0f2b04f0b6dee336e06f7e89c38f2f29efd1a0290325819022e8eacc776638722612b2dfa20d4bf549061a7441ccd845437b4c4fcfd7e7acb1058209411203b063d71412114e723dfab50f9ca47f81269078504fc0,
0x12d9f436c8337a2fa7afcfd1126083480ec0,
0x25b28e3b07d11fcec2539a702f2bed90724c1b421dfad4aa2fbf87d5a1ec10e7352bf3f71920d02d1b34ad4a88b645e5e5db4e5e13cebbd1bd5cdd0,
0x4b651c763c3ead4ad73eadf9fb8749948f2d83a55a8e84be91b50d6366619e90974cb71c1ec4de14b0b720e5f569e473ad87d452ce82106bedcd17c10,
0x40651cfa25654005efd7269fb643c5e63bf5edfad4a21b69b50499cf09b0cdf4f48e8898adf4fe458560,
0x18da3cc55a0864520,
0x2032d9f43774bf2d42191f02562f034c6619031e905fc430a4a1986a9102147c2dd183afc45146a3ed87dce8d3ed7e2be317c1bf62fd724e915288d14a2820,
0xc9e75cc19bd21fd2bd9806b14a9ea3e8ca0,
0x497a2738c03236b8e156818826cc1fd00d5e61d788e02b7d7590e29dcda029580,
0x10196ca38ec1f44bf6b400e20ff305e3f59c8e745005908e9dbaef5fb24e77ecdf1dfb47061a95e6132c0fe4400,
0x80cb651cfa2fdab2fdad00381614cefc6be3f59fcfc61fc234c2e536613286eab48111b4a944bf320352779962022201fd1c749a0,
0x19121ae249ce16dd11321029680,
0x4065b28e7d0248cb69f4dfb64178e063963d4889b5abde15cc5070de7e1fcc511f19b31e646d1542a24497f833b70d432c44038f6a5f3e0fcb73927f22cef4043fab7528f03d263f510bf6e9b92b3276fb3501ad5d39b7cb25859ad0d00,
0x40651c9a0488177eddb7a7a44043fa0]

def stepBlock101 : List Nat := [
0x2032d9473e812494f63c638cb85a05bb173ff9e13ddbc1f3927f46dfb954705531fb8046dd4a6a07f57e0d815ad0fde21cfeed0,
0x40656017c638f217ee96bc32c2780d47deefcf3f2b5212207c49c5f0,
0x2035ce3f2450abef766f28fb376c0af770900,
0x4065b28e3b07d02488fda7d329c177ec1bf70eb78febc4c545628ac600da52c46883a5296772bc9679541583bf86fe0c1fd7eed6ee97ed69a88b3bf78a0406a1962a42201431c743249a68e3fa4040,
0x101e7f44e33edfc26893a0386fff20882d9471d802fa40690095f320f03e4fd3439acf4f239d0388b8cf4ee218e36463aedaa46f5faca858cc4854d87d236ce8bf62b5fb4a0,
0x96ca38ec1f440c9608b805064066a6b049253c30a7b8afdeb20b502427eb376ab709a24eb2d486fff2088442ddb67efce5820e2197ef903832ecdf3f7c7c99475aba380,
0x251c761941e082aa70e24beabdf9f6fd8bab8906000,
0x4a38ec1f44ac1b0001efc15d6d3c7faff2b283c15fc0586945874b9db77d3d0,
0x36fd7b1977a61d5851e2cf0,
0x80cb651c760fa11e1838922d77be0bf18d71403ccbf82bb76581b1472e7a43f88fa5b221e41090dd1386bc2690e52df9d4805ae144cb6ace4791d3c122024756f4dfc25a6926e2098bf70850,
0x406cb25ebfc5e86c04d15231f9342ef0526fad17dd28e4993391000a779731,
0xb2c5e86c04d1522169c0238fd7783f3df5a0f9a83a51c93266c34fb22d7ef10edb00,
0x20344b6c7605f75f96909473e840c05dfc463025d167d933c83f35fc557fe131be86553e7b4d77824c1f22faec1,
0x4067d0cb09f0740c41e8bce20b734c2fe332fdbbb1fdf5a41284d05e92897fa27b709b54924a8fa194fb1cc24073b2c1,
0x6f21b737f120c0,
0x2e2c20c137284afacfb41fe6a090f9fdde935318690,
0x2032d9471d83e8bf7e9a70a44479bec2d7f0d60f20fdabc4780984795f8e2b8b745fa1d9982dcda984585b94cce21afeb0277132a1bdfc77b77f2134fe1e4a12b9e0d013967af123e35f9ea2f0ca1fa8cdefe4bf211899aeceeeb3090f7a9f62962fa0,
0x316c680ec45b8c3c884daca4a91e62073381dbc80,
0x101b080ef8db5f1cf9ee5bdb0620a93157c42face94c989d559f66faa8b62616150bc1,
0x128e3b07d144f561fdb02e1362a2af146013f95a2f16f900b3e4d2fe5a790bdc242fe63ab6db4141a3edf9eb44950,
0x102ec350f6587d0c3d341603b699523bd5cedbbf90f1b0f42147479ada99e722257b74f8576747652b21,
0x4065b28e3b07d013a3a4817382a4494fdb45e2df439504ac877f35f2e2dc22ca66c5f7f3931ac771c12f9de8188f259eefd14c40fca22700be1e22b5652cbb0d040dc5f4d7e477a9195ecace80,
0x76bd6d11c12fc2640c44c6d1f65a5dc3ae22a7922ac5a8676d06bfa5d891dea2fb5aff6567434a1,
0x15fec31b0bf8440c660fe0,
0x4079ff3d2fe82630,
0x4fa032abbc750a53b748a7e1eac51,
0x2fc3d3403c8a3f23bdecace80,
0x2035c645faac71ce5b28e7d17f4d21caf3b01fe2f9c02e1018e22abe9761afdfd45db9624754922610b661534e1,
0x80cb63b07d0c3e5f9676b459ae85fd16fe93e30a693ce88b337a657b36290219befeaa7343280614ea9e3400,
0x80c8e151526fc94923cec26ffa3c8432610340399620e70,
0x80ca38ec1f430f02c098476b4f8f2fc172b45e7102dd677d692dcd3022cbfaceb762a2ee513fa5cee5fd761baff4081b017a5485a8286792432b9268e6d200249a64c0,
0x2032d9471d83e8bf9481611794e138196705a2f16f7f3d22cbfb0b2f1c1a2a913afcf727eba090fe6848382e1f0f478d03097dfd1574159d307ed00e4b91277cd6d4009441930781d39f524b36f86801ad4b35adbdd0,
0x80cfa39b97273168944881110c64daf26d259fbade8d7f09ab04ea7e26dcc1f22fb3a1,
0x407125690e0194bc804beb2cd6d6e6ba057e2f9a81a244e49f521e1fe3bfbcbab2d2,
0x4065b28e3b07d17f650be75b455225fca4b3b2c2d016b5cbd8391ef90c4752e827e9baa25b621fcca9d246665ad6a4ca35a63aedc7a1ce16d63afda1ab21057306a78c7596a32fedbe396fc8ff33b45a5fda6221871a00f97b198be9d5730,
0x2169519900b5e93dcbe92b8b1,
0x20365c6b497eb1c4bd0333f95846801b2cf3e89f3579ba289168fdfdd6d7a1e1f9a553f793ab1bdcc877ced8a90a9352504304f33b1de1,
0x2032d8ec1f435a4bf61f4ac59d7a13a917f7967eaacf1fae830f06e5d7f18cdf4cfb8b9f90fe96c8b9c10e22110375ae6da49d5e8d7f090,
0x101dcce700c9d4e89d291da50,
0x96ca38ec1f45fdc6538925fd96fe52f5d2fc2d29bd1b52b0723df276ddad7a1e31d6712035e3f8a07b54ca740900d8629dbccad65be37f7d85b0927f1cd91315f495cc11ebab2bb87f2326bf57654e6ae25fe0486294e1b148ab76da20ae0,
0x80ca20a6db65218254e0,
0x80d63bb60d8cb9dc9c71e3ada37d09ba12f31cef1448f22c6f7586daba112cad57f893808f879288eaca5a989800be8eb21e0e28291e25038de22292a6582784799d8530219498ef2a72,
0x2475110e09199629611e2fa14c8780,
0x101ae7210752c831289f5cd1a8f35a625260b429d61c505cb738deff2343348a5429551,
0x4065b28e3b07d0c3e578bca83b65ecf7e87ae00a066a2d731d6a47f1ec76e31e242ff1a1a83addfbebd688a934bfcab6c97ca5103057d3dafe2cd865539be8898aca50acfe450,
0x50aaf552858758ef0e0910ae4280,
0x96ca38ec1f45fca6ff0ac3cb3dfd9449253d2b13b0175ae704ccb59c38e6a5aeabdfe640909f9bf8442214cf6ce691768b5cd464a1abb5fe74dd33fd1d50dd68e1b023ab7789b00,
0x80e6782104406f6ff27c1158861a433464e7227099251e3500b7c16982a40060]

def stepBlock102 : List Nat := [
0x15ce1f1255907e92d26964d0cd495a312a090,
0x9ce37d3a342b15f0,
0x4065b28e7d0c3d23ccad6d72b5c605e2f1a4d7abfd498eed9c7b5f9701677325feb7e7159c2690e717b41d98e8f68894b3d581d82,
0x406ea5599d6ebf319701d81,
0x2032d9471d83e861e59c9d8bd9efd0f74e000b5eff42249db34f29c16cfd53820aa9c38b174d94c8d295aab9d124777344716242ff4b130a692b67cbfd88ace7f117852601754c9a45feb549b990b3aff6a4201f1144da4a09e0,
0x2032d9471d861e734182d7c2f0a01b2c34835709b13aaaad1af123bd6820ca2ae5ae694432d5423a924ebbf29e4b4bfec2b927816c1,
0x2d38c202b83dc565a9eeae40fe27e275df4145d0a49e1fcd23bd568d780,
0x10196ca39f430fbfdedad238172bc5e63bfe09ce5811a41ee0764452224e015bbab01,
0x2032d9471d83e861f7fa12cf7fb934fdb94e0b4d94ce0826de54ac91c8bc5bcacb71a2cb7fc562a2ee513f9dcc4286ec91ab8d1c0048f8522464c44485226cfa071a5500,
0x80cb651c7625382d78a3fc603df59e1345e5b8448004d1c864c90739498d764ba2d959322249a3774960,
0x80c2651d178b70596e32d1122650ae0012e753a9df791aa5381d4840,
0x10196ca38ec1f45fe86ff9269fb7235de9b299a74479be72c4c464874c798c1e2d5b124d34069ee4acc6d9a934888abfe69b32d85ff4463bdfa1eb5c6b8f640bd41b2534314ed8e00ec86e89c398784394a826243d694d1823ab8d20ad44abfd4acf2887b40,
0x31a852886084da0ec4b634869c39c0,
0x123e6c812457a20f7fd991ceead2e73087352e1d61003185568d98d20e7087b5e2229bebbb289dcd92c09100b81,
0x2032d9471d83e821af64ac178bcc77fdda041ae690498c2e536601a86eab5ab987496cb9d262ffb2c7e37b7118609b3e69dd7b07f5990809347d0,
0x406090a5851c76269020b0,
0x20328e3b0be19013b8eddf305dfca61ba8f5729a09b3f69409a9dcdedc7ada9b396494a5e57fe506c20f00d239dd780,
0x10196ca38ec1f476effc32b2a005a4ce6d6291c949be864baffd3166df99ee44a6bf38eb89ed815df31291cedbcb75e0881eb6a9dcd0,
0x101b7f2180de691a407320e73927e90382fe8b80d61b20,
0x20305ad907657631f64826c68e3fa4040,
0x10196ca38ec1f45fe86ffaa69e53c8d36531d92c00a4d640c8b8669238282ffe32bbff6b1516303728ec23f8da4ee2cf20e4985510dc4480687b3570d220081faffeac18888c10fdad45e61134ad399e792e0,
0x94724c7be2dc8684b07f42ecdf97a5d4055d59f23ab51,
0x40651c760fa2463b8ff181f1e8b26409f82ce5967bc84a82025fff4270345e69c5b9581d0,
0x1019471dd1604e060b95045e0045b8c98889581d54234e98e70c0,
0x80c760fa2a323d1ef97b0d749e3a296c8ae787cfa1b9d5e2c64d87279859e0b59b7907a0c9a0,
0x4065b28e7d024929eff437ff905c8d8b8efe3b102f64c8441b68b220eaadda2ac783f969a2b4f918ec2e5b489082e00061bca82ef04afa0243586159be2a1b000a92adc00488c3d7949600508b8fe8c70f985d8781508d4221e4594cdd73c2937181af76d924c01a0,
0x4065b28e3b0a31d88639738abcb082d46220da8f0d68ea419bd24d45a7ca0254360015ef92c1fd3040bb2240c70,
0x4fe8cb1e909b1dbaef05d89f58859d2a9ba770,
0x80cb651c760fa1b6bdc16fb000480980152587be133be8bc7a8b719306c15e3ae0c8b96e0d92cf4874eb400,
0x2032d9471d8c0069b7bd4cdfa2416d90e3ddb9cb9c55a715101b6b9a7d072d75c1c65a3ebf4e6fda020014ee2283513ca8f8586f8019c008eae1363261fd22f25809bdf0,
0x4bd9efc0f3a21d294448d231f77067e5bc0,
0x4065b28e3b1801d62e9b298ec17dc2e738b2b08d00b357ab780e4fcaf449ca78913ef98aea79ee10f00424dc4b002833535845c364abd7b01aca0cc913c833d03cf49faca49827934ad0,
0x9ec93a8832a7996beafbd0572141731,
0x2032d9473e8c00ee00942d005066a6b2060bee1739c5a3ddc449caf40484fd01d1095baaf5ec54f10c9b4dd8afe72fd66b7e35249959dac2d802992e01849ef9face92c5ab75c44083a5d838e4741ac7b095062ccbe0e8cf70f3d274812e0,
0x96ca38ec1f460077004b802d58e92e0bee1739c4019abcaf40488859b849c12aa78003dfa1ec0807018c31c1e22418035770810,
0x96ca38ec60077004b802db85ce7144724e56f9b980317be7b13ea20c8e930c31f0,
0x27bc19272b7f0ea20cb1f6180,
0x4b651c760fa3003b8025c016e00d417dc2e738bdbcbd1272bd012221600e68e32cbd99b4a9f25defd0f27600c0389ce31cb5a2418035770810,
0x4368bb532f8c0571040,
0x436eb34e1ec7fce098a533081580a546194f2ac4cc75c80c0,
0x10d81716a0990fd58275ad66daebbdc75487c2fc339e65fdfaad5da73078c917d0,
0x2030dd920b530bc4ab00bad704c8790ed6b36d7575c9fe2df7ede01265b9060f40a265c2e84bf85f504497f22ff1df5c7e4594fdce5b8bc503844241f3f7e0b3321,
0x21b02e2d469c2783d4a336b591999fdee32e2fc0a3009a11953e700a41134290,
0x21b02e2d4c2a1c0208cc275ded6b3bdc65c5f81460115c7e0144f780390700,
0x21b8ce95f6713dc500b8b56010423ae20034bfe4661333c7da31f6b59dee9e411c17fdbe8f8055b4a4ede0c913f69e75611eec9c41116d44950,
0x4322cddacfc3ddec0821c0b8f86c2f70,
0x10dece2781716ac02c92d04d17e3016811cabf8c2845aebb128e0b0e0d8fd1805d6c450f306961cf704314f75c4cc80c0,
0x437c3c0308170fe8b25a6ff5c6936f60f5ce00]

def stepBlock103 : List Nat := [
0x86f381c79b7ac24a491,
0x2035da5c56eb9fa4ccabd9fd4434296835047f1c8259b8fcb7a78f119c3ecb5f66b8c8da129f198e0c2e15c03cb8ba1,
0xbac770087366a6f7f665b70,
0x86d57b38071f9d6bd606dbd98d9d90,
0x21b54481b6d6bd5608f1bb324572e7923c671be42b00b5ab03,
0x80c0b86a2ffc24a56683ce01b747b7bdf53270ecf2edb60c3601b237079d8bf4dd035b3ca71f9b229161415020297fb00eb8079816efcde11d615a0439bea37bf6fdb731eecc0,
0xbc27cd5a1d61bea221db7ef798f5b7ecc0,
0x7e78081ee00,
0x80c37adccb97538f299bf26d4cbbde978c50df6d9e50762223061b02941b84281f958bf5ea88893f26f2b6cdf010ab05f9e63b322b98c34b25f647f7787549ca1302ea46051b00bd5c2ea291604fb8079f360,
0x80c3719d1c367c3c032817c02cc7f62c5c41921b417c3b0c020da4601a4839ea0eb2acaa06fd5d5132b556420f71f807d37cce757cfc044aef00db5b5282668fe0,
0x9337278fe3f25280,
0x2030d95422c97e0246b70b5def7a5e1d90bc315606544407f675280a500fd6dcdb156a6f2f7cfc39b3376d6e8449c6f443ceec0,
0x2030da3870f00cb805902f808d45b7f366b4836f80690b42a831fe168f2b531d44f5075883d5d20fc04ab0d0fb8eb60b266e4f1fdd3c1f81fae723edbdef62fd0ec37060c0,
0xe1b67d6f751228762222db1,
0x10186dc57205d7fd0938eb64cddfca714f2a81c62af89d1b0c04ea5c1c02e76ee9b8d2c29d7ba16bcbb821,
0x406bb87ead8bc77f8b253a0,
0x10186d1c3878099c0308173de58535dfe82d34782769108c9f49abc319b7ac015cc05092fc052d2fdee6301d90bd60650,
0x10186eb6d305e024499a7fa2ffb2331444a646eee44240c8518363340,
0x3139d92139159d18c1995b7a4cbdf26757d45fa4fc0,
0x4a33015b9d44be1739d80b195df77d44fc8500ea5281684449c02b770,
0x4061bc05ad172992f7dc276319be67c3d2fd5aee67ab5b6997f2669fe65a91988ae14e61a3996925d70,
0xae7ae7e83fbcc6965ee0,
0x4061b89e8e1c3c054e0187013205d5885fb7f366b4809c2316701c99249c14f67f4590617076602e586bfd0fac0602f5c7f54970a1f5adb4dfbd8d1334ff0df91989b06923ceebff70fa0,
0x2db50faf3fb1aac9e8df0,
0x21bedb0d7fe121c12c05755907d56031573d73f574159d34a8583f6814c458ce9d0525f3c0,
0x4376b813caeac42fdbfb98017f19b3167ad5ccc92701924bd638df431a081868995d065a7d41122ff34794fc9225fa7780,
0x1824ea651634ae0fb3f8d44368520,
0x80c3719f878061c060e02640bb7f73011f6fc6130b6ad5c80e12d3461b79ec34f80cd3de58416935f479857b57871958037d03097aff17a65038f80d15cf484dbe7f5e950,
0x80c3719d2bf0f01aa237303df35c2d1712420acbf1e3d68f30af6af0e32b0103097aff17a5a81345da4bef63f3760b3a24ec2a2f9121c90017224ef0,
0x80c36b00a95a4837eebc081a13f0f73783e1d045f5f63bc0,
0x10186e27a57e1e036701aa13730076cae2fc0d196039e32902ce089570cecba117dc96d8c892a2447a107bb740a132154ca4ac1a88960376341860f855917d90a293334538a729b80,
0x10186d4eda018ff0b324e71d1fa92232c9914aa544994f5385223f60,
0x48bf0b1ff0ca0,
0x26ec112213215435654a41e37dd81f1a5ba647cf0,
0x2a76588668aa20f0993972d62a538845078dfdf47607c67046a647cf0,
0x21b65e03a65e9be7c8082e80c1f29fe19532b8f9c0729c7e7f25d877ba1c076e03c71f8f44bfa0e70c1967b62560,
0x20311b0d7fb2d0685e86f89a63f97e55c1c587d2f6d5bfc3c004c121224674b0a0,
0x24314a48ae3a924b760ae0,
0x2030de03e58e82470b1d25d52fab7da1358003249baf8a7c07ea4ce6a716ddd4323a014e3420,
0x101a9ed54f8b589596e2947ec935380,
0x4061b0985d08c0c16c19780f55e44f3f17f8f439c7be6b9c33d7c2c70f810122f445c2dd6d229589ac3f2c1109e9b4cb2129ea45810592ebfe1205e92d84d21631f9343804531ac22b0d293428b88e441ce15c94fd642c1a0,
0x10186ec905fe3d04d96f5ed4cb469d498af1fa9c3cf44fd44d1e6a1fbd92914b73f60,
0x10186d96edc7fe4386561a314866102558eb90219bcf20d00538e9119a63eee621028b107a137afe4797eb9fb8fc8b28beda737b3,
0x9574bf8d929440f403138658e1b05cb4870,
0x4398018671621aef8115c7fbb13298e04953d19a700a8fc45521d4f429592d071fbc1c6b062,
0x2030dc4f8ce95dc5367c3c06ae038426235c4984c81a32c96807039aae27918fe0425d4357e0436c67b0b4a569de4bd58b54b0222b8f9e7f8119498aebeca6ec15388afabcf44fd6289ad142a82652f0179a87f2a5552276e7ecb396890f0219bce80d0933dd7e5ad2424f2c9947e0,
0x10186e27a57d9f0f01ab811d0981a32e11864979896826b57e043510820a962f87b5f9a93f0c067672b28dfed62aca6ec2c99728d621590a293334538a729b80,
0x10186d78a11864979996760dfd10b86020b7c087cc71c40167df45f93bc41a3ca5c8a67d21960c2c98786cce562f6451ebcb93061]

def stepBlock104 : List Nat := [
0x4361317e159a95be0f5dfeac5b29bdf3546ad0,
0x80c3613df0c094fe23ef498ac908dd8315f527e8a26d046dc09948165c8990a2454c70d4ac65a94bec879680,
0x4061b7ca8c669bb062beb2366e264e739902cba069252a28fbae53d4b92b7afd4f348a2525df198637d529e40d02,
0x10186c36b01d3e7cc31f2832b0262938a401678600e218a77c6e5e37c630b3aa53e100b4a8f69160970c0,
0x2030de253773901e8cb74316f4570264378600e2db2c4e860a73978a78442b4c779cc95206c12497faf71,
0x10186d1c38780d530c899170344daadddad758099adf8a77368b993a014e28f4b60,
0x2030dc4f8ce8e095f67c3c06ab2c2616d81215c401c25a68cb644f4300c3ed7f455c604961a1b812d0da0ba0306f4698644d6c0fa832a58235bb17ef27266c09a8bfd4a4fa49ef7af35fbfcf735870ea798b119158bfec9cd4f40b8139499bb06dbba2a96fcec0360e6d2dd7fcdd49725f2a96d928f5688c09efcd32c84fd0a790d4d239c07d7ba00f228f0,
0x4061b8ce95f01aa935c43760b4d29c09a29d14e0bd0152ff25f2a8e6528f514ef0d76b50596536f35e1720,
0x2030dc07f50ba2f85f3ef3c30a773229c266adb6f898b931f8540,
0x2030dc4f4704afb3e1e03548185fa7d26c9347b1e9978121c0a09ef034e2e3869af579d0c030dfdcc1856b16adc092d6078738c319b744e31815cc0a2921605250fed938e3205eab60bc4a5a8efe431a40,
0x80c3600d17c86e21142e0168a00598f38e7e10faa11,
0x10186d5296010f8dfd2471b505d705bea5495a1a1b6fe5a83a9dce72a252959b0,
0x4061b4aee29c3c06ae0507029acb09e04840d1bfb981b3755167b48f0e0384b4089599d9658bee2f02e8265b6263ab891244e7caa8f409920f3e048aa0f13b042e16f32059b815149a9c6055586b2ca5c0b98e859690750b432d18c0ae06514e6923995d70,
0x406b8f9499f600c1bb054e0489b5922651fc5a086855283f261aa521f1bee38c86a00590075b421a1afb35f9e476be48071e205239c076baada32de10,
0x4061b43ee3ad82c99b9e08601c509f375a6d054a6a01be3012533f3,
0x1218073341427cc0d892246a3dd8cb48b4de82d01d49f86b8df2163e7dcde8d4268309f8528e840,
0x4061b0346fee61eb366eaa9082da41b76580c22d856ac5212d4b04a9542d818ce318e929ea91d697c11611a18ae7ead45bd5747c0941e3c5815de6fc04cdf02c31a0c344b0e0246372b70bc0b2d05a7ff85f3e78be23085d02f59f826b2c0816049a63d2c4985081ce96924e37aa50f36fb6b3061,
0x4061befe4cc8b6580373f8f2a0d0e2c7011dea55a8b6087273566e3c56119e5e9ea91d65da68c6602459d9ac3c0b0b4c1,
0x101a4dad2dfd320912cdcda24a0b30e80574a3cb815a8f813815d1e20,
0x80d270917ba15fe6fe51223567f43e04a0f56a1e2c0aeae81,
0x10186d2677845d162381b54151655b15a99e769911c17e42be891d63d4250122c0bae05c497e024429384a2ffb17f57186c3295672cd97144cb78566253fb16cd2920,
0x4061b11c0300da8234c34369916c2266184a15bb1e4cd816d49e05e4dd83317d1048c1ebb71da481042bff468e439db09919c14a16820f5ac3d92fc0489242b564751e788e80e7010,
0x101b503933686fb6970,
0x86c411db82bc870,
0x2030de05a516068239817d7df65a5242499f60ad07411414a71144d8ab2a5f734c92236be60c1b81816280e0616c56b63554000,
0x4061bccf6c957de2fc9111ec28f290247fa6150a4cfb1071565ab56b6be422a0c1b56b50,
0x407d396ffa6816e30,
0x2030dc4f8ce8e095f67c3c060b2f02b2b889740688b0b4e304fa4d9260625e3064b7286d18a1b228104550054519818dcdeb048f8b60645eb803a071cda2c7fe78fdf9c6fe0605c9899a775b0,
0x436a702453715714e42086692e3963ecb7d1,
0x2030dbc60c96e56de0da563058a2a8b6588ebfc34b0822a875050e681533b06015858cf678010c9dcfc8d17347d1d21e9381996c3ea4edc4380410,
0x80c3689ccb0e6aff0a2ed34a00d804119b2a351b8578b10cc1a509143a346054a961f76cfaf7ec5ddd7d56622364be3c2e0210f48c197e33c7fd7137bf215759464a0,
0xd8f3a40d814e5dc0,
0x10186f381262b268154a3e8cac0d2882057ab8af869731,
0x5638978a546d4ef24848ae44c8f91cf30aeed4b760,
0x8aa0993b02d620f0,
0x21b89f19d2bb8a6cf8780d5c0acb2f032ab880688bce00e60b43b426e3e5134ebc7ae30b243b609f819d654692312022761fc0d4e06848c3aa385814a08c354212808b10ad821226d4878f26605f6cb972944b6c0d69ed8781b1c7f5695c8f566dcc80,
0x2030dc67a96aa16ad344b1a460384a11e464dfdcad486803556750,
0x86d951be1187d43a1244614c889b9338cf0d926706b7f70,
0x86ea78864b1d4ff95325122e1565d87eeb8d926706b7f70,
0x80c3713e33b8a54b22c71ca23091130999194e3c1a7fa4349338326d346854fd3606e5838602b7b4ee8cd73a374581d60aeed8e412af9c0deae3e72631f03831158745055f450,
0x21b1d60af5f450,
0x80c3713d1c12becea5a0bea8b822ec51355e066a7077997af28ed97dcc170770cf72414920b9dd4b2421875410f3181c94bf9bcb63d23385f5496847253276439ec3507e53686970,
0x661ab31edf3e659295fa63cadf8e4cc62920,
0x101e0744c7398a2d0b2c07b1141ecdcb40ce1e430c2,
0x407f1e8b08be0756420b2252a083caf9684e519c0dfcd8713cc5677560e478260,
0x10186e27c674704aee29b3e1d4b42fb516e9cf5e503491aef4d94c76bd8168a04d326cf2d348866fc7990b18edc9460c9c05b26223074c4c19c0e2a4cfb0568333dcc51572c1b522daf9c0e696a5510569a3ffd9800709689425b22bed9fee2d2122828de4c0ecc6117030ba3294338ab3a9a4155aa77a8fcc87fec8eeac12ae0,
0x2030d9ff914696a48c775cc2fec60c9a20ea6bd35deba4056075c3dc64855516bd7b480f21aa28f7560bff34e1,
0x80c3719ea5a6b85a1ef1dd8c7c7ac0ef5fc3e0]

def stepBlock105 : List Nat := [
0x4061b8ce95f6752c132d4918ecc9a219b4591075f8f81e148022f81e517f500eaf99374bcc3ff69266d47dd752e4adebf53c855544a540388af8df9ca0,
0x4061b8cf52d81e509a97918ec5f80e4c83867f736100d20f3560,
0x10186e27c67470a969596a3d796463b88a71e326883aad8065240607a51ed331c68f9e5e07b701d22fec626bbd7ac0eb8790aa8f27af0,
0x7030a7fcdc72c52958016e68032226e19e3608fe29573410e61,
0xd8e1375cb1b04870,
0x299dfdde781f9a9ee17199dace0142082f2c590e306d0,
0x10df8d0cd73e9a19717e05181f55c7cb450c7c0fea67baf1e75d24a9f28a908c0,
0x168099da91564d32d2774870,
0x4061b89f19d2bb8a70ea5a23a17db81dd984cc8d77b17298ed7b02664d139dd348866fc725a01c58c4ca305b26334c03486900581f17ea09a0c0b045cf820115c5155242820e936e1d4b299de6337820517f630f5cf79d375fb8c51245ad4ed2122e50,
0x10186e27c674afb3a96058c96e504d6d147231d8f725abbe32688668b7105445559a5a02b09be343317e2407fe4da54c2668c8510,
0x21bf1a198eb090397936952499a31f65541572,
0x10186e27c674aee29b3a9611a8e46bbd36531dddf1cb19324769a44337e3af6220d65182d931e2f8209192dca1b4ac58a210f7c106b0d3a82da559a63d4a8b2a8b190805a0f61a5d6c620d0c90d29b2265d5ac1089f620f2c1b5f32661aae4b16a4413030a66815cf61fd8b7a05579a980,
0x406cb125ebfd9e467d23cb3d8ca9766e6ac67083cb40aa3752,
0x2030da6ca623105024591fb9875aad63818522e469821991241f1b85a05f86719b0,
0x2030dc4f8ce95dc5367c3a96c10aa5d01a42fb63ba3235de9b298ec5b8c9b2b34d2219b321f1db352a9f1729cb64c7bb8de005973c29315a0e0a22beb1605a6a8a2ae5801d0bfceefdd869c7a098d52214b821da261963def5e7bf5f70f779dc087e7d23cb1e41a8bcb092b797d4e5f8a259b0,
0x2030daf50ace605e29fa53dee0d8704971fe859d73dd7e45fd041851ef41a0,
0x80c3719dc538752d82212c23df1a3d9ae1681385f6d8c48d3653bde6b88e8f47744c90c9b2b2d20dbbecf6af15a72a79540633eeed6060896ef0571f13a87ca736c86c3013a970b9f6e1371a5853af742d7970,
0x4061b8cee29c3a96c110e08a4265410bed4ddef0bf01c8ee8e561679ec569cde66089512d37d5b6497180bd0,
0x21b89cec9097e8bfb2d5de0ae2c014e69226e5d70,
0x86c75a989cd1a99533a10,
0x4366cdf6502dd1d6ff438294e087b590076608c65614582355b00cab1a18fa4837eeb9b02673cffbb081,
0x10186ccbe5756217f1355c074eb302d41c10f1798f047293c80bcf91f71e7ca63f53e17c68de0,
0x4061b49e1b4635bf3bdc791dfb21559620cb044a7a5b32c84a70d3c8737e4053b0f1,
0x80c3713e33a57714e1d4b60887045a00c130b691aef4d94c7654023ed9bad4070969a30e58c9b2b34d307884bfba7b10d1b35328c1c11ebd72c23df1a3d9ae16804cd711b187cefb3da00a9921d362f95a9e2791127f318fd7c5ff506fa004ad0f95534a6cef35aa9f02644cb241d1e24202beab704826cc6dd968d3a650ae57729c30890e6b040a75b20,
0x10186c2673366b4836f22459d7c1968c669d078bff9015c2b49ae29ca72b30b21cd0,
0x4061b8cfc3a96c110e08b7048af5c4b9ef9ae16813918ec47db3982e7e701310368f58c1cb1935e12f84d0b5213b3d864874cea9145ac124a9e1a994893f9927c5ff646fa004ad0e3cffcd113bcd6aaa3d722483bebd36b048321bd0,
0x2030db8a70f0443822dc122e09342616d3099119cc173f385f80e12d3462f84d0b701d33d92f4da2249a70,
0x80c36f5e5499cc173f38cf72be1342d65a04622a8de17f5cc69deb9af48a56e31a411695caca2,
0x80c36200bd47d82b39d041d242727e89fac53f6287ad0175f987edac982e6e0954462bc6140e09a181850,
0x21bcf688aae7743f4cc0,
0x80c3713e33a38257714d9f0ea5b044382510985b4c265bfc8d7794c7709c070969a325ff264c6d910cd5cf5713c98259fc4dee32e2fc0a303ea69c87cbf04bb454978a9a168a230c31f0,
0x21bc12e83809f2bd4b636a7b1f963aa664a244a7cf73681,
0x1e6223455e13e5060,
0x80c3669e1390ef65a349cbc65304cb3b5fcc5e2c0c13483812a5862658eb289175e8d97082a6ebe6c3f1c6353bde1,
0x86c2391602d81bd0,
0x406238f4d8449e3fac136a022df0,
0x2030dc4f8ce95dc5367c3a96c110e09846709c01a6132dfc6d947235dec5d365345c4b56276a64da68d3fdf1a5900b65c654b257c8b03ac15d62ea64995c92d2af9a8ac1389a721f2fc13299cd6cdeb8275b9e665db38a85f0,
0x8af0771ec606141c0b534c2,
0x2030dc4f8ce95dc52a5b04438261c13cc27984ca8e46531da2d7a9262b39a0d73c4b55a7fb144d57827ea088a0eca9648433bb2f4bf75f96c4c0e4fc4659609f4070ad04672d571fdd1c9f9d0514c799a3cf573d8b120,
0x21bc0c2b9711ed41567d6d00,
0x10186d4ad2a711615a0a268376080322ca693f4d1a8f2d3fd71e39bff4a3064dc363d47be555a68f8127b191e266f828534f33ad92e8a62faf32af99c63683504d1e72ba0a16312b1999368a834f72af14f3ba986ac8557cf96f95f0,
0x10186d4ad2933988e46a717840b9f9c72cc7ce9b051369035cdbffa18e68f269cb79a824b8f813f31e26d00,
0x80c36bd47d8734dc4976f0b7bbaa441b1b592f29828deda4b885c2def07c2690d782ca8eb15a20f0,
0x80c3713e33a57e1d4b6088704c3828101ce9f234d8ee793fba7b09d96d1b95910cd01ab185b0569ce0a441f81fae723fbddfbd9007641358d1b00df0,
0x10186e27c674aee29c3a96c110e098705037bd73e17da36d234d8ed166cd6900b8ee8c4ed4c9b2b2219a550635900ab4e70522ad51fd82951d61ae67d7d4bdc47da597383f0,
0x437139d8eb749097f0b0156a040a96ca1ca72cb9372eb9d81,
0x10d95009f0364a6a7053ac2c50ec85e95b732d82120c7b2ebae99dfdc3586c80a99481f89014149b31f64cd18416a2,
0x2030d9b35a41b74595419330b14c669d5a879b05431fc7c091ae3c43ac499d3ef400690d2debf88afc4e72a0086fbf53505823681b87cd8323783b18fb061]

def stepBlock106 : List Nat := [
0x10186e27c674aee29c3a96c110e0987050382991b691a6ca63b4588d7b2276a64c72d959a6910cd59009d32b3a653b328c1c14880360a942ea37a4f2020303ac283f39023ec7f809090f812cdc78b050a69c86c311bdb89cbfe6998da053da827ba68f326d1cae860fee65250602a55e0,
0x2030dedb24c08cc98e592b8df3a674e0066a047dea813627db90046ce57ea8032d82115b4dc18311203b0ef52fd291e28de6d0f9b5d1,
0x3d5e06db6d15be961ceda0,
0x101c2fb646bbee7993366a5b3b217f0562d781f9a6b7703f0f7cbb9785cb6a5f89a59b3380,
0x2030dc67d9f0ea5b0553822145a8e46c5d3653192dbc1b4a26f16b04885a5df19344e772b38615655045011c4b4498395631ede238aad4c50d17c01a912552cc7f0150df41f5d5d3ef41a80b41f33a0fd6f582b53b0688ce59011d38febcf16feb13c1569cd0778525c3b8ea91f99e93681ec697fca0,
0x4061b5ea499f620cc9b6f06d1e532c156550e5e16d7cd8756a8ff81851d611a3d81228306a6b42ed56804756750,
0x2030dc67d9f0ea5b05538221c15ca2d4723192dbc1b484edfd108cf85a5df1931147f532721e7af1b183b4d19921db19c60af6804a331ee92cdcd82112100,
0x4061b89f19f6752d82a9c110e0b06465319209c2300e42744233f3c8c9f041b409105c5ea1588de515e2ebf30bed15e730c89544d55eb8bf0,
0x10d8af09509f3d742e65caf2260b67ce5f10,
0x13590204e50d5176b20,
0x10186cd6bd47d82b39a0c0b96f0985b42319d2bc44fd54c8dcfa5384e084da897eefea94287e250c9f1118e22a8af280dc3783f5db182c911fe702e3f5077b07711b88898da098b82cd27032f07425debaa056fb8c0f645a2b28f6a1a0,
0x21b35ca10f7270936aea6432b25555382aa610667a2c1668e81,
0x203358db28d7794c988a684a0481b2d382d52ee1b9768ecd59ada2e27c0d9825db5f2f0,
0x10280dc88042cd2e3060ae0,
0x26b42a6f08cac8775887064a1414b60b747b90405117d31b2b32370a63721,
0x4d65bed38b693d2ef53e3edb68f52080,
0x2030d9af067b09c2376f93d089f427b532ba85ad6467a4485e8b997acc6ce9b0e6857955c1de900e4a382e1f720,
0x80c366b371a84e5087ba87e49c23c8b6b0411ef04088a10fca5a839bf26617d0363274062b3217a2f481195109c392cad77b91882c42370a63721,
0x86cd762500e153f44c69cb7e0b4426c70c356a45b5ac8cdf642865c33ab31d782d97507bc2e0b9705d382ed028884b907ff71cef81ed2cd52010,
0x4061b35fb721f82d1c17884e11bb76a45b5ac8cc1a8b61c7f0c54b64850cb8bf0ce0f0e88e4a144a0e0503a182d969f970f14c2e9ad8c12ec3f9288845ddebff7e477c96676096fa6c1896b49558102fc0d51322ca20a00f0b00,
0x80c366b8e68b44cbe473fc7e1bf77c2640209664141aa0b001eb28c44fc8be01f5c0,
0x4d782f9958e810c4ae354fbaefbc3a8407a4195f390510b02c10aa59a93bbe67f0,
0x80d856ac1ed2ac884adaf427fe1dddf2d6db2cc2a515c03e9813382502e0b31590f6c3c7dddbbbafd1,
0x10d9afb6c4092deaed99c2202680bd6706d38a3ded4cb82fd9602a2d294b01e67a41bbbcc391185133614f2ec5599dc26e07960c043510a94fe2858e0995644280ae0,
0x2030d9af05ea130b6846c168faf3384410c78d7e245d5a7147bcda10a197cae19cfb0280e0b42c1828db26ca6534250141fdf97ca166b34b33d1cc3a0cc397594f4cc0,
0x4061b35e0c242708d82d1fc405db5a40f0d7bd336160dee7c7886d782f79d0,
0x4061b3582106f2184590715d9ba6d163235dec5d36531ddcf332e9af0be02d67150,
0x10186cd783114588e5a916cdd202d235dec5d3653b9e1e8665d0bf67150,
0x80c366b2dfbe5831184e8b21f83155ea499f60ad07414db3933a590373ea87e593ff53ca3e831c76c0de455945783fbc509f4197657a3b320517b3e11ee5e9a060,
0x21b3b236a4591440d4af8640,
0x2030d9ae1396fdf2c18ca4ee67d82b39a0c47414db3933a57879efce05c7eefea65ef3445511dc9b6638f881c2dec2b451ac87f46e524636d38c18e88f3d87ea8e422284c9394dbe06922b55ac9465332254760,
0x10d9acdc722dc3ddfba4dbcbb063b5d4c8653cc54e0a871,
0x9ac102d6a3813825198c9d26a424dc32a592301f85362644140,
0x4366bdf23406e0c95170b8191e9c1b920a544e7a050607c56e0ca4edf3cbd219b825db7f689f2fa1,
0x80c366b51c8d8ba6ca63b2dfbe443fdbe0c8482b063233db68f46241284588fb6a301b522b1c15f0eb08f7de854ab1d124f09029a16047460cb6804b1bd8e5b0358c74c1d9a0e0e8eba9ddeabc4152add9b0,
0x4066bc5addfde4adce89a3b060,
0x10186cd69d1e196b5921e8b01e5b067d1b88fa0f71ddb363c981ed1ec8d9ffce72d64a602e2a2074a1ac87557dbc30b3c133860cd64a1928ababf40ee2c107c0884e0b7ef0,
0xabf40ee2c107c0884e0b7ef0,
0x80c366bd8f2fc87fb7c184b0787ba0b603d01a91646d41efbf2538d3ff6174b380ca4e787f25094cbbbd6bc7e42781ba0c4c19eaacabafc3251322ca20a00f0b00,
0x21b35c2e5c7f4e23644effeafa73c3f4a64cc80c0,
0x2030d9aca7be405e13e0c6467edd1780410ff6815ddac754746e23f0672d1e3b9b560d05d6a7f068afdca1f91ee765831d37e4d2fde23c8a41185db983627e6a52c5f43087229f7eacc8dcc2933029919715880,
0xa5317b7a535632e3b9cc81450b10009e20298e0c15662962fa0,
0x26b1d56f6f6e62081990cd4611f8828dd834d998a7e626e3ebdd23a592,
0x4061b3596fc1a4ef960c670663832184e33371ce0cf68548bc02087fedda0275727a113e78a8c2c19c95f08f638d221d295f33db3d2f26c31f83e464aae3fc3918b0a60d447ba165c70c830627c640d2e0ee15ce0c14280,
0x8942151ed0b25072c74f9dba8eb0,
0x5d6a7d216b4b920a59620,
0x2030d9af0613db1eeed806405efba2ee3e0d6693e7fd029cf432d64a67b01948768e0d77638357744bde46ea3f0df86213215748e828c9566e50b0ae6680f5ec4aca7ae3f23071,
0x80c366bc18ce0d577c80bf6f3384410c04d22ed23b5fe144f1748dc479f776cc1b0f860736c701ec75dd19fe3f0dfce77442ae5ac94dde4c9405d8b40e8c2cb21d0]

def stepBlock107 : List Nat := [
0x437e191b1acd8e67c1d18e8320fba3f0,
0x10186cd709f06338355df2c1b2eec4799c2201083790c7ad16c5d36538ba15907f1a8f41280a07dc7f2be11fa152ac93dcbffbe0da6b34a3dcfbdc763a9420ec7e2a7594f4cc0,
0x107ee9e3d9ec9230c543a91eddb280,
0x21b7524bf749425738f71bf58b1b68eae9acaf0939e5a01f8264524aabc8a794c08bf31c4706e3d3210510cbc74760,
0x86e8dae62b3dca6be3c7fb84763648428862ad96232b1067626a9da9be8bc2,
0xb20342247387e2f60993e9149306f2abf1b689500c8f5994c038962334f1,
0x21b06a71ec489bc8b2000f0e4a0fed3e077b8375312c1beae061778ec0d728a9d7309a4abf10,
0x10186cd7836d2dfbe5ecd885e2c564b31bf19b55de930c28d249a4d9b154e274c87815a47d34601f098adb309583dec8615f4eace3d6df0848278370748d1a7455512b2985450c7880,
0x10d9acb7ef9341f7d40ec334916d8cc9185fe6c0d838529465b0e6415a3472a75df4d24f63f80,
0x1e4a0f076a69f7352a01af2ba6c120,
0x4061b3596fdf20aac1b69a7f66655c8e459f6c6ae34cac8656559a514ec91f378e1b98be7f0ca0c7d357f83891cee3247ec50d1e6ad6cfdb4c1f69f966b801a6ab61da4a6aa53e3109dc1c692347015a3b90c025b1,
0x4366b2dfbe5836d35f03f5ab4ef8b4acf08864001b97dfdbe0e07d79a583912b2adc648680ce8f276f98cf14a47f47f4d07a4384c5b5c4420f72cd212956ca117db2f226b9abc8b89fb1b33350,
0x2030d9ac738b7e0db77cbc5b3783d11ffb37db45c94ac95714edc2e1e677220e3011fcad347f963c759a0,
0x10186e2e8aafe2e6be2c528631c9ebe17351a3246012b8a5240087b493596b031,
0xc553f71ec0df0,
0x2030d9ad47235dec5d36531de0db77c847db48e74295edb368644a289bc58373072a4007341fb792e0f41dcf5fccf48acb074385d76c41f0732b80f1f073b83890,
0x21b27645bc7c2f728c0d730f79f30,
0x86cdeba39b24ec2d92ab0a70,
0x407f3b98b9478ff7118b9842c46c1d69351bac6c1974b46e4023c43f50,
0x86cd66253f483c1e8db8854f8fc1d497f1ce8cb8e0ec6b3af3f663b2cb51ae109740a737a1265565f98b03467619d311a36bac16d0,
0x203ae664083e2300eedcdd18421554f1ec59e39b723172e3813f7fa86a48fffd4562e8dc102e4023cba44bc0eb15c2c520,
0x10186d175f415fec3c1ec617f06a7f4c1dcb4f4d01ecc1d483a41a74d1ebaf9805d7a00fc20ce2c95e583f59c479530120758bdfbb0f29bd1afb47f33fc0a1e1,
0x10186c9db07528b2ff57df32fc91eba0e87942a4e2c05cd7d59c759f3eec700dfe8918e8cb69bd0aa2a607b2f420d0ac96d2,
0x21bede0db7074bbe544de2d2b16a20002f9c01b9e5d806921a0f3840353c03ff0ff7dc0c9f61e035cdc8e628c1a7e0ed420a4a1383a101f5a6d3c6c1de9be64df8265d523cc1e0e0ee6b9944427988f55228902696d2dc0a717e0,
0x80c366b1196fc1b6e0f177ca898802b80313f6e5ddc7f06601a734a45329be0891e66010,
0x406c9f191771465699940ef2a11,
0x4061b35d6da641c3fc3eb67f877a1cba9a41094f9d41537c4476a724422866ed795cd34c1,
0x5fd083e0f352e1b76a183d191ee35148504fc0,
0x4061b35e0f24b7e0db77ca89bc5ab8024017bc2f91ff5b9c51774b278a6fae31083e6971423f914cd643c66587053b3c50225426f07abb64bfd4a37092485f8779a6a28bb89b3f4fc64f061df59f8315270d9180,
0xb16f6d0fb888561024d77e830422394308f2e94828e75c1aa8d2ab5378d80,
0x4c203fae0d6ad0329054220,
0x46118a81fbaea4ada3d96512312b2d0,
0x4061b35d0d16f4582f8a2635318494b871b6fb9e29e3bb362a9e1e80118841c3fcc7c7e69d4a3f4fcd6ec515cfc850dc2bd49472aa8b45fa99bd9307bb91fe6f33fc0a8d60f969bb778d82505569466e0f8580aafdad0,
0x2030dbc70c6fb884a0c62e6408871ea2c1ab673a3e6ea4823dd184bce38b84fffdec823caa101,
0x43639d83ed8ed49412070e65ca1842a636513a5e9731add97d96a3290522214eb8359fc5560,
0x6d0fb59ddfa63b2c9910,
0x21b4dea3013c89acc5d4483e0fc6229b9ba7904451ca4c545b5256d14e2fcb70ed8d9586d9460fd58e23f384279688c1c655aa23ed0,
0x11ee8ed4f1926f383b795b07f237e47b1f98a260103ba7289d1ce0,
0x237cbfc55e58a2ab9df07a6e6fd540cb44c64a087473b0b45765ba517ab71d0,
0x80c367300b45f0c6751af06f2b968e84160ff49db0b9a617a66004b65fb07ea1e1284c987bb1ac3080227878d83a92225447cc47aef4f253e759c0fc7f81a98d1b7a1ef1,
0x10186cd65bf7cb079383d9c18c9505ef1af03c05d1378b4afd63ba00182f0f9e0a65c6d09ce30dc02ed3f3d2fbb6b18d4515fe0fa6fd12e101fdf635f080a1a8c3c1f9b1752074816605873c7fb87a871cad9cf467370,
0x135bcfd121eee160,
0x13598c03f4be308efd2a8510a1ec9180,
0x2030d9ac768d7db2240f1160b1da9960c44dbfae97c2dc77dec2532b43ea29c3c83cc74fc8500ea528168c2088f75772949f26ee4915944a128cd0,
0x7e7594991e0d7b0e252f850,
0x10186cd60b9f238424c11a8c420f6b04e0342241ecefec82fbbb7802a885684ca74792ac6a5b4b354d1391bec5ad76aac8c20caef6221e930155089fb5b5e533350,
0x20335fac165117906243dd48563c9406398fc20e8e60d752678ebfd68e61,
0x10d9ac6bb461bf78e37ccdfeb56491b949bd8210530683de51ec57491859c558e009aa0]

def stepBlock108 : List Nat := [
0x86d2f92670f20f34590f60,
0x1c21298f0,
0x10da3f63f8c3d6ad6c147b777f1a49fd15b432a011ec9aa77e55864c8adc59439c3071,
0x10186cd63b584154582f7b9138dbfafb79c12b34e564a391b174d94c771e04389cea4762fc21098f3403e173a0f07f4c48f2d4ca4be7a54d18429c216a122344453730f7170862da02be062059349a48fe360ba89f4ea0093bc6b2d558e6a9aa6a0e000,
0x5c804bcabc618230bdc2ad194891a606b5e4568f1158d1f855be0,
0x2030d9ac768168bc20ae10d77bbb62d493fcfc6f202a7e4b9231dc7859d5e44afa2ec7dd522a33134e72c4a15cc8ec438def7c999c9185f7f9e10e7a3093268eac5adc44af24220,
0x4d74fc80b6618fa661911,
0x2033586575652102c578c71ce4ce1e6fee0c01ac8dd7fada888e085e0f065233002a1b20,
0x80c366b1da45e10f6564b993ea395f237aa10e7025a59533e10d8ba6ca71e075c9c5f2ac91c55f97e1107d6565c5029f088b6740fc3e0480a9a05a4da062ba990ca2bd538245111a50,
0x4061b1da45e10f708920b25c1d6b07adcf0,
0x26ba8850239c2302645364140,
0x86cd7eb60f845115fed4f7159a57dff70,
0x80c366b34e8bc21ee11348657c8dc759a713e31a14c5d36533a29561a4e5e329825d7f28f1ebb20861ff6115704caa7910,
0x4061b358ed3cf62e9b29cc246458bc255a274ac48d3b14ce6442e0a3018cb28cf5874ce7dff70,
0x29a35382b387ce2fa0,
0x4063b4ebb1283853e38c8d122c99961f0fc8ad6031f6c6693fc4a63985cef7f39ce042e059516a342ae52c9bd90b08c32bc2b26629f9ff1ac4dc7dcf8c185b1aa1752,
0x1019d616b2473810b8164310abdc3e5039751,
0x2030d9ac76917843dc226e1164dbe895472be46e8b03ac23e13e0c55e7d9561175db1cb9b56effe2458bc32ea9792baaf933b0cf5c330c987f8465708e1c4de06a0fca0e159c95d11a380e8bbbd98e7e4c23481745a53000fa1aca448c5928310ab83e2070,
0x21b358ed3cf06a9162f0b128387f04cf1b4644c7187e45cb4fd30d983a6900ac991eaa0069268d4ee1822,
0x4d709cced24304fdc405f02142bd8d957d1947047b15950d1ec1,
0x135a9b265b64c424051bfcff7f24f91eba0d5d10a8348c1748a675a6a8d8afec98c557bd7bfdb6b300aa42bad841f3e7f04c3c2ee1,
0x4063b4624ffc510a3c328798578e73211,
0x80c366b1dac9f51c2bd5107712dfa4135c33a8b8bc1a6b2a37e9b691e00594ea4a0754cb6b44d4cb237d68878882e2e11e7d656539100d0ac57dd191b818308fa1f0c6c54d02da710304502bcba1e22,
0x20391fac8c7352ac1ec6ae7e57ed6976a06d00,
0x4079a01f0ea4989e1135079f615a36a07cb2deaf420d209dafe98485a7eecca34c7e0223b312e43f7326317fcfda57459c0,
0x23b500d85d390906d20f0aca4857f0912e8c624510a4c39963cc79001,
0x4061b3582f08da8b49dccfb05673418172caa0a6d9ca482991b9c57c07718b94ee78b724747a131611c4d3ce14974535647fcf08ea7a58481c2469590363aa454663eb15aa1aa2f26f949f3d46a01476f68828a64e9264724d1d4ad2618b151d9f00,
0x4074f48ed4c16a175dfb4174959c7fc5740,
0x80c366b1da459502991b9c6f7b6d8a5a9803eb0018b3f54ac9b4322bf0ba29da41ea22077b065db3c922c24a98fa8f5bf5e5072dc9ef1,
0x437849134ea646e2db7f25df3c24cc2727e57807005865e2bdf1175f90b80c2e1ef294c1065d72c0a3b44734c7a370,
0x80c366b1da5ea499f60ace68302f84913eea0a6d9cebb48ca60b87d423c24ebcf0f425cb602f0b12a98e33ef86da98531c3ca33125fc9e72c0e593934473643a370,
0x2030d9ac76b0942f3d178491fc4a104e0c54bc0af91ba6f4b47447dbd0a76c0ac9de8d83a6cb6300170d616b24f4e78f4a3462eb9cc30,
0x2030d9af094384a545e1246d6b2bb8dcee263588fbdce02be46e3ac15da712461514bbd8b94f428f39b2f32ac7457b2dc13af8a3de1,
0x2030d9ac76b094384a511f6d178491fc4ce08dceea395f05762e9b29c77d0a8f495626249ed841ac5fcc25483a1600503070ac4ee6bade6a21eb6a739af123a591eaa871701068c3d6970,
0x2030de1287094b84ad45e1247f128413e3173c87235de9b2985f1df67150,
0x4d6ccdd0f85ce54d02c0fe061a5857af711419f0f31ce03010f2270,
0x10186cd63b57bc4325c8606d8aa7d635f17aef62e9b1dc785cf31cab77305fc25ab66c5af137653f4e3cb60184fdeef5a661109d1b20,
0x10186cd63b584a1c258d472be2ee1d6aa20a2f09238b25cb2ad0ad8821e12e71788fb79c0639dc4fb718ba6ca6cf41b52ac66792a61ae93c26cbf9829dece1ad29a92fe39c0,
0x81c18f6a678e6fa0,
0x4061b35c455474912d384c1b5b0c6d18558746882e64423ecebc4dfaa1ee2d5f19e8dc3d04c0b81fc7004a8066aae9956304a78bc007428f2,
0x1973aa117a7f004989e24b60,
0x86cd6a5c9337908387f9307306f7921a00d0891770a6e3c5fa5680ca74579db3552ea5558c264a5f40c8e82f0961ecf9344e6b29c4beb9c13212,
0x80c366b1dac250e12c7097b843ded88ca809708bf3c11f8db3f9de7010d73a4fcd00f8efac5e91aef62e9b29e2ff5a0f396c1e89cea4718c83b099a35f098361e0bb95767abf23c261b58fe13490f2e8c235984c50,
0x43665e55ce1f19a04b94bc1fa0f0ee6965ee8dc678f2ed25dcd4087395b841c87be703ec1aab34b8105c7bda3cc8fda315d3789671ce38016e26a9560762592,
0x2030d9ac76b094384b1c25ee10f709a2a391aef4d8ee3c0a809739e2f7b6d9b43243f5e2fe28318a7898eb67c709ab76447dc79092d42faaeb8c7b3c5021ce10769c81debe4b69e96caa174976a7fc9aa574e0059c0,
0x1c44fce844e4d5e50cddb9a0,
0x2030d9ac76b094384b1c25ee10f709a384d950faa2c8f9210f712e5ef58aa5b74856a1bde273e5eb20fcfec81a76353fc37d8b5a9a4991a0d64541344e5dab09bb91eb29e7e0c98ce25268d0,
0x10186cd63b584a1c258e134709b28b25cbdeb154b0d7ffacf5083a1f2f07f471cf961386b6b9f9383f69607e5eeae8ab3c7a74a854a0]

def stepBlock109 : List Nat := [
0x4061b35ae749f4bcf5379083aee1f83b9e1ab5b69c9c24eab93cff2f3b5349323417464cba96a083302ab184c94bee7e5f94b60961ecf9344e5c4ab2beb9c12e82,
0x4066b10a6432c1b56da7c9e7f81fa4682b77d18aebaf649188f6c9c7495b6ca0b6b822,
0x4061b358ed61287096384bdc21ee134709b384e52a030c4592e12f07e7549280bdeb154f721be84c7eb3d4e1f18841d310b792a2d2b09d339df5cc62ce98b92fdb7c276fe79ddef5fa5144fc0,
0x4061b35a2c76b094384b1c25ee10f709a384d9c272e13c497097def58aa47b890bd67a841e7ca274c85655b250b20e4f6347e449128cdaca0,
0x101cf70caaee4842b82bdbbc4da71c19a70bc7e123210,
0x10d9acdc7b6c92321c203f0df421e98e89f20a3db35597f4e0bda9e384951e8b85617472ac5410ba1,
0x86f09fa2bf0ba783915f34c74db0c8e26a09562b0a272547bc49a0d3cd5591ed90,
0x4066bc2788b559d18c6804d73de6d958107d1a6edd1579e492555572c280b4e770b99c7241862ec15e70926756ceed2657f08535fba3ada525a1,
0x4061b3594d1fc8c84fc1c0aa78bf8870763bd9fea98115c85c16e3a39562a097b8be2,
0x80c366b1da89e2a001629f720b512e12f098979ae7bcb08df43c706fa9ada21faecfa6218ce30838c7e13e4c301fe1417c3d2f7006b8014139768ec0dc2f0d3e6ef3650c2848af074682c3469897168ae5f326d86471350566cab16694992e950,
0x80c366bb10f0ec8d4bc27c70e0055dd876982618f05e09c29c2de15c06065a44e5fc87a67aa7e123090,
0x80c366b1da1d6b3e63c27263a3345166513ac86d352836120e0405e77604c11ec058c62e4f6b702,
0x80c366b1da89ebdeceac286f3c15012f25c0985b7ae374395cf585fd6610cdf426fa9e3c20ee283ae66aa98c5389b399767384c288b9476739769541ed0c301fd9d1b64fc61455a301a31b2171580988880bcc9551208360,
0x21bcae7ac0bcaa1fde6e1ed1e7177d88c29b034e0df3f054a93e4a80,
0x4061b1da89e7d223e3add59209df42ed03f7beeb3c12152158f94689bf708f02856982607d614766b9efc27c9541,
0x587785958091908af0,
0x20335cd73de0dc25cb08e31e767c5e3e319430a4a9b39ca2e2fe69c4f2ece2b83dc57d4eab9319145c18973c011d010,
0x4061b358ed6146709cb7bd8be7825c09fad86087c508d58bc5398f0a435099a14bd73aee1f83b81fa6e34c131a597b99e30a5395cf58eb81784d8a73b38ae58765a31e11cbf84e1d516f25403049f2273f021e0,
0x2033589b0db26d6388d238cd33d9ca68c7cefce9a9b839be9e3a53829f982310,
0x4061b3588c9711642995e83cee27c50cd55e5c24214e75c9b826dd9c229a9823e14c7091875d5479724da56b616fa82b6ae841f2c68292b6a16093a5305f3caf89420c1897ce97e9bce29f9b7df5125b7e2,
0x4066bc1aff6188d3415122b005e12c25824ee0345db8afeceda816788a86d7eb281553664821a113593a63c2f4a585aaaa76587b2cdd8e8d288740,
0x4d7eb80aabc514ac0bdf049d2c60,
0x10aca88bfd6b7d27c3532dc7d53211,
0x4061b3592e08d9fcee271e49e5c0985b5072025cf853538c3de58425e6b83721b0bc2c73802ff8539c29ea6d23a14a5432ae219aa558c2a0ccad6cd9a0b0d25c5a2b96694992e950,
0x2030d94cf796156039404eb9ab5199186436abc44c2c7094bfd1a2217596973b65a9325d2bc493cd324122a15e558d040cd2e2dac20,
0x80c366b1da89ec29695076f9e09702623f191f21ced9fd4224fc5f8bde69eb3195961514a6b1c6f9925f3bd31234103236b0a9395ceb84d996bb397f08a6a6a1b8ccf557e8c78476faadccc62e664332446013ec587814ce0411e7760,
0x80c77152df8f2621ad5e96e1,
0x697ae7a0879441ae3c8d00,
0x80c366b1da89e2a0c2a682e12e2f50ace605c2f88cd3a991b9c4a74c01bde08feb2b2c2e8061ca69cb3c922c2a8e573df855523ee3d75d3dc572ef147a1f7960,
0x2030ddd70381a703c92e21c4f11f15ed9e2b64672c49ef88f28673ef1,
0x2030d9ac76b0ab313d09c27f88bd42b39a0c1709fa27eac8c2387f1545b5080c7940eec2aebcf2f063830a1bc72c4ac788f28970ce0,
0x10186cd63b529113cf3c56734182d242458e903d0771d4933d893f831c48b94709a41638692176b20,
0x2030d9ac76a521e7e8917848b29da4c898699cdf3a33c36cc4899c534a301feec70fb0,
0x10186e521d6a7dfc2a40247d22e59667ce3824b8184080a593797d32159c3441,
0x4e1ca6a1a08e0619660,
0x2031aae0402077640ea2420cac9fbf0ae312310c4700922152a600,
0x101e15d4a6cbc5594d4e03c02054875dae0102b10,
0x2030d9ac76a522279f7d9d0b8807fc65d1b725cd1291606c8d60f2abedf084e99ed6907d87fbbbef856d0fc06af84e4a9285ddebf2615e767807aae99d93dfdc4186a90381035e1,
0x2030d9ac76a522279e7c27ff81eecba36e13916136abedf04ce8a90ff767018565dee21432f95c339a4e38569683a94eb382d04fbc2be9cc2c74c271e385854eb4cc80c966a403824b8185878080d0137b1371f73e30616c0,
0x86e27bdf1862889334090,
0x135a9740e841b3c41bb3fab4120c70,
0x2703538248d54b32ca6ef04e9bc43e8027ea0,
0x4366ba0f33d54c487c1129220,
0x2030d9ae5222786d8d38eb56fc2c2c33058fd075146174c9827e3fc361faef15f930b1a04081f0b1220c01d7e9de30b23fbe866a0544e0619660,
0x10186cd63b529113d10909f0b03bb1d60e029ac72c750fce1656d0ab68c7faf3fa533422037d1d3be2375da4b33b31b27470b0414b5b8a45768e21f2b27a17134797780,
0x10186cd759c12b618289e91ead5b2a709f5155934f59ec32dd812637f33690205941aa0,
0x2030946222cc8ffe98f8fa6f0,
0x4061b358ed4a444f14f0b03db0e07bc284c2dab6b0b3351c11c400dc81611a03ca868031051df25982c007d3044206ee02e19f959041b0b43859d6174c9843f40ebbc50207e41aa5940]

def stepBlock110 : List Nat := [
0x50a8f6c38e650eb00af524d803968c3e042c0de39431dde28615ce0994280,
0x10d9ac75876a52227b0b026835dee58e0e02fc338c7abd5da3b31b27375365fd2a0a3f794992685273945491ca0de7614396a3,
0x10186cd63b529113d85811988fb6130b634ed9f7b8873bc850cbe5756217e19d7df54874038261c368585a588f2ca929fc70b5236d234d94d6db72fc12ee16b423df1b686ab34bfddf756d56527c1686676ab4f4cc0f00,
0x4061b35ca444f616c4161303c35f6c7585bd3341bf1b47886d782e1450,
0x10186e13ca444f616d70b0213159cc725269c1089f991a4bacf2208c4e9342d0,
0x21b35ca444f6720e34277c87be0355ecb42616c93e9f90146f68c28815ae98c2c2cd024a527a88603ccb6990d2cd72b4acc291c1,
0x4d63dd3de47aa95f5d785680,
0x4061b358ed4a444f6721b9c57c075963ba324812fa0a0bcb347925c22e63d1b98be245968985c12884ca99d2ba9273432bbc449237f62678a6cbd5684e2ebd8575e36b13b2b23d5360eb19158e248dac4b9fca0ac9318e97fda87a1700,
0x4061b35a4cfb0567341817c2508ed4a46722992f82ef058e4a4970a805b8db3078d3c6f72a0a78adeb6c44a85b85bdf59594034e434e42b45df4afba3617151b84b847e34caf63e93a2a5a510d012621930cd4207c4515588d317c73d918b3bc04d1995f2cd820,
0x86f0784712e13424627490a657e994d44fc4480eba4d996aba992abcd4aa61a7ee8e61,
0x10dca444f672617241fcae27e2994e68da623ae9a04b2d0e61,
0x10186cd79e03b52919c985c91d658e42995c5f9af0592e5acc794d61745238d3e2feaca4231cff18e5bc99c0c1fdd1b9e77fad78ec2c2d9038d58d2a80df3600,
0x10caaef3dc57b7715c70669c85e39ca880,
0x10d9aea20e72ff5a43c8dc145904c557ddfccad1af123d591d68b85617002ac4d52471,
0x10186cd63b529113d9c985c92a0cf0f5a270eb2c705cacd795918f334ca475af0baaccf98f02e2f9ae7bcad0c785d907f6749948f2da627346c4fe42f2b020b070a685b5783dc5572c2eece01457a3d54289ee13c0e0b345cae199aa558ac2901ac8eb667029c8d0,
0x10186cd63b529113d9c985c91b651c8d363b8f0119312f604c2da564b9b6c72d85cd34eb1c86a318bd5eb2a5585e1ade93e9f9011ec44a205698f9fd470b0ac311bc3c403d342d9ea65b09ef2947d4a95a1f0b6618a9e51f6da4ecb53967c28ba56137b4a191f857880,
0x80c366b4e86a988b00424c2b723af0941735dc397913c3c5be434b30c59dec0f500260a491233a58532f1,
0x4d63b529113d9c985c961c242ff9ae7bcb08272b16a5802f041a17a946ca5f7ac57f6791eaa653f51592e7c2ecb6d3139f89371b32815746d150a2648385e937a6f87e0856d3e95ede44ce80aeeca0,
0x21b358ed4a444f6722875ce31c5a8c7cfd36f018bebe7f9e0419771641593d4c45509914b4856685af68ef121d59228566fa0,
0x21b358ed4a444f67261797b7848c3c2f6caeba94397865793608fd9f0be385d12888064b7e1,
0x80c76a5230bea0bb9ee361a1f0,
0x21b1da94889ece4c2e48ca2a80eb2c73ae958bf7b431e1380fe98828a700b342d0,
0x83f4ca0bc62a8f62ecb5264aa9789279a64822be700a7901452a3dac20,
0x86cd63b52919c985c92a09861d658e88450b65a8492e4aefbf6f7bc275d7617e73aa83b7a64186a4bf8a145053b99617f72bcd73de70d4245d82e42d0e0bd54080abeec3008655771ee9ee2bdbb9c2407f6506b3241c1e6ceed7f69f7e035e2e22b870e9998adef6509b28ed4dad288740,
0x2030d9ac76a523390a802616c0b03cb63a92e4af0bf2dbe17fc16a0bb5eb25f5b539dc5029c3ea7f30c0a11c4b8346573843ae1360,
0x10d9ac23897b1f95ca20ebbc389b6afb3d870,
0x2030d8ed4a4672150618242616c4b9dbc2faf8cd394c97d6d20672d61834ebb0bfacb4e35342d6180,
0x10186cd6130b61da948ce4c2e4950618270c2385f99592e76d63bc795ca64bcdf53c713bd032b98a7bc4b98d1e4a3853dca2298bc3eaca581b98e0bea3fca918d91ead2676508567418835f0667e20,
0x26b91ea9c22883b76faac75163a9afc3d8790d26341968f8857650c267405135f8bd8b4a1,
0x80c1fa6508e0b0b53083a58ea9313f1288319c626f7de5a8bfa45fae6fc30cab431328d28b1a057d6151620b64922e81,
0x1019aca6b1c4bc9708b9efb743869df8588f251c2c30ed771ee9ee294708a8ad40c48a76efc3d0,
0x26b48a902da218e0ae8d27f32b741,
0x4066bcf27dc9c88faa87b386e62a829bd46b7666e0b0c47b0c4b1a00cd47cc421e11b853198bee2,
0x21b358a50eb5ba7afec9e3951618a6d717c8608957d1112f183e46816f1,
0x9ae9fc9712c00c38f49110,
0x101e523e2962c0ee13862d7760,
0x80cd613b7458eb1e3dd5dfab209325314a8f2c07492f31f3bce127fa97c318bb737ccfaf0c6a988881d1101120440,
0x4061b3584edd163897ac79598f2d49df8621076cae2feb31f14a520770971a776c31c83f28889f8f4b05d1d75b37ac273c641d31e341df8c251fd4646e87811e14c0,
0x26b2903ae71a1369c83841500,
0x86c1ffff09dba4ae27e3d2d840ea8520e06f8947619072b9ef3869ae5d82e4e0bd168beec3008ba1,
0x1358a81ef38615e5d93dc5c873a03fa6bc9f0fc1a7cd4abf8639b3bb1a583c9c48f00f44a4de999c80,
0x10186cd65325f863d09dba12e59f059855b1d413c2db798ff5b3c61917d007babb86575615c1c23df74b8854251b0c920ed95d588a41c6b75a72011083829a059b17e374285d17d01fd9f826b2c0a16930c79148b037dfe40ea6f5ca7e6df5140,
0x1b9ee361a1f0,
0x86c1da2c2b06a22495180dd0,
0x10d9afd77f195d99f38cc520cd555d188223ee4b6c45830cab6b917d4722e021ca43926d26f89ada8895c543c26248f350514fdeff0d0,
0x4366b97e03c0ecf6cdc4e18e0211e84289adaf476f84a5a99e74f69f92658a0ae6640,
0x4366b25c22ec36580f03b5665ee84f78651c1ac75805444ca064398c7bb7f6cc32c92b61105e294f4290123257ca38f865dc7f949161a0955c991078d7c6a48e8df0,
0x58683580f91befc1a7fa62c008707050e20]

def stepBlock111 : List Nat := [
0x4d786515ff836184edd30cc24b845cb51443ab017f0cb9ae7bc57ad86330bd20d73f116252c332faed720e5a41cba295d1cc5f160392134e447e09df0ada7c009be0b35a448a20dbdd80a035aa8a6df0,
0x2030d9aedd0760b84622e5a935deb9ef15f321f1dc7a8b0dc7ae1e7bf5f39015cc3e97b6b4e5607654212a56120055cc4486bca805c4e1d735b1d2f85dda31cd288740,
0x2030d9aedd09708b96a619341786695921b64d8ece401fe79441d7e38f75210652442400c7c33690a56014a6bd73cb10,
0x21b09dba619c4970b5023897b1f93424cae0ff10087d5178113f14ce83f0c8275c68450826caf5d75ac6c0,
0x86f278a71a11d066f0efe258d8bac14805a90a914a3247a722baf194935b37e1,
0x2030d9ac970a6130b6b745e808e25f26390b3188076cae864f0c57d7d8539fb4dc619e6160dc1a32f9c209b19b1d71dc5a13876aa0,
0x80cd6be186419c877108a8099c4e134b8b82b91711,
0x26b31febc34096a18c6ef0440a69bcadad803ae16865a0,
0x10186cd60ed95cb50c782d7c393bd699cd003fc8bed39dbbc3e9a912c9a539131d2bf868534ba8f72d844e12518542a79fd8ab453911f8fe19044319d74de0ae32d6c00b41791,
0x1358f74b02432bd65287082be506b01fd150681ece44b64494829a0290b9452f7b4a1,
0x49499ad28fe019a22a79d1b3fa54aa9f10d995b85580,
0xb664c8c6082554ad114999fcab10d990,
0x80c366b25c2992f09dba619d6d8ea6bc165a9733bc39a0fd6dbde99b0bcb6e905f01dce288f10e19f453bde7563b9961a264e6a70c7bc5c8bb2153378b42ece70d1a901853d479e98c15fc3488af3c8951ee1a5429ab6bb90e315625c1349966d2aa5b340,
0x1ff40a6066f1aec1,
0x3dc9e3ada5580668e129c65614b826475b1389c8de24a349e65ce0,
0x21b15f85cb53418ab16a2ab30d3abb39480c3508064b249ef5df1a2251eb0412cf16cc50c89c9f00,
0x4061b35faca65a95784b889d86a566b8a3f252688af30c030c754f64166f5cebfa6045a8aac9645d9cf7278d201562387ab712cf97380,
0x4d6749411c2c29cc1d5ac0340c354f9f030a7f25e578e70ad0064f51278ea2b025fd1ec1,
0x135ac712e12f8b2a84edd0f7bd79ae45cc7b874c0238c356f564f7c2e0ca0f503201893f8c11063b0d3ad092ca9a7ecbbdf680,
0x2030d9ac9730d324bca613b7405caf0cea45f8499693b99de0ace6b3a0acb6e90c33ed9f31f86b101e0765f68b09b833669fb48622e62d2ca17bc9f98ae8946500cb6d90445d10ca32405392913ef04e38533fc79f0,
0x86cd6beccbe9061e0e2c143aa22650335e6131eedfdb011174426844ac900741a099bd670207ec37d489528e3a542461,
0x4061b35cbfe58110f5d60168b1747222d9bb5c798950758095f9adaacd1,
0x10186cd603c8b07625c2d405afb1a0070ca350180e9c35cff20db0ec5ba20ebf1d20326d152d2108f86bdf6cf3e4adb9918cd7cad4e999566f23d44a3d9f1a1286f9093abe4b49ffa7294795f52eb7fd7c85548037e2,
0x80dc7a8b3e3cf7ebe195167dc3e15e6395015c00269c22484a35eae60,
0x21b35e704bdb53230fa0e0b6e8d69f3d6fd804b70020d022489acc541d31e17a52c2d55bcb2f85dda31cd288740,
0x86cd74fdc3e7008f22e2b586c90b69eab689862acda9ca045bad1ccd8e72cf846a2863801,
0x10186cd60bc33ae1ad42616d6e84b8933bc3ec39e1944b508bd0516536ce70d827be6b8977af86c51d8b030d7fe0d601511283528d917aaf308af76e37c4d16a0949744222d2ef965048038ea4586cdf5dae41cb53115a3307cf08e4b91277c2b00137c1122884051d328a44d676f86801ad4b35adbdd0,
0x1636c82a32d5ad78bee568fe60,
0x2033590fcd2c425cf23d58cc28afa081e2c36a885227a4c510cbea56b993c9a6976b372,
0x26b5cf86d93a479fcd1e11ff0d20c6c8b5143db8cac2beed96d5a0,
0x1358562bcf497bcf98c6b41d55ec2a8fd5922b19a556d2b9d0b61a340,
0x2ef90b61947aaada659e2b03db36ddeb340,
0x4366b25ef3fc239a1cc98aa23dc62074829c7e8d206812dd16989a0395ed2f657199be428f0aab0e9a51b0dc386e5a340665ceac2d960,
0x10186cd6130b6b749ae25debe1b44f788f7b963eaf498ad07414594af0f3c9204fc084378f35b3d78f299032d86dd0c020a44408ecf64bf0dd2471884ebdf3c57bd64b71ce7b2134604aac977c92731040c8e128855266ef3539789259f33cd1c3d5ce0,
0x86cd7293155e88e434651997db1dbadb667f9a14a31d053966f24f020b5d21e5a1359a12,
0x80c366b49dccef0565364689fa8603cf5054027482fb24843f51079a8b09b85223f6ab7cd0c75eab3a1a7d22e821fed70de2f3e4587ba039339d207714e3a03420,
0x101eb7cba7c52a390cdd48a18139c75f170c0e5253702006f8c5828d26f80eafa705a9a067616228b6476150b634d1,
0x10186cd6c59818579e63522c13d33e1be77710399887663602ae8858ebe2f874f21f90d01650b106a9378103821,
0x80cd66e39ddb39440e4398442623a7bb32e785b691198283ca8680c9aca2163e3c889e897c3a170fc8ac8b29c7c6a9378100bc1,
0x10c4d36c28916ed1f642b380,
0x2030d9af449e78cf391a0eaf8a50980403565d48b09b32f0dfa7ae14ce8a8b1c2f17a10bb3561c062b03011c9400ebe2e1818a4cd0d15ba040c6b1b7840e9bf0e0a13ed0620f96d5d7f24a652b622836c3f7b701,
0x39397f4fb10,
0x4061b35eee20732fe839d98659ed8d92123bd1cb9eb10d95fd6e0455f920b9651af8d50103691,
0x2ebd2d0f58265389d0,
0x9ac4b2869628e3b3264e51f0,
0x86d156aa203acac4559b7c568ba561152334c782e6bf87194c451420e1127f86c5003e7efda20,
0x10186cd786d1c376d7709dba32d0bbbf01e0cea2eb8f9e7f87114720240c0c40bb43af8b8605081b7b1fa6702038440eedcd0b0e3aebd87157ac90f38050,
0x4061b35e1b470dda5325eb1c130b6b7401e07632f95c339973bf0deaf8a5d5229019b8d1dc25ddb0e13870dc390b4608b56f1104ffbb0]

def stepBlock112 : List Nat := [
0x2030d9ac17e34334887980f09022f2e06efa1ab454b9a2a6e6baa4daed2a7bb358e1b05cb4870,
0x80cd7870d26205eaf68c31e0187b37ce85056f420918ef3c9a1fbd9f6dbe39050c74cefef8729498ad242290b410ea69798cda2f6efa1ab454a8845cd084a287a24582050,
0x4061b35ae74903ab6edc45214eabb410f3dd48eba20b4ceea69170798cd8042776a790f22e59860b480693594c8960b8de2b931c697fca0,
0x4061b3582c2616d6e986d1c392e1bb75780f10a0671ecdf3a36c3bcf229a20a5cf872d79f22c26c5e02e099d150c88e0067b0e6299c2bfee9103c8d1e3ebec0215c982b53c177669172d17bb46907520d26b20,
0x4061b3582f0e6a13b74c368db1d6e7a5d3d336166bc1b9b78f10db185ef3b6bc10,
0x9adeba8da4b6bc41ef8b310a46a62e12ca324940,
0xa4a7cfa32a207224ac22a0,
0x4061b35e1ce4a79c8137dfc5dd7b2ff10908ef057b71d204fcb20085aec99c162ce6a61ec5b2efc0781d83397da2c11ca431cd528b9873d0a494acda2f6ef12cc3a0acdd79eb18b91eb3812d8320,
0x2030d9af0e738745ce409f17d5ff887b37cea4c563ba0af8e415420e521ade84a8a428671efebf5b945a50,
0x2030d9af0e73874951aef1de7204f8bbcf36e415f8922ce5218d48d6f0ad339d886290b131d1700ce6cf8e6d41781a2ab953c6978a20,
0x225debac731af083f4ac296fb2cf651ed9aac0,
0x80d5ca9be97724df60,
0x4061b35e1ce70e93874d09dba7e23ef79e4dd967782b4192148b7fc09b2c80fb1d226762e45498edd187518ac07632e19cbec8e42e0e6a9c3aac17a2ea01433f4b6aa2088cd4f2940119b0,
0x5b12c796a7ff30cb7e488cf5cb91f91929afda311a62f8c51918b3bceb52a75c6c0,
0x9af9711e13d2c75cbc01395e618a1e8c73172461,
0x80cd6fa55e6173708c73a003028f2de0,
0x4d6521eb2d42cf87616d49ff876504446a0a652e5960,
0x80cd6933bc3992e11725f414bedc25876959c970daefef3fa44ff1348929ebe0014bb9d0547ba03821,
0x20335d3f0dad98898c602672f05e0,
0x1019aebb9217564ff07c2c4dc5cad304c3f005e21c06018e0,
0x2030d9af8be1db69792f2907c52c35179e0ee1290d1668b7e43776c3b8b86e7d68d4efe3173230911ec3ba98603fe5c3ae09c98e43c8cc7e08fcdf313523ee9f84260,
0x43602c430,
0x2030d9ac0781d8f5943dfc4a0659663c17b19bdb39782261df527733bca0ae908b090ca3c45c8bbeb4e40039d0504848b026beb46addf2948bd9b0,
0x2030d9af0ca2bfe12186130b6c39c80c32cb52b6d304c50eb017f063da3143eb0fadc660449fe4d20d410c661e066b9ef7ae2bc5ea7bad40ae34e4007936a5476a44d1858dd822c0935d1880b61df4568039f7869002a7abbfc97f6618b24799f050c0,
0x4d74fc2e85681fcf54f7941a9911,
0x10186cd7877d2d431fcf19e58bccebb39ccd001c65f531a3c669be1e27d6cf08d5e8051d84f92b830c07e631cb91e496e8c2083e8b941c649557c93e33be15c946eab518501939adfd34c5a237c7d3b2bf20698329058b924ce39376838816656a709267d3ee7e06322a1349b77ae9b3bb7475afe8be0b5f0,
0x13598674b479270891e13411df08d4b51fb100d7f5fad9bdeefb53cb0553846322e1d545c18973fb51fa10,
0x4d6089eb0a646a59652e0,
0x135cf71ee545a9c266fa9e0,
0x26b2d4f5e1e54979474034e761e64c330f2387610,
0x80cd613c39ccd7c3c2897386cea25c3de4704bd6391731f878d39e1e769f86d57f15a30c6849ea9ef28350,
0x4366b0985b61ce70f43878501e076cae7acac4521bad875d31ed1987790,
0x2030d9ac1da220ae549aa1efad9e2b00a5f99b0,
0x4066bc3d2a5d04c2db0da25a84b836c9b298edc788be7911a7c7620b1f877d31ed1893044a0aa04a1084a69cc3d49efebf3de2cfa2b8630,
0x10186cd69b1d96a12e25d61eb73c98805bbe3ddb117c3bee4ea8829331f41439808942109510bd11a8bca8d7e5a762970,
0x131c0e297c2d67712acaf060,
0x2030d9ad267d88b867e93430d7fe05d5b59320691341322f07f4689ca512a54f90150dfc3da80760647e7dec8d5889059515a5080,
0x2030d9af0ca24b987adc3d8d6c8ba2d86cbb09cdee86fe0758468930f5231319a19fa8b9c9f528d5907e1ee79e30efa01c41c101f315a03675a50854ac440,
0x2030d9af0f7a4b987adc3d892fcea22e8bfc2e121d63d420e800b377f8795a7e1b55fc56a992264a15be4e7e4b3128cd2ba50829263c0,
0x135a6d0f7344e4a52509b3e4490e255952b2d0,
0x2030d9af0f5b87b12d425cc3e0a2ff08162383ac23441dc6dbe17eb0a677e87e3bb2ba315d14cb707e28b89201560b483a95f9a2d0e6d87c59403189e24bff452a854220,
0x86db79c01cd87390,
0x4066bf5c895ae7da08eba632a159457eb3ce50710df0,
0x80cd74154fe7c8468933793a3c639448ab9a4df2cdcd79a27381d1c20c98e5677184ee0,
0x101a4c9d8b2b0fab1795524e5a3b29784a4ec0,
0x135b3fb6077b0c0a4959e55e2e155685c41c52f8570eb32712d90af00,
0x2030d9af0f924b85a823c3e691791aef4d8ef6d8e59239883e3cc82f6441b68b2205ae3d76cda19aa20b4564e3b38bc1264c7cf961ce473011046094044b0fa387d98f252e9d90948ed87dd24c01a434356fb4cc6aca5bf59caf8714e50df0,
0x80cd6235c3e82848a028a144eb01937cdbd31b3cc5e808575d66e0d38807b1f3ab8089dd31c50]

def stepBlock113 : List Nat := [
0x6cf2261e3891dad152a2110,
0x101ae70ac25cb648cc656307be64c8c333a482ed898141a573a2e42196d68996b2d38511cba9321364e53068c9910,
0x5346ad64940b3d27090,
0x4061b35ae7c3f0a87055be7f25e1ce51769dd49dccfb05741536cdb39490a083a44bf87e5832ee1fa5cbc17c3f6d1795f87f14c8a8690023486ab48a7411a77b9a9158d65b06875d10,
0x80c36f3187e1ae04e6f0eb2158e308b95fa9d346b22e50d26900,
0x10186cd787e179e4dfc208285c01787394e5ac8b17822c01133b17c4c88d6aad1dd19e920ec7f95338c73fbe1fe5d592ea61884e9ff0d916e1,
0x2030d9acfb0568dc7582bc507628db5f457530b6a64841e62099b9b83e56eb454eefa1a0,
0x80c366bc3f0aef62e9b298ef0e9a0bd5f9e4141865116e20af8ec408b2345f02628f45cecccea1639df87f52be46e8b023da713a15b092ad11cd76c9478e651d124f365e58c2387fdbd96b409571f25f1ed831c57a671297f7c400a4406b2b72d7d777e0726868842d15307d81c16e60,
0x2030de1f859cb2ea45a61231d9bbc3accb35533b4ec662fb3102208b76cafaaaa6442c75f27517c3a1b12bdf902b1652661928b10aba6f0,
0x4d6708158ff8da7e998f9a51a2c409f5f591c2d8d2c5e24a3,
0x4061b358cd5b84f27a3711f9c1f7dd48a1815dd1780418bc79e75c170bc837c52f31011a0abb7f0ff2673d70a6f40f01ce0b5cec406c406caf34c8b4b40a1a2b76de2e1920f813f24a8834ebe122824a3f796b1,
0x2030d9ac2793d1be20170fc2cbce079e4dc7ba458bc3101299e7383003e92f27f1bfb102301d73158771a63a43a014e3420,
0x10d9ad16d3e595f85e2d0ab2ab07f8b5a5e3339db6a380a8ad3bd31ad6a22b231659f33cd1c3d5ce0,
0x21b82ed8963cdbb231d251708614e5008ac2505bbce20665182b157db246662631aca8d874686c3594654fd5616c339d56d2a50b0b5966cf855d36090b81,
0x4061b35e2054478805c39ce1f85979c08bd5fbdcf3cf773158f77fc40265b3cf3232bc5041d21883cd32f4be29c188bbc7e943c40ee0615cbbb740870f6592c850335786651a16c2ab690,
0x10186f10438739c3f0ef822c862d032730,
0x1018562af8c1ecc63746b70adc8acd3d06075d10,
0x8ebd6873dcd5004568ac8300,
0x4061b35e7261d64a5dafbff11968bb62ec1bf4909277315ac83cf36e630679da0a33e299d04e9227ebff097ec572c5ce5e28abf5e0bd17c414b4f9657e20b48e8fd157ab292d5820ef3bc08c8ac2d1061b0075d10,
0x203582a20d4f270e312959b0,
0x10186cd78825c3f0b2f8bbef75f8759d5e4848b3dd93e6e67d82b39a0e0119195e2820e909fb6e197a5f4cff10dad1c418e4f46e3ad17834cdfdf7ec56a3fc9d4e6a179f053d80e1700ef6fce6c4a988353f4a1c5a4af0ac8ab2c3d392697df60,
0x80c021893371c812fc0,
0x2030d9af104b87e1c41cf177df8759d5ea391aef4d94c77705b6cda19cf20a020a43f877d2e68d48b94873bdde4461457146d3ae89d886287a97d33a37e1f4d103bdadf4c874ee8c4ae20f6cf234f4b3817495747fc0,
0x10186c862d032730,
0x4061ba8ea2f2310642fc18b13167fc79c57459c0,
0x10186cd7c5df7eaf45e2107108a5bc87937a104a4cfb056836d6099d2bc19dd593d0a39a479791e62cbc829c90763ec3783f47b0fe43905031cc5da71831d11ee4cb550987e4a510611465c424a8050d660aea53cb56d12d091880817eb5a0,
0x2b55098a00b31430,
0x4364ec8ba2f2bf10a30c991fd4a0689408d8a51ffc879ce3745ad438b40,
0x127c23629490deea83ff91e9cf300a515212cd9712b320,
0x4366b2df88515e8cb0aa78cbd4b238cb04326d128621646386f9246414ba4793a962fc798560b713f29a900,
0x2c5bd2482b0a5afa1,
0x4366b0fe804b0db34674c8dbd96c75a8e1fa294526744adcc8e6390621874e174a4321098587f242aa4065a5196e1648a2fcab69e4e85b0bff0,
0x10186cd69a45940bc412db224ce9967b2de4d03ed8855e3255e9b5885da2f8865a6f1fd7885f35bb13f579032e6111a86e4d2c65a99622fc0cdec8db4620b9c561d751c3d918b283e60,
0x10186ea3a8ba17a521ae4a0c365476d2a91889e5a6c87ee45fb109b69dd7fc19641aba4042ce1701,
0x80c366bd5f884dc420a2c17bdc5bf108a93b99f60ad0643ed80341596cdb3933a79e4905781dc79a4786b2f0c4240b1e21a546531d89410545560e85d4a3250963822284c7981bcb7acd87fbd0338832ec1a4519710dad64d3c1a4f9fdb7cd928e417e2d01968080,
0x20336a97168ad07238675bd8a4cfdc421831dd380,
0x4061b35a8e46c5ca63bd5f884dc438a2f1083b6c140250414c4057c8dc47b4e24b7c554ab3b61b531c621d4676d2d12095f83250dc0c810c6403fe1f85022642304145360,
0x4066b082672c420eec323d3aa61ff4c408811b4ea3ff95e170a05197130637a16026a4145f825e3e14ac430a36a1,
0x80c366b0c019a2cead2c509dc6fb063a68c8e822985febd2cef9319711843c061446ea3eb10acc298b59ac36a3,
0x80c366bd5f884dc438e21e5178841c9f51d1ba2c05711e7b65e21142aa2f0041db0daadaba1e1887d7500c093f6c89798fd3bc3f1fe6fe2b8114974ce2206e62b418d33cf4dc3cd2911fb50e2d257ac87585b16bbc9d107ea8c92096db2f1928d4ba720,
0x2030df192c76bb31fc47387b936973ad38bd38b20fe73a5f2742310c470f45f957cb3e56e2a4183b7e2,
0x3109c9d4b02a17e0668e12cbaa6b0a461b7b89a35e24a349e65ce0,
0x10d9ac0e8b798c0e56f60fd23724a10e4b77b2604aac8585ec88cb6222657e2235ffca0d62c9df136a51eb7492cf1ba2874bdcd280,
0x133acda30e224130b63df35c4bbd79052cf7238972c448c8a537d6ec4fd482a5e170662ac0,
0x86ed38badd6db34b946a720,
0x26b797081d5171fa90c74445cef2c5a0,
0x2030d9ac2616c6e350c093e93b99de0ad065bed913f8e23cf0fb65225e50565b1a0061fbcd622554881d97da2c0fda6e203a5bd0eadf388990eef3153a0c44ed4762145403d497a32b779196946342a72f7f4b9542b5c4f70,
0x80c366b3d86049f1c44fe3dc2788a15104ee33b4eed2224ead3324e16907632eb5582e58962707126af252c810eff28c538e112cf72222a3ea0182cd566a2e145195918458846e14c0]

def stepBlock114 : List Nat := [
0x10186cd719517970997a2e05137d5e8e2c04d4828bf04bc7c51588f720,
0x2030d9ade7937c420b2f57e2214398f6130b675ba86229776c8c104ce42213102b85c2efd3c26ad3ba06465c33988bc78145af3403c423cc55ff85c183622a6a3aa112c5d982c4cf87010,
0x3abf1082b69870d53b2eb70,
0x80cbb8de60b5506240330,
0x86cd6330996f8aab5e6890341d5a0a12db82d5c45a86e5da3b3566b68bfac17797d509ba28349a153c10,
0x4061b3580f10a1970ce21f1541329a3fed0588b915a0cce92407737b307432848dc4444e0c6d82cd0a20,
0x2030d9ac4788b1d5f8885c420bcfc45684c6d946bbd36531d8501310945dd2f6105310365a62ab8be22f58e1eb897b4eed6f15a0cce87707e9d4a3285250979802acdc1d22f2a047d5c61ac22d3e8963d987db434c711ddf26a98080,
0x2030d9ac162dd6c75b9e0de16f4cd2188f109cdef3b6bc10,
0x26b09c204a2f18e569e0,
0x4061b35eafc442e230710829741315e2df88c57dff882b41ebb19d0212bc15523cc5cd22c9f97ab8113134e2572472620a99a1fa84c1d8fb55a948706398ba287b88c927032f87870cf5c4bc2c47d56f58bebd97eb3bf45c96ef77de9449456fe9a609630fb49491a98e232952019cdc042b76ef0,
0x80c366bc420e2334b7d1342378b7c726e8b1dfb357d06c56a41c3fbbfd6e8d581910,
0x388d189eb740]

end Fleet107
namespace Fleet107
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive1 : Archive :=
  extendArchive parentDictionary archive0 19754 (stepBlock0 ++ stepBlock1) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive2 : Archive :=
  extendArchive parentDictionary archive1 19850 (stepBlock2 ++ stepBlock3) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive3 : Archive :=
  extendArchive parentDictionary archive2 19946 (stepBlock4 ++ stepBlock5) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive4 : Archive :=
  extendArchive parentDictionary archive3 20042 (stepBlock6 ++ stepBlock7) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive5 : Archive :=
  extendArchive parentDictionary archive4 20138 (stepBlock8 ++ stepBlock9) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive6 : Archive :=
  extendArchive parentDictionary archive5 20234 (stepBlock10 ++ stepBlock11) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive7 : Archive :=
  extendArchive parentDictionary archive6 20330 (stepBlock12 ++ stepBlock13) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive8 : Archive :=
  extendArchive parentDictionary archive7 20426 (stepBlock14 ++ stepBlock15) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive9 : Archive :=
  extendArchive parentDictionary archive8 20522 (stepBlock16 ++ stepBlock17) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive10 : Archive :=
  extendArchive parentDictionary archive9 20618 (stepBlock18 ++ stepBlock19) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive11 : Archive :=
  extendArchive parentDictionary archive10 20714 (stepBlock20 ++ stepBlock21) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive12 : Archive :=
  extendArchive parentDictionary archive11 20810 (stepBlock22 ++ stepBlock23) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive13 : Archive :=
  extendArchive parentDictionary archive12 20906 (stepBlock24 ++ stepBlock25) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive14 : Archive :=
  extendArchive parentDictionary archive13 21002 (stepBlock26 ++ stepBlock27) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive15 : Archive :=
  extendArchive parentDictionary archive14 21098 (stepBlock28 ++ stepBlock29) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive16 : Archive :=
  extendArchive parentDictionary archive15 21194 (stepBlock30 ++ stepBlock31) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive17 : Archive :=
  extendArchive parentDictionary archive16 21290 (stepBlock32 ++ stepBlock33) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive18 : Archive :=
  extendArchive parentDictionary archive17 21386 (stepBlock34 ++ stepBlock35) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive19 : Archive :=
  extendArchive parentDictionary archive18 21482 (stepBlock36 ++ stepBlock37) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive20 : Archive :=
  extendArchive parentDictionary archive19 21578 (stepBlock38 ++ stepBlock39) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive21 : Archive :=
  extendArchive parentDictionary archive20 21674 (stepBlock40 ++ stepBlock41) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive22 : Archive :=
  extendArchive parentDictionary archive21 21770 (stepBlock42 ++ stepBlock43) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive23 : Archive :=
  extendArchive parentDictionary archive22 21866 (stepBlock44 ++ stepBlock45) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive24 : Archive :=
  extendArchive parentDictionary archive23 21962 (stepBlock46 ++ stepBlock47) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive25 : Archive :=
  extendArchive parentDictionary archive24 22058 (stepBlock48 ++ stepBlock49) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive26 : Archive :=
  extendArchive parentDictionary archive25 22154 (stepBlock50 ++ stepBlock51) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive27 : Archive :=
  extendArchive parentDictionary archive26 22250 (stepBlock52 ++ stepBlock53) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive28 : Archive :=
  extendArchive parentDictionary archive27 22346 (stepBlock54 ++ stepBlock55) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive29 : Archive :=
  extendArchive parentDictionary archive28 22442 (stepBlock56 ++ stepBlock57) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive30 : Archive :=
  extendArchive parentDictionary archive29 22538 (stepBlock58 ++ stepBlock59) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive31 : Archive :=
  extendArchive parentDictionary archive30 22634 (stepBlock60 ++ stepBlock61) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive32 : Archive :=
  extendArchive parentDictionary archive31 22730 (stepBlock62 ++ stepBlock63) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive33 : Archive :=
  extendArchive parentDictionary archive32 22826 (stepBlock64 ++ stepBlock65) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive34 : Archive :=
  extendArchive parentDictionary archive33 22922 (stepBlock66 ++ stepBlock67) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive35 : Archive :=
  extendArchive parentDictionary archive34 23018 (stepBlock68 ++ stepBlock69) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive36 : Archive :=
  extendArchive parentDictionary archive35 23114 (stepBlock70 ++ stepBlock71) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive37 : Archive :=
  extendArchive parentDictionary archive36 23210 (stepBlock72 ++ stepBlock73) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive38 : Archive :=
  extendArchive parentDictionary archive37 23306 (stepBlock74 ++ stepBlock75) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive39 : Archive :=
  extendArchive parentDictionary archive38 23402 (stepBlock76 ++ stepBlock77) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive40 : Archive :=
  extendArchive parentDictionary archive39 23498 (stepBlock78 ++ stepBlock79) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive41 : Archive :=
  extendArchive parentDictionary archive40 23594 (stepBlock80 ++ stepBlock81) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive42 : Archive :=
  extendArchive parentDictionary archive41 23690 (stepBlock82 ++ stepBlock83) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive43 : Archive :=
  extendArchive parentDictionary archive42 23786 (stepBlock84 ++ stepBlock85) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive44 : Archive :=
  extendArchive parentDictionary archive43 23882 (stepBlock86 ++ stepBlock87) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive45 : Archive :=
  extendArchive parentDictionary archive44 23978 (stepBlock88 ++ stepBlock89) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive46 : Archive :=
  extendArchive parentDictionary archive45 24074 (stepBlock90 ++ stepBlock91) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive47 : Archive :=
  extendArchive parentDictionary archive46 24170 (stepBlock92 ++ stepBlock93) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive48 : Archive :=
  extendArchive parentDictionary archive47 24266 (stepBlock94 ++ stepBlock95) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive49 : Archive :=
  extendArchive parentDictionary archive48 24362 (stepBlock96 ++ stepBlock97) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive50 : Archive :=
  extendArchive parentDictionary archive49 24458 (stepBlock98 ++ stepBlock99) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive51 : Archive :=
  extendArchive parentDictionary archive50 24554 (stepBlock100 ++ stepBlock101) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive52 : Archive :=
  extendArchive parentDictionary archive51 24650 (stepBlock102 ++ stepBlock103) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive53 : Archive :=
  extendArchive parentDictionary archive52 24746 (stepBlock104 ++ stepBlock105) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive54 : Archive :=
  extendArchive parentDictionary archive53 24842 (stepBlock106 ++ stepBlock107) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive55 : Archive :=
  extendArchive parentDictionary archive54 24938 (stepBlock108 ++ stepBlock109) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive56 : Archive :=
  extendArchive parentDictionary archive55 25034 (stepBlock110 ++ stepBlock111) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive57 : Archive :=
  extendArchive parentDictionary archive56 25130 (stepBlock112 ++ stepBlock113) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private def archive58 : Archive :=
  extendArchive parentDictionary archive57 25142 (stepBlock114) (by
  apply Subtype.mk
  conv => rhs; reduce)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem finalRow : archive58.read 25141 = empty := by decide +kernel
theorem archive_refutes (v : Nat → Bool) (h : ∀ i, (indexClause i).Holds v) : False := by
  exact no_empty (finalRow ▸ archive58.sound v h 25141)
end Fleet107
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  apply OMA.E107FiniteBridge.target_of_normalized_unsat
  intro h u H hf
  exact Fleet107.archive_refutes _ (Fleet107.indexClause_holds H hf)
