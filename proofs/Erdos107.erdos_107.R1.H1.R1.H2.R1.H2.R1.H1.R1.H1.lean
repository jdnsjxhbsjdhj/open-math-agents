import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Finite coloring proof for the indicated Erdős 107 reduction hypothesis. -/
namespace W40Certificate
def CNF.Clause.eval {α : Type} (v : α → Bool) (c : List (α × Bool)) := c.any fun l => v l.1 == l.2
end W40Certificate

namespace W40Coloring

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

def Outcome (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

def End3 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x, a < x ∧ x < b ∧ h a x b = s

def End4 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x y, a < x ∧ x < y ∧ y < b ∧ h a x y = s ∧ h x y b = s

def End5 (h : Coloring) (a b : Point) (s : Bool) : Prop :=
  ∃ x y z, a < x ∧ x < y ∧ y < z ∧ z < b ∧
    h a x y = s ∧ h x y z = s ∧ h y z b = s

def Prefix3 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ a, a < b ∧ b < c ∧ h a b c = s

def Prefix4 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ x a, x < a ∧ a < b ∧ b < c ∧ h x a b = s ∧ h a b c = s

def Prefix5 (h : Coloring) (b c : Point) (s : Bool) : Prop :=
  ∃ x y a, x < y ∧ y < a ∧ a < b ∧ b < c ∧
    h x y a = s ∧ h y a b = s ∧ h a b c = s

theorem end3_intro {h : Coloring} {a b x : Point} {s : Bool}
    (ha : a < x) (hb : x < b) (hc : h a x b = s) : End3 h a b s :=
  ⟨x, ha, hb, hc⟩

theorem end4_intro {h : Coloring} {a b x y : Point} {s : Bool}
    (ha : a < x) (hx : x < y) (hb : y < b)
    (hc : h a x y = s) (hd : h x y b = s) : End4 h a b s :=
  ⟨x, y, ha, hx, hb, hc, hd⟩

theorem end5_intro {h : Coloring} {a b x y z : Point} {s : Bool}
    (ha : a < x) (hx : x < y) (hy : y < z) (hb : z < b)
    (hc : h a x y = s) (hd : h x y z = s) (he : h y z b = s) : End5 h a b s :=
  ⟨x, y, z, ha, hx, hy, hb, hc, hd, he⟩

theorem joined44_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b : Point}
    (hp : End4 h a b true) (hq : End4 h a b false) : False := by
  rcases hp with ⟨x, y, hax, hxy, hyb, haxy, hxyb⟩
  rcases hq with ⟨u, v, hau, huv, hvb, hauv, huvb⟩
  exact hn (Or.inr (Or.inr (Or.inl
    ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, haxy, hxyb, hauv, huvb⟩)))

theorem joined35_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b : Point}
    (hp : End3 h a b true) (hq : End5 h a b false) : False := by
  rcases hp with ⟨x, hax, hxb, haxb⟩
  rcases hq with ⟨u, v, w, hau, huv, hvw, hwb, hauv, huvw, hvwb⟩
  exact hn (Or.inr (Or.inr (Or.inr
    ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, haxb, hauv, huvw, hvwb⟩)))

theorem prefix3_intro {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hc : h a b c = s) : Prefix3 h b c s :=
  ⟨a, hab, hbc, hc⟩

theorem prefix4_extend {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hp : Prefix3 h a b s)
    (hc : h a b c = s) : Prefix4 h b c s := by
  rcases hp with ⟨x, hxa, _, hxab⟩
  exact ⟨x, a, hxa, hab, hbc, hxab, hc⟩

theorem prefix5_extend {h : Coloring} {a b c : Point} {s : Bool}
    (hab : a < b) (hbc : b < c) (hp : Prefix4 h a b s)
    (hc : h a b c = s) : Prefix5 h b c s := by
  rcases hp with ⟨x, y, hxy, hya, _, hxya, hyab⟩
  exact ⟨x, y, a, hxy, hya, hab, hbc, hxya, hyab, hc⟩

theorem true5_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hp : Prefix4 h a b true)
    (hc : h a b c = true) : False := by
  rcases hp with ⟨x, y, hxy, hya, _, hxya, hyab⟩
  exact hn (Or.inl ⟨x, y, a, b, c, hxy, hya, hab, hbc, hxya, hyab, hc⟩)

theorem false6_forbidden {h : Coloring} (hn : ¬ Outcome h) {a b c : Point}
    (hab : a < b) (hbc : b < c) (hp : Prefix5 h a b false)
    (hc : h a b c = false) : False := by
  rcases hp with ⟨x, y, z, hxy, hyz, hza, _, hxyz, hyza, hzab⟩
  exact hn (Or.inr (Or.inl
    ⟨x, y, z, a, b, c, hxy, hyz, hza, hab, hbc, hxyz, hyza, hzab, hc⟩))

theorem packet_no_alternation (x y z w : Bool)
    (hp : (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)) :
    (x = z → x = y) ∧ (x = w → x = y) ∧
    (x = w → x = z) ∧ (y = w → y = z) := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

end W40Coloring



namespace W40Atoms

abbrev Point := Fin 16
abbrev Atom := (Point × Point × Point) ⊕ (Fin 12 × Point × Point)

end W40Atoms

/- Combine this source with ColoringSemantics.lean and AtomEncoding.lean.
The standalone smoke artifact contains one Mathlib import and all three bodies. -/

namespace W40Rules

open W40Coloring W40Atoms

abbrev Unit := (W40Coloring.Point × W40Coloring.Point × W40Coloring.Point) × Bool
abbrev AtomClause := List (Atom × Bool)

def color (a b c : W40Coloring.Point) : Atom := .inl (a, b, c)
def auxiliary (tag : Fin 12) (a b : W40Coloring.Point) : Atom := .inr (tag, a, b)

def auxiliaryMeaning (h : Coloring) (tag : Fin 12) (a b : W40Coloring.Point) : Prop :=
  match tag.val with
  | 0 => End3 h a b false
  | 1 => End3 h a b true
  | 2 => End4 h a b false
  | 3 => End4 h a b true
  | 4 => End5 h a b false
  | 5 => End5 h a b true
  | 6 => Prefix3 h a b false
  | 7 => Prefix3 h a b true
  | 8 => Prefix4 h a b false
  | 9 => Prefix4 h a b true
  | 10 => Prefix5 h a b false
  | _ => Prefix5 h a b true

noncomputable def atomValue (h : Coloring) : Atom → Bool
  | .inl (a, b, c) => h a b c
  | .inr (tag, a, b) => by
      classical
      exact decide (auxiliaryMeaning h tag a b)

def UnitHolds (h : Coloring) (u : Unit) : Prop :=
  h u.1.1 u.1.2.1 u.1.2.2 = u.2

def UnitsHold (h : Coloring) (units : List Unit) : Prop :=
  ∀ u ∈ units, UnitHolds h u

def fixedUnits : List Unit :=
  [((6, 7, 8), false), ((7, 8, 9), false),
   ((5, 6, 7), true), ((8, 9, 10), true)]

theorem fixedUnits_hold {h : Coloring}
    (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true) (hr : h 8 9 10 = true) :
    UnitsHold h fixedUnits := by
  intro u hu
  simp only [fixedUnits, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact h67
  · exact h78
  · exact hl
  · exact hr

theorem unitsHold_append {h : Coloring} {first second : List Unit}
    (hf : UnitsHold h first) (hs : UnitsHold h second) :
    UnitsHold h (first ++ second) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hf u hu
  · exact hs u hu

inductive Rule where
  | packet (a b c d : W40Coloring.Point) (slot : Fin 4) (bit : Bool)
  | noTrue5 (a b c d e : W40Coloring.Point)
  | noFalse6 (a b c d e f : W40Coloring.Point)
  | end3True (a x b : W40Coloring.Point)
  | end4True (a x y b : W40Coloring.Point)
  | end4False (a x y b : W40Coloring.Point)
  | end5False (a u v w b : W40Coloring.Point)
  | joined44 (a b : W40Coloring.Point)
  | joined35 (a b : W40Coloring.Point)
  | unit (a b c : W40Coloring.Point) (bit : Bool)
  deriving DecidableEq

/- Slots enumerate the increasing triples 012, 013, 023, 123 of a packet. -/
def packetTriple (a b c d : W40Coloring.Point) (slot : Fin 4) : Atom × Atom × Atom :=
  match slot.val with
  | 0 => (color a b c, color a b d, color a c d)
  | 1 => (color a b c, color a b d, color b c d)
  | 2 => (color a b c, color a c d, color b c d)
  | _ => (color a b d, color a c d, color b c d)

def Rule.clause : Rule → AtomClause
  | .packet a b c d slot bit =>
      let t := packetTriple a b c d slot
      [(t.1, !bit), (t.2.1, bit), (t.2.2, !bit)]
  | .noTrue5 a b c d e =>
      [(color a b c, false), (color b c d, false), (color c d e, false)]
  | .noFalse6 a b c d e f =>
      [(color a b c, true), (color b c d, true),
       (color c d e, true), (color d e f, true)]
  | .end3True a x b =>
      [(color a x b, false), (auxiliary 1 a b, true)]
  | .end4True a x y b =>
      [(color a x y, false), (color x y b, false), (auxiliary 3 a b, true)]
  | .end4False a x y b =>
      [(color a x y, true), (color x y b, true), (auxiliary 2 a b, true)]
  | .end5False a u v w b =>
      [(color a u v, true), (color u v w, true),
       (color v w b, true), (auxiliary 4 a b, true)]
  | .joined44 a b => [(auxiliary 3 a b, false), (auxiliary 2 a b, false)]
  | .joined35 a b => [(auxiliary 1 a b, false), (auxiliary 4 a b, false)]
  | .unit a b c bit => [(color a b c, bit)]

def Rule.Valid (units : List Unit) : Rule → Prop
  | .packet a b c d _ _ => a < b ∧ b < c ∧ c < d
  | .noTrue5 a b c d e => a < b ∧ b < c ∧ c < d ∧ d < e
  | .noFalse6 a b c d e f => a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f
  | .end3True a x b => a < x ∧ x < b
  | .end4True a x y b => a < x ∧ x < y ∧ y < b
  | .end4False a x y b => a < x ∧ x < y ∧ y < b
  | .end5False a u v w b => a < u ∧ u < v ∧ v < w ∧ w < b
  | .joined44 a b => a < b
  | .joined35 a b => a < b
  | .unit a b c bit => ((a, b, c), bit) ∈ units

instance instDecidableValid (units : List Unit) (r : Rule) : Decidable (Rule.Valid units r) := by
  cases r <;> dsimp [Rule.Valid] <;> infer_instance

theorem clause_of_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hm : (a, bit) ∈ clause) (hv : values a = bit) :
    W40Certificate.CNF.Clause.eval values clause = true := by
  apply List.any_eq_true.mpr
  exact ⟨(a, bit), hm, by simpa using hv⟩

theorem forced_literal {values : Atom → Bool} {clause : AtomClause}
    {a : Atom} {bit : Bool} (hn : W40Certificate.CNF.Clause.eval values clause ≠ true)
    (hm : (a, bit) ∈ clause) : values a = !bit := by
  have hne : values a ≠ bit := fun he => hn (clause_of_literal hm he)
  cases bit <;> cases he : values a <;> simp_all

theorem orientation_forced {h : Coloring} {clause : AtomClause}
    {a b c : W40Coloring.Point} {bit : Bool}
    (hn : W40Certificate.CNF.Clause.eval (atomValue h) clause ≠ true)
    (hm : (color a b c, bit) ∈ clause) : h a b c = !bit := by
  simpa [atomValue, color] using forced_literal hn hm

theorem noABA_clause_sound (values : Atom → Bool) (x y z : Atom) (bit : Bool)
    (hp : values x = values z → values x = values y) :
    W40Certificate.CNF.Clause.eval values [(x, !bit), (y, bit), (z, !bit)] = true := by
  cases hx : values x <;> cases hy : values y <;> cases hz : values z <;>
    cases bit <;> simp_all [W40Certificate.CNF.Clause.eval]

theorem packet_selected_noABA {h : Coloring} (hp : Packet h)
    {a b c d : W40Coloring.Point} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (slot : Fin 4) :
    let t := packetTriple a b c d slot
    atomValue h t.1 = atomValue h t.2.2 → atomValue h t.1 = atomValue h t.2.1 := by
  have hn := packet_no_alternation (h a b c) (h a b d) (h a c d) (h b c d)
    (hp a b c d hab hbc hcd)
  have allSlots : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hs := allSlots slot
  rcases hs with rfl | rfl | rfl | rfl
  · simpa [packetTriple, atomValue, color] using hn.1
  · simpa [packetTriple, atomValue, color] using hn.2.1
  · simpa [packetTriple, atomValue, color] using hn.2.2.1
  · simpa [packetTriple, atomValue, color] using hn.2.2.2

theorem clause_sound {h : Coloring} {units : List Unit} {r : Rule}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    (hv : Rule.Valid units r) :
    W40Certificate.CNF.Clause.eval (atomValue h) r.clause = true := by
  classical
  cases r with
  | packet a b c d slot bit =>
      rcases hv with ⟨hab, hbc, hcd⟩
      exact noABA_clause_sound (atomValue h) _ _ _ bit
        (packet_selected_noABA hp hab hbc hcd slot)
  | noTrue5 a b c d e =>
      rcases hv with ⟨hab, hbc, hcd, hde⟩
      apply Classical.byContradiction
      intro hbad
      have habc : h a b c = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hbcd : h b c d = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hcde : h c d e = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      exact hn (Or.inl ⟨a, b, c, d, e, hab, hbc, hcd, hde, habc, hbcd, hcde⟩)
  | noFalse6 a b c d e f =>
      rcases hv with ⟨hab, hbc, hcd, hde, hef⟩
      apply Classical.byContradiction
      intro hbad
      have habc : h a b c = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hbcd : h b c d = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hcde : h c d e = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hdef : h d e f = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      exact hn (Or.inr (Or.inl
        ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, habc, hbcd, hcde, hdef⟩))
  | end3True a x b =>
      rcases hv with ⟨hax, hxb⟩
      apply Classical.byContradiction
      intro hbad
      have haxb : h a x b = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hend : End3 h a b true := end3_intro hax hxb haxb
      apply hbad
      apply clause_of_literal (a := auxiliary 1 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end4True a x y b =>
      rcases hv with ⟨hax, hxy, hyb⟩
      apply Classical.byContradiction
      intro hbad
      have haxy : h a x y = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hxyb : h x y b = true := orientation_forced (bit := false) hbad
        (by simp [Rule.clause])
      have hend : End4 h a b true := end4_intro hax hxy hyb haxy hxyb
      apply hbad
      apply clause_of_literal (a := auxiliary 3 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end4False a x y b =>
      rcases hv with ⟨hax, hxy, hyb⟩
      apply Classical.byContradiction
      intro hbad
      have haxy : h a x y = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hxyb : h x y b = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hend : End4 h a b false := end4_intro hax hxy hyb haxy hxyb
      apply hbad
      apply clause_of_literal (a := auxiliary 2 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | end5False a u v w b =>
      rcases hv with ⟨hau, huv, hvw, hwb⟩
      apply Classical.byContradiction
      intro hbad
      have hauv : h a u v = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have huvw : h u v w = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hvwb : h v w b = false := orientation_forced (bit := true) hbad
        (by simp [Rule.clause])
      have hend : End5 h a b false := end5_intro hau huv hvw hwb hauv huvw hvwb
      apply hbad
      apply clause_of_literal (a := auxiliary 4 a b) (bit := true)
      · simp [Rule.clause]
      · exact decide_eq_true hend
  | joined44 a b =>
      apply Classical.byContradiction
      intro hbad
      have hleft : atomValue h (auxiliary 3 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hright : atomValue h (auxiliary 2 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hl : End4 h a b true := by
        exact of_decide_eq_true hleft
      have hr : End4 h a b false := by
        exact of_decide_eq_true hright
      exact joined44_forbidden hn hl hr
  | joined35 a b =>
      apply Classical.byContradiction
      intro hbad
      have hleft : atomValue h (auxiliary 1 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hright : atomValue h (auxiliary 4 a b) = true :=
        forced_literal (bit := false) hbad (by simp [Rule.clause])
      have hl : End3 h a b true := by
        exact of_decide_eq_true hleft
      have hr : End5 h a b false := by
        exact of_decide_eq_true hright
      exact joined35_forbidden hn hl hr
  | unit a b c bit =>
      apply clause_of_literal (a := color a b c) (bit := bit)
      · simp [Rule.clause]
      · simpa [atomValue, color, UnitHolds] using hu ((a, b, c), bit) hv

end W40Rules

/- Reversing the sixteen indices preserves the packet condition and each of the four outcomes. -/
namespace W40Reflection
open W40Coloring

def flip (i : Point) : Point := ⟨15 - i.val, by omega⟩

theorem flip_order {a b : Point} (h : a < b) : flip b < flip a := by
  change 15 - b.val < 15 - a.val
  have h' : a.val < b.val := h
  omega

theorem flip_twice (a : Point) : flip (flip a) = a := by
  apply Fin.ext
  change 15 - (15 - a.val) = a.val
  omega

def mirror (h : Coloring) : Coloring := fun a b c => h (flip c) (flip b) (flip a)

theorem mirror_twice (h : Coloring) : mirror (mirror h) = h := by
  funext a b c
  simp only [mirror, flip_twice]

theorem mirror_packet {h : Coloring} (p : Packet h) : Packet (mirror h) := by
  intro a b c d ab bc cd
  rcases p (flip d) (flip c) (flip b) (flip a) (flip_order cd) (flip_order bc) (flip_order ab)
    with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact Or.inr (Or.inr ⟨y.symm, x.symm⟩)
  · exact Or.inr (Or.inl ⟨y.symm, x.symm⟩)
  · exact Or.inl ⟨y.symm, x.symm⟩

theorem outcome_of_mirror {h : Coloring} (o : Outcome (mirror h)) : Outcome h := by
  rcases o with t | t | t | t
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,x,y,z⟩ := t
    exact Or.inl ⟨flip e, flip d, flip c, flip b, flip a,
      flip_order de, flip_order cd, flip_order bc, flip_order ab, z,y,x⟩
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,x,y,z,w⟩ := t
    exact Or.inr (Or.inl ⟨flip f, flip e, flip d, flip c, flip b, flip a,
      flip_order ef, flip_order de, flip_order cd, flip_order bc, flip_order ab, w,z,y,x⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,p,q,r,s⟩ := t
    exact Or.inr (Or.inr (Or.inl ⟨flip b, flip a, flip y, flip x, flip v, flip u,
      flip_order yb, flip_order xy, flip_order ax, flip_order vb, flip_order uv, flip_order au,
      q,p,s,r⟩))
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,p,q,r,s⟩ := t
    exact Or.inr (Or.inr (Or.inr ⟨flip b, flip a, flip x, flip w, flip v, flip u,
      flip_order xb, flip_order ax, flip_order wb, flip_order vw, flip_order uv, flip_order au,
      p,s,r,q⟩))

end W40Reflection


/- A compact Boolean condition certifies that every coloring or its reversal meets a retained leaf. -/
namespace W40Reflection
open W40Coloring

abbrev Triple := Point × Point × Point
abbrev Label := Triple × Bool
abbrev Cube := List Label

def value (h : Coloring) (x : Triple) : Bool := h x.1 x.2.1 x.2.2
def turn (t : Triple) : Triple := (flip t.2.2, flip t.2.1, flip t.1)

def Holds (h : Coloring) (p : Cube) : Prop := ∀ e ∈ p, value h e.1 = e.2

def incompatible (p q : Cube) : Bool :=
  q.any fun e => p.contains (turn e.1, !e.2)

theorem exclude {h : Coloring} {p q : Cube} (hp : Holds h p) (hq : Holds (mirror h) q)
    (disjoint : incompatible p q = true) : False := by
  obtain ⟨⟨t,b⟩, he, hmem⟩ := List.any_eq_true.mp disjoint
  have h1 := hp _ (List.contains_iff_mem.mp hmem)
  have h2 := hq _ he
  change value h (turn t) = !b at h1
  change value h (turn t) = b at h2
  rw [h2] at h1
  cases b <;> contradiction

inductive Plan where
  | leaf (use : Bool)
  | split (pivot : Triple) (pos neg : Plan)

def dropped : Plan → Cube → List Cube
  | .leaf true, _ => []
  | .leaf false, p => [p]
  | .split t a b, p => dropped a ((t,true)::p) ++ dropped b ((t,false)::p)

def Needed (goal : Coloring → Prop) : Plan → Cube → Prop
  | .leaf true, p => ∀ h, Holds h p → goal h
  | .leaf false, _ => True
  | .split t a b, p => Needed goal a ((t,true)::p) ∧ Needed goal b ((t,false)::p)

theorem classify (h : Coloring) (goal : Coloring → Prop) (t : Plan) (p : Cube)
    (proofs : Needed goal t p) (hp : Holds h p) :
    goal h ∨ ∃ q ∈ dropped t p, Holds h q := by
  induction t generalizing p with
  | leaf use =>
    cases use with
    | false => exact Or.inr ⟨p,List.mem_singleton_self _,hp⟩
    | true => exact Or.inl (proofs h hp)
  | split v yes no ihy ihn =>
    have extend (b : Bool) (eq : value h v = b) : Holds h ((v,b)::p) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact eq
      · exact hp e he
    cases hv : value h v with
    | false =>
      rcases ihn _ proofs.2 (extend false hv) with r | ⟨q,hq,tq⟩
      · exact Or.inl r
      · exact Or.inr ⟨q,List.mem_append_right _ hq,tq⟩
    | true =>
      rcases ihy _ proofs.1 (extend true hv) with r | ⟨q,hq,tq⟩
      · exact Or.inl r
      · exact Or.inr ⟨q,List.mem_append_left _ hq,tq⟩

def Target (h : Coloring) : Prop := Packet h → h 6 7 8 = false → h 7 8 9 = false →
    h 5 6 7 = true → h 8 9 10 = true → Outcome h

theorem target_mirror (h : Coloring) (k : Target (mirror h)) : Target h := by
  intro hp h67 h78 hl hr
  exact outcome_of_mirror (k (mirror_packet hp) h78 h67 hr hl)

end W40Reflection

namespace W40Ordinal

/-- All calls have n ≤ 15 and k ≤ 5. -/
def chooseSmall (n : Nat) : Nat → Nat
  | 0 => 1
  | 1 => n
  | 2 => n * (n-1) / 2
  | 3 => n * (n-1) * (n-2) / 6
  | 4 => n * (n-1) * (n-2) * (n-3) / 24
  | 5 => n * (n-1) * (n-2) * (n-3) * (n-4) / 120
  | _ => 0

/-- Unrank a lexicographically ordered k-subset of a consecutive interval.
The first point occupies the least significant nibble. Each recursive call
discards the first point of the interval, so there are at most 16 calls. -/
def combination : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _+1, _, 0, _ => 0
  | n+1, p, k+1, i =>
    let withPoint := chooseSmall n k
    if i < withPoint then
      p + (combination n (p+1) k i <<< 4)
    else combination n (p+1) (k+1) (i-withPoint)

/-- For g interior points, a pair contributes 2+2*C(g,2)+g+C(g,3) rows.
The two tables hold cumulative counts by gap, then by left endpoint. -/
def byGap : Nat :=
  0x96a0738056f040102e10203015c00e2008c0052002d0017000b000500020000
def byLeft : Nat :=
  0x2268226622612256223f221221c0213420521ef61cf31a12161110a2096a0000

def boundary (table i : Nat) : Nat := (table >>> (16*i)) % 65536

def segment (table r : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i =>
    if r < boundary table (i+1) then i else segment table r f (i+1)

def pairRule (r : Nat) : Nat :=
  let a := segment byLeft r 14 0
  let withinLeft := r - boundary byLeft a
  let gap := segment byGap withinLeft 14 0
  let j := withinLeft - boundary byGap gap
  let b := a + gap + 1
  let pack (tag k interior : Nat) :=
    tag + (a <<< 4) + (interior <<< 8) + (b <<< (4*(k+2)))
  if j < 2 then pack (7+j) 0 0 else
    let t := j-2
    let twoCount := 2 * chooseSmall gap 2
    if t < twoCount then
      pack (4+t%2) 2 (combination gap (a+1) 2 (t/2))
    else if t-twoCount < gap then
      pack 3 1 (a+1+(t-twoCount))
    else pack 6 3 (combination gap (a+1) 3 (t-twoCount-gap))

def unit (a b c : Nat) (positive : Bool) : Nat :=
  9 + (a <<< 4) + (b <<< 8) + (c <<< 12) + (positive.toNat <<< 28)

/-- Row index is zero based. The two booleans are the canonical case split. -/
def ruleAt (first second : Bool) (i : Nat) : Nat :=
  if i < 14560 then
    (combination 16 0 4 (i/8) <<< 4) + (((i%8)/2 + 4*(i%2)) <<< 28)
  else if i < 18928 then 1 + (combination 16 0 5 (i-14560) <<< 4)
  else if i < 26936 then 2 + (combination 16 0 6 (i-18928) <<< 4)
  else if i < 35744 then pairRule (i-26936)
  else match i-35744 with
    | 0 => unit 6 7 8 false
    | 1 => unit 7 8 9 false
    | 2 => unit 5 6 7 true
    | 3 => unit 8 9 10 true
    | 4 => unit 12 13 14 first
    | 5 => if first then unit 10 11 12 second else unit 6 9 11 second
    | _ => 0

end W40Ordinal

namespace W40PairCheck
open W40Reflection W40Coloring W40Rules W40Atoms

def nibble (record i : Nat) := (record >>> (4*i)) % 16
def pt (record i : Nat) : W40Coloring.Point :=
  ⟨(record >>> (4*i)) % 16, Nat.mod_lt _ (by decide)⟩

/-- Nibble 0 selects the rule constructor; nibbles 1–6 are its ordered point
arguments. Nibble 7 encodes the packet slot (low two bits), packet polarity
(bit 2), or the unit polarity (bit 0). -/
def fromRecord (record : Nat) : Option Rule :=
  let a := pt record 1
  let b := pt record 2
  let c := pt record 3
  let d := pt record 4
  let e := pt record 5
  let f := pt record 6
  let flag := nibble record 7
  match nibble record 0 with
  | 0 => some (.packet a b c d ⟨flag % 4, Nat.mod_lt _ (by decide)⟩ (flag.testBit 2))
  | 1 => some (.noTrue5 a b c d e)
  | 2 => some (.noFalse6 a b c d e f)
  | 3 => some (.end3True a b c)
  | 4 => some (.end4True a b c d)
  | 5 => some (.end4False a b c d)
  | 6 => some (.end5False a b c d e)
  | 7 => some (.joined44 a b)
  | 8 => some (.joined35 a b)
  | 9 => some (.unit a b c (flag.testBit 0))
  | _ => none

abbrev Lit := Atom × Bool

def row (i : Nat) : Option (List Lit) := do
  let r ← fromRecord (W40Ordinal.ruleAt true true i)
  if r.Valid fixedUnits then some r.clause else none

def remaining (known c : List Lit) :=
  c.filter (fun p => !(known.any fun k => decide (k = (p.1,!p.2))))

def replay (known : List Lit) : List Nat → Bool
  | [] => false
  | i::is =>
    match row i with
    | none => false
    | some c =>
      match remaining known c with
      | [] => true
      | [p] => replay (p::known) is
      | _ => false

def statement (p : Label) : Lit := (.inl p.1, p.2)
def turned (p : Label) : Lit := (.inl (turn p.1), p.2)

def checked (p q : Cube) (steps : List Nat) : Bool :=
  replay (p.map statement ++ q.map turned) steps

private def Consistent (v : Atom → Bool) (known : List Lit) : Prop :=
  ∀ l ∈ known, v l.1 = l.2

private theorem survivor {v : Atom → Bool} {a c : List Lit} (ha : Consistent v a)
    (hc : ∃ l ∈ c, v l.1 = l.2) : ∃ l ∈ remaining a c, v l.1 = l.2 := by
  obtain ⟨⟨x,b⟩, hg, hv⟩ := hc
  refine ⟨(x,b),List.mem_filter.mpr ⟨hg, ?_⟩,hv⟩
  simp only [Bool.not_eq_true', Bool.eq_false_iff]
  intro he
  obtain ⟨k,hk,hval⟩ := List.any_eq_true.mp he
  have kr : k = (x,!b) := of_decide_eq_true hval
  subst k
  have hx := ha _ hk
  change v x = !b at hx
  rw [hv] at hx
  cases b <;> contradiction

private theorem replay_sound {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) (steps : List Nat) (known : List Lit)
    (hs : Consistent (atomValue h) known) (ok : replay known steps = true) : False := by
  induction steps generalizing known with
  | nil => simp [replay] at ok
  | cons i is ih =>
    cases he : row i with
    | none => simp [replay,he] at ok
    | some c =>
      have modeled : ∃ l ∈ c, atomValue h l.1 = l.2 := by
        unfold row at he
        cases hr : fromRecord (W40Ordinal.ruleAt true true i) with
        | none => simp [hr] at he
        | some r =>
          by_cases hv : r.Valid fixedUnits
          · simp [hr,hv] at he
            subst c
            obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (W40Rules.clause_sound hp hn hu hv)
            exact ⟨l,hl,eq_of_beq hv⟩
          · simp [hr,hv] at he
      obtain ⟨l,hm,hv⟩ := survivor hs modeled
      cases hc : remaining known c with
      | nil => rw [hc] at hm; cases hm
      | cons p ps =>
        cases ps with
        | nil =>
          rw [hc,List.mem_singleton] at hm
          subst l
          apply ih (p::known)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | prev
            · exact hv
            · exact hs x prev
          · simpa [replay,he,hc] using ok
        | cons t ts => simp [replay,he,hc] at ok

theorem outcome {p q : Cube} {steps : List Nat} (ok : checked p q steps = true)
    (h : Coloring) (hp : Packet h) (hu : UnitsHold h fixedUnits)
    (hx : Holds h p) (hy : Holds (mirror h) q) : Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply replay_sound hp hn hu steps _ _ ok
  intro l hl
  rcases List.mem_append.mp hl with l | l
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp l
    exact hx e he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp l
    exact hy e he

end W40PairCheck
namespace W40PairData
open W40Reflection W40Coloring W40Rules
def leafWords : Array Nat := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0x1cded5e0049138,1,1,1,1,1,1,1,0x1cde34df7bf138,1,1,0x1cde34db7bd359,1,1,1,1,1,1,1,1,0x39bdabc00977bd138,1,1,1,0x39bdabc80915e1138,0x39bdabc00977be469,0x39bdabc00977be468,1,1,1,1,1,1,1,0x39bc69bef7804b39a,1,1,0x39bc69bef78049359,1,1,0x737b579012ef7af7b136,1,1,0x737b579012ef7de2a027,1,0x737b579012ef7de2868f,0x737b579012ef7de2868e,1,1,1,1,0x737b578012ef7a27224d,1,1,0x737b5790122bc77bd57e,1,1,0x737b5790122bc77be247,0x737b5790122bc77be246,1,1,1,1,1,1,1,0x7378d36def809048c46a,1,1,0x7378d36def809626c469,0x7378d36def809626c468,1,0x7378d36def4d6004b79a,1,1,0x7378d36def4d6004848d,1,1,1,1,1,0xe6f6af2025def5ef08d0247,0xe6f6af2025def5ef08d0246,0xe6f6af2025defbc5404d159,1,0xe6f6af2025def5ef08d2d17,1,1,1,0xe6f6af002489ccd5f7be247,0xe6f6af002489ccd5f7be246,1,1,1,0xe6f6af002489ccd5af36f14,0xe6f6af002489ccd5af34f15,0xe6f6af002489ccd5af34f14,1,1,1,1,1,1,1,1,1,1,0xe6f1a6dbdf012091ef34d57,1,1,0xe6f1a6dbdf012091ef37136,0xe6f1a6fbdf89cde69e29357,0xe6f1a6fbdf89cde69e29356,0xe6f1a6fbdf89cde69e2b157,1,0xe6f1a6dbdf012c4de6f2d57,1,1,1,1,0xe6f1a6dbdf01209188d6f34,0xe6f1a6fbde012ce6c8d37bd,0xe6f1a6fbde012ce6c8d37bc,0xe6f1a6dbde9ac0096f3737b,1,0xe6f1a6fbde012ce6c8d0247,0xe6f1a6fbde012ce6c8d0246,0xe6f1a6fbde0124d61a70ad3,0xe6f1a6fbde0124d61a70ad2,1,0xe6f1a6dbde9ac0090919136,0x1cded5e404bbdebdec4dde2b379,1,1,0xe6f1a6fbde0124d61a72f14,0x1cded5e404bbdebdec4dde28469,0x1cded5e404bbdebdec4dde28468,0x1cded5e404bbdf78a809a2b0269,0x1cded5e404bbdf78a809a2b0268,1,0x1cded5e00491399abef79e2d178,1,1,0x1cded5e404bbdebde11a5a2caf1,0x1cded5e404bbdebde11a5a2caf0,1,1,1,1,1,0x1cded5e00491399ab5e6de2a246,1,0x1cded5e4048af1def55fef7b136,0x1cded5e4048af1def55fef78f15,1,1,0x1cded5e4048af089cab48494f14,0x1cded5e4048af089cab484968ad,1,0x1cded5e4048af089cab4ef7b37b,1,1,1,1,1,0x1cded5e4048af089cab4ef79bdf,1,0x1cde34df7bf139bcddef404a68b,0x1cde34df7bf139bcddef404a68a,0x1cde34db7be024123de6e26e46d,1,0x1cde34db7be024123de69aacd35,1,1,0x1cde34df7bf139bcddef4048248,0x1cde34df7bf139bcd3c562ad159,1,1,0x1cde34db7be02589bcde5aac468,1,1,0x1cde34db7be02589bcde15e1357,0x1cde34db7be02589bcde15e1356,0x1cde34db7be02412311ade6a6d3,0x1cde34db7be02412311ade6a6d2,0x1cde34db7bd358012de6e6f4f15,0x1cde34db7bd358012de6e6f4f14,1,0x1cde34db7bd358012123226e8f0,1,0x39bdabc80977bd7bd89bbc566f0468,0x1cde34df7bc0249ac34e5e2a469,0x1cde34df7bc0249ac34e5e2a468,0x39bdabc0092273357def3c5a2f2d37,1,0x39bdabc0092273357def3c5da6a247,0x39bdabc0092273357def3c5da6a246,0x39bdabc0092273357def3c5da6935b,0x39bdabc0092273357def3c5da6935a,0x39bdabc00977bd1391264d5c8d3179,1,1,0x39bdabc00977bd1391264d5c8d068a,1,0x39bdabc00977bd1391264d588d2f14,0x39bdabc00977bd1391264d588d0f15,0x39bdabc00977bd1391264d588d0f14,0x39bdabc0092273356bcdbc5448e68b,0x39bdabc0092273356bcdbc5448e68a,0x39bdabc80915e3bdeabfdef1e28247,0x39bdabc80915e3bdeabfdef1e28246,0x39bdabc80915e11395690929e2bbdf,0x39bdabc80915e11395690929e2bbde,0x39bdabc80915e3bdeabfdef626eb15,0x39bdabc80915e3bdeabfdef626eb14,0x39bdabc80915e1139569092d159bdf,0x39bdabc80915e1139569092d159bde,1,0x39bc69bef7e27379bbde0091e2e246,0x39bdabc80915e1139569def66f4247,0x39bdabc80915e1139569def66f4246,0x39bc69bef7e27379bbde0091e2cf15,1,1,1,0x39bc69bef7e27379bbde0095e2c247,1,0x39bdabc80915e1139569def37bcf15,0x39bdabc80915e1139569def37bcf14,1,1,0x39bc69b6f7c048247bcd3559a688f1,0x39bc69b6f7c048247bcd3559a688f0,0x39bc69bef7e27379bbde809049359b,0x39bc69bef7e27379bbde809049359a,0x39bc69b6f7c04b1379bcb5588d337d,0x39bc69b6f7c04b1379bcb5588d337c,0x39bc69b6f7c04b1379bc2bc55e79df,0x39bc69b6f7c04b1379bc2bc55e79de,0x39bc69bef7e27379a78ac55a2b0247,0x39bc69bef7e27379a78ac55a2b0246,0x39bc69b6f7c04b1379bc2bc55e4469,0x39bc69b6f7c04b1379bc2bc55e4468,0x39bc69b6f7a6b002424644dd1e2d35,0x39bc69b6f7a6b002424644dd1e2d34,0x737b579012ef7af7b13778acde08d2d15,0x737b579012ef7af7b13778acde08d2d14,0x737b57801244e66afbde78b45e5a6c247,0x737b57801244e66afbde78b45e5a6c246,0x737b578012ef7a27224c9ab91a0d16247,1,0x737b578012ef7a27224c9ab91a62f135b,0x737b578012ef7a27224c9ab91a62f135a,0x737b578012ef7a27224c9ab11a5e2b157,0x737b578012ef7a27224c9ab11a5e2b156,1,0x7378d37defc4e6f377bc0123c5c48f156,0x7378d37defc4e6f377bc012bc5c8d2249,1,0x7378d37defc4e6f377bc0123c59e28d35,0x7378d37defc4e6f377bc0123c59e28d34,0x7378d37defc4e6f377bc012bc5c8d0247,0x7378d37defc4e6f377bc012bc5c8d0246,0x7378d37defc4e6f377bc012bc5848c6ad,1,1,0x7378d36def809048f79b89b91b15e0ad2,0x7378d36def809048f79b89b91b15e2269,1,0xe6f6af0025def44e44993572341a2c48c8cf,0xe6f6af0025def44e44993572341a2c48c8ce,0xe6f1a6fbdf89cde6ef7802478b891e2af17b,0xe6f1a6fbdf89cde6ef7802478b891e2af17a,0xe6f1a6fbdf89cde6ef7802578b91a44919df,0xe6f1a6fbdf89cde6ef7802578b91a44919de,0xe6f1a6dbdf012091ef371372362bc15a77bd,0xe6f1a6dbdf012091ef371372362bc15a77bc,0xe6f1a6fbdf89cde6ef7802578b0918d58027,0xe6f1a6fbdf89cde6ef7802578b0918d58026,0xe6f1a6dbdf012091ef371372362bc44d0249,0xe6f1a6dbdf012091ef371372362bc44d0248]

def fields (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w % 2^width :: fields width n (w >>> width)

def unpack (width w : Nat) := fields width (w.log2 / width) w

def label (wire : Nat) : W40Reflection.Label :=
  let point (x : Nat) : W40Coloring.Point := ⟨x%16,Nat.mod_lt _ (by decide)⟩
  ((point (wire >>> 9), point (wire >>> 5), point (wire >>> 1)), wire.testBit 0)

def cube (node : Nat) : W40Reflection.Cube :=
  (unpack 13 ((leafWords[node]?).getD 1)).map label

def left (entry : Nat) := entry % 512
def right (entry : Nat) := (entry >>> 9) % 512
end W40PairData

namespace W40ProgramSearch
open W40PairCheck
inductive Plan where
  | leaf
  | split (pivot : Lit) (yes no : Plan)
end W40ProgramSearch
namespace W40NumericSearch
open W40Atoms W40Rules W40Coloring

def tripleRank (a b c : Nat) :=
  560 - (16-a)*(15-a)*(14-a)/6 + ((15-a)*(14-a)/2 - (16-b)*(15-b)/2) + (c-b-1)

def pairRank (a b : Nat) := a*(31-a)/2+(b-a-1)

def aux (a b slot : Nat) := 560+4*pairRank a b+slot

def dense : Atom → Nat
  | .inl (a,b,c) => tripleRank a.val b.val c.val
  | .inr (k,a,b) => aux a.val b.val (match k.val with | 3 => 0 | 2 => 1 | 1 => 2 | 4 => 3 | _ => 0)

end W40NumericSearch

namespace W40FullPairs
open W40Coloring W40Rules W40Atoms W40Reflection W40PairData

private def point (n : Nat) : W40Coloring.Point := ⟨n%16,Nat.mod_lt _ (by decide)⟩

def pivotAtom (v : Nat) : Atom :=
  if v < 560 then
    let p := W40Ordinal.combination 16 0 3 v
    color (point p) (point (p>>>4)) (point (p>>>8))
  else
    let x := v-560
    let p := W40Ordinal.combination 16 0 2 (x/4)
    let k : Fin 12 := match x%4 with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 4
    auxiliary k (point p) (point (p>>>4))

def keyPages : Array Nat := #[0x3783cdc0f3683cc80f3003cb40f2b83c8a0f2103c6e0f1a03c620f1383c460f0d03c1e0f,0x5403d4e0f4f83d3c0f4d83d2e0f4b03d2a0f4903d220f4783d1c0f4603d140f4483d100f,0x6d83db20f6b03daa0f6a03da40f6803d9e0f6703d9a0f6583d920f6403d5c0f5603d560f,0x8303e0a0f8203e060f8103de60f7903dd40f7383dca0f7203dc60f7003dbe0f6e83db80f,0x2a05c84171e85c78171d05c6e171885c52171405c46170d05c2e178683e180f8583e140f,0x4b85d2c174905d1a174505d12174405d04174005cfe173f05cc8173105cc2172b85caa17,0x6d85db2176b05d9a176485d90176285d88176085d7c175b85d6c174f85d3c174c85d3017,0x8805e1a178605e16178505e0a178205e02178005dfe177e85df8177d85df4176e85db817,0x34868b41a28868921a22868681a13868341a9285e48179085e40178e85e38178b05e2a17,0x55869501a538694a1a4d8692a1a488691e1a470690e1a40068fe1a3f068de1a37068da1a,0x71069c21a6a869a81a69869a01a678699c1a658698e1a630697c1a5e869681a57069581a,0x8386a061a81069fe1a7c869f01a79869e41a76069d61a74869ce1a73069ca1a72069c61a,0x5708d58235588d00233f88cfc233e88cf4233788cdc233688cd0232408c4e238986a241a,0x8788dfc237c88df0237b88dec237608dd4237308dc4236f88d7c235e88d74235c08d6823,0x2289c84271b89c68271889c4e279388e4c239188e44238f88e3c238d08e32238988e2423,0x4b89d2c274a89d22274789d1c274609d14274489d10273789cda273209cc0272d09cae27,0x6e89db6276b09daa276a09da4276809d96276489d5c275609d56275389d3e274f09d3627,0x1e0a07428148a050288589e14278409e0c278189e04277989dd4277389dca277209dc027,0x7e8a1f8287d8a1f428780a18a28620a182285b8a132284c0a10428310a0aa282a0a07a28,0x400a4fe293f0a4c4292a8a4a8291e8a478291d0a45229908a240288a0a22028808a20028,0x288c49231808a600297f0a5fa297e0a5f6297d0a58a29620a582295f0a532294c0a50429,0x630c57c315e8c56831570c55831558c54a31438c500313f8c4fc31378c4dc31368c4d231,0x370d0da342d0d08a341a0d22631890c5fe317c8c5f031760c5d631748c5cc31710c58e31,0x680d19e34670d19634570d15834558d15034538d14a344d8d12a34488d11e34470d0de34,0x340dc9037838d20634810d1e634790d1d634738d1ca34720d1c634708d1aa346a0d1a634,0x6f0dd7c375d0dd70375a0dd5c37560dd5637400dcfe373f0dcfa373d0dcde37370dcda37,0x8f8de3c378d0de3237898de2437878ddfc377c8ddf0377b8ddec37760ddd437730ddc437,0x5b0e9323a4c0e9043a400e8fe3a3f0e8c43a2a8e8a83a1e8e8783a1d0ea4c37918de4437,0x2a8f0a83c1e8f0783c900ea283a880ea023a800e9fc3a7e0e9f63a7d0e9e03a608e97c3a,0x7f0f1f63c7d0f1e03c628f1883c608f17c3c5b0f1323c4c0f1043c400f0fe3c3f0f0c43c,0x5f0f56c3d4c8f5303d410f5003d3f8f4fc3d310f4aa3d2a0f47a3d908f2403c8a0f2203c,0x37908dc4236908d0422410a423d900f6283d880f5fc3d7d8f5f43d780f58a3d620f5823d,0x73109c4426f9097c425e90974425c10968425710958425590900423f908fc423e908f442,0x9190a44428f90a3c428d10a32428990a244287909fc427c909f0427b909ec4276109d442,0x679159c45659155c45561155045539153645489151e4547114dc452d1148a459390a4c42,0x32120c04883116064581115e44575115ce4572915c84571915bc456a915a84569115a045,0x4492510492b9261a488612216488512210488292208486e121ac48669213e484f1212448,0x4c951305441150c4542a950a8546494590514694514514494510512b9459049461251449,0x9095240548b1522a5488152025480151fa547e151f6547d1518a546215182545b9516c54,0x7d955f455629558855609557c554c95530554115500553f954fc5531154aa55929524854,0x5615d56575295d0e574015cfe573f15cde573715cda573495e025580155fe557e955f855,0x8995e24577f95df2577c15dd8577595dd2577315dc4576395d8c575f15d7a575a15d5c57,0x659695c5a56169565a541694e5a52969365a4a969225a479691c5a37968dc5a36968b45a,0x8396a065a81169e65a79169ce5a72969c85a71969c25a6a969a85a69969a05a679699c5a,0x5f185746140184fe613f184f46175181cc6071181686057181586055980de6037180d060,0x7d989f4627818982625f1896c624c98930624118900623f988fc6231189fc617b985ec61,0x5e99170645a1915c645619156643e990da643419242628a18a20628098a00627f189fa62,0x491a24e649199244648f9923c648d192326489992246487991d86475191cc6471191bc64,0x869a21868859a21468829a208686e9a1b8686d9a1b2686b1a19a684f9a13c684b9a12c68,0x491b5226d479b51c6d451b5126d441b4de6d371b4da6d649a59069461a51469449a51069,0x6d9b5ac6d6a9b5a86d691b5a06d671b5966d649b5906d571b5566d4f9b5366d4b1b52a6d,0x371ba1a6d861b6166d851b60c6d829b6086d819b6046d799b5e46d751b5ce6d719b5be6d,0x669b9966e649b9906e541b94e6e4d9b92e6e4a9b9246e489b91e6e471b9186e451b8de6e,0x379be0c6e819ba046e729b9c86e701b9be6e6e9b9b86e6c9b9aa6e6a1b9a46e681b99e6e,0x679bd9a6f659bd926f641bd5c6f559bd366f4b9bd2a6f491bd226f479bd1c6f461bd146f,0x831be066f811bde66f791bdd46f739bdc66f6f9bdba6f6e1bdb26f6a9bda86f691bda06f,0x829f6087d6d9f5ac7d4f9f53c7d4b1f5247d8e9ea387a6e9e9b87a6c9e99a7a4b9e9247a,0x5b9f96c7e4c9f9307e4b9f9247e469f9147e411f9007e3f9f8fc7e869f6187d859f6147d,0x921fa3a7e8e1fa2c7e8a9f9fe7e6e9f9b87e6c9f99a7e649f9907e629f9887e609f97c7e,0x629fd887f609fd7c7f5b9fd6c7f4c9fd307f4b9fd247f469fd147f411fd007f3f9fe4a7e,0x452010480402024a7f921fe3a7f8e1fe2c7f8a9fdfe7f6e9fdb87f6c9fd9a7f649fd907f,0x7e201ba806e201b28066a0192806420182805f2016e805b20132804c2012e80492011a80,0x60a097c825ba096c824ca0930824120a4a80922023a808e2022c808aa0202807fa01fa80,0x92a0a488290a0a40828b20a2a828820a028280209fe827ea09f8827da09f48262a098882,0x74a21cc88712218e8863221688857221588855a214a8864a1d908746a1d148744a1d1087,0x73225c48963a258c895ea25688957225588955a254a8989a2224887ca21f08876221d688,0x73229c48a63a298c8a5f2297a8a5a2295c8a56229568a52a2a268989225d88975a25d289,0x5f235d68c73231c48c5a2315c8c56231568c89a2a248a7fa29f28a7c229d88a75a29d28a,0x67239968e57239588e55a39508e53a394a8e4da392a8e48a391e8e47239fe8d63a358c8d,0x4aa3d228f47a3e0e8e81239e68e79239d68e73a39ca8e72239c68e70a39a68e682399e8e,0x7223dc68f70a3daa8f6a23da08f67a3d9c8f65a3d5c8f5623d568f5423d4e8f52a3d368f,0x65a45589155a45509153a454a914da452a9148a460e8f81a3de68f7923dd68f73a3dca8f,0x81a46049179a45e49175a45ce9172a45c89171a45c2916aa45a89169a45a09167a459c91,0x8f24a349289a4a249287a49fc927ca49f0927ba49ec9276249bc925f24974925c24a0e91,0x71a55aa956a255a695682559e9567255969557255589555a554a954da552a959324a3e92,0x75259cc9671259bc965c259689657259589655a5a0e9581a56049579a55e49575a55ce95,0x5d25d68975725d589755a5e46969125a3e968f25a329689a5a249687a59f2967c259d896,0x7ea61f6987d261e09860a617c985b26132984c261fc977ba5dec977525dcc977125d7c97,0x80265fc997ea65f6997d265e09960a657c995b265329990a62289888262029880261fc98,0x6a26da49b6826d9e9b6726d969b5726d589b55a6d509b53a6d369b90a662899882660299,0x6f2797a9e5c279689e57279589e8326de69b7926dd49b72a6dc89b71a6dc09b6fa6daa9b,0x5a27d5c9f5627d569f93a7a469e9127a3e9e8f27a349e8ca7a1e9e76279d49e73279c49e,0x64a9590a593a7e469f9127e3e9f8f27e349f8ca7e269f8927e1e9f7527dcc9f5ea7d709f,0x6f29daaa76a29da4a76829d9ea76729d96a75729d58a75429d4ea781a9604a56729596a5,0x6a2a1a4a8682a19ea8672a196a8542a20ca781a9e04a77929dd4a773a9dcaa77229dc6a7,0x6b2adaaab6a2ada0ab65aad92ab572ad58ab55aae0ca881aa204a872aa1c8a86f2a1aaa8,0x6a2b1a0ac65ab192ac572b158ac85aae14ab842ae0cab81aade6ab752adceab6eaadb6ab,0x682b992ae572ba16ac852b210ac832b206ac79ab1d4ac73ab1caac722b1c0ac6b2b1aaac,0x6b2d192b485aba14ae842ba0cae79ab9d4ae73ab9caae722b9c0ae6eab9b6ae6b2b9a4ae,0x802d9feb67ead9f8b67dad9f4b662ad988b65f2d96eb65b2da16b4852d210b46ead1b6b4,0x8b2de20b7802ddfeb77eaddf8b77daddf4b762add88b75f2dd6eb792ada48b68b2da20b6,0x8eaea38ba6eae9b8ba6cae99aba86ae218b885ae214b882ae208b86dae1acb892ade48b7,0x6eaf9b8be6caf99abe64af990be60af97cbe86af618bd85af614bd6daf5acbd64af590bd,0x7e305f6c17d3058ac16230582c192afa48be8eafa38be8b2fa2abe80af9febe7eaf9f8be,0x903122cc48ab1220c480b1200c47eb11f8c47db11f4c462b1188c480b0600c17fb05fac1,0x9231642c5903162cc58ab1620c580b1600c57eb15f8c57db15f4c562b164ac49231242c4,0x75b25d2c973325c4c989b2224c87fb21f2c87c321d8c874b2192c76431d92c66431a4ac5,0x75b2dcecb72b2dc8cb71b2dc2cb6832d9ecb6732d96cb89b2624c97fb25f2c97c325d8c9,0x72339c2ce6ab39a8ce69b39a0ce67b399cce7f335eecd7b3360ecb81b2e04cb79b2de4cb,0x683420ecf81b3e04cf72b3dc8cf70b3daacf6a33da6cf6833d9ecf83b3a06ce81339cace,0x6fb49aad26a349a4d283341e6d079341d4d072b41c8d071b41c0d06fb41aad06a341a4d0,0x72b51c8d471b51c0d46fb51aad46a35206d38134e0cd279b49e4d275349cad272349c0d2,0x76359d4d671359bed68335606d581355cad572355c6d570355bed56ab560cd481b5204d4,0x7f365eed97b3664ed69335a46d69135a3ed68f35a34d68cb5a26d68935a1ed67cb59f0d6,0x7b37246db9136e3edb8f36e32db89b6e24db87b6df2db7c36dd8db7536dccdb7136dbedb,0x8537e0cdf6fb7e0ade82379cade72379c0de7f375eedd7b375d4dd73375c4dd7f371eedc,0x81b8dcae37238e16e28538a10e281b8604e183381e4e075381cee071b821adf8637e16df,0x8339606e581395e4e575395cee572b960ce481b9204e479391d4e473b91cae4723920ce3,0x863b216ec853b20aec823b204eb85baa14ea843aa0cea79ba9d4ea81b9de6e77539dcee7,0x86be218f885be214f882be208f88ebde38f78ebda38f6833ce04f379bce0cf2813ca1aec,0x903ea2cfa8abea20fa80bea00fa7ebe9f8fa7dbe9f4fa86be618f985be614f982be608f9,0x7e3f24afb923ee42fb903ee2cfb8abee20fb80bee00fb7ebedf8fb7dbee4afa923ea42fa,0x8abf620fd80bf600fd7fbf5fafd923f242fc903f22cfc8abf220fc80bf200fc7fbf1fafc,0x8ac02210080c02010092bfe48ff8b3fe2aff80bfdfeff8ebfa38fe92bf642fd903f62cfd,0x934123f048f412350489c12250487c12070381c0a050280c064b00924024300904022d00,0x9142a3f0a8f42a350a8cc2a270a8942a1f0a8341a4d058fc163d058d4162705894161f05,0x894321f0c93c2e4d0b91c2e450b8fc2e3d0b8d42e330b89c2e250b87c2e4f0a9342a470a,0x9045a2d1693c364d0d8fc363d0d8d436270d894361f0d93c324d0c8fc323d0c8d432270c,0x24b2592c92492492c864321924824320904824b169245a4316]
def record (i : Nat) := (((keyPages[i/16]?).getD 0) >>> (18*(i%16))) % 262144
end W40FullPairs
namespace W40GuardedRows
abbrev index := W40NumericSearch.dense
abbrev decode := W40FullPairs.pivotAtom
def given (p q : W40Reflection.Cube) := p.map W40PairCheck.statement ++ q.map W40PairCheck.turned
end W40GuardedRows

namespace W40GuardedRows
open W40Atoms W40Coloring

def ordered : Atom → Bool
  | .inl (a,b,c) => decide (a<b ∧ b<c)
  | .inr (k,a,b) => decide (a<b ∧ (k=1 ∨ k=2 ∨ k=3 ∨ k=4))

private def testTriples (a : Fin 16) : Bool :=
  (List.finRange 16).all fun b => (List.finRange 16).all fun c =>
    decide (a < b → b < c → decode (index (.inl (a,b,c))) = .inl (a,b,c))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem allTriples : ∀ a : Fin 16, testTriples a = true := by decide +kernel

private def testPairs (k : Fin 12) : Bool :=
  (List.finRange 16).all fun a => (List.finRange 16).all fun b =>
    decide (a < b → decode (index (.inr (k,a,b))) = .inr (k,a,b))

private theorem pair1 : testPairs 1 = true := by decide +kernel
private theorem pair2 : testPairs 2 = true := by decide +kernel
private theorem pair3 : testPairs 3 = true := by decide +kernel
private theorem pair4 : testPairs 4 = true := by decide +kernel

theorem inverse {a : Atom} (ok : ordered a = true) : decode (index a) = a := by
  rcases a with ⟨a,b,c⟩|⟨k,a,b⟩
  · obtain ⟨ab,bc⟩ := of_decide_eq_true ok
    exact (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (allTriples a) b (List.mem_finRange _)) c (List.mem_finRange _))) ab bc
  · obtain ⟨ab,tag⟩ := of_decide_eq_true ok
    have tested : testPairs k = true := by
      rcases tag with rfl | rfl | rfl | rfl
      · exact pair1
      · exact pair2
      · exact pair3
      · exact pair4
    exact (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp tested a (List.mem_finRange _)) b (List.mem_finRange _))) ab

end W40GuardedRows

namespace W40MaskTrie

/-- A positive key `k+1` selects its side by `k % 2` and recurses on `k / 2`. -/
inductive Trie where
  | empty
  | node (value : Nat) (left right : Trie)

def Trie.value : Trie → Nat
  | .empty => 0
  | .node v _ _ => v

def Trie.left : Trie → Trie
  | .empty => .empty
  | .node _ t _ => t

def Trie.right : Trie → Trie
  | .empty => .empty
  | .node _ _ t => t

def get : Trie → Nat → Nat
  | .empty, _ => 0
  | .node val _ _, 0 => val
  | .node _ left right, k+1 =>
    if k%2 = 0 then get left (k/2) else get right (k/2)

/-- Only the path to the requested key is rebuilt. The fuel never limits a public operation. -/
def alterAux (f : Nat → Nat) : Nat → Trie → Nat → Trie
  | 0, t, _ => t
  | _+1, t, 0 => .node (f t.value) t.left t.right
  | n+1, t, k+1 =>
    if k%2 = 0 then .node t.value (alterAux f n t.left (k/2)) t.right
    else .node t.value t.left (alterAux f n t.right (k/2))

def alter (t : Trie) (key : Nat) (f : Nat → Nat) : Trie := alterAux f (key+1) t key
def set (t : Trie) (key value : Nat) : Trie := alter t key (fun _ => value)
def add (t : Trie) (key bits : Nat) : Trie := if bits = 0 then t else alter t key (fun old => old ||| bits)

private theorem get_zero (t : Trie) : get t 0 = t.value := by cases t <;> rfl

private theorem get_succ (t : Trie) (i : Nat) :
    get t (i+1) = if i%2 = 0 then get t.left (i/2) else get t.right (i/2) := by
  cases t with
  | empty => simp [get, Trie.left, Trie.right]
  | node _ _ _ => rfl

private theorem same {f : Nat → Nat} (n : Nat) (t : Trie) (k : Nat) (h : k < n) :
    get (alterAux f n t k) k = f (get t k) := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [alterAux,get_zero,Trie.value]
    | succ k =>
      rw [get_succ t]
      by_cases even : k%2 = 0
      · simp only [alterAux,even,if_true,get]
        exact ih t.left (k/2) (by omega)
      · simp only [alterAux,even,if_false,get]
        exact ih t.right (k/2) (by omega)

private theorem other {f : Nat → Nat} (n : Nat) (t : Trie) (k q : Nat) (ne : q ≠ k) :
    get (alterAux f n t k) q = get t q := by
  induction n generalizing t k q with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero =>
      cases q with
      | zero => contradiction
      | succ q => simp only [alterAux,get,get_succ t]
    | succ k =>
      cases q with
      | zero =>
        by_cases e : k%2 = 0 <;> simp [alterAux,e,get_zero,Trie.value]
      | succ q =>
        rw [get_succ t]
        by_cases a : k%2 = 0 <;> by_cases b : q%2 = 0 <;> simp only [alterAux,a,b,if_true,if_false,get]
        · exact ih t.left _ _ (by omega)
        · exact ih t.right _ _ (by omega)

theorem get_alter (t : Trie) (k q : Nat) (f : Nat → Nat) :
    get (alter t k f) q = if q = k then f (get t q) else get t q := by
  by_cases eq : q = k
  · subst q
    simpa [alter] using same (f:=f) (k+1) t k (Nat.lt_succ_self _)
  · simpa [alter,eq] using other (f:=f) (k+1) t k q eq

theorem get_set (t : Trie) (k q v : Nat) :
    get (set t k v) q = if q = k then v else get t q := get_alter _ _ _ _

theorem get_add (t : Trie) (k q bits : Nat) :
    get (add t k bits) q = if q = k then get t q ||| bits else get t q := by
  by_cases zero : bits = 0
  · simp [add,zero]
  · simp [add,zero,get_alter]

abbrev Lit := Nat × Bool
def key (l : Lit) := 2*l.1+l.2.toNat

theorem key_injective {p q : Lit} (e : key p = key q) : p = q := by
  obtain ⟨p,x⟩ := p
  obtain ⟨q,y⟩ := q
  cases x <;> cases y <;> simp [key] at e ⊢ <;> omega

def Good (v : Nat → Bool) (world : Nat) (t : Trie) : Prop :=
  ∀ l : Lit, (get t (key l)).testBit world = true → v l.1 = l.2

theorem empty_good (v : Nat → Bool) (world : Nat) : Good v world .empty := by
  intro l bit
  simp [get] at bit

theorem add_good {v : Nat → Bool} {world bits : Nat} {t : Trie} {l : Lit}
    (hg : Good v world t) (ok : bits.testBit world = true → v l.1 = l.2) :
    Good v world (add t (key l) bits) := by
  intro q hq
  rw [get_add] at hq
  by_cases sameKey : key q = key l
  · have eq := key_injective sameKey
    subst q
    simp only [if_true, Nat.testBit_or, Bool.or_eq_true] at hq
    exact hq.elim (hg l) ok
  · exact hg q (by simpa [sameKey] using hq)

end W40MaskTrie

namespace W40PackedBoard
abbrev Lit := Nat × Bool
structure Board where
  width : Nat
  bits : W40MaskTrie.Trie

abbrev key := W40MaskTrie.key
def neg (l : Lit) : Lit := (l.1,!l.2)
def col (b : Board) (l : Lit) := W40MaskTrie.get b.bits (key l)
def put (b : Board) (l : Lit) (rows : Nat) : Board :=
  if rows=0 then b else
  if rows &&& col b l = rows then b else
    ⟨b.width,W40MaskTrie.add b.bits (key l) rows⟩

def Good (v : Nat → Bool) (world : Nat) (b : Board) : Prop := W40MaskTrie.Good v world b.bits

theorem put_good {v : Nat → Bool} {row rows : Nat} {a : Board} {l : Lit}
    (hg : Good v row a) (ok : rows.testBit row = true → v l.1 = l.2) :
    Good v row (put a l rows) := by
  unfold put
  split
  next => exact hg
  next =>
    split
    next => exact hg
    next => exact W40MaskTrie.add_good hg ok

def modelsClause (v : Nat → Bool) (c : List Lit) := ∃ l ∈ c, v l.1 = l.2

def intersectFalse (old : Board) (rowMask : Nat) : List Lit → Nat
  | [] => rowMask
  | l :: tail => col old (neg l) &&& intersectFalse old rowMask tail

theorem all_false {v : Nat → Bool} {r u : Nat} {a : Board} (hg : Good v r a)
    (cs : List Lit) (hb : (intersectFalse a u cs).testBit r = true) :
    ∀ l ∈ cs, v l.1 ≠ l.2 := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp only [intersectFalse, Nat.testBit_and, Bool.and_eq_true] at hb
    intro l hl
    rcases List.mem_cons.mp hl with h | h
    · subst l
      have hx := hg (neg x) hb.1
      rcases x with ⟨i,b⟩
      cases b <;> simp_all [neg]
    · exact ih hb.2 l h

def visit (snapshot : Board) (rowMask : Nat) : List Lit → List Lit → Board → Board
  | _, [], state => state
  | seen, x :: xs, state =>
    let mask := intersectFalse snapshot rowMask (seen ++ xs)
    visit snapshot rowMask (x :: seen) xs (put state x mask)

theorem visit_good {v : Nat → Bool} {r u : Nat} {snapshot : Board}
    (hg : Good v r snapshot) (seen xs : List Lit) (state : Board)
    (hs : Good v r state) (hc : modelsClause v (seen ++ xs)) :
    Good v r (visit snapshot u seen xs state) := by
  induction xs generalizing seen state with
  | nil => exact hs
  | cons x xs ih =>
    have someLit := hc
    obtain ⟨l, hl, hv⟩ := someLit
    have hm : l = x ∨ l ∈ seen ++ xs := by simpa [List.mem_append, or_left_comm, or_assoc] using hl
    apply ih (x :: seen)
    · apply put_good hs
      intro hb
      rcases hm with h | h
      · simpa [← h] using hv
      · exact False.elim (all_false hg _ hb l h hv)
    · refine ⟨l, ?_, hv⟩
      simpa [List.mem_append, or_left_comm, or_assoc] using hl

def sweep (cs : List (List Lit)) (u : Nat) (state : Board) : Board :=
  cs.foldl (fun a c => visit a u [] c a) state

theorem sweep_good {v : Nat → Bool} {r u : Nat} (cs : List (List Lit)) (a : Board)
    (hg : Good v r a) (hf : ∀ c ∈ cs, modelsClause v c) : Good v r (sweep cs u a) := by
  induction cs generalizing a with
  | nil => exact hg
  | cons c cs ih =>
    exact ih _ (visit_good (u := u) hg [] c a hg (hf c (by simp))) (fun d hd => hf d (by simp [hd]))

def conflict (a : Board) (i : Nat) := col a (i, false) &&& col a (i,true)

theorem conflict_clear {v : Nat → Bool} {r : Nat} {a : Board} (hg : Good v r a)
    (i : Nat) : (conflict a i).testBit r = false := by
  cases he : (conflict a i).testBit r with
  | false => rfl
  | true =>
    simp only [conflict, Nat.testBit_and, Bool.and_eq_true] at he
    have h0 := hg (i,false) he.1
    have h1 := hg (i,true) he.2
    simp_all

end W40PackedBoard


namespace W40PackedBoard

inductive Tree where
  | leaf
  | split (k : Nat) (yes no : Tree)

def Tree.count : Tree → Nat
  | .leaf => 1
  | .split _ y n => y.count + n.count

def Tree.row (v : Nat → Bool) : Tree → Nat
  | .leaf => 0
  | .split k y n => if v k then y.row v else y.count + n.row v

theorem Tree.row_lt (t : Tree) (v : Nat → Bool) : t.row v < t.count := by
  induction t with
  | leaf => exact Nat.zero_lt_succ 0
  | split k y n hy hn => cases h : v k <;> simp [row, count, h] <;> omega

def interval (base width : Nat) := (2^width-1) <<< base

theorem interval_bit {base width r : Nat} :
    (interval base width).testBit r = true ↔ base ≤ r ∧ r < base+width := by
  simp only [interval, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

def Tree.fill : Tree → Nat → Board → Board
  | .leaf, _, a => a
  | .split k y n, base, a =>
    let state := n.fill (base+y.count) (y.fill base a)
    put (put state (k,true) (interval base y.count)) (k,false) (interval (base+y.count) n.count)

def Allowed (v : Nat → Bool) (t : Tree) (base r : Nat) : Prop :=
  r < base ∨ base+t.count ≤ r ∨ r = base+t.row v

theorem Tree.fill_good (t : Tree) (v : Nat → Bool) (base r : Nat) (a : Board)
    (hg : Good v r a) (ha : Allowed v t base r) : Good v r (t.fill base a) := by
  induction t generalizing base a with
  | leaf => exact hg
  | split k y n iy inn =>
    have hy := y.row_lt v
    have hn := n.row_lt v
    have hl : Allowed v y base r := by
      cases he : v k <;> simp only [Allowed, Tree.count, Tree.row, he, Bool.false_eq_true,
        if_false, if_true] at * <;> omega
    have hr : Allowed v n (base+y.count) r := by
      cases he : v k <;> simp only [Allowed, Tree.count, Tree.row, he, Bool.false_eq_true,
        if_false, if_true] at * <;> omega
    have h1 := iy base a hg hl
    have h2 := inn (base+y.count) (y.fill base a) h1 hr
    have yesOK : (interval base y.count).testBit r = true → v k = true := by
      intro hb
      have hi := interval_bit.mp hb
      cases he : v k with
      | true => rfl
      | false =>
        simp [Allowed, Tree.count, Tree.row, he] at ha
        omega
    have noOK : (interval (base+y.count) n.count).testBit r = true → v k = false := by
      intro hb
      have hi := interval_bit.mp hb
      cases he : v k with
      | false => rfl
      | true =>
        simp [Allowed, Tree.count, Tree.row, he] at ha
        omega
    exact put_good (put_good h2 yesOK) noOK

def seed (t : Tree) (_variables : Nat) := t.fill 0 ⟨t.count,.empty⟩

theorem seed_good (t : Tree) (nvars : Nat) (v : Nat → Bool) :
    Good v (t.row v) (seed t nvars) := by
  apply Tree.fill_good
  · exact W40MaskTrie.empty_good _ _
  · exact Or.inr (Or.inr (by simp))

end W40PackedBoard


namespace W40PackedBoard

def run (cs : List (List Lit)) (u : Nat) : Nat → Board → Board
  | 0, a => a
  | n+1, a => run cs u n (sweep cs u a)

theorem run_good {v : Nat → Bool} {row u : Nat} (cs : List (List Lit)) (n : Nat)
    (a : Board) (hg : Good v row a) (hf : ∀ c ∈ cs, modelsClause v c) :
    Good v row (run cs u n a) := by
  induction n generalizing a with
  | zero => exact hg
  | succ n ih => exact ih _ (sweep_good cs a hg hf)

def conflicts (a : Board) : Nat → Nat
  | 0 => 0
  | n+1 => conflicts a n ||| conflict a n

theorem conflicts_clear {v : Nat → Bool} {row : Nat} {a : Board} (hg : Good v row a)
    (n : Nat) : (conflicts a n).testBit row = false := by
  induction n with
  | zero => simp [conflicts]
  | succ n ih => simp [conflicts, ih, conflict_clear hg]

/-- Simultaneous unit propagation for every path in the certificate tree. -/
def check (t : Tree) (cs : List (List Lit)) (nvars rounds : Nat) : Bool :=
  let u := 2^t.count-1
  (conflicts (run cs u rounds (seed t nvars)) nvars &&& u) == u

theorem check_sound (t : Tree) (cs : List (List Lit)) (nvars rounds : Nat)
    (verified : check t cs nvars rounds = true) (v : Nat → Bool)
    (hf : ∀ c ∈ cs, modelsClause v c) : False := by
  let u := 2^t.count-1
  let a := run cs u rounds (seed t nvars)
  have hg : Good v (t.row v) a := run_good cs rounds _ (seed_good t nvars v) hf
  have h0 := conflicts_clear hg nvars
  have h1 : u.testBit (t.row v) = true := by simpa [u] using t.row_lt v
  have he : (conflicts a nvars &&& u) = u := by
    simpa only [check, a, u, beq_iff_eq] using verified
  have hbit := congrArg (fun s : Nat => s.testBit (t.row v)) he
  simp [Nat.testBit_and, h0, h1] at hbit

end W40PackedBoard


namespace W40SharedWorlds
open W40PackedBoard

structure Region where
  tree : Tree
  units : List Lit

def holds (v : Nat → Bool) (c : Region) := ∀ l ∈ c.units, v l.1 = l.2

def size : List Region → Nat
  | [] => 0
  | c::cs => c.tree.count + size cs

def Fits (v : Nat → Bool) (c : Region) (start row : Nat) :=
  row < start ∨ start+c.tree.count ≤ row ∨ (row=start+c.tree.row v ∧ holds v c)

def AllFit (v : Nat → Bool) (row : Nat) : Nat → List Region → Prop
  | _,[] => True
  | start,c::cs => Fits v c start row ∧ AllFit v row (start+c.tree.count) cs

private theorem before (v : Nat → Bool) (cs : List Region) {row start : Nat} (h : row < start) :
    AllFit v row start cs := by
  induction cs generalizing start with
  | nil => trivial
  | cons c cs ih => exact ⟨Or.inl h,ih (by omega)⟩

private theorem after (v : Nat → Bool) (cs : List Region) {row start : Nat} (h : start+size cs ≤ row) :
    AllFit v row start cs := by
  induction cs generalizing start with
  | nil => trivial
  | cons c cs ih =>
    simp only [size] at h
    exact ⟨Or.inr (Or.inl (by omega)),ih (by omega)⟩

theorem select_world {v : Nat → Bool} {c : Region} (cs : List Region) (hc : c ∈ cs)
    (ok : holds v c) (start : Nat) :
    ∃ row, start ≤ row ∧ row < start+size cs ∧ AllFit v row start cs := by
  induction cs generalizing start with
  | nil => cases hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | contained
    · have bound := c.tree.row_lt v
      refine ⟨start+c.tree.row v, by omega, by simp only [size]; omega, ?_⟩
      exact ⟨Or.inr (Or.inr ⟨rfl,ok⟩),before v ds (by omega)⟩
    · obtain ⟨row,lo,hi,fit⟩ := ih contained (start+d.tree.count)
      exact ⟨row,by omega,by simp only [size]; omega,Or.inr (Or.inl lo),fit⟩

def addUnits (bits : Nat) : List Lit → Board → Board
  | [],b => b
  | l::ls,b => addUnits bits ls (put b l bits)

theorem units_good (ls : List Lit) {v : Nat → Bool} {row bits : Nat} {b : Board}
    (good : Good v row b) (legal : ∀ l ∈ ls, bits.testBit row = true → v l.1 = l.2) :
    Good v row (addUnits bits ls b) := by
  induction ls generalizing b with
  | nil => exact good
  | cons l ls ih =>
    apply ih (put_good good (legal l (List.mem_cons_self ..)))
    exact fun k hk => legal k (List.mem_cons_of_mem _ hk)

def populate : List Region → Nat → Board → Board
  | [],_,b => b
  | c::cs,base,b =>
    let initial := c.tree.fill base b
    populate cs (base+c.tree.count) (addUnits (interval base c.tree.count) c.units initial)

theorem populate_good (cs : List Region) (v : Nat → Bool) (row base : Nat) (b : Board)
    (hg : Good v row b) (legal : AllFit v row base cs) : Good v row (populate cs base b) := by
  induction cs generalizing base b with
  | nil => exact hg
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := legal
    have treeOK : Allowed v c.tree base row := by
      rcases head with h|h|⟨hw,_⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hw)
    apply ih _ _ _ tail
    apply units_good _ (c.tree.fill_good v base row b hg treeOK)
    intro l hl included
    obtain ⟨lo,hi⟩ := interval_bit.mp included
    rcases head with h|h|⟨_,hh⟩
    · omega
    · omega
    · exact hh l hl

def check (cs : List Region) (rows : List (List Lit)) (nvars rounds : Nat) : Bool :=
  let width := size cs
  let mask := 2^width-1
  let b := run rows mask rounds (populate cs 0 ⟨width,.empty⟩)
  (conflicts b nvars &&& mask) == mask

theorem impossible (cs : List Region) (rows : List (List Lit)) (nvars rounds : Nat)
    (ok : check cs rows nvars rounds = true) {v : Nat → Bool} (modeled : ∀ c ∈ rows, modelsClause v c)
    (region : Region) (mem : region ∈ cs) (assign : holds v region) : False := by
  obtain ⟨r,_,hi,legal⟩ := select_world cs mem assign 0
  let mask := 2^(size cs)-1
  let b := run rows mask rounds (populate cs 0 ⟨size cs,.empty⟩)
  have empty : Good v r ⟨size cs,.empty⟩ := W40MaskTrie.empty_good _ _
  have good : Good v r b := run_good rows rounds _ (populate_good cs v r 0 _ empty legal) modeled
  have hit : mask.testBit r = true := by simpa [mask] using hi
  have eq : (conflicts b nvars &&& mask) = mask := by simpa only [check,b,mask,beq_iff_eq] using ok
  have bit := congrArg (fun x : Nat => x.testBit r) eq
  simp [Nat.testBit_and,conflicts_clear good nvars,hit] at bit

end W40SharedWorlds
namespace W40SharedGeometry
open W40Coloring W40Rules W40Reflection W40PairCheck W40PairData W40GuardedRows W40PackedBoard W40SharedWorlds
def fallback : List W40PackedBoard.Lit := [(0,false),(0,true)]

theorem fallback_ok (v : Nat → Bool) : modelsClause v fallback := by
  cases h : v 0
  · exact ⟨(0,false),by simp [fallback],h⟩
  · exact ⟨(0,true),by simp [fallback],h⟩

def project (ls : List W40PairCheck.Lit) : List W40PackedBoard.Lit :=
  if ls.all (fun x => ordered x.1) then ls.map (fun x => (index x.1,x.2)) else fallback

theorem project_ok {h : Coloring} {ls : List W40PairCheck.Lit}
    (hc : ∃ l ∈ ls, atomValue h l.1 = l.2) : modelsClause (fun n => atomValue h (decode n)) (project ls) := by
  unfold project
  split
  next ok =>
    obtain ⟨l,hl,hv⟩ := hc
    refine ⟨(index l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
    change atomValue h (decode (index l.1))=l.2
    rw [inverse (List.all_eq_true.mp ok l hl)]
    exact hv
  next => exact fallback_ok _

def rule (i : Nat) := match row i with | some ls => project ls | none => fallback
theorem rule_ok {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h fixedUnits)
    (i : Nat) : modelsClause (fun n => atomValue h (decode n)) (rule i) := by
  unfold rule row
  cases hr : fromRecord (W40Ordinal.ruleAt true true i) with
  | none => exact fallback_ok _
  | some r =>
    by_cases hv : r.Valid fixedUnits
    · change modelsClause _ (match (if r.Valid fixedUnits then some r.clause else none) with | some ls => project ls | none => fallback)
      rw [if_pos hv]
      apply project_ok
      obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (W40Rules.clause_sound hp hn hu hv)
      exact ⟨l,hl,eq_of_beq hv⟩
    · change modelsClause _ (match (if r.Valid fixedUnits then some r.clause else none) with | some ls => project ls | none => fallback)
      rw [if_neg hv]
      exact fallback_ok _


def region (p q : Cube) (t : Tree) : Region :=
  ⟨t,((given p q).filter (fun l => ordered l.1)).map (fun l => (index l.1,l.2))⟩

theorem compatible {h : Coloring} {p q : Cube} (t : Tree) (hp : Holds h p) (hq : Holds (mirror h) q) :
    holds (fun n => atomValue h (decode n)) (region p q t) := by
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain ⟨belongs,ord⟩ := List.mem_filter.mp hk
  change atomValue h (decode (index k.1)) = k.2
  rw [inverse ord]
  rcases List.mem_append.mp belongs with a | b
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
    exact hp x hx
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp b
    exact hq x hx

theorem target {p q : Cube} {t : Tree} (regions : List Region) (ids : List Nat) (vars rounds : Nat)
    (in_group : region p q t ∈ regions) (ok : W40SharedWorlds.check regions (ids.map rule) vars rounds = true)
    {h : Coloring} (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro hn
  apply W40SharedWorlds.impossible regions (ids.map rule) vars rounds ok _ _ in_group (compatible t hp hq)
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact rule_ok pk hn (fixedUnits_hold c1 c2 c3 c4) i
end W40SharedGeometry
namespace W40Joint
open W40PackedBoard W40PairData W40FullPairs W40SharedWorlds W40SharedGeometry W40Coloring W40Reflection
private def tape0 : Array Nat := #[2,2,2,2,2,0x222d4837,2,2,0x81b1106e555,2,2,2,2,0x871d,0x222d41af20dc451,2,2,2,2,2,0x8657154432b8aa27f90eb2449,0x81a91544449,2,2]
private def tape1 : Array Nat := #[0x2106a1b5,2,2,2,2,2,2,0x8759,2,0x801af1a291e445a8b3e1a92288cae47701a932b8c543ac8352555,2,2,2,0x20aa231a889a41a9ddc328873a875,2,0x88b51e3422487f916841a0995cf1a22d432b9e340ea319,2,2,0x20d1422d48a21a91e343ac8c4403525a33fc81ad1fe4622837,0x206a431107591fe4622837,0x20c4441b8eb27f9,2,2,2]
private def tape2 : Array Nat := #[2,2,0x81d641b13ba955c0c54f1a835,0x8475,2,0x82618b022d086c47590eb2657,0x8837,0x208b5168436218a81a932b91dc555,0x208f277b089e635,0x823d8b02879,0x8759,2,0x8837106e449,2,2,0x20ff2837,2,2,2,2,2,2,2,0x843ba0dc1a90346960c8b910267fb06a4ca61de50ee114a77941a95441ad]
private def tape3 : Array Nat := #[2,0x218d4449,2,0x8229435243288fa77508f6835,2,0x2223441b8ef67f921c43de98d4705,0x80d68622635,2,2,0x8877,2,0x820dd022635,2,2,2,2,2,0x8035a3c0994c8773fc8c541d748b90d0c35a21d4ca66350eba0ff63aea0dd0ee449,0x8635,0x20ca6635043b98d4ff2449,2,0x2000543b88a52c291ec111a0054089dd4002a1c4835,0x8835,2]
private def tape4 : Array Nat := #[0x2156443b8ab2561055b41b8837408887710ee2ce9d74ff6341,2,0x87ad106e87708773bc8c541e0c813130c8b921dceba21dcca6635,0x2035a3c0994c315062a77902ada1dc1dec4c322e483543b862e3450d68ca6635,0x8315,0x83fc83bca0dd0ee194c8b921dc62a31d106e204c837087741b955467510ee21dceba7fb18a84529fe4ca6635,2,2,0x8031c86a490668d43a823a9a3d06a59d,0x8161489277b20d4555,0x21e0c7a71dd441b90ea779,0x21e047fb223487720d4635,2,0x2106a877035a06da75d1fec036d3c19cdc7fb40091341fec89a8b93298835044d41a9de50ee1a9,2,0x2114a777,2,2,0x8329865321dcef23150106a65343b9de462a7f90877329841aa1dc35a635062a083543b86b4c6a4c1,0x2062a4098ff61ddc986651,2,0x881321dc635,0x80c74ab6877,0x2045da04435223a845c9944aa67fb114a11d4ff6801]
private def tape5 : Array Nat := #[2,0x2156c43a914443b83627fb04510d8875d06c40d88eb28771144ff6229506a341,0x21fec2294f02835,0x20ef67fb0c620324ef64a5106a20d494a877,0x88771172775075d3fd883743b8ca2311,0x88770f4e43b86b4835087711ed06e311,0x2077b229478d26295644528c7487503620ab24c50c750ea775,0x217043410ff2449034131a88927590eb2319,2,2,2,2,0x8343045d3bc81e50ec9dd418d4ca23ba86924790ef2835,0x8315106a21dc7fb194c68263503bda1dceba449,0x831a8892835,0x218d431a9c74229506a449,2,2,0x220d4449,0x8899,2,0x8835,0x8835,0x20e8a835]
private def tape6 : Array Nat := #[0x8835,0x20002835,0x8835,0x8835,0x203153ac8c72835,0x8835,2,2,2,2,0x80ef618d990514a873,2,0x2063a0e8a18b98e4aaa835,2,2,0x81d140012268d041a0906a639,2,2,2,0x8835,0x8835,2,2,2]
private def tape7 : Array Nat := #[0x825891441a08636657,2,2,0x2114c2299904320968436d,2,2,0x8835,0x8581058506a4caa47b,0x80caa0c5cb3e4511a083a2874531c967c8f2735,2,0x8899,2,2,0x2098a098a0c8234918a831531c8d0caaa1954892835,2,0x20e8a835,2,2,0x20ef2651,2,0x80048cae899,2,2,0x8835]
private def tape8 : Array Nat := #[0x81a1906a639,2,2,0x218d4759075922b4b3a655,0x21d641ad07fb3bd8eb22cf859f1dd489a837,2,0x8837,2,2,2,0x8837106e44d,0x220dc759,0x8235046a835,2,0x8555089a655,2,0x841b9554655,0x86531d6443c83ba994ceb27f90eb221e423a9d64ff21a9,0x8063a3ac967c8ad41b99542aa855541a8caa479,2,0x200092ae8f1a20f041e837,2,2,0x85550b3e655]
private def tape9 : Array Nat := #[2,0x2106e3ac9fe41d6506e655,0x87f9106e555,0x823b9ddc11dceee653,0x208373289fe41d6506e6550e3a20dcff2551,0x87591fe4835,0x2214445a906e44d0456a0dc89a791,0x220dc0d1c75941b822d4aba41b9fe4896655,0x2106e7f9,2,2,2,0x2116a655116a3c8906e551,0x822d4caa20dcaa27f9,2,2,2,2,2,2,2,2,2,2]
private def tape10 : Array Nat := #[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
private def tape11 : Array Nat := #[2,2,0x2112a27096fc349,0x2112a27096fc349,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
private def tape12 : Array Nat := #[2,2,0x201d903b222ca0d4116506a36d3fe9ee488d,2,2,2,2,0x2068d1954ca26350e5231922341ce447d04a539c865104529e348fa4a523d955488d31a8c5431a8446967462a3289de411d43bc9ca4b3a167418c87752ce98e425284a51dd4ef22aa994462a71d,2,0x806366910c54ef659d0ef6229447504752be83da69106a427e9c74b3e167c0d48b3e475346859f1a3511a835,0x81dec89234115541a4994c0f881a182cf8d1c89257d38e83a483e24490e121a4868a2249c74ca6835,0x82529c7488d04fd0eea88d252886538e888d00054468d147753288d04240862a219511a3bf906a55103bc92a400a12940d144a925281cf494a1ad031939e801477f2ab9dec6821dec3bd8c54aa283d,2,2,0x203152518764631,0x2035280f11f43a6954c57d,2,0x211e488d01a918c98d401b51b898dc68a0c6400a4468639000a8372234aaa34109020d481b500141a918a8346914431506a506a446954431a8318801a38e8c6a3711a08319801a81111d41a92a8a0f4865,2,0x81a087840d043c27b9068200503c2449000a0f091e45a311d400882248014efa4468551155c00143ba001477d2234aae3152ac831d0efa018f914a77f2a88265063a77f079509a723077400a6352234cae34b0002912477504468014c6a5551a581a09db488d01dd4468014475111a18c831d18d488d2aa8d2d06a78d,2,2,0x2106a06e61af41e883d1c740d6911a6352a895544468e3a1de507a0d1a080f3839cf4eea22343baa0dc89e20dd0ca111a4510d69c743bc835a83d18d438e873d41e863931a8e74aa2653,0x216742ce907a80d0bb2035247b44683bd91ec86538e82279dece5216140d4873d0ab20e74e7a3412c08eca0d891ed07a635]
private def tape13 : Array Nat := #[0x80d6a0f423a88010b0a6392aa871d41e9de420f4ef21c741cf4b0283d06b4aaa635,0x204469c24aaa6310e3a22341a91c74aaa1c7ce166350c62705,2,0x20c6c00241c74636446a0d400582294c6e8390c6c88d41a8c548b2779000a18d8ef2651,2,0x20635228846a08d4c72835,0x20016261a234002d00271d0c7201c84c3062a77918ea0f41ad,0x8446846a08d400d4248e42835,0x800ec01283722341de473a01ca0f4865,2,2,0x888d089a1b9844d005841a83d,0x217640090ff2865001241ea0342194e3a0c74e5206bc18e87291069cf507a635106a000780ec016837036d27e8c548f20c5511a001a18aa00427e83152eca0d46390c7220d50ca88d2aa818a9de43bc862a39d002507a031538e818a9de507a479086538e877941e9554c6a653,2,2,2,2,2,2,0x2089e88d00124469c74168c2d18c7489e113c5a13be841a83d,2,2,0x20ca2203489e57d10e221dc80d1a09674229c1ad1fe48710f4a6310ab23fe868210e27fb043888994069fec6823fe955458122795f503a77d,0x2101a57905d906e231106e20d4a0d418c506a18c43b22ec95fd03a71d04811c34eb2062a57f41a903e22688b2551]
private def tape14 : Array Nat := #[0x206b421c4cf221c4438a29c7f9212498636d0453967c6da0d69ddc0db4e3a130d092839,2,2,0x87a7,0x20b3a81d,2,2,0x887103dd9ba4f4e55720341eec6de7f911d4226800a114e7350f4e3fc913435a311080d43888a706b48710d1462a0c54ff2226820344069fec8a205a54068ff681d2ce8c44afa551,2,0x844d,2,2,0x818d507620ec8ea0ef218d477923ca0ed14a631,0x832883fda03503a03153fda034aa259d,2,0x216740c728a540880d141a9068a0d4801514a63918a80028d1c1a38c5443a914a8112cf888d111a000a1a38c6514a315212431e800518a96750e2311031c9cd410263151068e72004a29487101964e0a20d062e382916408342aa802400588b231544685550cb28a5382909287140e9dd440e80090834afa16140058659106902643a8c54eee6511a288710811111a0250967d14a7a53829dd435204a145290220e0e4a12cf86a50e2315114a1554002914e2aaa1c4705087738287052ab855543885554248d1ceea34108710c6477715543520e6a000a59f452a0448711c1443b88113bb8ab220450e23471a0994422a9134622553,2,0x881d,2,0x2106a0c7434909827fb2a8a07421c4ff6101a001ce3a09828a506325613fd8d041a48ff60d247fb002954503a315,0x21554635,2,0x87fb10e220ec7fb203487132883fd9674aa281d,0x20ca210721304ff64069674aa281d]
private def tape15 : Array Nat := #[0x2107681d,0x87fb001418c894a343,0x80ff200691d423a8d3514a0675318a2950e271d,0x8845,0x8845094a129508a44f,0x877513f441589fa899,0x838e90e2725,0x208a639d,0x81b1,2,0x21944194cef2845,0x2108a311,2,0x2094231504261ba91d4871,0x221644a5,0x847508ea845,2,0x83bc8352475035206a508a06a442286c489e4a5,2,0x847508ea845,0x8873094a44d,0x881d,2,0x8845]
private def tape16 : Array Nat := #[2,0x81a90b021de508a44f,0x221c4779,0x823aa0745d908ea2eca11444f,0x83bca11406a41b103520d881b12ce9de494a44f,0x844f,0x2113c0479433a29463142c83410727452960489e899,2,0x83410475113c682835,2,0x887110e25d90bb28a5,0x8845,0x870b20342a88c6270d,0x85d908353ad8afe1a9038786a4ef284503524a510e244f,0x20e921d2517218dcca63410ca674d,0x81b88f1a895083b3c69d24402883b077741d9d34e92653,2,0x206551b8a204839,2,2,2,0x2107620ec89a749,0x220ec74d,0x88391072235]
private def tape17 : Array Nat := #[2,2,2,0x845d9564345032991e50767fd,2,0x201bb908241c862e117620d38e9944eee4c1,0x20d2411346de321031ea0ece9278d,2,2,0x21076749068a1d24f1a41c845c956441d9d248f63298d0474d,2,0x83c68d143a68eee83b,2,0x847b0e9a6530ca6775,0x820ecf1a1ddcca6555117622546713bb83c68dc4aaa5bd0f1a0dcc78d0088e9222ec7773299072551,0x2063a78d112a2254c7a20147491d34ca6551,0x844d0371226a2e419cc45d90b278d0f1a10b278d1ba8c7419748071e346ea0dd517244d1d34eee83b,0x222a4345068a68d063a42e81e106bf1a58eca1ef43c234719c43389e343a482d086b444a800a0088d2c68e4493bba0ec74d,0x21076775,2,2,0x8347,0x82d491d410725a1107255131a88ea765,0x21dd441c8b8220e45bd10722e09ef4001c3ba000e1dd0b7e0ee804507623c8c548ee635]
private def tape18 : Array Nat := #[0x863920e4475,0x83a6a0ec6530e9a551,0x81d3434541d9544651,0x881111fc23f967472108fa432a29443288653bc913484d081116748fa11f4865426847d212514a16741a91c241c2c3858b0259d06a4e5263510ca394a29445286c4e420c6a3d4836218d514a72906a489a705,0x833a913418d4e428a5023a8c6a84d226884d19d46352aa9ff4213502204529ca4aaa72105572294635394913484d2194c62705,0x20b020db4e3e6350f4e3768aaa06a2875319819644528d4468a2aa9c24c6a705,2,0x200120024ca2229435a21348390c54ffa062a7fd18c91640c4c7fd18c80059e046530c5c1ad0c648b25dd,2,0x83829ffc44d,0x831d026518e8265229509271d04ca839,2,0x21a448a50c64129509a707,2,2,0x8475063a65107290c64b3a167462a167432c86322ce8c54c6a43283948c54ca2721098218d43152144fca13048652294ca2849,2,0x221343189c1443282538c6a84d063521348f23150012240862a129d09a33a8c6a4329554ffa20448a50c643ff8c541c2423c8319094a709328955c4328009035a557394a29462a42698c4e0a31d,0x8328914a213472122945511a19c74033a8c64e425511a19ca47650aa2839,2,2,0x2203422496942b085512aa8b4e1204224955c5a7406a1d42aa82ab902665940680f090ee31510ee0f098c4167501a0ac60b3e57d43a893a63118a9e9c9461d9,0x80c7d14e229c4ca2d08c54229c01244d,2]
private def tape19 : Array Nat := #[0x819dc84d078463518a8170c6da6910c548a52134aa27fd0b86449,2,0x84491554192488d26080f40c7c394818f8efe7212248d04f220c7c114a31f0c54e4213298d4aaa71d04491554e3a84d0aaa1e4455538e909a865,2,0x811d4f1a74d03a6800922c8e6a5d9229489a432800250760d689864591c8509a71d055d41c8e9a107a06a4e9a839226914a581,2,2,0x8317000a651076418b80048014ca20ca618b8024e3a194471d0eca0e48a5,2,0x88a50839226914a31d114a71d,0x8229463a107a63d22950724c1,0x883911348a500048db4839226914a31d114a71d,0x20efa721,2,2,2,0x20c84839001641c9134226a2943fc914a71d114a20d,0x81d3465106b507a11ec1164642001247b116462a5d908b20c540123bf98d426184c11dfcc6a84d38ea1d42ec8c6a18d50ca8a5,0x2114a721114a68d,0x82c288a543b9fe410ea3190028d1c22481ed27e914a653,0x20002916ccaa20f474d000a65541c9df41a34772000a34141e8e9a555107a5510aaa8a5,2,2,0x22294063e00542688fa3fc995400123a69e348b28390b123fc84c5452858941c91340c7c00a4278ff222950ca71d]
private def tape20 : Array Nat := #[2,2,2,2,2,2,0x8371,2,2,2,2,2,2,2,0x211d40c6462a1554ff2651048106da31518c83193289c840e3a39d260907218d462a0d22635073a71d0319115a18c98f48a531a8c54fca109a32a98d4047d3c692b432c9e4438e8c64c6a315229431e8063e63d33a91fc62a18c9f9cca2849,2,2,0x20c5422944529a34039114a084d1b6877434d43a8c54b3a7f9,0x80028b0a18d444906321a91a3914a229444913f4ca67f9,0x8653,2,2,2,2]
private def tape21 : Array Nat := #[0x81e106964469124000a23c8d2cca255500053fc81fe4892002877400143ba8a532b8229511a6570f0831500052ac80052248005452879122341e44ca22294479018b91e4ff24c10028d34aaa5a11a59e341a5808494469fe400a34b3c691d4044900282248014f2234b42688a50784865114a22943c243298d484d034f11d484d08a53c884ca1e450ca6352aa88651e447211a08d2cab271d,2,2,0x857d0d1441a8452a0d468a22643768d1501e7f9,0x88351dec1dd418d4eee63120f513280f,2,0x880f,2,2,0x220d42e085c1432804329734f027ff0074ca67a520f513280f,2,2,2,0x8345229477b068a80f,0x823d8ef61a9,2,0x2229480f,2,2,2,2,2,0x832a82c086a4ef247b,2]
private def tape22 : Array Nat := #[0x88990203cca68a541a9134635,2,0x204469e9513280f,2,2,2,2,2,2,2,0x20aa68a5,0x21132553,2,2,0x2114a551,2,0x88350aa680f,2,0x21a9406a4b02228821a406c48a53949e643525811144d4a395,0x8721,0x203621e643cc86c40be20d88e748a67230e3a7a53958d4a555,0x2114a21a47a50f4a551390955428490ca114a1a924e84529c84ef6775,2,0x213f4705]
private def tape23 : Array Nat := #[2,0x8875,0x215ec6a521a403626a52c28af221346a50d4a0d89ba494e729068a06a5395914489e581,2,0x8479,0x2094a39499643948f4a1ca47a52288e6a145439a8c943548dd26590d486a51214aaa311,2,0x81a486773c881dd463655732b8451043299dc69219dc5a318d9e44219431b3d387750c64aae657452889a31d,2,0x20f4a084f0f321b122999640d69e9489e1a900d89e9435a311,0x2160439487a52c086221a9,0x845308ea394863d114514e88d,0x21dd45550d4a0be21b13748009114a6a51214aaa729018f929c6a51ca82f89e640eca5f1252a1a43909a94e5607210d8a294eee1ddd0920d4a4528005032706c4f4a2294d4a4a539586b4aaa581,0x85d9,0x80029a9400297c420346a9394913435283950d040d880d896450d2212442486c4e466a5084f32a865539080d9a29486501b11ca825286f514a7293529e6435288811a4914489e581,2,0x82f882cea29400a5d90362114a6a51a483560d4a00053cc869265522886a489e659000a0d581ab32c8345113cac2479,0x200ed817c400e47b1a4a294d4a4511cd423c81a091e4fda06c46a51cd43528e6a1bd39484791ca4cb244d03529e648a2581,0x2039aa294d4a17c4bb223c9c844348e526590f32581,0x8228835231103626e9,0x206a435283626e9,2,0x220448a5102242681b14528d4445288a51a2890a062a036218a95fc77f1a883152c083948c541ca462a1b11dfc5813bd88654268d240c5418a960c7293bc8721432a29431938e98d4109a6750e5238f8b023450cea86531a8426832aa13468a58123c81c8509a4528d4443a8315062a84d3be886545288652c08109a31523d9e3423ca1dc23d8f1a2c090ee34538f98d4ff2777,2]
private def tape24 : Array Nat := #[0x21dd443a81e5000a7792294eea1dd000a10ea1dd03ba84d3fc8eea452a12400f43621a8914a03be7910d241a4a2948f603510d24caa87541c803d2294eea581,2,2,0x206821db03b688d05a10ed8f4a22940d8876c0ac23d486c43b67793ba85610d0433a8682721076473a01db3fc87f92d080ed914a7e53baa0fc0d8914a01c748aa446a2bc2194e3a7752d4914a6750ed8e7509278d03b603b683d078d1ce81b1085311650ea84941f82c4a1d40ec8e94e3a3493fc80077400a1b13bc9e04b4a076469206c473a03b23490e748a54249f94eea06c41dd00d88cee2ac8b4e39d0cee2d3839d38ea124f2278d1e94b3a451,2,0x87f906c431d04550d895543710f2206c4076ccb23d2862a0d883d381b8915c1b8876ccb247905c123c863a1b14259e4473a08240ab64c50e3a26286c406c498a7751ca867706c47751314f220e3a3baa14400e4eea79118e9954aae78d073a1dd40d89de41dd4f52209039504c10ac6158c00a1b10ec9dd431d3cc9954aae721,2,2,0x206c40c54191432518a800542686c435a0c5514a78d031a9704f1a36d08a519140d6914a4533c681a90c6a21d48a50d49e346da455,2,2,2,2,0x2213c18e9dd406b4efa1dfc8654278eea319,2,2,0x2036242488b27fb0875114a585390872122943849c14ff6579,0x80d0cf1e1a4a0f43be86ac18a83154268865452884d2ab80db507a3433c781a28c4477d0155462a155444684269674426a23462210ca31145299550761ab3bb9e346924a50e524268865114a2294d4a229493a0e428a54328d2c1e9c8a52194ff21fe4efa114a86531b9ddc4078d4a3bb9ca435271d,0x81e0c6821c8450124ea1d40a0272124e9dd43baa2941e0d14a24e824e849d4529404362779,2,0x8064a12445280c90192452a2e500201923c6a2747e53c998d4213d10208a54409e4cc6a835,0x84008aa21f94f266350c6a0c911021ce44c508813c99544c6a835,2,0x21c7410020c938e967410b20c938e871d228822ece3a0c93f39e4c31e8aa20f1a55118f4f266350e92835]
private def tape25 : Array Nat := #[2,2,2,2,2,2,2,2,0x21c9445c844c98d4eea4c110727fd044c9d2510222e418d48994568db4eea315113612b4e9212b4e4a11d441c9d24446888d31ea26422e511a19d48fe22348b918c83192164216463247f018c9d24216463233a91fcc6a88144d8c54eee651,2,2,0x2035221641a931ca2043a4a26422048990d491d459f,0x80c6a65939296143be9ce43a4a264555,2,2,2,0x211d47ad,0x81a48e92653,0x22204223422b45552a98d1462a803,2,0x21c940029aa408ad1a28d251062ac88ad1684686069642e8aae71d41f9ddc44188ad244848922b507e475062a220cb4203152d19d245bd41f81e3469274908921d2515a2234220ce92349111a1d246925593bba0fc2ac86920b7a85b0c6477741f9d44aae63d10ba456848923a8eea22b40c54eea83f0456968caa223a910241f8d24e3e653,0x855108ad40e8bb200148b2449,0x2194c0d24aaa107e89d018e8c5513a5bd03a7a2740de513a1a49ddd07e2ac955cc7a1dd43493298e925a1,0x841f91d42de883f16f513a227444e8692777107e559089d41f883f2ac8784aae63d083f23a994c749]
private def tape26 : Array Nat := #[0x20aba44c98d400290b644c9944777,0x83bba0041a083414009574000a89d400889d1c7444ea00435a651,2,0x83aea27483901a2a27511a655113a71d,0x82c484568b127490f1a89d42ca0044568f1e883,0x2190488311068ad117222b51063152274775,0x208d411a98d408d4f1a839046a899,0x20c7c859,0x86730e9220fcb1275d,0x211060d4806a4eee1ddcb1288142d9d24216ce921d2435288d,0x883911021069e340044aba041200941e841a0834f1a899,0x83ba862e63500ca64c118a98d46ea0e4a18a93042074401994c62a77507ad06e220d020d40e88013299dd431738e98d510231d,2,2,0x80c6a65318a9dd41e3483d0cea3c6907a89d194c62a4c1,0x20eee3a48986651,2,2,0x820d216c3c6907a1ddc883110685944da2e420fc00922b467531e831d3c6a274190863a22640024f1e45c99c513e227d07a19d50b63a49106589,2,2,0x80ffa40f930489a72508a21144e4a59d,2,0x871d]
private def tape27 : Array Nat := #[2,0x8635,0x855b0eaa44d0eaa59d,0x8635,0x2154438391d423a8aa244d,2,2,2,2,0x21554651,0x83ba8e4a1c9423c8ca60ca672538e87252a891dcaaa59d,2,0x87fd18d41dd48ee31a8aa265301a9035a44932987fd23a8c6a311062259d,0x83770eee2234ca6579,2,0x80d49674555,0x80c74eea392831b1c94ab281d0c6a18d4eaa0c6c65304791c94ca271d0ca639286533aa95448ee555,2,0x21d543aa8e4a775,2,2,0x800904ca32a913c5a1,0x206867550c643aa8e4a1c9463271d,0x22234725]
private def tape28 : Array Nat := #[0x80da9c7418dce4a0ca23a48188a284caa0c6431144d9c74af2849,2,2,2,2,0x81e4435a32b9092651,0x8657035a835,0x864112fa2c68aa2154464141b878d0c8283721c436e3110aa218985510c4d132849,2,2,0x2042586a24590ca28a54388ff2631,0x2226442c818a9de457901b12194af284d16051327e5,0x211d406d4f225810b02849,0x819388f265111d423c8475329865319295e4581,0x8849,0x81ad,0x82588d040d6907a00da2589124ff204328eea18991440368f227f90d687f918d8c74f1a655,0x201b4657,2,0x2229418f506e5a1,0x8424911a581,2,0x20414a234e3a11d471d4528446847539295e4392a2650921b5,0x865711e45810b02849]
private def tape29 : Array Nat := #[2,2,0x22124109a7590f221b519540da84528ca20a144ca124f1a581,0x2114a7a5047d39281ce914a01428a7424a235132871,0x8725,2,2,2,0x81ad059f1b6835a4269c840d6884d1b6888d1c7459d1bca0e40de835a1a34c7a635059d1c74721426835a06b40d69c84130cffa0de48650e744c3440835a0ffa0440969c8872618ffa80d4258db41ad035a84d390967d0760eea63d037a8390c7a41c86b4c6a7fb,0x834683523a691021d3435a1c844408e74e3a555,0x84409c84167cd1a20e4eee39d,0x8639068206a43411cf4982477,2,2,0x20e4223da0a4088f3a68d04ffa3908073a7232ce9ff48a20e427f91a298d43bf87210c622134e428292aa994c1b1,0x873d0ab61a481b50d491ec1b1,0x8881023d910259d3c691443450f1a44086a41a29d3406a4e9a6530ca61b1,0x884d03fd9ea48812278e42635,0x8086441a59d20e431f020d176509a7210e0e07052d2883510218f86312134e42775,0x220e441c98d40f1e83931a8c7c721220418d463e18c4e42775,0x20eee5910aba0824c7a8810ffa77901329ff509271d00092ae82c895742c2882410498f4e9a839,0x831a82350f1a00d41c9102849,0x21c84219c57d38e8c74219cafa15f463e03f297950ce2bea23431f106831f390982477903771c741ffc9860c5c442843299d43173fe9ea4e3a88d0319000944695f437518a9c848f2653088d0e4a4468c649860c7c62e06ee18b80dd441a88d0c7c31738e93040dcc1b981e10dcc88d39295e462a01bb8cb600b44688341068c7c18f8c5ce3a06e620d0c7c3173909fe4ca2777,0x883910723210b120024589240841a78d]
private def tape30 : Array Nat := #[0x821906da020d18a80245d94269c84031511a98c410ca204009063142780058c6631505890b12881318818c8440802c5892be98c462a84f23c9c84ca6775,0x20f5677d031f2ee9c8408ea21931882f291d401df443231941091d401686504326333d5863e17644750e0a18f90923fe9774e426530bca4328efa0ca677d23b863e18ec82103153bf99440048ca24590ca231f111a23a84268c7618f994cbba10ca124e42777,0x2016744ca6772d180994cb62d28ff688d05a10b42219441c88a65a12d299dd11a3c8995507e0e524329144eea315000902d299dd07e5891dd462a44d,2,2,2,2,0x21c84705,2,2,0x20c54849,2,0x211dc721045923b9774705084d22c8aaa45298d4865,0x840083c2341229423a95448650aa2721,2,2,0x2109a452835a551,2,2,0x884d109a0d68aaa15543da341084d1b881e12aa98d40f6847507b500208ea2ae83526913909544865,2,2,2,2]
private def tape31 : Array Nat := #[2,0x800508ae5010a021b10a028810a02661,2,2,2,2,2,0x8315,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0x2140433a83520c945010cea1a94269544813,0x200141df1c7403ba657002a12488d01b10d240d24b0a47b424911a2234f1a581]
private def tape32 : Array Nat := #[2,0x20fd43bc80051de4e7a83d000286c4efa260a234001439d39e91d431c911a71d03ca0c548ee22344469134e3a557,2,2,0x839d0b420ed81ce876cb4a83d156441e8caa111a039d0eca14507a34939a816a509683f22340d0473a5a12ce914422883b271d,2,0x208a244698d43bd877f2c0911a44d111a71d063a002888d035a00381ad3bfa0f4c72000e18ea0f42c09df462a18d42234c6a451058103ca2c086b48a21dfc25298dc0d680050e523bf9294c6e37102269604efa06e21b131c9144ef683d23a8035a3baa03cd1a00148a2475037a3469134188889a88d0c54e3a1a9,2,0x840780ee8d1a77f0c5473d0005000a4c100f284c300280053c6868218e9604e7a3153be86c507a01b1036265523ca0f4003863a3150f7268d062288d0f724512aa8e3a1a9,0x80d8a234002a0f477b0d1a0c5507a001473d2234ef6111a77520f4e3a311,2,2,2,2,2,2,2,2,0x2223480d116436d02be80d6914a36f0dcc71d4069c84c62579,0x20896112c35a88d02aa86ac06bc3564491134efe83d0692036a3410d488493bf911a4a70356035677d31c880d44680d59de43bc86b40d6877931a91e488d253994c044d41e98d494a475,0x827e9c7488d,0x83bc91e444682aa8c7288d3b2823c955488d27e907a71d,0x88650986635,0x821944550456a194b421b10f4e43c91448f2555]
private def tape33 : Array Nat := #[2,2,2,2,0x21cf43b28f4a072931c88651b686a4aa20d0445c9decaae88d,2,0x8651,2,0x206920389de4881,2,2,2,2,0x8635,2,2,2,0x88651e94319086518c954418c8e3a06321a904328c644511888e3a219471f0b3a3190d49124ef6557,2,0x80d4914422a84c50d881a9228990426180dc515a47908f276532888ea311,0x81e9ceca58100de4e7e3ac9ca421944a51bc96044569ded11a311,0x8002800150ca631446807ea007394a234c721d9,2,2]
private def tape34 : Array Nat := #[0x88ad063a1b11172062a8ad06c473a5c10362156511a223486502ad9dfd0ca2090432845c9dec98a79110ca55b0ab22094468e74caa557,2,0x81a2967c2cf86c40d1462a21ec06c48aa67509ca19dc0273a19436211f4cee8b52ce99546824510d4886510ca345102a1a923c9dec1304ef2555,0x845c83f50eca2344328ac265302c28ac265300287ea00de911a5871fa9ca468244d0585394839499d45850b0a0051fa845c88a60de8fd443296048810e7489e22e41b101db0d899d41ce88b906c4114473a6750eda204ef6635,0x80e5273f1d6511a5d90035a7291a8a2340e750ca4a51d64b3e115a0caa3152c083d3a2b458123ca194ef6635,0x80d693042618c7223b86a25d9,0x206a444686a216743520c6489a4fd,0x20801068250944682cf8952142511a72900d0c4fd19285510d04c7288d2aa8341254994ce16631,2,2,0x200142618eb236d0982379,2,2,2,2,2,0x81b10362729,0x81b78af20dbc44906e21b69134c627f9,0x88650aa2729,0x82ab9c940d687294468156435a1a907250d4a194aa67f9,2,0x8400888d06b4e0a709,2,2]
private def tape35 : Array Nat := #[0x844d0ff2635037a100244f08ee22786f4c62341,0x847506750cea86518a833a900243286b48ea7b9,0x880107b90b823dca194e0a0015002315069a0d350ca475,0x88b9,2,0x888d00d69544111a1ad1b898e4ff2631,2,2,2,0x87290f761b6885d3fd800522346330de4e521a9,2,0x88b9,2,0x20de41ad18e403ce6310d691340d686f288d06da318837a311111a345,2,0x2001439d003150d891fc4164469cb435a311,0x21a948b9,0x8035a44d1ca4afa3829a9411348fa8010f7231508011b688b94328e0a475,0x2219406ccd4a085f45d86cc451113462a70511d4801,0x8219457d1a083410637446800522340479446a03c8aa57f1a09ca4ffa068210ca4068d0517288d00050e562aca234ffa1ce960489e7f9,0x21c2c33ba19445c81a906750d49ca443284a12849124ff2311,0x2117206a40d4a00419d50ca1284a120f7288d3829124ff231101ad06da453223486545c8e0a551,0x22194705000501ad22aa234c6201ad3dda19443288650d69c1489a1a9,2]
private def tape36 : Array Nat := #[0x880d,0x206ac729,0x8551077b2a8850939486a41ded0ca557,2,2,0x8005162488d,2,2,2,2,2,0x8779,0x20c72729,0x2035a63506a406d435a0d4865306b45532aa81ad22342aa86a4c6a7290e5244d,0x85a503948014b4a581,0x21124865,2,2,0x2223422e511a45108a2699,0x2031e96a48ea45310ca18e443288652d48c72475229800518e4ef288d,0x822996740de480f1b6911a311,0x206b41554ef63948412311,2,0x21ca42aa818b9554e5277b04a54328e5221947293bd88651ca4aaa88d]
private def tape37 : Array Nat := #[2,2,0x202ce8ef60ec9ca432e81e7130cb3e44d31c88f21dec3171cf400150ca2194ef61dece521ca409864a71ca51721dd22698e511a651,0x8351047922698e477910ca39e88650351394872918a9134c7288d,0x840691dc35106a289d,0x8729,0x22234341101a70b,0x2101a88d,0x847908f67410e8259d,0x2073a779,0x20741156481f1ce88951d048a259d,0x2074108a6114ce8247907411888db41b69e0435259d039d3a09de4345,0x800288a239d01dd3a0912a3110e821d04362557,0x81d0473a779,2,2,0x819cc02286c4b120f0647b098683f2cfa274749,0x2130471d,0x822e5002749,0x889d1d2441e883f44e8ca61304e924790f72589,0x841f8d148b90e92117241e9d2500206b474944e86a463d,0x8803,0x222e441f956411543211ee513a1b1078d3dc833982ad811436283f44e9144749,0x871d]
private def tape38 : Array Nat := #[0x889d1002749,0x883f0f063ba8c4438e9d240d6823c86c40c8c36223c8c4513a63d,0x2197483d11443dc8cba1ee507a1b10f720c540c8c36223ca0fd13a311,0x207b903621ddcce65a941fa274749,2,0x8315,2,0x205d92104e3a345,0x20e3a0e3a1c75082779224a034551,0x8555,0x880d,0x220f42279c74063338e86f489a341,2,2,2,0x204a518aa034551,2,0x20c5432998d440e8c66081f0db4c7a65318a9c745d9,0x2068e1c750822104d1a06a40d1a5d9210468a0d49c7462a80d,0x20001469222484491a2994ce3a57d,0x8779,0x20341081d3469544c6271d,0x2081f0d0436280d,0x20e3a84105d938e88410d48db458106da4209a3421044209c744208c5501a311]
private def tape39 : Array Nat := #[0x81b10caa557,0x2073a59f041271d,0x85d9,0x20d0c349068678f,0x831504a54068d04551,2,2,2,2,2,0x872d,0x802eca1e459d3969c3c68a81d,0x81a886b4212432986e658509fa1a8a0e40dcc6531dc8351426a204c62579,0x203521ad01ad220c62a551,0x222042204b0a47b08750ee909a849,0x821e489a22c831e88af18e489a88141d898281d08ea341,2,0x2035281d089a635,0x2023a9544e5a555,2,2,0x20bb273521e41b780050c650f265901404e5a4a11b6884908b236d06da7352ec994c0cb247b396967418a8001431932c8c54e5a6350aaa1554e5a055540e83879cd4e5a0e6e4a71944348a12470d43c8db4b3e475,0x839a8e5a1a90e5a34901a91cd50f21a4443c9cd468a59f068a70d0d1a2cf868d06920d4a1e4140468a0e6a8490e6a345346967ce5a475,0x8585000a19651021df4e7287508923be83190d48e6a34704408c64352555000a1a38892041c91023491a39df49fa653]
private def tape40 : Array Nat := #[0x20dcc7a71e04116a0dcc03a9e9c77d28092750ea883,0x21124396843c969503a0d2206f4879115a4fd39a9cb4b3e551,0x2076c39d212421246921e94b3a451,2,0x2001472d031540e8aaa0aaa08f655539686c4c6a311,0x20b3a81d,2,0x211dc34b08ea1a5a204002910200141a5a204aaa635,2,0x863107cb1a4507236d11020c44188a20c22b98f48a611341a9114c6da81d0e6a428915a21448ad226839a87640eca2b40eca1451061a44428915a1a4435238105db22b41fd86a470222b4d228831b6862259f,2,2,2,2,0x844a908257d,0x2210418c406a4c628410d695fc420912c551,2,2,0x81b110822aa9c74420884118a84208d048ea44d,2,2,2,2,2]
private def tape41 : Array Nat := #[0x840e8c6671d020746de80138e8c546350c625d9,2,0x2108222580d69a348412a889fa631,2,0x81ad1082035a2bfa1043520afe1a944a913458106330c5423aa10435a311,2,0x20e74420841271d,0x8315,0x21082210462a551,2,0x2210432510822bf8d140d481a9420912c21041a3834742091d468d2be834695f4352551,2,0x203191a08c54551,2,2,2,2,2,2,0x20692799,2,0x810ba32aa16447918a8c6431a862a4a9,0x21e44741,0x80c646ee85103193b3915a1b6994c317]
private def tape42 : Array Nat := #[2,2,2,2,2,2,0x21d045851e44039,2,2,2,0x85511d042a88e8231500762a885510aa274118a9e443a087911a487911d0422547413c88d24892557,0x81d04aae3150aa2094a5513a083a0929462a779,2,2,2,2,0x80ab6338a2ec83d0d6994410022234400956c35a200517259d32892945bd075d15642aca294068212c514a8812ce9294ca222044529294167c6513bc91020c7245296746512529564f22835,0x208a203a889a655109a22940750452835e44d3c99144caa8350ef603a801d494a55500753bc803a95547790da9eec89532b87910f221ad25484a9226a0e441e80ea20f489a849,0x8657106a849,0x206bc83d107a1a90caa044a8e827392638f2a07506ac32a9554b42168515a839107244d0d2208a255505512aa86acef622682d080752ab83567413c980d59e4d12a835,2,2,2,2]
private def tape43 : Array Nat := #[2,2,2,0x80c6418c801488d3bc9dd40aaa7791b88282888d001468a77905050014ef25553ba8d0400283da3ba954400143451ddc682651,0x8083cc6a7e9082931a913418d506a106a5530735083c55318a8dc40dc441a06e6432841e3452ce98d4af2777057f0aae20f23d820d3fc859f0b3e7f920d410ca23d8834b123a68107820f31c96743ba91ec8353fc8c5415fc7f93ba954cc6e01fecc6a3713ba9c7489a653,2,2,0x8861088d252907207840e521ed23c8c543f49dd41fa4eea0fd277518e9294e3a55104469294839062a71d11a831508d4c7201a69a941e5063a82b3ac831910ca4490028a0a3f48ef6341088d2528415911a20ac88d002800541c8d04e3e0692111a7a52528446862a34938f831541c955438f84a504b1252800a41c9c7cab23413bd9ddcaa6651,2,0x883505d920e506a451,0x2111a3b2888d18c8e3a41c818e911a77920e43bc9c7431932882194ef2651031b9de4632328a1e4eea59d,0x8829088d252907207a53ba894a86138e95442a98ef2651,0x20014002a0e488d088d430800518a831541c9ddc41c84a54468d040c548613fc8005156468271d,0x83188d3487121941ff50ce4469072069a88d07f91a6a194e3a475,2,2,2,2,2,0x220d432890260ca2409956506a553,0x80d48b3a80d02408a0a80d27e8d140d48902871062a1a3a26c0d4890283504a138282d2a26d01a2184005155c4308ca27f9050532988610014aaa87120d40028aae383a26c3fd8101a8a121c513270707f9000e4069c1513255720d4ca64098d14682553,0x82ce86a473521c421c4e0e3288c6a553,2,2]
private def tape44 : Array Nat := #[0x82aa871f055738e8d2cb4678d,2,0x8835,0x80d0506a559,0x8835,2,0x201a081a93489e34b027e5,2,2,0x21f943a4844d2ab85811954fca801,0x84468c6a4750446909218c98d4aaa6511a443ba863220f5092063e7e5083d3498aaa20f46320c94ff27773288c54835063242488493bb869107933bb9944c6a1ddc63506910c64b3a0c7c3c98632777063284932898f462a71d,0x841e81634b1284b0834f1a837,0x883d16742234400955c626449,0x21d2416746220d4954406b4b3e3a4871d1944fca078d18a955c7e50fca775074944684750eee3151d24aae10064a504c11006653252818d911e6913bb8caa5573f29c74626449,0x80ec258106a4f1a7e5,0x20ce247b1d643ac8d221a9023d9944ab27f9,0x2107e8490559223c68e41e84c532a85594249e3441e8fca062a86510e221c4d221a4507a0d244790d0462a7e51dd4f1a555062a026291d4c6a38e809024792569e4462a78d252826291d478f0c6400125a33c68e3a0ef4ca631520f509255108653c6878d1a4907a0ec23bb9e34414874d10e241e883f129476121c46921b88d1ceee7913f29124749,0x20caa7e5,0x20e9241e81a29e341d8494a001474d06e23473bb9e44fca449,0x838e83193288eea555,0x818c8e92551,0x8167ceee78d107e2284f1a33a9624749008b241f8d2459f21c45593bba2842629954f1a7e5,0x201cad0ce759203d07a2ae82ae9f950e22124e3a41a9564101a0029a3511a20d4ff2343,0x20803252909271d]
private def tape45 : Array Nat := #[0x201a90d8914e0c82555229c73a635,0x20779194c73a641,2,0x2020446da4539304ca6155c65118cc8110c6611dd0224c1392834111e48130ef239d31aa2641b1,0x218d408a6779229c73a881,2,0x20aaa88102ad9dec89e635,2,0x220d48a521c4849083518a820d20d486122c8116506a11648351068c5514a2184835031941aa294aae11650e200120024e0a45915f422c845908b242486594528834e0a8713ba8446a1c411648a51a29ddcca2553,0x81bb863244695e42044afe0c7c204cafe20d31a80c7c20d105257b45298d4fd206e26350c6a0c6a3150865106831706e231d31a976514a57908651069544eee71d10ca1078b3e41a82c5841e7790c7c8a71fe4eea2234319021942bf9fe4432883caf218ba23514a041aa194082910695e45dd3c09fec1d3cff64774528c74c6e71d111a18c88a720d4c6e10ca3172ec9ddcaa6653,0x20b4a65521d404ca8a511f5102835168432a8b42775,0x887508610d4a7fb2cf839d00d89dec55b3bb955cca21944328a2950ea1a9,0x82ab828e9dec24e955d07a829,0x888d194444686260c44ca2861,0x2229403e514a835,2,0x203c2252863a21d4219c3150824eb24a503c27e93bca29403152aa8784ef60aae77b07fd3ac87593c6a0d494a777,0x20c643fd8ca24a5,0x8229462a8750b3e581,0x81a903620d442ac86a4b02555,0x219441a885590d4859d1dec0d488b22ce80d49564ef639d0d44ca2581,2,0x211341ca4252913435a41a877743aa1cc1a9,0x80ef20f90f4a6590d69fe43fc83d29fe463a655]
private def tape46 : Array Nat := #[2,2,2,0x20d74811223410523f49c1435a7fb0ff6581,0x2036607fd0d48e743512c081ff473a3952ce81b101a891e4cf606d455b0ab678d0d49604ef6579,0x20774414862e338818b9de47520d881b122948613f4808b27e92618ef603950229fa494a23e88612c0a1d4b3e651,0x82ac80029ca46827f90ab20ab28a50028ff644f,2,0x211f41ce967432c811e48fa39508f201144791fa9294ab600e543622f092950c28a5156cb0277b,0x8453960408f61b13bd888d2ec83ffa234b027a5,2,0x20e528291fe43d287293fc994c32986a4194c63244d,2,2,0x836d,2,0x2094231509423fe88ea7f905a5203462a871,2,0x80d3c8aa23a87a711dcff688d,0x87a7,2,2,2,0x87fb0ff6551]
private def tape47 : Array Nat := #[2,2,0x2105683510ca00288aa20d46da88d0781318820ac9868a51e9c6da7fb,0x82c080e1506a5810d49e9420d514a082941a88354469e94b0231108a72c08f4a7fb,0x8432800a639023ba04423a960514a31106220001502645731893043113f49fec31c90ca451,0x210ca7e906b483507e9098686509861ad1c1511a7fb,2,0x877908f2653,0x863121c40028c627f9,2,0x210ea77b11e4653,0x841a8bb28a5,0x81c2506a1ca4bb28a5,0x2057f1e94ff66510446a004b3e1c14ff6551,0x8383906a130c77b06a40d4a29c0d4a0d46da7a507050d484c101ad38382619c1cb4a40086a4f4e7fb,2,0x81ad07592d08aa6749,2,0x80dc4b424790eb223c86e274904329d641ddd1367492ab907a655,2,2,2,2,2]
private def tape48 : Array Nat := #[0x88650d0419d43430d6831941e83ba86a433a8c6cf1a655,0x20caa59d,0x8899,0x222944530ca25a10c820c5464122986412d09d241e3cb4236d035a63d,0x2107a45103bb914cca6749,0x2045322a994c4c50e4a749,2,0x81a49954479,0x21d243a4859f1d24362655,0x8641,0x204793ac9d2455503ac96243c78ce23ac8d243ac914c59f0d683ac9144e92655,0x84791c9423c83412278e92635,0x847d,2,2,2,0x8899229468d,2,0x8057945ca2143928c64e3a31d002420e51722608117200b094a6753d4a144e3a653,2,2,0x217741e108a21df412950a24511a89c74459,0x210a25551a4470503ff8dbc1c1c7ff1b79774f52315,0x83488e9a42883489ffce0a0ffe36f074d1ffc6de5dd18a8ca27a9]
private def tape49 : Array Nat := #[0x87650c6444281df502288518c9c7418e818e9c9ce3a22b5172651,0x88b91a44651094a221d17222e4c6a551,0x81ad22ec5dd167444d,0x2001422ecd22112400a811,0x83d59ffc45c86910d0494a0d0400292041a09a44ffe315,0x80d1cffe4a50bba221cffe8b9,2,2,0x20aa2315,0x210ca1a28d0474d110a000a865204468221946510d04cb27ff04439ffc1d34e0a4088d141a29944cea44903451d343a69a44e0e1a44ffe1022691442874d21d43488e9a42898c41d343521a450227ff18a835a551,2,2,0x81d6514a0eb28a5155c62a77b20d4859,2,2,0x218c4351,0x221cc06b40d698d436a0d487591944aaa226865143a8ee42a88e9e22690ea859,2,2,2,2,0x842d885b40888a21a9,0x8216c1ce50b681111448ea20a462a1b1,2]
private def tape50 : Array Nat := #[2,0x21dec87500d89ded132114a77943b8077945288a541aa165132829226955442c80eb665b1a49e0cef611d4ca61dec2288ef68592278d04163469232c81a09dec89e635,0x217641de4bb28a51604479,0x88351d24871106a0de507a8a503553a490e218e43bd8e1247745286a25d9,2,0x206f25510bc22ab857d44688b238598c422c85530aa688f2044875385901a4fd09fa651,0x222942224bb20739444a1d4222489a835212439c84449ce48a52269a34114e7391b6a16c352475,2,2,2,2,2,2,2,2,2,0x81b8837303b24591774881087d08b237143ca0e509278d,0x2045d88bb11767bd3529e950920811352a124ca62a882a89ca4e3a5550ffe2124cea1d9432b85c1195463284907653ff832a8c646534249544aaa875,0x8212411d46534249ff4aa287510ea691,0x86a50d4a002a124352909203df97c48b93b286328493d28d2418c81a48c6517271d03dc8caa3b286327ff001434b0784cea018e917255f33b84493ff87ff0ffe44900296842ac807846320029ff4caa078c65533a8d25092875,0x2109204fd4089d94d4a68d,2,2,0x216948490d04240868238e9d9416850920c545a13b2a1d41204005424841c8c7a84943a954410a20f08b428752d2907216a4c6a4750b4a001423aa194d22000518a9694aa6721]
private def tape51 : Array Nat := #[0x88650006a124f1a2e0803ba00518a84ca65907991fec3fca12465532880039e347f9087510921dd3c69ee447918a9c8c8ee635,0x219543298c6a18d50ca0e526510e521cd49fa4790d4a24087291a346a542491d4aa2555,0x201ed1a28ca6077448107b458503da2c2a2e4167ce6a3471a195f4329886503da196432c80142248cb21ed3288d043298078473b22e4ef66533be86531a18d1c692639,2,2,2,0x85551df40e52765212ce6a212c7352ec91d439487a523d909263501d94b4233a91ecb020b4647b1d95096875,0x87290eca1b989860048f4a47b0f4a849012941b98f1e8b923d955cffa875,0x2212471d0691004876532a8009425a1d442480c74f1a765063e004a12d0ea475,2,0x83469d943b29a9423d811722ec9d94cb623d91dd0922d0955c1d9458100243b299543b2835a475041d9d9441c8d261a92d08cea47b00d4968c8f63b2a12caae875,0x86510ab21e94ff2635,0x85d9,0x222e431f11d41dfc8ee21919640864e520864e9a84900720ccd45d98ec43218f831d063b043245918e9ca439a818e443272922c91dd096653,0x20b1232b80058f321069e446572ce832ba194e3a1974839083410680106863e65533ca0ec3dc99dcb3a2653c8968d0ea315,2,2,0x831511d4319077b18e994418c839498dc21949021ce8c64b3a10ca59d06320c64b3a63518a87293289c84260862a0c540c6462a8a53f288652294ca2849,2,2,0x20d044a50c7a07848654529c8c102245292048ea43298dc42681e1390868a10921e11c8514a651,2,2,0x880d181a21d4c0d0d480d49c2501a315023a86a423a83527a501204b3a475229435280d3d495f419846e21c2501a32c865b02ac87a50d49c8412748a50d4996462a0892127435265108928a52ab95f42ab8cb60f7a452831524e9c241ea4ac6158514a24e955c0d49e94afa114c2c2996c1124aae57d1a0a03cc62553]
private def tape52 : Array Nat := #[2,2,0x204492a98352721,2,0x2114a3c891245550892432914a08921124e422652194f2204ca6352194aaa71d,2,2,2,2,0x8414a044865179440890ca0c5480d101e18a9052cbd10520c548b2811394994c407880f2194ca657d,2,2,2,2,0x86a507792d2a29c44d,2,2,2,2,2,2,2,2,2]
private def tape53 : Array Nat := #[0x210726510db419542204f4a34532896042ec883932a88391a291ec06c40d8a0e467906a247932a86791954221c8813c6867b41c869206c40d8a0e478d22991ec6821a9,2,0x8881,0x201ad32c83523ca889a839086532c9e34112435a0d0c1a18cb688d06b50720d04f1a319088d0cb21ad41c8f1a075,2,2,0x21e4464507ad0d8864518a81b122a883d01bc8c4431531c968cf2245309924408f2236d,0x22204440914c345,2,0x219e4440a054001462e3d681d9483918b86b4cae034686b502a18a995d102555,2,0x2018a91ec35a451,2,2,2,2,2,2,2,2,2,2,0x8867220444092b42529c84256911a03f292b462a88d2205076390871d062a4a512b438e841c831544083153a68c6c94a7931c84aaa777,2]
private def tape54 : Array Nat := #[2,2,2,0x88650efa22c8b1216243b216241d91a281e10d1c88d17640ec9164176445941c9624eee451,0x22204865110243292b4319095a1a084a718c9f9418c894a721041c888f3fc8692111a1a28cb2002929c63274d055b107631b252883912946920ab683b111e2ac82ada23507631b0d24001c1f94ab60028c6c6928812569e4c6820c64e42777,2,2,0x212045a1090238e9d34000a73d078471d23a886531c81e104813c698f4c6a55108ea0014aa6721,0x818aa13431e818a83153a69c8c8ee63516f4083d18a91dce9a839,0x2109a7210e42555,0x21df4169511a343068600141ed2cf8d141a198ec065b0f688651a180cb65850f695f4b3e34544684468d1434331d907a84d,0x8228835257d00051a081a9000a1a3912509e721,2,2,2,2,2,0x831922343bb88ea6351a4418f4319252877d0c7a3190efa4ad3bb8c540efe3193bb84894408c6a07e540f8eee18f431e91e4c6a59d18a83ba84753bc80c64ef277518a8c74e4271d,2,2,2,0x220e43a688392af80051d34078494a55f44095643908ab200140029c845593fe9c740c6400a25284a542680051a3471d2234ffa00053a69574ff2343,0x820f4e4a22c84469c94ff67fd03189ffc1a791d511a07253ff869e47543281a79ffc318a2043ff98f4e4271d,2]
private def tape55 : Array Nat := #[2,0x84811d34000a73d078471d23a886531c81e10014001490263d31a954431e88ea721,0x87750eea63d10ca03194329f943153baa1340068b8209948ee062a3a691dcc7a635,0x2213439082134e9a72120e4c6255110722134e42475,0x84269554390800a10ca47920e418e484d3a69c84c62551107209022cf8c74240a134e42475,0x207ff38888810d48c540d4868a06a47214268002967c0c54b3a1a911442d3859d0d498cc08292ce86a4c6601ed32d8eec4511a2a134ffe57d11060ffe19dc0052aa859d0d495f42ab83520aaa155d09a3410aaa345084d18a86a49420d040b4e3431a3865b128459d0d480050d1c89284f3ff9c84c62553,2,2,2,0x82d08168435a2288d046361e94cae31d,0x80d486d409ca3d2849d4149ca435a57d06820d0435a0d041ad3fc994c3948ca644d,0x201a90d887292be8b3a226903a34107f92204f4a1974035a65d0e7e3133fe9c1c06b4cba226a204c62116a7f90ff231140e873f116a3fda20432e865d0cba7f910ca22d47fb40e8a123412cf913c1102318967c31884790865116a881318967ce523250d49544aaa653,2,0x874d,2,2,2,2,0x20b121134892749045c80d698f4e921a93dc9554107644d2248aaa2de92b445c86713a4895a113c113c74d1a29d2445c8f7a3a4895a1a91dd48921d24aaa78d,2,0x82c49d240e948390d88420863d18883dc8c4c35a83b035a74923c86a42c4883b100e06b4c7a10761ad3a491e435278d,0x8210431141d8e921a90b12201c35278d,2,0x203623a511e445c913a0d89e3422e4eee22e41b12ad863a5570aae0c5431d155d0727fd]
private def tape56 : Array Nat := #[2,0x80d8a16c2288005160489a455,2,0x858901ee50760d691e4b1267704792c4a10431f835a11e4b1274908a6001406c5086003a0ecce60014e921d24f7a114474903623a51a086a44038e923a687bd19dcb1220ec1d248a21d24100a005229913c6823a691ec35278d,0x211ec77d022e44510ed99d489e635,0x2201c7491d343de8cee589,2,2,2,0x83f29d3403623f292951021e441b12bd8d1415ed1021a38e12721,0x81a49d341b5,2,0x84c5195c0d24e9a319,2,2,2,2,0x831d063a6a91de4433895a18e82194ab64ad354831d15642568e74fca84d,0x2000e10ce11027f52c486ccb3a74d06922c4879103953c8977cb3a06c40d9962459d1ce9f9426080053f2858308651ca8b027e52529134098274d11020d88440836259d425913c7f2384873a721,2,2,2,2,2]
private def tape57 : Array Nat := #[2,2,0x20d1a10ea72118e507677d,0x2117218ece9e166a74f2a99e9439a91341dca1241d34c72875,0x2130c20f4ff2725,0x834706bd1ce868a1fe44c30e3e88d1dfc8a6839109a0b023908de4efe68d0e52346868d0b06160c212cd262c196944530d49dfd076071f41d96040e7484d109a8b944286a4442883b220509a45343a8d4a8a5,2,2,2,2,2,2,0x22234394884d06f277f3909a341dfd0ea21d4c728a5,0x88a5,0x208b9452909a1c84037a8393948b0a16151728a51bc88a53fd8260907a4528d4468a70b,0x203130d48581114c71d2234efa875062268d04529c84390a1d4b021144114d0ea3468de4efa83b,2,2,2,2,0x221d42234775452831c8ffe4a104fd3fc9ddd0ea631,0x83a68c943bb864a1ddc07493949d3d0961e948493bb8c9514a639,0x80ec8324098645298c4ffe455063d40682034c6286545287ff0b3d10ce1db03b26313ffa2948ae721,2]
private def tape58 : Array Nat := #[0x2114e7a5114a77d02194c728a722882194c627e508a73188014086531ca29c4538014c6218c50727770ec870f1de40ed83ca43298f40028c7a000543280fe400e72931e87643be9de514a6310c62001422980de98f4e5247531c863d0c7a5a54539ddce4288d,2,2,2,2,2,2,2,0x8414901a63904529ca409428814069ffd11a2294ff2631,0x2129483d109a076c902170484d3ba9c84169d0ca169ce0a18f47052134e427ff080d06f43888764e0a1c14b4a00147753fe81ca41d91d34e423829dd405a73188014318a0442074e0a1d9037a4328c6280f3909ffd0ea8a5,0x87ff063100280028fe443a91d4e420014240a034ffe1d910ea129428488ea22887640ee81bd063f076d0960ee801c8a23829c842848451076c0ed86f48ea7ff3ba967c04750ec86f4eea8a5,2,2,2,2,2,0x80d481a91d250ba36d10ba22e46da78d06da1e3436d45c914c74d,2,2,2,2,2,0x871d,0x878d035274d]
private def tape59 : Array Nat := #[2,2,2,2,2,2,0x83d486b4479,2,2,0x221343d59ffc0d683949eac1ca4f5621346e21ad38e872101ad41c88390d8806b473a78d0774e9a7773fe81ad167c000539086b4b3e06b4f5671d01ad3d59ca41ce800050d691449028393bb839f38e9ff4626479,0x80c4509a0982645000a00143468b4284d1154c7a1b99ff435a4530352114cf1a36d,2,2,2,2,2,2,0x20319216400a88100014e3a1c7441a6512be82c295f4005020d31aa165102345,0x865110b218a8ca27291c742ec85d932883288e3a77942ca20422c88590c54635047918a8b0a3829c740c542be823c98c457d18a9784446844695fc00a18d462a85938ea204ca6775,0x8063285932898d42c29c741a28315328865142ca20418c903e18d418a83152c28e0a71d0116457f1a298c400a02bf91e4c6267518a863542ca204ca6775,2,0x20dc4859041a6510ca257d,0x8063e26523fa2043929dd43ba96843bc8b4222044408994cae835,0x202c29c7468a0dc400250b23454408ca257d]
private def tape60 : Array Nat := #[0x87790002a16494a0ffa0053bca204775,0x2000a739,0x8775,0x201e141e911a7f9,0x20e3a44090b23150d5218a818a9ce4e3a04a5090231938e818e400518c9c9462a77944081204315282a204eea59d031938e842c8c6510220e4328819443289ce442c8c6462a8393bb9de4194462a0c64e4a21642408ca277907591944ef21c9442c9dece3a3150ef21e13bba204b3a635,2,0x81a912048591c7424090b218aa20403150d49ce4e3a048118c800706390d4800a31918a9c9510259d,0x20d040d4800516143470f6a20477b01a193f40d4a204e3a1c7468a835069222043da069271d13f506a653,2,2,0x2077f0c6255525096941964aaa15fc2bf8c542d383c20784cb26311e9c9461d9,0x20efa653024e9eacca631902ab9414b3e34107f901a92828c54240914485904810c54a0a59d44095441ea418c83451a0994401a09414ca2319440967462a635,2,0x220e41414682881031c9c7438e86a462a2408505090218a9145102551018c86a4e3a44098d4000d001462a8812a88c6a859,0x20e7271d031918aa20418c890277506321de5102859103a0c6462a20e40c640d0462a8393bb9de4ca20c54328862a18c9c9442c86513bc83289de43bd877b1a09c7462a0f09ddd102635,0x2062a859031918a840e9944682635,0x886d03ba43698dc002885931ba2044408d0415446862529fec777,0x8315018c4632315062a85938ea2041a0818c8d0439283430c6400387251a1834318c8ca271d18a9dd5102635,2,2,2,2,2,2]
private def tape61 : Array Nat := #[2,2,0x87f90851077d3c890a21d93f29dd4081d042ca0743b67e71d296a41d2a2343a499dd10239d111a0ec88510d2444084594288e74fca07912d2a204b3a451,2,0x83bf877f03621d283a480050d886b41d441b142d80053f2956cefe35480053c8960459f42881ad155c10b63d683d5800523c86b43b2000a062a23c83152c4801d0a21ad3c89604ffa2004002894a7fd0ffa8ad2aba204eee1a9,0x81ce967c2234efe1dfc1ce888d3bf86b4c7a0851207c88d3be8e74001400144165a72508c44b3e881,0x20e4a2350000a5a5392915423a8c44d1a1c9425286220053ff914c2c0806c4b4a5810d482529ffc207d1028ad2298db41006455227863111d41c14002913cf5a4513928881088322891d4ffa0e0440f889a41ca20c200c352207d15a063a80310061a92269ffc6da59f,0x81ad042d8c7435a88d0e041b6885910b2188914c739022986a4d7236d0c5507677710b210b277520e489a59f,2,2,0x2207421650721ddd1027f90e3a2165102581,2,2,2,2,2,2,0x88ad11d422b4e72039da1248b257d18a90a2631,2,0x8115a739318a14c45690a2044b280a14cc62553,2,2,2,0x87c921442090e5a635]
private def tape62 : Array Nat := #[0x208ea853,0x8347115a27288ea1a2a14c27290a2553,2,0x808ea10964753489ce4c6285301a925080c6a44b1a3831a912c2258d1d15a5dd0c6a45686a50a6553,2,2,0x8207515a3829a4442499d4207515a382914485118f445688ad0e0a6910d4862236d,2,0x2115a553,0x8553,0x20e3a1294881063a10a239d106831d0c6a1ad3bb910671d40e8c5444083bba2041ffd00244195540c74ca22aa98d44008884e3a110671d11020ea22ab92948813be83a892948813288401806ea20d2ada00469131a85d93bba14407250dd500285131a82529964ca25570c6a88338ea07462a371,2,2,2,2,2,2,0x841e907205853ad8b42106a0e489a16247750ff238e83fc86ea83913282650b4a65944082652164eea1c9485916843ba8b4267532a913cf1a875,2,2,2,2,0x8779204c40988133bc8c32885,2]
private def tape63 : Array Nat := #[2,2,2,2,0x218ec22050b220e462a110220e462a31d9204aa2779,2,0x8739055d40983b69cecc723410d2231c9dec4098ef6551,0x203b284d0f220c72475427884f18a81cec31a8c5c3b2791213c692343,0x203c207850ba08590f090ba73941c8b423490e721684692475,0x21a3421343aea294d1a3411dec551,0x222944528d1a31501e31d7509a1d743ae9a3514a1d749023411dec1b35022551,2,0x2033a9294d22240a134777,2,2,2,2,2,0x20986551032098d4aa2777,2,2,0x834b10e2115c78d2d0a13418e8be2062e7914269dd40c5c84f1de4eea71d,0x20859438909a551088d094a71d084f18a842688d50e26352a88c82777,0x20ff6110a10b60051a19ffc000a89d08591dc913a3414409fec4089ddcc6a559]
private def tape64 : Array Nat := #[0x86930cea71d071d1d7494a7f907720cea6910eba348929509a8710eba34887f9114a85942788b234306cd42688b255110222044d4a1544aba777,2,2,0x881d081d41e9ddc635,0x2200483908833d69f940aaa81d41e9ddc635,0x801c80146510fd25510fd200053f4a19496219444b1069e3208aa63289fa4896315,0x822c8408877600706320039fa4eb24a5,0x8258865112c50ca19042588258a184039328954cfd24a5,0x204751944c6a481,0x80390fd28610c5c59d,0x8001c6823151fe41a541dd83bb07763fc929455b3f48d0462a759,0x83bb,0x2176420a4b4234102ec8d04b0278d,0x833891ec1a91d6406752ad91ecca27f9,0x206960d2cfd255b03151a68d0c219c433956c2ad80147930ab688d1a58001462e791000523ca234686835015842b099d511a341000a32890ea2194e3a5553c8800150ce44686820d0506e43881e10c820ee911a34686511a083288d043c200050d04aaa4a541b9c7ceb2635008f288d1a1a0d4ca238e8d2cb4678d,0x8559,0x887105d901b9878507a77b22883ac9e348b2835,0x8559155475902ab83c69ded06a38e9944ab21de44328ef638e99443288c64eb27f9,0x83fc841e920465508ea3fca0dce3e635,0x833a833b8b4a655227899416a4cee226832a913cf228750009168442204ca77911f4f1a835,0x82ac83ac9294aba835000a4468d1a343,0x8459,2,0x87f901a9041486ac22947811a983568373fc9ddc89e78d]
private def tape65 : Array Nat := #[0x8725,0x201cea2348a53baa0dc41a91344468e4a849,0x8229420448292ada23507e837,0x2048116143513c683c88d4506e1a90f0206a41a99e0514a44f089e849,0x8426913c00053bd858d38e9d642c68d4489e39d0e4a226a124653,0x2223439480aba75920f46a6229488d38ea0dcab21c9455942482ae9d6489a581,0x208fa0eb234103ac8d0455d0d49fe4cae06826570e9a06a514a229415841a88d041a0a29435247932ba1cd13278d,2,2,2,2,2,0x868d,0x8221c3713d4865b40798e4407a2041ce488145c88b900488b910c901a4750cb618d843220a4414a20432d9ee422047b945c871132d8c6cbca000491651020024ffa10c806de7fd31e831e8db510257d23b865300123174079c1ce16631,0x2020d3be8e9a1df4432208463e7290117220d3fe8f56477117222e4c7a21906421068c7d11a653,0x2219443280120e525a50ef28652278b42315,0x881d,2,2,2,0x840ea16c631,0x8631,2,2]
private def tape66 : Array Nat := #[2,0x219443289cc459d0ab25550aaa19442ac955503a705,0x2114a88d0ff67a507fb3d28afa5510194421ccca2875196ce12386a234afa0aaa06ac2aa994c5513aca2340aaa70b3ac87592a890227f938398c480d,2,2,0x81e9d03a00054529fecc621a9,2,2,0x8631,0x221641bac8a532c9fec2284216c43886b514a7093fd91d4408832d9c250b62be870d1a8842c8d441a881a891d465942d9fece0e631,0x21c34036206c4ca28110167cdd681d081f37586c406c481f44686828750d680d2c80d3288d04e1685b2be9092216c32881a6a294651226868642c9fece0e631,0x82034452909270d3fd8014002a18445081b1216c8492be857d38482ab82ab913c362089e55742d956c42c9fece0e631,0x8707,0x20ff6707,0x20bba4528afa85910b66311fe422341ad01ad42481ad035a8493848386870d0d69c247a54528450a0347090e1285b2124afa7fb382842d91540005452a23435a113c37942c9fecc621a9,2,2,0x80d48d22117222988b9114c3621a9446a294849,0x843298f41dfc219400531e96a48ea453,0x200c5513e5812aa8784452868d06b47bb20f4aaa4a5,2,0x847906da4a51df4000a47b036203820050d4886500140028d148f64a54528229c8a2114e229c8a21b10d481a93dd9294b02635,2,2]
private def tape67 : Array Nat := #[2,2,2,0x84a5,2,0x2117241c8739221d13208b9443a234d1a8a5,0x88990432a235132631,0x222641dfc7ea88d,0x2089943384773dc9ff4351018a8afa36f44c8ffe1ffc6a21bc98c40432a23514a475318862a80d,0x822e470d407845c8e1a80f1a4a294452a12444d,0x220f447518c4226907a111a44d20f4aaa57d117223a910211d4f7200d8886545ca234f76227c8212aa907a0fd4555088d1554e52176510244d38595f4c6280f,0x211d4631107a073d446913483d2aa95f422ec7b9045c88b900281db40e881d39ea23455520f513a110e1cf4ca23f5039e9944e5244d38595f4c6280f,0x81eec434a0050ca1b1223c432911e5d9,0x85d91072037906b4e52839107239498f4c6211dc4469c34bb21cf426197651328a5,0x83450d1a709039e800a88d346907a176411723792ec8d1a1a922695f4440868a01ad44e9a343453dc87b9088d3dc8db422e411340029cf511a68d0d485d9089a0014d1a1a94409c2cafa80f,2,0x870900d69a3512227e822e4eee27ea23501e1eec4fd3849764346a2040d484fd22c84fd0c4501e13f40d14c62311384844693f419444fd0d68035244699449fa1ad39ca03c111a8833dd83dd93f4036218e493a12751727bb13f511a2234cbe1a29ddcc627092ec954c0bb2319954ce1283d,0x8725,0x886503b2005,0x810486c43a1,0x218d45810219c1ad425a2942c0914a66698d4c6280d,0x81b106ac1a5834b0028007000e34b32a8b0206c40028b0a78d000722c86962c2914489e1e3468a0caa18e8d542289614356739,2,0x20ab21ca42bf80146828a50002a19514a22950922ac913c0d048f2899]
private def tape68 : Array Nat := #[0x872901ad394994c1a90392994c63244d,0x2101a2ce9544651,0x2229480f1304063345286b501a1e04b521a9,2,0x21dfc3ad,0x20dd458103512c09ffc6668b0280d,2,2,0x220e439d,2,2,2,2,2,2,0x82c48d1410920d4445941e9144195d11a424884922c96150728a5,0x8446888d2ab994489d09520cae4a9111a18e955c195d11a44a8c64ca2849078d111a3193289c84779,0x2109241e9dfc3be877d424884941e9c9441e8424a0f4902635,0x807846922ac8559002834915643ca831d1e5c0052ad83c288d0b420c7400522e511a7910e7a22e47b900147bd44681baa2343c278d069202629e54eca000a88d2ada29494a1294001494a156c3c28a53c69c8509e341,0x20d1a31500029a3c84b39ea0f41a343469d9494a000a84b0e7a34890963bc956507a1de509a341,0x207764468e428a50e421b540daa0d3d07a4754329c8514a725,0x82a99c44035a0072a9868e15443e21c442ce83e2207468e3bc95f42bf81f131a954cca68a5,2,0x800149026390c72849000518e509283d1092212445c85a1424920511a0e7e8491a0954c2d091d4002831e98d4aa21a0a13422743c231a844e878431e90ca23aa0f425298d4f5a721]
private def tape69 : Array Nat := #[0x80c54e52721001a32a800d0caa63941e841e995441e883d23c8c5478d062a73d062e1e64315062e78d41e9c842d081dd18aa1348ee635,0x88a5,0x827e801dd03ba1ed1a3517257d08b93468d1d11a3431124c768a5068e0014002868e3432aa914a83d,0x2109223a95f441e88ea01a9346a2341a3888d34691d4afa71d033c8d04c6a0e7a4fd00051cf468255538e8e12553,0x847501a941e834695f48ea71d034513f441e8005000a6391a09554e3a553,2,2,2,2,2,2,2,0x2001477b,0x212940ffa2652608865129ce4a88d0c72063943293f511a31a994c432833b970443c955425388ad19d513222b44329c944a52aa9c74c6a77b,0x21de41a3511a89908831c95132865031d031d393a20c23a9c7d132635,0x8113a223c4a721944328c64e4a7fd1a09c742e086921564cee001444943c83c219d443c83ca8994cea4a511722194cea156494e7fd38e8432956501a77b,0x20784879,2,2,0x800515442408aa2002a2b445688ea71d10ca22b41e144c8005115a18aa264aa6721,0x221941a6818ca2748ea4a718d4432887910ca0c74aa25c110ca099c86508f2132a2648792529c74c6a77b0ef673d,0x218e477b086518d511a219431c84fd446839e8481219463289d23a9544ca604754329544ef6729,0x82194b3e73d113a1ed1d3439e859f44e8315062a6532274b0a3430194ce7a57d1a2845c83ba3bb12042ce8d1c2234446967468e585203468677900050e6a1dec219477b2c29cfc2c28014b3e89d006b41dfc72945c96143bb13f477b446967d13a1ed2be81ed2034ca61a18779003a653044908650784b3e03bb45c967c00a88d3bc84328eec80d3298d0468e639,0x2088132d9e9443c8012475086410ca074220422e511a6ed0dc444691d501e7f90f721ee4636446840e996432c8c6400247a5446857918d8579440903a5e5382870d10c84468002511a1b695f48ee00e52043272945ca2340091b695f4c72002431c845c80120c84e5222e400931d8db511a57d18b97641b78865000922c8db4afa001200245e52be8db462e8814079c1ce16631]
private def tape70 : Array Nat := #[2,0x8432800907292194d4a44f168462a8a5,2,0x8196cab265103bd19dc7ff2ad855b0d491ec345,0x88991132226488d2c098d444c8e5277b,0x20c743be822ec41a01c8eb25d918ea234226498606461b6955433c8315116463944c930d11a653,0x21944328823a911a2234106835a315328930463a729,0x84510679113463a11350f208b94468c84087b0caa679190a2344ca89938e9dec20d,0x811e4ff688d0c620c62479103a8793fd88810eb281d2be95e41cf903a3fd881d103a7fb23a847540a8392845c8e7481d3228e52865103a26080e741b135297846312074e4a7fb2bc8d4422045e11a890f2581,0x21fec44088793fd913c40e8432801481d0d881a9c00a3be839d0d243d280029e9472a1b106821a4a1941d943d9d6c1ce890a81d2c082619102002877443d960489a651,0x821943ba6332074111a45900148810eb281d117232e8d043ca57d0432903a34123c9fec33a903a21e4ff6000a88d1a08881158481d1fecb0244f103a39d,2,2,0x221ec43d86c4432836215842b08014e5201b14329c950f2705,0x211343fe86b41bc8d1422688231a2881d022e435a8232c28823440837a44d0d14d327fb03ac81bd22ecffa88d0ffa36d08b92074aba1bc845c86f41614aba4109a643793fe9134ff208b93468d4468a70b,2,2,2,2,0x839f800e1cfcab21e04f1a1e341a0859d2279cf42c28caa2278b1234922896041c9436223d80d895e4efa32a808f63be913cf1a4510d14b0a1ab,0x847f001c881000a3c6a0e4001c35220e441d81a90d691e48fa11e477d0efa08fa4c11e45076076c1624bb626083b63490176498258918a80142cfa0ec35211f510206c420e435258923c9604f1a451,0x21df423d8efa11ec7211df439099645893fc913432d889e196c1a48cb65850223c1b12299fecf52440913c2c48cb201b1229996489e1ce9c847ea635,0x823d836f107247b0e74446976472142480ff67a9424a234b02883,2]
private def tape71 : Array Nat := #[2,2,0x201a28de4111a44d0d4a134113502211342608d146f24269ffd0ea0de406a46f244d45288751889ea406334099ea484d1bc914a59d,2,2,2,2,0x20dec86508bb0de435259f18c44538425822e46f62a886ac8493948c4431e83790d4a29cc6280d,0x88b9101a1a2909a0b0a8b9203c3454529a641134390a1341c3481d440889d45d839088813bc8de404c34409c846f289d226a2940afa69103949c846f28a52269ff501a077d0afa82345288a526081a8a294ffa348a03468a70b,0x8394960444e89861ca4e428650986008a3a48e540053948434886922e44592618005394a0450ca80d00050f725610d885610ac21b1414800286c4986001501a000a6ed130c0d8901a39d0dda261873a561252880f22741b1077207652b1876d13e227c3623cc81b14069c844c300054069ca50ca45310ca03a4930c3ba22e411f51724c10ee489d40886c4130d13a2274252a044409930c729406a194e4244d00e74f22811045c873a8113c8930510a22987212268885102223e83621304f220014e424531134bba849,2,0x2086506c48a21d94cae1a90362432913443281b10ffe1ff43624530d4a1241ff50923451092212468a47d,0x221944530eca65711f40d887ff06c48a6849,0x210ca1ff489a849,0x81a908a20d492840d441a91a08325057d0d48d043627290e5244d,0x2068a036222c810524a91a095f468e70d394a234707,2,2,0x20b1206a61b10d481a902ae86c435258941c91f41a88ff203de83b29e9469247b3fc8d043fc8d44352045306822298d5435247d07490d4a34b01de8d2ceca7fb0d4a124219468a42483410d484328d1411ec35101a499848f60d8a2e4b121a93fc995d07678d,0x81d903b277d0e522c391341a08e5206f489e06f4efa6350212473a11721b1390913c77d0d7a0d89fecc6a659,0x85810f4a117239d43a8b0247905dd3949c8445c8f4a2c0858123d90ea08653949cd462a84b,2,2,2]
private def tape72 : Array Nat := #[2,0x2008b21bd1fc8e9a8a52aa8116509a06bd1584459002a04473545295548ee631,0x20bba35108ee212474d1a89df40d44efa84d,0x2095232d888d408a034406a20415548a5045c8aae57d00d988b24a90d1c68265b4529c2511a1124036887545281a0a294aaa22c80a12555406a2944529164ffe88d0341116514a7f91964e0e631,2,2,2,0x81ad0db422986da7fd,2,2,0x2219411250ca22c8686112445928481ad3d380d68d050ea252967c849,0x200141fe800a725,0x822ece4a1d9063a0ed8f5a451,0x87ad22344a5111a695,0x818e8e921dd0c540252801463342e8c7a3a4a034d2210ba3a49674622475,2,0x2195c0d890ba0824cae4c1072a4c510ba31d,0x2064a1ad12843d380c94afa7a50d58d0444d,2,2,2,2,0x8226910222b418e8ffe8812298e041e3515a31e81a922b46da08ad02088af06f21ad31e86da78d44088ad18f445688af06b4c7a31108aa1bc845683711ffcc7a1ad3bb8481115a63d01ad31e8de40de48ad032522b43793fe98f435a777188a2048a6635,0x81ad063a85910b21144229a1648aa131c22986a46da115a56508ea0ee914c78103110d698f41ae4ffa36d0c55076777]
private def tape73 : Array Nat := #[0x21134070244f22b4b02883089a7ff,2,0x2037a33a8fd4167477b0ed81dec3b659d0d88ab285902cf801503a00112ce9c94b02775,0x80bb239d3fe8e3a3bd9144392871d11748a21d90efa0efa1b11e9439d22883b2775,0x83fc87f934a8b3e7250d2a835106a4a5,0x2000a37103be07421dd1b8837142c98e442ea0d400280051b8885918e40de98c442c88591088c54b3e775,0x80eca164216435a311,0x842e8e541ca9294082498265701b101c83953c693142528c743d2803ca45c89826e932a86c44161c9494a775,0x20c5c7390103a45126083b24a518b86c43bc8e5a06c4eea71d,0x20e3a0eca0e438e81ce961441c9c7477b0ed9144775,0x21c744a5,0x80028c72001506a77703ca10b21e51b8a0e4084462a0c5507259f,0x871d,0x84c10e720c7431713044a50d88775130440e98dce3a311,2,2,0x20774553,0x2035270d15f488302ab95f4c62553,2,0x88810d1c00501ed31a954c0b3111443da0451328801c5552a98c5468a803,2,0x20c747770d2444081a58d34e3a48901f51a487741a48168436d3c6a004c7a000e47b09023bb88810ee80ee8d24c7a220c0051dd463d23d9e3462a6350883000a3150e3e0f2288303d78b463711a691064892408ca612b40d24f2238f847b2569a3462a78d2aa863d0883256844192b4ab21a3c88300146921106129412b48830014f2263d1a49c7c1a4995438f8caa2569564f1a5571a08315155418c84ad32a8d04eea553,0x2122418a85571a0954c07840051a44256955c68268d,2]
private def tape74 : Array Nat := #[2,0x81dd02ae8cea3413a498d422c8e92651022c800a4491a08e92777,0x211643a4845900283c2859100201e12af9d2494a653080310026352ae8d0c2ac86861294400994c559085911d4aa210b20455002a1648ea6b94008d0ce9271d02528784005116455d1a09ddc2248651107a22483c24a50d0ce9206867492ae883d1d243a495748b27f9,2,2,2,2,2,2,0x84418d041fe4aae08f21d24ffa83b0d240c651020ff2883071f000a65318a843c87f93299c7d1061a08d24c6a791069204c5440a0ecffa107288306ea0c0d3fca0e51064a53c8955cefe155c2ab9e440028f223299dfceea8ad,0x20d1a11643b697640051a092940eda06d2ec800a078400522c9124551,2,2,0x2110a4a51ff48b50ca2000a341000a7490459440994477725280d0d16a045900148921124e923413bb9294ffa635,0x202ab9dd4efa341,2,2,0x21fec41c99ec33d91342269ce411350761134ff602268d24b42881044d42e9e343c681e3510233c8d24fd206792cf9e347e93c8956cf2e89d,2,2,0x2022a863600299d5102349034118a8319085d1a08c5418a868234b44083433c68089234b3c89e34220478d1a59fa4ab6797,2,0x81ad06ee035a3c999e4f2e89d,0x810e27953c68e7267906821e34ab603c69fa4ab67973c8a2741e4513a349]
private def tape75 : Array Nat := #[0x804c34389e54f1a1314cf619ece7234b034933a81a08c548810d4e1a19e341e44f1a11021fecf1a34b3f4956cf2e89d,0x201ad43887fb00d68ff66793f49e5d13a791,2,0x20eee2110eee1068c7447d0063e26523fa20514a3ba8b4271d083d2d0841a0eea0eea7fb2d296343ca87751a94ff644f2134f1a8750012089e5a14408881223514a229441a0317452a0e411fcb521de514a2d0913cf22835,2,2,0x818a955c3410aa22ab8d241a491242a8862a0c5c00a0f081e1085b069a77733a8d2c1124ef60f0a0d41a5878d42c878d11648920052aba2040d043ac8eee1ddc00a44907850b271d,2,0x200050d14e7216148b2449,0x21ea48370c741ea43d4868644b06a20c74343225844b3c6a0dc98a31508960ab23fd912d06e1fa43f4912ceea791,0x20349034795648aa427873941c869265906960d2d0725552d0a0d43fc83c211541e103c20abe22348924551a585610f362e182b18ab67bd22a83f5915d09e85d3c6955c0f0996cb42875,0x20014000e000e8a5022da1c400e1fa514a7fb3c89e348a2837,0x83839c2c115a1c1481f3859ea43d48de40c448ea0e5a59d022b9cb4cb6779072d1de503a31131886b51021a9103a037938588ad031123aa14421444288c448ea7090d6a204352849,2,0x8709,0x2035263519442aa83451554e5a0e5a3493288d040d583150b3a1a2800518a86ace5a551,0x2000a2b08d042528e0a2a8a0343828aa272d,2,0x8651094a03ba8812a88d0c110a0ee954468672d,0x839687ab18a86824a10b8a000518a9cb4e0e551,2,2,0x807848ee78d08ea839000d000e23c9e543c6170c79538e871d23aa0dc0dc471d41b8ef2557,2]
private def tape76 : Array Nat := #[0x2001c4068dcc00286e622e44528dcce7285907390dcd0b21e1,0x21fe40eea134341042e9704438a2e41d9002645c97c469600eca1c4b4678d08d509a479109e1dd4682109a0c6a84d1a6a1d48f271d039c884d031c91d509e47908f23491a19e44c6a835,0x21d7411dc8f216843c8a1350b283920dc5570315062a75d08f20e7284d42ca0e4aba23a81fec3c603c62d09fe517222e447523c83ae91720f091dc5a1075d23a9c7509a87541b884d06e61e101e139ca0e406e61d74e3a1e10eba45c83c27f90ff61fec6e20dcc1b99fe517284f43aa0dcaae78d,0x84590e3a1dd487108593baa13d0ea83710b24528777114a71d21d506e779,0x80dcc3c284d116417641e13bca2943bb885938e8078475d0039fe44590252876511a77506e23baa13d0ea837,2,2,2,2,0x8729082939486320c74034f0014892013390a27c3194328d0411728652044e4280d,0x203c2002a034219400a4068390a03494a343,0x20e2231b21945a507ab44f8c5418c8e5280d,0x2207418a86820d04e9263300014aaa0014f721a086360c6c74906a45554068c54afa0e923150632000a31538483da1c2481d24095f4c66347,2,0x84812274062a72918d913a6310c6280d,0x203730b0e7a540785870d350ca203c8110d1c40695f43d384069e9468e000e5a52be9424aa210ca345068e80f1ff406a4b3a240859d12046321eac3d585a52408c64865105618c83192d2801501e57d23a85090ac665b0cb680d00142ab8cb63470aaa15542ab886510ca007167418c955d1720cf286506320051674cb63150d4800506a428482cea0a465b2aa8196c3525550028c6501e196c002958432d8ac28290865204465b4428b3a155c319204400a80d1a095f4c6288d,0x800282b1a194982001463210ca4a5130513a08b92529c8501a341,0x2113a129501a72106911dc81dc929513e341,0x889d0315062a34d1ca494e80d,0x8651068212048ea555068212048ea74906b940e88ea3288b3a0475194501a3190d48e92347,2,0x2113e18ea1941a690ca315113e062a7230315391a2748ee635,0x80d22319031e86a4e521a68c548f2065b219462a1a90e9a10ca10ca74918a83153a69ca41a93489544b3e0c6a37504550d145550aaa865045501e11d947728110e9a74910223fe914cab23752cf9ca468206a41e106ea068a7290dd48a22ce8d04ca280d,0x874d]
private def tape77 : Array Nat := #[0x82249dec725062a343,0x20de4001495255d0e4a343,0x20a3a725,0x832898d41ad028e8c541a92a88b3a343,0x863506b471d0e3a0a3a31506a4aa2343,0x8551,0x84149de418c877b0ef631525482558c6ce4a551,2,0x8005,2,2,0x8100631b2ec81a49a34765031934686928813bd8d343b28dc440091021d941a4a204ef622046e278d,0x20d5a5592204252800a55d090234688811a35132343,0x840097642004e7270b0d14881,2,0x2200418c9172865018ca19468e0d1c89221a4dda0d1500234110020d49544432839e86a4aa270508390e1268d06a511a47501a2912436d1c146820014aa20eb20d49a348ea881,0x222e478d0d041e34ca2881000531a9102475,0x841c865911e462a0c546513c683151944e42477,0x210ca88d10ca18c44fd09fa73d2a8844281ce510a1c24d1a319400a2348ea653,0x81a29124110e45110ca34540083451bb4e7a0e7a88708928b92cea23443286da000a59f2a883469544e120c62110a41c88870f76709346a004b3e88d23a8892653,0x2068e4008d046ed10025510aa270510722234d1a475,2,2,0x2000a2ac8005015851067210f095650ca101a4a5094a865000a07ff240800a55d252a26468671d]
private def tape78 : Array Nat := #[0x20d3c899111a111a63944c98c41a683189c94217c7fd456a2648ea865,0x87fd03fea2ec6820ffa8bb1a38c541ff41ed44c872907b517222e43fe917248123a83fe8c54481002833b903a5851ff40f6a2e465d0c6a45c85852248014682384870d1ee488d03fe8e7a1a918a87fd0ffa24080143fe917211727fd00283523151d64aa2022351727fd0c6445c9c3435231538498c40014aaa1cf45553fe818d800a55507fd22e511a00280052aa9c3c81d3848d0468e707,2,2,0x83410d1c475068e23aa2341a6834119e4223412843526352a9870b0aaa88d1a08d1c8ee6310c62481,2,0x812950521df400285bd00150f6392887b000a7ed38387073bea1943f69c3445aa0746826a5,0x8001418c9c9468671d,0x2089923a90ba865,0x82cf81cca2d47590ee468a43c831b3189c34003a0741e941e121e443c87a53189c343d3a074fda1a908791c34cb210f23189c3443c83c25550aae81d1b88d044148865128481d0d48399078c078ce1a57d116a81d1a0994421e468a078c16741284b3a1e33f69c3445aa074afa475,2,0x831d001a219432c8c5426508671329c8c8ee635,2,2,2,0x831d22e4875063a83510ea41a88d41c950e2775,0x20784875083505a532da1d46927bd,2,2,0x889d207421b44a5112439290b2410a27468243b8ff26510fe2551040e8d0425290da71d3288aa27fd,0x889d0386a07c94a224872544e90ee3fc9944103a38e994494a7fd0e0a551,0x2129486d090239698dc110a85931ba2040f08ab22214442956510234102289944002842d99d41dd2a88d0d102086d10da1dd2a88d0d0e27fb022a515a0029124682777,0x8094a31b3928aa21fec1a791020e4a6a53fd9c2468271d,0x20e4a328800521644a50f5a000a0f08c547ad0f5aa5d392954468689d0686062a635031531a9d7494a04a53fe8d0c1e107fd0c6401a0f0869a0ee9544e3a07844490005075d0ec95441e12ae8d0ceee7f9]
private def tape79 : Array Nat := #[2,2,2]
def tapeData : Array (Array Nat) := #[tape0,tape1,tape2,tape3,tape4,tape5,tape6,tape7,tape8,tape9,tape10,tape11,tape12,tape13,tape14,tape15,tape16,tape17,tape18,tape19,tape20,tape21,tape22,tape23,tape24,tape25,tape26,tape27,tape28,tape29,tape30,tape31,tape32,tape33,tape34,tape35,tape36,tape37,tape38,tape39,tape40,tape41,tape42,tape43,tape44,tape45,tape46,tape47,tape48,tape49,tape50,tape51,tape52,tape53,tape54,tape55,tape56,tape57,tape58,tape59,tape60,tape61,tape62,tape63,tape64,tape65,tape66,tape67,tape68,tape69,tape70,tape71,tape72,tape73,tape74,tape75,tape76,tape77,tape78,tape79]
def parse : Nat → Nat → Option (W40PackedBoard.Tree × Nat)
  | 0,_ => none
  | n+1,z =>
    if !z.testBit 0 then some (.leaf,z>>>1) else do
      let (a,v) ← parse n (z>>>13)
      let (b,w) ← parse n v
      let k := (z>>>2)%2048
      return (if z.testBit 1 then .split k b a else .split k a b,w)

def treeAt (i : Nat) : W40PackedBoard.Tree :=
  let z := (((tapeData[i/24]?).getD #[])[i%24]?).getD 2
  ((parse (z.log2+1) z).map Prod.fst).getD .leaf
def regionAt (i : Nat) := region (cube (left (record i))) (cube (right (record i))) (treeAt i)

private def rank0 : Array Nat := #[0xea00d200c900c800920080007a00720071006b00680013000b000a00030002,0x4b204aa043b040203f2034b034202e502e302e002db0242023a0232019a0182,0x7ba07630762075c075a06ba061a060a060205ab05a20563055b0552054f054b,0xe3b0e3a0d2a0d220b020afa0af20a7a09e209da09320922087a0872086a07d2,0xef20eba0eb30eab0ea80ea20ea10e9b0e980e640e4c0e4b0e4a0e430e420e3d,0xf930f900f8b0f620f590f520f4b0f480f430f2a0f1a0f0a0f090f080f030efb,0x111b111a1113110b110210cb10ca10c310bb10b810b210aa105a101210020fd1,0x121a121211ab11a111a0119b117a1172116d116a116811621160115911531123,0x13d2139b136a13621353132a1322131a130b12db12d312cb12c812c312ba126a,0x162215da158a15721542153a153014d214c21492148a14841482147a14731422,0x19a219a1199d199c1999199818ca18aa188a188216ca16aa1662165a16541652,0x19d419cd19cc19c519c419bc19b919b519b419b119b019ad19ac19a919a819a4,0x1a0c1a0a1a091a071a051a011a0019ff19fd19fc19f919f819f419f219dc19d5,0x1a541a531a501a491a481a471a451a431a2c1a251a241a1d1a1c1a151a141a10,0x1aa41a9d1a991a981a961a911a901a8d1a891a741a6c1a641a601a5c1a591a58,0x1bb21baf1bae1bac1baa1b441b241b1c1b0c1b041b001ae51ad51ad11aad1aa5,0x1bfb1be41bdd1bd51bcd1bcc1bc81bc41bc31bc21bbd1bbb1bb81bb61bb51bb3,0x1c2c1c241c221c1c1c1b1c181c141c131c121c0c1c0b1c0a1c041c031c021bfd,0x1c8f1c8b1c801c651c5d1c5c1c561c551c531c4d1c4c1c4b1c481c471c461c43,0x1d841d821d7c1d7a1d741d721d711d6c1d6b1d6a1d671d631cc41cbc1cba1c95,0x1e031dfd1df51df31dcd1dc51dbd1db81db41db11db01dad1dac1dab1d941d8c,0x1f4c1f4a1f481f451f441f421f221edd1ece1eca1e6c1e511e341e2c1e241e23,0x1ffd1ffb1ff51ff41ff31fec1fba1fa41fa21f9c1f9a1f5c1f5a1f541f521f4d,0x228c2288223a220821ea21bc21ba219a217a2177217220d120c9205120232005,0x22e022dd22db22bd22b522b422ad22a422a222a1229d22992298229522932292,0x2322231c2314230c230422fc22f922f422f122f022ec22eb22ea22e422e322e1,0x239c239a237d2375236d236b23602345233d2335233323302329232823252323,0x245424532452244c244b244a2445244123e423d223c423b423ac23a823a423a0,0x249b2498249424932490248d248b248a247c2474246c24642462245c245b245a,0x26242622260225ea25c525bd25b125ae254c2531250324e524d524ad24a5249d,0x269a269426842682267c267a2674265a264a2644263c263a26342632262c262a,0x26e526e326dd26db26d526d426d326cc26ca26c426be26bc26b426ac26a4269c]
private def rank1 : Array Nat := #[0x287a286c2862285a28522822280a27e327b127ab2733270c27082705270326ed,0x29792978297429712970296d2969291a290428eb28ea28b4289c289a28842882,0x29b829b729b529b429b229b129a4299c2994298c298a2989298429812980297c,0x2a0129f929f429f029d529d429cd29cc29c929c829c529c429c129c029bc29b9,0x2af52aed2ae92ae52ad92ad42ad22a5d2a3c2a2f2a292a152a142a0d2a0c2a05,0x2b582b552b542b532b502b4d2b4c2b4a2b492b252b222b212b1d2b1a2b122afd,0x2baa2ba42ba22b9c2b942b8c2b8a2b822b7d2b742b6c2b642b632b622b5d2b5c,0x2bfd2bfc2bfb2bfa2bf62bf22bec2be42bdc2bd42bcc2bc42bc22bbc2bb42bac,0x2c812c632c5b2c3c2c342c332c322c2d2c2c2c2b2c152c132c0d2c0b2c052c03,0x2d4a2d492d352d332d322d2b2d142d0b2d062d032d022cd92cd72cd32ca32c85,0x2ddc2dd42dc42dc22db42dac2daa2da62da22d942d8a2d852d822d7c2d7a2d4b,0x2eda2ed02ebd2eb52eb12ead2ea52ea12e992e912e432e422e132e122dfb2df1,0x2f1a2f152f142f132f102f0d2f0c2f0b2f082ef52eed2ee52ee32ee22edd2edb,0x2f652f642f622f542f4d2f4a2f452f422f392f342f2c2f242f232f222f212f1c,0x2fbc2fbb2fba2fb42fb22fac2fa42f9c2f8c2f852f842f822f7c2f742f6c2f6a,0x2ff52ff32fed2fec2feb2fe52fdd2fd52fd32fcd2fcb2fc82fc52fc42fc32fbd,0x30973093307d306d30653063304d30453041302d30253021301d301b30032ffd,0x30eb30e830d430d330d230cd30cc30cb30c630c530c330ab30a430a3309c309b,0x313c313a312431153114310d310c310b3109310830fc30f430f330f230ed30ec,0x316c316a3167316431633162315c31553154314d314c314a314531443142313d,0x31d231c531c431bc31bb31ba31b531b3319d319c318d3185318431823174316d,0x326a32643260325c325832543250321c320c3203320231ed31ec31dd31d731d3,0x336d336c336a336533643362333f333732ec32e432bc32a43294328c3272326c,0x33b433af33ac33ab33aa339533943392338f338d338c338a337c337533743372,0x340233fc33f433ed33ec33ea33e533e433e233de33dd33da33d833c533c433b5,0x344c3444343c3434342c342634253422341c341434133412340c340a34073404,0x34a434a2349c348c347d347c3475347434723470346c3465345d345c34553452,0x351a3514350c35083504350234fc34f834e434d434d234cc34bd34bc34ba34ad,0x356935513550354f354b3549354835463533352d352935283525352435213520,0x35cd35cc35ca35c535c435ad35ac35aa35a535a435a2359d359c359a3585356d,0x362c3625361d361c361b36173614361335fd35fc35ec35e735e435e235d535d4,0x36b936b536b136753667366436633662364d364c364636433636363536333632]
private def rank2 : Array Nat := #[0x372f372c37293715370536fd36f936ed36e536e136dd36db36cd36c536c336bd,0x377c377b3778376c37653755374d374c374937453744373d3735373437313730,0x37e437e237dc37d437d137d037cc37ca37bd37ad37953794378d37853784377f,0x383c383538343830382c3824381e381d381a3818380c380437fc37f437ec37e8,0x388538843883387d387938753874386d386c386b38693868385d385c384d3844,0x38b938b538b438b238ae38ad38ab38a3389d389c38953894388d388c38893888,0x38e738e638e438e338e138e038dd38dc38d538d438ce38cd38cc38bf38bc38ba,0x39053904390138fd38fc38fb38fa38f938f838f338f238f138ef38ee38ec38e8,0x39353934393339313930392e391f391a3919391539143913390e390d390c390a,0x395b3957395639553950394f394e394c39463943393f393e393d393c393b393a,0x39a73992398f398e398d398c3987398639853983397a39763975397439723971,0x3a533a523a513a4f3a4e3a4c39fb39e339bf39bc39bb39ba39b939b339b239b0,0x3a903a8f3a793a753a743a733a6e3a6d3a6c3a6a3a613a5d3a5c3a5b3a593a58,0x3ace3ac53ab63ab03aad3aac3aab3aaa3aa53aa43aa33aa13a983a943a933a92,0x3b703b6f3b6e3b6c3b6b3b573b193b183b173add3ad93ad83ad73ad23ad13ad0,0x3bae3bad3bac3baa3ba13b973b923b8c3b883b873b863b813b803b7f3b7d3b74,0x3c533c523c513c4f3c463c0e3bf53bf43bf33bc43bc03bbf3bb93bb53bb43bb3,0x3cee3ced3ca93c9a3c993c983c7c3c753c6d3c693c653c643c5e3c5a3c593c58,0x3e3a3e383e373e353dc93dc63dc33dc23dc03dbe3d943d123d113d103cf63cef,0x3e5d3e5c3e573e563e553e533e4d3e4a3e463e453e443e433e423e413e3c3e3b,0x3e8e3e8d3e8c3e8a3e853e843e813e7d3e7c3e7b3e793e783e633e623e5f3e5e,0x3eba3eb93eb73eae3ea43ea13ea03e9f3e9c3e9a3e993e963e953e943e933e8f,0x3ee03edf3ede3edd3ed13ece3ecd3ecc3ec73ec63ec33ec23ec13ec03ebc3ebb,0x3f063f053f043f033f023f013f003ef53ef13ef03eeb3eea3ee73ee63ee53ee4,0x3f303f273f263f233f223f213f1b3f123f113f0f3f0e3f0d3f0c3f093f083f07,0x3f6f3f6a3f693f683f663f5d3f593f583f573f553f543f3f3f363f353f323f31,0x3f9f3f9e3f9d3f9c3f973f963f953f933f8a3f7d3f7b3f763f753f723f713f70,0x3fde3fdd3fdc3fc63fc33fc23fc13fc03fbb3fba3fb93fad3faa3fa93fa83fa2,0x400d400c40023fff3ffe3ffd3ff73fed3fea3fe93fe83fe53fe43fe33fe23fdf,0x4052404e404d40474044404340424041403c403b403a4038402f401b4011400e,0x409c409640934092408f408e408d408a40894088408740844083408240814068,0x40d740d640c440c140c040b740b640b340b240b140ae40ab40a740a440a340a2]
private def rank3 : Array Nat := #[0x412a4129411f411c411b411a4114410e410a4107410540fc40fb40fa40f940e3,0x422342224220421f41b641b541b241af41ab41a841a741a6416e4138412f412e,0x42414240423d423c423b423a42364235423442334231422d422c422b42284224,0x4269426842674263426242614260425e4255424c424b42484247424642434242,0x428d428c428b428642854284427a42794278427542744273426f426e426d426a,0x42b042af42ae42ad42ab42aa42a942a842a7429c42984297429342924291428e,0x42d242d142cf42ce42cd42cb42ca42c942c842c242b942b842b642b542b442b3,0x430e430d430c430743064305430342fa42f142e742e642dd42dc42d942d842d7,0x432443224321431f431e431d431b431a4319431843154314431343124310430f,0x433e433d433c433943384337433643344333433243314330432c432b432a4329,0x43544353435243514350434f434e434d434c434843464345434343424341433f,0x4370436f436e436d4367436443624361435f435e435d435b435a435943584355,0x438d438c438b438843824381437e437d437c4379437743764375437443734372,0x43ac43ab43aa43a943a843a443a343a243a143984396439543924390438f438e,0x43c643c543c443c043be43bd43bb43ba43b943b743b643b543b443b143af43ae,0x43dc43da43d943d743d643d543d343d243d143d043cd43cc43cb43ca43c843c7,0x43fa43f943f643f543f443f143ef43ee43ec43eb43ea43e843e743e643e543df,0x4445444344424440443e443a443944134410440d440a44074405440444034400,0x447a447944784477447644744473447244714464445b44574451444d44494448,0x4496449444934490448f448c448a4489448744864485448244814480447d447b,0x44bc44b944b644b444b244af44ad44ac44a944a844a644a544a444a3449c4499,0x45024501450044ff44fe44fd44fc44fb44f644f544f444f244e944d344d044bf,0x45214520451f451a45194518451345114510450e450d450c450a450945084507,0x453745354534453245314530452e452d452c452b452845274526452545234522,0x454d454c454a45494548454745444543454245414540453f453e453d453c453b,0x456b4568456745664565456345624561455e455d455c4556455345514550454e,0x459145904587458545844581457f457e457d457b457a457745744570456d456c,0x45ac45aa45a945a845a645a545a445a3459f459e459d459a4599459845974592,0x45c445c245c145c045bf45bc45bb45ba45b945b745b645b545b445b345af45ad,0x45e045de45dd45db45da45d945d745d645d545d445ce45cb45c945c845c645c5,0x45ff45fe45f945f845f745f645f545f445f345f245ef45e945e845e545e445e3,0x464d46464640463d463c463946384637463446324631462f462e462d46294628]
private def rank4 : Array Nat := #[0x466e466d466c466b466a46694668466746664665466446634662466146604653,0x46844683468246814680467f467e467b4679467846764675467446714670466f,0x469546944693469246914690468e468d468c468b468a46894688468746864685,0x46ab46aa46a946a846a646a546a446a346a246a1469e469c469b469946974696,0x46cf46ce46cd46cc46cb46c946c246bf46b446b346b146b046af46ae46ad46ac,0x46e846e746e546e446e346e246e146dd46dc46db46da46d746d646d346d246d1,0x470046ff46fe46fd46f946f746f646f446f346f246f046ef46ee46ed46ea46e9,0x4715471347124710470f470e470c470b470a4709470647054704470347024701,0x47334732472f472e472d472a4728472747254724472347214720471f471e4718,0x47494748474747464743474247414740473f473e473d473c4739473747364734,0x478847874786478347824781477e477c477b477947784777477447734772474c,0x47aa47a347a247a0479d479b479a47974795479447914790478f478d478b478a,0x47ba47b947b847b747b647b547b447b347b247b147b047af47ae47ad47ac47ab,0x47d047cf47ce47cd47cc47cb47ca47c947c847c547c347c247c047bf47be47bb,0x47e047df47de47dd47dc47db47da47d947d847d747d647d547d447d347d247d1,0x47f347f247f147f047ef47ee47ed47ec47eb47e947e847e647e547e347e247e1,0x481548144813480c480947fe47fd47fc47fb47fa47f947f847f747f647f547f4,0x483248314830482f48214820481f481e481d481c481b481a4819481848174816,0x48534850484e484d484b484a4849484648454844483b48394838483648354834,0x486b4869486748664864486348624861485f485d485c485a4859485848554854,0x4883488248814880487f487e487d487c4875487448724871486f486e486d486c,0x489548944893489248914890488d488c488b488a488948884887488648854884,0x48a848a748a648a548a448a348a248a148a0489f489e489d489c489b489a4897,0x48ba48b848b748b548b448b348b248b148b048af48ae48ad48ac48ab48aa48a9,0x48cb48ca48c948c848c748c648c548c448c348c248c148c048bf48be48bd48bc,0x48e948e848e748e648e548e448e348e148e048de48db48d048cf48ce48cd48cc,0x498349824981496d496c496948f348f248f148f048ef48ee48ed48ec48eb48ea,0x4993499249914990498f498e498d498c498b498a498949884987498649854984,0x49b749b649b549b449b349b249b149b049af49ae49ad49ac49ab49aa49a94994,0x49c749c649c549c449c349c249c149c049bf49be49bd49bc49bb49ba49b949b8,0x49d749d649d549d449d349d249d149d049cf49ce49cd49cc49cb49ca49c949c8,0x49f849f749f649f549f449f149f049ef49ee49ed49ec49eb49ea49da49d949d8]
private def rank5 : Array Nat := #[0x4a0c4a0b4a0a4a094a084a074a044a034a024a014a0049ff49fe49fb49fa49f9,0x4a294a284a274a264a254a244a234a224a214a204a1f4a1e4a1d4a164a0f4a0d,0x4a3b4a3a4a394a384a374a364a354a324a314a304a2f4a2e4a2d4a2c4a2b4a2a,0x4a5a4a594a584a574a564a554a544a4d4a464a444a434a424a414a404a3f4a3e,0x4a6d4a6c4a6b4a684a674a664a654a644a634a624a614a604a5f4a5e4a5c4a5b,0x4a8a4a894a884a874a864a854a844a834a824a814a7a4a734a714a704a6f4a6e,0x4aa84aa74aa64aa54a9e4a954a944a934a924a914a904a8f4a8e4a8d4a8c4a8b,0x4ab84ab74ab64ab54ab44ab34ab24ab14ab04aaf4aae4aad4aac4aab4aaa4aa9,0x4af04aef4aee4aed4aec4aeb4ad84acd4acc4ac84ac44ac34ac24ac14aba4ab9,0x4b084b074b064b054b044b034b014afe4af94af84af74af64af44af34af24af1,0x4b304b294b204b1f4b1e4b1d4b1c4b1b4b1a4b114b0e4b0d4b0c4b0b4b0a4b09,0x4b4d4b4c4b4b4b4a4b494b484b474b444b414b3f4b3c4b3a4b354b334b324b31,0x4b864b854b844b834b824b814b7a4b714b6c4b6a4b684b604b5f4b5e4b5d4b56,0x4b964b954b944b934b924b914b904b8f4b8e4b8d4b8c4b8b4b8a4b894b884b87,0x4bd54bd44bd34bd24bd14bd04bcf4bce4bcd4bcc4bcb4bca4bc94bc84bc74b9f,0x4c264c1f4bf24bf04bee4bed4bec4be94be84be64be54be34be14be04bdf4bdd,0x4c364c354c344c334c324c314c304c2f4c2e4c2d4c2c4c2b4c2a4c294c284c27,0x4c784c774c754c744c734c724c714c704c6f4c6d4c6c4c3b4c3a4c394c384c37,0x4ca14ca04c9f4c9e4c974c8e4c8d4c8c4c8a4c894c884c854c844c824c7a4c79,0x4cb14cb04caf4cae4cad4cac4cab4caa4ca94ca84ca74ca64ca54ca44ca34ca2,0x4cf14cf04cef4cee4ced4cec4ceb4cea4ce94ce84ce74ce64ce54ce44cb34cb2,0x4d3a4d394d384d284d274d264d254d244d074d064d054d024d004cfc4cfa4cf2,0x4d524d514d504d4e4d464d454d444d434d424d414d404d3f4d3e4d3d4d3c4d3b,0x4dbd4dbc4dba4db94db84db74db64d5d4d5a4d594d584d574d564d554d544d53,0x4dd64dd44dd34dd04dca4dc94dc84dc74dc64dc54dc44dc34dc24dc04dbf4dbe,0x4e174e144e134e124e0e4dfe4dfd4deb4de94de84de74de64de54dd94dd84dd7,0x4e584e574e564e554e524e514e504e4f4e4e4e4d4e4c4e454e3c4e3b4e3a4e39,0x4eb74eb34eb04ead4eac4eaa4ea04e994e974e754e604e5f4e5e4e5b4e5a4e59,0x4eff4efd4efc4efb4efa4ef84ef74ef64ef54ef44ef34ef24ef14eea4edb4eb8,0x4f6b4f6a4f694f624f594f584f444f424f3f4f3c4f3b4f384f044f034f024f00,0x4fd04fb74f7d4f7b4f784f774f764f754f744f734f724f704f6f4f6e4f6d4f6c,0x500c500b500a50095008500750065005500450034ff34ff14ff04fef4fd24fd1]
private def rank6 : Array Nat := #[0x50245023502250215020501f501e501d501c501b501950115010500f500e500d,0x5090508f508e508d508c508b508a508950885087508550845083508250815025,0x50d950cd50ac50ab50a950a750a650a350a2509f509e509b5095509450925091,0x50f050ef50ee50ed50ec50eb50ea50e950e750e650e550e450e350e250e150e0,0x5137513351325131512f512e512b512a51295127512650f550f450f350f250f1,0x516651655164516351625161515f515e515d515c515b515a5158515151485138,0x51f351f251e251e051df51c151b051a751765175516d516c516a516951685167,0x520f520e520d520c520b520a52085205520051ff51fe51fd51fb51fa51f651f5,0x5281527f527d5279527852775276527452735272527152145213521252115210,0x52ad52ac52ab52a952a852a752a552a452a352925291528e528d528a52845283,0x533c532c532a53295328530b52fa52d552b652b452b352b252b152b052af52ae,0x53595358535753565355534f53495348534753455344534253415340533e533d,0x53c753c653c253c053be53bd53bb53ba5381536d53645362535e535d535c535b,0x5410540f540e53fe53fd53fc53fb53fa53dc53db53d853d753d453ce53cd53cb,0x542654245420541e541c541b541a541954185417541654155414541354125411,0x54925490548f548e548d548c5430542f542e542d542c542b542a542954285427,0x54ad54aa54a954a654a0549f549d549c549b549a549954985496549554945493,0x54c854c654c554c454c154be54bd54bb54ba54b654b554b454b254b154b054ae,0x551255115510550e550d550b550a54d654d454d154d054cf54cd54cc54cb54ca,0x552a55295528552755245521551e551d551b551a551955185517551655145513,0x55a555a455a355a255a155a0559f559d559c559b559a559955985596552c552b,0x55bb55ba55b955b855b755b455b355b255b155b055af55ae55ab55aa55a955a8,0x55d955d855d655d555d455d355d255d155d055cf55ce55cd55c655bf55bd55bc,0x55ee55ec55ea55e955e855e755e655e555e455e155df55de55dd55dc55db55da,0x56085607560656055604560356025601560055ff55fe55fd55fc55fb55fa55f3,0x562a5629562856275626562556245623562256215620561f561e5617560a5609,0x5645564256415640563d563c563b5633563256315630562f562e562d562c562b,0x56715670566f566e566d566c566b566a56695668566756665665566456505646,0x56a156a0569f56985691568f568e568d568c568b568a5689568656845681567d,0x56c456c356bc56b156af56ae56ac56ab56aa56a856a756a656a556a456a356a2,0x56d456d356d256d156d056cf56ce56cd56cc56cb56ca56c956c856c756c656c5,0x56f656f556eb56ea56e756e656e556e356e256e156e056df56d856d756d656d5]
private def rank7 : Array Nat := #[0x57145713571257115710570f570e570d570c570b570a5709570756fc56f956f8,0x57465745574357415740573f573e573d573c573b5734572b5727571757165715,0x5781577457725771576e576d575957585750574f574e574d574a574957485747,0x57d257cf57cc57c857c657c557c357c257c157a4578f578d5787578657835782,0x57e457e357e257e157e057df57de57dd57dc57db57da57d957d857d757d657d5,0x580e580d57fb57fa57f757f657f557f457f357f257f157f057ee57ed57eb57e8,0x585b585a5859585758565855585458535846584358415823581658135812580f,0x587e587d587c587b587a5879587858755874587158705867586658645860585d,0x58bf58be58bd58bc58bb58ba58b958b858b758b658b558b458b358b258ab589d,0x58e958e658e558e458d658d558d058cf58c758c658c558c458c358c258c158c0,0x592b592a592359145912590459035902590058ff58fe58fd58fc58fa58f958f8,0x593b593a5939593859375936593559345933593259315930592f592e592d592c,0x59765975597259715970596359585952594e594d594c5947593f593e593d593c,0x59bb59ba59b759b659b559b459b359b259b159b059935991597e597c597a5979,0x59d159d059cf59ce59cd59cc59cb59ca59c959c859c759c659c559c459c159be,0x59e959e859e659e559e459e359e259e159e059df59de59dd59dc59da59d459d2,0x5a155a125a085a065a055a035a025a0159ff59fe59fd59fc59f659f059eb59ea,0x5a525a515a505a4f5a4e5a4c5a4b5a4a5a495a485a465a455a445a435a425a18,0x5a7a5a795a785a775a765a755a745a6d5a645a635a605a5f5a5c5a565a555a53,0x5afb5afa5add5ac05aba5a9b5a975a895a865a835a825a815a805a7f5a7e5a7c,0x5b145b135b125b115b0f5b0e5b0b5b085b055b045b015b005aff5afe5afd5afc,0x5b2c5b2b5b2a5b295b285b275b265b245b1e5b1c5b1b5b1a5b195b175b165b15,0x5b525b505b4f5b4d5b4c5b4b5b495b475b465b345b335b325b305b2f5b2e5b2d,0x5b9d5b9c5b9b5b9a5b995b985b965b955b935b925b8f5b8e5b8d5b8c5b885b5c,0x5bda5bd75bd35bd15bd05bcf5bce5bcd5bcc5bae5bad5baa5ba95ba65ba05b9f,0x5bee5bed5bec5beb5bea5be95be85be75be65be55be45be35be25be15be05bdd,0x5c055c045c025c015c005bff5bfe5bfd5bfc5bfb5bfa5bf95bf85bf65bf05bef,0x5c545c325c2e5c275c245c225c215c1f5c1e5c1d5c1b5c1a5c195c185c075c06,0x5c6f5c6e5c6d5c6c5c6b5c6a5c685c675c665c655c645c625c615c605c5f5c5e,0x5c895c885c875c865c855c845c835c825c805c7f5c7c5c7b5c785c755c715c70,0x5c9e5c9d5c9c5c9b5c9a5c995c985c975c965c935c915c905c8e5c8d5c8c5c8a,0x5cdf5cde5cdd5cdc5cdb5cd55cd25ccc5cac5ca65ca45ca35ca25ca15ca05c9f]
private def rank8 : Array Nat := #[0x5cef5cee5ced5cec5ceb5cea5ce95ce85ce75ce65ce55ce45ce35ce25ce15ce0,0x5d6f5d6e5d6d5d6c5d6b5d6a5d685cfe5cfd5cfc5cfb5cfa5cf95cf65cf35cf0,0x5d845d835d825d815d805d7f5d7c5d7b5d7a5d775d765d755d735d725d715d70,0x5da95da55da45da35da25da15da05d9a5d995d985d975d965d955d8e5d875d85,0x5dc75dc65dc55dc45dc35dc25dc15dc05dbf5dbe5dbd5dbc5dbb5dba5db95db2,0x5dec5deb5de15ddd5ddb5dd85dd75dd65dd55dce5dcd5dcc5dcb5dca5dc95dc8,0x5e0b5e0a5e085e075e065e055e045e035e025e015e005dff5df55def5dee5ded,0x5e3a5e395e385e375e365e355e345e335e325e315e2a5e215e1e5e1a5e0f5e0c,0x5e5f5e585e555e545e505e4f5e4e5e465e455e435e405e3f5e3e5e3d5e3c5e3b,0x5ecc5ecb5ec85ebe5ebc5ebb5eba5eb95eb85eb75e9a5e895e7e5e775e645e63,0x5edf5ede5edd5ed95ed85ed75ed65ed55ed45ed35ed25ed15ed05ecf5ece5ecd,0x5ef35ef15ef05eef5eed5eec5eeb5eea5ee95ee85ee75ee65ee55ee45ee35ee1,0x5f4b5f495f395f1d5f195f165f0f5f0c5f0b5f095f065f045f035efa5ef95ef5,0x5f6a5f675f665f635f5d5f5c5f5b5f595f585f565f545f525f505f4f5f4d5f4c,0x5f895f875f865f855f845f835f825f815f805f7f5f7e5f7d5f7c5f7b5f745f6b,0x5fb15faf5fae5fad5fa45fa35f9f5f9e5f9d5f9a5f995f985f905f8d5f8c5f8a,0x600260015fe45fd75fd65fd45fd35fd05fcc5fca5fc65fc45fc35fc25fb45fb3,0x601a601960186017601660156012600f600e600c600b60086007600560046003,0x602e602d602c602b602860276026602560246023602260216020601e601d601b,0x603f603e603d603c603b603a603960376036603560346033603260316030602f,0x60636060605f60596056605560546053604f604e604d604a6047604660446040,0x609c609b609a609960976096609560946093608f60896083606d606a60676066,0x60d660d560d460d360b560b460b360b060a760a660a560a460a260a0609f609d,0x60ec60eb60ea60e960e860e760e460e260e160df60de60dd60da60d960d860d7,0x610060ff60fd60fa60f860f760f660f560f460f360f260f160f060ef60ee60ed,0x61196111610f610e610d610c610b610961086107610661056104610361026101,0x61656164615b615561526139613561326131612b61286127612661246121611f,0x6177617661756174617361726171616f616e616d616c616b6169616861676166,0x6190618f618e618d618c618b618a618961876186618561836182617f61796178,0x61a561a461a361a261a161a0619f619e619d619b619a61976196619561946193,0x61e461e361df61d961d361cf61b761b661b361b161af61ad61aa61a961a861a6,0x61f761f661f561f461f361f261f161f061ef61ed61ec61eb61ea61e961e761e6]
private def rank9 : Array Nat := #[0x62786277627662756274627362726271626f62056204620362026201620061fd,0x629862976296629562946293628c628362826281627e627d627c627b627a6279,0x62a862a762a662a562a462a362a262a162a0629f629e629d629c629b629a6299,0x62d362ca62c962c862c762c662c562bf62be62bc62bb62b662b362b262b162b0,0x62ed62ec62e962e862e762e562e362e262e062df62de62dc62db62da62d962d4,0x6324632363216320631f631e631d631c631b631a631962fc62f962f662f162ef,0x633a6339633863376336633563346333633263316330632f632e632d632a6327,0x634c634b634a63496348634763466345634463436340633f633e633d633c633b,0x636763666365635f635c635b6357635663556354635363526351634f634e634d,0x63986384637f637b63796378637763756371636f636e636c636b636a63696368,0x63b963b863b763b563b463b363b263b163b063af63ae63ad63ac63ab63a1639b,0x63ef63ee63ed63ec63eb63cd63cc63c963c863c563bf63be63bd63bc63bb63ba,0x6407640664056404640364026401640063ff63fc63f963f663f563f263f163f0,0x641a6419641864176416641564126410640f640e640d640c640b640a64096408,0x643864376431642e6427642664256424642364216420641f641e641d641c641b,0x646a64536450644d644a64496446644364416440643f643e643d643c643a6439,0x648a64896487648664856484648364816480647f647e647d647b64736470646d,0x64a464a364a264a1649f649e649b649a649764916490648f648e648d648c648b,0x64c764c564c264c164c064b664b564b264af64ae64ac64ab64a864a764a664a5,0x65026501650064ff64fe64fd64fc64fb64fa64f464f164ee64ec64d464ce64cb,0x651865156512650f650e650d650c650b650a6509650865076506650565046503,0x659265916590658f658e658d658c658b658a65896587651d651c651b651a6519,0x65c365c065bf65be65bd65bc65bb65ba65b9659b659a65996596659565946593,0x65d965d865d765d665d565d465d365d265d165d065cf65ce65cd65ca65c765c4,0x65ec65eb65ea65e965e865e765e665e565e465e065df65de65dd65dc65db65da,0x660a660766066605660265ff65f765f665f565f465f365f265f165ef65ee65ed,0x664c664b66476641663e663b6638661e66186617661566146611660e660d660b,0x665e665d665c665b665a66596658665766556654665366526651664f664e664d,0x667a66796676667566746673667266716670666f666d666c666966686665665f,0x669c6695669366926690668f668e668b668966886687668466836680667d667c,0x66d366d266d166d066cf66ce66cd66cc66cb66ca66c966c566c266bf66bb66b9,0x66e966e866e766e666e366e066dd66dc66db66da66d966d866d766d666d566d4]
private def rank10 : Array Nat := #[0x6763676267616760675f675e675d675c675b675a675967586757675566eb66ea,0x67cf67ce67cd67cc67cb67ca67c967c867c767c667c567bb6769676867676764,0x67e467e367e267e167df67dc67d967d867d767d667d567d467d367d267d167d0,0x685c685b685a685968586857685668556854685368516850684367e767e667e5,0x6873687268716870686f686e686d686c686b6865686468636860685f685e685d,0x688568846883688268816880687f687e687c687a687968786877687668756874,0x689568946893689268916890688f688e688d688c688b688a6889688868876886,0x68a868a768a668a568a368a268a0689e689d689c689b689a6899689868976896,0x68d568d468d368d268d168d068cf68ce68cd68ca68c668c368c068ab68aa68a9,0x693469336932693168e368e268e168de68dd68dc68db68da68d968d868d768d6,0x695b695a6959695869576956695569546953695269516950694f693769366935,0x696b696a6969696869676966696569646963696269616960695f695e695d695c,0x6980697f697e697d697c697b697a6978697669756974697269716970696f696e,0x6990698f698e698d698c698b698a698969886987698669856984698369826981,0x69a269a169a0699f699e699c699b699a69996998699769966994699369926991,0x69c469c069bd69bb69ba69b769b569b469b269b169b069af69a869a669a569a4,0x69da69d769d669d569d469d369d269d069cd69cc69cb69ca69c969c869c769c6,0x6a1d6a1c6a1b6a1a69ec69eb69ea69e869e669e569e469e269df69de69dd69dc,0x6a336a306a2f6a2e6a2d6a2c6a2b6a2a6a276a246a236a226a216a206a1f6a1e,0x6a546a536a4b6a496a486a456a436a426a416a406a3d6a3a6a396a386a376a36,0x6a666a656a646a636a626a616a606a5f6a5e6a5d6a5c6a596a586a576a566a55,0x6a776a766a756a746a736a726a716a706a6f6a6d6a6c6a6b6a6a6a696a686a67,0x6a8a6a896a886a856a846a836a826a816a806a7f6a7e6a7c6a7b6a7a6a796a78,0x6a9d6a9c6a9b6a9a6a996a986a976a966a956a946a936a916a8f6a8e6a8c6a8b,0x6ab86ab76ab66ab56ab46aae6aac6aab6aaa6aa96aa86aa76aa66aa46aa06a9e,0x6ae16ae06adf6ade6ad96ad66ad26acd6aca6ac56ac46ac26ac16ac06abb6aba,0x6af36af26af16af06aef6aee6aed6aec6aeb6aea6ae96ae86ae76ae66ae36ae2,0x6b066b056b046b036b006aff6afe6afc6afb6afa6af96af86af76af66af56af4,0x6b1c6b1b6b1a6b196b186b146b136b116b0f6b0e6b0d6b0c6b0b6b0a6b096b08,0x6b986b976b3c6b376b336b326b2d6b2c6b2a6b286b276b236b226b206b1e6b1d,0x6bab6baa6ba96ba76ba66ba56ba46ba36ba26ba16ba06b9f6b9c6b9b6b9a6b99,0x6bc56bc06bbd6bbc6bb96bb86bb76bb66bb46bb36bb26bb16bb06bae6bad6bac]
private def rank11 : Array Nat := #[0x6be36be26be16bdc6bd96bd86bd56bd36bd26bd06bce6bcd6bca6bc86bc76bc6,0x6c086c076c066c006bfe6bfd6bfc6bf96bf76bf66bef6bee6bed6be86be76be5,0x6c946c936c926c916c8e6c8d6c8c6c8b6c8a6c896c706c1b6c1a6c196c0f6c0a,0x6ca96ca86ca76ca66ca26ca16ca06c9f6c9e6c9d6c9a6c996c986c976c966c95,0x6ccc6ccb6cca6cc86cc66cc36cc26cc16cbe6cb86cb46cb36caf6cae6cad6cac,0x6cf46cf36cef6ced6cec6ce96ce76ce66ce56ce26cda6cd86cd76cd06ccf6ccd,0x6d196d186d176d136d0f6d0d6d0a6d096d086d046d026d016cff6cfa6cf86cf5,0x72c872c772c472c172c072bd72ba72b96d2d6d2c6d2a6d256d226d1e6d1c6d1a,0x72d972d772d672d572d472d372d272d172d072cf72ce72cd72cc72cb72ca72c9,0x72f672f472f072ed72eb72ea72e972e772e372e172e072df72dd72dc72db72da,0x7308730773067304730373027301730072ff72fe72fc72fb72fa72f972f872f7,0x733573347333733273317330732f732e73117310730f730e730d730c730a7309,0x7348734773467345734373427340733f733e733d733c733b7339733873377336,0x736373627361735e735d735c735b735a7359735373517350734e734d734b734a,0x73747373737273717370736f736e736c736b736a736973687367736673657364,0x7387738673857384738373827381737f737e737c737b737a7379737873767375,0x73987397739673957394739273917390738f738e738d738c738b738a73897388,0x73aa73a873a773a673a573a473a373a273a173a0739e739d739c739b739a7399,0x73c173c073bf73be73ba73b973b873b673b473b273b073af73ae73ad73ac73ab,0x73d373d273d173d073cf73ce73cd73cc73cb73ca73c973c873c773c673c573c2,0x73e773e673e573e373e173e073df73de73dd73dc73db73d973d873d773d673d4,0x7402740173ff73fe73fa73f873f773f673f573f273f173f073ef73eb73ea73e8,0x7413741274117410740e740d740c740b740a7409740874077406740574047403,0x7426742574247423742274217420741c741b741a741974187417741674157414,0x744a744974487446743c743a74387436743474317430742f742e742c74287427,0x745d745c745b745a745974587456745574547453745274517450744f744c744b,0x746e746d746c746b746a746974687467746674657464746274617460745f745e,0x7480747f747e747d747c747b747a74797476747574747473747274717470746f,0x7494749374927490748f748e748d748c748b748a748974887485748374827481,0x7505750475037502750174a674a374a1749f749b749a74997498749774967495,0x75197518751775167515751475137510750f750e750d750c750b750a75097508,0x752a752975287527752675257524752375227521751f751e751d751c751b751a]
private def rank12 : Array Nat := #[0x753e753d7539753875377536753575347533753275317530752f752d752c752b,0x755475537552754b754a7549754875477546754575447543754275417540753f,0x75657564756375627561755f755e755d755c755b755a75597558755775567555,0x75f37584757e757975777576756f756e756d756c756b756a7569756875677566,0x7610760f760d760c760b760a7609760875fd75fc75fb75fa75f775f675f575f4,0x7625762376227621761f761e761d761c761a7619761876177614761376127611,0x7643764276417640763e763d763c763b763876367633762f762e762c76287626,0x7662765f765e765d765c765a7659765876577652764f764c764a764976477646,0x76787677767576747673767276717670766f766e766d766c7668766676657663,0x79fb79fa79f779f679f479f279f1769c7696768f768c768a76897680767d767b,0x7a167a157a137a127a117a107a0f7a0d7a0c7a0b7a0a7a097a077a037a0279fd,0x7a397a387a377a357a347a327a317a307a2f7a2e7a2d7a2c7a1a7a197a187a17,0x7a537a527a4f7a4e7a4d7a4c7a4b7a457a437a427a417a407a3f7a3d7a3c7a3a,0x7a667a657a647a637a617a607a5e7a5d7a5c7a5b7a5a7a587a577a567a557a54,0x7a777a767a757a747a727a717a707a6f7a6e7a6d7a6c7a6b7a6a7a697a687a67,0x7a897a887a877a867a847a837a827a817a807a7f7a7e7a7c7a7b7a7a7a797a78,0x7a9e7a9d7a9c7a9b7a9a7a997a987a957a947a937a927a8f7a8e7a8d7a8c7a8a,0x7ab37ab07aaf7aae7aad7aab7aaa7aa97aa87aa67aa57aa47aa37aa17aa07a9f,0x7ac77ac67ac57ac47ac37ac27ac17ac07abf7abe7abd7abc7ab87ab67ab57ab4,0x7ad77ad67ad57ad47ad37ad27ad17ad07acf7ace7acd7acc7acb7aca7ac97ac8,0x7ae77ae67ae57ae47ae37ae27ae17ae07adf7ade7add7adc7adb7ada7ad97ad8,0x7af77af67af57af47af37af27af17af07aef7aee7aed7aec7aeb7aea7ae97ae8,0x7b0a7b087b077b067b057b047b037b027b017b007aff7afe7afd7afc7af97af8,0x7b1b7b1a7b197b177b167b157b147b137b127b117b107b0f7b0e7b0d7b0c7b0b,0x7b2c7b2b7b2a7b297b287b277b267b257b247b237b217b207b1f7b1e7b1d7b1c,0x7b447b427b417b407b3f7b3e7b3c7b387b377b367b347b337b327b317b307b2e,0x7b557b547b537b527b507b4f7b4e7b4d7b4c7b4b7b4a7b497b487b477b467b45,0x7b667b657b647b637b627b617b607b5f7b5e7b5c7b5b7b5a7b597b587b577b56,0x7b797b787b777b767b757b747b737b727b717b707b6f7b6e7b6d7b6c7b6a7b68,0x7b8b7b8a7b897b887b877b867b837b827b817b807b7f7b7e7b7d7b7c7b7b7b7a,0x7b9c7b9b7b9a7b997b987b977b957b947b937b927b917b907b8f7b8e7b8d7b8c,0x7baf7bae7bad7bac7baa7ba97ba87ba77ba67ba57ba47ba27ba07b9f7b9e7b9d]
private def rank13 : Array Nat := #[0x7bc17bc07bbf7bbe7bbd7bbc7bbb7bb87bb77bb67bb57bb47bb37bb27bb17bb0,0x7bd37bd27bd17bd07bcf7bce7bcc7bcb7bc97bc87bc77bc67bc57bc47bc37bc2,0x7bec7beb7be97be87be77be67be57be37bde7bdd7bdc7bdb7bd77bd67bd57bd4,0x7bfc7bfb7bfa7bf97bf87bf77bf67bf57bf47bf37bf27bf17bf07bef7bee7bed,0x7c0c7c0b7c0a7c097c087c077c067c057c047c037c027c017c007bff7bfe7bfd,0x7c1f7c1e7c1d7c1c7c1b7c197c187c177c157c137c127c117c107c0f7c0e7c0d,0x7c2f7c2e7c2d7c2c7c2b7c2a7c297c287c277c267c257c247c237c227c217c20,0x7c487c477c467c457c447c427c417c407c3f7c3c7c3b7c3a7c397c347c317c30,0x7c5e7c5d7c5b7c5a7c597c587c567c557c547c537c507c4f7c4e7c4c7c4b7c49,0x7c747c737c727c717c707c6f7c6d7c6c7c6b7c6a7c697c677c647c627c617c5f,0x7c857c847c827c817c807c7f7c7e7c7d7c7c7c7b7c7a7c797c787c777c767c75,0x7c957c947c937c927c917c907c8f7c8e7c8d7c8c7c8b7c8a7c897c887c877c86,0x7ca77ca67ca57ca47ca37ca27ca17ca07c9f7c9e7c9c7c9b7c9a7c987c977c96,0x7cbc7cba7cb97cb87cb77cb67cb57cb07caf7cae7cad7cac7cab7caa7ca97ca8,0x7d6d7d6a7d697d687d677d567d497d357d347d337d327d317d2e7d2d7d2c7d2b,0x7d857d837d807d7f7d7e7d7d7d7c7d7b7d7a7d777d767d757d717d707d6f7d6e,0x7da57da17da07d9f7d9d7d9c7d9a7d997d987d967d937d927d8d7d8c7d8b7d8a,0x7dcd7dc57dc37dc07dbe7dbd7dbc7dba7db67db47db37db17db07daf7dad7da8,0x7f7f7f7d7f7c7f7a7f787f777f767f6b7f687f677f647f607dd47dd37dd27dd1,0x7f9b7f9a7f997f987f967f957f937f927f8e7f8d7f8c7f8b7f857f837f827f80,0x7fac7fab7faa7fa97fa87fa77fa57fa47fa37fa27fa17fa07f9f7f9e7f9d7f9c,0x7fc17fc07fbd7fbc7fbb7fb87fb77fb67fb57fb37fb27fb17fb07faf7fae7fad,0x7fd87fd77fd67fd57fd17fcf7fce7fcd7fcc7fc97fc87fc77fc67fc47fc37fc2,0x7fe87fe77fe67fe57fe47fe37fe27fe17fe07fdf7fde7fdd7fdc7fdb7fda7fd9,0x7ff87ff77ff67ff57ff47ff37ff27ff17ff07fef7fee7fed7fec7feb7fea7fe9,0x800b800a800980088007800680038002800180007fff7ffe7ffd7ffc7ffa7ff9,0x801d801c801b801a801980188016801580148013801280118010800f800e800c,0x8030802f802e802d802c802b80298028802780268025802380218020801f801e,0x80418040803f803e803d803c803b803a80398038803780358034803380328031,0x805380528051804f804e804d804c804b804a8049804780468045804480438042,0x8063806280618060805f805e805d805c805b805a805980588057805680558054,0x807680758074807280718070806f806e806d806c806b806a8067806680658064]
private def rank14 : Array Nat := #[0x8087808680858084808380818080807f807e807d807c807b807a807980788077,0x80998098809780968094809380918090808f808e808d808c808b808a80898088,0x80ab80aa80a980a880a780a680a580a480a380a0809f809e809d809c809b809a,0x80bb80ba80b980b880b780b680b580b480b380b280b180b080af80ae80ad80ac,0x80cd80cb80c980c880c780c680c580c480c380c280c180c080bf80be80bd80bc,0x80de80dd80dc80db80da80d980d880d780d680d580d480d380d280d180cf80ce,0x80f480f180f080ef80ee80ea80e980e780e680e580e480e380e280e180e080df,0x81058104810381028101810080fe80fd80fc80fb80fa80f980f880f780f680f5,0x811681158113811281118110810f810e810d810c810b810a8109810881078106,0x81278126812581248123812281218120811e811d811c811b811a811981188117,0x8139813881378136813581348133813281318130812f812d812c812b81298128,0x814d814b814a8149814881478146814581418140813f813e813d813c813b813a,0x81be81bd81bc81b981b881b781b681b581b181b081af81ae81ad81aa81a981a8,0x81d181cf81ce81cd81cc81cb81ca81c981c881c781c681c581c481c381c081bf,0x81e981e881e781e681e581e281e181e081dc81db81da81d981d881d581d481d2,0x820382028201820081ff81fe81fd81fc81fb81f781f081ef81ee81ec81eb81ea,0x821b821a8215821482138212820f820e820d820c820b820a8209820682058204,0x829c829b829a822b8229822882278226822582248223822282218220821e821c,0x82ec82e982d782d682d582d482ca82c582c482b782a482a382a282a182a0829f,0x830e830d830c830b830a83098308830783068305830483038301830082ff82fe,0x83268325832483228321831e831d831b831a831983188314831283118310830f,0x833c833b833a833983388337833683358333833283318330832f832e832d832c,0x836e836383628361834983488347834683458343834283418340833f833e833d,0x8391838e838a83898388838583848383837f837e837c83798378837783758370,0x83a783a683a583a483a383a283a183a0839f839e839d839c8398839683958393,0x83b883b783b583b483b383b283b183b083af83ae83ad83ac83ab83aa83a983a8,0x83cb83ca83c983c883c783c683c583c483c383c183c083bd83bc83bb83ba83b9,0x83de83dd83dc83db83da83d983d883d783d683d483d383d283d183d083ce83cc,0x83ee83ed83ec83eb83ea83e983e883e783e683e583e483e383e283e183e083df,0x83fe83fd83fc83fb83fa83f983f883f783f683f583f483f383f283f183f083ef,0x84118410840f840e840d840c840b840a840884078406840384028401840083ff,0x8423842284218420841f841e841d841b841a8418841784168415841484138412]
private def rank15 : Array Nat := #[0x843584348433843284318430842f842e842d842c842b842a8427842684258424,0x844584448443844284418440843f843e843d843c843b843a8439843884378436,0x845684558454845284518450844f844e844d844c844b844a8449844884478446,0x8466846584648463846284618460845f845e845d845c845b845a845984588457,0x8479847884778476847584748473847284718470846f846d846c846b846a8467,0x848b848a84898487848684858483848284818480847f847e847d847c847b847a,0x849b849a8499849884978496849584948493849284918490848f848e848d848c,0x84be84bc84b684b284b084ae84a884a784a684a584a484a384a284a184a0849f,0x84d284d184d084cf84ce84cd84cc84cb84ca84c884c484c384c284c184c084bf,0x84e684e384e284e184e084df84de84dc84db84da84d984d884d784d684d584d4,0x84fd84fc84f884f784f684f584f484f184f084ee84ed84ec84eb84e984e884e7,0x851e851d851a85138511850f850e850d850c850b850a85088505850484ff84fe,0x852f852e852d852c852a8529852885278526852585248523852285218520851f,0x854585448543854285418540853f853d85388537853685358534853285318530,0x85ae85ad85aa85a9859685958586854f854e854d854c854b854a854885478546,0x85e685e585e485e285e185e085df85cd85ca85c985c885be85b285b185b085af,0x85fa85f985f585f385f285f185f085ef85ee85ed85ec85eb85ea85e985e885e7,0x86118610860f860e860d860786068605860486038602860185fe85fd85fc85fb,0x86218620861f861e861d861c861b861a86198618861786168615861486138612,0x865d865c86598658864b86488642862a86298628862786268625862486238622,0x867e867d867b867a867986778671866e866c866b86678665866486638660865e,0x869386918690868f868e868d868c868b868a8689868786868685868386828681,0x86aa86a986a886a286a186a0869d869c869b869a869986988697869686958694,0x86bf86bd86bc86bb86b886b786b686b586b286b186b086af86ae86ad86ac86ab,0x86d386d286d186cf86ce86cd86cc86cb86ca86c986c886c786c686c586c386c1,0x86e386e286e186e086df86de86dd86dc86db86da86d986d886d786d686d586d4,0x86fb86fa86f986f886f786f686f586f486f386f286f186f086e986e886e786e6,0x870e870d870c870b870a870987088707870687028701870086ff86fe86fd86fc,0x872b872987288727872687258724872387228721871f871b8719871787158713,0x873b873a8739873887378736873587348733873287318730872f872e872d872c,0x874d874c874b874a87478746874587448743874287418740873f873e873d873c,0x876687658764876387628760875f875e875d875c875b875a875987588757874e]
private def rank16 : Array Nat := #[0x877d877c877b877987788777877287718770876f876c876b876a876987688767,0x87a987a7879b8797878d878887878786878587848783878287818780877f877e,0x87c287c187c087bf87be87bd87bb87b987b787b587af87ae87ad87ac87ab87aa,0x87d487d187d087cf87ce87cd87cc87cb87ca87c987c887c787c687c587c487c3,0x87f187f087ef87ee87ed87ec87eb87ea87e987e887e787d987d887d787d687d5,0x880888078806880588048801880087ff87fe87fd87fc87f687f587f487f387f2,0x881e881d881c881b881a881988178816881588148813881288118810880a8809,0x8845882d882c882b882a8829882888278826882588248823882288218820881f,0x886d886b886a88698868886788648862885e885c885b88588855885188488846,0x88898887888388818880887e887b887a8879887888778876887588748873886f,0x889e889d889c889b889a88988896889588948893889288918890888f888e888b,0x88b388af88ae88ad88ac88ab88aa88a988a888a788a688a588a488a388a2889f,0x88cc88cb88ca88c788c588c388c188bd88bb88ba88b988b888b788b688b588b4,0x88dd88dc88db88da88d988d888d788d688d588d488d288d188d088cf88ce88cd,0x88ef88ee88ed88ec88eb88ea88e988e888e588e488e388e288e188e088df88de,0x890389028901890088fb88fa88f988f888f788f688f588f488f388f288f188f0,0x8923891389118910890f890e890d890c890b890a890989088907890689058904,0x893b893a8939893889378936893489328930892f892e892c892b892989278925,0x894d894c8949894889478946894589448943894289418940893f893e893d893c,0x895e895d895c895b895a895989588956895589548953895289518950894f894e,0x8973897289718970896f896e896d896c8966896589648963896289618960895f,0x8983898289818980897f897e897d897c897b897a897989788977897689758974,0x89be89bd89bc89bb89b789ab89a989a889a689a1898989888987898689858984,0x89e289e189e089dc89cc89cb89ca89c989c889c789c589c389c289c189c089bf,0x89f289f189f089ef89ee89ed89ec89eb89ea89e989e889e789e689e589e489e3,0x8a258a248a208a1e8a1c8a1a8a1689fb89fa89f989f889f789f689f589f489f3,0x8a3a8a398a388a378a368a358a348a338a328a318a308a2f8a2e8a2a8a288a26,0x8a918a908a8e8a8c8a898a878a858a848a838a418a408a3f8a3e8a3d8a3c8a3b,0x8aab8aaa8aa98aa88aa78aa68aa58aa48aa38aa18a9f8a9d8a9b8a9a8a998a98,0x8ac88ac68ac48ac28ac08abf8abe8abd8abc8abb8aba8ab08aaf8aae8aad8aac,0x8ad98ad88ad78ad68ad58ad48ad38ad28ad18ad08acf8ace8acd8acc8acb8aca,0x8af78af68af58af48af38af28af18af08aef8aee8adf8ade8add8adc8adb8ada]
private def rank17 : Array Nat := #[0x8b248b238b228b218b208b1f8b1e8b1d8b1b8b198b178b168b148b128b108b0f,0x8b388b378b368b358b348b338b328b318b308b2f8b2e8b2c8b2a8b288b268b25,0x8b488b478b468b458b448b438b428b418b408b3f8b3e8b3d8b3c8b3b8b3a8b39,0x8b6f8b6e8b6d8b6c8b6b8b6a8b698b688b678b668b658b648b638b628b618b49,0x8ba38ba28ba18ba08b768b758b748b738b728b718b70]
def ranks : Array (Array Nat) := #[rank0,rank1,rank2,rank3,rank4,rank5,rank6,rank7,rank8,rank9,rank10,rank11,rank12,rank13,rank14,rank15,rank16,rank17]

def original (j : Nat) :=
  let w := (((ranks[j/512]?).getD #[])[j/16%32]?).getD 0
  (w >>> (16*(j%16)))%65536
def read (j : Nat) := rule (original j)
theorem tableModels {h : Coloring} (pk : W40Coloring.Packet h) (hn : ¬ W40Coloring.Outcome h)
    (hu : W40Rules.UnitsHold h W40Rules.fixedUnits) (j : Nat) :
    modelsClause (fun n => W40Rules.atomValue h (W40GuardedRows.decode n)) (read j) := rule_ok pk hn hu _
def members := (List.range 1899).map regionAt
end W40Joint

namespace W40SeedUnion
open W40MaskTrie

/-- Combine the facts of two independently populated ranges of geometric cases. -/
def join : Trie → Trie → Trie
  | .empty, b => b
  | a, .empty => a
  | .node x l r, .node y m n => .node (x ||| y) (join l m) (join r n)

theorem get_join (a b : Trie) (key : Nat) :
    get (join a b) key = get a key ||| get b key := by
  induction a generalizing b key with
  | empty => simp [join,W40MaskTrie.get]
  | node x l r il ir =>
    cases b with
    | empty => simp [join,W40MaskTrie.get]
    | node y m n =>
      cases key with
      | zero => rfl
      | succ k =>
        simp only [join,W40MaskTrie.get]
        split
        · exact il _ _
        · exact ir _ _

theorem good_join {v : Nat → Bool} {r : Nat} {a b : Trie}
    (left : Good v r a) (right : Good v r b) : Good v r (join a b) := by
  intro l hit
  rw [get_join,Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (left l) (right l)
end W40SeedUnion

namespace W40TrieSeed
open W40PackedBoard W40SharedWorlds W40Joint

def slice (offset count : Nat) := (List.range count).map fun j => regionAt (offset+j)

theorem slice_join (i n m : Nat) : slice i (n+m) = slice i n ++ slice (i+n) m := by
  simp [slice,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem size_join (xs ys : List Region) : size (xs ++ ys) = size xs + size ys := by
  induction xs with
  | nil => simp [size]
  | cons x xs ih => simp [size,ih,Nat.add_assoc]

theorem populate_join (xs ys : List Region) (base : Nat) (b : Board) :
    populate (xs ++ ys) base b = populate ys (base+size xs) (populate xs base b) := by
  induction xs generalizing base b with
  | nil => simp [populate,size]
  | cons x xs ih => simp only [List.cons_append,populate,size,ih,Nat.add_assoc]

structure Prefix (regions width : Nat) where
  worlds : Nat
  board : Board
  worlds_eq : size (slice 0 regions) = worlds
  board_eq : populate (slice 0 regions) 0 ⟨width,.empty⟩ = board

def empty (width : Nat) : Prefix 0 width := ⟨0,⟨width,.empty⟩,rfl,rfl⟩

def extend {n width : Nat} (prev : Prefix n width) (m cnt : Nat)
    (amount : size (slice n m) = cnt)
    (cache : {b : Board // populate (slice n m) prev.worlds prev.board = b}) :
    Prefix (n+m) width where
  worlds := prev.worlds + cnt
  board := cache.val
  worlds_eq := by
    rw [slice_join, Nat.zero_add, size_join, prev.worlds_eq, amount]
  board_eq := by
    rw [slice_join, Nat.zero_add, populate_join, Nat.zero_add, prev.worlds_eq, prev.board_eq]
    exact cache.property

end W40TrieSeed

namespace W40DisjointSeed
open W40PackedBoard W40SharedWorlds W40TrieSeed W40Joint

theorem fit_append (v : Nat → Bool) (world base : Nat) (xs ys : List Region) :
    AllFit v world base (xs ++ ys) ↔ AllFit v world base xs ∧
      AllFit v world (base + size xs) ys := by
  induction xs generalizing base with
  | nil => simp [AllFit,size]
  | cons c cs ih =>
    simp only [List.cons_append,AllFit,size,ih,Nat.add_assoc,and_assoc]

structure Piece (offset count base span : Nat) where
  board : Board
  span_eq : size (slice offset count) = span
  good : ∀ v world, AllFit v world base (slice offset count) → Good v world board

def independently (offset count base span width : Nat)
    (span_eq : size (slice offset count) = span)
    (cache : {b : Board // populate (slice offset count) base ⟨width,.empty⟩ = b}) :
    Piece offset count base span where
  board := cache.val
  span_eq := span_eq
  good := by
    intro v world legal
    rw [← cache.property]
    exact populate_good _ _ _ _ _ (W40MaskTrie.empty_good v world) legal

def combine {i n m base nx ny : Nat} (width : Nat)
    (left : Piece i n base nx) (right : Piece (i+n) m (base+nx) ny)
    (cache : {t : W40MaskTrie.Trie // W40SeedUnion.join left.board.bits right.board.bits = t}) :
    Piece i (n+m) base (nx+ny) where
  board := ⟨width,cache.val⟩
  span_eq := by rw [slice_join,size_join,left.span_eq,right.span_eq]
  good := by
    intro v world legal
    rw [slice_join,fit_append,left.span_eq] at legal
    change W40MaskTrie.Good v world cache.val
    rw [← cache.property]
    exact W40SeedUnion.good_join (left.good v world legal.1) (right.good v world legal.2)

theorem all_good {count width : Nat} (p : Piece 0 count 0 width) (v : Nat → Bool) (world : Nat)
    (fit : AllFit v world 0 ((List.range count).map regionAt)) :
    Good v world p.board := by
  apply p.good
  simpa only [slice,Nat.zero_add] using fit

end W40DisjointSeed

namespace Disjoint0x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 32 0 55 := independently 0 32 0 55 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint0x32

namespace Disjoint32x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 32 32 55 129 := independently 32 32 55 129 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint32x32

namespace Disjoint64x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 64 32 184 112 := independently 64 32 184 112 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint64x32

namespace Disjoint96x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 96 32 296 276 := independently 96 32 296 276 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint96x32

namespace Disjoint128x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 128 32 572 100 := independently 128 32 572 100 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint128x32

namespace Disjoint160x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 160 32 672 83 := independently 160 32 672 83 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint160x32

namespace Disjoint192x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 192 32 755 144 := independently 192 32 755 144 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint192x32

namespace Disjoint224x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 224 32 899 45 := independently 224 32 899 45 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint224x32

namespace Disjoint256x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 32 944 40 := independently 256 32 944 40 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint256x32

namespace Disjoint288x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 288 32 984 456 := independently 288 32 984 456 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint288x32

namespace Disjoint320x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 320 32 1440 407 := independently 320 32 1440 407 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint320x32

namespace Disjoint352x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 352 32 1847 151 := independently 352 32 1847 151 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint352x32

namespace Disjoint384x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 384 32 1998 158 := independently 384 32 1998 158 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint384x32

namespace Disjoint416x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 416 32 2156 350 := independently 416 32 2156 350 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint416x32

namespace Disjoint448x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 448 32 2506 363 := independently 448 32 2506 363 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint448x32

namespace Disjoint480x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 480 32 2869 223 := independently 480 32 2869 223 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint480x32

namespace Disjoint512x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 32 3092 78 := independently 512 32 3092 78 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint512x32

namespace Disjoint544x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 544 32 3170 422 := independently 544 32 3170 422 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint544x32

namespace Disjoint576x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 576 32 3592 443 := independently 576 32 3592 443 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint576x32

namespace Disjoint608x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 608 32 4035 391 := independently 608 32 4035 391 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint608x32

namespace Disjoint640x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 640 32 4426 170 := independently 640 32 4426 170 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint640x32

namespace Disjoint672x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 672 32 4596 189 := independently 672 32 4596 189 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint672x32

namespace Disjoint704x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 704 32 4785 480 := independently 704 32 4785 480 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint704x32

namespace Disjoint736x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 736 32 5265 97 := independently 736 32 5265 97 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint736x32

namespace Disjoint768x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 32 5362 314 := independently 768 32 5362 314 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint768x32

namespace Disjoint800x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 800 32 5676 286 := independently 800 32 5676 286 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint800x32

namespace Disjoint832x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 832 32 5962 262 := independently 832 32 5962 262 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint832x32

namespace Disjoint864x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 864 32 6224 183 := independently 864 32 6224 183 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint864x32

namespace Disjoint896x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 896 32 6407 206 := independently 896 32 6407 206 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint896x32

namespace Disjoint928x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 928 32 6613 278 := independently 928 32 6613 278 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint928x32

namespace Disjoint960x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 960 32 6891 204 := independently 960 32 6891 204 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint960x32

namespace Disjoint992x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 992 32 7095 120 := independently 992 32 7095 120 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint992x32

namespace Disjoint1024x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 32 7215 476 := independently 1024 32 7215 476 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1024x32

namespace Disjoint1056x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1056 32 7691 371 := independently 1056 32 7691 371 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1056x32

namespace Disjoint1088x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1088 32 8062 406 := independently 1088 32 8062 406 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1088x32

namespace Disjoint1120x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1120 32 8468 194 := independently 1120 32 8468 194 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1120x32

namespace Disjoint1152x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1152 32 8662 226 := independently 1152 32 8662 226 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1152x32

namespace Disjoint1184x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1184 32 8888 228 := independently 1184 32 8888 228 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1184x32

namespace Disjoint1216x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1216 32 9116 563 := independently 1216 32 9116 563 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1216x32

namespace Disjoint1248x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1248 32 9679 171 := independently 1248 32 9679 171 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1248x32

namespace Disjoint1280x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 32 9850 240 := independently 1280 32 9850 240 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1280x32

namespace Disjoint1312x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1312 32 10090 452 := independently 1312 32 10090 452 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1312x32

namespace Disjoint1344x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1344 32 10542 259 := independently 1344 32 10542 259 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1344x32

namespace Disjoint1376x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1376 32 10801 301 := independently 1376 32 10801 301 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1376x32

namespace Disjoint1408x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1408 32 11102 246 := independently 1408 32 11102 246 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1408x32

namespace Disjoint1440x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1440 32 11348 525 := independently 1440 32 11348 525 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1440x32

namespace Disjoint1472x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1472 32 11873 191 := independently 1472 32 11873 191 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1472x32

namespace Disjoint1504x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1504 32 12064 216 := independently 1504 32 12064 216 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1504x32

namespace Disjoint1536x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 32 12280 410 := independently 1536 32 12280 410 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1536x32

namespace Disjoint1568x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1568 32 12690 315 := independently 1568 32 12690 315 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1568x32

namespace Disjoint1600x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1600 32 13005 416 := independently 1600 32 13005 416 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1600x32

namespace Disjoint1632x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1632 32 13421 364 := independently 1632 32 13421 364 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1632x32

namespace Disjoint1664x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 32 13785 613 := independently 1664 32 13785 613 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1664x32

namespace Disjoint1696x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1696 32 14398 546 := independently 1696 32 14398 546 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1696x32

namespace Disjoint1728x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1728 32 14944 372 := independently 1728 32 14944 372 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1728x32

namespace Disjoint1760x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1760 32 15316 394 := independently 1760 32 15316 394 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1760x32

namespace Disjoint1792x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 32 15710 447 := independently 1792 32 15710 447 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1792x32

namespace Disjoint1824x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1824 32 16157 550 := independently 1824 32 16157 550 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1824x32

namespace Disjoint1856x32
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1856 32 16707 466 := independently 1856 32 16707 466 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1856x32

namespace Disjoint1888x11
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1888 11 17173 156 := independently 1888 11 17173 156 17329 (by decide +kernel) (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Disjoint1888x11

namespace Joined0x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 64 0 184 := combine 17329 Disjoint0x32.chunk Disjoint32x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x64

namespace Joined64x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 64 64 184 388 := combine 17329 Disjoint64x32.chunk Disjoint96x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined64x64

namespace Joined128x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 128 64 572 183 := combine 17329 Disjoint128x32.chunk Disjoint160x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined128x64

namespace Joined192x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 192 64 755 189 := combine 17329 Disjoint192x32.chunk Disjoint224x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined192x64

namespace Joined256x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 64 944 496 := combine 17329 Disjoint256x32.chunk Disjoint288x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x64

namespace Joined320x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 320 64 1440 558 := combine 17329 Disjoint320x32.chunk Disjoint352x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined320x64

namespace Joined384x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 384 64 1998 508 := combine 17329 Disjoint384x32.chunk Disjoint416x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined384x64

namespace Joined448x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 448 64 2506 586 := combine 17329 Disjoint448x32.chunk Disjoint480x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined448x64

namespace Joined512x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 64 3092 500 := combine 17329 Disjoint512x32.chunk Disjoint544x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x64

namespace Joined576x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 576 64 3592 834 := combine 17329 Disjoint576x32.chunk Disjoint608x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined576x64

namespace Joined640x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 640 64 4426 359 := combine 17329 Disjoint640x32.chunk Disjoint672x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined640x64

namespace Joined704x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 704 64 4785 577 := combine 17329 Disjoint704x32.chunk Disjoint736x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined704x64

namespace Joined768x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 64 5362 600 := combine 17329 Disjoint768x32.chunk Disjoint800x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x64

namespace Joined832x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 832 64 5962 445 := combine 17329 Disjoint832x32.chunk Disjoint864x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined832x64

namespace Joined896x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 896 64 6407 484 := combine 17329 Disjoint896x32.chunk Disjoint928x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined896x64

namespace Joined960x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 960 64 6891 324 := combine 17329 Disjoint960x32.chunk Disjoint992x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined960x64

namespace Joined1024x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 64 7215 847 := combine 17329 Disjoint1024x32.chunk Disjoint1056x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x64

namespace Joined1088x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1088 64 8062 600 := combine 17329 Disjoint1088x32.chunk Disjoint1120x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1088x64

namespace Joined1152x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1152 64 8662 454 := combine 17329 Disjoint1152x32.chunk Disjoint1184x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1152x64

namespace Joined1216x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1216 64 9116 734 := combine 17329 Disjoint1216x32.chunk Disjoint1248x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1216x64

namespace Joined1280x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 64 9850 692 := combine 17329 Disjoint1280x32.chunk Disjoint1312x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x64

namespace Joined1344x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1344 64 10542 560 := combine 17329 Disjoint1344x32.chunk Disjoint1376x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1344x64

namespace Joined1408x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1408 64 11102 771 := combine 17329 Disjoint1408x32.chunk Disjoint1440x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1408x64

namespace Joined1472x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1472 64 11873 407 := combine 17329 Disjoint1472x32.chunk Disjoint1504x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1472x64

namespace Joined1536x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 64 12280 725 := combine 17329 Disjoint1536x32.chunk Disjoint1568x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x64

namespace Joined1600x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1600 64 13005 780 := combine 17329 Disjoint1600x32.chunk Disjoint1632x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1600x64

namespace Joined1664x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 64 13785 1159 := combine 17329 Disjoint1664x32.chunk Disjoint1696x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1664x64

namespace Joined1728x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1728 64 14944 766 := combine 17329 Disjoint1728x32.chunk Disjoint1760x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1728x64

namespace Joined1792x64
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 64 15710 997 := combine 17329 Disjoint1792x32.chunk Disjoint1824x32.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1792x64

namespace Joined1856x43
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1856 43 16707 622 := combine 17329 Disjoint1856x32.chunk Disjoint1888x11.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1856x43

namespace Joined0x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 128 0 572 := combine 17329 Joined0x64.chunk Joined64x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x128

namespace Joined128x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 128 128 572 372 := combine 17329 Joined128x64.chunk Joined192x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined128x128

namespace Joined256x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 128 944 1054 := combine 17329 Joined256x64.chunk Joined320x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x128

namespace Joined384x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 384 128 1998 1094 := combine 17329 Joined384x64.chunk Joined448x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined384x128

namespace Joined512x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 128 3092 1334 := combine 17329 Joined512x64.chunk Joined576x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x128

namespace Joined640x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 640 128 4426 936 := combine 17329 Joined640x64.chunk Joined704x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined640x128

namespace Joined768x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 128 5362 1045 := combine 17329 Joined768x64.chunk Joined832x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x128

namespace Joined896x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 896 128 6407 808 := combine 17329 Joined896x64.chunk Joined960x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined896x128

namespace Joined1024x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 128 7215 1447 := combine 17329 Joined1024x64.chunk Joined1088x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x128

namespace Joined1152x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1152 128 8662 1188 := combine 17329 Joined1152x64.chunk Joined1216x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1152x128

namespace Joined1280x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 128 9850 1252 := combine 17329 Joined1280x64.chunk Joined1344x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x128

namespace Joined1408x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1408 128 11102 1178 := combine 17329 Joined1408x64.chunk Joined1472x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1408x128

namespace Joined1536x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 128 12280 1505 := combine 17329 Joined1536x64.chunk Joined1600x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x128

namespace Joined1664x128
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1664 128 13785 1925 := combine 17329 Joined1664x64.chunk Joined1728x64.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1664x128

namespace Joined1792x107
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1792 107 15710 1619 := combine 17329 Joined1792x64.chunk Joined1856x43.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1792x107

namespace Joined0x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 256 0 944 := combine 17329 Joined0x128.chunk Joined128x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x256

namespace Joined256x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 256 256 944 2148 := combine 17329 Joined256x128.chunk Joined384x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined256x256

namespace Joined512x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 256 3092 2270 := combine 17329 Joined512x128.chunk Joined640x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x256

namespace Joined768x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 768 256 5362 1853 := combine 17329 Joined768x128.chunk Joined896x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined768x256

namespace Joined1024x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 256 7215 2635 := combine 17329 Joined1024x128.chunk Joined1152x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x256

namespace Joined1280x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1280 256 9850 2430 := combine 17329 Joined1280x128.chunk Joined1408x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1280x256

namespace Joined1536x256
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 256 12280 3430 := combine 17329 Joined1536x128.chunk Joined1664x128.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x256

namespace Joined0x512
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 512 0 3092 := combine 17329 Joined0x256.chunk Joined256x256.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x512

namespace Joined512x512
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 512 512 3092 4123 := combine 17329 Joined512x256.chunk Joined768x256.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined512x512

namespace Joined1024x512
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 512 7215 5065 := combine 17329 Joined1024x256.chunk Joined1280x256.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x512

namespace Joined1536x363
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1536 363 12280 5049 := combine 17329 Joined1536x256.chunk Joined1792x107.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1536x363

namespace Joined0x1024
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 1024 0 7215 := combine 17329 Joined0x512.chunk Joined512x512.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x1024

namespace Joined1024x875
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 1024 875 7215 10114 := combine 17329 Joined1024x512.chunk Joined1536x363.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined1024x875

namespace Joined0x1899
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
def chunk : Piece 0 1899 0 17329 := combine 17329 Joined0x1024.chunk Joined1024x875.chunk (by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)
end Joined0x1899

namespace W40DisjointInitial
open W40Joint W40PackedBoard W40SharedWorlds W40DisjointSeed
private theorem span_full {n k : Nat} (p : Piece 0 n 0 k) : size ((List.range n).map regionAt) = k := by
  simpa only [W40TrieSeed.slice,Nat.zero_add] using p.span_eq
theorem width : size members = 17329 := span_full Joined0x1899.chunk
def normalized : Board := Joined0x1899.chunk.board
set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem good (v : Nat → Bool) (r : Nat) (fit : AllFit v r 0 ((List.range 1899).map regionAt)) :
    Good v r normalized := @all_good 1899 17329 Joined0x1899.chunk v r fit
end W40DisjointInitial


namespace W40RiceTape

/-- Canonical prefix code, LSB first. Symbol 14 is an absolute rank reset. -/
def header (word : Nat) : Nat × Nat :=
  match word % 8 with
  | 0 => (3,1)
  | 1 => (3,5)
  | 2 => (3,3)
  | 3 => (3,7)
  | 4 => (3,2)
  | 5 => (3,6)
  | 6 => (3,4)
  | _ => if word % 16 == 7 then (4,0) else
    if word % 32 == 15 then (5,8) else
    if word % 64 == 31 then (6,9) else
    if word % 128 == 63 then (7,14) else
    if word % 256 == 127 then (8,10) else
    if word % 512 == 255 then (9,12) else
    if word % 1024 == 511 then (10,11) else
    (10,13)

def decode : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,base,word =>
    let (l,b) := header word
    let tail := word >>> l
    let payload := tail % (1 <<< b)
    let v := if b == 14 then payload else base + (1 <<< b) - 1 + payload
    v :: decode n (v+1) (tail >>> b)

private def chunk0 : Array (Nat × Nat) := #[(240,0x3952b114f59fe7770f8b59bbeb56a821708039e27a504f66e808b4be486394ed5030636d1dd200a77f137e74f9f4fe759e63dcb83b96998929de24c15904b1cf22dbbb668f73bbf53f0b1e8ad57e1c46848de07de5455ee590d237116886312c618e73134dd5e65ddf66b368162794e00563f777c47c4df1a0ffb0246888efd1d2fa6480af26d5bd681a28f777777676553e192f837a509391c99464f7a84328e076d19e23a9677772eb4499f4276d3d0696d6b094bf7a5a73d51970eeeeeeefc72a219ace25571c59916420f66eb85bee0177),(240,0x104333008fa0ff62cfbb50b2c15889f6c605f2da13ae9b61088c7069e0b4c40a4234efbbb7705b1edccae93e2c0010dfc59f16a207fe65282ae672c4b1397a0c60495eb86150aa2adebc831ac25ce4b9a7960b9088f0efcb808f0591e8e713d1e663a2751719c8df284baf6258687b6b622b160013fa71fe25f93757de99fd1e12fe4041c89470c3c610019398835b3ad67aca077247c94777777b97763ee0eee0d2f4ee761af72dfbe261afd4345724e01a3a47f5421816ae83e7edc03d7fc2e0e4abf8d27fd841c05995156ae9d90974d3aaa761a360315a586c3ca6a240ff4b6519c0e02d2798e4c1ff),(240,0x11d70118036b053870a2445144c5bd1892c38678f5ddd65f4f854a1378d5bba9c36e21fa70dacc4f11948aed2035d0a4bb4904cbbebe1b8082ff134c6ff9596f8970ed67e9a60e0c0a03a4169b2c179924ab135211cca43c1bade1aaf769495ea5b001c1a78ad2364cd980d0ef143bb6853e647b08d4718cf44bb990be85be007e42fbd1340b77e37dffdc8311e80a374b57f159f0d03db8f1d7dd1f5bc33c9be1dfd096c48e92857ed9f3cda9b2d5b78f3d2c4690478165287116a41855d052c866685602f59f422ac0111fd53e3a7f80e92fb3a5c1465039c7dafda12394971c7db853e64db4172ac1e8ff),(240,0xc7ddb2c4edbf89bcdbe2c3ba65429291e0c353932d23ccb4796d8436960dc5e4d84e267ffbc069a0987742b29126c6db93807b482683d30b7efc5d1e85bc8cd1190ec30a192044bf699b5e78f1ff73f71800feb9e422919c82c92b43f1864106b4175c18de13dd33db774b8f40eaa852c7d7c67a76f4eda34dcc6cdc2e46bb2392f11e14a1a69f2b14a06b7f47ba809bb90bea4293c610205fb15fd179aafe0f7e7b46fa16a9310a4f2810868da8df05cdc3571ee43d14ae69f15ab5fb921894a40d0f9ab918f2f6f14bd3d7cf26c5cab7c8ccc43a734ed5ce5aedc0e3ef7633bf62f005afc29e40f71f5fcfef8763cfd121e9274b11285355905e6ff),(240,0x1133cc047756849199abd09ecd22fa71edd6cca0d033dfdcbd868f059fc3793ec4c4bcf869f7abc6e8f7677dca53df0405a23939d5af2bddfcde3634052f72972dd55b7e474d66b3e84e58cf0e8f66ababdfb21048c96390365f84c0158b998056a3f27852fed17cd3ded4b144f12780af342ee65697e9502457870cb59e9284f6bc1076a1bea553463d8b79d07066a9804fd964a41ecfb1ac8ab751c46a2b41182bdf0768298860eef5d3ae506bb4390715a705ed92001bf357badffd7c343cfa61faa7a774527a69d332e0e8db4b30cc2ce0ef9e78894d73451ebe9cf2cc04e6605c68644801ce3e15e230b3239af60835c53be9118d112d347730f31600abf2a3fed8ff),(240,0x614532322922d2ea0b0a575ef63a0a31aa423d7f455dc92e593e9c6ccdedd0f2b63c93502358b91294f1a7cd7b3a576dd510ed49578d598ebf18424c3eb8c34c0287eef14f4979f3fcb9633edaee40275fca4f88605a06bd3aafaf0fb625857aa5a78bde3a7ef57b1ec4d67fee9b557d0e2642456926bc1642eecacd0079ecb03e10cc1f09625a1552057dadb615ec0047e253a790f1f64f11020be0167c5bb9af3e35ffd4d83d1e94e4b93e5eeeeb99d1f333a1d1bdaa4a2c99f5ec6214dcac859aabfef1689cc80652f22bd44b5b6b2c5332d715a14780e8fcd3a2dfb3a33d55e05a920d5f2c9fe2399f383a45fc618d6cda8c61ad2489fbd96bdff6a1f078c799ff),(240,0x6134c435c788c7ab8b5519ce0809efc51ea204c4f7b3507c999fecbf9141a72100f0550ddd89691d7854a4bb6ed061dfaf7ce489376c786d0b853477e175f24f3b4d6686c759f729304a4318f2c8263b85db8568b48b48268fdc1ddc159e17ef0a5b6d7d48fef2a566ee697ed5982b2774aad241584843a2d5e9703434f84f79f12d06710887750680c6ccf9b8b267a217da7dd68e84a8a65f1cb0bf4f20d4fd1c1817a055bf7cc834d7e4bc0d7f6af8e96c5956eea07ef35ef4351cd55f7c16e169929133ed24da2cbafb8fcf0e972542e4911546456783bd49933f6a127542b19aed847b366f01ae02c1fbf62ad985d955f130fb1281fc8cf845fedb283cff),(240,0x181209b402400e7b78fe2ecbf585fafc16c335313c7db0ed36a8074a2f6a79e43a896c68fbcb8724db67be16b0c0600027f827d7f27e8fdfafef28db902b35006ec0a0ad4b79e916a82f0bf31c45ed96467da8ab22e53b53796a4214fdcf4bed7eb36061b62da2bd3550f25aa962afaf011dfdabdddc14b7f561fe844829756233e5a1245bec9b3d2a3a3506a7f89a65a53e06b90601211ee55fc5e81df8747a7681f92a30d80e14f01a87dc960df76430101fd1d335ceadef9e01dc4897fc83a005fff135abdf25589ddfab3ee83f2746a44dadc2f499f3b3e77bec2a37ec41a2da0689e7d455c6269fd7c79de6a95e5c2fa164d3a0157f),(240,0x736d4f682b66ed097d660021bf1942861f0adfc8cfc391dddddde45de48fc579a8aee217846e7472a93469478a75f5704f320d5a29863c47640bb47b1c60f964ffb9af4f5e63ef24e440067e55c956c372b41e7c30d13cb4fe67393f9844f83d2660f0ab8a404f29e984c1e945ce947add7aaa82fea4e2dac219b673a84e36949f75094a88f1ed47f5b2edbd5d75cfa5319ddaa8a4cf1417ada8b4169caec0b57b0760043f80db9e51d06cd233eb8b0fb486bdbde347c735ec89ebdee334d0549e3ada07944eb3ba46afa60fc7b3bbd09aa2914c14f712bf7a59d1e556f9eb561e32cf4edc17b2cd908240fcf4f94ed5d27935fa21fe845b93f83047a1a2631562d9c402ff),(240,0x5608c33cf1adb8ac36c710b897a529e0ca388512f320241eee79732ebd6d2c520dcf4f9b30129f80767d7d7cfa7bbbb8403839fafe273f9eec754d0fa1a3efc996c30c9ff2e8b9a623d112d33f2b25497036da2316fab1ab1be36b642c49239017ec48163b32d043c6ad80e97ec74a9b6a3770aadf27143e72bfbbc16ff55515a91db78bb1cc556a26d6f56fdb61847f4f477aa7128d0780f7b647b49251c34fbb828afd5c55a50176fc01a00a568cc6816f6b904f27482442507d1af80df48173c173e7d085755bc1f205c828108782bf5b537d09958b61f23d30e769cdb68d38a752d97cd37578173541a7df75833620387f4b07f),(240,0x3bdef79d73c057f437aabe6a12b7258754831f7206551618bdc733579cd4402ede06c85a0cc5ae24e51e7d7ce8fa63ca320c2de29b0e4f340587f5063d81eb915eeef0539020003ffe2d5883e431d7c74a7edb672fcedf66b1850b76411b94895671e70284157d40ebb968d15798d133629ea0cfe6da2189b5ed12577d621b38a01d3f590e7b8383800383f5ffc38036f80138397c8011510107f3afea4518788961109ad783723677d15c6525237f82969fe6caa8333ac12176d6bdacd6f98090fc6def8f516b8f7af55fdfc42f71e3d5be685d8f1cbf1ba4bae1e28b14c088e6b140cfa233a268a58bba28943341a221c83dd1e1011fb15949e70b62cb253dff),(240,0x7e64c53d6ddd8f9e3c83e2baa3d33081df667a0ba36fdacfe9c58f77da5790209fd377606b5e19490300cbcd1f4d16d50ee5c7788bb8713dc7db4a97c6013edbb66598873452f8a090c62c22d4ab51fa0953c091d72605893d24ae369c947b34e2972a467da49423b9b5e81616be94ef1edab1598c2890cb94d1eb4f9044b057fdc0c551c82c9b05a8da75e79f9fae31881098e1cb5c95ea399a02a3fce8ebcf5e79513f7094852547a4b9687853df0dbe212a3f3dc9e8f736cf453b4a957dbb428fb4ee6b9ca0af15bfc690dd27363a358993ec8f0e42d728df4730df58a3d6c7e44acdf514af6948586598826eec40a27eeed0d65982a7ff),(240,0x81690ee22e3348f5bc0278481d6a7034bb02a5a155527814cfe052057d0038e87bfb9efe619a71d99d0c4dec51ccf30f768bcae526ff6471e6c5c4aa2b7c46fee407c8b2506b9d6bbf1d8d141107f15b0cdb138391f0867c9edf7c8efe23d279b5795633189c9aacd26c2f65432efa69b73c3ca0eeeadf3be833cd2c341699524f3756b519464254a11d48496caf5eb59a3fdc2b362f8ade3843b9838d0a33f80917ef094ebc61f04f5bbec707bc1fdd5a59a6ab8e0e16c7d9f6e53da2855c43d5e8f8df6d4ae64e3e4345e8c8db4c326faa7efa0d1acb9e8d25a96087aa506e1fa35c41e0f0ce750e0afbf8cdf0ec6edfd2de2db5cc3b6b11a4f868225eff),(240,0x96f5fc6079e0b6ea9e675008f9a982f9acce900b1fe5661a466af1dc373b0f006383c04391c942a247d47ef4a401e98fc37830893d64730cb18f8c81d1ec3bce6b89d5467ca09f9e3abffe96d47e6da13d6d403abccd157d90291fb9bce4e409fd3e6e7cf5de03547b601ab21e33da24abf1cf3ab5632094d215078c1d2a772e6b48f4cb9010c415a75b873de4c506f3552d6de7d2a95356ab0964cb9c5ba4980652d30f548bb6aa1c55dab39c46b2ce2a520fad6d5235db341a40ac0503f167be422437e6b0d77ff784f68be74f8ece7cd33ac6a3b2f9b34d4786be4d2cb5312ed92a66f0b4d0b1b35ae26c3add8e5f518967b1c22159ff),(240,0x2c9260a38c7d99393f5cc90994a614b94f1a42500467ea6f20523ab0fa4c74424e0f013c57e6fb080ec7603c031825d4f0ee327fe1e820db93e1b6dc4d71fdcfa3a94838c3f0532d676b78d3cb701b9ab5d9f0b9ec0167d48ed6fba01cbf285b0000aac1ad2d8aee0c89295ac4b9cd15befbabbb8384df6c452c377e01e17ed2883c8defa8fd10ceb3d86b686e0a1461f520f522d4cb27e7ea45b7aa78d05414d53d0e89eb41cda401a4df0d1893c21bdb15eafb635c0c8a703ad2102b39b329a2a0333f143f4477c69aea3f87660bafb921f707b479555cf953df14c23d71f54677072af34091707c23997bd6867a7f),(240,0x3979181d4fd6a8da63c1dddf966f16a7625f1af7178e9f8ebe7d7e7e36657bf795990af934f1efe56e9eee83b8ebd321741f34f5cf998bfd7a3798c5300fdff4c58553b8b3ff56667903a472a8c00b28fbb4f2a6f20f78ff47f558546e1d19ee1a58a7f7feae2f5d696c0d88f4cb133e1d86b9acfded4d89217c2847b5bd532414474a2da90c11e3809f75bf40657e007e65b196ab9d1d183fd938f9b9f19eb7d0a76b497643a3103bdb388b581e45187c075477fd1b9c5ce25048678592d3328d7ae183f5850ae9d46b2f21a3d39f3d929eaec5c5d6a9e90109fc438df0e1547a9c9163fb4a48ff794b76b82df016003d3bd2c3d0ba48775286037973f6a7ddc8f1ff)]
private def chunk1 : Array (Nat × Nat) := #[(240,0x31bbb1dddde1c1c70f803c43c2e2abe993f9979afc00038383bc3b947580300c5e1e0e7e80ead7557e83cb0f963e255b28cdb0ef52b997c40097f4b6c0df00ec7204ef2dcad0f21e1b41399e54bfc3805e0f637be7c2f2d48905a108d4a59f0ddf4c2afa2821f7899a9ca73faad08d83dccfd616b98614360ab3f629471f535c0afab5f608f344c01e39110e1406be4d822bed8c7da7693c33d1abb502afe7bc1aa3553ead60bc0971be8cd55a24ab685b87578fbd3b118fbca9edb1a1ab0472d82ac329994312e92df7972f3bcac7470ef595826f8883ff0d4b2e8497e98c51329f),(240,0x4f6117c377f4d4887063a372ef48e41e99b27d8f5d7c4bd7c5a7990bf591888348389624731787454b78e3fb1e3d65e918c6027bf491969be0904e406403c34f85affb98d5f6ec34cb7dcdcb68ee8571a89a76fe8fea1823433ccdf457c7db58bc47d854b738559212ae871b159410a061bf88c426885f988332b4b844341c0597943b22097c942af73c9e81b73d7cfb6dd7a17d1a7a97ebac67c36b12258f7040b52954a0c9f18db62bd2462019ad5a3778748493612474856565f6512be0031fcfdf026ff9a6eee51d632dc1a59b7771c092650ef260d18574d33d7ccb42d8cbed78a99479a2c758498f2ec5d5921f819d09f8d4789a209869999e9d2f60155ff4beedfcc6ff),(240,0xc47c50facbc364dfb9197ee6aa7be5ec96e58147035eadd617903c1a17ead7f6c8eeeee4089184e83da9050b78f7951359245a3c7b9351e3c331cdc1dddc0255df4a0d9c3d7836ea1460d2ccbfcf7be5fcd5a3e5879e294decb699bd49e5998e67c029ba5c304f2225a8edb0421d21db7caf973ec821f183147b2e5d89776997f91afe4944b34c14530aa16240d87ed2f9a02ad16eba06a799371bab843b6deaeb32c1ca584ef9c70046542efc97ef41f724c9234c6fccd29e91cb78df82b869f00f0cc2602434937f6add335d4c6594ea63163e887d20aced65737f393fd7ee650fe7b20817afdc1f85c293c9026780a77d86ff),(240,0x16f0225fbbb8060c78e24f41f51a9bfb654dcf84b0a50ef0000b840f83b80735f49d936956951d7b86b3d5baf3e75f9a178116c0cf1ccb3fd78bba5fa321992bd4a11ee8a9b722eab732e5f89140577ecdb8b5fcacc2fb51f3c1e9a46af7423e08fb1e4d7234b9e1d88e721c4be8aab5a2dda55667e2bc1ab6f60e060b3983df5ed659af813cffa3cbf35ad58b6975e0bb99d468a3c99ed2c69b5ec1ee0fc7ab439f94f4069f131b2b5af329d60fa392fbd49346a06b8aa03d0b2777cac6936d86c9ab6cd7d8eb9ababc037795102adfbb9095ef769e810f643aaf7218900791dda06a1e8c94bec063930b709d346671fc3771168db1e4286aff),(240,0x340e09b1b0ed2478f86411d1af6a9a747daff34dc57ebb3ce772252a8bd66b5657b4a0ae6e489c6fb03f35442e256ac36209215c259cad22c346148837f529b17eb0ac5eea8d58d4ae743602d3f787c462f0c01e16b37ef268ecabb4f5f7cf5178dba7905e351cf63715478102defc8d4477c9e59260d8084d61eab3e5bd0cbbcb4f4cd2223c77d78d18c45ed9e32134f50c17a402e7fc9a5354e79c680f0c34bfecac863f41e299d7d25a2a0988c462af24bf859f56b042d789bd08f86e6626dfb748d6cb2e983d1b02780695eacd5d9128a3c0ca7fa517dfdb0fab3c9be53c6d76b35542a92d21dae903b822e0f141daa194e1d6e3678760548fda51feeddbd150d24ffc73d02dfdf),(240,0x151e3cd5e9d52e948b36ea685d1444caf832fae6e7b146a5e5c665aa5eaa6972c30e3b98c22e259e976e7e73b12b213068569f6b5eb6254055ed534da0023f40d35efdee1a945f1f7c64acf241e7effb2eca3ebb0cf9a246f0497c429f497edc1f2d1529b5c50fb46b2163df4ef40d35e9225c94346752f18014fca0878e7c4d21de0e7c896f76ebe6f7dd21eb59567c7dd037a8bfdaa54bfaf86d58db34ae7199a78d3a19f8a9319c8b54dae323657c35a1e2282d2fc2770ec7a8b9bddde1c02900408ca85bc7444a041821dccde0afa57c33c8b723d4e7f0db429f0344e79359b1cb502ef03cda578df877e03c0bbcf5a4c75653be681d2fd8301b2888d3d9ec8ff),(240,0x5487faf7da9a2977310c382f4b6dce2756ee2a2df5b3318010fc80eb5c4e14008e9fedefa1df52e5ac549cb69b08a53dbf18ab1c2920083ccf3097cfd4846725c2d620faa7e63f1aada55ff2801cfe33d6d7efe6888ee1040e5f48aaf961f1a9fce9ec2f49bb51cb5e8ff76a75bbacb33ba4b00df3084af0eefcd4abb82cb94f2399be9707575cdf1994537cc2404730249fce60d4ac97896fb34f34ec87be82f989f07008770612e5ecd4d82f50e20684f87de1e46d3e1bb3291e2d73b7ff72186cadbba150d450334e9a4de8801afd24cfbb5adaca34fd3c55d59df7b3ace37f148dec1b35b48c664b5dd28c9f2dc100362b8f26a269cbd9a93eff),(240,0xeeeeeeee48ac257f79b90a806029f7d45a3d13ef2e194ee068fb87e2be39e8d1cc1767e4dd6a940ae39021a9d2a79b1f7708203bb909384cfe4c1bbe9a7e13ce9cd5d84b7821b48e751aac1f70a138ff01a1bdc061a300cbf55cd64da935abcc31836048bf5b7826187fcb33c1ca0e88ef054195f0ebf9351934d6b9f6cb9c708b43bdd4879b6c1b2aeb1f20fc2bd35f2b05eed46edb12dcdd6dcf0a3f9dc0811afc050a6dbcf49cec61ba6b71ebb11ec824ec97691727f67d7218fad0e567c15b0f725e074e70ea4a53301e6c430eb8ccf5667744d52111a819e02f46e24a18cff4915fa12c5355c500325b4665a11077865cbbcd7f),(240,0x55e20a577bae888230fdc3a0243b967742df535ac94a32ad9bd2786df827833dddfdde71ad6e3a7d0ad3a41ffe808bf62abc7cebe2843b993cc6336cfabcad17b9cb436ab50dc7ac0480693fb6d618d1b4d8687544b8a081f4eb65d4d4f0b4aae3a3fb2f18fb24e2824db5623018dac4bf61657eb781371b6e245c400cb7a857aa994ba7fa83edad20fc5ff5237c4f98475dbddd2a085ce8bca563b9158c00a7e277c40ff612bf00461000b4f939f2e3ecd23eecf2321c56f801f8eac89374214e5a09582166ce7a8f4a542c661ff573f6985e60e8f401a99262318d6b002dfb1693bbc103e3394eb54992263e504d04115f4c7a3740808edceff),(240,0x177a1bd45e39c2defd739fb25df0ef9c77531d2996e43f7f4bb8d37c4bf0af24d99716178137ea150171ffe4cf11921196d2f92246c7fc28c1f410b815c361de498d9befb92dec6def680fbc0b3d78c9bdfe0776b256ece296b8241876996a6df1df350c05ae8b1e0af7cf885f132580c8fe12f81221e1abfc13d86fbbc7763187a0cf41391d9275cbf268e192d08a604f09a57e08e7ae8b97cfea5183f82218d3f3b411e6d4f94e5cb3e8044fccae351b7b346e50169f5ed4657ddc847cd7a4487770251a8771ea4f0dfbc7ef94e12d55bd2987d802f5d439d12a9b76d81ccc0c79acb7e6b7cb4ab8ab645f2ec794cc52ae42d48ee55bb027566cb6bdf),(240,0x1ca990a535427f149ef4c7055ba05877c204c8f6566f098e83356795efb6f4a7dcacdf545fa4303783fae3d5b53a3f9930214aa8ab9d4066d59b0a74b1a6d631c9380924d344fb41fd7bb558c0c9c738c33c45119a7ff694f40057ed3bd128076db30a17f77610497f85eba33f32e6627bf39bc07263eae89b4c483f919f287fa3d2bad53f834a04f4dfdbac03c7f256e9e3f8cfc3efab3047381c882a8a8ff4d14f760ac3fa1ed232b30215fed4a5cfdc3246f3e8e7e2154cf58349528c6707ea1ccb6b4cc8770dd9a9e507e5a69c7c339f15ea66fec7807cfdc81df980f1e0070e074dbd1ef6e8cc582c0b79a9f2f79551859f54cbbd100cca73aff),(240,0xc85c2bfe9fa568819a5ecfca3f3b13b2ed24cfdfc1fe8e8161d85be27e7dad28584f125d6d0135fc4762a3ddafbe731e3eeee1166f50c062ba9263ec24518408813d03c3be596e96fdfad15332ecb427b47425c4844c04d72835f74d736db9fc9033371e252d1a37244ad4f71ef849786be8cb037338b4773bf502fdfbd6cace8a7737ed3cb9e5d090d11dc1afeadbea2728f3ca1bc612fd8d2df157d3087dbe4d386a7615912d5256934087814838ada789bfee660de35a5528ea13601a3f7231c8ee42885af36d81ba2998f91c01ea74a1cf6fad406fb33e9def905fe5d5629149d60352fad2a4b02b2623e5a6a0be62951bbeb47c3286c0ecdb46d26c264f),(240,0x413f2c780bf25e641fc1a3e6f7d8ac0a0f7efb327cac54a2615fe67e7d232cc30565c12bbffd08e04261aec1e572ac65e57013492b851b605354b0b5688ef4cc57617c3571781c6ff9b43be10efd521de5d900247c2847787007837e86053fc3bbd2bee5d3e69a3d853de050719097a0963df5927c1a466596eeb82e1bc66de1f64f08786edb3159c08e034dfb2be76575288fec8599d07bb01c0810e010ec2eef4578662e5f087babdab769d2deb5ed0bef6f18e22856b5494bd5de41db41ca58be16a8c84ecbe0b5da5df91a64895f0139fc55cba1dd534fac1a9b9b956428a3de136dbdf216d3d8a528bddb36f66ab40a172550ab0b16626ff),(240,0x135946cf7c12604835d459f5ccc02b837d35eb3ded3dca515b79760243f231e1c0810d5af40020777c9c4afcf1f76a8e0f44a1893b02ba19f1c497f2d718f428f9b71736f2227c7b673f0ef0c3efb0e8a0af84f79edf0509f96d144794e1a1f5ae5596a800eece9aad16305915fa047998dee589b2dee92697da8afd25f82878a6eef69a86b0e3e0af6df3910b445c15acac46a0312538315e0aa04c34cc4f4f22de2b6067826e50c860fc16003bfc6d96b9b1065fb9b24be4430567e7976137c645b2262e0f166790cdf097e0f97edde609a361d30599b7d5a02e6092ddfd4eaa19b941354c7576f54ca50df172b23cfaf94b897f8bb),(240,0x235afdc4ce356acc45f0cf052d2a7764e3eab4e084bda0d383a3ef4ad5a0cf2936c8b9dec08b3f583e38ffa7a8ebbd9b379fef1967a7ddae4b578a41590ccaa58a484f9eb453ead7853bada6db53d4596fa50a9856c5c23c44fa36bbd2b555ff81c57eee47e00440008914b1fbd803b83b94e0e4780321fd6d7f28e91e40f197b1acfbb6bae37da5f9617b9732c1af197ab74bc0e7f49b73524c1477ec014adc6124c48db886130dcdbe78d9e9345e160b7e3df2af36ca46790de480ab6b925056b739af5926d070af8e2bf6f2b783dc4c27e2829a73587b6687de25a8c1e52af27a4b9eccde068102fc45f4a7a7d83036fed4f71578f6feb219f64cb6fbcbd16f45ff38fe6a52457cb9ddff),(240,0x2045290ee8278cde5af353ceb2ef8983681d8aefb0e04ad2c99e39a23fb16ba7eb6e9f5d87716df62bc4c278ded37c1765f2050e98ba4870fa6250a9079dd4d16cb49f0bc8eda2d40173fbe8539f193bcab68fcaa1b7a13c70f959f777c2ef3a7de691b3f29efd6298f3d13177e570c947d2617e5cfd896b8f2f819eb94bddb90a7d350743a1414d5133ea50a1582f2fc1a75eae483bbc43be6c06a63ecac2c3989afaebc09fbef68b2b72c37b81b6f6f61817d95a1494482cf46dd7a6d9fd3159b320f2523fcb06d45cdf6d22fcaa7bafcff6490431ffcd95e507a2115aa3853f8822186007e0c03c83cf7b1790530f6ae759bd24fb9351b4d5e1413db86431261e102ff)]
private def chunk2 : Array (Nat × Nat) := #[(240,0xe36e6b31b05321bc3d5936c3b4ee367d80611f04519dcb2c29d76b57bf9229773a5ddc41d83d8698110ffda0c7c0b470b85595533ee73c80470825022a29836bc3caab8db2207fa1a80d091039448cbe03407f3b35c93ea0c4450c778edfbd9d5110eba3592cf6c4030f3f998c3e26f5e620293fa1023cbe36f26e2deb9fdbe2a3f744f177ac7c535be904eee472f7fee4596721e7dd8ec5811dde93ccffb1aeb50e29acf43efe0a5f385ac09db64b82be480c2fc30fc514c850e988a40fff3f067f810a50abd9faad029534459779635fb5acab35e97e065dd3258237527c8c648b1678ea183f6b3ef70e5df79aa6b3a219dbf7d656ab841bff),(240,0x1a9e34cb2d69f06c1de6001bf1e7f678cf703abef6f64dc1a11bfd07efe4be0492200a6c282a8f809032060ed1cff06ad6800b70bf9b65f2edbe61f9b32b62de4aa72278a58950255fbc139f8d8af88cf1921edd49797f4f56e21e7c8ef10eefbef798eec9eff218f293f75966f7f9bd36e50f303581d0edc4304c7a5a2d2255df0a6da6e00094622f91d6c876d8bdbf8656b0061fbc4e690ebabf73d57b21b5f387086e0ec00604e053e400770000077707c57bc6edc57a6f6fc70de567d51e958be65e11aa4ff82bdb2c81e035075c415a7fbdaec666dd497739e6de06faae10290eee2fbe78d1f450ac151b047b16f16a9780b63e9bddcec9860427ac5ff),(240,0xdaba02bbf3152dcb3586a88162437e7755edd959f09afcf187bc4d745734fa3bbc1c6157caa0d752acbfc7e615ef945edc95bd715fc903d6627839c3d9f3c2b5e29aeeae3b9cec4cb41f2ce312804b7ff1d4f55e880fe0d87fd0f90af7f321007f62c79c6723d16977c9ce4bf83380cff5259bd4a0d10433e1b6874ed6a267389c83ef136e5ad5019efc2e4c71454454f0dc2c8fa15dc1ddd8147770be1168f903f55c372a59c6645c6d3a49b0df4db33a0f30c84226e0b1b9fcc7635a7c6aec3a127181ccfcbab5a34d44d9ce6b12b37a73dce94dc7b4aabfa3c9e801a590806fe5bf21aa31f257f367cbfb940263f7d1e1a88846e2daea329893111c3a0484d200961d7f),(240,0x7890e69ccb065ea0cd75b3342e4a9b209e398cf79aa9d25954138519546b4cb0830a68d54cb600e30e475cf1ca2cbb209f405ee82841206ac5bfa7a046a49a7a3a32720d490a12db34f6f37794e18d3b27f33580f35d9cd9e5f14800cfdc2225f4529c19010ef11c04ed8b72f7def2b8d77770024fc5f02f0688c7a3938ef167ca5fbd80326fa97d2f68d3df2df43bfd94ea1af7eaceb0141f98cf78b9c022d891f2d7a4c35ead3380afdd741f40efef57be6fd31c683afe230522e91f1503ec50d47e435fa205f6bd366532995c8362f20f31d937c38da469f13078b6eb26cecb7b),(240,0xee38f82e80f91b004ba7af9446946fa66e0f19577996344a6b3f6deb2b95c8d17be86234b7f13c835186d0a826d268e3ca55d8b7e074b329ecad822f2101d5f839798fb634c632a027216e8c3151f8a1f63d3be4cfac7d9bd8eeee047810bf0588fa555992e36ef0eef5027a83d65da437f39f0343ae6665935caf5b2bb800138fd373a58cde50a81fd11b6643763ace42854cb5314b60a28a497a515c08e5231b10891bad3a6359241068b3e2da848c90805f8248e5dae4c3b288f8661f715716dd72b3119558a09811910f8f9f59725db44cfd1c140676496846e5bb6a9870649678d9795833b4716f9ff),(240,0x28844c4ec60d5f07cdb3eebe06fa2c6644ca237c640277e5d8df9f150735d36863e87b30fbc0404710bc062c895fba89633e145cb7394f01beec077821291a65345cb2bebaade77007c2f2e9bcc5ed3591d5c43407682b3c86bde3ca1ee18437ce050ef910de004bf5c7574c1b8dd515129a66df2cb678b6b75373b9c975af74c092d2695a262db17bdd45def5f53ccdf8ef7133e547d64ca6504f2e82c43c9aa8d76e725c4825cfa66b534c6de6ad9e6058b5bf38de9405a7f96953bad395a8d7577d8ebef72ca9f93f12191fef0f3e07aa0becc10ae32e18c99e1009f38c43655b86a94543d4a949ce43395360b74c7c876db4632f225699673b62c0287f90853ff),(240,0x23320f9b49d9a698e63e9b1c06d9519d578cbe06aa2de0f6caf4a63ed3617b3240d17ead81df66dfd8b54b5b6faeaa85edef4558c05f79e620a25adf82dfe5d6c147623e7f7b01946a63fb96ebea91df7665cbae99d1516696055df907b00204edcf2a80e0e2f7e32f973c2a14f0cbf59bc566616ac54a89bd51ffd7a859f08a9a74583bf3c294f27b225f8c7e9748c851ed01e0da1a80a7d03a5fc6201b695dcba03ed37e038351340ffd233f9b8ef4b4a821a169f7ec524bdf25767ce9e937d5e11806b8c7704b318ac2bcc461e6d26b05ef9b7a5833c09a600c02f7e498589d06138501e2b29f4e588c21013483e00acf3278ddfc17d1c739a7da1fa2ca624bde08ef391ff),(240,0x144fe26b5a47c765295c038009f60b0d9280d6622f70e6ecbc8e1a1a9d7acd7aa9011897da99e868243d896cb09eae93764d48d288c54f14c31ed819330ada68172fe15f7db93e2a77b587d3bcf44db3a11f7804f7147d5defc0e5be2bb678d3067b96a2f7ba9a6245717893d9a7a6be146bbe7eed62d018cd2e15c7994abf8f5ebd3db066b045a8d0335fd4ab48f00ee0e1100000203b3f10f8a02705018eda4d0056ff15f3771f921205b50da99a7bd72ef853d931298becb9aeab869bbf3037dd6a91f9500d9fce26cbe2ee44580062cc014eaf6e72622072152a660da68a685846d883a6468fa6d4a9d09f54c2a1008415f9beec601fb6258ff),(240,0x31e54fa0d01beb933ea2dab2dc90e2aeb9b6a9b1bef45bd7121f89052bed1336e56938fa8ebf6b74fa1daf138ee2196cc6770cc41516443a2c5397ed47dfeb349b289b9da08d63ac5027c03db35d297202f5fb46b37c73a8ebf546b4e4d2368522c18a72e62bfb1e915a5c557179e329560a0f15297a7725010c034796822dc0b3519a0b821f38bad1a8966d51a277e742ef8318fc810ee0cace9a22721f6690fbb800e4c4244ebdeb8638050058178b420a6403d08e900296417e0b67bee3635d92beb5ae7e670fdc3499feef06b0bc5354f70b638f2c955f0a803c0667f731a636eb01c0b12d69f0526f7d46c4433acc39dc324cff),(240,0x1cc1b061413369005e3bf023d8269076eb90e26d9504072127380f68a7cd25f60fe4f7b0219f804ed7778fadc3cfc34ef408b85715dbdd7a5df46d85f14a139f02ccafdccd14cb0ceeb23a2f1e7c6a53fc19206b44d5da608f591a86e2b493befe1b2c2057e93d4ab25fc0e0e1100e799fd2cb5614c7868a1e745d2d8cae0f6af0832a66f4b6145dd015e25c4d5a2ccbf45da31b8f97246df221184e35534798bc0bf279115f45b152ab3dab237decc57a540f28e3e0b23ff2d0dbe10a97af6cd7c5ac377eea6d69c657c5a45e7856778b53c5a73d3a9b4ccc09b4d5e259c746acf3d3054e4f9624144badbcc9baca6514c5b3a80f0df664fce827954ac5483d9),(240,0x123034e149c0bcadf216458b6a322cce91791dbfc5eb833522358010fe3b32b8e1fddd551e0dc379eca20aa448f9756bbcf94ea76b00cfad8f3dc7d8bdf9e00fe70f494f6fac0b297857f4ffc925bca475e5ef68eab47b9357d0bf40747e36f2c08f395b781e21001c48018cf087002383c38000121e1f6fa89f0823824482a95044ed67af69b87909f4cc301370e3ccb9f7a51ef8c7bd695a0be6d8c1aebf2043652ece4d543b6d50cf54bf638ba059998ea36d7a69bd71ba6989572a185f064c99f481fa7836780629f9cf2b79ca4f6732f7f87a15e77083cb0e2db5a96ecf69db24f12d604c5fd8f2a684fc1555d9641fc82be33ced1afa5680f0d3ead0a8b62d2ff),(240,0xb984c4dd0221fc6e3ae1aeea130d8aec538e8f69b40ad808c8865fa32657861e0eab3066441b8a59c446df13c915c21dd7d06c06349abd79048e4a344ecd30f1a7a31769c0940806033730a6ac9c441ae53a38f5e4a46749427cd70a97583aca8f2f12ddb6bda0bd96d10763d02d6e1041daa094d54fe491d05f487617885f311d93c5d7fdd214b661d32cd41a308987a59d4a5a8447a49c8a47a93f102af6c6299ad78cc53d2316448ba8bcd8df80307ef0fe732cc98f91e103f66a1f3a3aff4112bd637ab372aaa43b2c85617f8a03f269432178563b7dca0ee9e7da785047a675ff),(240,0xa906f1506c7fca04f5ed8fa41b60ad074562c8bbb6439e4e1ecdbabde9ac927798a665dfc1f905e7a2ccd2518b653f37b94664a15f92c6efda81a0fd7355fb0dc98ec763c540de4d9590f7eedadd76791fb72bc84f58d7adb6117e9aeccaf4cc0a1714d60abfe95a48445e6fc873a714a2d0602808c9efea94fbe8f02405c2c97b44b110ad31bb61a0db9a3f606a1581cafe81e2259b7f174200ffa6977d8aabd8a09e26477f4ae4f9cfaf7098512349841fbd12e069e6dfb5c1c00179f12f51de95c2ef5b0c9680197f1c7203f06df0c06e30bbe5bb1923b18dfc203dcfbb55b23c6ae0b3887e0d08764cdf783de47980fbf5b11f94f76bed326f1e7b965f),(240,0x185ecda822f7b1f5be6f84d509103805880fb058f917fdaa834c5c6059e547cdb035fc6a72adfcc4693570c9eea437365abc12c9885e12d8193857a9605b3f4a0b00a1380014faff15038657f99f08ddc04f21f1627b8a3f44a1e3d6dc2a80d4b076e48fde9a3d84921a53ff314d5b00e7de9382f1c7d0aaea0b4180b6fffb06785bc830763b1dc01dc21c0000316fc76faf472121e0b4388b8922efbebe2cfcb3c0ae2f72cc3d0649e931d7ec0f39f81a69f32e35c4da05699e780eefeadf96c6c31487db5993304731d714780c9ed9b2b1e4d7c22a35126bcff27f629f0c9abe5b4daa79a5f623ff8fa900e7b9639e3ef5c417dea1583f3ec2b62fbf7ed74e2ff),(240,0x74ff4434cf76b09188dd1605ab0da1e907b8316ab152ee0d5609fdc344fe496edaeff509eb3d08818cfe81ed5968175b0ee35f387c2c87956d9dbd477f23015ef3d8209f12de1c1b2d7d06fa9ed8b3803bb34ba0ad72b969185e2472504f955a7bd4d5fb55a83106213e80c2ff4b457ac3ef146bafa032284a3b91dc8f80bef30e31dde208c02ea66a562071cf207f8bd6055ac2547b89c693f6d6fbcbc196b5943dedd3906e2bd58f98bd87cf0289fd26382557bc13d9afd6179b0eea5d0ebf3aca78f9ee354b6f7ae3979570b297e87910df4c3e79f556b75eeb4f4f454e1f7408e6388dcac73d94d91f2c10e7afd1dc26c493601808662bcf),(240,0x48cf5f9de66f0c35225153e07dfa711348221b057b8d1ee41e0129921e1db2e9ba8f097916a0023f08a670f4f908c594836dcf56da00e95d94f5ec35a67a1f102224bab7965f60bed536c1bc0a02fb29fed91758c52b54f41e9342a73e9b53c973fa9e03181a6a5930ec96b700be7f93dbea3a924c3ad6ff1cf0385b3ce7811105010c0a17bb5ce981704b62fe4e637be6433c7da50b253b7de3f47a9f0d84ed585aa5da6dc29e31d8954bb52bf7230d62ec3268760283f5132a0a57870550de93d2298e32de4bf40883c3b69289a9643d9609a6e7bd3d293c51e224e6ca9f0b0caa2396430761cae5e9b12ed0f57b45e35be16e73c2878012ff)]
private def chunk3 : Array (Nat × Nat) := #[(240,0x97f7a970180a681797b5cf1ad30fabcb2d8946d6df7047857f05c2e1d20fe506caa54189862399fef757623c67df406fde7950ddafd9037cd9c747b1c4ff4eba4297b1515e0133f00c9301303f78f22de42afd5765000cbe38f9172c84ff1df60482cfe9dcc5932f65b4ece548b30aa680e99544a4d42168f9691a2bb978911ae71abd69eb32809e635bdc58301e1fc0cbc80146508ef04f39e88b99d01dc8f0d41001ccffe3c2fd0c2102bb7c2bfe5aba1ecc6f26c6a45bce31f7d8cc0ef5d10ff66b4f010d999163b4af84abac7fe4bbe0533fc982df6e45de9d728084695c49bbc43e9fcef0e0eeec2fd98c969bba22191f909a4063fe9efdb1684aff),(240,0x7b7f02f079b19be8cf5964ee9e21d962530006ffbad9b4e9c75d1f732fb7959eb25dfd92e684ab03d0b10fd9875add4e2184a95eeea511610e94137bf9b7b803efe9cea5509dfb6c1a7fa881a108f94cc994a1a889f648cadc89403724526e686a4156cd51510c8cf56a96a77e5243614668257e5a1d06c07e7eeafc6a86e0e0ec768764f0957f99ea5cc2feecc6d19f767c4df19ef3c2b7d63c555ed2a6d832443d943481524d2d0d22db32667852ed1a42c36e740c27fbdadbd6a0983bc403a4eccf82a18470777723c47d52de24f00c257f7accbc3ab9f416deebd7c99e10eefef9a445da95527ba3c4b59a4ade16f6f0411f8513ff),(240,0xe9ebe635bd40f6d7885bacaf7ec53c8d15e4ca803482ef4b6dfd2dd8016c445df4a40584bb2d049490747650a4486bd9a28a618f1cc2b7857619abc5bad0055ffa6f0ffdb2c9e8a39f777763b9008ef88f44befd225143695f4d12c8373294b21d8c47c3f21cbbdbaf967f540794b2a50aebdeecaf114686fc25f6ea7d158140fd0ae477e11c7b968342dcf59dd6f0f9ab32a336828f26b955360823efe5dd257b92bb19efbd92fac8c613c659be50013c37115eb7707362675b174a727d51e51e55666b487a06ebf8cc34e9178606d63dae31d9f4234ee111c1c01a205c21220800e1b5d8fd8bda34cf9b043dce3cadfad26bf6d9ff),(240,0x3b7c08d86595012f896c47b29584918c530cc0067f49f4a0faf7b9bd7b1da47dbb067b1931ede1ac58ffb46a44f24f79e1d192a78104de4e390b268d512bdef4cc342b0b3f327d793c45e078c161e8b38fc8e446a40f0095fd2bcb372d956bd93e21c60bbf29f13d8e079c3605ed549fc7957d5eef3d6ef65f074f5e903a7292260da0d05e7cb1201e8ae19ecfab4258b16f94d3bb70a5f4cc1c2580b57ed579ad28d22ff17a7c4ed2f6475865e12022de85b76e4f52bbb50183b5926f24c8794765ad60d25f5656ad9b4e098b3067f52a77846d5a1473bdd73113eaa20fbce1e5a2c55aa4069c3a35e1f3ee7b51ba617dc06b7e35ff72d0fbf734d657c716ab1ecff),(240,0x1c087bc7051988769b691e8255babf890c959f507e86b3b50efa1c3f3df1bc42f1dbf1794bf94b99aab9c9589fcdad65b95f74f1e6e6fa4dc0977f66f8a15426bf11973e3e5b8d79e6e1172060f80301c228f18e3f71f7d593d1fdcb4f967852ad1b1ef649c4fdb2ef7357a73d6609e087bf49cbe9d0cab192f08d57edbfe49d1e63d94a0d69b1f90635b26b12dc6e7c568d202c5ec41e0a3cc92889f277df9482696cd8d799beea225643194b56dbe697c1dd0b55f5274d2d123aa08a42cc96f5bb0522c09597b7db51a2d5498b6c3ef8826002bf66e848ac75fe28ddf60ef6779b9f6af03a50ae10277872f623be58cb458a5faa7857bd7fdbc99a81743068f20f137f),(240,0xf0ccb62c7b0f7d4bdf4e04ddbc9690b780aafd06e7f00ef52706b6a92a5b53b4d672c6ee04cd0b1ae0d08649dc24f30655d8b187f04d458ca730d2a92b7b732574948569d80c64330bc597f66df3d07d7658a671e6c098e7916ef62615b18a249293ae45b446cfde91b0294eac957e682da362a940087e667efdfc9a6bf29e3985f3af7806be6dc95c41c1e106bac1cd1ceb2ed71389c461393a5cb56fc2ca705570ad064f9f78b5e8cbfd56e52161e9f31c02a3fd9210176c1a55ab4910f5451bc26448c8b45e3516bed576045fe894006006502c52d85f593364a9bed7fe5e65d7652f97724ca75883f0b29be3dcb55bf40421fc6c8e4d38a96d685e2b2bef8ff),(240,0x73a58fef6b11a59651aa2723235876691775cbe6cd4d481dac9a1c03aabc69f49d0ae54d1b2d2cd352e2f1aab732e86e953b34ccb45d28016ffa7a1582ee52517dc0000024847f6984288e468ffae3598c870c4ea769c0901bcdf5ec5efdcf13c9a72f143ea5b8d2b457c17b35d4a874a2fc33e630331fdc8d3dac9f9c070ee7bd4502489035ad6b597a46f32c80e359e358b910ce2b48de5368ae01aa7c89945af955f1178b6fe9d864adf2b01dde857c5a41beca20efd24e159ccb42da8ce57662431e66f48c20902c1fa47b132908eaeeefefb8451c008166f835f7082af3379e52897cbdf15cc929121817fa20fd0969c08766b9ff),(240,0xa4e4946b9561331c67cfd3213cbe79b59bc04c7eeee01380b617cf619044b5cfe8bb94c700000dbeee7cb5e658b41b2556fc3d99e5310e5fd2daad064528ed1f3d6b9fcc6fe561340ff5c600b3f240645eced0e7b462186bdc67b6d5e3301d7c7b25ef0eda6c16952001ec33a44d1e999c3fa1f9df27ca3f45f09f431846357ced677c898f67c570ac4ed7715583ad4f07be079bf32ad782ce984437c7b77457d9f84631bc61f28f12d3b7112ec635c614459e86551164a74cfc4c7b91a191557d493d2498d835207bb698f3ce5bb1a6610327413c6bb1c6cba38f0ed34f6b5a77d780ccfd9b05d4d0bbefeca75f734f98819584a77cadd5bdd03557c777a33dd7ab2205caff),(240,0x29a2d93714f59ee051bf715d7907409a5a537b8500380fb14c29d2ca41ff88e9a1e952607dfe5aa27cf9f4d497c1347aea8fdab83eb3370351c0dea152d7b91f6b7d16e3ead4815337417b7f51ed1516ef2e9d266563819d9e0ebc8de3723e94de59007a52315e8ae0bf36d51ac09d7246a0cf4198fad1620bf0ad4672122f0481ef3de775f799afaf16deb5cbd71937db86e26fade3e3e5487b0a2e401d2da59758f4949cc7633b148cf9fa1be70d0165fc44ad78561d8e5d7b1b1f6e5b82658cb4f50ba2deb5da4cc1f42174f111aaaf6966967ae16392e770ed7f2c7c7d41141aaadbb0bc1bce9e8f4ca99b982e4585f2aefaae742cdff),(240,0xb21884a0913c10fe5a8b429cce8fead3af370c3afacbfb30dc36d59f24d532063f26cb2285ad3693bee9ed1a57a5974ebd9fa9e68849a4a93c446af36afe12a827cfe877366e6602258ce71f08fade60f36d3639ed2e3424581bcd932467b7ff3f615e087cea52d6f4d29013914ca787d418985ccb013aaa7b2113be09b96963db0f795081780a2fdc2f5e155ec38ba9d51b5e7ac77b8b20232324dad20f3c88322ee00fab7a263508db151cc936ebebf7cea10ff9cd2cfb0ddf4a05b4fca42219f1b5b327d50e8c7053a7e94b5ea5bb4b00bbc11e0d04c0097f95103f9aa569e14725376c417433ca8784d33de037d338e92bcb40bd462abd39796bd31ed9881f70ed34f97655d67457cd597f),(240,0x2852a8334f09f9f98f5196a3df69ee1cfb448e4242087bf60c5f49cd88687a722d24754edec5127164e9147a8d89b3e110b79d530752c824a01ad6e83c92f51dc3d74cb0f137dcc8b7665b03d91e0db0000865bd79dbad5635c0381ec60afaabc8868bb6ddc83f6a01a2bc930e802a7ff23c7d75ed5b63e32f6aa0ef1c893df8ae5b21d2cb5d524a75bf65cf5f669f67ad3848772e480077577f56f21f6f0823122bc743b3509a321770904c38fce79d8040fcc1e42f6d42800ea56d54df607d9140cd6e2ebe3619179dc2001aff5ead7089b21bf24faef52b7c7dfd2fd087af6e0f10c85e9ffd30fbb81328170fc13e48b34cb10e0ecc376cfbcbeff),(240,0x21df72f6c01816b9edfe555786b43bea82d8a92a92ffd3f03d8a3123f567cf5e95023dfe6d1a835044b4e0a6504ab697ae0834ab09ad4eb2e9c3e59e506718ac81014104a20af852d95e572dbc4b0313e6f50adb312caac7224f06f44dab7f97451a7969fe2765b73ada42ab96a75290898c6d2d7bf5af4f24ede56fe0c0057ed9f26d98944d6dfcf2eb1f0914c5a32129db0395fd54c9ccc9e1dc2c963dc43ed72fde98dab36277b529cab40a83d2f0eee1035afb56969ffc7aeaa84c3781a51f037c9bf57cc804efc089454f04086e7be4ffd058912074821dd032c94597c1f0c17694ca51e256ea5a5791893c03de9eee99720d0ea9fd9b41a7caae57d567f),(240,0x18dda932a05aa26b935367ad181b803859fef30a3dabcc4f95c222359cd6ca9150b6efe801b2220feae63d0cd36c56f4c99c433b402c3f0728e94632370728f708e9a836897ca4d2fdfebb1d944043020201d28bed2299385754b9b7aa6c5ccb5a67cdb4bdc35e31a7402fc17b24a7ef1f18f383ebdd73c0397e1243051c75a9712ad37a212f3b43ac92ecb62bbe4071bbe16b49e967a5e7822720002c5f665cd21ef209081214adb608f6a80df9a7de66d7e7a8b1655fd5467b1603a893760771e3c8bf92ec8b273829ba6a09d6a5e56fec05d3f32e6864254048fbe699465e1981affa5a474723b8301ddddc08e66ff),(240,0xb17ad6d38dac50f56f96fabbac103a9f87df4a244b3ef88d72d2707edc4dfc0d530862ff8ab605855c1cb115dec4bda29e97dfcd9a2f535517856c2f06be68eb75e65e51c05671f60cfdab6d2875b14b57f14cb64b51369e281257e920cf4880da7c8407264ee158b33e9afa10992f63871c6d7f0af45ef2a70894c14634d57b0b0c0977a397856d114e7a37898e6099b6f407f1b93461a0bd5bc0e8bf4c57f487b3b851e0080146a80f01505605f346431d63d9940a2db97f409fb651f1dbc69f369d08b6f8b608f7ad68fc78c63a91549f5da47b04b3ec286f86109eb42ad10c167be06df2f7a9bc0fb7e70f5eb3dfac723340b965c4711e7070f1c43370ff),(240,0x8e6629172e13c1a9af12cbc9706f49610c4a66f427e977adb77bf90b6eb17682a1ecbcdb6ac81be6a025bf01ed9236f9c148d14fb0aac7511816e228cfeeab26123d569e9ee07523d9f69274f50d4704f34efcba0fbe7859f273e7af79e29679a815e82b49e89b94e177857236a5c660a41fb15ee1eaa4b5357bc10d8b586dc0b55eaf5f9ed8cf40037e34f8213f47671ea8231c8035e47bf5f403e55fd3f3df4df8836f8c411b783384ce84f021f418a9bddb66ef5a073b4ef067a4c97fb3adbd39e38f3a10129fb4e4f737dd08cd0caa5e47a0b1bbddef7c03bf0df1c6699e3aa26bf980461e932d7c2b427bb76cf2aeb39bca700e044ad94332e348137ad07f),(240,0x20032409af99672a20d7c92fb74a4d7b1685fc9f271ab14954911a963baa5229cfaed7a3981bc64460be99be27c076ddd17caf9f7c3d894100a1fc4bf2ec767c69ed3919079b053820600659435f099a3206bfc2bc4de4d04d4b7310b0b5d89707bed9e358884f9bc56e55830ff12fa97c364483277805cfddde1812b93b180b1949a05e970e6ab1764cbeeac68d86a56d339e36e0920d723934676d82c261a2578b0306895f5422eb931dbea3014911be01bf896a7274a9b2ec9ef75fd39b26a84aec8a12a629b096e42314adcc955b251ef96b7f622dd767c5a775827d0d65836229f7d1a0033f66bd87d2c2ef4a3f85437e767beead5018a9e759a440cff)]
private def chunk4 : Array (Nat × Nat) := #[(240,0x321158a9459e6fb05860cfe3aa11843b0080c002c01954c37ad2dcdac57b9544bd32d64eae1cb9b6dc61f5a5e38f36b56e4b17972fab00fb4deb6f78d6c32ac54fa15f9f9259b68ebf8569a2e3df01b5f841590846ce9e59bb134c61f5b8405f83c77d474cbb229af2ca58e67484045f037974538893d6907d0f5a7af6e0e3da521a6187d0bc21e0e2c21f94c52c65a3bf273fa0b258112f626a6380afd76f96093c640b4f7b01807e2afec9b265392d5484c9e9577ce8f722c8f3223ac6925f492ad2259079554aaaf987a77f1a755b716d4cf8c8958df1db4926130816125cb691ef5e27461e68f02e8de1d64ce42a0383f2bf3b4dde64fa8dc034403e5191cff),(240,0x2ba9163fa4909dc21d294eb89cbd57ba372b28d76e6685eb50acb9e069bf090c01b1252b547a6fa21e98a341de7d736c671d8201492ee9625ab2aa450264d72817f091f44d332c55b6b63ae8986d27eaa45e2fe381683a5bda0bc2ca01c125b2e8686844522b94b77fa3865078ee7568043d0c7de325ab1f6d943c00d7e8d990cde17308ef00e1543801bed2fb0d5ff5ad62f6d958fc90a4615e15f2815ce4a1bb5e33d0545e65ae7f2bcb3a98d3e9d137d32a998555316bfa2063bf0c7927d3bbc043bc3c71db4b5fc8fc5de96dac3f3293ee1e817d89eaa7c5b0f2908cf9a3fa396c2cd75dc9a37ac0dda1a6d925591c982de448502d867f),(240,0x8da823b7ec568930d52bef3c789b70d1b5df55c3a69a33c6b2d40236702d46a4d06e593793988b7ab9f82f2b01977b8a4e77db5050ef5ed5338ec4126d0af8b240b02496e0b14a7f6734e4537315a165b1a350f2601834efe99afd6c6828676c9c72bf4275b430e79f3d67319441e09986517f6bad657b77ab59784691e940cefb03f33f2ef42429f5776c53e83023099325af40d3b74fc79ab811a7f32480060407985efe031e084aa09daf328a6f4f0624f801f0afc33c6dee1e8956def1e85725d6683d374f3f7a358bc186bc0d7f327b864cf703f1f9b6036acb1c9071c3ea1e3ed56017bf6151eff0680700781c7bd65db57d0a3630262efd2a2df0ac75e259fbe2deb21ff),(240,0x30e4defd8ee4a4d557b8e6ee0a7c88efa6964c903bf220657c7aa1e16fa49c4638ca0663f1cd2fe8dcbc1b9a2e56be187ab4646a39c8c080780a132318c3436a2bac77b0f7b36684d916118518a1c3804f90f17f657d1d2ae0aff28e60984d594354aafaae48670551a6d94f250cc4155790e2fb94aeb382a73cac8b4800efc3d37479c6e4cf187d55737f793bdc916e3cc65c5bbc0ca5e0e50b3cc3ae7909ff944dd51e45ad7158a9960504e03752f210296bd80f7e1ddc81c5e9478ee18c6356dbe02ebf7c8d89f95e493fdfbe29ee730dfe2e35c2777a3b8972a3c7f9c5b7a7bc5b42c2f50eb5675a2d409b5fd94934c07fcafde8509c6569e409f),(240,0x14007007782cca6ae1a3e85c3781df0e71ddce510f94871f8af77065a858ab0bc097239e2b0ae917a92bd16fde09a432e87e8a887d254b0295fcb6ee1b93bfb1e2f7e5b81a1a31dee544d249ae75d32a7e403791e9549d452e7934cbc1beee70d32bbc35fd6f34e51fcdcafd3f2e7b6ddab6032b63388e0bdd50b32fc29f2d331ce5e650a168e017bb04ca02f4cebb43c58098fc3cfbc66367da5900e644a951c52445c95387b3b8180d44077e435fa8c431303ced3207d5ca7ca0bcde2e7d81f15bdfdbc0e05da76984d660985bfbafd8364fdaa6efe31c141e1d7c1df5981d44ee9a21f53a68c3e469d2ab25237493a8d2ff),(240,0x1fdf8e0a012ee706f47aecd0539fb2897c92fdb6247e241ee5107cb659ed2ccf52e486f3680a5051179c691e440021fc05be99e59b36c4cf22ccdee4f48e5af8f5c8b0f169e728f41d6a0fc9ebc00a8994c498fa25f57faad3a7a0b9565a9be855444ab82f0df4d06e3692f86e622d3d6a0b7bf8b4d3ad2332db5723cc55a7a4e7af0c750a73008652c7823ca5f3d387308be3123a2da6ca23d247ad2c7a83bd577f1a9fc042bf811e2d8e3fa3182d9692040f8cb17fa76be0169ffa7faf50e7bbea03faa53c1f5f6ac9b928d3e334e0f97014f8773f61f616f1eaa0f2011a23dc64020e2b249de84fe6817f33671e45d19ddd337bc8321edb56621507d68c7c1eb28e019dfbddf0b8e1b10ff),(240,0xe534cbaec80783f804dae3003b34acd4977baf53294d972d1dc02b4cd5cbd12dc8289724cb29a75a51be3f1b7c44aa194ce933af9b496b2a7993ed312fa9f799d3e4892056ca64f6436e19d3c737efa41be7f29b6d3bee6f1878373e39e24fbd390efdd435e1d7dfb0d1210adbc30038cfc43f62dfdd01799bc1734b06e84b887b974c840174c59d221bc3b06db70fe825f12d34e7f50041f84477e3b8c3e78ecf91ab27b01c84077800087700780070e406fef09a3047908fe85f972ee9e82f01a10b0a5bb5e3af78dc1c7e600dd1e4d7dba00c3f092c838d869161a2e68c0b000e052ef45da638a96987c81fd1d61e2f9bd451b17eff),(240,0x9ae2958fbda22f572d4b3b6d6aa5d6e116bc61ccef7097d0edebd1ae4e4d26a99f1404b7f95b0c8010383bb8255f76ce37f82c500a239680a9dca72383b1c2a6cf8fc9765629adfadf5e6d55e627d6bdcea301b6eb247b58e893caa6554ef9545bf55dcd01f5fa5bd8dd7ad143a51c9781156984e10158d1b1a0a269e21275a9b8c06387c36fb7f50136af24b654b86eba3121fae7df9f4eaebefa8db1bdade56694d8ed2fbd3b02c506821654047c042cb773fe3d8c0b07f38f70808f943e4f98b52898e2b37600e40605953bdd1e5cf5dc2052baa07e29ec9a55f30cf768bc21f5d8894df92efbb6a1699d5573c853ccd7f),(240,0x6002491176b7275edbb7d3f3fb3bdc8df04caf59400552d2a9ee1ed49c5b477580cc664482a5a869f93063db9fa77ef3cc41bd6958f6b0f67a011bf26bef222adf2e134849f42bd8f749e2591f108d79e402003001de33272540db14b9c2638073df7ed7a9bdda24f8a0b4cf1989f266cd4dea2f5a94f2661350861d794b3b957b3207f1f81779d3fb06bd61b217e81646f287451ecf6f9f4500c4f972a09abfa3edea825677937c908bd631ae71e959d1fb6d5afbd778043ad4ff68ee696b97edd4ab5cd885133d4b79e6b5d69b3b78066fd27d19c95b56745187a8c6558f3387d5bd64344c953a12cdfe2ad90dab7b123f229c8fe06a0f0ae4b10c8bb314d36d940dff),(240,0x5d7fd7f2974d58c61ed204f808c4a850c0da5ccf3578c935d302894333cfba78e58dfa0a9de59322774e6d4ddae32b6a29e27d5d8e973d800aff90359f63119137d4caff29450151831e62f37bfe5c4f4f22f04e74625baf23cf9fbe99d4e0e8d46827ca619ecfa8e673cd2e8f7233c5bf5425b8bbc81f00f00f830225f9cbe4b36be53c0770b55e0d817d96dd337b169aef0eeee504ec74b8d2af948597df2ac162123fa9c82f4e7ef782c2cde1ff7823e3b0d3fa5de0815f876fa23e4d51ab5cfbde5ab2479f6c50dfc2019d91803b6217a5e9357039285c4ac9c99cfe1dc33ce6fa0c00ee30f4d219bc61dbef4d66a897ebc9ccecf777dd3c44c312d240097ec0f0078c3ee3aa819f807b84f312ff),(240,0x1927c35ef18a7677e8b2ad0b789333b482e6532967714a7ae40975d7a0a22e994f656dca4184be8360e468784b2d4c1e8d01f1fcc7c23212639120d8e5f37be19c085cfc9077eabc0112a3c06034f250d64aa75470979abf83a3d476f9568db928e058fc7e32e1dfaefb2d4a643e9ac37a3e6afd2808cfc29e1e2d68f17cde93ee46fcc43c1932631c66b8f783ea5c43620a11ccb07d349e9699ea990f0f1566b3ee9090a3e5755acdf54af27770fe62e7cf9eb2f42c07a7e04a43845075b41b51707a3844451e1326886d918d769d98d6a9d000885d7ed1b6c2d9c570300df6bdcaa8cedc79aa0d6f02ff1452db9ac02ff),(240,0x27d7f5e08d02222387352a36856447534908d584933a78179c3c0221f9e791c043b1c3f4561139000845a98bea6ea0ee31e45e63d53d6e16fe7d8afd56e9716f5a7d09c9e368ca1bcdb81b6bc2df98a8dade36d9f18e4a1f159cc374a908c76a30901fa1634b8ace077cf63d7c9a4006318ee478709d8e4cf7d14b714edaa2da89568af64f05264785e8d6416a2f0cfe1ea1fa496f9d3f54988fd62a4a1bd71367b21467d74a8979128973d84eaff35a7e1db79a82038dd1bc05efbe3ab2fa74619f633d6c36cc073e2b57c9c7ac751f86e76e4b323787bed3237976c251bdc930747a60421f79fae7d06e8b23f65d3c3e99f64d940797e0f3febdf0987a4f22ff),(240,0x29dc1fa6fb08d05664c2784e0e023b0b21f02731ae85b5e62f098c25057bb5413f2c4855af0c077bc6f2680bf6a5411f157d560cd3f96908a4506960c1d345a9f1137bc8cb875b46774ec83db048d297d3d8ace5ac6b43e51a7896f0e228168f98d50c7854a6f512ff85573f76f66a4118f1b227819f4838a9662d42862587e0f66b03c00b7fdd8c6e5e6d0ebb19f4bea9fdafeeb371dacdab117a8c4d343a5cfdecb9e1cf0ea0bbbd0c64174d7beab472727df4eef09f76da1661f3d913c1afbf7ca9800b47e04077e29152a81b955eac9e4699963c44fa0af1a790ab40a687d32c7f67392d529a9b37b280e65baadbd832b7ec74d86fcbeadf1f3c7546c67a846c7c02dff),(240,0x2a297928eefa09564f10440a2a0f9e6bc53e127c8140d4bcbf8dc9695e1724cf060cc444f8758aaf02874c3c0c0b35711cf9deb8ff479cbd69db93ce5801eff9837243fab54525293602c405c4b4fb54b83e392972a83a2d8afe5a42ad24e74d5f835e055d094deaba42429fa2c5c759189f15786300da77d0e9f5ebca5eb19dbff9e7582e63f1aad00cd2bc240ebb6368f6a9d6c16c274fd20e641ea33c918aa5fcf9c726a5b7d0b19acc02f7ec2eefd1cc13947ecb13e9b10fd95ec0cfb27481e80cb54a87bff9473110ec53ef706d5257841581455dd4d9eb14a0b19ee9a6136520445f4da99f2f31e457c06b7fd21e238f195d000c7e81bfcdf98eff),(240,0x595ef176a5d91869401c3772cd6f97c66027bff949853674b32e90e4755d459465696f4163b63a509b9312eee63850f15da0ade16a113fddf47896ff7ef96b06417e0324ca7468503e32d60107ce18118d4740dcd44dd6ebbb28f61b0c6f58eb30309fb75ca82140ca9c03cb42b1903b037e0f09573c557f8763955d175243e04fcce2af8d6a5b92bdb1eba65a4f93cb036d2c7834ab55dcc2690288bb28c1a4157d08bd5ac987c64d1fa204d3f7eb0fb600f86a2ca669a9a74bdd004b292578204c57f568a615e1532c9b63edecf6f89e0f941f94c5bd2d636b94d6f833c24fe40d059bef77f622d65a0b745a94cbcf0d4de891a941feef77da0873fca7bb4ffbcff),(240,0xcd1b308573c83423718cedfc5d5da392d643baeb08d4cd06f2f2e8331066dfae31a4e705b6a73cdae65b2f20619883c21c72643923cb04554e6d3b4dab2a04afa67e2b5ac759fb029abda5ee275f6d0a53d1bb2ac99769f1ab13447ebd9b460cf3765ce8faec7789cf6a5986d98178fca89930820edebc9050c8f673c0c2c7d263851528d233f2c7aaf312256f5c5d91defe55a4eaa8d98df07864fd5feafc2f4fb79502fe6e7d7be59ee5d174ffdedaaa0423fe9a0ae6c1dc12ec1e64e983f503782ff336e4c9f15413acc860379546a7aaa12905625dce9b305acc30b8dd1023ec82f42532dda73c5b6e21ecd6d7fb68b7a9b6928d1cc6b78557b79aabb7f)]
private def chunk5 : Array (Nat × Nat) := #[(240,0x2e36a7b962f1cc413731a39a87104847168f4ddf03273e2a35c5df9680aafdb26a1a2686b3591ebef21a51e02840709dc21e66b60eeafcf0d6dc16e2fec84f117b7bdcaf8876cf3e9d639e30fc1caeb6a425200fcb3d5cc236ca4dde5d87be8a659e79d24db01f2fee427f6dca94f769266af3635d41be5dcf5d4fb16457c35f2dd46265aea9673b4f5eb19e7120d728f5f9694b3715b69d6e733878353a5a76bacd42e8be4ae2436d16d4ee02a4198178fcfb02658044c90e861a8c71c22d728326fb035921d469d2559e4036a8cc917411c5280cfb355d4716690c7821a06cb510a087e249ecb0fd6e80f318d0fc276cfedbaf68c65fd395d4986a2685ff),(240,0x32525b1abc75f18201f55647d35ca157d8de252d8519011da97bd73e036c5663a1dc17da02903bd5b9dccf255356d06640077e40af6b25778faa4df68f658f2d1d46a25fa43686294aa656b1991fa903c5ef9965a3f9b41f0349e0644deae284bf93194c7b971f914d0bbed16626aaebac97069b95b1948f23837de52de7bea8030ffc3ab7a80f01087c43d440203bf01aa0ea43a6784fc6ea699e90eb1e6df76c1b097c779ba4fadd3a7bc45fb013da79bd672e01fb5dee4753acb2d36596df417897d5d482b6fdb129058cb3d61e94cd8a9ec2559f4e60ab7395bd35ad6b5cd11c559a629ee7ea15716a993928568b9108747c44ff4be41ec2817c2dec91ff),(240,0x43789b5a767ea06c108ff8f68e0640a2b15880c2967ef46ce30e88dc73e3311be030bf7812856105fe2d501d019b4ac8b31093fee8d43cd378c61ee515d80b76c41e5399799e4ebfd4e67ad6ad1bd5abbdbb0693d01098080e3efacd22f89b7815b8db3616308a25f560f0e2916529204a3f518ee87c9bb478a76a48cd06089194c20ce5d4d21f8acd882fc04bc7d7105f5c7e463d9ad8ae986bde6db65bade5b312e57c23d25e1aeb590352f0a55682726e796604abfd1883a4944c9b3d47a8f5a6f31f6ee18c989f4ca962674d6b95d13622504c845d14964e69054cf3ef90a3a95febd1384382352c64ec1b32b20590c4e3a466ca28ff),(240,0xcab8535cc75d6edf8d3c7953ed5f9d81ce26056c974fbddbff3de8b0211c4612607f9bb19e853d76f61fa0150079fb3655b90dc3f994e787ff50306c0ed1032e3c41ef16554cd4240e7940647a8e45b83879ef9e0ca55e46aef298cbf7db17ec7b8dc0bc33fab936c45cb012ebe672118761b733d053c50f93197342823a7c0aad58ecb850169f9a1f5280738eee27e69f005434f0c482208e3ba72b78d43be1ee50858f4d42f8a208c29e8eeeee873fb09f95be067f8bacd9dfe0f837fcd940f87f3b6ab2180badeb73864d015c94eb47eb7db9c2d39daed015f960752d73bd2cb34bdb80e90d133e22f806451f09623941ff),(240,0x5cd096b6fd37b1bc849311aa831e2a6ae944372b73c4b71c95adc16ff4b93fbb7576327a5089feecb4e7c325a9637063efad1b7a76a66cc834b0b4b51e97a7be2fe77db6c0f17e5576111004607265db9df183fc1eb685023840470823aa13ebd7df4c26906f35b5b61983cbcb5f29893efb10bf39ca74d967059ab13c74e675b585cc4da8bd67b68eb40737e05e6c84abd0d7c4af45a19af7fde3dcb6033d61a6a543efb19925468293404c35c988ef156ec96f299fdc3acee7808970a54f3afbbc716be7bde969708b75c8ce3788e96d1bfd3478b3f7b0559f9bbe3049883b9e03be2268c08f4920cccab52c79e22791e855c686c61567c761806d08ff),(240,0x8375099a806efdc01d25ae6f0accd69e9572d9c699de42834494b62de064d7d65e56d46b70cc33149fdb25434fb09f252056d7a607726794945fb0d6407bb1262f8cc717172079ee9b978298fcd370809fd395199019740664f0ec13bd373a79bc14f27d9b02c56467f2a010516e17f3d8d03ca3f998164d8f48ab5bf51b9303db68933c2749f777e772605a3f0ccf0de014fb8588077a6315253842c89c05dc106933646ab69563a26e4a5a52071a1889695954ebd847869d24e0b8968a6c672b1de3527ad91d33db70f67222fec7b85f52dde47df753140edbb221920fb26f96bf75558f9cdc3392183a83949dfd6e960033fe91e96ba9cd6268107ff),(240,0xe98266ef56ff49f539bc7d420f277c4fd7751902e5fb8bc3a88f737b4fe006bec5abec6795f24ce10d415147a827397692e9bec8e53000f046772c8a2be2357ce79b7cb5e47d7cdbf8b14f0772fb8bd1b0ba5fb84217a325a61964454e38adb4a936a0298fad59734b69ab021b1ed8bb5aabc757b5c4a82d8ad5f637d0756b0c3e953c5ebda6d1dfdd8899f457a4013d03e870e31e1bcc84dcec6e6691af2f543b04c69c546d521c081463faf6b06b5fa83d85d8801e3dded35a541ed2534e5a2420c116787008aafab6528e9bb80a91c960bad2f16ba7c990aaa5f1d19df36d4f06848662b0f76b7e866289a61b7b03cc5043776223257ed9f),(240,0x8aaf47a01b6638cba5b6da672c8344f1e19172d905b2908332ef3297f6641d1aaedfc8052fdc21c2b478f7bc928fd450825d082af48c6df197aa2bdb6367bb5e80ec489c069e19b26f6e17d713b293c287f79a4165fc97ab73de56127e164ba56f24cc1fa99262ef6900d9f9d5e85296f254e2a946808cbde28ef7b4830c9154b7d02bed97a5a0ab02d23e97c7975861834c98f910fbfd249bf405e45ad646d39e12b3035b14ead3c45272c6b96cfae656b4a89e65efebc0efbd09b40567ed23bd069ac1a861181c628fa10ec8bbbbbbbbb21d20277ccbf3d771fb481dfa2920403423c3ed022d4752a22788d18cd4a7e95f893f239ff),(240,0x24425ec01d10cec88b67551a737b1774f3d85043ee37bfa13c1baaf76269b52ed533257ca0fb52ad4ba181b4ecd54f96935d5d25945213411c5fb000ef8142a43b8550f9144cc01962f811dfa0a027107a4f4677c7df0edbafb7bc89d407c3029f3307cfc111247988b6130d6d8c22f4ee89ffac1fe7edda126e7cd2a2a54509668456162a8d4aa4b59151da4d6aaf3d62aca54396814dbdc45dd0df0ce76a94767415466f437852a51cce90c8df451285765fbef14caf67e67120585c94f4c0ad323bcb4f833d0a5cf48b1e9a05c9e0043f06c243416a7ac0c7a99dd6e54ff164792ab91466217f4c45b79bdf95dc89694ac25263eb07eb09bf9a53661ff),(240,0x7cf92b344b10dac8f2b0049f94fde0147ac52b98e4ee09313693fbae9893c20232768e77b28849043fb316aeea2a0fa52a0b568a66f70973bc7019b534d871022fc969de957c72ebf0b68f6685a6a2b5996303e7d0cd50b7ff5c2b7f0145fb50f9261aa9f81695ced86c7720180f2855af42da6aaba3b31a0c07536938da02d003ded797f89fce500dc5c81ef5278d423a94cf92d92cd34807f20954039166ff3cb7a8c3646b4bd80397ff27fc6a37060430280a00414d3f9e1f051c720d7e2b4d55e6ddef6810990f8b817f01ef8095e9451ad4615f33bcdeabbb1abab1584a4f1bff6c378475dfc02fbf7a8b4a72cb27645a6bc45f156197d25ed854ff),(240,0xd13e815738a37e603cbe83cc2bbb2cc3723a9964d89854570d4fa6985c20dc9c980d3ab28b43ee5d31ec5312bb40457f7293b51bea87ba59dea03e6344d0b16e0bf12ae57e54bc546f0d2846174cc5e446c9fc18777dcedfcab061c7d2b1aba73de1d48e75cf7b5e7f3851c3e4967fe610f02d2b70c00d7ea531783a86a97d86ab76857e5693ad2208f192c8065aabb906a8f60dca6954adbb0c49f85c9f513f94de7f833d61d3d6916b15ada5d8096d5e41895e1c1c1f971a13cf8fc8814cfc462ef88d33eb012ba45c31d27210e5d6517c3a901574f6121e46295d7e85eac7c001e6e58374abbc4119366d3b467cb416fbc0f6453d7f),(240,0x616107c95f1de7771663bd478928f7febcb500938a65d56e5bc0389b3cb23b4e81cfcaf9bc1cff4d03fb1cb37cba0cddf5df2e74b1fe2c19e668036fe63c6813f32ee06956706259ecb8f52a37aadb258c066f573799902c7af84a05e8ce4106b8f4e507022c7c42397f4b65dd23552c48f9e68daf9faa78872dc9092a5df74a01719930be727b9b72f9b338f8256fdf0cbc3a39a6c8d8af04a40415003817a70fc97940935630faedd5f101010181c0845beb80deed8d1e04f26a5177fedf0d2fce7ec70933d1af564d7a7a432f0b41f91ab0dc10c97e093df41c68a969a7f47f82f6c34aca7d0ac6f22ee16c0b41d7b3595fdcf42df266454b29f7980ebdff),(240,0x11406175a0e9e85e8c709c18c517bf95b1a4e25d9e38ff67c8ba654f677b53ed4fcfbe5cf8206fddde1c124650a31a7be79e336301b4a184b1d0957314781dde0ab783e752c2578fd36eb61e89bd86fcb5cbccf5afab47b7286e7a77cc9f729f9028a5d8bbeabef3252c98802afe05bb3d26e5beb3d3fa1d7956db9e933e0abd07600301c0800e9854cbfc4d6909fbdb9404bb0bc35b7ad69b117a144b44c7a727d3266a59ac1af813fc60433ecdc7e7063dc52a0293f72af778037ed5b2efc9f82fbe4830c7d837ee91ba92a0a0c1a98258d889e3516cc79ac3667eab92c543c3b2a7ee69b2df55fc95e8b56903635ce11bccdad090fb6001acb5dbeada10175fa8c3824bff),(240,0x880e11bc3b94611c8a353c55e8364dfc6e56d230482f090fb04f8d3d0cef7eeb36da8e4cbea50fe7b76bc16a01ae63a6b5d5c55418910d19fb2ba5bd43542fb083f9201de7e233d50025fcb465e516673f019895d4eeecfa89ce56bbbc222a85dd84eac766f707f3495fe2f85eb915c2fa77634217770ec73282eab63c176a1a1bbe054b7dc20359c1f9989e5933f77811efd8ec292237f0c1202a8239e98aa270529ba139709f7573b18e48147a9421ed2fe057a26d28449c68fcca9efebdc95f2391d5b06cd455b583afd801abff84de59cc5fd965e602b3f2502203a3908c8265d7fd20118e23bfbdf9f32c50314f4cff),(240,0x3075e0e0d4defe75a0afecded70398faf2eeeef50fe13278e92c17b56605e87ac813f0df856efc6e206ebf7697196001e4f45816a9542dc989b86cd404ede85ab5b60d6a7cf6c7335a1583087d07a3da54756c9d2c78c3e42fc4fd36ee790f22cfae1bf744ab2260e7d49e718495327c29f000df9c607af60c2c1e8cb8d54bf49df6acf9e7ee9bddbbd3331f55cbbdd29870b3db7d77a451d18aa2bc2ca933be1ce5fabbefdfa66584bebb0ce026bfa010800ee0e35226fded73c3bf02755ce261b3efc1037bb6eeff9d1d288bc32ff4e0c23d6bb9c17b62769abec98ab3d44fbb2e0db40b62fcf42508a98bf2b1ef296c7f66005bfbc5993a458331154af66a62949d59bab0e0613c60342238a0ff),(240,0x1be2316f2ef9080fc4f6a2912571b7c974702e140ec1cbe86fd14eff530fdd7242376e7348cb5f3df07a8be63dc6193efaab1d8368589dfc14149810349f94b9e609d6b8e31c7cb7ac5993778f60f0f0ee000010e47869bcf1d004f254c4902cc6a6082de5d8ad2de501422b6f78b4ff63827fcdf4d4891e3333b2957ca7c7682e0626af26a88161e83f08eea4980e7d81c1e3b8b9847055bbd89d91115c09c267338cd493cda65e1b379266cf6c6dc9fabee2f0f7dcb307f946ada7326c8b7dd76b275ea7b85a276e9399a85fdfae965b1da1785bc0d87ff1816a88f5122a7073cd0837e1d2064071dda488f902ff)]
private def chunk6 : Array (Nat × Nat) := #[(240,0xc294e4c96782298fb09368d553a7b58b1cd98f2547108971da0b53cbbbc7be6f20033f291c7d71cd8e40a40041bc2b8efc53e307c2efaebc805db6f4279a9601ac3c03228fe02ad3ea4904c953d62bc94974cc4ebad047eb62a8e43ca3a2e7e0ab3925845ea0f8bf8abc521ddc08f047775d56412b67561366f5563b611d00eed37af5ec7df8de6a13c5cf922877241547d03f6e7c13c4eccfb8bebacd36aefaf47b913d673f288c8de1463fc9ccb222d1972ac12f3bb8fb05703811918d9b9fcbd4aaa354e8801a127d078386f14f3a92f58a3e04f3a3e131725d37793ddf331d6982851094ab48ff745de90995e02d98879597befb01a5f874bff),(240,0x3180c5ad16adaec090e01159fabf3b99f33f01fd5fe0aaebd54f8d18ab3cc3d597eb443f3d7c79e72e988bc0797e323343bd1efd6b54e91c81b27a8b6390cd08760c4d3668e9112c03ee6cba8803d0b015d9d28c8457ab57fa82d382f08be733fdd488fae72198acfb6eb798f6aa40bb7e2105c7353e1937ed211005fabbc0495e1a022cd3b80448b955ae8f12e26880950c3fe544be197f8ba9a99f201f055c7fe7b5a529b632bc993e76f8b1f393e43ab66039af699962c04bbf2aa08f5c53899c072b93d172dda25816ea2dfaa68910c2cc782ab39eaac541fee76a5cada74f7c782b829fc96b656f6977c40df76b04beb1f5593996434db3ea7bab6dff),(240,0xcb66cc0087e7d4ec55f96956f5f0ef4874a028eee1103ef1ce271fa7c0771a2622fb7798df02785471e3252f5cc4a6a7e9c3baa49b4dcc36f711ac1b299136eb485bb504e682f545ae3e4f6d79c53003afc22eca79da7e6e379eb52d1220f6090ad8d8af61c4ed4a7b7d8cf140dbd82806c5d103f1a707be0b7f3e4f7cd30f7bd56ab4255cefcf0be6ea342d043bf2b263f9655329418d7dbd4c1a358448f85ee934c0597e522530cd5fd03b9ee03844e7bd567933d230c0b2ba5c5c7cf747295b07a23df1e473fe862ef0a2a99cda2da96b5794ac032aab669dca23ddcb1d7aafda685c4fe34fbb1e8259a625097ff3c2e4448c524019831e38127aff),(240,0x23243c9b027d1f3bac67f117eac282d4f8e50accf305b5795f78fa10a1dc03ad5cf4a5eb516d9b15a8f3ba9da60d941f5aef446d359780b8fcaac265632cbb208ff199f93e7bc8954a3520b75509377e0de8af4c09d37e17f75b5f29e2bfe4607f653e22fd68d612f13b34a7239f6e6b10c20d4948df146215adccf31ecf3df780057f737db1ec213bbb1ae9202d0ef57e20061400f406308e987d6cf8c5f00dd40fb7581536e3ba14e7f53da4ca397076130893af7dcddc86733e4f0941fb91dc0893388138f483c11c7963f7382f63e4a779f0a5446fc0bddb41be3a7fa3b2fabaab32bbe0dbccb26aaf02ccf9671f7a89a9c9f2a95d8574456e82b23c45a2a8f5f),(240,0xa9153f50f5a996320a4a0e55d8d15876996b6431d6d91947322be2d0a55cd5633e3e52c6fb4ec402fb8bc834ac67460ae649aa1ad3f2754af2e9007b0e892090619170bd9403e070bf9d93020d5cddc4f46199075dc5566c75b26cea931f44cebdb7e796f668cb6614f7abab626fe9ee98873ca489e0c9ce3d2a78f65d56de0d3a96ddca163ca51d2c930e19a740a2d9364a72f82a14ac15e4ef0cdd49cc898008fc7bca14ef0d6b9de30bf9562772338eef0c0d0e1904ed3bbbb23de9cf0a8e58c218db3fc763ec4ff93c5a479a74c5c5a8e617d418809a0e0a26f9b8f8060f33faa1a11b2038f0010e0087cab74f721895ae590bb65eff),(240,0x9264b653b5924e2add484631ae3357f1f3e8401f94fa819b7eee103b8aaf1ace4d1bad99cce8ac17bd234ecad61013d4d8864be9f97c08784bfeb4e3b20b336eae3dbcfbb4a72cf4c7c51f72ae6a36524791e1eddd89679094c8d8e3ddb1ef58abae50d1996be4de0a5bf2c458794b0a710024ea9dddeb4fa14e8c6ec2332113ea0fed48a4c1ba5a8259bf21c03d70056b1f188fe93f959767dc183ef6a8d9c24f30c4cfe33c15a7ec09017093a0c80233b449d2db3564058d6fac0a4e7426d1e8749def3dd9282bf239eee714e0d3bf84a66bd5d5690f227e5712f06d0b337bf3d9e544ead926ddf33f7b09262dc154bc9859bfc2323f2d50376587851b5a8123ff),(240,0xcad35f924d72d6ab49976e1abfaf65dc36280fd4ddb8beb35050a183cd1fd96a4d49017e8bdeb0b04b000efc815d1bde9d8ee4ebcb0ea4664d1ad2be973e47e8f75b0947aed3e84933eb02d8e3ce97fe86d7fc1029cf6c1ce88850d4f88d50b06876f3e6fa8d9e5d20b45c265048ff26d32d1f15cca3e25a90259fd32eac62b828d4647b10474823227f453026cd1a4584616ff6e13a9e2503167d440093044030a1ed268fc80aff6af78a3d04d30cc7a39bfb9628f483eba73a3cdbccf82336c20073f6e84a0be092cd24a5afc5aabdba43737969e6833e754841332b3ba321e14d4cf7c65a1f4cf7283293594a15067edeb051fbe90bfb223c67d2692715ff),(240,0x6901c3186ec42fe13cbe05abf8ce3b43128de0c55fd3290d0d83bdcd682fdd556666f52e3b2d5a35d3e45dad3737c08fe579d11e7d36780d67100b77d1c362387ef7e6235044181b901e83d4bbcb9eb40b2025cff0b00280a6121dc9ba598c1dddd84723b9190caccd1edbc5a5b6fb0be9a387c727fdd8dc6fc3f6953cbbf9c579e037ee0ae7bc6de86f06d58aea8a7e1b0421f8f54b7936bcbe7b35aa7c31d342a1503de22f18fab24cc68b3502e7b678245ac8300c7e1e0346406f7e9c73150e9c16484616bffdbda629ec0fb130c66b3fec61e196b6238fa81a8eeada1585755e10dbf9cd2bf84bfa9c7c5de2793b45b4e698ccac225fcf5f16ecf378d8d7cff),(240,0x2b3a6a3259e5e504369bcfbbc0cf2ed5b13a279f10de69a900887eec6d1c47af800cffc61b2d10097f1bbc1a4b7d69ec4166ee3896c4ff48d308e23b1f2847c8906dd89c248abcee092220ef2ad4324bf4cf333ed322a5c0bd83657a94b2562a2de0b2bc73daec40af819efdd3a3b86c8c087f707bfd5f0cb91d8b34cce171966565d0b8f1688ce0c5046857c0a2ee58853c259f997d682e839f7ba6d555935f494928d66dd28d359bf55497dcbf326dfd28022fea6a7c0556aedde8ebceb327decbf0101890328f469835b9337a67398069587a9b9719e8644e5d25e20800e04d97e89ff73fb5569d4832c7ddebc851fcc92cd3745bd7f),(240,0x16dcd8e6729e1f43eee2d10757c5bc7bb7190f87009547713bebb3fe56da184f38cf30d73df9e57085bd5b3297b7b5d28b3d36d52342800efd73c3d035eb23fcae72bb265464db6c7155329bdfbcab2ab547ab57ac4c97e4a2a9cfc92b10e4ec6bfb03eae2acbc09af82b67b519f1da57cafdeaa7415ec9af4a66b2dbbf59fa350061f8ddf143ed11ca597995aae4707c83a438cbde49f744a65dec72341bb574b8229df5e0d0db6b5464415d765efa73eee27c35743a451c140a9ad3415dcd7af8b6a47c30fa0603b3facf512e9b3ac3137984dfa30deb7d339366312ee5b6b0b32d4747f3206135dc20305bc853d163105a532854dda7557c2a287f5b2314dff),(240,0xd6dfbc81c849dddd0ab522995e7a82c82018e878af91c43fe2f02e4d184d928b7cfb32163291a5b31d36a14c51b088ebb2dc9bef8ac038a9e3fea006bf756c8aabf737ed0efa74e3a99052556405138f4650245ac19148481e72d830e2aa00c24d6d04d7b0a812477098f7a4be8aa77e9b22803db1d7b6374ad3522dc15ef229dacceb6ddb8ca0f9769b976047e1db1cc12d7e553ef94605320328348cfa95f0e0702d3776a8931209fae9a5c92a5f3920128c4aaa10f247a8eb7f98147a087fab80e6b017fa77d0c9301bf7226d12e46eba9de11e16207de1fa20743f6869e22b3b905f98f2879cf54311425cd030800fbcf44eff),(240,0x649231e6193aecbc0fdad2fe80717f0e0f9442f7e25e54f2ecd7a6b7c5619c295560a3d0f54e472a0a210855962179e214cdac7f41a2956100fe8dc13610d9799a32a3fa5ed43041fa7fabc0415fee42eb649ffa03e97ab0e4b5fe62e6441481111a1c0e0ed04cea5b7eb23aa8586e232b6bf7b4e81c5eb65092c40f29dc1295f6dbf0d9b44de34fe27f269dc66cc330cf0b4d26f567a33b593b66fb6b6dceba004bf968216db048ccb133bc3b79c909bcd3b61b9226fd22b47a3ed36b94c3a8329d42f3d9d54b1f98e57fa106396965f527b80039e9122ee6c04ba6f88e9270afaaa8a17c349357aca3491ff2030bf66e8857c7308d2b927e57498ff),(240,0x422d8267a649416c75aaed65cb18833d293912e666f851f62dea5246fd132bfb98e3cf023e2a077eb14f8dbebc2227ed454af6f4fcf7ae23c06eba33b85aac369758404f86e9f5d4fbed48f40fcad5edacf8a9064ef66c09f78335f7a5355ec86191c04d2fcffd13a2183ad506fcafbf5cb16c2192be6c49f86c0617f72f60c8ed9aa2f7d253a26f21a915e09d8d2020278063bb847021f2bd4c3043f028ecb4c9b897ce62451ef921fe4cc4a74a767f6a95d17452b027b097df6a7813dc3004df896cd10e71e6b255a6db3a2fd33edcc3690db169e689e8e950d19caeb404c3e4dad062ac0e529b56988fe816d9fe89feef2812606660aba8dfa657c64fbb9f321d7f),(240,0xe0dec0a7db3ac7c4bd27879864188df0eef8d3524a347c4fc701c60d46968f819253b6275acc9af80bcfc6a46ac53b2503ad6fc2830815c958a18a5ff9bec1aed7769d0d00496a50f745c9d06784a4b997bb153a874138d5e2a3f831681fe2fa54fd26f724d5ed184ae6ec372135a1c961057a879802fcc60ba6b4180d4fce62b7aa3c1e404a01c90c283496bbe47d34a0d12678b13aca8dfa2a10556ba41d0fc098474a85388db6fd800088837ce8bbab37dd45fc1c3e25949b56b38f896badf1bd71944fa940de41a260e7ea5c1737e2d414abab3568a606e9f19e02ed7067b1435a1f42e858965870586d85150ef0b4b324cff),(240,0x1aaebd35e2deafe1eb76ddc6d4c355d041a2444a89daafc6e1bd89e82f49aec8373af53fdd518f75f3d66332ec0bbeb480c5194e110fc1f45468288fe7af5b217df4d1b7844588965b5749f0b487683ce908e09109d390b47b6a87782b3b9e6b543d1c1c1dc2d0c8b677fd6f963e13517b864215830f1a3c1325cbd567b2abd68ac9f2b525f828008ff8e917dc9ecda8767a1ab5c73df0338ce1167997c0807aa018eb23202cd697fd56413237a8bd0a1afa31ed707fab99ecc9cf88008ba3762546bd47673c1b2ef03c0b8b7eabfab01b9f8b49b2d17608959fa933d979a89bac7b45ecccf31b6b90bdc381092616fbeec8d6fd0506f348174a96ff),(240,0x62094e1b58d2e876ed8701594763dccbdc8095b255a1ee259bb3f7e68a80e4fc364d9de0aa064838ee9c24c990280a2700e07280388e051e8ac468b100ef90091001c77702128a47cf45d2578c7bce916bdde791bdd0ae04076c3e48f0d7a54da121cfa97e2bcbd11e39c5cb9602d9f0e7dded1df43dc4462fd7be65aa022bf9dd9c3a5271ac8668dddb759cf998955cebd3028f06fa8d7263d9700e6e34e5828ebef42578e6d1f5647830e8f785425a0bacf9ded2f12fe3c10fc5bcb4f4adc05d497fcff52b50f65f3028ca374bd6acbdb0465501e1006dfe0965f198b26af6ae3d9ce46521e819764ff)]
private def chunk7 : Array (Nat × Nat) := #[(240,0x102c6ad1e998525ccbd7e61d34bf857cdbd9f56a6fe61ab896eb3b2f5208749b3365f1ecfd12976ba241319694bb9b5df4101adfb8384f38e9ea2f8049328c2be4f21e3598fe30d0a3dbc7365e0908de8990f612ef783c6b39f14c41ea50c4fe369a18f9d77883d43ec4306fdac242fa45c8e0d67ecd42aa1991fe2f540547e59c42416ad57c8693d53b8b515e0d4dd31f744d2e7642d8cbb9bdd3525436fba93638d0a8622a33d7b2ae6ba152bb84233afc11d1fe2fb4edd0fcec8a9c03d916fa5df02d02b6826f86077a182522a73c912c68f836019bf2958d33671339659df32c239b60b73d27241a01423bc013b17846829ef22dcb2ec5ebbfa6645d573deecc846bdff),(240,0x31e16685df8f2f8201c28ee110f8faa78c715b0df6ab83c3bea8d101ce4abd2d280f5283c3c3c504f3679144a7fe83e1259a45ae8f62f5a231af41fd7aaafa40893fa9313cd32303937b849aa6bd4ec05cb177bb4dde2372f5906ad1ee249faa8fc8a710f4fd10cf39f11e74236979e60406a5b9d451eadd6a2673650829c59e21a758b227853673258ae43daafa2d907a6f04a1f8c8f7fdbec400fde9a6d54d7db63577915a79e9ad4f5d1e7302f4dd6c6d83921e1c03631fed9fb594d34be9a5596eace8ade5cf3cdbc8512df42619ea3d6afd996c3eb33240f0071fed4c525e9df2899cbc9af6b297396dad2188f55077b86f04021191d8ff),(240,0x245f46f60c504eaee1fbdb689bdfbb3f55d9b4ba9a6f2b0015fa8de00a434d5cb74b39750bc37d36da4c8773a7e060611bc4b1378cbe618a813f799693a0b089b9751eaa58db49dc96782f60064552c8a84f1c3d9d710f097c541b78eb3d2ef678c253257982ff00f0199f9e89225d27929ebe2902e837655ebdd12134e72b06e76b9a187a0dc85114461145db210a04f3b8aebd2d385c2db4bfe0913273a17490151ac59b29341ad514c23f1b92156fa797bacdcf821efc0b774b6322786aed1bcfbcd40cfde55a4f6bf3e5fc829623411ed22336d5f58f657a0734f82c8b60843aac940b9da0c9b48852cf06c3ffb02edfa7abbe28cfc4ce0039f80b87bbff),(240,0x41862fab612a1df3e1b263e80f7af16c231e47f27d1ed609a56ad03b2c298f39cf3b4f7f71ab3d531f3c78010fc0841f21fcacf4bb002010191c7786394e5d8383074050d9e2da4a56d39b87a3df097c15f877889f396af0386e530aae547b5435d5f9eb9b918abb2bbc577c01277e031448e22c6409e4de9e61dee4763b860b0371e141fc58221c91acb65973097a2d9cdb78998fd3ce9ee59e3efb23c3f92711528c030ed34a318b52a1dbbb94e81129d57b3211e763250cd84700792c969f0179faea914d812e41c7728f11b2811c8c706eaa72a621a117979e4154a10898ea650575acb557ecc555e17b84fe01bfa37179fe47a526d5ff),(240,0x143bdfaf92b54d7d95eb285819f7df8b3977346ef3df0535a49c55cbf956b9ea368235ce6ae3196dbae8540987fe184050c243e87758603b18970b218582a43e7ba966b1846514f0db893390e524db7bc9ad2f5bb4148d262c4de5dca216effe4f2b85e9d806cebab7eef6f9a4786f12c23ef1cc47622e57ee30361fee91a118c26e83753d64d9ea90babf5de5c391068c927404154a0c09ef686746ee06f863b1aeb0760bf211ecc6cb8b01c0a4d8a5e8029c0df275fef5fd21bea6316fc43cd0ef6127b48f61147e59953525fa1039df803b8014b9f0b83bf9b4a2b6ccda1fd1453e63a3b4529c977dce75d22ea3f2a56a30ff),(240,0x53d1f125dc307a8e0542df42adc8a2822fb23bf74f23bf387f05477f069888db4fb339a7359205f1cc558dac54d1f7b24f576f169f0671f867a0394d4a3700245905ac5aba2794a8484d156df631f721dfe9169dbaaa7a56bb8de750a81d1275d7f09e327bfcfe112b70713b3db04ee0dfb2682c57586b73c93fc754a894eb068372d94b9770f68c0067e050a94ea2b2f2d31255f76913874f1fedc55902a2ade8b4a93f358be3e309be345c6e1512d6b25427cf6837ecbd1c8fdec4abf952dfbab7879e48ac8bed22e89e47696cb18fbc8edc03e0fc232ec4b19341678484ddd12a25983c79275699d73827b74b525f09f1602f9ba777cf55190d26bf4ff),(240,0x4ea0c15c536616f26ad9ed322d18d941b7e966dfe512b1bcc53a35801f12e2a8577a996f92f6f6efda04fcab151a4a32e6decdca8d3680569b6deafe21def079ed0f90780bcfdc1f36626e01f1040e391c813b855467b613ee496bf779685d73ca249d2762b2428a56ddad51e9d6a36aa761d9ab09e49b07c15f947d15eba0b7d7b8aa88742b22453b7894c5ebaa879d3a3533485e4dffbc22b7e9504db086459f5a6948dfd8ad26ece7cd67f50abc5d78379688165044106752f07c6fa8e860784305eb3edcfb4bfd5eedf2833e72350b9eaf70ad3491a44b5318acf37d38bc7b92be6f81c4182e2fe0ede0346801878b536012cc47cc6e8e7e10ff),(240,0x11b27da29c57d1abd78a3dc4ea3cda561b823d21e9c720098a8b5bea0948fbd9dbbc0307dfedde11916899cc4c649e274d2bf2959c96679ab72351a60239f673d1384e9301d9f8f40aee0d4925055f59b23e64cb930d1ee04058143a54b6d8b0cec272b841921487b0e96c9e4aedfb13be9ef0fbf9d7f355a3034acddf1a5561d3260fe6beaaa882bc89a4b2b74d34b053de5e55a341227e9d10cc7a744a268287450b7d15f94597709e20419e011429df6168e92d5220a321dc249efa089414e2513d1f4a31c0018fa0a1df143e107f48f96603bba6b78d2fe05637d07f9c1047ee980450ce57fafddeb03dda31d095f7f0ff),(240,0x119c62f24d9001e1c0a7a4e49f0ff70b656a411908f56b92d0374baaa17525248bd0adb0c9fa7cdba7d1e1dc64fafda9fd7bfdd59f2acc0f9621b740a9539cdd909ecdb093d32d3e0a63fa0cdb444f6517526f5bf2f0bcd27d4357f5d7db42d8f96eb5fb2f0f7b784659a6f2e9644f8d5f0b2c6a3af9cd5c2f8e579c52c2d4e94d9683a87b926e142c2de95826527c2a068bf243bf6c08a3f1de3b156b01f29c539c88f8c750349c0087889c7e03bd5436b3b661a8c67844f92f1f2d3ecae7f321fcadb7d5461c99964976d1c63d46f630421e53873ef1fb5819aff7705be21b440cbc57aa08f429e9d4a68ad0171a84adad0ff),(240,0x3c670fae8034fc82d04cd3992d4d6ccebece0154fad71d2c29c104a865c8d9aa31a87888159b93c45fc2fc0faad6440946cc6354eefcf47b66f23fe13e5b0133413f2903c10fdd4f370bbe1213f2295443ba1b67023859f72f4adcc4d5fe757e023e36b378384a9aeeb1dd749c695aea8cab57d735fc5de3f54fcc3343d3d9d604c05a5d934bb747e4630ec654b69d48b7386b197a66b51c877c0197e910f68a9d3e0438110cc9eeb10b4930cc20d7893d32fbeb2ced6890ee8203ea0cbabefd68fc8fcfbc252beff53ac16adeb485a01c2ceb939f2e6313a79e6260aeb08eeb2865a7ee60f0a14f3103e1f86b960d9a9222d4709964397bfdaff),(240,0x955dc348092d97ced49884552a81bc0a958cab7072bdcf5f32ea937d29882144e38120b783c4db6d2aeebf9770b1c7f0a96fa8a9348232b35279d53a0a02507e729525332bc557f22a49800b7fd56a89124b2996a044a04172800f5579c9f82c7447a019cadc865e883813c060010c7e3d673f7ed989f9ef48ff401dd75392e04d3b7ad5c8529f54f81da99561e7235c3690adf42b46d808cfd19fb521397c65829eb28c14269f45de949b52968ed4a465d0184906ee400128020c463b83bbb63d1636eb9aab5c96f306be1523cbf935ff2e17129d4645f0c4434b621f0988a66d93a536c48460bdc4fddf),(240,0xf3e6bc2c4589e009bf9adc8140a4c039de0cb40086031cefa8bf1ae5a839c93af22d8873d232c476f0708785cc6796f3f1e822b8072d0328037e0ef936e23f9199e5dd8a3471f21a76eafa6b3cd056175bfc2c4a3d41287bb85bd764c7a9d9d1e030101f75ddd33dc77447ba584ba1948a6ad8d3e3b15ecc1cf0a42422dbfb4efbdbdf8d96932391d59c53add51377c4b3c23797dd689c23dab3cc07b7ee156640cc3bdace16c0bb45ae57d33bbf60f4ad9ea2a6a2ee0ec0a94f9fc586e8d8678782b95764aee141309310bd42d3562726ff51f4abe549bc7b42186ad04f299de625312d784193ed07f8a9735eced47a002bf296a7a958b236bded4ff),(240,0x21990c7c55a2f8032ffab1805ee927dd537e8e5c5fadc699bc059b3033bfd46a26fa0e726e35d8bbe451c810e285e295d744b5d5d79f46a4a8bcaaad83559f7da0c63e25ab92968776d087a53d7357e34933ad0a7178362ff350c6fe8880d89002446a4c18c4a92cc71aea15097ab4a37ab3bcb864461bc69bd02659757b22de838ee6abb2778c8dda875f275d0484764eb5503e0b3f901f116893e4e6c4538fa75c43921ddcc5a622c8aea6358d43eb761962eb9e0fb3f7d04f7ce05441b16cb73b6b8dd6f0b0a78b65087054a1f27dad321c8b37450a81be6605e55b829569f7e2977dc893fa4232685082fb70e26e4be8dab402b4bca48dec92ca47f),(240,0x51f1e2b4934b68679a9e950a0dfe091d8905198a62c92a3a30d07a1820648399bcc357ede787af60263d0900e0d9b11e803725294fcaf93d3a2efdd0520c6bd1b5f79be3981703d945af223ec61aa01e2d347ce125fc22d7e35fdf1c41a25c3aef65c4d169165d838c3c772f296f9a57317f9979b666c7509f0699a74bec8bd165aad876e4f28b87f95bfd30396bf9a72304698ea1bfa39c44a018760d62d21ea0f1e7e1601ebf3cd4f204c9897655d179821b72f6b1090a78089aa82ac2bb89f89ae133dfb6248338f4ebf9eebce6d257abd2c4e0e61192bb1494c0cf527b93c69e357d5efb8b87faa7e8b53bc14d13b1bb2d6a7bac8cc37f),(240,0x24ba252f18c32d6fe13abf0b3d917b814030ce0a3ef1ad4c595487228f70b0fe02cbf293ad39282b5fe9e3c9daccab332567c8b3c6b1b9128ff4e5e65ca83b9abcfca7bc37cac3a8652d6b1d3b7849f4cd8583da3fb9a43b72455d8f4b386c541333e9b4b3d54603349d319c117ceefcb409d7e043478b524c9efa548e8b1140692871f7bd6b1ea078729c6345044dda548f49b5222a43bbbc0403c467a0ca43fb0b580fd44654fdde8d973d407f12f7b09dad95bba7c6a71fc0a27e3d4178c93532a6380430e767acde227bf5c445f9d8cb2c5c6ab7a8bab4cdef57dd382d2f10be02599476d4b6b6eee6698eac4d87d6b38504f49cec24e38efd63aaf7f),(240,0x365454a55936311d27cac4eddea14112835b8e4bad196c5e5bc13117fb7e5f48553b812789b5f7b6ca270d48d0d9dad64bd44a0a5427ec2785c4aac007542917316cedeb6f032dfdd5e4075d740c575566e512000e11c2e17109012578ea64198f1c237b496eb773773d022bdb9573c188ed064a260c1e18b9e829933e99aadffa0863a1efc873fc8b7e16e501f8288f8217d78143aed1edcb328560a4d819cd235b6af4fe0273fe88ac3820d2346687242089a7c5d66b6f68465ba14ef916ce51493597c795dd92010aa84a6839a506130ae88d6c57287439db6b54374de99a8aa2d31797dc2b44ff)]
private def chunk8 : Array (Nat × Nat) := #[(240,0x159ef1d77b1b4c7bf432ebcc89abd07660c48b45a9376190e5156134ab02c1b6120d16497b0c52bef6d74f01b5fb80548777d176a16f30f3e2d4518934e4770600051668f457b16bd2d5909bc19e654a229c957dd526b8c60038626c1f2b0293a7774beb27d537f392934f733f9fdcde7ef00d9fad54a22952cde37716ab85be81af014ed969add9e988f6d805b0c011967551994d7b950523a81cbf95877662e96377c74fd0bcb40ec601b96f2ec61b8db0639b0e746beb9bd18d6b9a2f85d60723f26ee5c121051169c1d20520911bcb58cdda77905d4c366aa24e470ce05912d951d25ab16d1458a5b3e41535eff),(240,0x1083c2a98085496c10b76ece3bf2b318e0175f9d7a0ad485020980cc9d22aff0f5abb502cae80705e1ef8361ebd0788e91b6c9940a6df80112281c8682131e32f6afbbd3fb6711e1471e1e8e325bf8ddffec6b031da174d5e7f8723a235d12dd21d41ab700babe7bd278f3281f2ffc776e7d6a8f674c2089f2d8999adbb317bc8527d9d62fd8469d1c867c055326ae8b8f0feec409b042ed4d815ac333d21794e299a177da21be029e9deb3f0db17a59d62ea8912c20f03be98f2579279b86801e8750f3c78010fe9ad358baa98cf4f1e7bd052607a8be5bdff576efa457eeb62efc23b90976f395f6d1c8978ff),(240,0x228ef581df56f2593edb03caa01b6dd610c4445332a089208001ca76a6d08497f28189402340e09596600e23bf2834ac7cbffd3f3e06066553b378ce74eb12d6e2d4ce634147cd2f840043f69428e75d618e9e612e312dbc54b9d19bc96460d30930b77cd1aa158999cd72c19e6ea359137cd739ceb1b4faa22c7b38a723413af4ade5af7adccffa9dcc6a9274b7c9daf486dc3d6c8273051a7b46eef0c51fd97a770a38ba30af64d08165f1dbba72fe3fef4c9a319085425df60ccd1b6eddbd9ada6043064ee64c11d670a863d7584bf3c0de3b3fd870199bc059ab85a73b8252dccea14590a4d1aeb3682efe7f),(240,0x6acdd0996be611964c1a7568f3680632c3c4a23f806b149b76311158c1dbcfd1ed2ecb6abfd67d837618be95dbc45bf7a6bf665b48d73a4836203bf227a23cf6b7620de8cc8f6451ee4761ee5e090645c4ccf758af9e540a02cf17bdbee9903dc38fff539e10e39914048b5cb55d056db9fa158a454ad5e6b8f481e45a250506e89080ecf080df52c650bd24003dfce090dc1496fa04a69d0e263cd3f73157f6d13d151034ce55fab87050986b62309458a60aad4b75ee880c94c991fcb8be60235fc614faaa7695412f3fa55c8db8c7358af8f450f7388335294569556d4312def7caf5dc26dbb9b88a9b318f080df7f0b03cdf803f592983ffff),(240,0x35bdeffcc043786ad8b7e53c9b34948b25866e2d255109dfdb60a0dae28d73d1882892304d64c6d370d2d07ecc60505bf6249997cae8c7297b60e7c406a54525cabda62a8b94381e933e6092c52bdc7cebe6a09e03d3a2dd9a3789be657a19b46fb03735893932379c8e94bcdb1cda9a1597a223847abce069dc87c2dc6f818eff7b78076004d541c36451d8e07c821877ea670970d58352b18e090624012601917f3b24d6a0f40565f970154c680a070204dd92a610f3b033436759f515e152879bbf4c7f52daab3b9a48af9a3f02d58440fc3148d2a7b2cf98b24dc93a8e7125f1f281e42f64db0cff),(240,0x10c1e7169e1eee870029800d42b471e63c36d141b35870243e2a1deaa1cc69e5ab6d1990d510842102401e53c710459b2083bb9285cf693923857317f8afc37ed83df76e59e31f75d2591566c7426a0605213e018e60303f307fe42794c53d02a163d3cbdd77642c80a1c1521d5931a9cdb62d7ea68dd00e159b1af33969952f063820a08b0d4843d8edfd455def5d08e7ee46c3316cd3e9471db1b1dd5d52b0827b9b694a5926fba855efc45c6ca6d2cd5b0198f070d6f210da9cd2517a3d3336569b10d7897c62360d15c65c24005819a569d6844dfc22d8e23e68079c72c21be3f0620f8560a7d9335e5ff),(240,0x2d05c5782856d267d35ff4feae46eabdd1df5ecd71c9a96ea96ca19f3ccb44de4190e6612d4df6bb4d51f02d8b0079fe48dc9584718e749d50768f60147977b8f412682648b38949d2ab751c120981677b2484f48344b8db176b6d28c7a15a9004995038383030150193848fe85c743e13236e138d8cf86090c64e5fa9ab1f3a7da3c12d7e000095265aa6560c25f51ce710f7a730148585ec5a13c8785b76177a7483bade751695ab8a3ed3cf737a435ef68d9d5661858a4187dcaa2970469d9fb1575108f300a22cbafe4e406ab5156d812b642c72438a849e84fa10ebc192bcc22f8310fc0acac289898170d2ac30f3e5eff),(240,0x18da4bf04221e10019f8255b3900940112cbae413faf12e4117f2d885634964b08808b632ada88b7a8401db9a64c738ec2782499d6274b73454cf8bf94c4497ac6897d81e89b13ec77167404cb295710ceb970eae9d7bf86acc828bada5705e406901057da31c476d445839eed2cc2307cdfa674926804e9f35904453453a6bc9154b4bafa1a0d39adf4d94c1f94251c2c90b69975db09d9f9a218132cb4a2ec89902e9178e8b12553c43ec0fd11fc0c647b80f0b1fc7353daefba76d909c8012ff1a92cd6ce01d6c1d788c1a43e68969584b219d96953c021f9e145fb62ee7c718f7a5cfa886bcb0aebaff),(240,0x1d706dbdd91c43be466adb39f6833e28b8c492084104f24820025f71a4b7b46c7882613fe0be81e8cf527e8d521cd50358d0a20f9c53031053dbe3ccb596b1f1578c8a2027bfcaf75fb47811dc031530ebc2021af76a3454308d392a81e47378dbd891f95c425e7e3e18cdad22db3a38f5951af97235f188e4feeaf68f45ec2c7850282171db461fae5671e449996919e541d91820c2439f80f33782649a1401b7f656a028d2c940290a6870b499ebc31ea00282033edc3c885368a31a868027b564b9a0bd708e29f3a1dbe5c329d06dc5c4247ba250393550b555ae10ad159fc9cf877ad04efae2f0c3e0cf1af2491bbea5ec1f),(240,0xf0f405dbd837602f5a53758b5add945590d69982387c938ac0af7eb92723a4c3167042d0686b59c755ad8f88002cd9a5e574559eae6c529dca0077e528402c406cba95e8af563063b858d11cc7c3d2fef2f02b29b027d67c11ce0ad4e425ed36520c73f672b8d392a59110b64d05b35fdd2bf3fe9e00d3f294ac3177f3365dd90d909e95da3bbd36ce1504142cfdae8a2a01511a1b90719af1f62a629aecc498843184bb9a1ed5a370e23739d8174d148dbbdcaf931f657b140b0d7fb47739659e7189df11bb45a55d145bb27d2ba57002dfa962ddc932221e21ceb2546becb13e07e5bb19ff08b5a40ff),(240,0xfd988a104af6f352ae4cf845206440f42af3bb12c13c929605d64e973fb3cecefef265a89c68af74cc241b6261cc988463392503eb6f46d4a22e00db08957a291ab8f3166ebfdca3e005bff8dde018ac98e2ad954d43adb053d83cf8a52804769ea23b84c914684238b9e952e2d923a78d4782aa66adde15ee4d051955f424afde10c5209a342e017ca9d451ecaceb46efb05f9a958fe024afe9c2ef6a5b8838fe36f05b9fbced4d21c23ce8cd38ccdd93c7332fdd9423a236aaaa74a47a42c1b041e63d22dbae94a484a66a15e165afb95c97aefab37656ae9f24f42db60bca9b565c59b6ef085fa585ff),(240,0xe54c61dd92c7f4ce665cd5ffa5a2a099cef5c3ceb10f0095f8471a5c4d2d377ae5ba100742c6df08ce7d757121bcba04cb2a1b6919613adcf894c4e6a82a1aad4409b0a32e91a16b261cb08c0605bd3d3c84999192200c26e14b4148bfa9f6d7ff3c937bec5e6f46b3abb142738b143d344e899f58ef75280a70c1af74667fdde00a3fa839a6d317c2521e6f2183ded25d5ff6a508e27c1293c44da980f681645e19106775a17e108c822884fa299e63400e838c39796828842c09ce4007c62ffbbf9d3de6a72faea85f0ac39f1097d9c9e318542ff2ad99fd7738325bc790bd47b20b0d6a9c4b6eeff),(240,0x53cebf7ebbd8393408e0d7020d99d1d294e84850e0c3cc1b9d8470d00dc5f597087f0ed5a11e71167f74ebe93ccaa41902bda244f3bea931f03c5f8d5b042373020014a55383a0519ad59c3b182b1549482b5529b10e6663a19e690caed0ae5c672b11e46c4a1622cde485fb19d35eecad5a5e49d99984fa012ae275feb1e86fe6b3d066b4c8f9a1094131343b050e8830abca740ad245f94c29be703df2ec74d8760dabf0cee5452690c156f047698df3813ab58804aee9f62383091a0a3af8a9b71ae1bb00325dd8acffb6a31a373330cc566f145004515e3b16f71d7680e19fc1a15ca0d0b79be929ff),(240,0x30c0a162a1ca48340407a027584ecc46a76035e812543301216e05410436c81a461e4ee279aed3ae9694b4f8d67d4070b2b44a1baeccf49a7308f9974a4b39c0b2804a68c315bf2115ff225781e9da172be037257f7699ebc79e1143f16f88e48e49b8509aa1404aae3d3bf1aed1b7277da2d2a84ebbd100ab4b4d6c30d006e3102017be9612dfd560ae8b471996d9c4a39998f51f049177de767ed6fc43c3a3d5cad547d87fbab19faa452db3b202e7510c07048a3082fb8c79e6cf0049fd0f04524c981b92470ea58098ec4acc95116393292934aed66398862b9548c8640dc2fc634e6ff),(240,0xcb6605d895dd1d4cecfb050c5018629b671cee4589c284070770714ca9e05dffcc75d0ea524fae3efe3d48e7855f935a3d5bce8374fcb03167875e690e0c48e44d9a4d36bebc253cf9a6b4ddc264b0e47b0e96e18c0664d7417f26741d0a5425e32f19454a10e799a15c50a675a4ceabf31994c97dfcc7d9479ffd9a1f712063d734cd6f5f7e7473770ae074c88b98d4f9b3c0837ed176a2d959e5be5b2b5e3347b63168b3c258f9df3a4c008c5226f82bc83be28d0e0a8f3b9375a8a49df2a3914a96f0ceb5eb599486ff47a4ff6d41e552521ab46a89b61027d9cd3725085b48eb89dcfbadd5475fcc5d38d5a8d),(240,0x5b1a5af4fb4d772ee8a5f81e97138da1ecd7bd4d7820bffa0793fd948a1121dde2e1b870d52ad95fd489b650504b38ec967a0579e8a1d2549da00e946d36c955acdfc1923ba9d7aacf87fae1953d6698bc661b696dffe16c13689b34ecc5eeb33d182d552d21737aa45c815e22e5a763f7c0b67e120f1c807841b91cc12b13f1dc59af9827b508e21abe10e0ecf705224d6720729ddea48f8858567e8cb4cca086f55687a5dca2b0a0ce1dc129dc724b66ec7a6afe2cf0f7f1460bf931e23f1e43c3b2314b1e916d44bdc60f39f9c86287b08650e095ee01148614fc12b7630656c4608628a3aedb353b5c4ff)]
private def chunk9 : Array (Nat × Nat) := #[(240,0x81e1027b76d5a080df0671f804499205625086e208f8ae5931804460c44b3b24fb294b69b38108b8c5e96d4325a1af3f8cdeec92d6718688c5cf90197f16a9692c7fd892c3e25452ec552edea6c352fa6f363ea1e70fc2c4b53c05b7ef0c899301c6d771a21c14690461d9d23257abd726b370d4c057476787aca45041836aab0928c40b4358864aadad2286f0d9248ae6aa0dea5efde6307cbae5c6a2bf94aa9bf69371508b6e34af6b5a5b53929a64566e39fe34af0041f9494bf5d095ff0158e12d215c49c99791b77c8cf2fd4d4c95d2c8f0f30b3b411b60d5793f300092d9ec932f2059d0c48a9980d56f00814d4be25aff),(240,0x6570bccf87dbcc47d1df8e1fe3adef5120670d24c85eb8f3cc84446e7f280097f5749342891a12a699db5a54f5f7da7a9137a12a57f2f5d1ea96782c01785b4252986b1bb4853c6c6a4bc84da1727e327f177b563293f6b30f293c39a46d5323e16f0489fa86b9c412947a7745d16c2d813c10c80cc0d8bb7a36494924db8a4458f7f80391d6687662723396620efa7572aee695c576c1e457d3a7f48e9aed5cc8784cfa28e9687beda03130b620441afdf207836029bf90d812e2d7a0d729d36f0e46108652d054af2cf1e0bbb9440a1d4826da34daa79b7262c0dbd5839e986433412d49fded78b0e8a7e086e192c3d99be973fe348b91f6d9c96727c86c97f),(121,0x6757e0d70a5fda0ff9003d4767f115ff5605fcf9f36aa16fd5b3fe2a7d4ff7f8eff5799c7fec77f1291fb4dfc51fdd33feb63f9c3c4b77fede33e807f085afdd4d9bfe31bf8d9afd65f0ef92f59f90fc2f2bfa4dcf974fe85dff1781fee77c7d93b10b7dcbe9a587c9dbff007e066fca6467c3237f484d639c3de2e6929d047a93f7be617318c370b56f46fe791e441256ffb6e37f99f337af44247eb98533962722c5cf128c9c7f8abed72efb06fb007116302152dd137376ff)]
def pages : Array (Array (Nat × Nat)) := #[chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9]

def piece (i : Nat) :=
  let (n,w) := (((pages[i/16]?).getD #[])[i%16]?).getD (0,0)
  decode n 0 w

def span (start count : Nat) := (List.range count).flatMap fun t => piece (start+t)
end W40RiceTape
namespace W40TrieUpdate
open W40MaskTrie

/-- Return no replacement when the requested column already has all incoming worlds. -/
def updateAux (bits : Nat) : Nat → Trie → Nat → Option Trie
  | 0, _, _ => none
  | _+1, t, 0 =>
    let newValue := t.value ||| bits
    if newValue = t.value then none else some (.node newValue t.left t.right)
  | n+1, t, i+1 =>
    if i%2 = 0 then
      (updateAux bits n t.left (i/2)).map fun child => .node t.value child t.right
    else
      (updateAux bits n t.right (i/2)).map fun child => .node t.value t.left child

private theorem atZero (t : Trie) : get t 0 = t.value := by cases t <;> rfl

private theorem atSucc (t : Trie) (k : Nat) :
    get t (k+1) = if k%2 = 0 then get t.left (k/2) else get t.right (k/2) := by
  cases t with
  | empty => simp [W40MaskTrie.get,Trie.left,Trie.right]
  | node _ _ _ => rfl

theorem spec (bits n : Nat) (t : Trie) (k : Nat) (enough : k < n) :
    updateAux bits n t k = if (get t k ||| bits) = get t k then none
      else some (alterAux (fun old => old ||| bits) n t k) := by
  induction n generalizing t k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [updateAux,alterAux,atZero]
    | succ i =>
      have limit : i/2 < n := by omega
      rw [atSucc]
      by_cases a : i%2=0
      · simp only [updateAux,a,if_true,ih t.left (i/2) limit,alterAux]
        split <;> rfl
      · simp only [updateAux,a,if_false,ih t.right (i/2) limit,alterAux]
        split <;> rfl

def update (t : Trie) (k bits : Nat) : Trie :=
  if bits = 0 then t else (updateAux bits (k+1) t k).getD t

theorem read_update (t : Trie) (k q bits : Nat) :
    get (update t k bits) q = get (add t k bits) q := by
  by_cases z : bits = 0
  · simp [update,add,z]
  · rw [update,if_neg z,spec bits _ t k (Nat.lt_succ_self _),get_add]
    by_cases same : (get t k ||| bits) = get t k
    · simpa [same] using (show get t q = if q=k then get t q ||| bits else get t q by
        by_cases eq : q=k
        · subst q; simp [same]
        · simp [eq])
    · simp only [same,if_false,Option.getD_some]
      exact get_alter t k q (fun old => old ||| bits)

theorem update_good {v : Nat → Bool} {world bits : Nat} {t : Trie} {l : Lit}
    (good : Good v world t) (legal : bits.testBit world = true → v l.1 = l.2) :
    Good v world (update t (key l) bits) := by
  intro q yes
  rw [read_update] at yes
  exact add_good good legal q yes

end W40TrieUpdate

namespace W40TrieFastSweep
open W40PackedBoard

theorem subset_iff_same (incoming current : Nat) :
    incoming &&& current = incoming ↔ current ||| incoming = current := by
  constructor <;> intro eq <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have h := congrArg (fun n : Nat => n.testBit i) eq <;>
    simp only [Nat.testBit_or,Nat.testBit_and] at h ⊢ <;>
    cases e : current.testBit i <;> cases f : incoming.testBit i <;> simp_all

def putOnce (b : Board) (l : Lit) (bits : Nat) : Board :=
  if bits = 0 then b else
    match W40TrieUpdate.updateAux bits (key l+1) b.bits (key l) with
    | none => b
    | some t => ⟨b.width,t⟩

theorem putOnce_eq (b : Board) (l : Lit) (bits : Nat) : putOnce b l bits = put b l bits := by
  by_cases h : bits = 0
  · simp [put,putOnce,h]
  · rw [putOnce,put,if_neg h,if_neg h,W40TrieUpdate.spec _ _ _ _ (Nat.lt_succ_self _)]
    by_cases eq : bits &&& col b l = bits
    · have yes := (subset_iff_same bits (col b l)).mp eq
      change W40MaskTrie.get b.bits (key l) ||| bits = W40MaskTrie.get b.bits (key l) at yes
      simp [eq,yes]
    · have no : ¬ (col b l ||| bits) = col b l := fun h => eq ((subset_iff_same _ _).mpr h)
      change ¬ (W40MaskTrie.get b.bits (key l) ||| bits) = W40MaskTrie.get b.bits (key l) at no
      simp [eq,no,W40MaskTrie.add,h,W40MaskTrie.alter]

private theorem swapAnd (a b c : Nat) : a &&& (b &&& c) = b &&& (a &&& c) := by
  rw [← Nat.and_assoc,Nat.and_comm a b,Nat.and_assoc]

def propagate (b : Board) (u : Nat) (c : List Lit) : Board :=
  match c with
  | [x] => putOnce b x u
  | [x,y] =>
    let f := col b (neg x)
    let g := col b (neg y)
    putOnce (putOnce b x (g &&& u)) y (f &&& u)
  | [x,y,z] =>
    let f := col b (neg x)
    let g := col b (neg y)
    let h := col b (neg z)
    putOnce (putOnce (putOnce b x (g &&& h &&& u)) y (f &&& h &&& u)) z (f &&& g &&& u)
  | [x,y,z,w] =>
    let f := col b (neg x)
    let g := col b (neg y)
    let h := col b (neg z)
    let k := col b (neg w)
    let fg := f &&& g &&& u
    let hk := h &&& k &&& u
    putOnce (putOnce (putOnce (putOnce b x (g &&& hk)) y (f &&& hk)) z (fg &&& k)) w (fg &&& h)
  | other => visit b u [] other b

theorem propagate_eq (b : Board) (u : Nat) (c : List Lit) : propagate b u c = visit b u [] c b := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨v, tail⟩⟩⟩⟩⟩ <;>
    simp [propagate,visit,intersectFalse,putOnce_eq,Nat.and_assoc,Nat.and_comm,swapAnd]

def sweepFast (rows : List (List Lit)) (mask : Nat) (b : Board) : Board :=
  rows.foldl (fun acc c => propagate acc mask c) b

theorem sweepFast_eq (rows : List (List Lit)) (mask : Nat) (b : Board) :
    sweepFast rows mask b = sweep rows mask b := by
  unfold sweepFast sweep
  simp only [propagate_eq]

end W40TrieFastSweep

namespace W40WaveTape
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Joint

abbrev State (rs : List Region) := {b : Board // ∀ (v : Nat → Bool) (r : Nat),
  AllFit v r 0 rs → (∀ j, modelsClause v (read j)) → Good v r b}

set_option maxRecDepth 16384 in
def initial : State members := ⟨W40DisjointInitial.normalized, fun v r h _ => W40DisjointInitial.good v r h⟩
def mask := (1 <<< 17329)-1

def advance {rs : List Region} (old : State rs) (page length : Nat)
    (new : {b : Board // W40TrieFastSweep.sweepFast ((W40RiceTape.span page length).map read) mask old.val = b}) :
    State rs := ⟨new.val, by
    intro v r fits rows
    rw [← new.property,W40TrieFastSweep.sweepFast_eq]
    apply sweep_good _ _ (old.property v r fits rows)
    intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact rows j⟩

private theorem bit_live {r n : Nat} (h : r < n) : ((1 <<< n)-1).testBit r = true := by
  simp [Nat.one_shiftLeft,h]

theorem refute {rs : List Region} (last : State rs) (width : size rs = 17329)
    (closed : (conflicts last.val 1040 &&& mask) == mask)
    (v : Nat → Bool) (rows : ∀ j, modelsClause v (read j)) (c : Region) (mem : c ∈ rs) (holds' : holds v c) : False := by
  obtain ⟨r,_,bound,fit⟩ := select_world rs mem holds' 0
  have clear := conflicts_clear (last.property v r fit rows) 1040
  have below : r < 17329 := by omega
  have eq : conflicts last.val 1040 &&& mask = mask := beq_iff_eq.mp closed
  have bit := congrArg (fun m : Nat => m.testBit r) eq
  have hit : mask.testBit r = true := bit_live below
  simp only [Nat.testBit_and,clear,Bool.false_and,hit] at bit
  cases bit

theorem result {i : Nat} (low : i < 1899) (last : State members)
    (closed : (conflicts last.val 1040 &&& mask) == mask) {h : W40Coloring.Coloring}
    (hp : W40Reflection.Holds h (W40PairData.cube (W40PairData.left (W40FullPairs.record i))))
    (hq : W40Reflection.Holds (W40Reflection.mirror h) (W40PairData.cube (W40PairData.right (W40FullPairs.record i)))) :
    W40Reflection.Target h := by
  intro pk x y z w
  apply Classical.byContradiction
  intro hn
  apply refute last W40DisjointInitial.width closed _ (tableModels pk hn (W40Rules.fixedUnits_hold x y z w)) (regionAt i)
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr low,rfl⟩
  · exact compatible (treeAt i) hp hq
end W40WaveTape

namespace W40WaveTape
open W40Joint

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b1 := advance initial 0 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b2 := advance b1 1 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b3 := advance b2 2 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b4 := advance b3 3 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b5 := advance b4 4 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b6 := advance b5 5 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b7 := advance b6 6 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b8 := advance b7 7 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b9 := advance b8 8 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b10 := advance b9 9 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b11 := advance b10 10 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b12 := advance b11 11 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b13 := advance b12 12 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b14 := advance b13 13 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b15 := advance b14 14 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b16 := advance b15 15 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b17 := advance b16 16 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b18 := advance b17 17 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b19 := advance b18 18 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b20 := advance b19 19 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b21 := advance b20 20 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b22 := advance b21 21 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b23 := advance b22 22 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b24 := advance b23 23 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b25 := advance b24 24 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b26 := advance b25 25 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b27 := advance b26 26 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b28 := advance b27 27 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b29 := advance b28 28 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b30 := advance b29 29 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b31 := advance b30 30 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b32 := advance b31 31 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b33 := advance b32 32 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b34 := advance b33 33 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b35 := advance b34 34 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b36 := advance b35 35 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b37 := advance b36 36 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b38 := advance b37 37 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b39 := advance b38 38 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b40 := advance b39 39 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b41 := advance b40 40 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b42 := advance b41 41 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b43 := advance b42 42 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b44 := advance b43 43 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b45 := advance b44 44 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b46 := advance b45 45 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b47 := advance b46 46 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b48 := advance b47 47 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b49 := advance b48 48 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b50 := advance b49 49 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b51 := advance b50 50 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b52 := advance b51 51 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b53 := advance b52 52 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b54 := advance b53 53 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b55 := advance b54 54 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b56 := advance b55 55 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b57 := advance b56 56 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b58 := advance b57 57 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b59 := advance b58 58 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b60 := advance b59 59 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b61 := advance b60 60 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b62 := advance b61 61 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b63 := advance b62 62 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b64 := advance b63 63 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b65 := advance b64 64 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b66 := advance b65 65 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b67 := advance b66 66 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b68 := advance b67 67 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b69 := advance b68 68 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b70 := advance b69 69 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b71 := advance b70 70 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b72 := advance b71 71 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b73 := advance b72 72 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b74 := advance b73 73 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b75 := advance b74 74 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b76 := advance b75 75 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b77 := advance b76 76 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b78 := advance b77 77 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b79 := advance b78 78 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b80 := advance b79 79 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b81 := advance b80 80 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b82 := advance b81 81 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b83 := advance b82 82 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b84 := advance b83 83 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b85 := advance b84 84 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b86 := advance b85 85 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b87 := advance b86 86 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b88 := advance b87 87 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b89 := advance b88 88 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b90 := advance b89 89 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b91 := advance b90 90 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b92 := advance b91 91 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b93 := advance b92 92 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b94 := advance b93 93 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b95 := advance b94 94 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b96 := advance b95 95 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b97 := advance b96 96 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b98 := advance b97 97 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b99 := advance b98 98 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b100 := advance b99 99 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b101 := advance b100 100 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b102 := advance b101 101 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b103 := advance b102 102 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b104 := advance b103 103 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b105 := advance b104 104 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b106 := advance b105 105 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b107 := advance b106 106 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b108 := advance b107 107 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b109 := advance b108 108 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b110 := advance b109 109 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b111 := advance b110 110 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b112 := advance b111 111 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b113 := advance b112 112 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b114 := advance b113 113 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b115 := advance b114 114 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b116 := advance b115 115 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b117 := advance b116 116 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b118 := advance b117 117 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b119 := advance b118 118 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b120 := advance b119 119 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b121 := advance b120 120 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b122 := advance b121 121 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b123 := advance b122 122 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b124 := advance b123 123 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b125 := advance b124 124 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b126 := advance b125 125 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b127 := advance b126 126 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b128 := advance b127 127 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b129 := advance b128 128 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b130 := advance b129 129 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b131 := advance b130 130 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b132 := advance b131 131 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b133 := advance b132 132 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b134 := advance b133 133 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b135 := advance b134 134 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b136 := advance b135 135 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b137 := advance b136 136 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b138 := advance b137 137 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b139 := advance b138 138 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b140 := advance b139 139 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b141 := advance b140 140 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b142 := advance b141 141 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b143 := advance b142 142 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b144 := advance b143 143 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b145 := advance b144 144 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b146 := advance b145 145 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b147 := advance b146 146 1 (by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce)
end W40WaveTape

namespace W40Joint
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Coloring W40Reflection W40PairData W40FullPairs
def closed := (conflicts W40WaveTape.b147.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask
def Passed := closed = true
theorem geometric {i : Nat} (low : i<1899) (verified : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h :=
  W40WaveTape.result low W40WaveTape.b147 verified hp hq
end W40Joint
namespace W40FullPairs
abbrev Passed := W40Joint.Passed
abbrev pair_target := @W40Joint.geometric
end W40FullPairs
namespace W40FullCover
open W40Coloring W40Reflection W40PairData W40FullPairs

private def tip : Plan := .leaf false
set_option maxRecDepth 16384 in
def tree : Plan := (.split (12,13,14) (.split (10,11,12) (.split (0,1,2) (.split (13,14,15) (.split (7,8,10) (.split (0,1,3) tip (.split (8,10,12) tip (.split (1,3,4) tip tip))) (.split (3,4,7) tip tip)) (.split (11,13,14) (.split (8,9,11) (.split (7,8,10) (.split (9,11,12) tip (.split (2,3,4) (.split (6,8,10) tip tip) tip)) (.split (2,3,4) tip tip)) tip) (.split (2,3,4) (.split (6,8,11) tip (.split (5,7,8) tip tip)) (.split (1,2,3) tip tip)))) (.split (5,7,8) (.split (13,14,15) (.split (1,2,3) tip tip) (.split (10,11,15) (.split (11,13,14) (.split (8,9,11) (.split (5,8,10) tip tip) tip) (.split (7,8,10) tip (.split (1,2,3) tip tip))) tip)) (.split (8,9,12) (.split (5,6,9) (.split (11,13,14) (.split (9,11,13) tip (.split (1,2,3) tip tip)) (.split (13,14,15) tip (.split (7,8,10) tip tip))) (.split (1,2,5) (.split (4,5,6) tip (.split (13,14,15) tip tip)) (.split (7,8,10) (.split (13,14,15) tip tip) tip))) tip))) (.split (0,1,2) (.split (13,14,15) (.split (2,3,4) tip tip) (.split (8,9,12) (.split (1,2,6) tip (.split (9,10,11) (.split (2,3,4) (.split (8,11,12) tip (.split (9,10,13) tip tip)) (.split (3,4,5) (.split (1,2,3) tip (.split (4,6,7) tip tip)) tip)) (.split (2,3,4) (.split (7,8,10) (.split (8,10,11) tip tip) tip) (.split (7,8,10) tip tip)))) tip)) (.split (8,9,12) (.split (9,10,11) (.split (13,14,15) (.split (1,2,3) tip tip) (.split (7,8,11) (.split (6,9,10) (.split (1,2,3) tip tip) (.split (9,10,13) tip tip)) (.split (8,11,12) (.split (6,9,11) tip (.split (1,2,3) tip tip)) tip))) (.split (11,12,13) (.split (7,8,10) (.split (1,2,3) (.split (3,4,5) tip tip) tip) tip) (.split (7,8,10) tip tip))) tip))) (.split (6,9,11) (.split (13,14,15) (.split (8,9,12) (.split (11,12,13) (.split (11,13,14) (.split (0,1,2) (.split (3,4,5) tip tip) (.split (1,2,4) (.split (10,12,13) tip tip) tip)) (.split (0,1,2) (.split (7,8,11) (.split (2,3,4) (.split (1,2,4) tip (.split (12,14,15) tip tip)) (.split (1,2,3) tip tip)) (.split (1,2,3) tip (.split (3,5,6) tip (.split (0,1,3) tip tip)))) (.split (7,8,11) (.split (1,2,3) (.split (8,10,11) (.split (8,11,13) tip tip) tip) tip) (.split (7,8,10) tip (.split (6,9,10) tip tip))))) (.split (7,8,10) (.split (8,10,11) tip (.split (8,10,12) tip (.split (1,2,3) tip tip))) (.split (9,10,11) tip tip))) tip) (.split (0,1,2) (.split (9,12,13) (.split (2,3,4) (.split (11,13,14) tip tip) (.split (1,2,3) tip tip)) tip) (.split (9,10,12) tip (.split (6,9,12) (.split (7,8,10) (.split (2,3,4) tip tip) tip) (.split (5,6,9) tip tip))))) (.split (13,14,15) (.split (0,1,2) (.split (8,9,11) (.split (9,11,12) (.split (6,10,11) tip (.split (2,3,4) (.split (9,11,14) tip tip) tip)) (.split (5,7,8) (.split (5,7,9) (.split (12,14,15) tip tip) (.split (2,3,4) tip tip)) (.split (9,10,11) tip tip))) (.split (2,3,4) tip tip)) (.split (1,2,3) (.split (11,12,13) (.split (8,9,11) (.split (2,3,6) tip (.split (5,7,8) (.split (1,3,4) tip (.split (1,2,4) tip tip)) (.split (5,6,9) (.split (11,13,14) tip tip) tip))) tip) (.split (6,10,11) tip (.split (6,9,10) tip (.split (4,7,8) tip tip)))) (.split (2,3,5) (.split (7,9,10) (.split (3,6,9) tip tip) tip) tip))) (.split (9,10,12) tip (.split (0,1,2) (.split (11,12,13) (.split (9,11,13) tip (.split (7,8,10) tip tip)) tip) (.split (2,4,6) tip (.split (8,9,11) (.split (4,7,8) (.split (6,9,10) tip tip) tip) tip)))))))
set_option maxRecDepth 16384 in
theorem emptyTree : Needed Target tree [] := ⟨⟨⟨⟨⟨⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨⟨True.intro,⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩⟩,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨True.intro,True.intro⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩,⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩⟩,⟨⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩,⟨⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨True.intro,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨True.intro,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩⟩,True.intro⟩,⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩⟩⟩,⟨True.intro,⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨True.intro,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩⟩⟩⟩⟩⟩⟩
def routes : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xc36190b8541a0b0481c09e6f27539dcae471b81bedd6e36db2d66ab51a4d067b399acb64b215cac55aa14e9f4f26d2e964aa49228f472311489441bcdc6d32180b457229086e341889c461a07800,0,0,0,0,0,0,0,0xc9649219047639168ac421b0c85c2a0b0480c01fefd7e3edf4dd6e36db2d666b2590c5623057cb75b27d3c994c25d2c9246a29128841200fe7e32188c2572a950843d1e0e86e31148a0461a0b844,0,0,0x3138941e07027fbe5f0f3793b1d6e973b99cae471b89c2d56a34da0cf6732d8ec65f2f568ae562ad50a752a6d2a9147a390e803f9f8de6e369a4b4512491468270d088,0,0,0,0,0,0,0,0,0xc9e4d239147e3d1a8cc4e250f7f3e5f0f77b3b1d4e67137d7cbd5d2e168ae562ad007f3f1f4f46f371b4d048138c2,0,0,0,0x30b854220d03813cdd4e772b91c0dd6db59aad46934196c9572b156a74fa7936974b255228f472311489441bcda6430168ae45210dc6831138ea,0x321904522101803f5f8fb7d3c18ac460add329841188aa541e8f074291411c,0xc0600fe7ebf1f6fa62b1182be4ca6104803f9f8c4552a0f4783a14936,0,0,0,0,0,0,0,0x189c49fef97c3b1d6e9733898ec65f2f568ae562ad4a87401fcfc6f371b4d2512494e,0,0,0x60f03813cde4eb73b95c8e370b55a8d36833d9ccb572b156a853a95369548a3d1c6f371b4b4451a16b,0,0,0x19348e451f8f46a33138943dfcf97c3ddecec75399c4de5f2e970b4572b156803f9f8fa7a379b8da682418e,0,0,0x1904522101803f9f8fb7d3c182be5b2653082401fcfc622a9507a3c1d1b3,0,0xc864114883f9f6fa7831588c15f2d9329841200fe7e31154a83d1e1cc,0x643208a441fcfb7d3c18ac460af96c994c209007f3f188aa541e9e4,0,0,0,0,0x64f2691c8a3f1e8d466271287bf9f2f87bbd9d8ea73389bebe5eae970b4572b156803f9f8fa7a379b8da68241fb,0,0,0xc1a0702793a9cee57238dbcd56a349a0cf6732d5cac5429d369147a38dc5a22a22,0,0,0x61b0c85c2a110582371accd4fa7924643023e,0x2c84622912882ba4d,0,0,0,0,0,0,0,0x592c846a2912882ba53,0,0,0xc9649219045a2b1080c01fafc7dbe98ac460add6c994c208c4552a25a,0x603007fbf5f8fb7d31588c15f2653082401fcfc622aa72,0,0x627127fbe5f0ec75ba5cce263b197cbd5a2b958ab52a1d007f3f1bcdc6d34a85,0,0,0xc1e070279bc9cee57238dc2d56a34da0cf6732d5cac55aa14ea54da55228f471bcdc6d2d2a0,0,0,0,0,0,0x2ea7338968ae562acde6e342c0,0x17f3ddecbe5d200fe7e3d2ca,0xc86291080c01fcfd7dbe9e0c15f2d9329841200fe7e312d3,0,0xc9e47228fc7a351989c4a1eec75399c4de5eae168ae562acfa6d342e7,0,0,0,0x186c32170a82c11badc6db65accd4fa792e96492ff,0x2c964231148944310,0,0,0,0x186c32170a834160903813cde4ea73b8dbedb6b355a8d26833996c9642b9569f4da592a9248a3d1c8a44a20de6e36b16,0xc1a070272b91c0df6eb71b2d56a349a0cf66b2d92c85429d36974aa49228f47231146f3733f,0x18340e04f3793a9cee36fb75b8d96ab51a4d067b3596c9642b9569b4ba55249147a39188a37b5f,0,0,0,0,0,0,0,0,0,0,0xc7638dd6e3659a9749380,0,0,0xc36190b8541608db6b27d3c9649388,0x192c923b1c8b455fedd6e3659ac96431588c15f2dd6c994c25d248d45209007f3f394,0xc96491d8e45a2aff6eb71b2cd64b218ac460af96eb64ca612e9246a2904803fbb1,0xc96491d8e45a2b017fbf5f8dd6e3659ac9643057cb75b2653097492351482403cd,0,0x64b2490c822d158840600ff7ebf1f6fa62b1182be5bad93298413e9,0,0,0,0,0x2c964235148944400,0xc4e24f97c3b1d6e9733898ec65a2b958ab52c06,0x62712763add2e67131d8cbd5a2b958ab52c16,0x627127fbe5f0ec75ba5cce263b197cbd5a2b958ab52c25,0,0x5d6e6712d15cac55c38,0xbfd8ec65f43f,0x307813cde4eb73b95c8e370b4da0cf6732d5cac55aa14ea54da55228f47443,0x30781bcde4eb73b95c8e370b55a8d067b3996ae562ad50a752a6d2a9147c5d,0,0x30781c09e6f275b9dcae471b85aad469b419ece65ab156a853a95369548c77,0x19347e3d1a89c4a1efe7cbe1eef6763797cba5c491,0,0,0x183c0e04f3793adcee36ab51a6d067b3996ae562ad4a9b4aca2,0xc8e451f8f466271287be5f0ec75399c4de5c2d15cac55cb7,0xbf9eef675399c4be5d2d15cac55ccb,0x643148840600fe7ebedf4f060af96c994c4d7,0x3218a44203007f3f5f6fa783057cb64cce6,0,0x30679bc9d4e57238dc0df6ab51a4d067b3996ae562ad50a74dcf4,0,0,0x32791c8a3f1e8d4661eec75399c4de5eae168ae5650a,0x32791c8a3f1e8d466271287ba9ccbd5c2d15cac55d1c,0,0,0,0,0,0x3038133996c96452e,0,0x18340e04f27539dcae471b79aad4693419ece65ab958a853d34,0x30681c09cae46f355a8d26833d9ccb54549,0,0,0x6170a8441a06f37539dbadb6b355a8d065b255cac55d57,0x6170a8441a06f37539dcae470359aad46832d92ae5656a,0,0x185c2a110679ba9cee572381badb6b349a0c95757d,0,0,0,0,0,0x6170a84375b6d664d8e,0,0x64b248b44200ff7ebf1f6fa62b117cb75b595,0x3259245a21007fbf5f8fb7d31588be5bda4,0xc36190b8541608db6b5b2,0,0x31d8e375b8d966dba,0,0,0xc36190b8536dacc9645c0,0x3259247639168ac05fefd7e375b8d966b2590c15f5c8,0,0,0x301803fdfafc7dbe98ac460dda,0,0,0x64b2490c822d158840600fd7e3edf4c5625e4,0x3259248641168ac4203007ebf1f6fa62df3,0x2c964601,0x2c964603,0x627127fbe5f0ec74e05,0x313893fdf2f8763add2e67160c,0,0x60f03813cde4eb73b95c8e370b419ece65e16,0,0x5fcf77b625,0xc1e070272b91c2d56a34da0cf67628,0x60f0381395c8e16ab51a6d067e34,0x1833cde4ea72b91c6e06fb55a8d26863f,0,0x60cf3793a9cae47037daad46964c,0x30381657,0x30681c09cae471b81bed56a659,0x18340e04e57238dc0df6ae63,0x193c9a47228fc7a351989c4a1ef97c3b1d4e26fe6c,0,0,0x5fcf77b67d,0,0x647228fc7a33138943df2f8763a9cce26fe80,0x5fcf77b68f,0x2fe7bbd9d4e671692,0x182c11cae470698,0x30d8642e15066fe9d,0x1833c9d4e771ea3,0x303816a8,0x6170a846aa,0xc1a06e5726ad,0xc1a0702793a9cee5726b1,0x60d03813c9d4e772eb9,0,0xc0de6ea73ec0,0,0,0x30b854220cf3756c4,0x1816ca,0x30d8642e1505826cb,0,0,0,0,0,0x306816d1,0x60d0279ed3,0,0,0x31d8e6d6,0x31d8e6d8,0x30d8642e1505826da,0x30d8642e1505826e0,0x192c9243208b4562101803f5f8fb7d6e6,0xc9649219045a2b1080c01fafc7def3,0x649219045a2b1080c01fefd7e6ff,0x32590c822d158840600ff7ef0a,0x31d8e714,0x3259245a2b017ff16,0x192c9243208b45621018071c,0x180f25,0x30381726,0x181f28,0x64d1f8f46a271287f29,0x64d1f8f46a271287f30,0x183737,0,0,0,0x64f2691c8a3f1e8d466271287f38,0x64f2691c8a3f1e8d466271287f43,0xc9e4d1f8f46a271287f4e,0xc9e4d1f8f46a271287f56,0,0,0,0,0,0,0,0,0x192c9243208b75e,0,0,0,0,0,0,0,0,0,0x6492190763,0x32590f66,0,0,0x32592768,0x192f6a,0,0]
def nodes0 : List Nat := [58,98,152,153,60,61,146,260,261,205]
def nodes1 : List Nat := [150,151,55,100,158,159,96,97,72,73]
def nodes2 : List Nat := [228,229,167,168,224,225,69,174,234,235]
def nodes3 : List Nat := [180,242,243,172,230,231,226,227,171,39]
def nodes4 : List Nat := [40,41,66,214,266,267,264,284,285,217]
def nodes5 : List Nat := [268,269,219,220,221,35,104,105,210,211]
def nodes6 : List Nat := [212,213,208,262,263,155,222,223,165,109]
def nodes7 : List Nat := [110,111,15,182,183,248,249,189,272,288]
def nodes8 : List Nat := [289,276,277,240,278,292,293,286,287,271]
def nodes9 : List Nat := [233,236,274,275,128,190,254,255,126,127]
def nodes10 : List Nat := [23,136,137,140,141,49,52,206,207,149]
def nodes11 : List Nat := [142,143,130,250,251,193,252,253,256,257]
def nodes12 : List Nat := [196,197,84,85,184,282,294,295,290,291]
def nodes13 : List Nat := [281,125,122,186,246,247,198,199,135,81]
def nodes14 : List Nat := [26,138,200,201,87,90,258,259,203,145]
def nodes := (((nodes0 ++ (nodes1 ++ nodes2)) ++ ((nodes3 ++ nodes4) ++ (nodes5 ++ nodes6))) ++ (((nodes7 ++ nodes8) ++ (nodes9 ++ nodes10)) ++ ((nodes11 ++ nodes12) ++ (nodes13 ++ nodes14))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def paths : PLift (dropped tree [] = nodes.map cube) := ⟨by decide +kernel⟩

def loc (a b : Nat) : Nat :=
  let lo := min a b
  let hi := max a b
  let r := (routes[lo]?).getD 0
  r%2048+(unpack 9 (r>>>11)).idxOf hi

def matched (n m : Nat) : Bool :=
  let i := loc n m
  let e := record i
  decide (i < 1899) && ((left e == n && right e == m) || (left e == m && right e == n))

def ruled (n m : Nat) : Bool := incompatible (cube n) (cube m) || matched n m

theorem matched_target {n m : Nat} (ok : matched n m = true) (passes : Passed) {h : Coloring}
    (p : Holds h (cube n)) (q : Holds (mirror h) (cube m)) : Target h := by
  obtain ⟨lo,sg⟩ := Bool.and_eq_true_iff.mp ok
  have valid : loc n m < 1899 := of_decide_eq_true lo
  rcases Bool.or_eq_true_iff.mp sg with dir | rev
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp dir
    have l : left (record (loc n m)) = n := eq_of_beq hl
    have r : right (record (loc n m)) = m := eq_of_beq hr
    exact pair_target valid passes (l.symm ▸ p) (r.symm ▸ q)
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp rev
    have l : left (record (loc n m)) = m := eq_of_beq hl
    have r : right (record (loc n m)) = n := eq_of_beq hr
    apply target_mirror h
    apply pair_target valid passes (l.symm ▸ q)
    rw [r,mirror_twice]
    exact p

def symbols : Array Nat := #[36,7135,37,7134,38,6623,39,6622,138,5503,139,5502,582,6589,583,6588,584,6077,585,6076,586,5565,587,5564,588,5053,589,5052,616,6045,617,6044,652,4989,653,4988,1128,6043,1129,6042,1130,5531,1131,5530,1132,5019,1133,5018,1164,4987,1165,4986,1166,4475,1167,4474,1196,4955,1197,4954,1674,5497,1675,5496,1676,4985,1677,4984,1678,4473,1679,4472,1708,4953,1709,4952,1710,4441,1711,4440,1742,4409,1743,4408,1746,3385,1747,3384,2220,4951,2221,4950,2222,4439,2223,4438,2226,3415,2227,3414,2254,4407,2255,4406,2258,3383,2259,3382,2288,3863,2289,3862,2290,3351,2291,3350,2768,3893,2769,3892,2770,3381,2771,3380,2800,3861,2801,3860,2802,3349,2803,3348,2804,2837,2805,2836]
def directMasks : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x800008000000000002001,0,0,0,0,0,0,0,0x200000800000000000000008002,0,0,0x800000002000000000000008008,0,0,0,0,0,0,0,0,0x80000800000000000200c,0,0,0,0x10000000000800002000000000002001,0x8000004000002006,0x8000001000002006,0,0,0,0,0,0,0,0x20000000000000080000000800c,0,0,0x200000002000000000000008009,0,0,0x8000000000200000000002200c,0,0,0x20000000000000002000000000002046,0,0x80000000000000402000000000002006,0x80000000000000102000000000002006,0,0,0,0,0x20000800000000400200c,0,0,0x40000000000000002000000000002809,0,0,0x40000000000000002000000000006003,0x40000000000000002000000000003003,0,0,0,0,0,0,0,0x800000000000000010000009003,0,0,0x880000000000000004000008006,0x880000000000000001000008006,0,0x80000000800000000800000800c,0,0,0x800000008000004000000008009,0,0,0,0,0,0x200000100008600c,0x200000100008300c,0x20000000000020002000000000002016,0,0x2000000000000200000400008200c,0,0,0,0x20200008000000000006003,0x20200008000000000003003,0,0,0,0x80000000080200008000002000002001,0x20000000080200008000008000002001,0x80000000080200008000008000002001,0,0,0,0,0,0,0,0,0,0,0x80200000000000000800000c003,0,0,0x88000000000000000200000c003,0x80000200020200000000008000008002,0x80000200080200000000008000008002,0x20000200200200000000008000008002,0,0x822000000020000000000008006,0,0,0,0,0x800800000000000000040000009003,0x20000000000000020400002800c,0x20000000000000020400008800c,0x80000000800000200200000800c,0,0x20000000000000020100000c00c,0x20000000000000020100000900c,0x4000200008008000000000000008009,0x1000200008008000000000000008009,0,0x880000008000001000000008009,0x2000002000000002200000000002200c,0,0,0x80000200002008000000000000008009,0x8000002000000000200000400002200c,0x8000002000000000200000100002200c,0x20000000000080002000000040002016,0x20000000000080002000000010002016,0,0x8000020200808000000000002009,0,0,0x4008000000000000200000400008200c,0x1008000000000000200000400008200c,0,0,0,0,0,0x20000000080200008000002000003001,0,0x40000080000000002000000000022209,0x60000000000000002000000000082209,0,0,0x91000000000200002000000000102001,0x11000000040200002000000000402001,0,0x14000000000200002002000000022001,0,0,0,0,0,0x14000000000200002000000000082003,0,0x200000200004000002000028006,0x200000200001000002000028006,0x82000000000000040200000c003,0,0x200080800000000000000800000c003,0,0,0x200000200000000002000038003,0x20000200800220000000008000008002,0,0,0x828000000020000001000008006,0,0,0x10000820020000080000000000008006,0x10000820080000080000000000008006,0x200800004000000000040000009003,0x200800001000000000040000009003,0x2000080000000800000800200000800c,0x8000080000000800000800200000800c,0,0x1820000008000001000000008009,0,0x2000002000000008200000100002200c,0x20000200002008000000004000008009,0x20000200002008000000001000008009,0x8200020200208000000000002009,0,0x2002000020200008000000000006009,0x2002000020200008000000000003009,0x8002000020200008200000000002009,0x8002000020200008800000000002009,0x2020020800000400100200c,0,0,0x2020000900000100100200c,0,0x8000000008020000800000400100200c,0x2000000008020000800000100100200c,0x8000000008020000800000100100200c,0x2000000008020000c000002000006001,0x20000000080200009000002000006001,0xc0000000000000002000000000086209,0xc0000000000000002000000000083209,0x31000000000200002000000000102003,0x31000000000200002000000000102009,0x2040000020000000002000000000022209,0x8040000020000000002000000000022209,0x11000000010200002000000000402003,0x11000000010200002000000000402009,0,0x2200000200000000002000089003,0x14000000000200002008000000026001,0x14000000000200002008000000023001,0x20008200000200000000002000088003,0,0,0,0x820000020000000000200008c006,0,0x34000000000200002000000000082009,0x94000000000200002000000000082009,0,0,0x800480800000000000000800000c003,0x800180800000000000000800000c003,0x200000200000000022000068003,0x200000200000000082000068003,0x828000000020000004200008006,0x828000000020000004800008006,0x440000820000000080000000000008026,0x440000820000000080000000000008086,0x2000020080028000000000800000c002,0x20000200800280000000008000009002,0x140000820000000080000004000008006,0x140000820000000080000001000008006,0x2004820000008000001000000008009,0x8004820000008000001000000008009,0x22000002000000008200000400002200c,0x82000002000000008200000400002200c,0x8800020200208000000000006009,0x8800020200208000000000003009,0x2020000c00000100100600c,0,0x2020080820000400100200c,0x2020080880000400100200c,0x2000000028020000800000400100200c,0x2000000088020000800000400100200c,0,0x220080020000000000200008c003,0x22000002000000000060000c8006,0,0x82008200000200000000002000088003,0x88008200000200000000002000088003,0x220000020000000000300008c006,0x2200000200000000003000089006,0x8200000204000000002000089006,0,0,0x1100082000000000000010200000c003,0x4000082000000000000010204000c003,0,0x4002020000c00000100100300c,0x1002020000c00000100100300c,0x220020020000002000200008c003,0x220020020000008000200008c003,0x2200000200000000006000098026,0x2200000200000000006000098086,0x1400082000000000000010200002c003,0x1400082000000000000010200008c003,0x8200000201000000002000089046,0x8200000201000000002000089016,0x4000082000000000000010201004c003,0x4000082000000000000010201001c003]
def evenBits : Nat := 0x5555555555555555555555555555555555
def direct (n : Nat) := (directMasks[n]?).getD 0
def reversed (n : Nat) :=
  let d := direct n
  ((d &&& evenBits) <<< 1) ||| ((d >>> 1) &&& evenBits)
def token (i : Nat) := W40PairData.label ((symbols[i]?).getD 0)
def opposite (k : W40Reflection.Label) : W40Reflection.Label := (turn k.1,!k.2)

def genuine (n : Nat) :=
  decide (reversed n < 2^symbols.size) &&
    (List.range symbols.size).all fun i =>
      (!((direct n).testBit i) || (cube n).contains (token i)) &&
      (!((reversed n).testBit i) || (cube n).contains (opposite (token i)))

def fast (n m : Nat) : Bool := (reversed n &&& direct m) != 0 || matched n m

theorem fast_sound {n m : Nat} (gn : genuine n = true) (gm : genuine m = true)
    (ok : fast n m = true) : ruled n m = true := by
  obtain ⟨bn,pn⟩ := Bool.and_eq_true_iff.mp gn
  obtain ⟨_,pm⟩ := Bool.and_eq_true_iff.mp gm
  rcases Bool.or_eq_true_iff.mp ok with yes | yes
  · apply Bool.or_eq_true_iff.mpr (Or.inl ?_)
    have nz : reversed n &&& direct m ≠ 0 := by simpa using yes
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero nz
    rw [Nat.testBit_and] at hi
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hi
    have bound := of_decide_eq_true bn
    have ib : i < symbols.size := by
      apply Nat.lt_of_not_ge
      intro le
      have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
      have q := Nat.ge_two_pow_of_testBit ha
      omega
    have a := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pn i (List.mem_range.mpr ib))).2
    have b := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pm i (List.mem_range.mpr ib))).1
    simp only [ha,Bool.not_true,Bool.false_or] at a
    simp only [hb,Bool.not_true,Bool.false_or] at b
    exact List.any_eq_true.mpr ⟨token i,List.contains_iff_mem.mp b,a⟩
  · exact Bool.or_eq_true_iff.mpr (Or.inr yes)

def rowFast (n : Nat) := nodes.all (fast n)
private theorem joinAll {p : Nat → Bool} {a b : List Nat} (x : a.all p = true) (y : b.all p = true) : (a++b).all p = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g0 : PLift (nodes0.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f0 : PLift (nodes0.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g1 : PLift (nodes1.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f1 : PLift (nodes1.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g2 : PLift (nodes2.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f2 : PLift (nodes2.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g3 : PLift (nodes3.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f3 : PLift (nodes3.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g4 : PLift (nodes4.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f4 : PLift (nodes4.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g5 : PLift (nodes5.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f5 : PLift (nodes5.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g6 : PLift (nodes6.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f6 : PLift (nodes6.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g7 : PLift (nodes7.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f7 : PLift (nodes7.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g8 : PLift (nodes8.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f8 : PLift (nodes8.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g9 : PLift (nodes9.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f9 : PLift (nodes9.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g10 : PLift (nodes10.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f10 : PLift (nodes10.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g11 : PLift (nodes11.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f11 : PLift (nodes11.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g12 : PLift (nodes12.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f12 : PLift (nodes12.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g13 : PLift (nodes13.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f13 : PLift (nodes13.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g14 : PLift (nodes14.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f14 : PLift (nodes14.all rowFast = true) := ⟨by decide +kernel⟩
theorem gAll : nodes.all genuine = true := (joinAll (joinAll (joinAll g0.down (joinAll g1.down g2.down)) (joinAll (joinAll g3.down g4.down) (joinAll g5.down g6.down))) (joinAll (joinAll (joinAll g7.down g8.down) (joinAll g9.down g10.down)) (joinAll (joinAll g11.down g12.down) (joinAll g13.down g14.down))))
theorem fAll : nodes.all rowFast = true := (joinAll (joinAll (joinAll f0.down (joinAll f1.down f2.down)) (joinAll (joinAll f3.down f4.down) (joinAll f5.down f6.down))) (joinAll (joinAll (joinAll f7.down f8.down) (joinAll f9.down f10.down)) (joinAll (joinAll f11.down f12.down) (joinAll f13.down f14.down))))
theorem all_ruled : (nodes.all fun n => nodes.all (ruled n)) = true := by
  apply List.all_eq_true.mpr
  intro n hn
  apply List.all_eq_true.mpr
  intro m hm
  exact fast_sound (List.all_eq_true.mp gAll n hn) (List.all_eq_true.mp gAll m hm)
    (List.all_eq_true.mp (List.all_eq_true.mp fAll n hn) m hm)
theorem cover (passes : Passed) (h : Coloring) : Target h := by
  have emptyHolds (g : Coloring) : Holds g [] := by intro e he; cases he
  rcases classify h Target tree [] emptyTree (emptyHolds h) with yes | ⟨p,hp,sp⟩
  · exact yes
  rcases classify (mirror h) Target tree [] emptyTree (emptyHolds _) with yes | ⟨q,hq,sq⟩
  · exact target_mirror h yes
  rw [paths.down] at hp hq
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hq
  have r := List.all_eq_true.mp (List.all_eq_true.mp all_ruled n hn) m hm
  rcases Bool.or_eq_true_iff.mp r with bad | good
  · exact False.elim (exclude sp sq bad)
  · exact matched_target good passes sp sq

end W40FullCover
theorem W40FullCover.exactTarget (passes : W40FullPairs.Passed) : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := W40FullCover.cover passes
namespace W40Joint
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def checked : PLift (closed = true) := ⟨by decide +kernel⟩
end W40Joint
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40FullCover.exactTarget W40Joint.checked.down
