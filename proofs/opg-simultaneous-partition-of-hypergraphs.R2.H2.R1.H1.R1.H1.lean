import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1

open Finset

namespace PlaneCertificate

-- A partition is stored as nine base-four digits.
def row (n : Nat) (x : Fin 9) : Fin 3 :=
  ⟨((n >>> (2 * x.val)) % 4) % 3, Nat.mod_lt _ (by decide)⟩

def lines (a b c d : Nat) (i : Fin 4) : Fin 9 → Fin 3 :=
  row (if i = 0 then a else if i = 1 then b else if i = 2 then c else d)

def points : List (Fin 9) := [0,1,2,3,4,5,6,7,8]

def hit (n : Nat) (x y : Fin 9) : Bool := row n x == row n y

def valid (a b c d : Nat) : Bool :=
  points.all fun x => points.all fun y =>
    decide (x.val ≥ y.val) ||
    ((hit a x y).toNat + (hit b x y).toNat +
      (hit c x y).toNat + (hit d x y).toNat == 1)

lemma one : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat = 1 →
    ∃ i : Fin 4, (if i = 0 then a else if i = 1 then b else if i = 2 then c else d) = true ∧
      ∀ j : Fin 4, (if j = 0 then a else if j = 1 then b else if j = 2 then c else d) = true → j = i := by
  decide

lemma plane {a b c d : Nat} (h : valid a b c d = true) :
    ∀ x y : Fin 9, x ≠ y → ∃! i, lines a b c d i x = lines a b c d i y := by
  have mem : ∀ x : Fin 9, x ∈ points := by decide
  have aux (x y : Fin 9) (lt : x.val < y.val) :
      ∃! i, lines a b c d i x = lines a b c d i y := by
    have k := List.all_eq_true.mp (List.all_eq_true.mp h x (mem x)) y (mem y)
    simp only [ge_iff_le, decide_eq_true_eq, Bool.or_eq_true, Nat.not_le.mpr lt,
      false_or, beq_iff_eq] at k
    have eqv (i : Fin 4) : lines a b c d i x = lines a b c d i y ↔
        (if i = 0 then hit a x y else if i = 1 then hit b x y else if i = 2 then hit c x y else hit d x y) = true := by
      unfold lines hit
      split_ifs <;> simp
    obtain ⟨i, hi, hu⟩ := one _ _ _ _ k
    exact ⟨i, (eqv i).mpr hi, fun j hj => hu j ((eqv j).mp hj)⟩
  intro x y hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact aux x y hlt
  · obtain ⟨i, hi, hu⟩ := aux y x hgt
    exact ⟨i, hi.symm, fun j hj => hu j hj.symm⟩

abbrev split2 (a b c d : Bool) : Prop :=
  a.toNat + b.toNat + c.toNat + d.toNat = 2

lemma count : ∀ (f : Fin 4 → Bool) (t : Bool),
    (∀ b : Bool, ¬ 3 ≤ (univ.filter (fun i => f i = b)).card) →
    split2 (f 0 == t) (f 1 == t) (f 2 == t) (f 3 == t) := by
  intro f t
  have aux : ∀ a b c d t : Bool,
      let w := fun i : Fin 4 => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
      (∀ b : Bool, ¬ 3 ≤ (univ.filter (fun i => w i = b)).card) →
      split2 (a == t) (b == t) (c == t) (d == t) := by decide
  have e : (fun i : Fin 4 => if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else f 3) = f := by
    funext i
    fin_cases i <;> rfl
  have r := aux (f 0) (f 1) (f 2) (f 3) t
  dsimp only at r
  intro h
  exact r (Eq.mpr (congrArg (fun w : Fin 4 → Bool =>
    ∀ b : Bool, ¬ 3 ≤ (univ.filter (fun i => w i = b)).card) e) h)

def Law (f : Nat → Bool) : Prop :=
  ∀ a b c d : Nat, valid a b c d = true → split2 (f a) (f b) (f c) (f d)

lemma branch (x : Bool) (l : x = false → False) (r : x = true → False) : False := by
  cases x
  · exact l rfl
  · exact r rfl
lemma p012f {a b c d : Bool} (h : split2 a b c d)
    (x : a = false) (y : b = false) : c = true := by
  revert h x y
  revert a b c d
  decide

lemma p012t {a b c d : Bool} (h : split2 a b c d)
    (x : a = true) (y : b = true) : c = false := by
  revert h x y
  revert a b c d
  decide

lemma p013f {a b c d : Bool} (h : split2 a b c d)
    (x : a = false) (y : b = false) : d = true := by
  revert h x y
  revert a b c d
  decide

lemma p013t {a b c d : Bool} (h : split2 a b c d)
    (x : a = true) (y : b = true) : d = false := by
  revert h x y
  revert a b c d
  decide

lemma p021f {a b c d : Bool} (h : split2 a b c d)
    (x : a = false) (y : c = false) : b = true := by
  revert h x y
  revert a b c d
  decide

lemma p021t {a b c d : Bool} (h : split2 a b c d)
    (x : a = true) (y : c = true) : b = false := by
  revert h x y
  revert a b c d
  decide

lemma p023f {a b c d : Bool} (h : split2 a b c d)
    (x : a = false) (y : c = false) : d = true := by
  revert h x y
  revert a b c d
  decide

lemma p023t {a b c d : Bool} (h : split2 a b c d)
    (x : a = true) (y : c = true) : d = false := by
  revert h x y
  revert a b c d
  decide

lemma p031f {a b c d : Bool} (h : split2 a b c d)
    (x : a = false) (y : d = false) : b = true := by
  revert h x y
  revert a b c d
  decide

lemma p031t {a b c d : Bool} (h : split2 a b c d)
    (x : a = true) (y : d = true) : b = false := by
  revert h x y
  revert a b c d
  decide

lemma p032f {a b c d : Bool} (h : split2 a b c d)
    (x : a = false) (y : d = false) : c = true := by
  revert h x y
  revert a b c d
  decide

lemma p032t {a b c d : Bool} (h : split2 a b c d)
    (x : a = true) (y : d = true) : c = false := by
  revert h x y
  revert a b c d
  decide

lemma p120f {a b c d : Bool} (h : split2 a b c d)
    (x : b = false) (y : c = false) : a = true := by
  revert h x y
  revert a b c d
  decide

lemma p120t {a b c d : Bool} (h : split2 a b c d)
    (x : b = true) (y : c = true) : a = false := by
  revert h x y
  revert a b c d
  decide

lemma p123f {a b c d : Bool} (h : split2 a b c d)
    (x : b = false) (y : c = false) : d = true := by
  revert h x y
  revert a b c d
  decide

lemma p123t {a b c d : Bool} (h : split2 a b c d)
    (x : b = true) (y : c = true) : d = false := by
  revert h x y
  revert a b c d
  decide

lemma p130f {a b c d : Bool} (h : split2 a b c d)
    (x : b = false) (y : d = false) : a = true := by
  revert h x y
  revert a b c d
  decide

lemma p130t {a b c d : Bool} (h : split2 a b c d)
    (x : b = true) (y : d = true) : a = false := by
  revert h x y
  revert a b c d
  decide

lemma p132f {a b c d : Bool} (h : split2 a b c d)
    (x : b = false) (y : d = false) : c = true := by
  revert h x y
  revert a b c d
  decide

lemma p132t {a b c d : Bool} (h : split2 a b c d)
    (x : b = true) (y : d = true) : c = false := by
  revert h x y
  revert a b c d
  decide

lemma p230f {a b c d : Bool} (h : split2 a b c d)
    (x : c = false) (y : d = false) : a = true := by
  revert h x y
  revert a b c d
  decide

lemma p230t {a b c d : Bool} (h : split2 a b c d)
    (x : c = true) (y : d = true) : a = false := by
  revert h x y
  revert a b c d
  decide

lemma p231f {a b c d : Bool} (h : split2 a b c d)
    (x : c = false) (y : d = false) : b = true := by
  revert h x y
  revert a b c d
  decide

lemma p231t {a b c d : Bool} (h : split2 a b c d)
    (x : c = true) (y : d = true) : b = false := by
  revert h x y
  revert a b c d
  decide

lemma e0 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 100644) (f 25188) (f 136356) :=
  w 173376 100644 25188 136356 (by decide +kernel)

lemma e1 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 169476) (f 68244) (f 25188) :=
  w 156816 169476 68244 25188 (by decide +kernel)

lemma e2 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 165444) (f 76308) (f 21156) :=
  w 156816 165444 76308 21156 (by decide +kernel)

lemma e3 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 100644) (f 140388) (f 21156) :=
  w 92736 100644 140388 21156 (by decide +kernel)

lemma e4 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 76068) (f 37476) (f 148644) :=
  w 173376 76068 37476 148644 (by decide +kernel)

lemma e5 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 168996) (f 25188) (f 68004) :=
  w 105024 168996 25188 68004 (by decide +kernel)

lemma e6 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 170244) (f 148116) (f 140388) :=
  w 42384 170244 148116 140388 (by decide +kernel)

lemma e7 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 169476) (f 149652) (f 139620) :=
  w 42384 169476 149652 139620 (by decide +kernel)

lemma e8 (f : Nat → Bool) (w : Law f) : split2 (f 156048) (f 170244) (f 68244) (f 26724) :=
  w 156048 170244 68244 26724 (by decide +kernel)

lemma e9 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 99876) (f 139620) (f 22692) :=
  w 92736 99876 139620 22692 (by decide +kernel)

lemma e10 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 99876) (f 26724) (f 135588) :=
  w 173376 99876 26724 135588 (by decide +kernel)

lemma e11 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 166212) (f 156180) (f 136356) :=
  w 42384 166212 156180 136356 (by decide +kernel)

lemma e12 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 141636) (f 168468) (f 148644) :=
  w 42384 141636 168468 148644 (by decide +kernel)

lemma e13 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 149892) (f 139860) (f 168996) :=
  w 42384 149892 139860 168996 (by decide +kernel)

lemma e14 (f : Nat → Bool) (w : Law f) : split2 (f 169104) (f 39492) (f 156180) (f 67236) :=
  w 169104 39492 156180 67236 (by decide +kernel)

lemma e15 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 39492) (f 149652) (f 76068) :=
  w 172368 39492 149652 76068 (by decide +kernel)

lemma e16 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 149892) (f 76308) (f 39012) :=
  w 172368 149892 76308 39012 (by decide +kernel)

lemma e17 (f : Nat → Bool) (w : Law f) : split2 (f 168336) (f 157956) (f 68244) (f 39012) :=
  w 168336 157956 68244 39012 (by decide +kernel)

lemma e18 (f : Nat → Bool) (w : Law f) : split2 (f 168336) (f 141636) (f 100884) (f 22692) :=
  w 168336 141636 100884 22692 (by decide +kernel)

lemma e19 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 27204) (f 168468) (f 67236) :=
  w 156816 27204 168468 67236 (by decide +kernel)

lemma e20 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 155940) (f 39012) (f 67236) :=
  w 92736 155940 39012 67236 (by decide +kernel)

lemma e21 (f : Nat → Bool) (w : Law f) : split2 (f 156048) (f 27204) (f 170004) (f 68004) :=
  w 156048 27204 170004 68004 (by decide +kernel)

lemma e22 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 75300) (f 39012) (f 147876) :=
  w 173376 75300 39012 147876 (by decide +kernel)

lemma e23 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 140868) (f 170004) (f 147876) :=
  w 42384 140868 170004 147876 (by decide +kernel)

lemma e24 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 76068) (f 164964) (f 21156) :=
  w 105024 76068 164964 21156 (by decide +kernel)

lemma e25 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 157956) (f 135828) (f 164964) :=
  w 42384 157956 135828 164964 (by decide +kernel)

lemma e26 (f : Nat → Bool) (w : Law f) : split2 (f 168336) (f 23172) (f 141396) (f 100644) :=
  w 168336 23172 141396 100644 (by decide +kernel)

lemma e27 (f : Nat → Bool) (w : Law f) : split2 (f 169104) (f 23172) (f 139860) (f 99876) :=
  w 169104 23172 139860 99876 (by decide +kernel)

lemma e28 (f : Nat → Bool) (w : Law f) : split2 (f 168336) (f 39492) (f 157716) (f 68004) :=
  w 168336 39492 157716 68004 (by decide +kernel)

lemma e29 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 168228) (f 26724) (f 67236) :=
  w 105024 168228 26724 67236 (by decide +kernel)

lemma e30 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 165444) (f 157716) (f 135588) :=
  w 42384 165444 157716 135588 (by decide +kernel)

lemma e31 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 23172) (f 164436) (f 75300) :=
  w 156816 23172 164436 75300 (by decide +kernel)

lemma e32 (f : Nat → Bool) (w : Law f) : split2 (f 156048) (f 166212) (f 76308) (f 22692) :=
  w 156048 166212 76308 22692 (by decide +kernel)

lemma e33 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 149124) (f 141396) (f 168228) :=
  w 42384 149124 141396 168228 (by decide +kernel)

lemma e34 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 166212) (f 155796) (f 136740) :=
  w 42576 166212 155796 136740 (by decide +kernel)

lemma e35 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 165252) (f 157716) (f 135780) :=
  w 42576 165252 157716 135780 (by decide +kernel)

lemma e36 (f : Nat → Bool) (w : Law f) : split2 (f 165456) (f 43332) (f 155796) (f 75300) :=
  w 165456 43332 155796 75300 (by decide +kernel)

lemma e37 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 107556) (f 135780) (f 18852) :=
  w 92736 107556 135780 18852 (by decide +kernel)

lemma e38 (f : Nat → Bool) (w : Law f) : split2 (f 165456) (f 27204) (f 139668) (f 107556) :=
  w 165456 27204 139668 107556 (by decide +kernel)

lemma e39 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 170052) (f 148116) (f 140580) :=
  w 42576 170052 148116 140580 (by decide +kernel)

lemma e40 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 149124) (f 141588) (f 168036) :=
  w 42576 149124 141588 168036 (by decide +kernel)

lemma e41 (f : Nat → Bool) (w : Law f) : split2 (f 26256) (f 153732) (f 164436) (f 140580) :=
  w 26256 153732 164436 140580 (by decide +kernel)

lemma e42 (f : Nat → Bool) (w : Law f) : split2 (f 168528) (f 23172) (f 141588) (f 100452) :=
  w 168528 23172 141588 100452 (by decide +kernel)

lemma e43 (f : Nat → Bool) (w : Law f) : split2 (f 168528) (f 153732) (f 76308) (f 35172) :=
  w 168528 153732 76308 35172 (by decide +kernel)

lemma e44 (f : Nat → Bool) (w : Law f) : split2 (f 169104) (f 157188) (f 68244) (f 37476) :=
  w 169104 157188 68244 37476 (by decide +kernel)

lemma e45 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 156708) (f 37476) (f 68004) :=
  w 92736 156708 37476 68004 (by decide +kernel)

lemma e46 (f : Nat → Bool) (w : Law f) : split2 (f 169104) (f 140868) (f 100884) (f 21156) :=
  w 169104 140868 100884 21156 (by decide +kernel)

lemma e47 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 157188) (f 137364) (f 164196) :=
  w 42384 157188 137364 164196 (by decide +kernel)

lemma e48 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 27204) (f 137364) (f 100644) :=
  w 172368 27204 137364 100644 (by decide +kernel)

lemma e49 (f : Nat → Bool) (w : Law f) : split2 (f 173136) (f 27204) (f 135828) (f 99876) :=
  w 173136 27204 135828 99876 (by decide +kernel)

lemma e50 (f : Nat → Bool) (w : Law f) : split2 (f 173136) (f 39492) (f 148116) (f 75300) :=
  w 173136 39492 148116 75300 (by decide +kernel)

lemma e51 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 137604) (f 100884) (f 26724) :=
  w 172368 137604 100884 26724 (by decide +kernel)

lemma e52 (f : Nat → Bool) (w : Law f) : split2 (f 156240) (f 170052) (f 68244) (f 26916) :=
  w 156240 170052 68244 26916 (by decide +kernel)

lemma e53 (f : Nat → Bool) (w : Law f) : split2 (f 43344) (f 168516) (f 149652) (f 140580) :=
  w 43344 168516 149652 140580 (by decide +kernel)

lemma e54 (f : Nat → Bool) (w : Law f) : split2 (f 166224) (f 140868) (f 106644) (f 26916) :=
  w 166224 140868 106644 26916 (by decide +kernel)

lemma e55 (f : Nat → Bool) (w : Law f) : split2 (f 43344) (f 165444) (f 155796) (f 137508) :=
  w 43344 165444 155796 137508 (by decide +kernel)

lemma e56 (f : Nat → Bool) (w : Law f) : split2 (f 166224) (f 42564) (f 155796) (f 76068) :=
  w 166224 42564 155796 76068 (by decide +kernel)

lemma e57 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 137796) (f 164244) (f 156708) :=
  w 42576 137796 164244 156708 (by decide +kernel)

lemma e58 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 136740) (f 100452) (f 24996) :=
  w 173376 136740 100452 24996 (by decide +kernel)

lemma e59 (f : Nat → Bool) (w : Law f) : split2 (f 157200) (f 23172) (f 164244) (f 74916) :=
  w 157200 23172 164244 74916 (by decide +kernel)

lemma e60 (f : Nat → Bool) (w : Law f) : split2 (f 157200) (f 169092) (f 68244) (f 24996) :=
  w 157200 169092 68244 24996 (by decide +kernel)

lemma e61 (f : Nat → Bool) (w : Law f) : split2 (f 156048) (f 23172) (f 165972) (f 76068) :=
  w 156048 23172 165972 76068 (by decide +kernel)

lemma e62 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 75300) (f 164196) (f 22692) :=
  w 105024 75300 164196 22692 (by decide +kernel)

lemma e63 (f : Nat → Bool) (w : Law f) : split2 (f 23184) (f 156036) (f 165972) (f 136740) :=
  w 23184 156036 165972 136740 (by decide +kernel)

lemma e64 (f : Nat → Bool) (w : Law f) : split2 (f 84624) (f 156036) (f 43092) (f 75300) :=
  w 84624 156036 43092 75300 (by decide +kernel)

lemma e65 (f : Nat → Bool) (w : Law f) : split2 (f 84624) (f 107652) (f 139860) (f 26916) :=
  w 84624 107652 139860 26916 (by decide +kernel)

lemma e66 (f : Nat → Bool) (w : Law f) : split2 (f 108864) (f 140580) (f 37476) (f 84132) :=
  w 108864 140580 37476 84132 (by decide +kernel)

lemma e67 (f : Nat → Bool) (w : Law f) : split2 (f 108864) (f 168228) (f 19044) (f 74916) :=
  w 108864 168228 19044 74916 (by decide +kernel)

lemma e68 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 137604) (f 164436) (f 156708) :=
  w 42384 137604 164436 156708 (by decide +kernel)

lemma e69 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 150084) (f 139668) (f 168996) :=
  w 42576 150084 139668 168996 (by decide +kernel)

lemma e70 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 169092) (f 150036) (f 139620) :=
  w 42576 169092 150036 139620 (by decide +kernel)

lemma e71 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 150084) (f 75924) (f 39204) :=
  w 172368 150084 75924 39204 (by decide +kernel)

lemma e72 (f : Nat → Bool) (w : Law f) : split2 (f 168336) (f 43332) (f 150036) (f 71844) :=
  w 168336 43332 150036 71844 (by decide +kernel)

lemma e73 (f : Nat → Bool) (w : Law f) : split2 (f 168528) (f 157764) (f 68244) (f 39204) :=
  w 168528 157764 68244 39204 (by decide +kernel)

lemma e74 (f : Nat → Bool) (w : Law f) : split2 (f 154176) (f 26148) (f 164196) (f 71844) :=
  w 154176 26148 164196 71844 (by decide +kernel)

lemma e75 (f : Nat → Bool) (w : Law f) : split2 (f 168528) (f 141636) (f 100500) (f 23076) :=
  w 168528 141636 100500 23076 (by decide +kernel)

lemma e76 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 26148) (f 137316) (f 98724) :=
  w 173376 26148 137316 98724 (by decide +kernel)

lemma e77 (f : Nat → Bool) (w : Law f) : split2 (f 170304) (f 23076) (f 140388) (f 98724) :=
  w 170304 23076 140388 98724 (by decide +kernel)

lemma e78 (f : Nat → Bool) (w : Law f) : split2 (f 27216) (f 165444) (f 139668) (f 153636) :=
  w 27216 165444 139668 153636 (by decide +kernel)

lemma e79 (f : Nat → Bool) (w : Law f) : split2 (f 27216) (f 168516) (f 133524) (f 156708) :=
  w 27216 168516 133524 156708 (by decide +kernel)

lemma e80 (f : Nat → Bool) (w : Law f) : split2 (f 168528) (f 27204) (f 133524) (f 104484) :=
  w 168528 27204 133524 104484 (by decide +kernel)

lemma e81 (f : Nat → Bool) (w : Law f) : split2 (f 156240) (f 43332) (f 137364) (f 84516) :=
  w 156240 43332 137364 84516 (by decide +kernel)

lemma e82 (f : Nat → Bool) (w : Law f) : split2 (f 23184) (f 169476) (f 139668) (f 149604) :=
  w 23184 169476 139668 149604 (by decide +kernel)

lemma e83 (f : Nat → Bool) (w : Law f) : split2 (f 169488) (f 23172) (f 139668) (f 99492) :=
  w 169488 23172 139668 99492 (by decide +kernel)

lemma e84 (f : Nat → Bool) (w : Law f) : split2 (f 104976) (f 75396) (f 164244) (f 22692) :=
  w 104976 75396 164244 22692 (by decide +kernel)

lemma e85 (f : Nat → Bool) (w : Law f) : split2 (f 23184) (f 170052) (f 140820) (f 147876) :=
  w 23184 170052 140820 147876 (by decide +kernel)

lemma e86 (f : Nat → Bool) (w : Law f) : split2 (f 169488) (f 75396) (f 35220) (f 151716) :=
  w 169488 75396 35220 151716 (by decide +kernel)

lemma e87 (f : Nat → Bool) (w : Law f) : split2 (f 27024) (f 166212) (f 140820) (f 151716) :=
  w 27024 166212 140820 151716 (by decide +kernel)

lemma e88 (f : Nat → Bool) (w : Law f) : split2 (f 173136) (f 149124) (f 76308) (f 37476) :=
  w 173136 149124 76308 37476 (by decide +kernel)

lemma e89 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 140676) (f 170004) (f 148068) :=
  w 42576 140676 170004 148068 (by decide +kernel)

lemma e90 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 107556) (f 148068) (f 6564) :=
  w 105024 107556 148068 6564 (by decide +kernel)

lemma e91 (f : Nat → Bool) (w : Law f) : split2 (f 173136) (f 136836) (f 100884) (f 25188) :=
  w 173136 136836 100884 25188 (by decide +kernel)

lemma e92 (f : Nat → Bool) (w : Law f) : split2 (f 42384) (f 136836) (f 165972) (f 155940) :=
  w 42384 136836 165972 155940 (by decide +kernel)

lemma e93 (f : Nat → Bool) (w : Law f) : split2 (f 156048) (f 150084) (f 108564) (f 6564) :=
  w 156048 150084 108564 6564 (by decide +kernel)

lemma e94 (f : Nat → Bool) (w : Law f) : split2 (f 156240) (f 149892) (f 108564) (f 6756) :=
  w 156240 149892 108564 6756 (by decide +kernel)

lemma e95 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 157764) (f 135828) (f 165156) :=
  w 42576 157764 135828 165156 (by decide +kernel)

lemma e96 (f : Nat → Bool) (w : Law f) : split2 (f 26256) (f 157764) (f 168468) (f 132516) :=
  w 26256 157764 168468 132516 (by decide +kernel)

lemma e97 (f : Nat → Bool) (w : Law f) : split2 (f 157248) (f 165156) (f 75876) (f 21156) :=
  w 157248 165156 75876 21156 (by decide +kernel)

lemma e98 (f : Nat → Bool) (w : Law f) : split2 (f 157248) (f 92196) (f 37476) (f 132516) :=
  w 157248 92196 37476 132516 (by decide +kernel)

lemma e99 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 150084) (f 107028) (f 5796) :=
  w 156816 150084 107028 5796 (by decide +kernel)

lemma e100 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 154116) (f 139668) (f 164964) :=
  w 38544 154116 139668 164964 (by decide +kernel)

lemma e101 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 100932) (f 156180) (f 5796) :=
  w 107664 100932 156180 5796 (by decide +kernel)

lemma e102 (f : Nat → Bool) (w : Law f) : split2 (f 169104) (f 154116) (f 74388) (f 34404) :=
  w 169104 154116 74388 34404 (by decide +kernel)

lemma e103 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 92676) (f 135828) (f 34404) :=
  w 107664 92676 135828 34404 (by decide +kernel)

lemma e104 (f : Nat → Bool) (w : Law f) : split2 (f 152208) (f 170052) (f 76308) (f 18852) :=
  w 152208 170052 76308 18852 (by decide +kernel)

lemma e105 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 39300) (f 150036) (f 75876) :=
  w 172368 39300 150036 75876 (by decide +kernel)

lemma e106 (f : Nat → Bool) (w : Law f) : split2 (f 152208) (f 39300) (f 141396) (f 84516) :=
  w 152208 39300 141396 84516 (by decide +kernel)

lemma e107 (f : Nat → Bool) (w : Law f) : split2 (f 169488) (f 39300) (f 155796) (f 67236) :=
  w 169488 39300 155796 67236 (by decide +kernel)

lemma e108 (f : Nat → Bool) (w : Law f) : split2 (f 140880) (f 39492) (f 164244) (f 107556) :=
  w 140880 39492 164244 107556 (by decide +kernel)

lemma e109 (f : Nat → Bool) (w : Law f) : split2 (f 140688) (f 39300) (f 164436) (f 107556) :=
  w 140688 39300 164436 107556 (by decide +kernel)

lemma e110 (f : Nat → Bool) (w : Law f) : split2 (f 107088) (f 170052) (f 19092) (f 76068) :=
  w 107088 170052 19092 76068 (by decide +kernel)

lemma e111 (f : Nat → Bool) (w : Law f) : split2 (f 169488) (f 107652) (f 19092) (f 135588) :=
  w 169488 107652 19092 135588 (by decide +kernel)

lemma e112 (f : Nat → Bool) (w : Law f) : split2 (f 156240) (f 153732) (f 100884) (f 10596) :=
  w 156240 153732 100884 10596 (by decide +kernel)

lemma e113 (f : Nat → Bool) (w : Law f) : split2 (f 100944) (f 107652) (f 156180) (f 10596) :=
  w 100944 107652 156180 10596 (by decide +kernel)

lemma e114 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 141636) (f 168084) (f 149028) :=
  w 42576 141636 168084 149028 (by decide +kernel)

lemma e115 (f : Nat → Bool) (w : Law f) : split2 (f 140880) (f 43332) (f 168084) (f 99876) :=
  w 140880 43332 168084 99876 (by decide +kernel)

lemma e116 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 136836) (f 166164) (f 155748) :=
  w 42576 136836 166164 155748 (by decide +kernel)

lemma e117 (f : Nat → Bool) (w : Law f) : split2 (f 170304) (f 140580) (f 98916) (f 22692) :=
  w 170304 140580 98916 22692 (by decide +kernel)

lemma e118 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 140868) (f 166164) (f 151716) :=
  w 38544 140868 166164 151716 (by decide +kernel)

lemma e119 (f : Nat → Bool) (w : Law f) : split2 (f 170304) (f 76068) (f 34404) (f 151716) :=
  w 170304 76068 34404 151716 (by decide +kernel)

lemma e120 (f : Nat → Bool) (w : Law f) : split2 (f 72336) (f 169476) (f 41364) (f 100452) :=
  w 72336 169476 41364 100452 (by decide +kernel)

lemma e121 (f : Nat → Bool) (w : Law f) : split2 (f 169536) (f 140580) (f 100452) (f 21156) :=
  w 169536 140580 100452 21156 (by decide +kernel)

lemma e122 (f : Nat → Bool) (w : Law f) : split2 (f 72336) (f 169092) (f 41556) (f 100644) :=
  w 72336 169092 41556 100644 (by decide +kernel)

lemma e123 (f : Nat → Bool) (w : Law f) : split2 (f 169536) (f 156708) (f 68196) (f 37284) :=
  w 169536 156708 68196 37284 (by decide +kernel)

lemma e124 (f : Nat → Bool) (w : Law f) : split2 (f 169536) (f 72228) (f 41316) (f 148644) :=
  w 169536 72228 41316 148644 (by decide +kernel)

lemma e125 (f : Nat → Bool) (w : Law f) : split2 (f 149136) (f 173124) (f 76308) (f 24996) :=
  w 149136 173124 76308 24996 (by decide +kernel)

lemma e126 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 149028) (f 75876) (f 37284) :=
  w 173376 149028 75876 37284 (by decide +kernel)

lemma e127 (f : Nat → Bool) (w : Law f) : split2 (f 92304) (f 149124) (f 41556) (f 72228) :=
  w 92304 149124 41556 72228 (by decide +kernel)

lemma e128 (f : Nat → Bool) (w : Law f) : split2 (f 140880) (f 169092) (f 100884) (f 41316) :=
  w 140880 169092 100884 41316 (by decide +kernel)

lemma e129 (f : Nat → Bool) (w : Law f) : split2 (f 149136) (f 173316) (f 75924) (f 25188) :=
  w 149136 173316 75924 25188 (by decide +kernel)

lemma e130 (f : Nat → Bool) (w : Law f) : split2 (f 140880) (f 100932) (f 41364) (f 168996) :=
  w 140880 100932 41364 168996 (by decide +kernel)

lemma e131 (f : Nat → Bool) (w : Law f) : split2 (f 100752) (f 173316) (f 25236) (f 75876) :=
  w 100752 173316 25236 75876 (by decide +kernel)

lemma e132 (f : Nat → Bool) (w : Law f) : split2 (f 173136) (f 100932) (f 25236) (f 136740) :=
  w 173136 100932 25236 136740 (by decide +kernel)

lemma e133 (f : Nat → Bool) (w : Law f) : split2 (f 72336) (f 108804) (f 165012) (f 37476) :=
  w 72336 108804 165012 37476 (by decide +kernel)

lemma e134 (f : Nat → Bool) (w : Law f) : split2 (f 165264) (f 108804) (f 25236) (f 140388) :=
  w 165264 108804 25236 140388 (by decide +kernel)

lemma e135 (f : Nat → Bool) (w : Law f) : split2 (f 140688) (f 108804) (f 37524) (f 164964) :=
  w 140688 108804 37524 164964 (by decide +kernel)

lemma e136 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 92676) (f 37524) (f 132708) :=
  w 156816 92676 37524 132708 (by decide +kernel)

lemma e137 (f : Nat → Bool) (w : Law f) : split2 (f 149136) (f 92676) (f 41364) (f 140388) :=
  w 149136 92676 41364 140388 (by decide +kernel)

lemma e138 (f : Nat → Bool) (w : Law f) : split2 (f 140688) (f 169476) (f 100500) (f 41316) :=
  w 140688 169476 100500 41316 (by decide +kernel)

lemma e139 (f : Nat → Bool) (w : Law f) : split2 (f 165264) (f 157188) (f 75924) (f 41316) :=
  w 165264 157188 75924 41316 (by decide +kernel)

lemma e140 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 136740) (f 41316) (f 84132) :=
  w 105024 136740 41316 84132 (by decide +kernel)

lemma e141 (f : Nat → Bool) (w : Law f) : split2 (f 100944) (f 173124) (f 25236) (f 76068) :=
  w 100944 173124 25236 76068 (by decide +kernel)

lemma e142 (f : Nat → Bool) (w : Law f) : split2 (f 136848) (f 173124) (f 100884) (f 37284) :=
  w 136848 173124 100884 37284 (by decide +kernel)

lemma e143 (f : Nat → Bool) (w : Law f) : split2 (f 100944) (f 92292) (f 140820) (f 41316) :=
  w 100944 92292 140820 41316 (by decide +kernel)

lemma e144 (f : Nat → Bool) (w : Law f) : split2 (f 100944) (f 76164) (f 173076) (f 25188) :=
  w 100944 76164 173076 25188 (by decide +kernel)

lemma e145 (f : Nat → Bool) (w : Law f) : split2 (f 72336) (f 108612) (f 165396) (f 37284) :=
  w 72336 108612 165396 37284 (by decide +kernel)

lemma e146 (f : Nat → Bool) (w : Law f) : split2 (f 173328) (f 76164) (f 37524) (f 148644) :=
  w 173328 76164 37524 148644 (by decide +kernel)

lemma e147 (f : Nat → Bool) (w : Law f) : split2 (f 104976) (f 76164) (f 165012) (f 21156) :=
  w 104976 76164 165012 21156 (by decide +kernel)

lemma e148 (f : Nat → Bool) (w : Law f) : split2 (f 165264) (f 76164) (f 41556) (f 156708) :=
  w 165264 76164 41556 156708 (by decide +kernel)

lemma e149 (f : Nat → Bool) (w : Law f) : split2 (f 84624) (f 108612) (f 140820) (f 24996) :=
  w 84624 108612 140820 24996 (by decide +kernel)

lemma e150 (f : Nat → Bool) (w : Law f) : split2 (f 104976) (f 92292) (f 132756) (f 37284) :=
  w 104976 92292 132756 37284 (by decide +kernel)

lemma e151 (f : Nat → Bool) (w : Law f) : split2 (f 169104) (f 72324) (f 41556) (f 149028) :=
  w 169104 72324 41556 149028 (by decide +kernel)

lemma e152 (f : Nat → Bool) (w : Law f) : split2 (f 104592) (f 92676) (f 132756) (f 37476) :=
  w 104592 92676 132756 37476 (by decide +kernel)

lemma e153 (f : Nat → Bool) (w : Law f) : split2 (f 104592) (f 136836) (f 41556) (f 84516) :=
  w 104592 136836 41556 84516 (by decide +kernel)

lemma e154 (f : Nat → Bool) (w : Law f) : split2 (f 173328) (f 137604) (f 98964) (f 25764) :=
  w 173328 137604 98964 25764 (by decide +kernel)

lemma e155 (f : Nat → Bool) (w : Law f) : split2 (f 137616) (f 173316) (f 98964) (f 39012) :=
  w 137616 173316 98964 39012 (by decide +kernel)

lemma e156 (f : Nat → Bool) (w : Law f) : split2 (f 108048) (f 72324) (f 164244) (f 25764) :=
  w 108048 72324 164244 25764 (by decide +kernel)

lemma e157 (f : Nat → Bool) (w : Law f) : split2 (f 72336) (f 108036) (f 164244) (f 39012) :=
  w 72336 108036 164244 39012 (by decide +kernel)

lemma e158 (f : Nat → Bool) (w : Law f) : split2 (f 103056) (f 137604) (f 43092) (f 84516) :=
  w 103056 137604 43092 84516 (by decide +kernel)

lemma e159 (f : Nat → Bool) (w : Law f) : split2 (f 84624) (f 108036) (f 139668) (f 26724) :=
  w 84624 108036 139668 26724 (by decide +kernel)

lemma e160 (f : Nat → Bool) (w : Law f) : split2 (f 154128) (f 156036) (f 100500) (f 5796) :=
  w 154128 156036 100500 5796 (by decide +kernel)

lemma e161 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 106788) (f 149604) (f 5796) :=
  w 105024 106788 149604 5796 (by decide +kernel)

lemma e162 (f : Nat → Bool) (w : Law f) : split2 (f 157248) (f 84516) (f 41316) (f 136356) :=
  w 157248 84516 41316 136356 (by decide +kernel)

lemma e163 (f : Nat → Bool) (w : Law f) : split2 (f 92304) (f 157188) (f 37524) (f 68196) :=
  w 92304 157188 37524 68196 (by decide +kernel)

lemma e164 (f : Nat → Bool) (w : Law f) : split2 (f 84624) (f 157188) (f 41364) (f 75876) :=
  w 84624 157188 41364 75876 (by decide +kernel)

lemma e165 (f : Nat → Bool) (w : Law f) : split2 (f 104592) (f 169476) (f 25236) (f 68196) :=
  w 104592 169476 25236 68196 (by decide +kernel)

lemma e166 (f : Nat → Bool) (w : Law f) : split2 (f 84624) (f 156804) (f 41556) (f 76068) :=
  w 84624 156804 41556 76068 (by decide +kernel)

lemma e167 (f : Nat → Bool) (w : Law f) : split2 (f 140880) (f 165252) (f 108564) (f 37476) :=
  w 140880 165252 108564 37476 (by decide +kernel)

lemma e168 (f : Nat → Bool) (w : Law f) : split2 (f 108864) (f 165156) (f 25188) (f 71844) :=
  w 108864 165156 25188 71844 (by decide +kernel)

lemma e169 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 39204) (f 148068) (f 74916) :=
  w 173376 39204 148068 74916 (by decide +kernel)

lemma e170 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 170244) (f 155796) (f 132708) :=
  w 38544 170244 155796 132708 (by decide +kernel)

lemma e171 (f : Nat → Bool) (w : Law f) : split2 (f 104976) (f 169092) (f 25236) (f 68004) :=
  w 104976 169092 25236 68004 (by decide +kernel)

lemma e172 (f : Nat → Bool) (w : Law f) : split2 (f 169104) (f 104964) (f 25236) (f 132708) :=
  w 169104 104964 25236 132708 (by decide +kernel)

lemma e173 (f : Nat → Bool) (w : Law f) : split2 (f 157200) (f 165252) (f 75924) (f 21156) :=
  w 157200 165252 75924 21156 (by decide +kernel)

lemma e174 (f : Nat → Bool) (w : Law f) : split2 (f 156240) (f 166212) (f 75924) (f 23076) :=
  w 156240 166212 75924 23076 (by decide +kernel)

lemma e175 (f : Nat → Bool) (w : Law f) : split2 (f 165264) (f 43332) (f 156180) (f 74916) :=
  w 165264 43332 156180 74916 (by decide +kernel)

lemma e176 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 108036) (f 6804) (f 148068) :=
  w 156816 108036 6804 148068 (by decide +kernel)

lemma e177 (f : Nat → Bool) (w : Law f) : split2 (f 107088) (f 157764) (f 6804) (f 100644) :=
  w 107088 157764 6804 100644 (by decide +kernel)

lemma e178 (f : Nat → Bool) (w : Law f) : split2 (f 43344) (f 149892) (f 140820) (f 168036) :=
  w 43344 149892 140820 168036 (by decide +kernel)

lemma e179 (f : Nat → Bool) (w : Law f) : split2 (f 158016) (f 26148) (f 168036) (f 68004) :=
  w 158016 26148 168036 68004 (by decide +kernel)

lemma e180 (f : Nat → Bool) (w : Law f) : split2 (f 158016) (f 90660) (f 39012) (f 132516) :=
  w 158016 90660 39012 132516 (by decide +kernel)

lemma e181 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 170052) (f 156180) (f 132516) :=
  w 38544 170052 156180 132516 (by decide +kernel)

lemma e182 (f : Nat → Bool) (w : Law f) : split2 (f 39312) (f 157956) (f 132756) (f 168036) :=
  w 39312 157956 132756 168036 (by decide +kernel)

lemma e183 (f : Nat → Bool) (w : Law f) : split2 (f 108096) (f 76068) (f 168036) (f 18084) :=
  w 108096 76068 168036 18084 (by decide +kernel)

lemma e184 (f : Nat → Bool) (w : Law f) : split2 (f 92304) (f 104964) (f 132756) (f 25188) :=
  w 92304 104964 132756 25188 (by decide +kernel)

lemma e185 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 76356) (f 168468) (f 18084) :=
  w 107664 76356 168468 18084 (by decide +kernel)

lemma e186 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 104964) (f 148116) (f 9828) :=
  w 107664 104964 148116 9828 (by decide +kernel)

lemma e187 (f : Nat → Bool) (w : Law f) : split2 (f 165456) (f 141636) (f 106644) (f 26148) :=
  w 165456 141636 106644 26148 (by decide +kernel)

lemma e188 (f : Nat → Bool) (w : Law f) : split2 (f 149904) (f 157188) (f 106644) (f 10596) :=
  w 149904 157188 106644 10596 (by decide +kernel)

lemma e189 (f : Nat → Bool) (w : Law f) : split2 (f 149904) (f 173316) (f 74388) (f 26724) :=
  w 149904 173316 74388 26724 (by decide +kernel)

lemma e190 (f : Nat → Bool) (w : Law f) : split2 (f 23184) (f 157764) (f 165396) (f 135588) :=
  w 23184 157764 165396 135588 (by decide +kernel)

lemma e191 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 153732) (f 139860) (f 165156) :=
  w 38544 153732 139860 165156 (by decide +kernel)

lemma e192 (f : Nat → Bool) (w : Law f) : split2 (f 27216) (f 153732) (f 165396) (f 139620) :=
  w 27216 153732 165396 139620 (by decide +kernel)

lemma e193 (f : Nat → Bool) (w : Law f) : split2 (f 27216) (f 170052) (f 132756) (f 155940) :=
  w 27216 170052 132756 155940 (by decide +kernel)

lemma e194 (f : Nat → Bool) (w : Law f) : split2 (f 27216) (f 152196) (f 166164) (f 140388) :=
  w 27216 152196 166164 140388 (by decide +kernel)

lemma e195 (f : Nat → Bool) (w : Law f) : split2 (f 39504) (f 152196) (f 141588) (f 164964) :=
  w 39504 152196 141588 164964 (by decide +kernel)

lemma e196 (f : Nat → Bool) (w : Law f) : split2 (f 157248) (f 26916) (f 168036) (f 67236) :=
  w 157248 26916 168036 67236 (by decide +kernel)

lemma e197 (f : Nat → Bool) (w : Law f) : split2 (f 90768) (f 100932) (f 141588) (f 22692) :=
  w 90768 100932 141588 22692 (by decide +kernel)

lemma e198 (f : Nat → Bool) (w : Law f) : split2 (f 106896) (f 72324) (f 165972) (f 26916) :=
  w 106896 72324 165972 26916 (by decide +kernel)

lemma e199 (f : Nat → Bool) (w : Law f) : split2 (f 106896) (f 100932) (f 157716) (f 6564) :=
  w 106896 100932 157716 6564 (by decide +kernel)

lemma e200 (f : Nat → Bool) (w : Law f) : split2 (f 39312) (f 141636) (f 165396) (f 151716) :=
  w 39312 141636 165396 151716 (by decide +kernel)

lemma e201 (f : Nat → Bool) (w : Law f) : split2 (f 39504) (f 157764) (f 132756) (f 168228) :=
  w 39504 157764 132756 168228 (by decide +kernel)

lemma e202 (f : Nat → Bool) (w : Law f) : split2 (f 39312) (f 169476) (f 155796) (f 133476) :=
  w 39312 169476 155796 133476 (by decide +kernel)

lemma e203 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 157188) (f 6804) (f 98916) :=
  w 107664 157188 6804 98916 (by decide +kernel)

lemma e204 (f : Nat → Bool) (w : Law f) : split2 (f 168336) (f 104964) (f 26772) (f 133476) :=
  w 168336 104964 26772 133476 (by decide +kernel)

lemma e205 (f : Nat → Bool) (w : Law f) : split2 (f 39312) (f 168516) (f 157716) (f 132516) :=
  w 39312 168516 157716 132516 (by decide +kernel)

lemma e206 (f : Nat → Bool) (w : Law f) : split2 (f 107088) (f 72324) (f 166164) (f 26724) :=
  w 107088 72324 166164 26724 (by decide +kernel)

lemma e207 (f : Nat → Bool) (w : Law f) : split2 (f 107088) (f 166212) (f 26772) (f 72228) :=
  w 107088 166212 26772 72228 (by decide +kernel)

lemma e208 (f : Nat → Bool) (w : Law f) : split2 (f 169104) (f 108036) (f 19092) (f 135780) :=
  w 169104 108036 19092 135780 (by decide +kernel)

lemma e209 (f : Nat → Bool) (w : Law f) : split2 (f 165264) (f 108036) (f 26772) (f 139620) :=
  w 165264 108036 26772 139620 (by decide +kernel)

lemma e210 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 137796) (f 100500) (f 26916) :=
  w 172368 137796 100500 26916 (by decide +kernel)

lemma e211 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 149028) (f 41316) (f 71844) :=
  w 92736 149028 41316 71844 (by decide +kernel)

lemma e212 (f : Nat → Bool) (w : Law f) : split2 (f 92688) (f 100740) (f 140436) (f 21156) :=
  w 92688 100740 140436 21156 (by decide +kernel)

lemma e213 (f : Nat → Bool) (w : Law f) : split2 (f 173328) (f 100740) (f 25236) (f 136356) :=
  w 173328 100740 25236 136356 (by decide +kernel)

lemma e214 (f : Nat → Bool) (w : Law f) : split2 (f 140688) (f 100740) (f 41556) (f 168996) :=
  w 140688 100740 41556 168996 (by decide +kernel)

lemma e215 (f : Nat → Bool) (w : Law f) : split2 (f 92688) (f 156804) (f 37524) (f 68004) :=
  w 92688 156804 37524 68004 (by decide +kernel)

lemma e216 (f : Nat → Bool) (w : Law f) : split2 (f 173328) (f 136836) (f 100500) (f 24996) :=
  w 173328 136836 100500 24996 (by decide +kernel)

lemma e217 (f : Nat → Bool) (w : Law f) : split2 (f 173328) (f 149124) (f 75924) (f 37284) :=
  w 173328 149124 75924 37284 (by decide +kernel)

lemma e218 (f : Nat → Bool) (w : Law f) : split2 (f 165264) (f 140868) (f 108564) (f 24996) :=
  w 165264 140868 108564 24996 (by decide +kernel)

lemma e219 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 104484) (f 132708) (f 24996) :=
  w 92736 104484 132708 24996 (by decide +kernel)

lemma e220 (f : Nat → Bool) (w : Law f) : split2 (f 76176) (f 100932) (f 173076) (f 37284) :=
  w 76176 100932 173076 37284 (by decide +kernel)

lemma e221 (f : Nat → Bool) (w : Law f) : split2 (f 108816) (f 72324) (f 165012) (f 24996) :=
  w 108816 72324 165012 24996 (by decide +kernel)

lemma e222 (f : Nat → Bool) (w : Law f) : split2 (f 76368) (f 173124) (f 37524) (f 100644) :=
  w 76368 173124 37524 100644 (by decide +kernel)

lemma e223 (f : Nat → Bool) (w : Law f) : split2 (f 104976) (f 137604) (f 42132) (f 82596) :=
  w 104976 137604 42132 82596 (by decide +kernel)

lemma e224 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 154116) (f 98964) (f 9828) :=
  w 156816 154116 98964 9828 (by decide +kernel)

lemma e225 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 140868) (f 39444) (f 82596) :=
  w 107664 140868 39444 82596 (by decide +kernel)

lemma e226 (f : Nat → Bool) (w : Law f) : split2 (f 108816) (f 137604) (f 34452) (f 90276) :=
  w 108816 137604 34452 90276 (by decide +kernel)

lemma e227 (f : Nat → Bool) (w : Law f) : split2 (f 168528) (f 137604) (f 108564) (f 19044) :=
  w 168528 137604 108564 19044 (by decide +kernel)

lemma e228 (f : Nat → Bool) (w : Law f) : split2 (f 39504) (f 137604) (f 173076) (f 148068) :=
  w 39504 137604 173076 148068 (by decide +kernel)

lemma e229 (f : Nat → Bool) (w : Law f) : split2 (f 76368) (f 170052) (f 34452) (f 106788) :=
  w 76368 170052 34452 106788 (by decide +kernel)

lemma e230 (f : Nat → Bool) (w : Law f) : split2 (f 153744) (f 104964) (f 9876) (f 148068) :=
  w 153744 104964 9876 148068 (by decide +kernel)

lemma e231 (f : Nat → Bool) (w : Law f) : split2 (f 100944) (f 157764) (f 9876) (f 106788) :=
  w 100944 157764 9876 106788 (by decide +kernel)

lemma e232 (f : Nat → Bool) (w : Law f) : split2 (f 169488) (f 140676) (f 100500) (f 21156) :=
  w 169488 140676 100500 21156 (by decide +kernel)

lemma e233 (f : Nat → Bool) (w : Law f) : split2 (f 169488) (f 156804) (f 68244) (f 37284) :=
  w 169488 156804 68244 37284 (by decide +kernel)

lemma e234 (f : Nat → Bool) (w : Law f) : split2 (f 173136) (f 76356) (f 37524) (f 149028) :=
  w 173136 76356 37524 149028 (by decide +kernel)

lemma e235 (f : Nat → Bool) (w : Law f) : split2 (f 92688) (f 149124) (f 41364) (f 71844) :=
  w 92688 149124 41364 71844 (by decide +kernel)

lemma e236 (f : Nat → Bool) (w : Law f) : split2 (f 108864) (f 84516) (f 140388) (f 37284) :=
  w 108864 84516 140388 37284 (by decide +kernel)

lemma e237 (f : Nat → Bool) (w : Law f) : split2 (f 39504) (f 153732) (f 140820) (f 164196) :=
  w 39504 153732 140820 164196 (by decide +kernel)

lemma e238 (f : Nat → Bool) (w : Law f) : split2 (f 27024) (f 170244) (f 132756) (f 155748) :=
  w 27024 170244 132756 155748 (by decide +kernel)

lemma e239 (f : Nat → Bool) (w : Law f) : split2 (f 165456) (f 156804) (f 76308) (f 41316) :=
  w 165456 156804 76308 41316 (by decide +kernel)

lemma e240 (f : Nat → Bool) (w : Law f) : split2 (f 165456) (f 108612) (f 25236) (f 140580) :=
  w 165456 108612 25236 140580 (by decide +kernel)

lemma e241 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 92196) (f 132708) (f 37284) :=
  w 105024 92196 132708 37284 (by decide +kernel)

lemma e242 (f : Nat → Bool) (w : Law f) : split2 (f 165456) (f 76356) (f 41364) (f 156708) :=
  w 165456 76356 41364 156708 (by decide +kernel)

lemma e243 (f : Nat → Bool) (w : Law f) : split2 (f 92304) (f 100932) (f 140820) (f 21156) :=
  w 92304 100932 140820 21156 (by decide +kernel)

lemma e244 (f : Nat → Bool) (w : Law f) : split2 (f 157248) (f 168996) (f 68196) (f 24996) :=
  w 157248 168996 68196 24996 (by decide +kernel)

lemma e245 (f : Nat → Bool) (w : Law f) : split2 (f 108864) (f 72228) (f 164964) (f 24996) :=
  w 108864 72228 164964 24996 (by decide +kernel)

lemma e246 (f : Nat → Bool) (w : Law f) : split2 (f 104592) (f 76356) (f 165396) (f 21156) :=
  w 104592 76356 165396 21156 (by decide +kernel)

lemma e247 (f : Nat → Bool) (w : Law f) : split2 (f 169536) (f 104484) (f 25188) (f 132516) :=
  w 169536 104484 25188 132516 (by decide +kernel)

lemma e248 (f : Nat → Bool) (w : Law f) : split2 (f 169488) (f 72324) (f 41364) (f 148644) :=
  w 169488 72324 41364 148644 (by decide +kernel)

lemma e249 (f : Nat → Bool) (w : Law f) : split2 (f 169488) (f 104580) (f 25236) (f 132516) :=
  w 169488 104580 25236 132516 (by decide +kernel)

lemma e250 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 157188) (f 133524) (f 168036) :=
  w 38544 157188 133524 168036 (by decide +kernel)

lemma e251 (f : Nat → Bool) (w : Law f) : split2 (f 108864) (f 75300) (f 168036) (f 18852) :=
  w 108864 75300 168036 18852 (by decide +kernel)

lemma e252 (f : Nat → Bool) (w : Law f) : split2 (f 90768) (f 104964) (f 133524) (f 26724) :=
  w 90768 104964 133524 26724 (by decide +kernel)

lemma e253 (f : Nat → Bool) (w : Law f) : split2 (f 157248) (f 99876) (f 10596) (f 151716) :=
  w 157248 99876 10596 151716 (by decide +kernel)

lemma e254 (f : Nat → Bool) (w : Law f) : split2 (f 106896) (f 76356) (f 170004) (f 18852) :=
  w 106896 76356 170004 18852 (by decide +kernel)

lemma e255 (f : Nat → Bool) (w : Law f) : split2 (f 106896) (f 104964) (f 149652) (f 10596) :=
  w 106896 104964 149652 10596 (by decide +kernel)

lemma e256 (f : Nat → Bool) (w : Law f) : split2 (f 23184) (f 168516) (f 141588) (f 148644) :=
  w 23184 168516 141588 148644 (by decide +kernel)

lemma e257 (f : Nat → Bool) (w : Law f) : split2 (f 170064) (f 27204) (f 132756) (f 102948) :=
  w 170064 27204 132756 102948 (by decide +kernel)

lemma e258 (f : Nat → Bool) (w : Law f) : split2 (f 154176) (f 102948) (f 10596) (f 148644) :=
  w 154176 102948 10596 148644 (by decide +kernel)

lemma e259 (f : Nat → Bool) (w : Law f) : split2 (f 90768) (f 157764) (f 39444) (f 68004) :=
  w 90768 157764 39444 68004 (by decide +kernel)

lemma e260 (f : Nat → Bool) (w : Law f) : split2 (f 43344) (f 156228) (f 137364) (f 165156) :=
  w 43344 156228 137364 165156 (by decide +kernel)

lemma e261 (f : Nat → Bool) (w : Law f) : split2 (f 92304) (f 156228) (f 39444) (f 67236) :=
  w 92304 156228 39444 67236 (by decide +kernel)

lemma e262 (f : Nat → Bool) (w : Law f) : split2 (f 27024) (f 157188) (f 168084) (f 133476) :=
  w 27024 157188 168084 133476 (by decide +kernel)

lemma e263 (f : Nat → Bool) (w : Law f) : split2 (f 158016) (f 168228) (f 68196) (f 25764) :=
  w 158016 168228 68196 25764 (by decide +kernel)

lemma e264 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 84612) (f 41556) (f 136740) :=
  w 156816 84612 41556 136740 (by decide +kernel)

lemma e265 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 84612) (f 139860) (f 38436) :=
  w 107664 84612 139860 38436 (by decide +kernel)

lemma e266 (f : Nat → Bool) (w : Law f) : split2 (f 107088) (f 84612) (f 141588) (f 39012) :=
  w 107088 84612 141588 39012 (by decide +kernel)

lemma e267 (f : Nat → Bool) (w : Law f) : split2 (f 166224) (f 42372) (f 156180) (f 75876) :=
  w 166224 42372 156180 75876 (by decide +kernel)

lemma e268 (f : Nat → Bool) (w : Law f) : split2 (f 168336) (f 137796) (f 108564) (f 18852) :=
  w 168336 137796 108564 18852 (by decide +kernel)

lemma e269 (f : Nat → Bool) (w : Law f) : split2 (f 165456) (f 140676) (f 108564) (f 25188) :=
  w 165456 140676 108564 25188 (by decide +kernel)

lemma e270 (f : Nat → Bool) (w : Law f) : split2 (f 173376) (f 26916) (f 135780) (f 99492) :=
  w 173376 26916 135780 99492 (by decide +kernel)

lemma e271 (f : Nat → Bool) (w : Law f) : split2 (f 108864) (f 155940) (f 6756) (f 99492) :=
  w 108864 155940 6756 99492 (by decide +kernel)

lemma e272 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 173124) (f 150036) (f 135588) :=
  w 38544 173124 150036 135588 (by decide +kernel)

lemma e273 (f : Nat → Bool) (w : Law f) : split2 (f 76368) (f 165444) (f 41364) (f 104484) :=
  w 76368 165444 41364 104484 (by decide +kernel)

lemma e274 (f : Nat → Bool) (w : Law f) : split2 (f 136848) (f 173316) (f 100500) (f 37476) :=
  w 136848 173316 100500 37476 (by decide +kernel)

lemma e275 (f : Nat → Bool) (w : Law f) : split2 (f 136848) (f 104964) (f 41364) (f 164964) :=
  w 136848 104964 41364 164964 (by decide +kernel)

lemma e276 (f : Nat → Bool) (w : Law f) : split2 (f 76368) (f 100740) (f 173076) (f 37476) :=
  w 76368 100740 173076 37476 (by decide +kernel)

lemma e277 (f : Nat → Bool) (w : Law f) : split2 (f 104976) (f 136836) (f 41364) (f 84132) :=
  w 104976 136836 41364 84132 (by decide +kernel)

lemma e278 (f : Nat → Bool) (w : Law f) : split2 (f 157200) (f 84612) (f 41364) (f 136356) :=
  w 157200 84612 41364 136356 (by decide +kernel)

lemma e279 (f : Nat → Bool) (w : Law f) : split2 (f 76176) (f 173316) (f 37524) (f 100452) :=
  w 76176 173316 37524 100452 (by decide +kernel)

lemma e280 (f : Nat → Bool) (w : Law f) : split2 (f 108816) (f 84612) (f 140436) (f 37284) :=
  w 108816 84612 140436 37284 (by decide +kernel)

lemma e281 (f : Nat → Bool) (w : Law f) : split2 (f 76176) (f 104964) (f 165012) (f 41316) :=
  w 76176 104964 165012 41316 (by decide +kernel)

lemma e282 (f : Nat → Bool) (w : Law f) : split2 (f 84624) (f 108804) (f 140436) (f 25188) :=
  w 84624 108804 140436 25188 (by decide +kernel)

lemma e283 (f : Nat → Bool) (w : Law f) : split2 (f 137616) (f 108804) (f 34452) (f 168036) :=
  w 137616 108804 34452 168036 (by decide +kernel)

lemma e284 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 72324) (f 164436) (f 26148) :=
  w 107664 72324 164436 26148 (by decide +kernel)

lemma e285 (f : Nat → Bool) (w : Law f) : split2 (f 99984) (f 140676) (f 43092) (f 90660) :=
  w 99984 140676 43092 90660 (by decide +kernel)

lemma e286 (f : Nat → Bool) (w : Law f) : split2 (f 99984) (f 92676) (f 139668) (f 42084) :=
  w 99984 92676 139668 42084 (by decide +kernel)

lemma e287 (f : Nat → Bool) (w : Law f) : split2 (f 107664) (f 169476) (f 19092) (f 74340) :=
  w 107664 169476 19092 74340 (by decide +kernel)

lemma e288 (f : Nat → Bool) (w : Law f) : split2 (f 156048) (f 92676) (f 39060) (f 133476) :=
  w 156048 92676 39060 133476 (by decide +kernel)

lemma e289 (f : Nat → Bool) (w : Law f) : split2 (f 27024) (f 156228) (f 170004) (f 132516) :=
  w 27024 156228 170004 132516 (by decide +kernel)

lemma e290 (f : Nat → Bool) (w : Law f) : split2 (f 39504) (f 140868) (f 164244) (f 153636) :=
  w 39504 140868 164244 153636 (by decide +kernel)

lemma e291 (f : Nat → Bool) (w : Law f) : split2 (f 105024) (f 153636) (f 9828) (f 98724) :=
  w 105024 153636 9828 98724 (by decide +kernel)

lemma e292 (f : Nat → Bool) (w : Law f) : split2 (f 103056) (f 170052) (f 27156) (f 68004) :=
  w 103056 170052 27156 68004 (by decide +kernel)

lemma e293 (f : Nat → Bool) (w : Law f) : split2 (f 26256) (f 169476) (f 133524) (f 155748) :=
  w 26256 169476 133524 155748 (by decide +kernel)

lemma e294 (f : Nat → Bool) (w : Law f) : split2 (f 103056) (f 92676) (f 133524) (f 39012) :=
  w 103056 92676 133524 39012 (by decide +kernel)

lemma e295 (f : Nat → Bool) (w : Law f) : split2 (f 157200) (f 27012) (f 168084) (f 67236) :=
  w 157200 27012 168084 67236 (by decide +kernel)

lemma e296 (f : Nat → Bool) (w : Law f) : split2 (f 165264) (f 27012) (f 139860) (f 107556) :=
  w 165264 27012 139860 107556 (by decide +kernel)

lemma e297 (f : Nat → Bool) (w : Law f) : split2 (f 156240) (f 39492) (f 133524) (f 92196) :=
  w 156240 39492 133524 92196 (by decide +kernel)

lemma e298 (f : Nat → Bool) (w : Law f) : split2 (f 104592) (f 168516) (f 27156) (f 67236) :=
  w 104592 168516 27156 67236 (by decide +kernel)

lemma e299 (f : Nat → Bool) (w : Law f) : split2 (f 168528) (f 43332) (f 149652) (f 72228) :=
  w 168528 43332 149652 72228 (by decide +kernel)

lemma e300 (f : Nat → Bool) (w : Law f) : split2 (f 107088) (f 76164) (f 170004) (f 19044) :=
  w 107088 76164 170004 19044 (by decide +kernel)

lemma e301 (f : Nat → Bool) (w : Law f) : split2 (f 39312) (f 154116) (f 140436) (f 164196) :=
  w 39312 154116 140436 164196 (by decide +kernel)

lemma e302 (f : Nat → Bool) (w : Law f) : split2 (f 166224) (f 27204) (f 140436) (f 106788) :=
  w 166224 27204 140436 106788 (by decide +kernel)

lemma e303 (f : Nat → Bool) (w : Law f) : split2 (f 106896) (f 170244) (f 19092) (f 75876) :=
  w 106896 170244 19092 75876 (by decide +kernel)

lemma e304 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 153636) (f 34404) (f 74148) :=
  w 92736 153636 34404 74148 (by decide +kernel)

lemma e305 (f : Nat → Bool) (w : Law f) : split2 (f 141648) (f 42564) (f 168084) (f 100644) :=
  w 141648 42564 168084 100644 (by decide +kernel)

lemma e306 (f : Nat → Bool) (w : Law f) : split2 (f 141648) (f 42372) (f 168468) (f 100452) :=
  w 141648 42372 168468 100452 (by decide +kernel)

lemma e307 (f : Nat → Bool) (w : Law f) : split2 (f 39312) (f 173316) (f 148116) (f 137316) :=
  w 39312 173316 148116 137316 (by decide +kernel)

lemma e308 (f : Nat → Bool) (w : Law f) : split2 (f 158016) (f 106788) (f 6756) (f 148644) :=
  w 158016 106788 6756 148644 (by decide +kernel)

lemma e309 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 106788) (f 137316) (f 18084) :=
  w 92736 106788 137316 18084 (by decide +kernel)

lemma e310 (f : Nat → Bool) (w : Law f) : split2 (f 26256) (f 165444) (f 141588) (f 151716) :=
  w 26256 165444 141588 151716 (by decide +kernel)

lemma e311 (f : Nat → Bool) (w : Law f) : split2 (f 157200) (f 92292) (f 37524) (f 132516) :=
  w 157200 92292 37524 132516 (by decide +kernel)

lemma e312 (f : Nat → Bool) (w : Law f) : split2 (f 149136) (f 92292) (f 41556) (f 140580) :=
  w 149136 92292 41556 140580 (by decide +kernel)

lemma e313 (f : Nat → Bool) (w : Law f) : split2 (f 108624) (f 165444) (f 25236) (f 72228) :=
  w 108624 165444 25236 72228 (by decide +kernel)

lemma e314 (f : Nat → Bool) (w : Law f) : split2 (f 108624) (f 84612) (f 140820) (f 37476) :=
  w 108624 84612 140820 37476 (by decide +kernel)

lemma e315 (f : Nat → Bool) (w : Law f) : split2 (f 108816) (f 140676) (f 37524) (f 84132) :=
  w 108816 140676 37524 84132 (by decide +kernel)

lemma e316 (f : Nat → Bool) (w : Law f) : split2 (f 149904) (f 43332) (f 140820) (f 90276) :=
  w 149904 43332 140820 90276 (by decide +kernel)

lemma e317 (f : Nat → Bool) (w : Law f) : split2 (f 149136) (f 42564) (f 141588) (f 90276) :=
  w 149136 42564 141588 90276 (by decide +kernel)

lemma e318 (f : Nat → Bool) (w : Law f) : split2 (f 100944) (f 90756) (f 141588) (f 42084) :=
  w 100944 90756 141588 42084 (by decide +kernel)

lemma e319 (f : Nat → Bool) (w : Law f) : split2 (f 165264) (f 157956) (f 74388) (f 42084) :=
  w 165264 157956 74388 42084 (by decide +kernel)

lemma e320 (f : Nat → Bool) (w : Law f) : split2 (f 137808) (f 173124) (f 98964) (f 39204) :=
  w 137808 173124 98964 39204 (by decide +kernel)

lemma e321 (f : Nat → Bool) (w : Law f) : split2 (f 92736) (f 102948) (f 133476) (f 25764) :=
  w 92736 102948 133476 25764 (by decide +kernel)

lemma e322 (f : Nat → Bool) (w : Law f) : split2 (f 137808) (f 43332) (f 165012) (f 102948) :=
  w 137808 43332 165012 102948 (by decide +kernel)

lemma e323 (f : Nat → Bool) (w : Law f) : split2 (f 107088) (f 141636) (f 39060) (f 84516) :=
  w 107088 141636 39060 84516 (by decide +kernel)

lemma e324 (f : Nat → Bool) (w : Law f) : split2 (f 140688) (f 108036) (f 39060) (f 164196) :=
  w 140688 108036 39060 164196 (by decide +kernel)

lemma e325 (f : Nat → Bool) (w : Law f) : split2 (f 156048) (f 43332) (f 137748) (f 84132) :=
  w 156048 43332 137748 84132 (by decide +kernel)

lemma e326 (f : Nat → Bool) (w : Law f) : split2 (f 168336) (f 108804) (f 19092) (f 137316) :=
  w 168336 108804 19092 137316 (by decide +kernel)

lemma e327 (f : Nat → Bool) (w : Law f) : split2 (f 173136) (f 150084) (f 74388) (f 38436) :=
  w 173136 150084 74388 38436 (by decide +kernel)

lemma e328 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 173316) (f 149652) (f 135780) :=
  w 38544 173316 149652 135780 (by decide +kernel)

lemma e329 (f : Nat → Bool) (w : Law f) : split2 (f 43344) (f 150084) (f 140436) (f 168228) :=
  w 43344 150084 140436 168228 (by decide +kernel)

lemma e330 (f : Nat → Bool) (w : Law f) : split2 (f 170256) (f 140676) (f 98964) (f 22692) :=
  w 170256 140676 98964 22692 (by decide +kernel)

lemma e331 (f : Nat → Bool) (w : Law f) : split2 (f 140880) (f 170052) (f 98964) (f 42276) :=
  w 140880 170052 98964 42276 (by decide +kernel)

lemma e332 (f : Nat → Bool) (w : Law f) : split2 (f 156240) (f 23172) (f 166164) (f 75876) :=
  w 156240 23172 166164 75876 (by decide +kernel)

lemma e333 (f : Nat → Bool) (w : Law f) : split2 (f 158016) (f 165156) (f 74340) (f 22692) :=
  w 158016 165156 74340 22692 (by decide +kernel)

lemma e334 (f : Nat → Bool) (w : Law f) : split2 (f 158016) (f 42276) (f 135780) (f 84132) :=
  w 158016 42276 135780 84132 (by decide +kernel)

lemma e335 (f : Nat → Bool) (w : Law f) : split2 (f 166224) (f 156228) (f 75924) (f 42276) :=
  w 166224 156228 75924 42276 (by decide +kernel)

lemma e336 (f : Nat → Bool) (w : Law f) : split2 (f 23184) (f 157188) (f 164244) (f 137316) :=
  w 23184 157188 164244 137316 (by decide +kernel)

lemma e337 (f : Nat → Bool) (w : Law f) : split2 (f 39504) (f 172356) (f 149652) (f 136740) :=
  w 39504 172356 149652 136740 (by decide +kernel)

lemma e338 (f : Nat → Bool) (w : Law f) : split2 (f 39504) (f 141636) (f 165012) (f 152100) :=
  w 39504 141636 165012 152100 (by decide +kernel)

lemma e339 (f : Nat → Bool) (w : Law f) : split2 (f 108816) (f 165252) (f 25236) (f 71844) :=
  w 108816 165252 25236 71844 (by decide +kernel)

lemma e340 (f : Nat → Bool) (w : Law f) : split2 (f 26256) (f 165252) (f 141396) (f 152100) :=
  w 26256 165252 141396 152100 (by decide +kernel)

lemma e341 (f : Nat → Bool) (w : Law f) : split2 (f 166224) (f 76356) (f 42132) (f 155940) :=
  w 166224 76356 42132 155940 (by decide +kernel)

lemma e342 (f : Nat → Bool) (w : Law f) : split2 (f 27024) (f 150084) (f 173076) (f 135588) :=
  w 27024 150084 173076 135588 (by decide +kernel)

lemma e343 (f : Nat → Bool) (w : Law f) : split2 (f 137616) (f 39492) (f 173076) (f 98724) :=
  w 137616 39492 173076 98724 (by decide +kernel)

lemma e344 (f : Nat → Bool) (w : Law f) : split2 (f 84624) (f 157956) (f 42132) (f 74340) :=
  w 84624 157956 42132 74340 (by decide +kernel)

lemma e345 (f : Nat → Bool) (w : Law f) : split2 (f 137616) (f 104964) (f 42132) (f 164196) :=
  w 137616 104964 42132 164196 (by decide +kernel)

lemma e346 (f : Nat → Bool) (w : Law f) : split2 (f 108096) (f 140580) (f 39012) (f 82596) :=
  w 108096 140580 39012 82596 (by decide +kernel)

lemma e347 (f : Nat → Bool) (w : Law f) : split2 (f 140688) (f 43332) (f 168468) (f 99492) :=
  w 140688 43332 168468 99492 (by decide +kernel)

lemma e348 (f : Nat → Bool) (w : Law f) : split2 (f 157776) (f 168516) (f 68244) (f 26148) :=
  w 157776 168516 68244 26148 (by decide +kernel)

lemma e349 (f : Nat → Bool) (w : Law f) : split2 (f 169536) (f 23076) (f 139620) (f 99492) :=
  w 169536 23076 139620 99492 (by decide +kernel)

lemma e350 (f : Nat → Bool) (w : Law f) : split2 (f 157776) (f 165444) (f 74388) (f 23076) :=
  w 157776 165444 74388 23076 (by decide +kernel)

lemma e351 (f : Nat → Bool) (w : Law f) : split2 (f 23184) (f 168324) (f 141396) (f 149028) :=
  w 23184 168324 141396 149028 (by decide +kernel)

lemma e352 (f : Nat → Bool) (w : Law f) : split2 (f 72336) (f 168324) (f 43092) (f 99876) :=
  w 72336 168324 43092 99876 (by decide +kernel)

lemma e353 (f : Nat → Bool) (w : Law f) : split2 (f 72336) (f 106884) (f 165972) (f 38436) :=
  w 72336 106884 165972 38436 (by decide +kernel)

lemma e354 (f : Nat → Bool) (w : Law f) : split2 (f 154176) (f 38436) (f 139620) (f 84132) :=
  w 154176 38436 139620 84132 (by decide +kernel)

lemma e355 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 76164) (f 39444) (f 149604) :=
  w 172368 76164 39444 149604 (by decide +kernel)

lemma e356 (f : Nat → Bool) (w : Law f) : split2 (f 106896) (f 141636) (f 39444) (f 84132) :=
  w 106896 141636 39444 84132 (by decide +kernel)

lemma e357 (f : Nat → Bool) (w : Law f) : split2 (f 173136) (f 99972) (f 27156) (f 135780) :=
  w 173136 99972 27156 135780 (by decide +kernel)

lemma e358 (f : Nat → Bool) (w : Law f) : split2 (f 76176) (f 99972) (f 172116) (f 39204) :=
  w 76176 99972 172116 39204 (by decide +kernel)

lemma e359 (f : Nat → Bool) (w : Law f) : split2 (f 149904) (f 26244) (f 172116) (f 76068) :=
  w 149904 26244 172116 76068 (by decide +kernel)

lemma e360 (f : Nat → Bool) (w : Law f) : split2 (f 157968) (f 165252) (f 74388) (f 22692) :=
  w 157968 165252 74388 22692 (by decide +kernel)

lemma e361 (f : Nat → Bool) (w : Law f) : split2 (f 153744) (f 156228) (f 100884) (f 5796) :=
  w 153744 156228 100884 5796 (by decide +kernel)

lemma e362 (f : Nat → Bool) (w : Law f) : split2 (f 100752) (f 140676) (f 41556) (f 92196) :=
  w 100752 140676 41556 92196 (by decide +kernel)

lemma e363 (f : Nat → Bool) (w : Law f) : split2 (f 100752) (f 157956) (f 9876) (f 106596) :=
  w 100752 157956 9876 106596 (by decide +kernel)

lemma e364 (f : Nat → Bool) (w : Law f) : split2 (f 157776) (f 39492) (f 132756) (f 90660) :=
  w 157776 39492 132756 90660 (by decide +kernel)

lemma e365 (f : Nat → Bool) (w : Law f) : split2 (f 157968) (f 42372) (f 135828) (f 84132) :=
  w 157968 42372 135828 84132 (by decide +kernel)

lemma e366 (f : Nat → Bool) (w : Law f) : split2 (f 149136) (f 42372) (f 141396) (f 90660) :=
  w 149136 42372 141396 90660 (by decide +kernel)

lemma e367 (f : Nat → Bool) (w : Law f) : split2 (f 170256) (f 38532) (f 155796) (f 68004) :=
  w 170256 38532 155796 68004 (by decide +kernel)

lemma e368 (f : Nat → Bool) (w : Law f) : split2 (f 156816) (f 38532) (f 133716) (f 90660) :=
  w 156816 38532 133716 90660 (by decide +kernel)

lemma e369 (f : Nat → Bool) (w : Law f) : split2 (f 42576) (f 156804) (f 137748) (f 164196) :=
  w 42576 156804 137748 164196 (by decide +kernel)

lemma e370 (f : Nat → Bool) (w : Law f) : split2 (f 27216) (f 173124) (f 135828) (f 149796) :=
  w 27216 173124 135828 149796 (by decide +kernel)

lemma e371 (f : Nat → Bool) (w : Law f) : split2 (f 172368) (f 100932) (f 26772) (f 137508) :=
  w 172368 100932 26772 137508 (by decide +kernel)

lemma e372 (f : Nat → Bool) (w : Law f) : split2 (f 165456) (f 42372) (f 157716) (f 74340) :=
  w 165456 42372 157716 74340 (by decide +kernel)

lemma e373 (f : Nat → Bool) (w : Law f) : split2 (f 140688) (f 165444) (f 108564) (f 37284) :=
  w 140688 165444 108564 37284 (by decide +kernel)

lemma e374 (f : Nat → Bool) (w : Law f) : split2 (f 72336) (f 107652) (f 164436) (f 39204) :=
  w 72336 107652 164436 39204 (by decide +kernel)

lemma e375 (f : Nat → Bool) (w : Law f) : split2 (f 153744) (f 39492) (f 140820) (f 82596) :=
  w 153744 39492 140820 82596 (by decide +kernel)

lemma e376 (f : Nat → Bool) (w : Law f) : split2 (f 153744) (f 27204) (f 165396) (f 70308) :=
  w 153744 27204 165396 70308 (by decide +kernel)

lemma e377 (f : Nat → Bool) (w : Law f) : split2 (f 107088) (f 100740) (f 157716) (f 6756) :=
  w 107088 100740 157716 6756 (by decide +kernel)

lemma e378 (f : Nat → Bool) (w : Law f) : split2 (f 104592) (f 108036) (f 148116) (f 6756) :=
  w 104592 108036 148116 6756 (by decide +kernel)

lemma e379 (f : Nat → Bool) (w : Law f) : split2 (f 140880) (f 108612) (f 37524) (f 165156) :=
  w 140880 108612 37524 165156 (by decide +kernel)

lemma e380 (f : Nat → Bool) (w : Law f) : split2 (f 136848) (f 104580) (f 41556) (f 165156) :=
  w 136848 104580 41556 165156 (by decide +kernel)

lemma e381 (f : Nat → Bool) (w : Law f) : split2 (f 170304) (f 102948) (f 26724) (f 132516) :=
  w 170304 102948 26724 132516 (by decide +kernel)

lemma e382 (f : Nat → Bool) (w : Law f) : split2 (f 43344) (f 137604) (f 165396) (f 155748) :=
  w 43344 137604 165396 155748 (by decide +kernel)

lemma e383 (f : Nat → Bool) (w : Law f) : split2 (f 38544) (f 137604) (f 172116) (f 149028) :=
  w 38544 137604 172116 149028 (by decide +kernel)

lemma e384 (f : Nat → Bool) (w : Law f) : split2 (f 149136) (f 108036) (f 10644) (f 155748) :=
  w 149136 108036 10644 155748 (by decide +kernel)

lemma e385 (f : Nat → Bool) (w : Law f) : split2 (f 99984) (f 76164) (f 172116) (f 26148) :=
  w 99984 76164 172116 26148 (by decide +kernel)

lemma e386 (f : Nat → Bool) (w : Law f) : split2 (f 99984) (f 157188) (f 10644) (f 106596) :=
  w 99984 157188 10644 106596 (by decide +kernel)

lemma e387 (f : Nat → Bool) (w : Law f) : split2 (f 23184) (f 156228) (f 166164) (f 136356) :=
  w 23184 156228 166164 136356 (by decide +kernel)

lemma e388 (f : Nat → Bool) (w : Law f) : split2 (f 154176) (f 168228) (f 75876) (f 18084) :=
  w 154176 168228 75876 18084 (by decide +kernel)

lemma e389 (f : Nat → Bool) (w : Law f) : split2 (f 154176) (f 90660) (f 35172) (f 136356) :=
  w 154176 90660 35172 136356 (by decide +kernel)

lemma e390 (f : Nat → Bool) (w : Law f) : split2 (f 158016) (f 100644) (f 9828) (f 151716) :=
  w 158016 100644 9828 151716 (by decide +kernel)

lemma node11 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h74 : f 169476 = false) (h86 : f 141636 = false) (h112 : f 149892 = false) (h139 : f 156180 = false) (h187 : f 68244 = true) (h206 : f 76068 = true) (h277 : f 67236 = false) : False :=
  have h97 := p231f (e14 f w) h139 h277
  have h24 := p130t (e15 f w) h97 h206
  have h166 := p132t (e15 f w) h97 h206
  have h229 := p013f (e16 f w) h24 h112
  have h233 := p123f (e7 f w) h74 h166
  have h46 := p230t (e17 f w) h187 h229
  have h261 := p023t (e9 f w) h9 h233
  Bool.noConfusion (h261.symm.trans (p013f (e18 f w) h46 h86))

lemma node12 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h51 : f 42384 = true) (h271 : f 68004 = false) (h277 : f 67236 = true) : False :=
  have h99 := p031t (e19 f w) h41 h277
  have h229 := p032t (e20 f w) h9 h277
  have h131 := p132f (e21 f w) h99 h271
  have h262 := p023f (e22 f w) h0 h229
  Bool.noConfusion (h262.symm.trans (p023t (e23 f w) h51 h131))

lemma node15 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h187 : f 68244 = true) (h224 : f 140388 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h233 := p013f (e7 f w) h51 h74
  have h231 := p123t (e8 f w) h71 h187
  have h212 := p021t (e9 f w) h9 h233
  Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231))

lemma node16 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h51 : f 42384 = true) (h74 : f 169476 = false) (h187 : f 68244 = true) (h190 : f 168996 = true) (h203 : f 100644 = true) (h206 : f 76068 = true) (h223 : f 164964 = true) (h253 : f 148644 = true) (h255 : f 136356 = true) : False :=
  have h72 := p031t (e25 f w) h51 h223
  have h139 := p032t (e11 f w) h51 h255
  have h86 := p031t (e12 f w) h51 h253
  have h112 := p031t (e13 f w) h51 h190
  have h155 := p032t (e13 f w) h51 h190
  branch (f 39012)
    (fun h229 => have h46 := p130f (e17 f w) h72 h229
     have h24 := p130f (e16 f w) h112 h229
     have h129 := p031t (e26 f w) h46 h203
     have h166 := p032t (e15 f w) h24 h206
     have h212 := p123f (e27 f w) h129 h155
     have h233 := p123f (e7 f w) h74 h166
     Bool.noConfusion (h233.symm.trans (p012t (e9 f w) h9 h212)))
    (fun h229 => have h46 := p230t (e17 f w) h187 h229
     have h277 := p023t (e20 f w) h9 h229
     have h261 := p013f (e18 f w) h46 h86
     have h97 := p231f (e14 f w) h139 h277
     have h233 := p032t (e9 f w) h9 h261
     have h166 := p132t (e15 f w) h97 h206
     Bool.noConfusion (h166.symm.trans (p132f (e7 f w) h74 h233)))

lemma node20 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h187 : f 68244 = true) (h224 : f 140388 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h233 := p013f (e7 f w) h51 h74
  have h231 := p123t (e8 f w) h71 h187
  have h212 := p021t (e9 f w) h9 h233
  Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231))

lemma node21 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = true) (h41 : f 156816 = true) (h51 : f 42384 = true) (h74 : f 169476 = false) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h253 : f 148644 = true) (h255 : f 136356 = true) (h271 : f 68004 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h139 := p032t (e11 f w) h51 h255
  have h86 := p031t (e12 f w) h51 h253
  branch (f 67236)
    (fun h277 => have h97 := p231f (e14 f w) h139 h277
     have h166 := p132t (e15 f w) h97 h206
     have h46 := p130t (e28 f w) h97 h271
     have h233 := p123f (e7 f w) h74 h166
     have h261 := p013f (e18 f w) h46 h86
     Bool.noConfusion (h261.symm.trans (p023t (e9 f w) h9 h233)))
    (fun h277 => have h99 := p031t (e19 f w) h41 h277
     have h196 := p031t (e29 f w) h8 h277
     have h231 := p032t (e29 f w) h8 h277
     have h229 := p032t (e20 f w) h9 h277
     have h212 := p021f (e10 f w) h0 h231
     have h264 := p023f (e10 f w) h0 h231
     have h215 := p021f (e22 f w) h0 h229
     have h261 := p013t (e9 f w) h9 h212
     have h132 := p032t (e30 f w) h51 h264
     have h129 := p031t (e31 f w) h41 h215
     have h154 := p032t (e31 f w) h41 h215
     have h47 := p130f (e32 f w) h85 h261
     have h46 := p130f (e18 f w) h86 h261
     have h71 := p021t (e8 f w) h47 h187
     have h152 := p032t (e26 f w) h46 h203
     have h178 := p132f (e6 f w) h71 h224
     have h121 := p231f (e33 f w) h152 h196
     branch (f 42576)
       (fun h33 => have h161 := p012f (e34 f w) h33 h85
        have h240 := p023f (e35 f w) h33 h132
        have h31 := p230t (e36 f w) h161 h215
        have h192 := p021t (e37 f w) h9 h240
        Bool.noConfusion (h192.symm.trans (p013f (e38 f w) h31 h99)))
       (fun h33 => have h200 := p023t (e39 f w) h33 h178
        have h136 := p012t (e40 f w) h33 h121
        have h103 := p231f (e41 f w) h154 h200
        have h28 := p120f (e42 f w) h129 h136
        Bool.noConfusion (h28.symm.trans (p120t (e43 f w) h103 h148))))

lemma node7 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h74 : f 169476 = false) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h206 := p021f (e4 f w) h0 h241
  have h253 := p023f (e4 f w) h0 h241
  branch (f 68004)
    (fun h271 => have h190 := p231f (e5 f w) h243 h271
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h233 := p013f (e7 f w) h51 h74
        have h231 := p123t (e8 f w) h71 h187
        have h212 := p021t (e9 f w) h9 h233
        Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231)))
       (fun h51 => have h139 := p032t (e11 f w) h51 h255
        have h86 := p031t (e12 f w) h51 h253
        have h112 := p031t (e13 f w) h51 h190
        branch (f 67236)
          (fun h277 => node11 f w h9 h74 h86 h112 h139 h187 h206 h277)
          (fun h277 => node12 f w h0 h9 h41 h51 h271 h277)))
    (fun h271 => branch (f 105024)
       (fun h8 => have h190 := p021f (e5 f w) h8 h243
        have h223 := p032f (e24 f w) h8 h276
        branch (f 42384)
          (fun h51 => node15 f w h0 h9 h51 h74 h187 h224)
          (fun h51 => node16 f w h9 h51 h74 h187 h190 h203 h206 h223 h253 h255))
       (fun h8 => branch (f 42384)
          (fun h51 => node20 f w h0 h9 h51 h74 h187 h224)
          (fun h51 => node21 f w h0 h8 h9 h41 h51 h74 h148 h187 h203 h206 h224 h253 h255 h271)))

lemma node26 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h41 : f 156816 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h40 := p230t (e44 f w) h187 h241
  have h75 := p231t (e44 f w) h187 h241
  have h271 := p023t (e45 f w) h9 h241
  have h92 := p031f (e46 f w) h40 h276
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h168 := p012f (e47 f w) h51 h75
     have h47 := p120t (e8 f w) h71 h187
     have h99 := p231t (e48 f w) h168 h203
     Bool.noConfusion (h99.symm.trans (p031f (e21 f w) h47 h271)))
    (fun h51 => have h139 := p032t (e11 f w) h51 h255
     have h131 := p012t (e23 f w) h51 h92
     have h277 := p023f (e14 f w) h40 h139
     have h99 := p231f (e21 f w) h131 h271
     Bool.noConfusion (h99.symm.trans (p031t (e19 f w) h41 h277)))

lemma node33 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h24 : f 172368 = false) (h41 : f 156816 = true) (h46 : f 168336 = false) (h51 : f 42384 = false) (h91 : f 165444 = false) (h166 : f 149652 = true) (h187 : f 68244 = true) (h190 : f 168996 = true) (h191 : f 156708 = true) (h206 : f 76068 = true) (h223 : f 164964 = true) (h229 : f 39012 = false) (h264 : f 135588 = true) : False :=
  have h72 := p031f (e17 f w) h46 h229
  have h112 := p031f (e16 f w) h24 h229
  have h277 := p023f (e20 f w) h9 h229
  have h215 := p021f (e22 f w) h0 h229
  have h180 := p132t (e25 f w) h72 h223
  have h155 := p132t (e13 f w) h112 h190
  have h99 := p031t (e19 f w) h41 h277
  have h129 := p031t (e31 f w) h41 h215
  have h20 := p120f (e49 f w) h99 h180
  have h212 := p123f (e49 f w) h99 h180
  have h40 := p120f (e27 f w) h129 h155
  have h178 := p032t (e50 f w) h20 h215
  have h231 := p132t (e10 f w) h212 h264
  have h139 := p032t (e14 f w) h40 h277
  have h145 := p032f (e51 f w) h24 h231
  have h85 := p021f (e11 f w) h51 h139
  have h92 := p021t (e46 f w) h40 h145
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h200 := p023f (e39 f w) h33 h178
     have h207 := p123t (e52 f w) h81 h187
     have h27 := p230t (e53 f w) h166 h200
     have h25 := p130f (e54 f w) h92 h207
     have h161 := p012f (e55 f w) h27 h91
     Bool.noConfusion (h161.symm.trans (p032t (e56 f w) h25 h206)))
    (fun h33 => have h213 := p013t (e34 f w) h33 h85
     have h172 := p032t (e57 f w) h33 h191
     have h267 := p013f (e58 f w) h0 h213
     have h15 := p120f (e59 f w) h129 h172
     Bool.noConfusion (h15.symm.trans (p230t (e60 f w) h187 h267)))

lemma node39 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h85 : f 166212 = false) (h92 : f 140868 = false) (h151 : f 165972 = true) (h155 : f 139860 = true) (h206 : f 76068 = true) (h215 : f 75300 = false) : False :=
  have h161 := p012f (e34 f w) h33 h85
  have h213 := p013f (e34 f w) h33 h85
  have h25 := p230t (e56 f w) h161 h206
  have h107 := p231t (e63 f w) h151 h213
  have h207 := p013f (e54 f w) h25 h92
  have h67 := p130f (e64 f w) h107 h215
  Bool.noConfusion (h67.symm.trans (p230t (e65 f w) h155 h207))

lemma node40 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h129 : f 23172 = false) (h178 : f 148116 = true) (h191 : f 156708 = true) (h196 : f 168228 = true) (h241 : f 37476 = false) : False :=
  have h200 := p023t (e39 f w) h33 h178
  have h172 := p032t (e57 f w) h33 h191
  have h3 := p120f (e66 f w) h200 h241
  have h257 := p123f (e59 f w) h129 h172
  Bool.noConfusion (h257.symm.trans (p013t (e67 f w) h3 h196))

lemma node36 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h9 : f 92736 = false) (h24 : f 172368 = false) (h41 : f 156816 = true) (h51 : f 42384 = false) (h97 : f 39492 = false) (h148 : f 76308 = true) (h187 : f 68244 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = true) (h229 : f 39012 = true) (h233 : f 139620 = true) (h241 : f 37476 = false) (h276 : f 21156 = false) : False :=
  have h72 := p231t (e17 f w) h187 h229
  have h112 := p231t (e16 f w) h148 h229
  have h180 := p012f (e25 f w) h51 h72
  have h155 := p012f (e13 f w) h51 h112
  branch (f 99876)
    (fun h212 => have h231 := p012f (e10 f w) h0 h212
     have h261 := p013f (e9 f w) h9 h212
     have h47 := p230t (e8 f w) h187 h231
     have h71 := p231t (e8 f w) h187 h231
     have h85 := p231t (e32 f w) h148 h261
     have h178 := p012f (e6 f w) h51 h71
     have h139 := p012f (e11 f w) h51 h85
     branch (f 67236)
       (fun h277 => have h40 := p130f (e14 f w) h97 h277
        have h196 := p031f (e29 f w) h8 h277
        have h75 := p021t (e44 f w) h40 h187
        have h129 := p021t (e27 f w) h40 h155
        have h168 := p012f (e47 f w) h51 h75
        have h232 := p013f (e47 f w) h51 h75
        have h151 := p012f (e61 f w) h47 h129
        have h99 := p231t (e48 f w) h168 h203
        have h215 := p231t (e62 f w) h232 h261
        have h131 := p012f (e21 f w) h47 h99
        have h262 := p013f (e22 f w) h0 h215
        have h92 := p231t (e23 f w) h131 h262
        branch (f 42576)
          (fun h33 => node39 f w h33 h85 h92 h151 h155 h206 h215)
          (fun h33 => node40 f w h33 h129 h178 h191 h196 h241))
       (fun h277 => have h40 := p230t (e14 f w) h139 h277
        have h138 := p032t (e19 f w) h41 h277
        have h145 := p032f (e46 f w) h40 h276
        have h86 := p021f (e12 f w) h51 h138
        Bool.noConfusion (h86.symm.trans (p231t (e18 f w) h145 h261))))
    (fun h212 => have h99 := p231t (e49 f w) h180 h212
     have h40 := p230t (e27 f w) h155 h212
     have h261 := p123t (e9 f w) h212 h233
     have h168 := p012f (e48 f w) h24 h99
     have h75 := p031f (e44 f w) h40 h241
     have h232 := p032f (e62 f w) h8 h261
     Bool.noConfusion (h232.symm.trans (p123t (e47 f w) h75 h168)))

lemma node44 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h47 : f 156048 = false) (h51 : f 42384 = true) (h74 : f 169476 = false) (h85 : f 166212 = false) (h86 : f 141636 = false) (h91 : f 165444 = false) (h114 : f 137604 = false) (h138 : f 168468 = false) (h139 : f 156180 = false) (h178 : f 148116 = false) (h180 : f 135828 = false) (h187 : f 68244 = true) (h190 : f 168996 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = true) (h271 : f 68004 = true) : False :=
  have h261 := p013f (e32 f w) h47 h85
  branch (f 67236)
    (fun h277 => have h40 := p230f (e14 f w) h139 h277
     have h97 := p231f (e14 f w) h139 h277
     have h99 := p231f (e19 f w) h138 h277
     have h75 := p021t (e44 f w) h40 h187
     have h24 := p130t (e15 f w) h97 h206
     have h166 := p132t (e15 f w) h97 h206
     have h46 := p130t (e28 f w) h97 h271
     have h168 := p132t (e48 f w) h99 h203
     have h145 := p012f (e51 f w) h24 h114
     have h233 := p123f (e7 f w) h74 h166
     have h232 := p123f (e47 f w) h75 h168
     have h92 := p021t (e46 f w) h40 h145
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h161 := p012f (e34 f w) h33 h85
        have h207 := p123t (e52 f w) h81 h187
        have h25 := p230t (e56 f w) h161 h206
        Bool.noConfusion (h25.symm.trans (p130f (e54 f w) h92 h207)))
       (fun h33 => have h94 := p031t (e69 f w) h33 h190
        have h144 := p032t (e70 f w) h33 h233
        have h205 := p013f (e71 f w) h24 h94
        have h260 := p023f (e72 f w) h46 h144
        have h28 := p230t (e73 f w) h187 h205
        have h216 := p231t (e74 f w) h232 h260
        have h219 := p013f (e75 f w) h28 h86
        have h263 := p013f (e76 f w) h0 h216
        Bool.noConfusion (h263.symm.trans (p123t (e77 f w) h219 h224))))
    (fun h277 => have h99 := p031t (e19 f w) h41 h277
     have h212 := p123f (e49 f w) h99 h180
     have h131 := p012f (e21 f w) h47 h99
     have h233 := p132t (e9 f w) h212 h261
     have h92 := p021t (e23 f w) h51 h131
     have h166 := p132f (e7 f w) h74 h233
     have h24 := p230t (e15 f w) h166 h206
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h161 := p012f (e34 f w) h33 h85
        have h207 := p123t (e52 f w) h81 h187
        have h25 := p230t (e56 f w) h161 h206
        Bool.noConfusion (h25.symm.trans (p130f (e54 f w) h92 h207)))
       (fun h33 => have h94 := p031t (e69 f w) h33 h190
        have h173 := p032t (e69 f w) h33 h190
        have h205 := p013f (e71 f w) h24 h94
        have h39 := p120f (e78 f w) h91 h173
        have h28 := p230t (e73 f w) h187 h205
        have h175 := p032t (e79 f w) h39 h191
        Bool.noConfusion (h175.symm.trans (p012f (e80 f w) h28 h99))))

lemma node51 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h47 : f 156048 = true) (h74 : f 169476 = false) (h85 : f 166212 = false) (h114 : f 137604 = false) (h148 : f 76308 = true) (h178 : f 148116 = false) (h187 : f 68244 = true) (h190 : f 168996 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = true) : False :=
  have h231 := p023t (e8 f w) h47 h187
  have h261 := p023t (e32 f w) h47 h148
  have h129 := p031t (e61 f w) h47 h206
  have h24 := p130f (e51 f w) h114 h231
  have h215 := p031f (e62 f w) h8 h261
  have h168 := p032t (e48 f w) h24 h203
  have h229 := p023t (e16 f w) h24 h148
  have h262 := p023f (e22 f w) h0 h229
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h161 := p012f (e34 f w) h33 h85
     have h29 := p120t (e52 f w) h81 h187
     have h87 := p231t (e36 f w) h161 h215
     Bool.noConfusion (h87.symm.trans (p021f (e81 f w) h29 h168)))
    (fun h33 => have h173 := p032t (e69 f w) h33 h190
     have h172 := p032t (e57 f w) h33 h191
     have h69 := p120f (e82 f w) h74 h173
     have h14 := p120f (e83 f w) h129 h173
     have h125 := p231f (e84 f w) h172 h261
     have h142 := p032t (e85 f w) h69 h262
     have h250 := p013t (e86 f w) h14 h125
     Bool.noConfusion (h250.symm.trans (p123f (e87 f w) h85 h142)))

lemma node56 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h33 : f 42576 = false) (h85 : f 166212 = false) (h99 : f 27204 = false) (h131 : f 170004 = false) (h215 : f 75300 = true) : False :=
  have h161 := p012f (e34 f w) h33 h85
  have h238 := p023f (e89 f w) h33 h131
  have h31 := p230t (e36 f w) h161 h215
  have h192 := p021t (e90 f w) h8 h238
  Bool.noConfusion (h192.symm.trans (p013f (e38 f w) h31 h99))

lemma node57 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h121 : f 149124 = true) (h129 : f 23172 = false) (h148 : f 76308 = true) (h154 : f 164436 = false) (h178 : f 148116 = true) : False :=
  have h200 := p023t (e39 f w) h33 h178
  have h136 := p012t (e40 f w) h33 h121
  have h103 := p231f (e41 f w) h154 h200
  have h28 := p120f (e42 f w) h129 h136
  Bool.noConfusion (h28.symm.trans (p120t (e43 f w) h103 h148))

lemma node59 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h47 : f 156048 = false) (h71 : f 170244 = false) (h85 : f 166212 = false) (h138 : f 168468 = false) (h139 : f 156180 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) : False :=
  have h231 := p013f (e8 f w) h47 h71
  have h261 := p013f (e32 f w) h47 h85
  have h277 := p023t (e29 f w) h8 h231
  have h232 := p032t (e62 f w) h8 h261
  have h40 := p230f (e14 f w) h139 h277
  have h99 := p231f (e19 f w) h138 h277
  have h75 := p021t (e44 f w) h40 h187
  have h168 := p132t (e48 f w) h99 h203
  Bool.noConfusion (h168.symm.trans (p132f (e47 f w) h75 h232))

lemma node60 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h47 : f 156048 = true) (h86 : f 141636 = false) (h114 : f 137604 = false) (h148 : f 76308 = true) (h178 : f 148116 = false) (h187 : f 68244 = true) (h206 : f 76068 = true) (h223 : f 164964 = false) : False :=
  have h231 := p023t (e8 f w) h47 h187
  have h261 := p023t (e32 f w) h47 h148
  have h24 := p130f (e51 f w) h114 h231
  have h212 := p021f (e10 f w) h0 h231
  have h46 := p130f (e18 f w) h86 h261
  have h97 := p031t (e15 f w) h24 h206
  have h72 := p021t (e17 f w) h46 h187
  have h20 := p120f (e50 f w) h97 h178
  have h180 := p132f (e25 f w) h72 h223
  Bool.noConfusion (h180.symm.trans (p032t (e49 f w) h20 h212))

lemma node30 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = true) (h241 : f 37476 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h191 := p021f (e45 f w) h9 h241
  have h271 := p023f (e45 f w) h9 h241
  have h206 := p021f (e4 f w) h0 h241
  have h253 := p023f (e4 f w) h0 h241
  branch (f 105024)
    (fun h8 => have h190 := p021f (e5 f w) h8 h243
     have h223 := p032f (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h233 := p013f (e7 f w) h51 h74
        have h132 := p012f (e30 f w) h51 h91
        have h264 := p013f (e30 f w) h51 h91
        have h24 := p230t (e15 f w) h166 h206
        have h97 := p231t (e15 f w) h166 h206
        have h46 := p230t (e28 f w) h132 h271
        branch (f 39012)
          (fun h229 => node33 f w h0 h9 h24 h41 h46 h51 h91 h166 h187 h190 h191 h206 h223 h229 h264)
          (fun h229 => node36 f w h0 h8 h9 h24 h41 h51 h97 h148 h187 h191 h203 h206 h229 h233 h241 h276))
       (fun h51 => have h178 := p032t (e6 f w) h51 h224
        have h180 := p032t (e25 f w) h51 h223
        have h85 := p031t (e11 f w) h51 h255
        have h139 := p032t (e11 f w) h51 h255
        have h86 := p031t (e12 f w) h51 h253
        have h138 := p032t (e12 f w) h51 h253
        have h114 := p031t (e68 f w) h51 h191
        branch (f 156048)
          (fun h47 => node44 f w h0 h41 h47 h51 h74 h85 h86 h91 h114 h138 h139 h178 h180 h187 h190 h191 h203 h206 h224 h271)
          (fun h47 => node51 f w h0 h8 h47 h74 h85 h114 h148 h178 h187 h190 h191 h203 h206)))
    (fun h8 => have h190 := p031t (e5 f w) h8 h271
     have h223 := p012t (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h72 := p031f (e25 f w) h51 h223
        have h166 := p012f (e7 f w) h51 h74
        have h155 := p032f (e13 f w) h51 h190
        have h229 := p123t (e17 f w) h72 h187
        have h97 := p231t (e15 f w) h166 h206
        have h277 := p023f (e20 f w) h9 h229
        have h215 := p021f (e22 f w) h0 h229
        have h262 := p023f (e22 f w) h0 h229
        have h99 := p031t (e19 f w) h41 h277
        have h196 := p031t (e29 f w) h8 h277
        have h231 := p032t (e29 f w) h8 h277
        have h129 := p031t (e31 f w) h41 h215
        have h154 := p032t (e31 f w) h41 h215
        have h121 := p031f (e33 f w) h51 h196
        have h212 := p021f (e10 f w) h0 h231
        have h20 := p120t (e88 f w) h121 h148
        have h40 := p230t (e27 f w) h155 h212
        have h178 := p012f (e50 f w) h20 h97
        have h92 := p031f (e46 f w) h40 h276
        have h139 := p012f (e14 f w) h40 h97
        have h131 := p132t (e23 f w) h92 h262
        have h85 := p231t (e11 f w) h139 h255
        branch (f 42576)
          (fun h33 => node56 f w h8 h33 h85 h99 h131 h215)
          (fun h33 => node57 f w h33 h121 h129 h148 h154 h178))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h178 := p032t (e6 f w) h51 h224
        have h85 := p031t (e11 f w) h51 h255
        have h139 := p032t (e11 f w) h51 h255
        have h86 := p031t (e12 f w) h51 h253
        have h138 := p032t (e12 f w) h51 h253
        have h114 := p031t (e68 f w) h51 h191
        branch (f 156048)
          (fun h47 => node59 f w h8 h47 h71 h85 h138 h139 h187 h203)
          (fun h47 => node60 f w h0 h47 h86 h114 h148 h178 h187 h206 h223)))

lemma node61 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h40 := p230t (e44 f w) h187 h241
  have h20 := p230t (e88 f w) h148 h241
  have h121 := p231t (e88 f w) h148 h241
  have h92 := p031f (e46 f w) h40 h276
  have h123 := p031f (e91 f w) h20 h243
  branch (f 42384)
    (fun h51 => have h166 := p012f (e7 f w) h51 h74
     have h152 := p012f (e33 f w) h51 h121
     have h196 := p013f (e33 f w) h51 h121
     have h129 := p231t (e26 f w) h152 h203
     branch (f 67236)
       (fun h277 => have h97 := p031f (e14 f w) h40 h277
        have h197 := p031f (e20 f w) h9 h277
        have h206 := p123t (e15 f w) h97 h166
        have h151 := p132t (e92 f w) h123 h197
        Bool.noConfusion (h151.symm.trans (p132f (e61 f w) h129 h206)))
       (fun h277 => have h138 := p032t (e19 f w) h41 h277
        have h8 := p130t (e29 f w) h196 h277
        have h253 := p023f (e12 f w) h51 h138
        have h206 := p031f (e24 f w) h8 h276
        Bool.noConfusion (h206.symm.trans (p231t (e4 f w) h241 h253))))
    (fun h51 => have h178 := p032t (e6 f w) h51 h224
     have h139 := p032t (e11 f w) h51 h255
     have h262 := p013t (e23 f w) h51 h92
     have h151 := p012t (e92 f w) h51 h123
     have h215 := p023f (e50 f w) h20 h178
     have h277 := p023f (e14 f w) h40 h139
     have h229 := p032f (e22 f w) h0 h262
     have h129 := p031t (e31 f w) h41 h215
     have h99 := p031t (e19 f w) h41 h277
     have h138 := p032t (e19 f w) h41 h277
     have h112 := p231t (e16 f w) h148 h229
     have h155 := p012f (e27 f w) h40 h129
     have h47 := p120f (e61 f w) h129 h151
     have h180 := p012f (e49 f w) h20 h99
     have h190 := p023t (e13 f w) h51 h155
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h94 := p031f (e69 f w) h33 h190
        have h29 := p120t (e52 f w) h81 h187
        have h133 := p012t (e93 f w) h47 h94
        Bool.noConfusion (h133.symm.trans (p012f (e94 f w) h29 h112)))
       (fun h33 => have h82 := p021t (e95 f w) h33 h180
        have h199 := p023t (e95 f w) h33 h180
        have h268 := p123f (e96 f w) h82 h138
        have h5 := p130f (e97 f w) h199 h276
        Bool.noConfusion (h5.symm.trans (p230t (e98 f w) h241 h268))))

lemma node70 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h20 : f 173136 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h206 : f 76068 = true) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h24 := p230t (e15 f w) h166 h206
  have h97 := p231t (e15 f w) h166 h206
  have h229 := p023f (e16 f w) h24 h148
  have h46 := p230t (e17 f w) h187 h229
  have h72 := p231t (e17 f w) h187 h229
  have h132 := p012f (e28 f w) h46 h97
  have h180 := p012f (e25 f w) h51 h72
  have h264 := p123t (e30 f w) h91 h132
  have h212 := p023t (e49 f w) h20 h180
  Bool.noConfusion (h212.symm.trans (p031f (e10 f w) h0 h264))

lemma node71 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h51 : f 42384 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h264 := p013t (e30 f w) h51 h91
  have h47 := p120f (e32 f w) h85 h148
  have h231 := p032f (e10 f w) h0 h264
  Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187))

lemma node73 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h20 : f 173136 = false) (h40 : f 169104 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h75 : f 157188 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h255 : f 136356 = true) : False :=
  branch (f 42384)
    (fun h51 => have h233 := p013f (e7 f w) h51 h74
     have h168 := p012f (e47 f w) h51 h75
     have h24 := p230t (e48 f w) h168 h203
     have h99 := p231t (e48 f w) h168 h203
     have h229 := p023f (e16 f w) h24 h148
     have h180 := p012f (e49 f w) h20 h99
     have h212 := p013f (e49 f w) h20 h99
     have h46 := p230t (e17 f w) h187 h229
     have h72 := p231t (e17 f w) h187 h229
     have h261 := p123t (e9 f w) h212 h233
     have h223 := p013f (e25 f w) h51 h72
     have h47 := p230f (e32 f w) h148 h261
     have h85 := p231f (e32 f w) h148 h261
     have h71 := p021t (e8 f w) h47 h187
     have h231 := p023t (e8 f w) h47 h187
     have h139 := p132t (e11 f w) h85 h255
     have h178 := p012f (e6 f w) h51 h71
     have h264 := p023f (e10 f w) h0 h231
     have h97 := p021f (e14 f w) h40 h139
     have h277 := p023f (e14 f w) h40 h139
     have h132 := p132t (e30 f w) h91 h264
     have h215 := p123t (e50 f w) h97 h178
     have h271 := p023f (e28 f w) h46 h132
     have h8 := p130f (e62 f w) h215 h261
     have h190 := p031t (e5 f w) h8 h271
     have h196 := p031t (e29 f w) h8 h277
     have h152 := p032f (e33 f w) h51 h196
     branch (f 42576)
       (fun h33 => have h94 := p031f (e69 f w) h33 h190
        have h173 := p032f (e69 f w) h33 h190
        have h279 := p013t (e99 f w) h41 h94
        have h77 := p231t (e100 f w) h173 h223
        have h42 := p230f (e101 f w) h139 h279
        have h245 := p013f (e102 f w) h40 h77
        Bool.noConfusion (h245.symm.trans (p023t (e103 f w) h42 h180)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h144 := p032t (e70 f w) h33 h233
        have h58 := p120f (e104 f w) h81 h148
        have h115 := p021f (e105 f w) h24 h144
        Bool.noConfusion (h115.symm.trans (p021t (e106 f w) h58 h152))))
    (fun h51 => have h85 := p031t (e11 f w) h51 h255
     have h264 := p013t (e30 f w) h51 h91
     have h47 := p120f (e32 f w) h85 h148
     have h231 := p032f (e10 f w) h0 h264
     Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187)))

lemma node78 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h20 : f 173136 = true) (h40 : f 169104 = false) (h75 : f 157188 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h241 : f 37476 = true) (h255 : f 136356 = true) : False :=
  have h121 := p031t (e88 f w) h20 h241
  branch (f 42384)
    (fun h51 => have h168 := p012f (e47 f w) h51 h75
     have h152 := p012f (e33 f w) h51 h121
     have h24 := p230t (e48 f w) h168 h203
     have h129 := p231t (e26 f w) h152 h203
     have h229 := p023f (e16 f w) h24 h148
     have h212 := p013f (e27 f w) h40 h129
     have h72 := p231t (e17 f w) h187 h229
     have h180 := p032t (e49 f w) h20 h212
     Bool.noConfusion (h180.symm.trans (p012f (e25 f w) h51 h72)))
    (fun h51 => have h85 := p031t (e11 f w) h51 h255
     have h264 := p013t (e30 f w) h51 h91
     have h47 := p120f (e32 f w) h85 h148
     have h231 := p032f (e10 f w) h0 h264
     Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187)))

lemma node4 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  branch (f 165444)
    (fun h91 => have h148 := p132f (e2 f w) h91 h276
     branch (f 140388)
       (fun h224 => have h9 := p230f (e3 f w) h224 h276
        branch (f 37476)
          (fun h241 => node7 f w h0 h9 h41 h74 h148 h187 h203 h224 h241 h243 h255 h276)
          (fun h241 => node26 f w h9 h41 h187 h203 h224 h241 h255 h276))
       (fun h224 => have h9 := p120t (e3 f w) h203 h224
        branch (f 37476)
          (fun h241 => node30 f w h0 h9 h41 h74 h91 h148 h187 h203 h224 h241 h243 h255 h276)
          (fun h241 => node61 f w h0 h9 h41 h74 h148 h187 h203 h224 h241 h243 h255 h276)))
    (fun h91 => have h148 := p012t (e2 f w) h41 h91
     branch (f 37476)
       (fun h241 => have h20 := p230f (e88 f w) h148 h241
        have h206 := p021f (e4 f w) h0 h241
        branch (f 42384)
          (fun h51 => node70 f w h0 h20 h51 h74 h91 h148 h187 h206)
          (fun h51 => node71 f w h0 h51 h91 h148 h187 h255))
       (fun h241 => have h40 := p230t (e44 f w) h187 h241
        have h75 := p231t (e44 f w) h187 h241
        branch (f 173136)
          (fun h20 => node73 f w h0 h20 h40 h41 h74 h75 h91 h148 h187 h203 h255)
          (fun h20 => node78 f w h0 h20 h40 h75 h91 h148 h187 h203 h241 h255)))

lemma node87 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h51 : f 42384 = false) (h75 : f 157188 = false) (h148 : f 76308 = false) (h187 : f 68244 = true) (h224 : f 140388 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h232 := p013f (e47 f w) h51 h75
  have h47 := p120t (e8 f w) h71 h187
  have h261 := p023t (e62 f w) h8 h232
  Bool.noConfusion (h261.symm.trans (p023f (e32 f w) h47 h148))

lemma node88 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h51 : f 42384 = true) (h75 : f 157188 = false) (h148 : f 76308 = false) (h190 : f 168996 = true) (h203 : f 100644 = true) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h112 := p031t (e13 f w) h51 h190
  have h261 := p123f (e32 f w) h85 h148
  have h24 := p120f (e16 f w) h112 h148
  have h232 := p032t (e62 f w) h8 h261
  have h168 := p032t (e48 f w) h24 h203
  Bool.noConfusion (h168.symm.trans (p132f (e47 f w) h75 h232))

lemma node97 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h85 : f 166212 = false) (h97 : f 39492 = true) (h154 : f 164436 = false) (h191 : f 156708 = false) (h277 : f 67236 = true) : False :=
  have h161 := p012f (e34 f w) h33 h85
  have h172 := p032f (e57 f w) h33 h191
  have h115 := p231t (e107 f w) h161 h277
  have h192 := p123t (e108 f w) h97 h172
  Bool.noConfusion (h192.symm.trans (p123f (e109 f w) h115 h154))

lemma node98 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h139 : f 156180 = false) (h145 : f 100884 = true) (h154 : f 164436 = false) (h178 : f 148116 = true) (h206 : f 76068 = false) (h264 : f 135588 = true) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h200 := p023t (e39 f w) h33 h178
  have h188 := p132f (e110 f w) h81 h206
  have h103 := p231f (e41 f w) h154 h200
  have h102 := p231t (e111 f w) h188 h264
  have h237 := p123t (e112 f w) h103 h145
  Bool.noConfusion (h237.symm.trans (p123f (e113 f w) h102 h139))

lemma node90 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h40 : f 169104 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h75 : f 157188 = false) (h148 : f 76308 = false) (h187 : f 68244 = true) (h191 : f 156708 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h271 : f 68004 = true) : False :=
  have h253 := p013f (e4 f w) h0 h206
  branch (f 105024)
    (fun h8 => have h190 := p021f (e5 f w) h8 h243
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h154 := p032f (e68 f w) h51 h191
        have h47 := p120t (e8 f w) h71 h187
        have h129 := p021t (e31 f w) h41 h154
        Bool.noConfusion (h129.symm.trans (p031f (e61 f w) h47 h206)))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h139 := p032t (e11 f w) h51 h255
        have h112 := p031t (e13 f w) h51 h190
        have h155 := p032t (e13 f w) h51 h190
        have h261 := p123f (e32 f w) h85 h148
        have h97 := p021f (e14 f w) h40 h139
        have h24 := p120f (e16 f w) h112 h148
        have h212 := p023f (e27 f w) h40 h155
        have h166 := p012t (e15 f w) h24 h97
        have h233 := p132t (e9 f w) h212 h261
        Bool.noConfusion (h233.symm.trans (p123f (e7 f w) h74 h166))))
    (fun h8 => branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h232 := p013f (e47 f w) h51 h75
        have h47 := p120t (e8 f w) h71 h187
        have h261 := p023t (e62 f w) h8 h232
        Bool.noConfusion (h261.symm.trans (p023f (e32 f w) h47 h148)))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h139 := p032t (e11 f w) h51 h255
        have h86 := p031t (e12 f w) h51 h253
        have h47 := p120f (e32 f w) h85 h148
        have h261 := p123f (e32 f w) h85 h148
        have h97 := p021f (e14 f w) h40 h139
        have h277 := p023f (e14 f w) h40 h139
        have h71 := p021t (e8 f w) h47 h187
        have h231 := p023t (e8 f w) h47 h187
        have h232 := p032t (e62 f w) h8 h261
        have h46 := p130t (e28 f w) h97 h271
        have h178 := p132f (e6 f w) h71 h224
        have h264 := p023f (e10 f w) h0 h231
        have h168 := p132f (e47 f w) h75 h232
        have h145 := p012f (e18 f w) h46 h86
        have h24 := p230t (e48 f w) h168 h203
        have h114 := p031f (e51 f w) h24 h231
        have h154 := p012t (e68 f w) h51 h114
        branch (f 42576)
          (fun h33 => node97 f w h33 h85 h97 h154 h191 h277)
          (fun h33 => node98 f w h33 h139 h145 h154 h178 h206 h264)))

lemma node99 (f : Nat → Bool) (w : Law f) (h40 : f 169104 = false) (h41 : f 156816 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h253 := p123t (e4 f w) h206 h241
  have h8 := p130t (e24 f w) h206 h276
  have h190 := p021f (e5 f w) h8 h243
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h138 := p032f (e12 f w) h51 h253
     have h231 := p123t (e8 f w) h71 h187
     have h277 := p023t (e19 f w) h41 h138
     Bool.noConfusion (h277.symm.trans (p023f (e29 f w) h8 h231)))
    (fun h51 => have h85 := p031t (e11 f w) h51 h255
     have h155 := p032t (e13 f w) h51 h190
     have h47 := p120f (e32 f w) h85 h148
     have h129 := p021f (e27 f w) h40 h155
     Bool.noConfusion (h129.symm.trans (p031t (e61 f w) h47 h206)))

lemma node81 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h148 := p032t (e2 f w) h41 h276
  have h224 := p132t (e3 f w) h203 h276
  branch (f 37476)
    (fun h241 => have h20 := p230f (e88 f w) h148 h241
     have h121 := p231f (e88 f w) h148 h241
     have h206 := p021f (e4 f w) h0 h241
     have h8 := p130t (e24 f w) h206 h276
     have h223 := p132t (e24 f w) h206 h276
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h180 := p032f (e25 f w) h51 h223
        have h231 := p123t (e8 f w) h71 h187
        have h212 := p023t (e49 f w) h20 h180
        Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231)))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h196 := p013t (e33 f w) h51 h121
        have h47 := p120f (e32 f w) h85 h148
        have h231 := p012f (e29 f w) h8 h196
        Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187))))
    (fun h241 => have h40 := p230t (e44 f w) h187 h241
     have h75 := p231t (e44 f w) h187 h241
     branch (f 68004)
       (fun h271 => have h8 := p230f (e5 f w) h243 h271
        have h190 := p231f (e5 f w) h243 h271
        branch (f 42384)
          (fun h51 => node87 f w h8 h51 h75 h148 h187 h224)
          (fun h51 => node88 f w h8 h51 h75 h148 h190 h203 h255))
       (fun h271 => have h191 := p231t (e45 f w) h241 h271
        branch (f 76068)
          (fun h206 => node90 f w h0 h40 h41 h74 h75 h148 h187 h191 h203 h206 h224 h243 h255 h271)
          (fun h206 => node99 f w h40 h41 h148 h187 h206 h224 h241 h243 h255 h276)))

lemma node109 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h33 : f 42576 = false) (h86 : f 141636 = false) (h97 : f 39492 = false) (h132 : f 157716 = false) (h212 : f 99876 = true) : False :=
  have h160 := p012f (e114 f w) h33 h86
  have h240 := p023f (e35 f w) h33 h132
  have h32 := p230t (e115 f w) h160 h212
  have h192 := p021t (e37 f w) h9 h240
  Bool.noConfusion (h192.symm.trans (p013f (e108 f w) h32 h97))

lemma node110 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h92 : f 140868 = false) (h123 : f 136836 = true) (h178 : f 148116 = true) (h206 : f 76068 = true) (h261 : f 22692 = false) : False :=
  have h200 := p023t (e39 f w) h33 h178
  have h135 := p012t (e116 f w) h33 h123
  have h1 := p130f (e117 f w) h200 h261
  have h250 := p123f (e118 f w) h92 h135
  Bool.noConfusion (h250.symm.trans (p013t (e119 f w) h1 h206))

lemma node106 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = false) (h91 : f 165444 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) : False :=
  have h206 := p021f (e4 f w) h0 h241
  have h253 := p023f (e4 f w) h0 h241
  branch (f 105024)
    (fun h8 => have h190 := p021f (e5 f w) h8 h243
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h178 := p032f (e6 f w) h51 h224
        have h47 := p120t (e8 f w) h71 h187
        have h231 := p123t (e8 f w) h71 h187
        have h277 := p023f (e29 f w) h8 h231
        have h212 := p021f (e10 f w) h0 h231
        have h264 := p023f (e10 f w) h0 h231
        have h197 := p031t (e20 f w) h9 h277
        have h229 := p032t (e20 f w) h9 h277
        have h261 := p013t (e9 f w) h9 h212
        have h132 := p132t (e30 f w) h91 h264
        have h123 := p031f (e92 f w) h51 h197
        have h215 := p021f (e22 f w) h0 h229
        have h85 := p031f (e32 f w) h47 h261
        have h20 := p230t (e50 f w) h178 h215
        have h97 := p231t (e50 f w) h178 h215
        have h139 := p132t (e11 f w) h85 h255
        have h145 := p032f (e91 f w) h20 h243
        have h46 := p120f (e28 f w) h97 h132
        have h40 := p120f (e14 f w) h97 h139
        have h86 := p021t (e18 f w) h46 h145
        have h92 := p021t (e46 f w) h40 h145
        branch (f 42576)
          (fun h33 => node109 f w h9 h33 h86 h97 h132 h212)
          (fun h33 => node110 f w h33 h92 h123 h178 h206 h261))
       (fun h51 => have h138 := p032t (e12 f w) h51 h253
        have h112 := p031t (e13 f w) h51 h190
        have h99 := p021f (e19 f w) h41 h138
        have h277 := p023f (e19 f w) h41 h138
        have h24 := p130t (e48 f w) h99 h203
        have h229 := p032t (e20 f w) h9 h277
        Bool.noConfusion (h229.symm.trans (p013f (e16 f w) h24 h112))))
    (fun h8 => have h223 := p012t (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h178 := p032f (e6 f w) h51 h224
        have h72 := p031f (e25 f w) h51 h223
        have h231 := p123t (e8 f w) h71 h187
        have h46 := p120t (e17 f w) h72 h187
        have h229 := p123t (e17 f w) h72 h187
        have h264 := p023f (e10 f w) h0 h231
        have h215 := p021f (e22 f w) h0 h229
        have h132 := p132t (e30 f w) h91 h264
        have h97 := p231t (e50 f w) h178 h215
        Bool.noConfusion (h97.symm.trans (p021f (e28 f w) h46 h132)))
       (fun h51 => have h138 := p032t (e12 f w) h51 h253
        have h264 := p013t (e30 f w) h51 h91
        have h277 := p023f (e19 f w) h41 h138
        have h231 := p032f (e10 f w) h0 h264
        Bool.noConfusion (h231.symm.trans (p032t (e29 f w) h8 h277))))

lemma node115 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h91 : f 165444 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) : False :=
  have h40 := p230t (e44 f w) h187 h241
  have h75 := p231t (e44 f w) h187 h241
  have h271 := p023t (e45 f w) h9 h241
  have h8 := p230f (e5 f w) h243 h271
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h168 := p012f (e47 f w) h51 h75
     have h47 := p120t (e8 f w) h71 h187
     have h99 := p231t (e48 f w) h168 h203
     Bool.noConfusion (h99.symm.trans (p031f (e21 f w) h47 h271)))
    (fun h51 => have h139 := p032t (e11 f w) h51 h255
     have h264 := p013t (e30 f w) h51 h91
     have h277 := p023f (e14 f w) h40 h139
     have h231 := p032f (e10 f w) h0 h264
     Bool.noConfusion (h231.symm.trans (p032t (e29 f w) h8 h277)))

lemma node122 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h148 : f 76308 = true) (h174 : f 41364 = false) (h190 : f 168996 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h227 : f 100452 = false) (h243 : f 25188 = false) (h253 : f 148644 = true) (h276 : f 21156 = false) : False :=
  have h68 := p230f (e120 f w) h174 h227
  have h4 := p230f (e121 f w) h227 h276
  have h267 := p023f (e58 f w) h0 h227
  have h100 := p031t (e122 f w) h68 h203
  have h156 := p032t (e122 f w) h68 h203
  have h265 := p013t (e123 f w) h4 h191
  have h218 := p031t (e124 f w) h4 h253
  have h234 := p032t (e124 f w) h4 h253
  have h61 := p230t (e125 f w) h148 h267
  have h230 := p032f (e126 f w) h0 h265
  have h121 := p231f (e127 f w) h156 h218
  have h32 := p130f (e128 f w) h100 h234
  have h70 := p031f (e129 f w) h61 h243
  have h20 := p120t (e88 f w) h121 h148
  have h95 := p031t (e130 f w) h32 h190
  have h183 := p132t (e131 f w) h70 h230
  Bool.noConfusion (h183.symm.trans (p012f (e132 f w) h20 h95))

lemma node123 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h174 : f 41364 = false) (h187 : f 68244 = true) (h191 : f 156708 = true) (h206 : f 76068 = true) (h223 : f 164964 = true) (h224 : f 140388 = true) (h227 : f 100452 = true) (h241 : f 37476 = false) (h243 : f 25188 = false) (h253 : f 148644 = true) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h68 := p130t (e120 f w) h74 h227
  have h73 := p031f (e133 f w) h68 h241
  have h163 := p032f (e133 f w) h68 h241
  have h49 := p130t (e134 f w) h73 h224
  have h50 := p130t (e135 f w) h73 h223
  have h181 := p132t (e135 f w) h73 h223
  have h79 := p021f (e136 f w) h41 h181
  have h61 := p130t (e137 f w) h79 h224
  have h70 := p031f (e129 f w) h61 h243
  have h170 := p032f (e129 f w) h61 h243
  branch (f 41316)
    (fun h234 => have h167 := p032f (e138 f w) h50 h234
     have h75 := p031f (e139 f w) h49 h234
     have h213 := p021f (e140 f w) h8 h234
     have h40 := p120t (e44 f w) h75 h187
     have h267 := p123t (e58 f w) h213 h227
     have h145 := p032f (e46 f w) h40 h276
     have h80 := p031f (e125 f w) h61 h267
     have h35 := p130t (e141 f w) h80 h206
     have h265 := p123t (e142 f w) h80 h145
     have h142 := p032f (e143 f w) h35 h234
     have h116 := p031f (e144 f w) h35 h243
     have h83 := p031f (e145 f w) h68 h265
     have h10 := p130t (e146 f w) h116 h253
     have h18 := p120t (e147 f w) h116 h163
     have h156 := p132t (e148 f w) h116 h191
     have h67 := p120t (e149 f w) h83 h142
     have h184 := p032f (e150 f w) h18 h265
     have h128 := p021f (e151 f w) h40 h156
     have h44 := p120t (e152 f w) h79 h184
     have h217 := p023f (e153 f w) h44 h156
     branch (f 137604)
       (fun h114 => have h179 := p012f (e154 f w) h10 h114
        have h258 := p013f (e154 f w) h10 h114
        have h229 := p123t (e155 f w) h70 h179
        have h172 := p132t (e156 f w) h128 h258
        Bool.noConfusion (h172.symm.trans (p032f (e157 f w) h68 h229)))
       (fun h114 => have h231 := p123t (e51 f w) h114 h145
        have h153 := p132t (e158 f w) h114 h217
        have h173 := p032f (e159 f w) h67 h231
        have h107 := p021f (e64 f w) h67 h153
        have h226 := p123t (e82 f w) h74 h173
        have h279 := p123t (e160 f w) h107 h167
        Bool.noConfusion (h279.symm.trans (p023f (e161 f w) h8 h226))))
    (fun h234 => have h75 := p231t (e139 f w) h170 h234
     have h217 := p231t (e162 f w) h234 h255
     have h247 := p123f (e163 f w) h75 h181
     have h67 := p120f (e164 f w) h75 h174
     have h44 := p130t (e165 f w) h74 h247
     have h156 := p032t (e166 f w) h67 h206
     Bool.noConfusion (h156.symm.trans (p032f (e153 f w) h44 h217)))

lemma node119 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = true) (h241 : f 37476 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h191 := p021f (e45 f w) h9 h241
  have h271 := p023f (e45 f w) h9 h241
  have h206 := p021f (e4 f w) h0 h241
  have h253 := p023f (e4 f w) h0 h241
  branch (f 105024)
    (fun h8 => have h190 := p021f (e5 f w) h8 h243
     have h223 := p032f (e24 f w) h8 h276
     branch (f 41364)
       (fun h174 => branch (f 100452)
          (fun h227 => node122 f w h0 h148 h174 h190 h191 h203 h227 h243 h253 h276)
          (fun h227 => node123 f w h8 h41 h74 h174 h187 h191 h206 h223 h224 h227 h241 h243 h253 h255 h276))
       (fun h174 => have h68 := p120t (e120 f w) h74 h174
        have h79 := p231t (e137 f w) h174 h224
        have h73 := p031f (e133 f w) h68 h241
        have h181 := p012f (e136 f w) h41 h79
        Bool.noConfusion (h181.symm.trans (p132t (e135 f w) h73 h223))))
    (fun h8 => have h190 := p031t (e5 f w) h8 h271
     have h223 := p012t (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h72 := p031f (e25 f w) h51 h223
        have h112 := p031f (e13 f w) h51 h190
        have h229 := p123t (e17 f w) h72 h187
        have h24 := p120t (e16 f w) h112 h148
        have h277 := p023f (e20 f w) h9 h229
        have h196 := p031t (e29 f w) h8 h277
        have h231 := p032t (e29 f w) h8 h277
        have h152 := p032f (e33 f w) h51 h196
        have h114 := p031f (e51 f w) h24 h231
        have h129 := p231t (e26 f w) h152 h203
        have h154 := p132t (e68 f w) h114 h191
        Bool.noConfusion (h154.symm.trans (p012f (e31 f w) h41 h129)))
       (fun h51 => have h233 := p013t (e7 f w) h51 h74
        have h154 := p032t (e68 f w) h51 h191
        have h261 := p023f (e9 f w) h9 h233
        have h215 := p023f (e31 f w) h41 h154
        Bool.noConfusion (h215.symm.trans (p031t (e62 f w) h8 h261))))

lemma node132 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = false) (h276 : f 21156 = false) : False :=
  have h40 := p230t (e44 f w) h187 h241
  have h75 := p231t (e44 f w) h187 h241
  have h20 := p230t (e88 f w) h148 h241
  have h121 := p231t (e88 f w) h148 h241
  have h92 := p031f (e46 f w) h40 h276
  branch (f 42384)
    (fun h51 => have h168 := p012f (e47 f w) h51 h75
     have h152 := p012f (e33 f w) h51 h121
     have h196 := p013f (e33 f w) h51 h121
     have h24 := p230t (e48 f w) h168 h203
     have h99 := p231t (e48 f w) h168 h203
     have h46 := p230t (e26 f w) h152 h203
     have h129 := p231t (e26 f w) h152 h203
     have h180 := p012f (e49 f w) h20 h99
     have h277 := p013f (e19 f w) h41 h99
     have h155 := p012f (e27 f w) h40 h129
     have h215 := p013f (e31 f w) h41 h129
     have h8 := p130t (e29 f w) h196 h277
     have h231 := p132t (e29 f w) h196 h277
     have h190 := p021f (e5 f w) h8 h243
     have h264 := p023f (e10 f w) h0 h231
     have h112 := p231t (e13 f w) h155 h190
     have h132 := p132t (e30 f w) h91 h264
     have h229 := p013f (e16 f w) h24 h112
     have h97 := p021f (e28 f w) h46 h132
     have h262 := p123t (e22 f w) h215 h229
     have h178 := p132t (e50 f w) h97 h215
     have h131 := p032f (e23 f w) h51 h262
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h109 := p021f (e35 f w) h33 h132
        have h29 := p120t (e52 f w) h81 h187
        have h133 := p132t (e167 f w) h109 h241
        Bool.noConfusion (h133.symm.trans (p012f (e94 f w) h29 h112)))
       (fun h33 => have h199 := p023t (e95 f w) h33 h180
        have h238 := p023t (e89 f w) h33 h131
        have h3 := p120f (e168 f w) h199 h243
        have h257 := p023f (e169 f w) h0 h238
        Bool.noConfusion (h257.symm.trans (p013t (e67 f w) h3 h196))))
    (fun h51 => have h178 := p032t (e6 f w) h51 h224
     have h233 := p013t (e7 f w) h51 h74
     have h131 := p012t (e23 f w) h51 h92
     have h215 := p023f (e50 f w) h20 h178
     have h261 := p023f (e9 f w) h9 h233
     have h47 := p230t (e32 f w) h148 h261
     have h232 := p132t (e62 f w) h215 h261
     have h99 := p021f (e21 f w) h47 h131
     have h168 := p132f (e47 f w) h75 h232
     Bool.noConfusion (h168.symm.trans (p132t (e48 f w) h99 h203)))

lemma node139 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h271 := p023f (e45 f w) h9 h241
  have h206 := p021f (e4 f w) h0 h241
  have h253 := p023f (e4 f w) h0 h241
  have h8 := p130t (e24 f w) h206 h276
  have h223 := p132t (e24 f w) h206 h276
  have h190 := p021f (e5 f w) h8 h243
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h178 := p032f (e6 f w) h51 h224
     have h72 := p031f (e25 f w) h51 h223
     have h180 := p032f (e25 f w) h51 h223
     have h132 := p012f (e30 f w) h51 h91
     have h47 := p120t (e8 f w) h71 h187
     have h231 := p123t (e8 f w) h71 h187
     have h46 := p120t (e17 f w) h72 h187
     have h97 := p231t (e28 f w) h132 h271
     have h196 := p021f (e29 f w) h8 h231
     have h212 := p021f (e10 f w) h0 h231
     have h20 := p230t (e49 f w) h180 h212
     have h99 := p231t (e49 f w) h180 h212
     have h145 := p032f (e91 f w) h20 h243
     have h138 := p012f (e19 f w) h41 h99
     have h131 := p012f (e21 f w) h47 h99
     have h40 := p230t (e46 f w) h145 h276
     have h86 := p231t (e12 f w) h138 h253
     have h139 := p012f (e14 f w) h40 h97
     have h261 := p013f (e18 f w) h46 h86
     have h85 := p231t (e11 f w) h139 h255
     have h233 := p132t (e9 f w) h212 h261
     branch (f 42576)
       (fun h33 => have h161 := p012f (e34 f w) h33 h85
        have h100 := p031f (e70 f w) h33 h233
        have h244 := p123t (e170 f w) h71 h161
        have h183 := p132t (e171 f w) h100 h271
        Bool.noConfusion (h183.symm.trans (p032f (e172 f w) h40 h244)))
       (fun h33 => have h200 := p023t (e39 f w) h33 h178
        have h238 := p023t (e89 f w) h33 h131
        have h3 := p120f (e66 f w) h200 h241
        have h257 := p023f (e169 f w) h0 h238
        Bool.noConfusion (h257.symm.trans (p013t (e67 f w) h3 h196))))
    (fun h51 => have h233 := p013t (e7 f w) h51 h74
     have h138 := p032t (e12 f w) h51 h253
     have h112 := p031t (e13 f w) h51 h190
     have h212 := p021f (e9 f w) h9 h233
     have h99 := p021f (e19 f w) h41 h138
     have h180 := p132t (e49 f w) h99 h212
     have h24 := p130t (e48 f w) h99 h203
     have h72 := p231f (e25 f w) h180 h223
     have h229 := p013f (e16 f w) h24 h112
     Bool.noConfusion (h229.symm.trans (p123t (e17 f w) h72 h187)))

lemma node144 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h40 := p230t (e44 f w) h187 h241
  have h20 := p230t (e88 f w) h148 h241
  have h121 := p231t (e88 f w) h148 h241
  have h123 := p031f (e91 f w) h20 h243
  have h145 := p032f (e91 f w) h20 h243
  have h92 := p231t (e46 f w) h145 h276
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h262 := p013f (e23 f w) h51 h92
     have h152 := p012f (e33 f w) h51 h121
     have h47 := p120t (e8 f w) h71 h187
     have h129 := p231t (e26 f w) h152 h203
     have h215 := p013f (e31 f w) h41 h129
     have h151 := p012f (e61 f w) h47 h129
     have h229 := p132t (e22 f w) h215 h262
     have h197 := p123t (e92 f w) h123 h151
     Bool.noConfusion (h197.symm.trans (p021f (e20 f w) h9 h229)))
    (fun h51 => have h233 := p013t (e7 f w) h51 h74
     have h85 := p031t (e11 f w) h51 h255
     have h139 := p032t (e11 f w) h51 h255
     have h151 := p012t (e92 f w) h51 h123
     have h197 := p013t (e92 f w) h51 h123
     have h261 := p023f (e9 f w) h9 h233
     have h97 := p021f (e14 f w) h40 h139
     have h277 := p023f (e14 f w) h40 h139
     have h229 := p012f (e20 f w) h9 h197
     have h47 := p230t (e32 f w) h148 h261
     have h86 := p231t (e18 f w) h145 h261
     have h72 := p231t (e17 f w) h187 h229
     have h129 := p021f (e61 f w) h47 h151
     have h206 := p023f (e61 f w) h47 h151
     have h152 := p132t (e26 f w) h129 h203
     have h253 := p123t (e4 f w) h206 h241
     have h8 := p130t (e24 f w) h206 h276
     have h223 := p132t (e24 f w) h206 h276
     have h196 := p123f (e33 f w) h121 h152
     have h138 := p132f (e12 f w) h86 h253
     have h271 := p023f (e5 f w) h8 h243
     have h180 := p132f (e25 f w) h72 h223
     have h231 := p132t (e29 f w) h196 h277
     have h99 := p231t (e19 f w) h138 h277
     have h132 := p132t (e28 f w) h97 h271
     have h71 := p031f (e8 f w) h47 h231
     have h131 := p012f (e21 f w) h47 h99
     have h178 := p012t (e6 f w) h51 h71
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h109 := p021f (e35 f w) h33 h132
        have h29 := p120t (e52 f w) h81 h187
        have h170 := p132t (e173 f w) h109 h276
        Bool.noConfusion (h170.symm.trans (p012f (e174 f w) h29 h85)))
       (fun h33 => have h199 := p023t (e95 f w) h33 h180
        have h238 := p023t (e89 f w) h33 h131
        have h3 := p120f (e168 f w) h199 h243
        have h257 := p023f (e169 f w) h0 h238
        Bool.noConfusion (h257.symm.trans (p013t (e67 f w) h3 h196))))

lemma node150 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h276 : f 21156 = true) : False :=
  have h20 := p230f (e88 f w) h148 h241
  have h206 := p021f (e4 f w) h0 h241
  have h253 := p023f (e4 f w) h0 h241
  have h223 := p132t (e24 f w) h206 h276
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h180 := p032f (e25 f w) h51 h223
     have h231 := p123t (e8 f w) h71 h187
     have h212 := p023t (e49 f w) h20 h180
     Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231)))
    (fun h51 => have h233 := p013t (e7 f w) h51 h74
     have h138 := p032t (e12 f w) h51 h253
     have h212 := p021f (e9 f w) h9 h233
     have h99 := p021f (e19 f w) h41 h138
     Bool.noConfusion (h99.symm.trans (p031t (e49 f w) h20 h212)))

lemma node159 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h51 : f 42384 = false) (h75 : f 157188 = false) (h148 : f 76308 = false) (h187 : f 68244 = true) (h191 : f 156708 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h255 : f 136356 = true) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h178 := p032f (e6 f w) h51 h224
  have h168 := p012f (e47 f w) h51 h75
  have h47 := p120t (e8 f w) h71 h187
  have h231 := p123t (e8 f w) h71 h187
  have h24 := p230t (e48 f w) h168 h203
  have h99 := p231t (e48 f w) h168 h203
  have h85 := p021f (e32 f w) h47 h148
  have h261 := p023f (e32 f w) h47 h148
  have h129 := p031f (e61 f w) h47 h206
  have h212 := p021f (e10 f w) h0 h231
  have h145 := p032f (e51 f w) h24 h231
  have h131 := p012f (e21 f w) h47 h99
  have h139 := p132t (e11 f w) h85 h255
  have h86 := p231t (e18 f w) h145 h261
  branch (f 42576)
    (fun h33 => have h160 := p012f (e114 f w) h33 h86
     have h172 := p032f (e57 f w) h33 h191
     have h87 := p231t (e115 f w) h160 h212
     have h257 := p123t (e59 f w) h129 h172
     Bool.noConfusion (h257.symm.trans (p123f (e175 f w) h87 h139)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h238 := p023t (e89 f w) h33 h131
     have h30 := p130f (e110 f w) h81 h206
     have h189 := p032f (e176 f w) h41 h238
     Bool.noConfusion (h189.symm.trans (p032t (e177 f w) h30 h203)))

lemma node162 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h253 : f 148644 = true) : False :=
  have h166 := p012t (e7 f w) h51 h74
  have h138 := p032t (e12 f w) h51 h253
  have h24 := p230f (e15 f w) h166 h206
  have h99 := p021f (e19 f w) h41 h138
  Bool.noConfusion (h99.symm.trans (p031t (e48 f w) h24 h203))

lemma node164 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h75 : f 157188 = false) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h223 : f 164964 = false) : False :=
  have h72 := p031f (e25 f w) h51 h223
  have h168 := p012f (e47 f w) h51 h75
  have h229 := p123t (e17 f w) h72 h187
  have h24 := p230t (e48 f w) h168 h203
  Bool.noConfusion (h24.symm.trans (p230f (e16 f w) h148 h229))

lemma node165 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h51 : f 42384 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h264 := p013t (e30 f w) h51 h91
  have h47 := p120f (e32 f w) h85 h148
  have h231 := p032f (e10 f w) h0 h264
  Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187))

lemma node153 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h75 := p231t (e44 f w) h187 h241
  branch (f 68004)
    (fun h271 => have h8 := p230f (e5 f w) h243 h271
     have h206 := p031t (e24 f w) h8 h276
     have h253 := p013f (e4 f w) h0 h206
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h232 := p013f (e47 f w) h51 h75
        have h47 := p120t (e8 f w) h71 h187
        have h261 := p023t (e62 f w) h8 h232
        Bool.noConfusion (h261.symm.trans (p023f (e32 f w) h47 h148)))
       (fun h51 => have h166 := p012t (e7 f w) h51 h74
        have h138 := p032t (e12 f w) h51 h253
        have h24 := p230f (e15 f w) h166 h206
        have h99 := p021f (e19 f w) h41 h138
        Bool.noConfusion (h99.symm.trans (p031t (e48 f w) h24 h203))))
    (fun h271 => have h191 := p231t (e45 f w) h241 h271
     branch (f 76068)
       (fun h206 => have h253 := p013f (e4 f w) h0 h206
        branch (f 42384)
          (fun h51 => node159 f w h0 h41 h51 h75 h148 h187 h191 h203 h206 h224 h255)
          (fun h51 => node162 f w h41 h51 h74 h203 h206 h253))
       (fun h206 => have h223 := p132t (e24 f w) h206 h276
        branch (f 42384)
          (fun h51 => node164 f w h51 h75 h148 h187 h203 h223)
          (fun h51 => node165 f w h0 h51 h91 h148 h187 h255)))

lemma node103 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h203 : f 100644 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) : False :=
  have h187 := p032f (e1 f w) h41 h243
  branch (f 21156)
    (fun h276 => have h91 := p031f (e2 f w) h41 h276
     have h148 := p032f (e2 f w) h41 h276
     branch (f 140388)
       (fun h224 => have h9 := p230f (e3 f w) h224 h276
        branch (f 37476)
          (fun h241 => node106 f w h0 h9 h41 h91 h187 h203 h224 h241 h243 h255)
          (fun h241 => node115 f w h0 h9 h91 h187 h203 h224 h241 h243 h255))
       (fun h224 => have h9 := p120t (e3 f w) h203 h224
        branch (f 37476)
          (fun h241 => node119 f w h0 h9 h41 h74 h148 h187 h203 h224 h241 h243 h255 h276)
          (fun h241 => node132 f w h0 h9 h41 h74 h91 h148 h187 h203 h224 h241 h243 h276)))
    (fun h276 => have h9 := p130t (e3 f w) h203 h276
     have h224 := p132t (e3 f w) h203 h276
     branch (f 165444)
       (fun h91 => have h148 := p012f (e2 f w) h41 h91
        branch (f 37476)
          (fun h241 => node139 f w h0 h9 h41 h74 h91 h187 h203 h224 h241 h243 h255 h276)
          (fun h241 => node144 f w h0 h9 h41 h74 h148 h187 h203 h224 h241 h243 h255 h276))
       (fun h91 => have h148 := p132t (e2 f w) h91 h276
        branch (f 37476)
          (fun h241 => node150 f w h0 h9 h41 h74 h148 h187 h224 h241 h276)
          (fun h241 => node153 f w h0 h41 h74 h91 h148 h187 h203 h224 h241 h243 h255 h276)))

lemma node172 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h40 : f 169104 = true) (h41 : f 156816 = true) (h51 : f 42384 = false) (h75 : f 157188 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h223 : f 164964 = false) (h224 : f 140388 = false) (h243 : f 25188 = false) (h271 : f 68004 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h178 := p032f (e6 f w) h51 h224
  have h72 := p031f (e25 f w) h51 h223
  branch (f 168336)
    (fun h46 => have h229 := p023f (e17 f w) h46 h187
     have h97 := p031f (e28 f w) h46 h271
     have h112 := p231t (e16 f w) h148 h229
     have h20 := p120t (e50 f w) h97 h178
     have h215 := p123t (e50 f w) h97 h178
     have h139 := p012t (e14 f w) h40 h97
     have h155 := p012f (e13 f w) h51 h112
     have h262 := p013f (e22 f w) h0 h215
     have h212 := p023t (e27 f w) h40 h155
     have h99 := p031f (e49 f w) h20 h212
     have h138 := p012t (e19 f w) h41 h99
     branch (f 168036)
       (fun h220 => have h142 := p132f (e178 f w) h112 h220
        have h2 := p230f (e179 f w) h220 h271
        have h81 := p231t (e85 f w) h142 h262
        have h268 := p023t (e180 f w) h2 h229
        Bool.noConfusion (h268.symm.trans (p123f (e181 f w) h81 h139)))
       (fun h220 => have h184 := p132t (e182 f w) h72 h220
        have h278 := p123t (e183 f w) h206 h220
        have h78 := p231f (e184 f w) h184 h243
        have h42 := p230f (e185 f w) h138 h278
        Bool.noConfusion (h42.symm.trans (p120t (e186 f w) h78 h178))))
    (fun h46 => have h229 := p013t (e17 f w) h46 h72
     have h152 := p032t (e26 f w) h46 h203
     have h215 := p021f (e22 f w) h0 h229
     have h196 := p023f (e33 f w) h51 h152
     have h20 := p230t (e50 f w) h178 h215
     have h154 := p032t (e31 f w) h41 h215
     have h231 := p012t (e29 f w) h8 h196
     have h145 := p032f (e91 f w) h20 h243
     have h47 := p230f (e8 f w) h187 h231
     have h86 := p021t (e18 f w) h46 h145
     have h85 := p021t (e32 f w) h47 h148
     branch (f 42576)
       (fun h33 => have h161 := p012f (e34 f w) h33 h85
        have h64 := p120t (e170 f w) h71 h161
        have h31 := p230t (e36 f w) h161 h215
        have h77 := p031f (e100 f w) h64 h223
        have h162 := p012f (e187 f w) h31 h86
        have h182 := p012t (e102 f w) h40 h77
        have h52 := p120t (e188 f w) h75 h162
        Bool.noConfusion (h52.symm.trans (p230f (e189 f w) h182 h231)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h200 := p023t (e39 f w) h33 h178
        have h29 := p120f (e52 f w) h81 h187
        have h103 := p231f (e41 f w) h154 h200
        Bool.noConfusion (h103.symm.trans (p021t (e112 f w) h29 h145))))

lemma node179 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h51 : f 42384 = true) (h74 : f 169476 = true) (h75 : f 157188 = true) (h148 : f 76308 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h255 : f 136356 = true) (h271 : f 68004 = false) : False :=
  have h166 := p012t (e7 f w) h51 h74
  have h232 := p013t (e47 f w) h51 h75
  have h85 := p031t (e11 f w) h51 h255
  have h114 := p031t (e68 f w) h51 h191
  branch (f 172368)
    (fun h24 => have h97 := p021f (e15 f w) h24 h166
     have h231 := p013f (e51 f w) h24 h114
     branch (f 22692)
       (fun h261 => have h47 := p130f (e32 f w) h85 h261
        have h215 := p231f (e62 f w) h232 h261
        have h71 := p031t (e8 f w) h47 h231
        have h178 := p132t (e50 f w) h97 h215
        Bool.noConfusion (h178.symm.trans (p132f (e6 f w) h71 h224)))
       (fun h261 => have h47 := p230t (e32 f w) h148 h261
        have h215 := p031t (e62 f w) h8 h261
        have h131 := p032f (e21 f w) h47 h271
        have h262 := p013f (e22 f w) h0 h215
        Bool.noConfusion (h262.symm.trans (p023t (e23 f w) h51 h131))))
    (fun h24 => have h99 := p031t (e48 f w) h24 h203
     have h229 := p023t (e16 f w) h24 h148
     have h131 := p132f (e21 f w) h99 h271
     have h262 := p023f (e22 f w) h0 h229
     Bool.noConfusion (h262.symm.trans (p023t (e23 f w) h51 h131)))

lemma node185 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h74 : f 169476 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h191 : f 156708 = false) (h224 : f 140388 = false) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h223 := p032f (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h132 := p012f (e30 f w) h51 h91
     have h264 := p013f (e30 f w) h51 h91
     have h154 := p032f (e68 f w) h51 h191
     have h46 := p230t (e28 f w) h132 h271
     have h97 := p231t (e28 f w) h132 h271
     have h215 := p023t (e31 f w) h41 h154
     have h72 := p021f (e17 f w) h46 h187
     have h229 := p023f (e17 f w) h46 h187
     have h20 := p130f (e50 f w) h97 h215
     have h261 := p013f (e62 f w) h8 h215
     have h180 := p132t (e25 f w) h72 h223
     have h112 := p231t (e16 f w) h148 h229
     have h197 := p021t (e20 f w) h9 h229
     have h121 := p021t (e88 f w) h20 h148
     have h233 := p032t (e9 f w) h9 h261
     have h155 := p012f (e13 f w) h51 h112
     have h123 := p031f (e92 f w) h51 h197
     branch (f 42576)
       (fun h33 => have h82 := p021f (e95 f w) h33 h180
        have h199 := p023f (e95 f w) h33 h180
        have h141 := p132t (e190 f w) h82 h264
        have h103 := p231t (e191 f w) h155 h199
        Bool.noConfusion (h103.symm.trans (p231f (e192 f w) h141 h233)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h135 := p012t (e116 f w) h33 h123
        have h184 := p132f (e193 f w) h81 h197
        have h118 := p231f (e194 f w) h135 h224
        have h220 := p123t (e182 f w) h72 h184
        have h136 := p132t (e195 f w) h118 h223
        Bool.noConfusion (h136.symm.trans (p132f (e40 f w) h121 h220))))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h166 := p012t (e7 f w) h51 h74
     have h46 := p120f (e17 f w) h72 h187
     have h229 := p123f (e17 f w) h72 h187
     have h97 := p031t (e28 f w) h46 h271
     have h24 := p230t (e16 f w) h148 h229
     Bool.noConfusion (h24.symm.trans (p120f (e15 f w) h97 h166)))

lemma node195 (f : Nat → Bool) (w : Law f) (h121 : f 149124 = false) (h132 : f 157716 = false) (h151 : f 165972 = true) (h220 : f 168036 = false) (h261 : f 22692 = true) (h277 : f 67236 = false) : False :=
  have h136 := p132f (e40 f w) h121 h220
  have h207 := p231f (e196 f w) h220 h277
  have h95 := p231t (e197 f w) h136 h261
  have h48 := p230t (e198 f w) h151 h207
  Bool.noConfusion (h48.symm.trans (p120f (e199 f w) h95 h132))

lemma node196 (f : Nat → Bool) (w : Law f) (h72 : f 157956 = true) (h86 : f 141636 = false) (h196 : f 168228 = false) (h220 : f 168036 = true) (h264 : f 135588 = true) : False :=
  have h55 := p130t (e182 f w) h72 h220
  have h184 := p132t (e182 f w) h72 h220
  have h141 := p012f (e200 f w) h55 h86
  have h82 := p231f (e201 f w) h184 h196
  Bool.noConfusion (h82.symm.trans (p231t (e190 f w) h141 h264))

lemma node190 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = true) (h40 : f 169104 = true) (h74 : f 169476 = true) (h75 : f 157188 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h253 : f 148644 = true) (h255 : f 136356 = true) (h271 : f 68004 = true) : False :=
  have h190 := p031t (e5 f w) h8 h271
  branch (f 42384)
    (fun h51 => have h132 := p012f (e30 f w) h51 h91
     have h112 := p031f (e13 f w) h51 h190
     have h46 := p230t (e28 f w) h132 h271
     have h229 := p123t (e16 f w) h112 h148
     Bool.noConfusion (h229.symm.trans (p023f (e17 f w) h46 h187)))
    (fun h51 => have h233 := p013t (e7 f w) h51 h74
     have h168 := p012t (e47 f w) h51 h75
     have h85 := p031t (e11 f w) h51 h255
     have h86 := p031t (e12 f w) h51 h253
     branch (f 22692)
       (fun h261 => have h47 := p130f (e32 f w) h85 h261
        have h212 := p231f (e9 f w) h233 h261
        have h99 := p031t (e21 f w) h47 h271
        have h155 := p032t (e27 f w) h40 h212
        have h24 := p120f (e48 f w) h99 h168
        have h112 := p231f (e13 f w) h155 h190
        Bool.noConfusion (h112.symm.trans (p021t (e16 f w) h24 h148)))
       (fun h261 => have h47 := p230t (e32 f w) h148 h261
        have h212 := p031t (e9 f w) h9 h261
        have h215 := p031t (e62 f w) h8 h261
        have h71 := p021f (e8 f w) h47 h187
        have h231 := p023f (e8 f w) h47 h187
        have h264 := p013f (e10 f w) h0 h212
        have h229 := p012f (e22 f w) h0 h215
        have h178 := p012t (e6 f w) h51 h71
        have h196 := p021t (e29 f w) h8 h231
        have h277 := p023t (e29 f w) h8 h231
        have h132 := p032t (e30 f w) h51 h264
        have h112 := p231t (e16 f w) h148 h229
        have h20 := p230f (e50 f w) h178 h215
        have h97 := p231f (e50 f w) h178 h215
        have h155 := p132f (e13 f w) h112 h190
        have h121 := p021t (e88 f w) h20 h148
        have h46 := p130t (e28 f w) h97 h271
        have h129 := p021t (e27 f w) h40 h155
        have h72 := p021f (e17 f w) h46 h187
        have h151 := p012f (e61 f w) h47 h129
        branch (f 168036)
          (fun h220 => node195 f w h121 h132 h151 h220 h261 h277)
          (fun h220 => node196 f w h72 h86 h196 h220 h264)))

lemma node199 (f : Nat → Bool) (w : Law f) (h40 : f 169104 = false) (h41 : f 156816 = true) (h74 : f 169476 = true) (h91 : f 165444 = false) (h121 : f 149124 = false) (h145 : f 100884 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h191 : f 156708 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h223 : f 164964 = true) (h224 : f 140388 = false) : False :=
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h264 := p013f (e30 f w) h51 h91
     have h114 := p031f (e68 f w) h51 h191
     have h154 := p032f (e68 f w) h51 h191
     have h152 := p012f (e33 f w) h51 h121
     have h24 := p120t (e51 f w) h114 h145
     have h231 := p123t (e51 f w) h114 h145
     have h129 := p021t (e31 f w) h41 h154
     have h46 := p230t (e26 f w) h152 h203
     have h166 := p032f (e15 f w) h24 h206
     have h155 := p012f (e27 f w) h40 h129
     have h72 := p021f (e17 f w) h46 h187
     have h233 := p123t (e7 f w) h74 h166
     have h180 := p132t (e25 f w) h72 h223
     branch (f 42576)
       (fun h33 => have h82 := p021f (e95 f w) h33 h180
        have h199 := p023f (e95 f w) h33 h180
        have h141 := p132t (e190 f w) h82 h264
        have h103 := p231t (e191 f w) h155 h199
        Bool.noConfusion (h103.symm.trans (p231f (e192 f w) h141 h233)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h173 := p032t (e69 f w) h33 h190
        have h207 := p123f (e52 f w) h81 h187
        have h67 := p230f (e159 f w) h173 h231
        Bool.noConfusion (h67.symm.trans (p230t (e65 f w) h155 h207))))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h155 := p032t (e13 f w) h51 h190
     have h46 := p120f (e17 f w) h72 h187
     have h129 := p021f (e27 f w) h40 h155
     Bool.noConfusion (h129.symm.trans (p031t (e26 f w) h46 h203)))

lemma node204 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h40 : f 169104 = true) (h121 : f 149124 = false) (h123 : f 136836 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h223 : f 164964 = true) (h241 : f 37476 = true) : False :=
  have h75 := p031t (e44 f w) h40 h241
  branch (f 42384)
    (fun h51 => have h168 := p012f (e47 f w) h51 h75
     have h152 := p012f (e33 f w) h51 h121
     have h99 := p231t (e48 f w) h168 h203
     have h46 := p230t (e26 f w) h152 h203
     have h180 := p012f (e49 f w) h20 h99
     have h72 := p021f (e17 f w) h46 h187
     Bool.noConfusion (h72.symm.trans (p231t (e25 f w) h180 h223)))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h151 := p012t (e92 f w) h51 h123
     have h46 := p120f (e17 f w) h72 h187
     have h129 := p231f (e61 f w) h151 h206
     Bool.noConfusion (h129.symm.trans (p031t (e26 f w) h46 h203)))

lemma node208 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h40 : f 169104 = false) (h41 : f 156816 = true) (h191 : f 156708 = false) (h253 : f 148644 = false) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h92 := p031f (e46 f w) h40 h276
  branch (f 42384)
    (fun h51 => have h138 := p032f (e12 f w) h51 h253
     have h154 := p032f (e68 f w) h51 h191
     have h99 := p021t (e19 f w) h41 h138
     have h215 := p023t (e31 f w) h41 h154
     have h131 := p132f (e21 f w) h99 h271
     have h262 := p013f (e22 f w) h0 h215
     Bool.noConfusion (h262.symm.trans (p123t (e23 f w) h92 h131)))
    (fun h51 => have h139 := p032t (e11 f w) h51 h255
     have h131 := p012t (e23 f w) h51 h92
     have h277 := p023f (e14 f w) h40 h139
     have h99 := p231f (e21 f w) h131 h271
     Bool.noConfusion (h99.symm.trans (p031t (e19 f w) h41 h277)))

lemma node215 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h20 : f 173136 = false) (h47 : f 156048 = false) (h51 : f 42384 = true) (h85 : f 166212 = false) (h187 : f 68244 = false) : False :=
  have h71 := p021f (e8 f w) h47 h187
  have h261 := p013f (e32 f w) h47 h85
  have h178 := p012t (e6 f w) h51 h71
  have h215 := p031t (e62 f w) h8 h261
  Bool.noConfusion (h215.symm.trans (p023f (e50 f w) h20 h178))

lemma node216 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h20 : f 173136 = false) (h40 : f 169104 = true) (h47 : f 156048 = true) (h51 : f 42384 = true) (h74 : f 169476 = true) (h75 : f 157188 = false) (h85 : f 166212 = false) (h91 : f 165444 = false) (h92 : f 140868 = false) (h97 : f 39492 = true) (h121 : f 149124 = false) (h139 : f 156180 = false) (h148 : f 76308 = true) (h155 : f 139860 = false) (h166 : f 149652 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h229 : f 39012 = true) (h233 : f 139620 = false) (h271 : f 68004 = false) (h277 : f 67236 = false) : False :=
  have h261 := p023t (e32 f w) h47 h148
  have h212 := p231f (e9 f w) h233 h261
  branch (f 75300)
    (fun h215 => have h178 := p032f (e50 f w) h20 h215
     have h262 := p013f (e22 f w) h0 h215
     have h71 := p021t (e6 f w) h51 h178
     have h131 := p032t (e23 f w) h51 h262
     have h231 := p123f (e8 f w) h71 h187
     have h99 := p231f (e21 f w) h131 h271
     have h196 := p021t (e29 f w) h8 h231
     have h264 := p123t (e10 f w) h212 h231
     have h180 := p132t (e49 f w) h99 h212
     have h152 := p132f (e33 f w) h121 h196
     have h132 := p132f (e30 f w) h91 h264
     have h46 := p230t (e26 f w) h152 h203
     branch (f 42576)
       (fun h33 => have h82 := p021f (e95 f w) h33 h180
        have h161 := p012f (e34 f w) h33 h85
        have h189 := p132t (e177 f w) h82 h203
        have h235 := p123t (e202 f w) h74 h161
        have h42 := p120f (e203 f w) h75 h189
        have h78 := p031f (e204 f w) h46 h235
        Bool.noConfusion (h78.symm.trans (p021t (e186 f w) h42 h178)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h200 := p023t (e39 f w) h33 h178
        have h268 := p123f (e181 f w) h81 h139
        have h88 := p231f (e53 f w) h166 h200
        Bool.noConfusion (h88.symm.trans (p231t (e205 f w) h132 h268))))
    (fun h215 => have h178 := p132t (e50 f w) h97 h215
     have h262 := p123t (e22 f w) h215 h229
     have h71 := p231f (e6 f w) h178 h224
     have h131 := p132f (e23 f w) h92 h262
     have h231 := p013t (e8 f w) h47 h71
     have h99 := p021t (e21 f w) h47 h131
     have h180 := p012f (e49 f w) h20 h99
     have h138 := p132f (e19 f w) h99 h277
     have h86 := p021t (e12 f w) h51 h138
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h211 := p013f (e114 f w) h33 h86
        have h30 := p130t (e110 f w) h81 h206
        have h128 := p031t (e151 f w) h40 h211
        Bool.noConfusion (h128.symm.trans (p031f (e206 f w) h30 h231)))
       (fun h33 => have h82 := p021t (e95 f w) h33 h180
        have h199 := p023t (e95 f w) h33 h180
        have h28 := p120f (e73 f w) h82 h187
        have h103 := p231f (e191 f w) h155 h199
        Bool.noConfusion (h103.symm.trans (p021t (e43 f w) h28 h148))))

lemma node211 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h20 : f 173136 = false) (h40 : f 169104 = true) (h74 : f 169476 = true) (h91 : f 165444 = false) (h121 : f 149124 = false) (h123 : f 136836 = true) (h145 : f 100884 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) : False :=
  have h75 := p031t (e44 f w) h40 h241
  have h92 := p021t (e46 f w) h40 h145
  branch (f 42384)
    (fun h51 => have h168 := p012f (e47 f w) h51 h75
     have h232 := p013f (e47 f w) h51 h75
     have h99 := p231t (e48 f w) h168 h203
     have h215 := p021t (e62 f w) h8 h232
     have h212 := p013f (e49 f w) h20 h99
     have h229 := p012f (e22 f w) h0 h215
     have h155 := p032t (e27 f w) h40 h212
     have h112 := p231t (e16 f w) h148 h229
     Bool.noConfusion (h112.symm.trans (p021f (e13 f w) h51 h155)))
    (fun h51 => have h166 := p012t (e7 f w) h51 h74
     have h233 := p013t (e7 f w) h51 h74
     have h85 := p031t (e11 f w) h51 h255
     have h139 := p032t (e11 f w) h51 h255
     have h155 := p032t (e13 f w) h51 h190
     have h197 := p013t (e92 f w) h51 h123
     branch (f 67236)
       (fun h277 => have h97 := p231f (e14 f w) h139 h277
        have h229 := p132f (e20 f w) h197 h277
        branch (f 156048)
          (fun h47 => node215 f w h8 h20 h47 h51 h85 h187)
          (fun h47 => node216 f w h0 h8 h20 h40 h47 h51 h74 h75 h85 h91 h92 h97 h121 h139 h148 h155 h166 h187 h203 h206 h224 h229 h233 h271 h277))
       (fun h277 => have h97 := p031t (e14 f w) h40 h277
        have h231 := p032t (e29 f w) h8 h277
        have h178 := p012f (e50 f w) h20 h97
        have h71 := p231f (e8 f w) h187 h231
        Bool.noConfusion (h71.symm.trans (p021t (e6 f w) h51 h178))))

lemma node169 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h9 := p230f (e3 f w) h224 h276
  branch (f 37476)
    (fun h241 => have h40 := p230f (e44 f w) h187 h241
     have h75 := p231f (e44 f w) h187 h241
     have h206 := p021f (e4 f w) h0 h241
     have h253 := p023f (e4 f w) h0 h241
     branch (f 68004)
       (fun h271 => have h8 := p230f (e5 f w) h243 h271
        have h191 := p231f (e45 f w) h241 h271
        have h223 := p012t (e24 f w) h8 h206
        branch (f 42384)
          (fun h51 => node172 f w h0 h8 h40 h41 h51 h75 h148 h187 h203 h206 h223 h224 h243 h271)
          (fun h51 => node179 f w h0 h8 h51 h74 h75 h148 h191 h203 h224 h255 h271))
       (fun h271 => have h191 := p031t (e45 f w) h9 h271
        branch (f 105024)
          (fun h8 => node185 f w h8 h9 h41 h74 h91 h148 h187 h191 h224 h271 h276)
          (fun h8 => node190 f w h0 h8 h9 h40 h74 h75 h91 h148 h187 h253 h255 h271)))
    (fun h241 => have h20 := p230t (e88 f w) h148 h241
     have h121 := p231t (e88 f w) h148 h241
     have h191 := p021t (e45 f w) h9 h241
     have h271 := p023t (e45 f w) h9 h241
     have h123 := p031f (e91 f w) h20 h243
     have h145 := p032f (e91 f w) h20 h243
     have h8 := p230f (e5 f w) h243 h271
     have h190 := p231f (e5 f w) h243 h271
     branch (f 76068)
       (fun h206 => have h223 := p132f (e24 f w) h206 h276
        branch (f 169104)
          (fun h40 => node199 f w h40 h41 h74 h91 h121 h145 h187 h190 h191 h203 h206 h223 h224)
          (fun h40 => node204 f w h20 h40 h121 h123 h187 h203 h206 h223 h241))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        branch (f 169104)
          (fun h40 => node208 f w h0 h40 h41 h191 h253 h255 h271 h276)
          (fun h40 => node211 f w h0 h8 h20 h40 h74 h91 h121 h123 h145 h148 h187 h190 h203 h206 h224 h241 h255 h271)))

lemma node230 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h20 : f 173136 = false) (h40 : f 169104 = false) (h51 : f 42384 = false) (h74 : f 169476 = true) (h91 : f 165444 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = true) : False :=
  have h132 := p012f (e30 f w) h51 h91
  have h264 := p013f (e30 f w) h51 h91
  have h152 := p012f (e33 f w) h51 h121
  have h46 := p230t (e26 f w) h152 h203
  have h129 := p231t (e26 f w) h152 h203
  have h229 := p023f (e17 f w) h46 h187
  have h212 := p013f (e27 f w) h40 h129
  have h24 := p230t (e16 f w) h148 h229
  have h231 := p132t (e10 f w) h212 h264
  have h47 := p230f (e8 f w) h187 h231
  have h71 := p231f (e8 f w) h187 h231
  have h85 := p021t (e32 f w) h47 h148
  have h261 := p023t (e32 f w) h47 h148
  have h178 := p132t (e6 f w) h71 h224
  have h139 := p012f (e11 f w) h51 h85
  have h86 := p031f (e18 f w) h46 h261
  have h233 := p032f (e9 f w) h9 h261
  have h97 := p021f (e50 f w) h20 h178
  have h166 := p132t (e7 f w) h74 h233
  have h277 := p123t (e14 f w) h97 h139
  have h271 := p123t (e28 f w) h97 h132
  have h206 := p023f (e15 f w) h24 h166
  have h8 := p230f (e29 f w) h231 h277
  have h191 := p031f (e45 f w) h9 h271
  have h223 := p012t (e24 f w) h8 h206
  have h180 := p032f (e25 f w) h51 h223
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h30 := p130t (e110 f w) h81 h206
     have h188 := p132t (e110 f w) h81 h206
     have h171 := p012f (e207 f w) h30 h85
     have h76 := p021f (e208 f w) h40 h188
     Bool.noConfusion (h76.symm.trans (p231t (e209 f w) h171 h233)))
    (fun h33 => have h82 := p021t (e95 f w) h33 h180
     have h96 := p031t (e57 f w) h33 h191
     have h28 := p120f (e73 f w) h82 h187
     have h167 := p012f (e210 f w) h24 h96
     Bool.noConfusion (h167.symm.trans (p012t (e75 f w) h28 h86)))

lemma node233 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h233 := p013t (e7 f w) h51 h74
  have h47 := p120f (e8 f w) h71 h187
  have h261 := p023f (e9 f w) h9 h233
  Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))

lemma node235 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h40 : f 169104 = true) (h51 : f 42384 = false) (h75 : f 157188 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) : False :=
  have h168 := p012f (e47 f w) h51 h75
  have h152 := p012f (e33 f w) h51 h121
  have h99 := p231t (e48 f w) h168 h203
  have h46 := p230t (e26 f w) h152 h203
  have h212 := p013f (e49 f w) h20 h99
  have h229 := p023f (e17 f w) h46 h187
  have h155 := p032t (e27 f w) h40 h212
  have h112 := p231t (e16 f w) h148 h229
  Bool.noConfusion (h112.symm.trans (p021f (e13 f w) h51 h155))

lemma node236 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h233 := p013t (e7 f w) h51 h74
  have h47 := p120f (e8 f w) h71 h187
  have h261 := p023f (e9 f w) h9 h233
  Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))

lemma node224 (f : Nat → Bool) (w : Law f) (h74 : f 169476 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = true) : False :=
  have h9 := p120t (e3 f w) h203 h224
  branch (f 37476)
    (fun h241 => have h40 := p230f (e44 f w) h187 h241
     have h271 := p023f (e45 f w) h9 h241
     branch (f 42384)
       (fun h51 => have h132 := p012f (e30 f w) h51 h91
        have h46 := p230t (e28 f w) h132 h271
        have h97 := p231t (e28 f w) h132 h271
        have h229 := p023f (e17 f w) h46 h187
        have h24 := p230t (e16 f w) h148 h229
        have h112 := p231t (e16 f w) h148 h229
        have h166 := p012f (e15 f w) h24 h97
        have h155 := p012f (e13 f w) h51 h112
        have h233 := p123t (e7 f w) h74 h166
        have h212 := p023t (e27 f w) h40 h155
        Bool.noConfusion (h212.symm.trans (p021f (e9 f w) h9 h233)))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h233 := p013t (e7 f w) h51 h74
        have h47 := p120f (e8 f w) h71 h187
        have h261 := p023f (e9 f w) h9 h233
        Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))))
    (fun h241 => have h20 := p230t (e88 f w) h148 h241
     have h121 := p231t (e88 f w) h148 h241
     branch (f 169104)
       (fun h40 => branch (f 42384)
          (fun h51 => node230 f w h9 h20 h40 h51 h74 h91 h121 h148 h187 h203 h224)
          (fun h51 => node233 f w h9 h51 h74 h148 h187 h224))
       (fun h40 => have h75 := p031t (e44 f w) h40 h241
        branch (f 42384)
          (fun h51 => node235 f w h20 h40 h51 h75 h121 h148 h187 h203)
          (fun h51 => node236 f w h9 h51 h74 h148 h187 h224)))

lemma node244 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h51 : f 42384 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = true) (h191 : f 156708 = false) (h206 : f 76068 = false) (h224 : f 140388 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h271 : f 68004 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h178 := p032f (e6 f w) h51 h224
  have h154 := p032f (e68 f w) h51 h191
  have h129 := p021t (e31 f w) h41 h154
  have h215 := p023t (e31 f w) h41 h154
  have h47 := p130f (e61 f w) h129 h206
  have h229 := p012f (e22 f w) h0 h215
  have h231 := p013t (e8 f w) h47 h71
  have h277 := p023t (e20 f w) h9 h229
  have h212 := p021f (e10 f w) h0 h231
  have h264 := p023f (e10 f w) h0 h231
  have h196 := p231f (e29 f w) h231 h277
  have h233 := p012t (e9 f w) h9 h212
  have h261 := p013t (e9 f w) h9 h212
  have h132 := p132t (e30 f w) h91 h264
  have h166 := p032f (e7 f w) h51 h233
  have h85 := p231f (e32 f w) h148 h261
  have h46 := p230f (e28 f w) h132 h271
  have h97 := p231f (e28 f w) h132 h271
  have h139 := p132t (e11 f w) h85 h255
  have h20 := p120t (e50 f w) h97 h178
  have h24 := p120t (e15 f w) h97 h166
  have h145 := p032f (e91 f w) h20 h243
  have h86 := p021t (e18 f w) h46 h145
  branch (f 42576)
    (fun h33 => have h160 := p012f (e114 f w) h33 h86
     have h211 := p013f (e114 f w) h33 h86
     have h87 := p231t (e115 f w) h160 h212
     have h260 := p013t (e211 f w) h9 h211
     have h257 := p123f (e175 f w) h87 h139
     have h3 := p230f (e168 f w) h243 h260
     Bool.noConfusion (h3.symm.trans (p130t (e67 f w) h196 h257)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h94 := p031t (e69 f w) h33 h190
     have h29 := p120f (e52 f w) h81 h187
     have h170 := p012f (e71 f w) h24 h94
     Bool.noConfusion (h170.symm.trans (p012t (e174 f w) h29 h85)))

lemma node247 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h264 := p013t (e30 f w) h51 h91
  have h261 := p123f (e32 f w) h85 h148
  have h212 := p031f (e10 f w) h0 h264
  Bool.noConfusion (h212.symm.trans (p031t (e9 f w) h9 h261))

lemma node249 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h51 : f 42384 = false) (h191 : f 156708 = false) (h206 : f 76068 = true) (h253 : f 148644 = false) (h271 : f 68004 = false) : False :=
  have h138 := p032f (e12 f w) h51 h253
  have h154 := p032f (e68 f w) h51 h191
  have h99 := p021t (e19 f w) h41 h138
  have h215 := p023t (e31 f w) h41 h154
  have h47 := p130f (e21 f w) h99 h271
  have h229 := p012f (e22 f w) h0 h215
  have h151 := p032t (e61 f w) h47 h206
  have h197 := p021t (e20 f w) h9 h229
  Bool.noConfusion (h197.symm.trans (p023f (e92 f w) h51 h151))

lemma node250 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h264 := p013t (e30 f w) h51 h91
  have h261 := p123f (e32 f w) h85 h148
  have h212 := p031f (e10 f w) h0 h264
  Bool.noConfusion (h212.symm.trans (p031t (e9 f w) h9 h261))

lemma node238 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h224 : f 140388 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h9 := p230f (e3 f w) h224 h276
  branch (f 37476)
    (fun h241 => have h20 := p230f (e88 f w) h148 h241
     have h206 := p021f (e4 f w) h0 h241
     branch (f 42384)
       (fun h51 => have h178 := p032f (e6 f w) h51 h224
        have h97 := p021t (e50 f w) h20 h178
        have h215 := p023t (e50 f w) h20 h178
        have h229 := p012f (e22 f w) h0 h215
        have h197 := p021t (e20 f w) h9 h229
        have h277 := p023t (e20 f w) h9 h229
        have h151 := p032f (e92 f w) h51 h197
        have h139 := p132f (e14 f w) h97 h277
        have h47 := p230t (e61 f w) h151 h206
        have h85 := p231t (e11 f w) h139 h255
        Bool.noConfusion (h85.symm.trans (p021f (e32 f w) h47 h148)))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h264 := p013t (e30 f w) h51 h91
        have h261 := p123f (e32 f w) h85 h148
        have h212 := p031f (e10 f w) h0 h264
        Bool.noConfusion (h212.symm.trans (p031t (e9 f w) h9 h261))))
    (fun h241 => have h191 := p021t (e45 f w) h9 h241
     have h271 := p023t (e45 f w) h9 h241
     have h190 := p231f (e5 f w) h243 h271
     branch (f 76068)
       (fun h206 => branch (f 42384)
          (fun h51 => node244 f w h0 h9 h41 h51 h91 h148 h187 h190 h191 h206 h224 h243 h255 h271)
          (fun h51 => node247 f w h0 h9 h51 h91 h148 h255))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        branch (f 42384)
          (fun h51 => node249 f w h0 h9 h41 h51 h191 h206 h253 h271)
          (fun h51 => node250 f w h0 h9 h51 h91 h148 h255)))

lemma node257 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h10 : f 173328 = false) (h40 : f 169104 = true) (h41 : f 156816 = true) (h49 : f 165264 = false) (h50 : f 140688 = false) (h92 : f 140868 = true) (h121 : f 149124 = true) (h123 : f 136836 = true) (h145 : f 100884 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = true) (h203 : f 100644 = true) (h234 : f 41316 = false) (h271 : f 68004 = true) : False :=
  have h167 := p032f (e138 f w) h50 h234
  have h170 := p032f (e139 f w) h49 h234
  have h32 := p230f (e128 f w) h145 h234
  have h100 := p231f (e128 f w) h145 h234
  have h211 := p021f (e211 f w) h9 h234
  have h267 := p123t (e216 f w) h123 h167
  have h265 := p123t (e217 f w) h121 h170
  have h95 := p031t (e130 f w) h32 h190
  have h18 := p130t (e171 f w) h100 h271
  have h128 := p031t (e151 f w) h40 h211
  have h80 := p231f (e125 f w) h148 h267
  have h133 := p032f (e218 f w) h49 h267
  have h244 := p032f (e219 f w) h9 h267
  have h130 := p132f (e220 f w) h95 h265
  have h13 := p130f (e221 f w) h128 h267
  have h38 := p130t (e222 f w) h80 h203
  have h78 := p031t (e172 f w) h40 h244
  branch (f 137604)
    (fun h114 => have h179 := p012f (e154 f w) h10 h114
     have h274 := p013f (e223 f w) h18 h114
     have h246 := p023t (e224 f w) h41 h179
     have h42 := p130t (e225 f w) h92 h274
     Bool.noConfusion (h42.symm.trans (p130f (e186 f w) h78 h246)))
    (fun h114 => have h185 := p012t (e226 f w) h13 h114
     have h28 := p120t (e227 f w) h114 h133
     have h238 := p123t (e228 f w) h114 h130
     have h198 := p023f (e229 f w) h38 h185
     have h82 := p021f (e73 f w) h28 h187
     have h186 := p132f (e230 f w) h78 h238
     Bool.noConfusion (h186.symm.trans (p132t (e231 f w) h82 h198)))

lemma node260 (f : Nat → Bool) (w : Law f) (h10 : f 173328 = false) (h74 : f 169476 = true) (h75 : f 157188 = true) (h101 : f 156804 = true) (h234 : f 41316 = true) (h276 : f 21156 = false) : False :=
  have h167 := p132t (e138 f w) h74 h234
  have h170 := p132t (e139 f w) h75 h234
  have h14 := p230f (e232 f w) h167 h276
  have h265 := p023f (e217 f w) h10 h170
  Bool.noConfusion (h265.symm.trans (p013t (e233 f w) h14 h101))

lemma node254 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h20 : f 173136 = true) (h40 : f 169104 = true) (h41 : f 156816 = true) (h74 : f 169476 = true) (h75 : f 157188 = true) (h121 : f 149124 = true) (h145 : f 100884 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = true) (h203 : f 100644 = true) (h223 : f 164964 = true) (h224 : f 140388 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h92 := p231f (e46 f w) h145 h276
  have h123 := p231f (e91 f w) h145 h243
  branch (f 92688)
    (fun h19 => have h113 := p031f (e212 f w) h19 h276
     have h10 := p130t (e213 f w) h113 h255
     have h183 := p132t (e213 f w) h113 h255
     have h50 := p130t (e214 f w) h113 h190
     branch (f 37524)
       (fun h181 => have h73 := p021f (e135 f w) h50 h181
        have h101 := p021f (e215 f w) h19 h181
        have h49 := p130t (e134 f w) h73 h224
        branch (f 41316)
          (fun h234 => node257 f w h9 h10 h40 h41 h49 h50 h92 h121 h123 h145 h148 h187 h190 h203 h234 h271)
          (fun h234 => node260 f w h10 h74 h75 h101 h234 h276))
       (fun h181 => have h73 := p231t (e135 f w) h181 h223
        have h211 := p023t (e234 f w) h20 h181
        have h49 := p120f (e134 f w) h73 h183
        have h234 := p012f (e211 f w) h9 h211
        Bool.noConfusion (h234.symm.trans (p013t (e139 f w) h49 h75))))
    (fun h19 => have h101 := p031t (e215 f w) h19 h271
     have h260 := p013t (e235 f w) h19 h121
     have h265 := p123f (e233 f w) h101 h187
     have h3 := p230f (e168 f w) h243 h260
     Bool.noConfusion (h3.symm.trans (p230t (e236 f w) h224 h265)))

lemma node263 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h40 : f 169104 = true) (h75 : f 157188 = true) (h145 : f 100884 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = true) (h224 : f 140388 = true) (h271 : f 68004 = true) : False :=
  have h92 := p021t (e46 f w) h40 h145
  branch (f 42384)
    (fun h51 => have h131 := p012f (e23 f w) h51 h92
     have h262 := p013f (e23 f w) h51 h92
     have h47 := p230t (e21 f w) h131 h271
     have h99 := p231t (e21 f w) h131 h271
     have h231 := p023f (e8 f w) h47 h187
     have h24 := p230t (e51 f w) h145 h231
     have h168 := p012f (e48 f w) h24 h99
     have h229 := p023f (e16 f w) h24 h148
     have h232 := p123t (e47 f w) h75 h168
     have h215 := p231t (e22 f w) h229 h262
     Bool.noConfusion (h215.symm.trans (p021f (e62 f w) h8 h232)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h112 := p031t (e13 f w) h51 h190
     have h231 := p123f (e8 f w) h71 h187
     have h24 := p120f (e16 f w) h112 h148
     Bool.noConfusion (h24.symm.trans (p230t (e51 f w) h145 h231)))

lemma node267 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h20 : f 173136 = true) (h145 : f 100884 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h223 : f 164964 = false) (h224 : f 140388 = true) (h243 : f 25188 = false) (h253 : f 148644 = true) : False :=
  have h123 := p231f (e91 f w) h145 h243
  branch (f 42384)
    (fun h51 => have h180 := p032f (e25 f w) h51 h223
     have h99 := p021t (e49 f w) h20 h180
     have h212 := p023t (e49 f w) h20 h180
     have h231 := p012f (e10 f w) h0 h212
     have h196 := p021t (e29 f w) h8 h231
     have h277 := p023t (e29 f w) h8 h231
     have h152 := p032f (e33 f w) h51 h196
     have h138 := p132f (e19 f w) h99 h277
     have h46 := p230t (e26 f w) h152 h203
     have h86 := p231t (e12 f w) h138 h253
     Bool.noConfusion (h86.symm.trans (p021f (e18 f w) h46 h145)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h197 := p013t (e92 f w) h51 h123
     have h231 := p123f (e8 f w) h71 h187
     have h277 := p013f (e20 f w) h9 h197
     Bool.noConfusion (h277.symm.trans (p023t (e29 f w) h8 h231)))

lemma node270 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h20 : f 173136 = true) (h40 : f 169104 = true) (h75 : f 157188 = true) (h121 : f 149124 = true) (h145 : f 100884 = true) (h187 : f 68244 = false) (h223 : f 164964 = false) (h224 : f 140388 = true) (h271 : f 68004 = true) : False :=
  have h92 := p021t (e46 f w) h40 h145
  have h123 := p021t (e91 f w) h20 h145
  branch (f 42384)
    (fun h51 => have h180 := p032f (e25 f w) h51 h223
     have h131 := p012f (e23 f w) h51 h92
     have h262 := p013f (e23 f w) h51 h92
     have h212 := p023t (e49 f w) h20 h180
     have h47 := p230t (e21 f w) h131 h271
     have h231 := p012f (e10 f w) h0 h212
     have h261 := p013f (e9 f w) h9 h212
     have h71 := p021f (e8 f w) h47 h187
     have h114 := p231t (e51 f w) h145 h231
     have h196 := p021t (e29 f w) h8 h231
     have h232 := p032t (e62 f w) h8 h261
     have h178 := p132t (e6 f w) h71 h224
     have h154 := p012f (e68 f w) h51 h114
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h200 := p023f (e39 f w) h33 h178
        have h142 := p132t (e85 f w) h81 h262
        have h103 := p231t (e41 f w) h154 h200
        Bool.noConfusion (h103.symm.trans (p231f (e237 f w) h142 h232)))
       (fun h33 => have h82 := p021t (e95 f w) h33 h180
        have h136 := p012t (e40 f w) h33 h121
        have h184 := p132f (e201 f w) h82 h196
        have h118 := p231f (e195 f w) h136 h223
        have h221 := p123t (e238 f w) h71 h184
        have h135 := p132t (e194 f w) h118 h224
        Bool.noConfusion (h135.symm.trans (p132f (e116 f w) h123 h221))))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h168 := p012t (e47 f w) h51 h75
     have h47 := p120f (e8 f w) h71 h187
     have h231 := p123f (e8 f w) h71 h187
     have h99 := p031t (e21 f w) h47 h271
     have h24 := p230t (e51 f w) h145 h231
     Bool.noConfusion (h24.symm.trans (p120f (e48 f w) h99 h168)))

lemma node281 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h68 : f 72336 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h267 : f 24996 = false) (h276 : f 21156 = false) : False :=
  have h80 := p231f (e125 f w) h148 h267
  have h100 := p231f (e60 f w) h187 h267
  have h244 := p032f (e219 f w) h9 h267
  have h213 := p031f (e58 f w) h0 h267
  have h181 := p132t (e222 f w) h80 h203
  have h156 := p132t (e122 f w) h100 h203
  have h265 := p023t (e241 f w) h8 h244
  have h234 := p012t (e140 f w) h8 h213
  have h67 := p230f (e166 f w) h156 h206
  have h83 := p031f (e145 f w) h68 h265
  have h31 := p230f (e239 f w) h148 h234
  have h142 := p012t (e149 f w) h67 h83
  have h98 := p031t (e242 f w) h31 h191
  have h95 := p231f (e243 f w) h142 h276
  have h20 := p120f (e234 f w) h98 h181
  Bool.noConfusion (h20.symm.trans (p130t (e132 f w) h95 h213))

lemma node282 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h68 : f 72336 = false) (h74 : f 169476 = true) (h148 : f 76308 = false) (h190 : f 168996 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h223 : f 164964 = true) (h243 : f 25188 = false) (h253 : f 148644 = true) (h267 : f 24996 = true) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h5 := p130t (e244 f w) h190 h267
  have h3 := p230t (e245 f w) h223 h267
  have h230 := p032f (e97 f w) h5 h276
  have h260 := p023f (e168 f w) h3 h243
  branch (f 41316)
    (fun h234 => have h31 := p230f (e239 f w) h148 h234
     have h211 := p021f (e211 f w) h9 h234
     have h217 := p021f (e162 f w) h5 h234
     have h98 := p031t (e242 f w) h31 h191
     have h265 := p123t (e126 f w) h211 h230
     have h44 := p130f (e246 f w) h98 h276
     have h83 := p031f (e145 f w) h68 h265
     have h156 := p032t (e153 f w) h44 h217
     have h67 := p130t (e149 f w) h83 h267
     Bool.noConfusion (h67.symm.trans (p230f (e166 f w) h156 h206)))
    (fun h234 => have h167 := p132t (e138 f w) h74 h234
     have h211 := p231t (e211 f w) h234 h260
     have h4 := p230t (e124 f w) h234 h253
     have h14 := p230f (e232 f w) h167 h276
     have h268 := p023f (e247 f w) h4 h243
     have h128 := p031t (e248 f w) h14 h253
     have h183 := p032t (e249 f w) h14 h268
     have h156 := p132f (e151 f w) h128 h211
     have h100 := p231f (e171 f w) h183 h271
     Bool.noConfusion (h100.symm.trans (p231t (e122 f w) h156 h203)))

lemma node277 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h74 : f 169476 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h243 : f 25188 = false) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h253 := p013f (e4 f w) h0 h206
  have h223 := p132f (e24 f w) h206 h276
  branch (f 41364)
    (fun h174 => branch (f 100452)
       (fun h227 => have h68 := p230f (e120 f w) h174 h227
        have h4 := p230f (e121 f w) h227 h276
        have h200 := p231f (e121 f w) h227 h276
        have h100 := p031t (e122 f w) h68 h203
        have h234 := p032t (e124 f w) h4 h253
        have h183 := p132f (e171 f w) h100 h271
        have h31 := p230f (e239 f w) h148 h234
        Bool.noConfusion (h31.symm.trans (p230t (e240 f w) h183 h200)))
       (fun h227 => have h68 := p130t (e120 f w) h74 h227
        branch (f 24996)
          (fun h267 => node281 f w h0 h8 h9 h68 h148 h187 h191 h203 h206 h267 h276)
          (fun h267 => node282 f w h9 h68 h74 h148 h190 h191 h203 h206 h223 h243 h253 h267 h271 h276)))
    (fun h174 => have h227 := p123t (e120 f w) h74 h174
     have h14 := p230t (e248 f w) h174 h253
     have h4 := p230f (e121 f w) h227 h276
     have h265 := p023f (e233 f w) h14 h187
     Bool.noConfusion (h265.symm.trans (p013t (e123 f w) h4 h191)))

lemma node286 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h41 : f 156816 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h190 : f 168996 = true) (h206 : f 76068 = true) (h241 : f 37476 = true) (h243 : f 25188 = false) (h271 : f 68004 = false) : False :=
  have h253 := p123t (e4 f w) h206 h241
  have h223 := p012t (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h72 := p031f (e25 f w) h51 h223
     have h180 := p032f (e25 f w) h51 h223
     have h138 := p032f (e12 f w) h51 h253
     have h99 := p021t (e19 f w) h41 h138
     have h277 := p023t (e19 f w) h41 h138
     have h47 := p130f (e21 f w) h99 h271
     have h131 := p132f (e21 f w) h99 h271
     have h229 := p032f (e20 f w) h9 h277
     have h129 := p031t (e61 f w) h47 h206
     have h46 := p130t (e17 f w) h72 h229
     have h97 := p031f (e28 f w) h46 h271
     have h132 := p032f (e28 f w) h46 h271
     have h24 := p130t (e15 f w) h97 h206
     have h166 := p132t (e15 f w) h97 h206
     have h264 := p123t (e30 f w) h91 h132
     have h112 := p021f (e16 f w) h24 h148
     have h233 := p023f (e7 f w) h51 h166
     have h212 := p031f (e10 f w) h0 h264
     have h231 := p032f (e10 f w) h0 h264
     have h155 := p132t (e13 f w) h112 h190
     have h20 := p230t (e49 f w) h180 h212
     have h261 := p123t (e9 f w) h212 h233
     have h71 := p031t (e8 f w) h47 h231
     have h40 := p120f (e27 f w) h129 h155
     have h121 := p021f (e88 f w) h20 h148
     have h178 := p012f (e6 f w) h51 h71
     have h75 := p031t (e44 f w) h40 h241
     have h215 := p123t (e50 f w) h97 h178
     branch (f 168036)
       (fun h220 => have h175 := p132f (e250 f w) h75 h220
        have h5 := p230f (e196 f w) h220 h277
        have h272 := p123f (e251 f w) h215 h220
        have h78 := p231t (e252 f w) h175 h231
        have _h237 := p012t (e253 f w) h5 h212
        have h48 := p230t (e254 f w) h131 h272
        Bool.noConfusion (h48.symm.trans (p120f (e255 f w) h78 h166)))
       (fun h220 => have h184 := p132t (e182 f w) h72 h220
        have h136 := p132t (e40 f w) h121 h220
        have h78 := p231f (e184 f w) h184 h243
        have h60 := p230f (e197 f w) h136 h261
        Bool.noConfusion (h60.symm.trans (p130t (e252 f w) h78 h231))))
    (fun h51 => have h132 := p012t (e30 f w) h51 h91
     have h112 := p031t (e13 f w) h51 h190
     have h97 := p231f (e28 f w) h132 h271
     have h24 := p120f (e16 f w) h112 h148
     Bool.noConfusion (h24.symm.trans (p130t (e15 f w) h97 h206)))

lemma node292 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = true) (h187 : f 68244 = false) (h191 : f 156708 = false) (h206 : f 76068 = false) (h241 : f 37476 = true) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h253 := p013f (e4 f w) h0 h206
  have h8 := p130f (e24 f w) h206 h276
  have h223 := p132f (e24 f w) h206 h276
  have h190 := p031t (e5 f w) h8 h271
  branch (f 42384)
    (fun h51 => have h112 := p031f (e13 f w) h51 h190
     have h154 := p032f (e68 f w) h51 h191
     have h129 := p021t (e31 f w) h41 h154
     have h215 := p023t (e31 f w) h41 h154
     have h47 := p130f (e61 f w) h129 h206
     have h229 := p012f (e22 f w) h0 h215
     have h99 := p031t (e21 f w) h47 h271
     have h24 := p130t (e16 f w) h112 h229
     have h97 := p031f (e15 f w) h24 h206
     have h166 := p032f (e15 f w) h24 h206
     have h46 := p130t (e28 f w) h97 h271
     have h132 := p132t (e28 f w) h97 h271
     have h233 := p123t (e7 f w) h74 h166
     have h72 := p021f (e17 f w) h46 h187
     have h261 := p023f (e9 f w) h9 h233
     have h180 := p132t (e25 f w) h72 h223
     have h85 := p031t (e32 f w) h47 h261
     have h232 := p032t (e62 f w) h8 h261
     have h20 := p120f (e49 f w) h99 h180
     have h139 := p012f (e11 f w) h51 h85
     have h121 := p031t (e88 f w) h20 h241
     have h277 := p123t (e14 f w) h97 h139
     branch (f 168036)
       (fun h220 => have h136 := p132f (e40 f w) h121 h220
        have h5 := p230f (e196 f w) h220 h277
        have h88 := p231t (e256 f w) h136 h253
        have h268 := p023t (e98 f w) h5 h241
        Bool.noConfusion (h268.symm.trans (p123f (e205 f w) h88 h132)))
       (fun h220 => have h184 := p132t (e182 f w) h72 h220
        have h216 := p231t (e179 f w) h220 h271
        have h209 := p123f (e257 f w) h99 h184
        have h7 := p120f (e74 f w) h216 h232
        Bool.noConfusion (h7.symm.trans (p130t (e258 f w) h209 h253))))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h166 := p012t (e7 f w) h51 h74
     have h46 := p120f (e17 f w) h72 h187
     have h97 := p231f (e15 f w) h166 h206
     Bool.noConfusion (h97.symm.trans (p031t (e28 f w) h46 h271)))

lemma node300 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h168 : f 137364 = true) (h180 : f 135828 = false) (h271 : f 68004 = true) (h277 : f 67236 = false) : False :=
  have h82 := p021f (e95 f w) h33 h180
  have h199 := p023f (e95 f w) h33 h180
  have h147 := p132t (e259 f w) h82 h271
  have h89 := p231t (e260 f w) h168 h199
  Bool.noConfusion (h89.symm.trans (p231f (e261 f w) h147 h277))

lemma node301 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h74 : f 169476 = true) (h75 : f 157188 = false) (h86 : f 141636 = true) (h168 : f 137364 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) (h215 : f 75300 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h160 := p012t (e114 f w) h33 h86
  have h29 := p120f (e52 f w) h81 h187
  have h235 := p123f (e262 f w) h75 h160
  have h87 := p021t (e81 f w) h29 h168
  have h161 := p132t (e202 f w) h74 h235
  Bool.noConfusion (h161.symm.trans (p132f (e36 f w) h87 h215))

lemma node305 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h46 : f 168336 = false) (h91 : f 165444 = true) (h97 : f 39492 = false) (h180 : f 135828 = true) (h215 : f 75300 = false) : False :=
  have h20 := p130f (e50 f w) h97 h215
  have h132 := p012f (e28 f w) h46 h97
  have h212 := p023t (e49 f w) h20 h180
  have h264 := p123t (e30 f w) h91 h132
  Bool.noConfusion (h264.symm.trans (p013f (e10 f w) h0 h212))

lemma node306 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h51 : f 42384 = false) (h97 : f 39492 = true) (h99 : f 27204 = false) (h180 : f 135828 = true) (h187 : f 68244 = false) (h215 : f 75300 = false) (h224 : f 140388 = true) (h241 : f 37476 = true) (h271 : f 68004 = true) : False :=
  have h132 := p132t (e28 f w) h97 h271
  have h264 := p023f (e30 f w) h51 h132
  branch (f 99876)
    (fun h212 => have h20 := p130f (e49 f w) h99 h212
     have h231 := p012f (e10 f w) h0 h212
     have h121 := p031t (e88 f w) h20 h241
     have h196 := p021t (e29 f w) h8 h231
     Bool.noConfusion (h196.symm.trans (p013f (e33 f w) h51 h121)))
    (fun h212 => have h20 := p230t (e49 f w) h180 h212
     have h231 := p132t (e10 f w) h212 h264
     have h178 := p032f (e50 f w) h20 h215
     have h71 := p231f (e8 f w) h187 h231
     Bool.noConfusion (h71.symm.trans (p231t (e6 f w) h178 h224)))

lemma node310 (f : Nat → Bool) (w : Law f) (h75 : f 157188 = false) (h166 : f 149652 = false) (h212 : f 99876 = true) (h220 : f 168036 = false) (h231 : f 26724 = true) (h277 : f 67236 = false) : False :=
  have h175 := p132f (e250 f w) h75 h220
  have h5 := p230f (e196 f w) h220 h277
  have h78 := p231t (e252 f w) h175 h231
  have h237 := p012t (e253 f w) h5 h212
  Bool.noConfusion (h237.symm.trans (p123f (e255 f w) h78 h166))

lemma node311 (f : Nat → Bool) (w : Law f) (h72 : f 157956 = true) (h132 : f 157716 = false) (h138 : f 168468 = true) (h196 : f 168228 = false) (h220 : f 168036 = true) : False :=
  have h55 := p130t (e182 f w) h72 h220
  have h184 := p132t (e182 f w) h72 h220
  have h268 := p023f (e205 f w) h55 h132
  have h82 := p231f (e201 f w) h184 h196
  Bool.noConfusion (h82.symm.trans (p231t (e96 f w) h138 h268))

lemma node297 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h253 := p123t (e4 f w) h206 h241
  branch (f 105024)
    (fun h8 => have h190 := p021f (e5 f w) h8 h243
     have h223 := p032f (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h86 := p031f (e12 f w) h51 h253
        have h138 := p032f (e12 f w) h51 h253
        have h114 := p031f (e68 f w) h51 h191
        have h154 := p032f (e68 f w) h51 h191
        have h99 := p021t (e19 f w) h41 h138
        have h277 := p023t (e19 f w) h41 h138
        have h215 := p023t (e31 f w) h41 h154
        have h231 := p032f (e29 f w) h8 h277
        have h262 := p013f (e22 f w) h0 h215
        have h232 := p012f (e62 f w) h8 h215
        have h261 := p013f (e62 f w) h8 h215
        have h24 := p130t (e51 f w) h114 h231
        have h145 := p132t (e51 f w) h114 h231
        have h46 := p130t (e18 f w) h86 h261
        have h168 := p012f (e48 f w) h24 h99
        have h92 := p231f (e46 f w) h145 h276
        have h72 := p021f (e17 f w) h46 h187
        have h75 := p231t (e47 f w) h168 h232
        have h131 := p132t (e23 f w) h92 h262
        have h180 := p132t (e25 f w) h72 h223
        have h47 := p120f (e21 f w) h99 h131
        have h71 := p031t (e8 f w) h47 h231
        have h178 := p012f (e6 f w) h51 h71
        branch (f 42576)
          (fun h33 => node300 f w h33 h168 h180 h271 h277)
          (fun h33 => node301 f w h33 h74 h75 h86 h168 h178 h187 h215))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h178 := p032t (e6 f w) h51 h224
        have h72 := p031t (e25 f w) h51 h223
        have h112 := p031t (e13 f w) h51 h190
        have h231 := p123f (e8 f w) h71 h187
        have h46 := p120f (e17 f w) h72 h187
        have h24 := p120f (e16 f w) h112 h148
        have h97 := p031t (e28 f w) h46 h271
        have h114 := p031t (e51 f w) h24 h231
        have h215 := p123f (e50 f w) h97 h178
        have h154 := p132f (e68 f w) h114 h191
        Bool.noConfusion (h154.symm.trans (p032t (e31 f w) h41 h215))))
    (fun h8 => have h223 := p012t (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h72 := p031f (e25 f w) h51 h223
        have h180 := p032f (e25 f w) h51 h223
        have h138 := p032f (e12 f w) h51 h253
        have h154 := p032f (e68 f w) h51 h191
        have h99 := p021t (e19 f w) h41 h138
        have h277 := p023t (e19 f w) h41 h138
        have h215 := p023t (e31 f w) h41 h154
        have h229 := p032f (e20 f w) h9 h277
        have h46 := p130t (e17 f w) h72 h229
        branch (f 39492)
          (fun h97 => node305 f w h0 h46 h91 h97 h180 h215)
          (fun h97 => node306 f w h0 h8 h51 h97 h99 h180 h187 h215 h224 h241 h271))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h166 := p012t (e7 f w) h51 h74
        have h233 := p013t (e7 f w) h51 h74
        have h139 := p032t (e11 f w) h51 h255
        have h132 := p012t (e30 f w) h51 h91
        have h47 := p120f (e8 f w) h71 h187
        have h231 := p123f (e8 f w) h71 h187
        have h212 := p021f (e9 f w) h9 h233
        have h99 := p031t (e21 f w) h47 h271
        have h196 := p021t (e29 f w) h8 h231
        have h277 := p023t (e29 f w) h8 h231
        have h40 := p230f (e14 f w) h139 h277
        have h97 := p231f (e14 f w) h139 h277
        have h138 := p132f (e19 f w) h99 h277
        have h75 := p031t (e44 f w) h40 h241
        have h46 := p130t (e28 f w) h97 h271
        have h72 := p021f (e17 f w) h46 h187
        branch (f 168036)
          (fun h220 => node310 f w h75 h166 h212 h220 h231 h277)
          (fun h220 => node311 f w h72 h132 h138 h196 h220)))

lemma node251 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h9 := p120t (e3 f w) h203 h224
  branch (f 37476)
    (fun h241 => have h40 := p230f (e44 f w) h187 h241
     have h75 := p231f (e44 f w) h187 h241
     have h20 := p230f (e88 f w) h148 h241
     have h121 := p231f (e88 f w) h148 h241
     have h271 := p023f (e45 f w) h9 h241
     have h206 := p021f (e4 f w) h0 h241
     have h253 := p023f (e4 f w) h0 h241
     branch (f 105024)
       (fun h8 => have h190 := p021f (e5 f w) h8 h243
        have h223 := p032f (e24 f w) h8 h276
        branch (f 100884)
          (fun h145 => node254 f w h9 h20 h40 h41 h74 h75 h121 h145 h148 h187 h190 h203 h223 h224 h243 h255 h271 h276)
          (fun h145 => node263 f w h8 h40 h75 h145 h148 h187 h190 h224 h271))
       (fun h8 => have h223 := p012t (e24 f w) h8 h206
        branch (f 100884)
          (fun h145 => node267 f w h0 h8 h9 h20 h145 h187 h203 h223 h224 h243 h253)
          (fun h145 => node270 f w h0 h8 h9 h20 h40 h75 h121 h145 h187 h223 h224 h271)))
    (fun h241 => branch (f 68004)
       (fun h271 => have h8 := p230f (e5 f w) h243 h271
        have h190 := p231f (e5 f w) h243 h271
        have h191 := p031f (e45 f w) h9 h271
        branch (f 76068)
          (fun h206 => node277 f w h0 h8 h9 h74 h148 h187 h190 h191 h203 h206 h243 h271 h276)
          (fun h206 => node286 f w h0 h8 h9 h41 h91 h148 h190 h206 h241 h243 h271))
       (fun h271 => have h191 := p231t (e45 f w) h241 h271
        branch (f 76068)
          (fun h206 => node292 f w h0 h9 h41 h74 h187 h191 h206 h241 h271 h276)
          (fun h206 => node297 f w h0 h9 h41 h74 h91 h148 h187 h191 h206 h224 h241 h243 h255 h271 h276)))

lemma node314 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h20 : f 173136 = true) (h51 : f 42384 = false) (h75 : f 157188 = true) (h91 : f 165444 = false) (h92 : f 140868 = false) (h145 : f 100884 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h223 : f 164964 = false) (h224 : f 140388 = false) (h243 : f 25188 = false) (h253 : f 148644 = true) (h271 : f 68004 = true) : False :=
  have h178 := p032f (e6 f w) h51 h224
  have h72 := p031f (e25 f w) h51 h223
  have h180 := p032f (e25 f w) h51 h223
  have h132 := p012f (e30 f w) h51 h91
  have h131 := p012f (e23 f w) h51 h92
  have h262 := p013f (e23 f w) h51 h92
  have h215 := p023t (e50 f w) h20 h178
  have h99 := p021t (e49 f w) h20 h180
  have h212 := p023t (e49 f w) h20 h180
  have h46 := p230t (e28 f w) h132 h271
  have h47 := p230t (e21 f w) h131 h271
  have h229 := p012f (e22 f w) h0 h215
  have h232 := p012f (e62 f w) h8 h215
  have h231 := p012f (e10 f w) h0 h212
  have h86 := p021f (e18 f w) h46 h145
  have h85 := p021f (e32 f w) h47 h148
  have h168 := p132t (e47 f w) h75 h232
  have h138 := p132t (e12 f w) h86 h253
  have h24 := p120f (e48 f w) h99 h168
  have h277 := p123f (e19 f w) h99 h138
  have h112 := p031t (e16 f w) h24 h229
  have h196 := p231t (e29 f w) h231 h277
  branch (f 168036)
    (fun h220 => have h142 := p132f (e178 f w) h112 h220
     have h81 := p231t (e85 f w) h142 h262
     have h250 := p123t (e87 f w) h85 h142
     have h207 := p123f (e52 f w) h81 h187
     have h5 := p130f (e253 f w) h212 h250
     Bool.noConfusion (h5.symm.trans (p130t (e196 f w) h207 h277)))
    (fun h220 => have h184 := p132t (e182 f w) h72 h220
     have h2 := p230t (e179 f w) h220 h271
     have h45 := p230f (e184 f w) h184 h243
     have h247 := p012f (e263 f w) h2 h196
     Bool.noConfusion (h247.symm.trans (p013t (e163 f w) h45 h75)))

lemma node317 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h20 : f 173136 = true) (h51 : f 42384 = true) (h74 : f 169476 = true) (h145 : f 100884 = false) (h148 : f 76308 = false) (h190 : f 168996 = true) (h223 : f 164964 = false) (h253 : f 148644 = true) : False :=
  have h233 := p013t (e7 f w) h51 h74
  have h86 := p031t (e12 f w) h51 h253
  have h112 := p031t (e13 f w) h51 h190
  have h212 := p021f (e9 f w) h9 h233
  have h46 := p120f (e18 f w) h86 h145
  have h229 := p123f (e16 f w) h112 h148
  have h180 := p032t (e49 f w) h20 h212
  have h72 := p031t (e17 f w) h46 h229
  Bool.noConfusion (h72.symm.trans (p231f (e25 f w) h180 h223))

lemma node322 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h40 : f 169104 = false) (h41 : f 156816 = true) (h71 : f 170244 = true) (h123 : f 136836 = true) (h145 : f 100884 = true) (h148 : f 76308 = false) (h178 : f 148116 = true) (h187 : f 68244 = false) (h206 : f 76068 = false) (h255 : f 136356 = true) (h277 : f 67236 = false) : False :=
  have h139 := p032f (e14 f w) h40 h277
  have h197 := p031f (e20 f w) h9 h277
  have h85 := p231t (e11 f w) h139 h255
  have h151 := p132t (e92 f w) h123 h197
  have h47 := p120f (e32 f w) h85 h148
  have h129 := p231f (e61 f w) h151 h206
  have h231 := p013t (e8 f w) h47 h71
  have h154 := p012t (e31 f w) h41 h129
  have h212 := p021f (e10 f w) h0 h231
  have h155 := p132t (e27 f w) h129 h212
  branch (f 42576)
    (fun h33 => have h161 := p012f (e34 f w) h33 h85
     have h213 := p013f (e34 f w) h33 h85
     have h244 := p123t (e170 f w) h71 h161
     have h127 := p031t (e264 f w) h41 h213
     have h78 := p031f (e172 f w) h40 h244
     have h42 := p120f (e265 f w) h127 h155
     Bool.noConfusion (h42.symm.trans (p120t (e186 f w) h78 h178)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h200 := p023t (e39 f w) h33 h178
     have h29 := p120f (e52 f w) h81 h187
     have h103 := p231f (e41 f w) h154 h200
     Bool.noConfusion (h103.symm.trans (p021t (e112 f w) h29 h145)))

lemma node325 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h40 : f 169104 = false) (h41 : f 156816 = true) (h51 : f 42384 = false) (h72 : f 157956 = true) (h97 : f 39492 = true) (h121 : f 149124 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h229 : f 39012 = true) (h243 : f 25188 = false) (h262 : f 147876 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) (h277 : f 67236 = true) : False :=
  have h139 := p132t (e14 f w) h97 h277
  have h99 := p031t (e19 f w) h41 h277
  have h196 := p031t (e29 f w) h8 h277
  have h231 := p032t (e29 f w) h8 h277
  have h85 := p021f (e11 f w) h51 h139
  have h47 := p130f (e21 f w) h99 h271
  have h152 := p032f (e33 f w) h51 h196
  have h261 := p013t (e32 f w) h47 h85
  have h129 := p231t (e26 f w) h152 h203
  have h155 := p012f (e27 f w) h40 h129
  have h112 := p231t (e13 f w) h155 h190
  branch (f 42576)
    (fun h33 => branch (f 168036)
       (fun h220 => have h142 := p132f (e178 f w) h112 h220
        have h136 := p032f (e40 f w) h33 h220
        have h81 := p231t (e85 f w) h142 h262
        have h30 := p230t (e266 f w) h136 h229
        Bool.noConfusion (h30.symm.trans (p130f (e110 f w) h81 h206)))
       (fun h220 => have h184 := p132t (e182 f w) h72 h220
        have h136 := p132t (e40 f w) h121 h220
        have h45 := p230f (e184 f w) h184 h243
        have h95 := p231f (e197 f w) h136 h261
        Bool.noConfusion (h95.symm.trans (p031t (e243 f w) h45 h276))))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h173 := p032t (e69 f w) h33 h190
     have h207 := p123f (e52 f w) h81 h187
     have h67 := p230f (e159 f w) h173 h231
     Bool.noConfusion (h67.symm.trans (p230t (e65 f w) h155 h207)))

lemma node319 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = false) (h243 : f 25188 = false) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h8 := p230f (e5 f w) h243 h271
  have h190 := p231f (e5 f w) h243 h271
  have h206 := p031t (e24 f w) h8 h276
  have h223 := p032t (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h178 := p032f (e6 f w) h51 h224
     have h72 := p031f (e25 f w) h51 h223
     branch (f 168336)
       (fun h46 => have h229 := p023f (e17 f w) h46 h187
        have h97 := p031f (e28 f w) h46 h271
        have h20 := p120t (e50 f w) h97 h178
        have h215 := p123t (e50 f w) h97 h178
        have h121 := p021f (e88 f w) h20 h148
        have h123 := p031f (e91 f w) h20 h243
        have h145 := p032f (e91 f w) h20 h243
        have h262 := p013f (e22 f w) h0 h215
        have h40 := p230t (e46 f w) h145 h276
        branch (f 67236)
          (fun h277 => node322 f w h0 h9 h40 h41 h71 h123 h145 h148 h178 h187 h206 h255 h277)
          (fun h277 => node325 f w h8 h40 h41 h51 h72 h97 h121 h178 h187 h190 h203 h206 h229 h243 h262 h271 h276 h277))
       (fun h46 => have h229 := p013t (e17 f w) h46 h72
        have h152 := p032t (e26 f w) h46 h203
        have h277 := p023f (e20 f w) h9 h229
        have h196 := p023f (e33 f w) h51 h152
        Bool.noConfusion (h196.symm.trans (p031t (e29 f w) h8 h277))))
    (fun h51 => have h166 := p012t (e7 f w) h51 h74
     have h233 := p013t (e7 f w) h51 h74
     have h24 := p230f (e15 f w) h166 h206
     have h261 := p023f (e9 f w) h9 h233
     have h99 := p031t (e48 f w) h24 h203
     have h215 := p031t (e62 f w) h8 h261
     have h131 := p132f (e21 f w) h99 h271
     have h262 := p013f (e22 f w) h0 h215
     Bool.noConfusion (h262.symm.trans (p023t (e23 f w) h51 h131)))

lemma node335 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = true) (h51 : f 42384 = false) (h91 : f 165444 = false) (h187 : f 68244 = false) (h190 : f 168996 = true) (h191 : f 156708 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h223 : f 164964 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h271 : f 68004 = true) : False :=
  have h178 := p032f (e6 f w) h51 h224
  have h132 := p012f (e30 f w) h51 h91
  have h114 := p031f (e68 f w) h51 h191
  have h154 := p032f (e68 f w) h51 h191
  have h46 := p230t (e28 f w) h132 h271
  have h97 := p231t (e28 f w) h132 h271
  have h215 := p023t (e31 f w) h41 h154
  have h72 := p021f (e17 f w) h46 h187
  have h229 := p023f (e17 f w) h46 h187
  have h24 := p130f (e15 f w) h97 h206
  have h20 := p130f (e50 f w) h97 h215
  have h180 := p132t (e25 f w) h72 h223
  have h168 := p032t (e48 f w) h24 h203
  have h112 := p031t (e16 f w) h24 h229
  have h231 := p013t (e51 f w) h24 h114
  have h121 := p031t (e88 f w) h20 h241
  have h75 := p021f (e47 f w) h51 h168
  have h155 := p012f (e13 f w) h51 h112
  branch (f 42576)
    (fun h33 => have h82 := p021f (e95 f w) h33 h180
     have h220 := p013f (e40 f w) h33 h121
     have h60 := p130t (e259 f w) h82 h271
     have h175 := p132t (e250 f w) h75 h220
     Bool.noConfusion (h175.symm.trans (p032f (e252 f w) h60 h231)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h173 := p032t (e69 f w) h33 h190
     have h207 := p123f (e52 f w) h81 h187
     have h67 := p230f (e159 f w) h173 h231
     Bool.noConfusion (h67.symm.trans (p230t (e65 f w) h155 h207)))

lemma node338 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = true) (h74 : f 169476 = true) (h187 : f 68244 = false) (h206 : f 76068 = false) (h223 : f 164964 = true) (h271 : f 68004 = true) : False :=
  have h72 := p031t (e25 f w) h51 h223
  have h166 := p012t (e7 f w) h51 h74
  have h46 := p120f (e17 f w) h72 h187
  have h97 := p231f (e15 f w) h166 h206
  Bool.noConfusion (h97.symm.trans (p031t (e28 f w) h46 h271))

lemma node340 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h91 : f 165444 = false) (h187 : f 68244 = false) (h190 : f 168996 = false) (h206 : f 76068 = false) (h271 : f 68004 = true) : False :=
  have h132 := p012f (e30 f w) h51 h91
  have h112 := p031f (e13 f w) h51 h190
  have h46 := p230t (e28 f w) h132 h271
  have h97 := p231t (e28 f w) h132 h271
  have h229 := p023f (e17 f w) h46 h187
  have h24 := p130f (e15 f w) h97 h206
  Bool.noConfusion (h24.symm.trans (p130t (e16 f w) h112 h229))

lemma node341 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h91 : f 165444 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h241 : f 37476 = true) (h253 : f 148644 = true) (h271 : f 68004 = true) : False :=
  have h166 := p012t (e7 f w) h51 h74
  have h233 := p013t (e7 f w) h51 h74
  have h86 := p031t (e12 f w) h51 h253
  have h138 := p032t (e12 f w) h51 h253
  have h24 := p230f (e15 f w) h166 h206
  have h97 := p231f (e15 f w) h166 h206
  have h261 := p023f (e9 f w) h9 h233
  have h99 := p031t (e48 f w) h24 h203
  have h46 := p130t (e28 f w) h97 h271
  have h132 := p132t (e28 f w) h97 h271
  have h215 := p031t (e62 f w) h8 h261
  have h277 := p123f (e19 f w) h99 h138
  have h72 := p021f (e17 f w) h46 h187
  have h229 := p023f (e17 f w) h46 h187
  have h264 := p123f (e30 f w) h91 h132
  have h262 := p013f (e22 f w) h0 h215
  have h196 := p031t (e29 f w) h8 h277
  have h180 := p012t (e25 f w) h51 h72
  have h112 := p031t (e16 f w) h24 h229
  have h20 := p120f (e49 f w) h99 h180
  have h121 := p031t (e88 f w) h20 h241
  branch (f 168036)
    (fun h220 => have h142 := p132f (e178 f w) h112 h220
     have h136 := p132f (e40 f w) h121 h220
     have h81 := p231t (e85 f w) h142 h262
     have h30 := p230t (e266 f w) h136 h229
     Bool.noConfusion (h30.symm.trans (p130f (e110 f w) h81 h206)))
    (fun h220 => have h55 := p130t (e182 f w) h72 h220
     have h184 := p132t (e182 f w) h72 h220
     have h141 := p012f (e200 f w) h55 h86
     have h82 := p231f (e201 f w) h184 h196
     Bool.noConfusion (h82.symm.trans (p231t (e190 f w) h141 h264)))

lemma node347 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h85 : f 166212 = false) (h139 : f 156180 = false) (h180 : f 135828 = false) (h206 : f 76068 = true) (h276 : f 21156 = true) : False :=
  have h199 := p023f (e95 f w) h33 h180
  have h161 := p012f (e34 f w) h33 h85
  have h230 := p132t (e97 f w) h199 h276
  have h25 := p230t (e56 f w) h161 h206
  Bool.noConfusion (h25.symm.trans (p230f (e267 f w) h139 h230))

lemma node348 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h132 : f 157716 = true) (h139 : f 156180 = false) (h166 : f 149652 = false) (h178 : f 148116 = true) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h200 := p023t (e39 f w) h33 h178
  have h268 := p123f (e181 f w) h81 h139
  have h88 := p231f (e53 f w) h166 h200
  Bool.noConfusion (h88.symm.trans (p231t (e205 f w) h132 h268))

lemma node332 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = true) (h91 : f 165444 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) (h271 : f 68004 = true) (h276 : f 21156 = true) : False :=
  have h191 := p231t (e45 f w) h241 h271
  branch (f 76068)
    (fun h206 => have h253 := p013f (e4 f w) h0 h206
     branch (f 105024)
       (fun h8 => have h190 := p021f (e5 f w) h8 h243
        have h223 := p012f (e24 f w) h8 h206
        branch (f 42384)
          (fun h51 => node335 f w h41 h51 h91 h187 h190 h191 h203 h206 h223 h224 h241 h271)
          (fun h51 => node338 f w h51 h74 h187 h206 h223 h271))
       (fun h8 => have h190 := p031t (e5 f w) h8 h271
        branch (f 42384)
          (fun h51 => node340 f w h51 h91 h187 h190 h206 h271)
          (fun h51 => node341 f w h0 h8 h9 h51 h74 h91 h187 h203 h206 h241 h253 h271)))
    (fun h206 => have h253 := p123t (e4 f w) h206 h241
     have h8 := p130t (e24 f w) h206 h276
     have h190 := p021f (e5 f w) h8 h243
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h138 := p032f (e12 f w) h51 h253
        have h132 := p012f (e30 f w) h51 h91
        have h277 := p023t (e19 f w) h41 h138
        have h97 := p231t (e28 f w) h132 h271
        have h231 := p032f (e29 f w) h8 h277
        have h139 := p132f (e14 f w) h97 h277
        have h47 := p130t (e8 f w) h71 h231
        have h85 := p231t (e11 f w) h139 h255
        Bool.noConfusion (h85.symm.trans (p021f (e32 f w) h47 h148)))
       (fun h51 => have h166 := p012t (e7 f w) h51 h74
        have h233 := p013t (e7 f w) h51 h74
        have h85 := p031t (e11 f w) h51 h255
        have h139 := p032t (e11 f w) h51 h255
        have h112 := p031t (e13 f w) h51 h190
        have h155 := p032t (e13 f w) h51 h190
        have h212 := p021f (e9 f w) h9 h233
        have h261 := p023f (e9 f w) h9 h233
        have h47 := p120f (e32 f w) h85 h148
        have h24 := p120f (e16 f w) h112 h148
        have h129 := p031t (e61 f w) h47 h206
        have h97 := p031t (e15 f w) h24 h206
        have h168 := p032t (e48 f w) h24 h203
        have h40 := p120f (e27 f w) h129 h155
        have h277 := p123f (e14 f w) h97 h139
        have h75 := p031t (e44 f w) h40 h241
        have h145 := p032t (e46 f w) h40 h276
        have h138 := p032t (e19 f w) h41 h277
        have h232 := p123f (e47 f w) h75 h168
        have h20 := p230f (e91 f w) h145 h243
        have h86 := p231f (e12 f w) h138 h253
        have h215 := p231t (e62 f w) h232 h261
        have h180 := p032t (e49 f w) h20 h212
        have h46 := p130t (e18 f w) h86 h261
        have h178 := p132f (e50 f w) h97 h215
        have h132 := p012f (e28 f w) h46 h97
        branch (f 42576)
          (fun h33 => node347 f w h33 h85 h139 h180 h206 h276)
          (fun h33 => node348 f w h33 h132 h139 h166 h178)))

lemma node166 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = true) (h203 : f 100644 = true) (h243 : f 25188 = false) (h255 : f 136356 = true) : False :=
  have h187 := p012t (e1 f w) h41 h74
  branch (f 21156)
    (fun h276 => branch (f 165444)
       (fun h91 => have h148 := p132f (e2 f w) h91 h276
        branch (f 140388)
          (fun h224 => node169 f w h0 h41 h74 h91 h148 h187 h203 h224 h243 h255 h276)
          (fun h224 => node224 f w h74 h91 h148 h187 h203 h224))
       (fun h91 => have h148 := p012t (e2 f w) h41 h91
        branch (f 140388)
          (fun h224 => node238 f w h0 h41 h91 h148 h187 h224 h243 h255 h276)
          (fun h224 => node251 f w h0 h41 h74 h91 h148 h187 h203 h224 h243 h255 h276)))
    (fun h276 => have h91 := p031t (e2 f w) h41 h276
     have h148 := p032t (e2 f w) h41 h276
     have h9 := p130t (e3 f w) h203 h276
     have h224 := p132t (e3 f w) h203 h276
     branch (f 37476)
       (fun h241 => have h40 := p230f (e44 f w) h187 h241
        have h75 := p231f (e44 f w) h187 h241
        have h20 := p230f (e88 f w) h148 h241
        have h271 := p023f (e45 f w) h9 h241
        have h206 := p021f (e4 f w) h0 h241
        have h253 := p023f (e4 f w) h0 h241
        have h92 := p031t (e46 f w) h40 h276
        have h145 := p032t (e46 f w) h40 h276
        have h8 := p130t (e24 f w) h206 h276
        have h223 := p132t (e24 f w) h206 h276
        have h190 := p021f (e5 f w) h8 h243
        branch (f 42384)
          (fun h51 => node314 f w h0 h8 h20 h51 h75 h91 h92 h145 h148 h187 h223 h224 h243 h253 h271)
          (fun h51 => node317 f w h9 h20 h51 h74 h145 h148 h190 h223 h253))
       (fun h241 => branch (f 68004)
          (fun h271 => node319 f w h0 h9 h41 h74 h148 h187 h203 h224 h243 h255 h271 h276)
          (fun h271 => node332 f w h0 h9 h41 h74 h91 h148 h187 h203 h224 h241 h243 h255 h271 h276)))

lemma node357 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h187 : f 68244 = true) (h224 : f 140388 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h233 := p013f (e7 f w) h51 h74
  have h231 := p123t (e8 f w) h71 h187
  have h212 := p021t (e9 f w) h9 h233
  Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231))

lemma node358 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = false) (h51 : f 42384 = true) (h91 : f 165444 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h271 : f 68004 = false) : False :=
  have h132 := p012t (e30 f w) h51 h91
  have h154 := p032t (e68 f w) h51 h191
  have h46 := p230f (e28 f w) h132 h271
  have h129 := p021f (e31 f w) h41 h154
  Bool.noConfusion (h129.symm.trans (p031t (e26 f w) h46 h203))

lemma node360 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h187 : f 68244 = true) (h224 : f 140388 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h233 := p013f (e7 f w) h51 h74
  have h231 := p123t (e8 f w) h71 h187
  have h212 := p021t (e9 f w) h9 h233
  Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231))

lemma node361 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = false) (h51 : f 42384 = true) (h91 : f 165444 = true) (h187 : f 68244 = true) (h191 : f 156708 = false) (h223 : f 164964 = true) (h224 : f 140388 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h72 := p031t (e25 f w) h51 h223
  have h180 := p032t (e25 f w) h51 h223
  have h86 := p031t (e12 f w) h51 h253
  have h138 := p032t (e12 f w) h51 h253
  have h264 := p013t (e30 f w) h51 h91
  have h99 := p021f (e19 f w) h41 h138
  have h277 := p023f (e19 f w) h41 h138
  have h212 := p031f (e10 f w) h0 h264
  have h231 := p032f (e10 f w) h0 h264
  have h47 := p130t (e21 f w) h99 h271
  have h229 := p032t (e20 f w) h9 h277
  have h261 := p013t (e9 f w) h9 h212
  have h71 := p231t (e8 f w) h187 h231
  have h46 := p130f (e17 f w) h72 h229
  have h85 := p031f (e32 f w) h47 h261
  have h145 := p132f (e18 f w) h86 h261
  have h178 := p132f (e6 f w) h71 h224
  have h139 := p012t (e11 f w) h51 h85
  have h114 := p231t (e51 f w) h145 h231
  branch (f 42576)
    (fun h33 => have h82 := p021f (e95 f w) h33 h180
     have h96 := p031f (e57 f w) h33 h191
     have h28 := p120t (e73 f w) h82 h187
     have h133 := p012t (e268 f w) h46 h96
     Bool.noConfusion (h133.symm.trans (p012f (e227 f w) h28 h114)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h200 := p023t (e39 f w) h33 h178
     have h268 := p123f (e181 f w) h81 h139
     have h4 := p130f (e121 f w) h200 h276
     Bool.noConfusion (h4.symm.trans (p230t (e247 f w) h243 h268)))

lemma node354 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h243 : f 25188 = true) (h276 : f 21156 = false) : False :=
  have h9 := p230f (e3 f w) h224 h276
  branch (f 37476)
    (fun h241 => have h253 := p023f (e4 f w) h0 h241
     branch (f 68004)
       (fun h271 => have h191 := p231f (e45 f w) h241 h271
        branch (f 42384)
          (fun h51 => node357 f w h0 h9 h51 h74 h187 h224)
          (fun h51 => node358 f w h41 h51 h91 h191 h203 h271))
       (fun h271 => have h8 := p230t (e5 f w) h243 h271
        have h191 := p031t (e45 f w) h9 h271
        have h223 := p032f (e24 f w) h8 h276
        branch (f 42384)
          (fun h51 => node360 f w h0 h9 h51 h74 h187 h224)
          (fun h51 => node361 f w h0 h9 h41 h51 h91 h187 h191 h223 h224 h243 h253 h271 h276)))
    (fun h241 => have h40 := p230t (e44 f w) h187 h241
     have h75 := p231t (e44 f w) h187 h241
     have h271 := p023t (e45 f w) h9 h241
     have h92 := p031f (e46 f w) h40 h276
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h168 := p012f (e47 f w) h51 h75
        have h47 := p120t (e8 f w) h71 h187
        have h99 := p231t (e48 f w) h168 h203
        Bool.noConfusion (h99.symm.trans (p031f (e21 f w) h47 h271)))
       (fun h51 => have h132 := p012t (e30 f w) h51 h91
        have h262 := p013t (e23 f w) h51 h92
        have h46 := p230f (e28 f w) h132 h271
        have h229 := p032f (e22 f w) h0 h262
        Bool.noConfusion (h229.symm.trans (p023t (e17 f w) h46 h187))))

lemma node370 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h114 : f 137604 = false) (h131 : f 170004 = false) (h180 : f 135828 = false) (h187 : f 68244 = true) (h243 : f 25188 = true) : False :=
  have h82 := p021f (e95 f w) h33 h180
  have h110 := p021f (e89 f w) h33 h131
  have h28 := p120t (e73 f w) h82 h187
  have h133 := p132t (e269 f w) h110 h243
  Bool.noConfusion (h133.symm.trans (p012f (e227 f w) h28 h114))

lemma node371 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h33 : f 42576 = true) (h132 : f 157716 = true) (h178 : f 148116 = true) (h197 : f 155940 = true) (h241 : f 37476 = false) : False :=
  have h200 := p023t (e39 f w) h33 h178
  have h240 := p023t (e35 f w) h33 h132
  have h3 := p120f (e66 f w) h200 h241
  have h254 := p023f (e270 f w) h0 h240
  Bool.noConfusion (h254.symm.trans (p013t (e271 f w) h3 h197))

lemma node376 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h112 : f 149892 = false) (h132 : f 157716 = false) (h178 : f 148116 = false) (h187 : f 68244 = true) (h241 : f 37476 = true) : False :=
  have h81 := p021f (e39 f w) h33 h178
  have h109 := p021f (e35 f w) h33 h132
  have h29 := p120t (e52 f w) h81 h187
  have h133 := p132t (e167 f w) h109 h241
  Bool.noConfusion (h133.symm.trans (p012f (e94 f w) h29 h112))

lemma node377 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h33 : f 42576 = true) (h85 : f 166212 = true) (h206 : f 76068 = true) (h233 : f 139620 = true) (h264 : f 135588 = false) : False :=
  have h213 := p013t (e34 f w) h33 h85
  have h144 := p032t (e70 f w) h33 h233
  have h183 := p032f (e132 f w) h20 h213
  have h80 := p231f (e272 f w) h144 h264
  Bool.noConfusion (h80.symm.trans (p231t (e141 f w) h183 h206))

lemma node367 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = false) : False :=
  have h9 := p120t (e3 f w) h203 h224
  branch (f 37476)
    (fun h241 => have h191 := p021f (e45 f w) h9 h241
     have h271 := p023f (e45 f w) h9 h241
     have h206 := p021f (e4 f w) h0 h241
     have h8 := p230t (e5 f w) h243 h271
     have h190 := p231t (e5 f w) h243 h271
     have h223 := p032f (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h85 := p031f (e11 f w) h51 h255
        have h112 := p031f (e13 f w) h51 h190
        have h155 := p032f (e13 f w) h51 h190
        have h24 := p230t (e15 f w) h166 h206
        have h97 := p231t (e15 f w) h166 h206
        have h261 := p123t (e32 f w) h85 h148
        have h229 := p123t (e16 f w) h112 h148
        have h212 := p031f (e9 f w) h9 h261
        have h232 := p032f (e62 f w) h8 h261
        have h197 := p021f (e20 f w) h9 h229
        have h262 := p023f (e22 f w) h0 h229
        have h40 := p230t (e27 f w) h155 h212
        have h129 := p231t (e27 f w) h155 h212
        have h75 := p031f (e44 f w) h40 h241
        have h92 := p031f (e46 f w) h40 h276
        have h145 := p032f (e46 f w) h40 h276
        have h154 := p012f (e31 f w) h41 h129
        have h168 := p132t (e47 f w) h75 h232
        have h131 := p132t (e23 f w) h92 h262
        have h20 := p230t (e91 f w) h145 h243
        have h114 := p231t (e68 f w) h154 h191
        have h99 := p021f (e48 f w) h24 h168
        have h178 := p012f (e50 f w) h20 h97
        have h231 := p013f (e51 f w) h24 h114
        have h180 := p132t (e49 f w) h99 h212
        have h264 := p123t (e10 f w) h212 h231
        have h132 := p032f (e30 f w) h51 h264
        branch (f 42576)
          (fun h33 => node370 f w h33 h114 h131 h180 h187 h243)
          (fun h33 => node371 f w h0 h33 h132 h178 h197 h241))
       (fun h51 => have h72 := p031t (e25 f w) h51 h223
        have h264 := p013t (e30 f w) h51 h91
        have h154 := p032t (e68 f w) h51 h191
        have h212 := p031f (e10 f w) h0 h264
        have h129 := p021f (e31 f w) h41 h154
        have h155 := p132t (e27 f w) h129 h212
        have h46 := p130t (e26 f w) h129 h203
        have h112 := p231f (e13 f w) h155 h190
        have h229 := p013f (e17 f w) h46 h72
        Bool.noConfusion (h229.symm.trans (p123t (e16 f w) h112 h148))))
    (fun h241 => have h40 := p230t (e44 f w) h187 h241
     have h75 := p231t (e44 f w) h187 h241
     have h20 := p230t (e88 f w) h148 h241
     have h92 := p031f (e46 f w) h40 h276
     have h145 := p032f (e46 f w) h40 h276
     have h123 := p231t (e91 f w) h145 h243
     branch (f 42384)
       (fun h51 => have h168 := p012f (e47 f w) h51 h75
        have h85 := p031f (e11 f w) h51 h255
        have h197 := p013f (e92 f w) h51 h123
        have h99 := p231t (e48 f w) h168 h203
        have h47 := p120t (e32 f w) h85 h148
        have h277 := p013f (e19 f w) h41 h99
        have h131 := p012f (e21 f w) h47 h99
        have h229 := p132t (e20 f w) h197 h277
        have h262 := p123t (e23 f w) h92 h131
        Bool.noConfusion (h262.symm.trans (p023f (e22 f w) h0 h229)))
       (fun h51 => have h178 := p032t (e6 f w) h51 h224
        have h132 := p012t (e30 f w) h51 h91
        have h264 := p013t (e30 f w) h51 h91
        have h131 := p012t (e23 f w) h51 h92
        have h262 := p013t (e23 f w) h51 h92
        have h215 := p023f (e50 f w) h20 h178
        have h231 := p032f (e10 f w) h0 h264
        have h229 := p032f (e22 f w) h0 h262
        have h47 := p230t (e8 f w) h187 h231
        have h112 := p231t (e16 f w) h148 h229
        have h99 := p021f (e21 f w) h47 h131
        have h271 := p023f (e21 f w) h47 h131
        have h168 := p132t (e48 f w) h99 h203
        have h8 := p230t (e5 f w) h243 h271
        have h232 := p123f (e47 f w) h75 h168
        have h206 := p031f (e24 f w) h8 h276
        have h261 := p123t (e62 f w) h215 h232
        have h85 := p031f (e32 f w) h47 h261
        have h233 := p032f (e9 f w) h9 h261
        branch (f 42576)
          (fun h33 => node376 f w h33 h112 h132 h178 h187 h241)
          (fun h33 => node377 f w h20 h33 h85 h206 h233 h264)))

lemma node383 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h86 : f 141636 = false) (h131 : f 170004 = false) (h180 : f 135828 = false) (h187 : f 68244 = true) (h276 : f 21156 = true) : False :=
  have h82 := p021f (e95 f w) h33 h180
  have h110 := p021f (e89 f w) h33 h131
  have h28 := p120t (e73 f w) h82 h187
  have h167 := p132t (e232 f w) h110 h276
  Bool.noConfusion (h167.symm.trans (p012f (e75 f w) h28 h86))

lemma node384 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h33 : f 42576 = true) (h132 : f 157716 = true) (h178 : f 148116 = true) (h197 : f 155940 = true) (h241 : f 37476 = false) : False :=
  have h200 := p023t (e39 f w) h33 h178
  have h240 := p023t (e35 f w) h33 h132
  have h3 := p120f (e66 f w) h200 h241
  have h254 := p023f (e270 f w) h0 h240
  Bool.noConfusion (h254.symm.trans (p013t (e271 f w) h3 h197))

lemma node387 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h75 : f 157188 = false) (h145 : f 100884 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h168 := p012f (e47 f w) h51 h75
  have h231 := p123t (e8 f w) h71 h187
  have h24 := p230t (e48 f w) h168 h203
  Bool.noConfusion (h24.symm.trans (p230f (e51 f w) h145 h231))

lemma node388 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h51 : f 42384 = true) (h75 : f 157188 = false) (h92 : f 140868 = true) (h145 : f 100884 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) : False :=
  have h262 := p013t (e23 f w) h51 h92
  have h215 := p031f (e22 f w) h0 h262
  have h229 := p032f (e22 f w) h0 h262
  have h46 := p230t (e17 f w) h187 h229
  have h86 := p021f (e18 f w) h46 h145
  have h261 := p023f (e18 f w) h46 h145
  have h138 := p012t (e12 f w) h51 h86
  have h232 := p132t (e62 f w) h215 h261
  have h99 := p021f (e19 f w) h41 h138
  have h168 := p132f (e47 f w) h75 h232
  Bool.noConfusion (h168.symm.trans (p132t (e48 f w) h99 h203))

lemma node390 (f : Nat → Bool) (w : Law f) (h74 : f 169476 = false) (h123 : f 136836 = false) (h174 : f 41364 = false) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) : False :=
  have h68 := p120f (e120 f w) h74 h174
  have h79 := p231f (e137 f w) h174 h224
  have h156 := p032t (e122 f w) h68 h203
  have h44 := p130t (e152 f w) h79 h241
  Bool.noConfusion (h44.symm.trans (p120f (e153 f w) h123 h156))

lemma node396 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h38 : f 76368 = false) (h68 : f 72336 = false) (h92 : f 140868 = false) (h123 : f 136836 = false) (h145 : f 100884 = true) (h200 : f 140580 = false) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h267 : f 24996 = false) (h276 : f 21156 = true) : False :=
  have h49 := p130f (e218 f w) h92 h267
  have h133 := p132f (e218 f w) h92 h267
  have h10 := p130f (e216 f w) h123 h267
  have h167 := p132f (e216 f w) h123 h267
  have h244 := p032f (e219 f w) h9 h267
  have h31 := p230t (e269 f w) h133 h243
  have h63 := p230t (e274 f w) h167 h241
  have h183 := p032f (e240 f w) h31 h200
  have h73 := p021t (e134 f w) h49 h183
  have h78 := p231t (e172 f w) h183 h244
  have h113 := p021t (e213 f w) h10 h183
  have h163 := p012f (e133 f w) h68 h73
  have h223 := p013f (e275 f w) h63 h78
  have h130 := p012f (e276 f w) h38 h113
  have h18 := p230t (e147 f w) h163 h276
  have h206 := p231t (e24 f w) h223 h276
  have h35 := p230t (e144 f w) h130 h243
  have h259 := p013f (e277 f w) h18 h123
  have h80 := p031f (e141 f w) h35 h206
  have h3 := p230t (e66 f w) h241 h259
  have h265 := p123t (e142 f w) h80 h145
  Bool.noConfusion (h265.symm.trans (p023f (e236 f w) h3 h224))

lemma node397 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h38 : f 76368 = false) (h40 : f 169104 = false) (h74 : f 169476 = false) (h123 : f 136836 = false) (h145 : f 100884 = true) (h148 : f 76308 = true) (h174 : f 41364 = true) (h187 : f 68244 = true) (h194 : f 104484 = true) (h224 : f 140388 = false) (h227 : f 100452 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h267 : f 24996 = true) (h276 : f 21156 = true) : False :=
  have h61 := p230t (e125 f w) h148 h267
  have h80 := p231t (e125 f w) h148 h267
  have h15 := p230t (e60 f w) h187 h267
  have h100 := p231t (e60 f w) h187 h267
  have h244 := p132t (e219 f w) h194 h267
  have h213 := p231t (e58 f w) h227 h267
  have h79 := p031f (e137 f w) h61 h224
  have h181 := p012f (e222 f w) h38 h80
  have h127 := p031f (e278 f w) h15 h255
  have h78 := p031f (e172 f w) h40 h244
  have h95 := p031f (e132 f w) h20 h213
  have h44 := p130t (e152 f w) h79 h241
  have h70 := p231t (e279 f w) h181 h227
  have h63 := p120t (e275 f w) h78 h174
  have h223 := p123t (e275 f w) h78 h174
  have h32 := p120t (e130 f w) h95 h174
  have h247 := p013f (e165 f w) h44 h74
  have h217 := p013f (e153 f w) h44 h123
  have h167 := p012f (e274 f w) h63 h70
  have h265 := p013f (e142 f w) h63 h80
  have h234 := p013f (e128 f w) h32 h100
  have h110 := p231t (e232 f w) h167 h276
  have h10 := p230t (e216 f w) h167 h267
  have h13 := p130t (e280 f w) h127 h265
  have h191 := p231t (e123 f w) h247 h265
  have h50 := p230t (e138 f w) h167 h234
  have h163 := p132t (e281 f w) h78 h234
  have h73 := p031f (e135 f w) h50 h223
  have h128 := p021f (e221 f w) h13 h163
  have h67 := p130t (e282 f w) h73 h243
  branch (f 137604)
    (fun h114 => have h258 := p013f (e154 f w) h10 h114
     have h185 := p012f (e226 f w) h13 h114
     have h154 := p132f (e68 f w) h114 h191
     have h2 := p230t (e263 f w) h247 h258
     have h220 := p123t (e283 f w) h73 h185
     have h216 := p123t (e284 f w) h128 h154
     Bool.noConfusion (h216.symm.trans (p021f (e179 f w) h2 h220)))
    (fun h114 => have h231 := p123t (e51 f w) h114 h145
     have h153 := p132t (e158 f w) h114 h217
     have h173 := p032f (e159 f w) h67 h231
     have h62 := p120f (e285 f w) h110 h153
     Bool.noConfusion (h62.symm.trans (p120t (e286 f w) h79 h173)))

lemma node391 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h20 : f 173136 = false) (h40 : f 169104 = false) (h74 : f 169476 = false) (h75 : f 157188 = false) (h91 : f 165444 = false) (h92 : f 140868 = false) (h123 : f 136836 = false) (h145 : f 100884 = true) (h148 : f 76308 = true) (h174 : f 41364 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = true) : False :=
  branch (f 100452)
    (fun h227 => have h68 := p130f (e120 f w) h74 h227
     have h267 := p023f (e58 f w) h0 h227
     have h156 := p032t (e122 f w) h68 h203
     have h61 := p230t (e125 f w) h148 h267
     have h44 := p120f (e153 f w) h123 h156
     have h79 := p031f (e137 f w) h61 h224
     Bool.noConfusion (h79.symm.trans (p031t (e152 f w) h44 h241)))
    (fun h227 => have h68 := p230t (e120 f w) h174 h227
     have h200 := p231t (e121 f w) h227 h276
     branch (f 104484)
       (fun h194 => have h38 := p130f (e273 f w) h91 h194
        have h267 := p013f (e219 f w) h9 h194
        have h181 := p032t (e222 f w) h38 h203
        have h213 := p231t (e58 f w) h227 h267
        have h45 := p120f (e163 f w) h75 h181
        have h95 := p031f (e132 f w) h20 h213
        Bool.noConfusion (h95.symm.trans (p031t (e243 f w) h45 h276)))
       (fun h194 => have h38 := p230t (e273 f w) h174 h194
        branch (f 24996)
          (fun h267 => node396 f w h9 h38 h68 h92 h123 h145 h200 h224 h241 h243 h267 h276)
          (fun h267 => node397 f w h20 h38 h40 h74 h123 h145 h148 h174 h187 h194 h224 h227 h241 h243 h255 h267 h276)))

lemma node379 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h91 : f 165444 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = true) : False :=
  have h148 := p012f (e2 f w) h41 h91
  branch (f 37476)
    (fun h241 => have h191 := p021f (e45 f w) h9 h241
     have h271 := p023f (e45 f w) h9 h241
     have h206 := p021f (e4 f w) h0 h241
     have h253 := p023f (e4 f w) h0 h241
     have h223 := p132t (e24 f w) h206 h276
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h72 := p031f (e25 f w) h51 h223
        have h180 := p032f (e25 f w) h51 h223
        have h85 := p031f (e11 f w) h51 h255
        have h231 := p123t (e8 f w) h71 h187
        have h46 := p120t (e17 f w) h72 h187
        have h261 := p123t (e32 f w) h85 h148
        have h212 := p021f (e10 f w) h0 h231
        have h86 := p031f (e18 f w) h46 h261
        have h99 := p231t (e49 f w) h180 h212
        have h138 := p132t (e12 f w) h86 h253
        Bool.noConfusion (h138.symm.trans (p012f (e19 f w) h41 h99)))
       (fun h51 => have h86 := p031t (e12 f w) h51 h253
        have h138 := p032t (e12 f w) h51 h253
        have h114 := p031t (e68 f w) h51 h191
        have h154 := p032t (e68 f w) h51 h191
        have h99 := p021f (e19 f w) h41 h138
        have h129 := p021f (e31 f w) h41 h154
        have h215 := p023f (e31 f w) h41 h154
        have h24 := p130t (e48 f w) h99 h203
        have h131 := p132t (e21 f w) h99 h271
        have h46 := p130t (e26 f w) h129 h203
        have h151 := p132t (e61 f w) h129 h206
        have h145 := p012f (e51 f w) h24 h114
        have h231 := p013f (e51 f w) h24 h114
        have h92 := p231t (e46 f w) h145 h276
        have h123 := p231t (e91 f w) h145 h243
        have h71 := p231t (e8 f w) h187 h231
        have h262 := p123f (e23 f w) h92 h131
        have h197 := p123f (e92 f w) h123 h151
        have h178 := p132f (e6 f w) h71 h224
        have h229 := p132t (e22 f w) h215 h262
        have h97 := p231t (e50 f w) h178 h215
        have h72 := p031f (e17 f w) h46 h229
        have h132 := p012f (e28 f w) h46 h97
        have h180 := p012t (e25 f w) h51 h72
        branch (f 42576)
          (fun h33 => node383 f w h33 h86 h131 h180 h187 h276)
          (fun h33 => node384 f w h0 h33 h132 h178 h197 h241)))
    (fun h241 => have h40 := p230t (e44 f w) h187 h241
     have h75 := p231t (e44 f w) h187 h241
     have h20 := p230t (e88 f w) h148 h241
     branch (f 100884)
       (fun h145 => have h92 := p021f (e46 f w) h40 h145
        branch (f 42384)
          (fun h51 => node387 f w h51 h75 h145 h187 h203 h224)
          (fun h51 => node388 f w h0 h41 h51 h75 h92 h145 h187 h203))
       (fun h145 => have h92 := p231t (e46 f w) h145 h276
        have h123 := p231t (e91 f w) h145 h243
        branch (f 41364)
          (fun h174 => node390 f w h74 h123 h174 h203 h224 h241)
          (fun h174 => node391 f w h0 h9 h20 h40 h74 h75 h91 h92 h123 h145 h148 h174 h187 h203 h224 h241 h243 h255 h276)))

lemma node406 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h75 : f 157188 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h271 : f 68004 = false) : False :=
  have h253 := p013f (e4 f w) h0 h206
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h168 := p012f (e47 f w) h51 h75
        have h47 := p120t (e8 f w) h71 h187
        have h99 := p231t (e48 f w) h168 h203
        Bool.noConfusion (h99.symm.trans (p031f (e21 f w) h47 h271)))
       (fun h51 => have h138 := p032t (e12 f w) h51 h253
        have h112 := p031t (e13 f w) h51 h190
        have h99 := p021f (e19 f w) h41 h138
        have h24 := p120f (e16 f w) h112 h148
        Bool.noConfusion (h24.symm.trans (p130t (e48 f w) h99 h203))))
    (fun h8 => branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h232 := p013f (e47 f w) h51 h75
        have h47 := p120t (e8 f w) h71 h187
        have h261 := p023t (e62 f w) h8 h232
        Bool.noConfusion (h261.symm.trans (p023f (e32 f w) h47 h148)))
       (fun h51 => have h138 := p032t (e12 f w) h51 h253
        have h264 := p013t (e30 f w) h51 h91
        have h277 := p023f (e19 f w) h41 h138
        have h231 := p032f (e10 f w) h0 h264
        Bool.noConfusion (h231.symm.trans (p032t (e29 f w) h8 h277))))

lemma node413 (f : Nat → Bool) (w : Law f) (h75 : f 157188 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h8 := p130t (e24 f w) h206 h276
  have h190 := p031f (e5 f w) h8 h271
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h168 := p012f (e47 f w) h51 h75
     have h47 := p120t (e8 f w) h71 h187
     have h99 := p231t (e48 f w) h168 h203
     Bool.noConfusion (h99.symm.trans (p031f (e21 f w) h47 h271)))
    (fun h51 => have h132 := p012t (e30 f w) h51 h91
     have h112 := p031t (e13 f w) h51 h190
     have h46 := p230f (e28 f w) h132 h271
     have h229 := p123f (e16 f w) h112 h148
     Bool.noConfusion (h229.symm.trans (p023t (e17 f w) h46 h187)))

lemma node417 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h271 : f 68004 = true) (h276 : f 21156 = true) : False :=
  have h253 := p013f (e4 f w) h0 h206
  have h223 := p012f (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h233 := p013f (e7 f w) h51 h74
     have h47 := p120t (e8 f w) h71 h187
     have h231 := p123t (e8 f w) h71 h187
     have h261 := p023f (e32 f w) h47 h148
     have h212 := p021f (e10 f w) h0 h231
     Bool.noConfusion (h212.symm.trans (p231t (e9 f w) h233 h261)))
    (fun h51 => have h180 := p032t (e25 f w) h51 h223
     have h86 := p031t (e12 f w) h51 h253
     have h138 := p032t (e12 f w) h51 h253
     have h264 := p013t (e30 f w) h51 h91
     have h99 := p021f (e19 f w) h41 h138
     have h231 := p032f (e10 f w) h0 h264
     have h24 := p130t (e48 f w) h99 h203
     have h47 := p130t (e21 f w) h99 h271
     have h131 := p132t (e21 f w) h99 h271
     have h71 := p231t (e8 f w) h187 h231
     have h229 := p023f (e16 f w) h24 h148
     have h85 := p021f (e32 f w) h47 h148
     have h178 := p132f (e6 f w) h71 h224
     branch (f 42576)
       (fun h33 => have h82 := p021f (e95 f w) h33 h180
        have h110 := p021f (e89 f w) h33 h131
        have h28 := p120t (e73 f w) h82 h187
        have h167 := p132t (e232 f w) h110 h276
        Bool.noConfusion (h167.symm.trans (p012f (e75 f w) h28 h86)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h213 := p013t (e34 f w) h33 h85
        have h30 := p130f (e110 f w) h81 h206
        have h127 := p031f (e264 f w) h41 h213
        Bool.noConfusion (h127.symm.trans (p031t (e266 f w) h30 h229))))

lemma node422 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h40 : f 169104 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h206 : f 76068 = true) (h276 : f 21156 = true) : False :=
  have h223 := p132t (e24 f w) h206 h276
  branch (f 42384)
    (fun h51 => have h72 := p031f (e25 f w) h51 h223
     have h166 := p012f (e7 f w) h51 h74
     have h229 := p123t (e17 f w) h72 h187
     have h24 := p230t (e15 f w) h166 h206
     Bool.noConfusion (h24.symm.trans (p230f (e16 f w) h148 h229)))
    (fun h51 => have h264 := p013t (e30 f w) h51 h91
     have h212 := p031f (e10 f w) h0 h264
     have h231 := p032f (e10 f w) h0 h264
     have h47 := p230t (e8 f w) h187 h231
     have h85 := p021f (e32 f w) h47 h148
     have h261 := p023f (e32 f w) h47 h148
     have h139 := p012t (e11 f w) h51 h85
     have h233 := p132t (e9 f w) h212 h261
     have h97 := p021f (e14 f w) h40 h139
     have h166 := p132f (e7 f w) h74 h233
     Bool.noConfusion (h166.symm.trans (p132t (e15 f w) h97 h206)))

lemma node400 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h187 : f 68244 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h243 : f 25188 = true) (h276 : f 21156 = true) : False :=
  have h148 := p132t (e2 f w) h91 h276
  branch (f 37476)
    (fun h241 => have h20 := p230f (e88 f w) h148 h241
     have h191 := p021f (e45 f w) h9 h241
     have h206 := p021f (e4 f w) h0 h241
     have h253 := p023f (e4 f w) h0 h241
     have h145 := p032t (e91 f w) h20 h243
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h166 := p012f (e7 f w) h51 h74
        have h231 := p123t (e8 f w) h71 h187
        have h24 := p230t (e15 f w) h166 h206
        Bool.noConfusion (h24.symm.trans (p230f (e51 f w) h145 h231)))
       (fun h51 => have h86 := p031t (e12 f w) h51 h253
        have h154 := p032t (e68 f w) h51 h191
        have h46 := p120f (e18 f w) h86 h145
        have h129 := p021f (e31 f w) h41 h154
        Bool.noConfusion (h129.symm.trans (p031t (e26 f w) h46 h203))))
    (fun h241 => have h40 := p230t (e44 f w) h187 h241
     have h75 := p231t (e44 f w) h187 h241
     branch (f 68004)
       (fun h271 => branch (f 76068)
          (fun h206 => node406 f w h0 h41 h75 h91 h148 h187 h203 h206 h224 h271)
          (fun h206 => node413 f w h75 h91 h148 h187 h203 h206 h224 h271 h276))
       (fun h271 => have h8 := p230t (e5 f w) h243 h271
        branch (f 76068)
          (fun h206 => node417 f w h0 h8 h41 h74 h91 h148 h187 h203 h206 h224 h271 h276)
          (fun h206 => node422 f w h0 h40 h74 h91 h148 h187 h206 h276)))

lemma node433 (f : Nat → Bool) (w : Law f) (h72 : f 157956 = false) (h132 : f 157716 = true) (h138 : f 168468 = false) (h196 : f 168228 = true) (h220 : f 168036 = false) : False :=
  have h55 := p130f (e182 f w) h72 h220
  have h184 := p132f (e182 f w) h72 h220
  have h268 := p023t (e205 f w) h55 h132
  have h82 := p231t (e201 f w) h184 h196
  Bool.noConfusion (h82.symm.trans (p231f (e96 f w) h138 h268))

lemma node434 (f : Nat → Bool) (w : Law f) (h121 : f 149124 = true) (h138 : f 168468 = false) (h139 : f 156180 = true) (h206 : f 76068 = true) (h220 : f 168036 = true) (h261 : f 22692 = false) : False :=
  have h136 := p132t (e40 f w) h121 h220
  have h278 := p123t (e183 f w) h206 h220
  have h95 := p231f (e197 f w) h136 h261
  have h42 := p230f (e185 f w) h138 h278
  Bool.noConfusion (h42.symm.trans (p120t (e101 f w) h95 h139))

lemma node439 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h40 : f 169104 = true) (h148 : f 76308 = true) (h154 : f 164436 = false) (h190 : f 168996 = false) (h215 : f 75300 = false) : False :=
  have h129 := p231f (e31 f w) h154 h215
  have h229 := p012f (e22 f w) h0 h215
  have h155 := p012t (e27 f w) h40 h129
  have h112 := p231t (e16 f w) h148 h229
  Bool.noConfusion (h112.symm.trans (p231f (e13 f w) h155 h190))

lemma node443 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h41 : f 156816 = true) (h85 : f 166212 = false) (h180 : f 135828 = false) (h203 : f 100644 = true) (h229 : f 39012 = false) : False :=
  have h82 := p021f (e95 f w) h33 h180
  have h213 := p013f (e34 f w) h33 h85
  have h30 := p130t (e177 f w) h82 h203
  have h127 := p031t (e264 f w) h41 h213
  Bool.noConfusion (h127.symm.trans (p031f (e266 f w) h30 h229))

lemma node444 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h145 : f 100884 = true) (h154 : f 164436 = false) (h178 : f 148116 = true) (h187 : f 68244 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h200 := p023t (e39 f w) h33 h178
  have h29 := p120f (e52 f w) h81 h187
  have h103 := p231f (e41 f w) h154 h200
  Bool.noConfusion (h103.symm.trans (p021t (e112 f w) h29 h145))

lemma node446 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h47 : f 156048 = false) (h74 : f 169476 = false) (h75 : f 157188 = true) (h86 : f 141636 = false) (h178 : f 148116 = false) (h180 : f 135828 = true) (h206 : f 76068 = true) : False :=
  have h81 := p021f (e39 f w) h33 h178
  have h160 := p012f (e114 f w) h33 h86
  have h188 := p132t (e110 f w) h81 h206
  have h235 := p123t (e262 f w) h75 h160
  have h42 := p120f (e287 f w) h74 h188
  have h79 := p031f (e288 f w) h47 h235
  Bool.noConfusion (h79.symm.trans (p021t (e103 f w) h42 h180))

lemma node447 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h131 : f 170004 = true) (h138 : f 168468 = false) (h168 : f 137364 = false) (h180 : f 135828 = true) : False :=
  have h82 := p021t (e95 f w) h33 h180
  have h199 := p023t (e95 f w) h33 h180
  have h268 := p123f (e96 f w) h82 h138
  have h89 := p231f (e260 f w) h168 h199
  Bool.noConfusion (h89.symm.trans (p231t (e289 f w) h131 h268))

lemma node440 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h9 : f 92736 = true) (h40 : f 169104 = true) (h41 : f 156816 = true) (h51 : f 42384 = true) (h74 : f 169476 = false) (h75 : f 157188 = true) (h86 : f 141636 = false) (h138 : f 168468 = false) (h154 : f 164436 = false) (h168 : f 137364 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h215 : f 75300 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h243 : f 25188 = true) (h271 : f 68004 = false) : False :=
  have h261 := p013t (e62 f w) h8 h215
  have h145 := p132f (e18 f w) h86 h261
  have h92 := p021t (e46 f w) h40 h145
  have h20 := p230t (e91 f w) h145 h243
  have h121 := p031f (e88 f w) h20 h241
  have h196 := p013t (e33 f w) h51 h121
  branch (f 67236)
    (fun h277 => have h99 := p231f (e19 f w) h138 h277
     have h231 := p132f (e29 f w) h196 h277
     have h24 := p130t (e48 f w) h99 h203
     branch (f 39492)
       (fun h97 => have h178 := p012f (e50 f w) h20 h97
        have h166 := p012f (e15 f w) h24 h97
        have h139 := p132f (e14 f w) h97 h277
        have h71 := p021t (e6 f w) h51 h178
        have h233 := p023t (e7 f w) h51 h166
        have h85 := p021t (e11 f w) h51 h139
        have h47 := p120f (e8 f w) h71 h187
        have h212 := p231f (e9 f w) h233 h261
        have h131 := p012t (e21 f w) h47 h99
        have h180 := p132t (e49 f w) h99 h212
        have h262 := p123f (e23 f w) h92 h131
        have h229 := p132t (e22 f w) h215 h262
        branch (f 42576)
          (fun h33 => node443 f w h33 h41 h85 h180 h203 h229)
          (fun h33 => node444 f w h33 h145 h154 h178 h187))
       (fun h97 => have h178 := p132t (e50 f w) h97 h215
        have h166 := p132t (e15 f w) h97 h206
        have h71 := p231f (e6 f w) h178 h224
        have h233 := p123f (e7 f w) h74 h166
        have h47 := p130t (e8 f w) h71 h231
        have h212 := p021t (e9 f w) h9 h233
        have h131 := p032f (e21 f w) h47 h271
        have h180 := p032f (e49 f w) h20 h212
        branch (f 42576)
          (fun h33 => node446 f w h33 h47 h74 h75 h86 h178 h180 h206)
          (fun h33 => node447 f w h33 h131 h138 h168 h180)))
    (fun h277 => have h97 := p031t (e14 f w) h40 h277
     have h231 := p032t (e29 f w) h8 h277
     have h178 := p012f (e50 f w) h20 h97
     have h71 := p231f (e8 f w) h187 h231
     Bool.noConfusion (h71.symm.trans (p021t (e6 f w) h51 h178)))

lemma node430 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h40 : f 169104 = true) (h41 : f 156816 = true) (h74 : f 169476 = false) (h75 : f 157188 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) (h255 : f 136356 = false) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h191 := p231f (e45 f w) h241 h271
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     have h223 := p032f (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h178 := p032f (e6 f w) h51 h224
        have h166 := p012f (e7 f w) h51 h74
        have h233 := p013f (e7 f w) h51 h74
        have h85 := p031f (e11 f w) h51 h255
        have h139 := p032f (e11 f w) h51 h255
        have h132 := p012f (e30 f w) h51 h91
        have h97 := p231t (e15 f w) h166 h206
        have h212 := p021t (e9 f w) h9 h233
        have h261 := p023t (e9 f w) h9 h233
        have h47 := p120t (e32 f w) h85 h148
        have h277 := p023t (e14 f w) h40 h139
        have h46 := p130f (e28 f w) h97 h271
        have h215 := p031f (e62 f w) h8 h261
        have h99 := p031f (e21 f w) h47 h271
        have h196 := p031f (e29 f w) h8 h277
        have h152 := p032t (e26 f w) h46 h203
        have h20 := p230t (e50 f w) h178 h215
        have h138 := p012t (e19 f w) h41 h99
        have h121 := p021f (e33 f w) h51 h152
        have h180 := p032f (e49 f w) h20 h212
        have h72 := p231t (e25 f w) h180 h223
        branch (f 168036)
          (fun h220 => node433 f w h72 h132 h138 h196 h220)
          (fun h220 => node434 f w h121 h138 h139 h206 h220 h261))
       (fun h51 => have h72 := p031t (e25 f w) h51 h223
        have h232 := p013t (e47 f w) h51 h75
        have h155 := p032t (e13 f w) h51 h190
        have h46 := p120f (e17 f w) h72 h187
        have h261 := p023f (e62 f w) h8 h232
        have h129 := p031t (e26 f w) h46 h203
        have h212 := p031t (e9 f w) h9 h261
        Bool.noConfusion (h212.symm.trans (p123f (e27 f w) h129 h155))))
    (fun h8 => have h190 := p021t (e5 f w) h8 h243
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h233 := p013f (e7 f w) h51 h74
        have h97 := p231t (e15 f w) h166 h206
        have h212 := p021t (e9 f w) h9 h233
        have h46 := p130f (e28 f w) h97 h271
        have h231 := p012f (e10 f w) h0 h212
        have h152 := p032t (e26 f w) h46 h203
        have h196 := p021t (e29 f w) h8 h231
        Bool.noConfusion (h196.symm.trans (p023f (e33 f w) h51 h152)))
       (fun h51 => have h168 := p012t (e47 f w) h51 h75
        have h86 := p031t (e12 f w) h51 h253
        have h138 := p032t (e12 f w) h51 h253
        have h154 := p032t (e68 f w) h51 h191
        branch (f 75300)
          (fun h215 => node439 f w h0 h40 h148 h154 h190 h215)
          (fun h215 => node440 f w h8 h9 h40 h41 h51 h74 h75 h86 h138 h154 h168 h187 h203 h206 h215 h224 h241 h243 h271)))

lemma node449 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h41 : f 156816 = true) (h74 : f 169476 = false) (h75 : f 157188 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h241 : f 37476 = false) (h243 : f 25188 = true) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h8 := p230t (e5 f w) h243 h271
  have h191 := p031t (e45 f w) h9 h271
  have h223 := p032f (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h233 := p013f (e7 f w) h51 h74
     have h154 := p032f (e68 f w) h51 h191
     have h261 := p023t (e9 f w) h9 h233
     have h215 := p023t (e31 f w) h41 h154
     Bool.noConfusion (h215.symm.trans (p031f (e62 f w) h8 h261)))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h232 := p013t (e47 f w) h51 h75
     have h46 := p120f (e17 f w) h72 h187
     have h229 := p123f (e17 f w) h72 h187
     have h215 := p021f (e62 f w) h8 h232
     have h261 := p023f (e62 f w) h8 h232
     have h97 := p031t (e28 f w) h46 h271
     have h24 := p230t (e16 f w) h148 h229
     have h277 := p023t (e20 f w) h9 h229
     have h166 := p012f (e15 f w) h24 h97
     have h196 := p031f (e29 f w) h8 h277
     have h121 := p031t (e33 f w) h51 h196
     branch (f 168036)
       (fun h220 => have h184 := p132f (e182 f w) h72 h220
        have h136 := p132f (e40 f w) h121 h220
        have h45 := p230t (e184 f w) h184 h243
        have h95 := p231t (e197 f w) h136 h261
        Bool.noConfusion (h95.symm.trans (p031f (e243 f w) h45 h276)))
       (fun h220 => have h175 := p132t (e250 f w) h75 h220
        have h3 := p120t (e251 f w) h215 h220
        have h88 := p231f (e79 f w) h175 h191
        have h200 := p021f (e66 f w) h3 h241
        Bool.noConfusion (h200.symm.trans (p123t (e53 f w) h88 h166))))

lemma node455 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h20 : f 173136 = false) (h74 : f 169476 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h243 : f 25188 = true) (h276 : f 21156 = false) : False :=
  have h8 := p130f (e24 f w) h206 h276
  have h223 := p132f (e24 f w) h206 h276
  have h190 := p021t (e5 f w) h8 h243
  branch (f 42384)
    (fun h51 => have h233 := p013f (e7 f w) h51 h74
     have h196 := p013f (e33 f w) h51 h121
     have h212 := p021t (e9 f w) h9 h233
     have h231 := p012t (e29 f w) h8 h196
     Bool.noConfusion (h231.symm.trans (p012f (e10 f w) h0 h212)))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h180 := p032t (e25 f w) h51 h223
     have h46 := p120f (e17 f w) h72 h187
     have h229 := p123f (e17 f w) h72 h187
     have h99 := p021f (e49 f w) h20 h180
     have h212 := p023f (e49 f w) h20 h180
     have h129 := p031t (e26 f w) h46 h203
     have h152 := p032t (e26 f w) h46 h203
     have h24 := p230t (e16 f w) h148 h229
     have h112 := p231t (e16 f w) h148 h229
     have h277 := p023t (e20 f w) h9 h229
     have h47 := p130f (e61 f w) h129 h206
     have h196 := p123f (e33 f w) h121 h152
     have h166 := p032f (e15 f w) h24 h206
     have h155 := p132f (e13 f w) h112 h190
     have h85 := p021t (e32 f w) h47 h148
     have h131 := p012t (e21 f w) h47 h99
     have h231 := p012t (e29 f w) h8 h196
     have h40 := p230t (e27 f w) h155 h212
     have h71 := p231f (e8 f w) h187 h231
     have h75 := p021f (e44 f w) h40 h187
     have h178 := p012t (e6 f w) h51 h71
     have h215 := p023f (e50 f w) h20 h178
     branch (f 168036)
       (fun h220 => have h184 := p132f (e182 f w) h72 h220
        have h5 := p230f (e196 f w) h220 h277
        have h57 := p120t (e238 f w) h71 h184
        have h250 := p013t (e253 f w) h5 h212
        Bool.noConfusion (h250.symm.trans (p013f (e87 f w) h57 h85)))
       (fun h220 => have h175 := p132t (e250 f w) h75 h220
        have h272 := p123t (e251 f w) h215 h220
        have h78 := p231f (e252 f w) h175 h231
        have h48 := p230f (e254 f w) h131 h272
        Bool.noConfusion (h48.symm.trans (p120t (e255 f w) h78 h166))))

lemma node464 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h33 : f 42576 = false) (h75 : f 157188 = false) (h92 : f 140868 = true) (h178 : f 148116 = true) (h180 : f 135828 = false) (h191 : f 156708 = false) (h203 : f 100644 = true) : False :=
  have h82 := p021f (e95 f w) h33 h180
  have h172 := p032f (e57 f w) h33 h191
  have h189 := p132t (e177 f w) h82 h203
  have h193 := p123t (e290 f w) h92 h172
  have h42 := p120f (e203 f w) h75 h189
  have h246 := p012f (e291 f w) h8 h193
  Bool.noConfusion (h246.symm.trans (p023t (e186 f w) h42 h178))

lemma node465 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h74 : f 169476 = false) (h123 : f 136836 = true) (h178 : f 148116 = true) (h229 : f 39012 = true) (h271 : f 68004 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h221 := p013t (e116 f w) h33 h123
  have h59 := p130f (e292 f w) h81 h271
  have h175 := p132f (e293 f w) h74 h221
  Bool.noConfusion (h175.symm.trans (p032t (e294 f w) h59 h229))

lemma node460 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h20 : f 173136 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h253 := p123t (e4 f w) h206 h241
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     have h223 := p032f (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h154 := p032f (e68 f w) h51 h191
        have h97 := p231t (e15 f w) h166 h206
        have h215 := p023t (e31 f w) h41 h154
        Bool.noConfusion (h215.symm.trans (p013f (e50 f w) h20 h97)))
       (fun h51 => have h72 := p031t (e25 f w) h51 h223
        have h180 := p032t (e25 f w) h51 h223
        have h155 := p032t (e13 f w) h51 h190
        have h46 := p120f (e17 f w) h72 h187
        have h229 := p123f (e17 f w) h72 h187
        have h99 := p021f (e49 f w) h20 h180
        have h212 := p023f (e49 f w) h20 h180
        have h129 := p031t (e26 f w) h46 h203
        have h138 := p012t (e19 f w) h41 h99
        have h233 := p012t (e9 f w) h9 h212
        have h40 := p120f (e27 f w) h129 h155
        have h86 := p231f (e12 f w) h138 h253
        have h166 := p132f (e7 f w) h74 h233
        have h75 := p031t (e44 f w) h40 h241
        have h145 := p012t (e18 f w) h46 h86
        have h97 := p231t (e15 f w) h166 h206
        have h92 := p231f (e46 f w) h145 h276
        have h123 := p021f (e91 f w) h20 h145
        have h178 := p012f (e50 f w) h20 h97
        branch (f 42576)
          (fun h33 => node464 f w h8 h33 h75 h92 h178 h180 h191 h203)
          (fun h33 => node465 f w h33 h74 h123 h178 h229 h271)))
    (fun h8 => have h223 := p012t (e24 f w) h8 h206
     branch (f 41316)
       (fun h234 => have h167 := p132f (e138 f w) h74 h234
        have h4 := p230f (e124 f w) h234 h253
        have h63 := p230t (e274 f w) h167 h241
        have h194 := p021t (e247 f w) h4 h243
        have h78 := p031f (e275 f w) h63 h223
        have h38 := p130f (e273 f w) h91 h194
        have h45 := p130t (e184 f w) h78 h243
        have h181 := p032t (e222 f w) h38 h203
        have h156 := p012f (e127 f w) h45 h121
        have h101 := p231f (e215 f w) h181 h271
        Bool.noConfusion (h101.symm.trans (p231t (e166 f w) h156 h206)))
       (fun h234 => have h101 := p231t (e239 f w) h148 h234
        have h213 := p021t (e140 f w) h8 h234
        have h181 := p132f (e215 f w) h101 h271
        have h267 := p013f (e58 f w) h0 h213
        have h79 := p021t (e136 f w) h41 h181
        have h61 := p230t (e125 f w) h148 h267
        Bool.noConfusion (h61.symm.trans (p130f (e137 f w) h79 h224))))

lemma node471 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h40 : f 169104 = true) (h51 : f 42384 = false) (h148 : f 76308 = true) (h190 : f 168996 = false) (h255 : f 136356 = false) : False :=
  have h85 := p031f (e11 f w) h51 h255
  have h155 := p032f (e13 f w) h51 h190
  have h261 := p123t (e32 f w) h85 h148
  have h212 := p023t (e27 f w) h40 h155
  Bool.noConfusion (h212.symm.trans (p031f (e9 f w) h9 h261))

lemma node472 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h51 : f 42384 = true) (h75 : f 157188 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h232 := p013t (e47 f w) h51 h75
  have h47 := p120f (e8 f w) h71 h187
  have h261 := p023f (e62 f w) h8 h232
  Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))

lemma node480 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h74 : f 169476 = false) (h121 : f 149124 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h271 : f 68004 = false) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h152 := p012f (e33 f w) h51 h121
  have h97 := p231t (e15 f w) h166 h206
  have h46 := p230t (e26 f w) h152 h203
  Bool.noConfusion (h46.symm.trans (p130f (e28 f w) h97 h271))

lemma node481 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h51 : f 42384 = true) (h91 : f 165444 = false) (h187 : f 68244 = false) (h223 : f 164964 = true) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h178 := p032t (e6 f w) h51 h224
  have h72 := p031t (e25 f w) h51 h223
  have h180 := p032t (e25 f w) h51 h223
  have h231 := p123f (e8 f w) h71 h187
  have h97 := p021f (e50 f w) h20 h178
  have h46 := p120f (e17 f w) h72 h187
  have h212 := p023f (e49 f w) h20 h180
  have h132 := p012t (e28 f w) h46 h97
  have h264 := p123t (e10 f w) h212 h231
  Bool.noConfusion (h264.symm.trans (p123f (e30 f w) h91 h132))

lemma node483 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h74 : f 169476 = false) (h121 : f 149124 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h271 : f 68004 = false) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h152 := p012f (e33 f w) h51 h121
  have h97 := p231t (e15 f w) h166 h206
  have h46 := p230t (e26 f w) h152 h203
  Bool.noConfusion (h46.symm.trans (p130f (e28 f w) h97 h271))

lemma node484 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h9 : f 92736 = false) (h20 : f 173136 = false) (h51 : f 42384 = true) (h91 : f 165444 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = true) (h255 : f 136356 = false) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h178 := p032t (e6 f w) h51 h224
  have h47 := p120f (e8 f w) h71 h187
  have h231 := p123f (e8 f w) h71 h187
  have h97 := p021f (e50 f w) h20 h178
  have h85 := p021t (e32 f w) h47 h148
  have h261 := p023t (e32 f w) h47 h148
  have h129 := p031t (e61 f w) h47 h206
  have h196 := p021t (e29 f w) h8 h231
  have h277 := p023t (e29 f w) h8 h231
  have h139 := p132f (e11 f w) h85 h255
  have h212 := p031f (e9 f w) h9 h261
  have h152 := p132f (e33 f w) h121 h196
  have h40 := p120t (e14 f w) h97 h139
  have h264 := p123t (e10 f w) h212 h231
  have h46 := p230t (e26 f w) h152 h203
  have h155 := p012f (e27 f w) h40 h129
  have h132 := p132f (e30 f w) h91 h264
  have h86 := p031f (e18 f w) h46 h261
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h173 := p032f (e69 f w) h33 h190
     have h188 := p132t (e110 f w) h81 h206
     have h76 := p231t (e159 f w) h173 h231
     Bool.noConfusion (h76.symm.trans (p021f (e208 f w) h40 h188)))
    (fun h33 => have h160 := p012t (e114 f w) h33 h86
     have h240 := p023t (e35 f w) h33 h132
     have h117 := p231f (e295 f w) h160 h277
     have h192 := p021f (e37 f w) h9 h240
     Bool.noConfusion (h192.symm.trans (p123t (e296 f w) h117 h155)))

lemma node474 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h20 : f 173136 = false) (h74 : f 169476 = false) (h91 : f 165444 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  branch (f 76068)
    (fun h206 => have h8 := p130f (e24 f w) h206 h276
     have h223 := p132f (e24 f w) h206 h276
     branch (f 42384)
       (fun h51 => have h85 := p031f (e11 f w) h51 h255
        have h196 := p013f (e33 f w) h51 h121
        have h47 := p120t (e32 f w) h85 h148
        have h231 := p012t (e29 f w) h8 h196
        Bool.noConfusion (h231.symm.trans (p023f (e8 f w) h47 h187)))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h72 := p031t (e25 f w) h51 h223
        have h231 := p123f (e8 f w) h71 h187
        have h46 := p120f (e17 f w) h72 h187
        have h196 := p021t (e29 f w) h8 h231
        have h152 := p032t (e26 f w) h46 h203
        Bool.noConfusion (h152.symm.trans (p132f (e33 f w) h121 h196))))
    (fun h206 => branch (f 105024)
       (fun h8 => have h223 := p032f (e24 f w) h8 h276
        branch (f 42384)
          (fun h51 => node480 f w h51 h74 h121 h203 h206 h271)
          (fun h51 => node481 f w h20 h51 h91 h187 h223 h224))
       (fun h8 => have h190 := p021t (e5 f w) h8 h243
        branch (f 42384)
          (fun h51 => node483 f w h51 h74 h121 h203 h206 h271)
          (fun h51 => node484 f w h8 h9 h20 h51 h91 h121 h148 h187 h190 h203 h206 h224 h255)))

lemma node487 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h187 : f 68244 = false) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h8 := p230t (e5 f w) h243 h271
  have h191 := p231t (e45 f w) h241 h271
  have h206 := p031f (e24 f w) h8 h276
  have h223 := p032f (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h166 := p012f (e7 f w) h51 h74
     have h154 := p032f (e68 f w) h51 h191
     have h97 := p231t (e15 f w) h166 h206
     have h215 := p023t (e31 f w) h41 h154
     Bool.noConfusion (h215.symm.trans (p013f (e50 f w) h20 h97)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h180 := p032t (e25 f w) h51 h223
     have h47 := p120f (e8 f w) h71 h187
     have h99 := p021f (e49 f w) h20 h180
     Bool.noConfusion (h99.symm.trans (p031t (e21 f w) h47 h271)))

lemma node427 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = false) : False :=
  have h148 := p132f (e2 f w) h91 h276
  branch (f 140388)
    (fun h224 => have h9 := p230f (e3 f w) h224 h276
     branch (f 37476)
       (fun h241 => have h40 := p230f (e44 f w) h187 h241
        have h75 := p231f (e44 f w) h187 h241
        have h206 := p021f (e4 f w) h0 h241
        have h253 := p023f (e4 f w) h0 h241
        branch (f 68004)
          (fun h271 => node430 f w h0 h9 h40 h41 h74 h75 h91 h148 h187 h203 h206 h224 h241 h243 h253 h255 h271 h276)
          (fun h271 => node449 f w h9 h41 h74 h75 h148 h187 h241 h243 h271 h276))
       (fun h241 => have h20 := p230t (e88 f w) h148 h241
        have h121 := p231t (e88 f w) h148 h241
        have h191 := p021t (e45 f w) h9 h241
        have h271 := p023t (e45 f w) h9 h241
        branch (f 76068)
          (fun h206 => node455 f w h0 h9 h20 h74 h121 h148 h187 h203 h206 h243 h276)
          (fun h206 => node460 f w h0 h9 h20 h41 h74 h91 h121 h148 h187 h191 h203 h206 h224 h241 h243 h271 h276)))
    (fun h224 => have h9 := p120t (e3 f w) h203 h224
     branch (f 37476)
       (fun h241 => have h40 := p230f (e44 f w) h187 h241
        have h75 := p231f (e44 f w) h187 h241
        have h271 := p023f (e45 f w) h9 h241
        have h8 := p230t (e5 f w) h243 h271
        have h190 := p231t (e5 f w) h243 h271
        branch (f 42384)
          (fun h51 => node471 f w h9 h40 h51 h148 h190 h255)
          (fun h51 => node472 f w h8 h51 h75 h148 h187 h224))
       (fun h241 => have h20 := p230t (e88 f w) h148 h241
        have h121 := p231t (e88 f w) h148 h241
        branch (f 68004)
          (fun h271 => node474 f w h9 h20 h74 h91 h121 h148 h187 h203 h224 h243 h255 h271 h276)
          (fun h271 => node487 f w h20 h41 h74 h187 h224 h241 h243 h271 h276)))

lemma node493 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h20 : f 173136 = true) (h51 : f 42384 = false) (h123 : f 136836 = false) (h224 : f 140388 = false) : False :=
  have h178 := p032f (e6 f w) h51 h224
  have h197 := p013f (e92 f w) h51 h123
  have h215 := p023t (e50 f w) h20 h178
  have h229 := p012t (e20 f w) h9 h197
  Bool.noConfusion (h229.symm.trans (p012f (e22 f w) h0 h215))

lemma node494 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = true) (h91 : f 165444 = true) (h145 : f 100884 = false) (h253 : f 148644 = true) : False :=
  have h86 := p031t (e12 f w) h51 h253
  have h264 := p013t (e30 f w) h51 h91
  have h261 := p123f (e18 f w) h86 h145
  have h212 := p031f (e10 f w) h0 h264
  Bool.noConfusion (h212.symm.trans (p031t (e9 f w) h9 h261))

lemma node496 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h241 : f 37476 = true) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h8 := p130f (e24 f w) h206 h276
  have h223 := p132f (e24 f w) h206 h276
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h233 := p013f (e7 f w) h51 h74
     have h212 := p021t (e9 f w) h9 h233
     have h261 := p023t (e9 f w) h9 h233
     have h231 := p012f (e10 f w) h0 h212
     have h47 := p230f (e32 f w) h148 h261
     Bool.noConfusion (h47.symm.trans (p130t (e8 f w) h71 h231)))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h180 := p032t (e25 f w) h51 h223
     have h132 := p012t (e30 f w) h51 h91
     have h264 := p013t (e30 f w) h51 h91
     have h46 := p120f (e17 f w) h72 h187
     have h229 := p123f (e17 f w) h72 h187
     have h97 := p231f (e28 f w) h132 h271
     have h212 := p031f (e10 f w) h0 h264
     have h231 := p032f (e10 f w) h0 h264
     have h129 := p031t (e26 f w) h46 h203
     have h152 := p032t (e26 f w) h46 h203
     have h277 := p023t (e20 f w) h9 h229
     have h261 := p013t (e9 f w) h9 h212
     have h196 := p021t (e29 f w) h8 h231
     have h47 := p130f (e61 f w) h129 h206
     have h85 := p231f (e32 f w) h148 h261
     have h121 := p231f (e33 f w) h152 h196
     have h71 := p031t (e8 f w) h47 h231
     have h139 := p012t (e11 f w) h51 h85
     have h178 := p132f (e6 f w) h71 h224
     have h40 := p230f (e14 f w) h139 h277
     have h75 := p031t (e44 f w) h40 h241
     branch (f 42576)
       (fun h33 => have h82 := p021f (e95 f w) h33 h180
        have h240 := p023f (e35 f w) h33 h132
        have h30 := p130t (e177 f w) h82 h203
        have h188 := p032t (e208 f w) h40 h240
        Bool.noConfusion (h188.symm.trans (p032f (e110 f w) h30 h206)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h220 := p013t (e40 f w) h33 h121
        have h29 := p120f (e52 f w) h81 h187
        have h175 := p132f (e250 f w) h75 h220
        Bool.noConfusion (h175.symm.trans (p012t (e297 f w) h29 h97))))

lemma node501 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h191 : f 156708 = false) (h206 : f 76068 = true) (h271 : f 68004 = false) : False :=
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     branch (f 42384)
       (fun h51 => have h233 := p013f (e7 f w) h51 h74
        have h154 := p032f (e68 f w) h51 h191
        have h261 := p023t (e9 f w) h9 h233
        have h215 := p023t (e31 f w) h41 h154
        Bool.noConfusion (h215.symm.trans (p031f (e62 f w) h8 h261)))
       (fun h51 => have h132 := p012t (e30 f w) h51 h91
        have h112 := p031t (e13 f w) h51 h190
        have h97 := p231f (e28 f w) h132 h271
        have h24 := p120f (e16 f w) h112 h148
        Bool.noConfusion (h24.symm.trans (p130t (e15 f w) h97 h206))))
    (fun h8 => have h223 := p012t (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h72 := p031f (e25 f w) h51 h223
        have h166 := p012f (e7 f w) h51 h74
        have h24 := p230t (e15 f w) h166 h206
        have h97 := p231t (e15 f w) h166 h206
        have h229 := p023f (e16 f w) h24 h148
        have h46 := p130f (e28 f w) h97 h271
        Bool.noConfusion (h46.symm.trans (p130t (e17 f w) h72 h229)))
       (fun h51 => have h132 := p012t (e30 f w) h51 h91
        have h264 := p013t (e30 f w) h51 h91
        have h97 := p231f (e28 f w) h132 h271
        have h212 := p031f (e10 f w) h0 h264
        have h166 := p132t (e15 f w) h97 h206
        have h233 := p012t (e9 f w) h9 h212
        Bool.noConfusion (h233.symm.trans (p123f (e7 f w) h74 h166))))

lemma node510 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h40 : f 169104 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h75 : f 157188 = true) (h121 : f 149124 = true) (h123 : f 136836 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h255 : f 136356 = false) (h271 : f 68004 = true) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h85 := p031f (e11 f w) h51 h255
  have h139 := p032f (e11 f w) h51 h255
  have h155 := p032f (e13 f w) h51 h190
  have h151 := p012f (e92 f w) h51 h123
  have h24 := p230t (e15 f w) h166 h206
  have h277 := p023t (e14 f w) h40 h139
  have h129 := p021t (e27 f w) h40 h155
  have h212 := p023t (e27 f w) h40 h155
  have h47 := p230t (e61 f w) h151 h206
  have h229 := p023f (e16 f w) h24 h148
  have h196 := p031f (e29 f w) h8 h277
  have h71 := p021f (e8 f w) h47 h187
  have h152 := p132t (e33 f w) h121 h196
  have h178 := p132t (e6 f w) h71 h224
  have h46 := p120f (e26 f w) h129 h152
  have h72 := p031t (e17 f w) h46 h229
  have h180 := p012f (e25 f w) h51 h72
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h200 := p023f (e39 f w) h33 h178
     have h149 := p132t (e292 f w) h81 h271
     have h88 := p231t (e53 f w) h166 h200
     Bool.noConfusion (h88.symm.trans (p231f (e298 f w) h149 h277)))
    (fun h33 => have h82 := p021t (e95 f w) h33 h180
     have h161 := p012t (e34 f w) h33 h85
     have h28 := p120f (e73 f w) h82 h187
     have h235 := p123f (e202 f w) h74 h161
     have h87 := p021t (e299 f w) h28 h166
     have h160 := p132t (e262 f w) h75 h235
     Bool.noConfusion (h160.symm.trans (p132f (e115 f w) h87 h212)))

lemma node513 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h51 : f 42384 = true) (h121 : f 149124 = true) (h123 : f 136836 = false) (h187 : f 68244 = false) (h206 : f 76068 = true) (h223 : f 164964 = true) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h72 := p031t (e25 f w) h51 h223
  have h196 := p013t (e33 f w) h51 h121
  have h47 := p120f (e8 f w) h71 h187
  have h229 := p123f (e17 f w) h72 h187
  have h277 := p013f (e29 f w) h8 h196
  have h151 := p032t (e61 f w) h47 h206
  have h197 := p231t (e20 f w) h229 h277
  Bool.noConfusion (h197.symm.trans (p123f (e92 f w) h123 h151))

lemma node522 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h131 : f 170004 = false) (h180 : f 135828 = false) (h190 : f 168996 = false) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h231 : f 26724 = true) : False :=
  have h82 := p021f (e95 f w) h33 h180
  have h173 := p032f (e69 f w) h33 h190
  have h30 := p130t (e177 f w) h82 h203
  have h67 := p230t (e159 f w) h173 h231
  have h116 := p021f (e300 f w) h30 h131
  have h156 := p032f (e166 f w) h67 h206
  Bool.noConfusion (h156.symm.trans (p132t (e148 f w) h116 h191))

lemma node523 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h85 : f 166212 = true) (h132 : f 157716 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) (h276 : f 21156 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h109 := p021t (e35 f w) h33 h132
  have h29 := p120f (e52 f w) h81 h187
  have h170 := p132f (e173 f w) h109 h276
  Bool.noConfusion (h170.symm.trans (p012t (e174 f w) h29 h85))

lemma node525 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h132 : f 157716 = false) (h139 : f 156180 = true) (h166 : f 149652 = true) (h178 : f 148116 = false) : False :=
  have h81 := p021f (e39 f w) h33 h178
  have h200 := p023f (e39 f w) h33 h178
  have h268 := p123t (e181 f w) h81 h139
  have h88 := p231t (e53 f w) h166 h200
  Bool.noConfusion (h88.symm.trans (p231f (e205 f w) h132 h268))

lemma node526 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h85 : f 166212 = true) (h139 : f 156180 = true) (h180 : f 135828 = true) (h206 : f 76068 = false) (h276 : f 21156 = false) : False :=
  have h199 := p023t (e95 f w) h33 h180
  have h161 := p012t (e34 f w) h33 h85
  have h230 := p132f (e97 f w) h199 h276
  have h25 := p230f (e56 f w) h161 h206
  Bool.noConfusion (h25.symm.trans (p230t (e267 f w) h139 h230))

lemma node518 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h24 : f 172368 = false) (h51 : f 42384 = false) (h85 : f 166212 = true) (h91 : f 165444 = true) (h139 : f 156180 = true) (h148 : f 76308 = false) (h166 : f 149652 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = true) (h243 : f 25188 = true) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h97 := p031f (e15 f w) h24 h206
  have h229 := p023f (e16 f w) h24 h148
  have h40 := p120t (e14 f w) h97 h139
  have h92 := p031f (e46 f w) h40 h276
  have h145 := p032f (e46 f w) h40 h276
  have h20 := p230t (e91 f w) h145 h243
  branch (f 156048)
    (fun h47 => have h71 := p021f (e8 f w) h47 h187
     have h261 := p023f (e32 f w) h47 h148
     have h178 := p132t (e6 f w) h71 h224
     have h215 := p031t (e62 f w) h8 h261
     Bool.noConfusion (h215.symm.trans (p023f (e50 f w) h20 h178)))
    (fun h47 => have h261 := p013t (e32 f w) h47 h85
     have h212 := p031f (e9 f w) h9 h261
     branch (f 75300)
       (fun h215 => have h178 := p032f (e50 f w) h20 h215
        have h262 := p013f (e22 f w) h0 h215
        have h71 := p231t (e6 f w) h178 h224
        have h131 := p132t (e23 f w) h92 h262
        have h231 := p123f (e8 f w) h71 h187
        have h99 := p231f (e21 f w) h131 h271
        have h264 := p123t (e10 f w) h212 h231
        have h180 := p132t (e49 f w) h99 h212
        have h132 := p032f (e30 f w) h51 h264
        branch (f 42576)
          (fun h33 => node522 f w h33 h131 h180 h190 h191 h203 h206 h231)
          (fun h33 => node523 f w h33 h85 h132 h178 h187 h276))
       (fun h215 => have h178 := p132t (e50 f w) h97 h215
        have h262 := p123t (e22 f w) h215 h229
        have h71 := p021f (e6 f w) h51 h178
        have h131 := p032f (e23 f w) h51 h262
        have h231 := p013t (e8 f w) h47 h71
        have h99 := p021t (e21 f w) h47 h131
        have h264 := p023f (e10 f w) h0 h231
        have h180 := p012f (e49 f w) h20 h99
        have h132 := p132t (e30 f w) h91 h264
        branch (f 42576)
          (fun h33 => node525 f w h33 h132 h139 h166 h178)
          (fun h33 => node526 f w h33 h85 h139 h180 h206 h276)))

lemma node527 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h24 : f 172368 = true) (h51 : f 42384 = false) (h112 : f 149892 = true) (h203 : f 100644 = true) : False :=
  have h168 := p032t (e48 f w) h24 h203
  have h229 := p013t (e16 f w) h24 h112
  have h232 := p023f (e47 f w) h51 h168
  have h215 := p021f (e22 f w) h0 h229
  Bool.noConfusion (h215.symm.trans (p021t (e62 f w) h8 h232))

lemma node531 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h41 : f 156816 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h148 : f 76308 = false) (h206 : f 76068 = true) (h253 : f 148644 = false) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h86 := p031f (e12 f w) h51 h253
  have h138 := p032f (e12 f w) h51 h253
  have h24 := p230t (e15 f w) h166 h206
  have h97 := p231t (e15 f w) h166 h206
  have h99 := p021t (e19 f w) h41 h138
  have h277 := p023t (e19 f w) h41 h138
  have h112 := p021f (e16 f w) h24 h148
  have h229 := p023f (e16 f w) h24 h148
  have h46 := p130f (e28 f w) h97 h271
  have h132 := p132f (e28 f w) h97 h271
  have h47 := p130f (e21 f w) h99 h271
  have h131 := p132f (e21 f w) h99 h271
  have h231 := p032f (e29 f w) h8 h277
  have h72 := p031t (e17 f w) h46 h229
  have h145 := p012t (e18 f w) h46 h86
  have h261 := p013t (e18 f w) h46 h86
  have h71 := p031t (e8 f w) h47 h231
  have h92 := p231f (e46 f w) h145 h276
  have h232 := p032f (e62 f w) h8 h261
  have h262 := p123t (e23 f w) h92 h131
  branch (f 168036)
    (fun h220 => have h55 := p130f (e182 f w) h72 h220
     have h207 := p231f (e196 f w) h220 h277
     have h164 := p032t (e301 f w) h55 h232
     have h25 := p130t (e54 f w) h92 h207
     Bool.noConfusion (h25.symm.trans (p120f (e302 f w) h99 h164)))
    (fun h220 => have h142 := p132t (e178 f w) h112 h220
     have h81 := p231f (e85 f w) h142 h262
     have h95 := p231f (e243 f w) h142 h276
     have h188 := p132t (e110 f w) h81 h206
     have h48 := p120t (e199 f w) h95 h132
     Bool.noConfusion (h48.symm.trans (p120f (e303 f w) h71 h188)))

lemma node534 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h190 : f 168996 = true) (h206 : f 76068 = true) (h271 : f 68004 = false) : False :=
  have h132 := p012t (e30 f w) h51 h91
  have h112 := p031t (e13 f w) h51 h190
  have h97 := p231f (e28 f w) h132 h271
  have h24 := p120f (e16 f w) h112 h148
  Bool.noConfusion (h24.symm.trans (p130t (e15 f w) h97 h206))

lemma node536 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h74 : f 169476 = false) (h148 : f 76308 = false) (h206 : f 76068 = true) (h223 : f 164964 = false) (h271 : f 68004 = false) : False :=
  have h72 := p031f (e25 f w) h51 h223
  have h166 := p012f (e7 f w) h51 h74
  have h24 := p230t (e15 f w) h166 h206
  have h97 := p231t (e15 f w) h166 h206
  have h229 := p023f (e16 f w) h24 h148
  have h46 := p130f (e28 f w) h97 h271
  Bool.noConfusion (h46.symm.trans (p130t (e17 f w) h72 h229))

lemma node537 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h9 : f 92736 = false) (h51 : f 42384 = true) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h223 : f 164964 = false) (h224 : f 140388 = true) (h241 : f 37476 = true) (h271 : f 68004 = false) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h178 := p032t (e6 f w) h51 h224
  have h132 := p012t (e30 f w) h51 h91
  have h47 := p120f (e8 f w) h71 h187
  have h231 := p123f (e8 f w) h71 h187
  have h46 := p230f (e28 f w) h132 h271
  have h97 := p231f (e28 f w) h132 h271
  have h129 := p031t (e61 f w) h47 h206
  have h196 := p021t (e29 f w) h8 h231
  have h277 := p023t (e29 f w) h8 h231
  have h152 := p032t (e26 f w) h46 h203
  have h24 := p130t (e15 f w) h97 h206
  have h229 := p032f (e20 f w) h9 h277
  have h121 := p231f (e33 f w) h152 h196
  have h112 := p021f (e16 f w) h24 h148
  have h72 := p031t (e17 f w) h46 h229
  have h155 := p012t (e13 f w) h51 h112
  have h180 := p132f (e25 f w) h72 h223
  have h40 := p120f (e27 f w) h129 h155
  have h75 := p031t (e44 f w) h40 h241
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h173 := p032f (e69 f w) h33 h190
     have h188 := p132t (e110 f w) h81 h206
     have h193 := p123t (e78 f w) h91 h173
     have h42 := p120f (e287 f w) h74 h188
     have h245 := p012f (e304 f w) h9 h193
     Bool.noConfusion (h245.symm.trans (p023t (e103 f w) h42 h180)))
    (fun h33 => have h82 := p021t (e95 f w) h33 h180
     have h220 := p013t (e40 f w) h33 h121
     have h60 := p130f (e259 f w) h82 h271
     have h175 := p132f (e250 f w) h75 h220
     Bool.noConfusion (h175.symm.trans (p032t (e252 f w) h60 h231)))

lemma node515 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h191 := p031f (e45 f w) h9 h271
  branch (f 76068)
    (fun h206 => have h8 := p130f (e24 f w) h206 h276
     have h223 := p132f (e24 f w) h206 h276
     have h190 := p021t (e5 f w) h8 h243
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h85 := p031f (e11 f w) h51 h255
        have h139 := p032f (e11 f w) h51 h255
        have h112 := p031f (e13 f w) h51 h190
        branch (f 172368)
          (fun h24 => node518 f w h0 h8 h9 h24 h51 h85 h91 h139 h148 h166 h187 h190 h191 h203 h206 h224 h243 h271 h276)
          (fun h24 => node527 f w h0 h8 h24 h51 h112 h203))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h72 := p031t (e25 f w) h51 h223
        have h231 := p123f (e8 f w) h71 h187
        have h46 := p120f (e17 f w) h72 h187
        have h277 := p023t (e29 f w) h8 h231
        have h129 := p031t (e26 f w) h46 h203
        have h197 := p031f (e20 f w) h9 h277
        have h151 := p132f (e61 f w) h129 h206
        Bool.noConfusion (h151.symm.trans (p032t (e92 f w) h51 h197))))
    (fun h206 => have h253 := p123t (e4 f w) h206 h241
     branch (f 105024)
       (fun h8 => have h190 := p031f (e5 f w) h8 h271
        branch (f 42384)
          (fun h51 => node531 f w h8 h41 h51 h74 h148 h206 h253 h271 h276)
          (fun h51 => node534 f w h51 h91 h148 h190 h206 h271))
       (fun h8 => have h190 := p021t (e5 f w) h8 h243
        have h223 := p012t (e24 f w) h8 h206
        branch (f 42384)
          (fun h51 => node536 f w h51 h74 h148 h206 h223 h271)
          (fun h51 => node537 f w h8 h9 h51 h74 h91 h148 h187 h190 h203 h206 h223 h224 h241 h271)))

lemma node540 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h8 := p230t (e5 f w) h243 h271
  have h190 := p231t (e5 f w) h243 h271
  have h191 := p231t (e45 f w) h241 h271
  have h206 := p031f (e24 f w) h8 h276
  have h223 := p032f (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h166 := p012f (e7 f w) h51 h74
     have h85 := p031f (e11 f w) h51 h255
     have h154 := p032f (e68 f w) h51 h191
     have h97 := p231t (e15 f w) h166 h206
     have h215 := p023t (e31 f w) h41 h154
     have h178 := p132f (e50 f w) h97 h215
     have h261 := p013f (e62 f w) h8 h215
     have h71 := p231t (e6 f w) h178 h224
     have h47 := p130t (e32 f w) h85 h261
     Bool.noConfusion (h47.symm.trans (p120f (e8 f w) h71 h187)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h178 := p032t (e6 f w) h51 h224
     have h72 := p031t (e25 f w) h51 h223
     have h180 := p032t (e25 f w) h51 h223
     have h264 := p013t (e30 f w) h51 h91
     have h47 := p120f (e8 f w) h71 h187
     have h231 := p123f (e8 f w) h71 h187
     have h46 := p120f (e17 f w) h72 h187
     have h212 := p031f (e10 f w) h0 h264
     have h99 := p031t (e21 f w) h47 h271
     have h97 := p031t (e28 f w) h46 h271
     have h152 := p032t (e26 f w) h46 h203
     have h20 := p120f (e49 f w) h99 h180
     have h215 := p123f (e50 f w) h97 h178
     have h121 := p031t (e88 f w) h20 h241
     have h145 := p032t (e91 f w) h20 h243
     have h154 := p032t (e31 f w) h41 h215
     have h196 := p123f (e33 f w) h121 h152
     have h40 := p230f (e46 f w) h145 h276
     have h277 := p123t (e29 f w) h196 h231
     have h155 := p032t (e27 f w) h40 h212
     have h139 := p132f (e14 f w) h97 h277
     have h112 := p231f (e13 f w) h155 h190
     have h85 := p021t (e11 f w) h51 h139
     have h261 := p123f (e32 f w) h85 h148
     branch (f 168036)
       (fun h220 => have h184 := p132f (e182 f w) h72 h220
        have h136 := p132f (e40 f w) h121 h220
        have h45 := p230t (e184 f w) h184 h243
        have h95 := p231t (e197 f w) h136 h261
        Bool.noConfusion (h95.symm.trans (p031f (e243 f w) h45 h276)))
       (fun h220 => have h142 := p132t (e178 f w) h112 h220
        have h216 := p231t (e179 f w) h220 h271
        have h95 := p231f (e243 f w) h142 h276
        have h42 := p230f (e284 f w) h154 h216
        Bool.noConfusion (h42.symm.trans (p120t (e101 f w) h95 h139))))

lemma node490 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = false) : False :=
  have h148 := p012t (e2 f w) h41 h91
  branch (f 140388)
    (fun h224 => have h9 := p230f (e3 f w) h224 h276
     branch (f 37476)
       (fun h241 => have h20 := p230f (e88 f w) h148 h241
        have h253 := p023f (e4 f w) h0 h241
        have h123 := p031t (e91 f w) h20 h243
        have h145 := p032t (e91 f w) h20 h243
        branch (f 42384)
          (fun h51 => node493 f w h0 h9 h20 h51 h123 h224)
          (fun h51 => node494 f w h0 h9 h51 h91 h145 h253))
       (fun h241 => have h191 := p021t (e45 f w) h9 h241
        have h271 := p023t (e45 f w) h9 h241
        branch (f 76068)
          (fun h206 => node496 f w h0 h9 h74 h91 h148 h187 h203 h206 h224 h241 h271 h276)
          (fun h206 => node501 f w h0 h9 h41 h74 h91 h148 h191 h206 h271)))
    (fun h224 => have h9 := p120t (e3 f w) h203 h224
     branch (f 37476)
       (fun h241 => have h40 := p230f (e44 f w) h187 h241
        have h75 := p231f (e44 f w) h187 h241
        have h20 := p230f (e88 f w) h148 h241
        have h121 := p231f (e88 f w) h148 h241
        have h271 := p023f (e45 f w) h9 h241
        have h206 := p021f (e4 f w) h0 h241
        have h123 := p031t (e91 f w) h20 h243
        have h8 := p230t (e5 f w) h243 h271
        have h190 := p231t (e5 f w) h243 h271
        have h223 := p032f (e24 f w) h8 h276
        branch (f 42384)
          (fun h51 => node510 f w h8 h40 h51 h74 h75 h121 h123 h148 h187 h190 h206 h224 h255 h271)
          (fun h51 => node513 f w h8 h51 h121 h123 h187 h206 h223 h224))
       (fun h241 => branch (f 68004)
          (fun h271 => node515 f w h0 h9 h41 h74 h91 h148 h187 h203 h224 h241 h243 h255 h271 h276)
          (fun h271 => node540 f w h0 h41 h74 h91 h148 h187 h203 h224 h241 h243 h255 h271 h276)))

lemma node546 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h74 : f 169476 = false) (h91 : f 165444 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h243 : f 25188 = true) (h276 : f 21156 = true) : False :=
  have h40 := p230f (e44 f w) h187 h241
  have h75 := p231f (e44 f w) h187 h241
  have h20 := p230f (e88 f w) h148 h241
  have h191 := p021f (e45 f w) h9 h241
  have h271 := p023f (e45 f w) h9 h241
  have h206 := p021f (e4 f w) h0 h241
  have h253 := p023f (e4 f w) h0 h241
  have h145 := p032t (e46 f w) h40 h276
  have h8 := p230t (e5 f w) h243 h271
  have h223 := p132t (e24 f w) h206 h276
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h180 := p032f (e25 f w) h51 h223
     have h166 := p012f (e7 f w) h51 h74
     have h215 := p023t (e50 f w) h20 h178
     have h99 := p021t (e49 f w) h20 h180
     have h24 := p230t (e15 f w) h166 h206
     have h232 := p012f (e62 f w) h8 h215
     have h168 := p012f (e48 f w) h24 h99
     Bool.noConfusion (h168.symm.trans (p132t (e47 f w) h75 h232)))
    (fun h51 => have h168 := p012t (e47 f w) h51 h75
     have h232 := p013t (e47 f w) h51 h75
     have h86 := p031t (e12 f w) h51 h253
     have h138 := p032t (e12 f w) h51 h253
     have h114 := p031t (e68 f w) h51 h191
     have h215 := p021f (e62 f w) h8 h232
     have h46 := p120f (e18 f w) h86 h145
     have h24 := p120f (e51 f w) h114 h145
     have h231 := p123f (e51 f w) h114 h145
     have h178 := p032t (e50 f w) h20 h215
     have h132 := p032t (e28 f w) h46 h271
     have h99 := p031t (e48 f w) h24 h203
     have h71 := p231f (e6 f w) h178 h224
     have h264 := p123f (e30 f w) h91 h132
     have h47 := p130t (e8 f w) h71 h231
     have h212 := p231t (e10 f w) h231 h264
     have h131 := p012f (e21 f w) h47 h99
     have h180 := p132f (e49 f w) h99 h212
     branch (f 42576)
       (fun h33 => have h200 := p023f (e39 f w) h33 h178
        have h160 := p012f (e114 f w) h33 h86
        have h227 := p132t (e121 f w) h200 h276
        have h26 := p230t (e305 f w) h160 h203
        Bool.noConfusion (h26.symm.trans (p230f (e306 f w) h138 h227)))
       (fun h33 => have h82 := p021t (e95 f w) h33 h180
        have h199 := p023t (e95 f w) h33 h180
        have h268 := p123f (e96 f w) h82 h138
        have h89 := p231f (e260 f w) h168 h199
        Bool.noConfusion (h89.symm.trans (p231t (e289 f w) h131 h268))))

lemma node557 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h72 : f 157956 = false) (h178 : f 148116 = true) (h220 : f 168036 = false) (h253 : f 148644 = true) (h271 : f 68004 = false) : False :=
  have h55 := p130f (e182 f w) h72 h220
  have h2 := p230f (e179 f w) h220 h271
  have h228 := p023t (e307 f w) h55 h178
  have h198 := p031t (e308 f w) h2 h253
  Bool.noConfusion (h198.symm.trans (p021f (e309 f w) h9 h228))

lemma node558 (f : Nat → Bool) (w : Law f) (h71 : f 170244 = true) (h72 : f 157956 = false) (h74 : f 169476 = false) (h75 : f 157188 = true) (h86 : f 141636 = true) (h91 : f 165444 = false) (h121 : f 149124 = true) (h220 : f 168036 = true) : False :=
  have h175 := p132t (e250 f w) h75 h220
  have h136 := p132t (e40 f w) h121 h220
  have h221 := p123f (e293 f w) h74 h175
  have h250 := p123f (e310 f w) h91 h136
  have h184 := p132t (e238 f w) h71 h221
  have h55 := p130t (e200 f w) h86 h250
  Bool.noConfusion (h55.symm.trans (p120f (e182 f w) h72 h184))

lemma node554 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h241 : f 37476 = true) (h253 : f 148644 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h190 := p031f (e5 f w) h8 h271
  have h223 := p012f (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h178 := p032f (e6 f w) h51 h224
     have h233 := p013f (e7 f w) h51 h74
     have h132 := p012f (e30 f w) h51 h91
     branch (f 39492)
       (fun h97 => have h24 := p130f (e15 f w) h97 h206
        have h46 := p130f (e28 f w) h97 h271
        have h99 := p031t (e48 f w) h24 h203
        have h168 := p032t (e48 f w) h24 h203
        have h152 := p032t (e26 f w) h46 h203
        have h47 := p130f (e21 f w) h99 h271
        have h75 := p021f (e47 f w) h51 h168
        have h121 := p021f (e33 f w) h51 h152
        have h231 := p013t (e8 f w) h47 h71
        have h20 := p130t (e88 f w) h121 h241
        have h277 := p023f (e29 f w) h8 h231
        have h180 := p012f (e49 f w) h20 h99
        have h138 := p032t (e19 f w) h41 h277
        have h72 := p231t (e25 f w) h180 h223
        have h86 := p021f (e12 f w) h51 h138
        branch (f 168036)
          (fun h220 => node557 f w h9 h72 h178 h220 h253 h271)
          (fun h220 => node558 f w h71 h72 h74 h75 h86 h91 h121 h220))
       (fun h97 => have h20 := p120t (e50 f w) h97 h178
        have h215 := p123t (e50 f w) h97 h178
        have h46 := p120t (e28 f w) h97 h132
        have h261 := p013f (e62 f w) h8 h215
        have h72 := p021f (e17 f w) h46 h187
        have h212 := p231t (e9 f w) h233 h261
        have h180 := p132t (e25 f w) h72 h223
        Bool.noConfusion (h180.symm.trans (p032f (e49 f w) h20 h212))))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h86 := p031t (e12 f w) h51 h253
     have h112 := p031t (e13 f w) h51 h190
     have h155 := p032t (e13 f w) h51 h190
     have h154 := p032t (e68 f w) h51 h191
     have h46 := p120f (e17 f w) h72 h187
     have h24 := p120f (e16 f w) h112 h148
     have h129 := p031t (e26 f w) h46 h203
     have h168 := p032t (e48 f w) h24 h203
     have h40 := p120f (e27 f w) h129 h155
     have h215 := p123f (e31 f w) h129 h154
     have h75 := p031t (e44 f w) h40 h241
     have h145 := p032t (e46 f w) h40 h276
     have h232 := p123f (e47 f w) h75 h168
     have h261 := p123f (e18 f w) h86 h145
     Bool.noConfusion (h261.symm.trans (p123t (e62 f w) h215 h232)))

lemma node565 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h9 : f 92736 = false) (h20 : f 173136 = false) (h51 : f 42384 = false) (h203 : f 100644 = true) (h212 : f 99876 = false) : False :=
  have h99 := p031f (e49 f w) h20 h212
  have h261 := p013f (e9 f w) h9 h212
  have h168 := p132t (e48 f w) h99 h203
  have h232 := p032t (e62 f w) h8 h261
  Bool.noConfusion (h232.symm.trans (p023f (e47 f w) h51 h168))

lemma node566 (f : Nat → Bool) (w : Law f) (h24 : f 172368 = false) (h75 : f 157188 = true) (h180 : f 135828 = true) (h212 : f 99876 = true) (h215 : f 75300 = false) (h233 : f 139620 = true) : False :=
  have h99 := p231t (e49 f w) h180 h212
  have h261 := p123t (e9 f w) h212 h233
  have h168 := p012f (e48 f w) h24 h99
  have h232 := p132f (e62 f w) h215 h261
  Bool.noConfusion (h232.symm.trans (p123t (e47 f w) h75 h168))

lemma node569 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h46 : f 168336 = false) (h86 : f 141636 = false) (h180 : f 135828 = false) (h212 : f 99876 = true) (h243 : f 25188 = true) : False :=
  have h199 := p023f (e95 f w) h33 h180
  have h160 := p012f (e114 f w) h33 h86
  have h260 := p123t (e168 f w) h199 h243
  have h87 := p231t (e115 f w) h160 h212
  Bool.noConfusion (h87.symm.trans (p031f (e72 f w) h46 h260))

lemma node570 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h145 : f 100884 = true) (h154 : f 164436 = false) (h178 : f 148116 = true) (h187 : f 68244 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h200 := p023t (e39 f w) h33 h178
  have h29 := p120f (e52 f w) h81 h187
  have h103 := p231f (e41 f w) h154 h200
  Bool.noConfusion (h103.symm.trans (p021t (e112 f w) h29 h145))

lemma node572 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h86 : f 141636 = false) (h138 : f 168468 = false) (h178 : f 148116 = false) (h203 : f 100644 = true) (h276 : f 21156 = true) : False :=
  have h200 := p023f (e39 f w) h33 h178
  have h160 := p012f (e114 f w) h33 h86
  have h227 := p132t (e121 f w) h200 h276
  have h26 := p230t (e305 f w) h160 h203
  Bool.noConfusion (h26.symm.trans (p230f (e306 f w) h138 h227))

lemma node573 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h168 : f 137364 = false) (h180 : f 135828 = true) (h271 : f 68004 = false) (h277 : f 67236 = true) : False :=
  have h82 := p021t (e95 f w) h33 h180
  have h199 := p023t (e95 f w) h33 h180
  have h147 := p132f (e259 f w) h82 h271
  have h89 := p231f (e260 f w) h168 h199
  Bool.noConfusion (h89.symm.trans (p231t (e261 f w) h147 h277))

lemma node561 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) (h255 : f 136356 = false) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h190 := p021t (e5 f w) h8 h243
  have h223 := p032t (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h180 := p032f (e25 f w) h51 h223
     have h166 := p012f (e7 f w) h51 h74
     have h233 := p013f (e7 f w) h51 h74
     have h139 := p032f (e11 f w) h51 h255
     have h112 := p031f (e13 f w) h51 h190
     branch (f 39492)
       (fun h97 => have h24 := p130f (e15 f w) h97 h206
        have h168 := p032t (e48 f w) h24 h203
        have h229 := p013t (e16 f w) h24 h112
        have h232 := p023f (e47 f w) h51 h168
        have h215 := p021f (e22 f w) h0 h229
        Bool.noConfusion (h215.symm.trans (p021t (e62 f w) h8 h232)))
       (fun h97 => have h20 := p120t (e50 f w) h97 h178
        have h215 := p123t (e50 f w) h97 h178
        have h24 := p120t (e15 f w) h97 h166
        have h40 := p120t (e14 f w) h97 h139
        have h75 := p021f (e44 f w) h40 h187
        branch (f 99876)
          (fun h212 => node565 f w h8 h9 h20 h51 h203 h212)
          (fun h212 => node566 f w h24 h75 h180 h212 h215 h233)))
    (fun h51 => have h86 := p031t (e12 f w) h51 h253
     have h138 := p032t (e12 f w) h51 h253
     have h114 := p031t (e68 f w) h51 h191
     have h154 := p032t (e68 f w) h51 h191
     branch (f 67236)
       (fun h277 => have h99 := p231f (e19 f w) h138 h277
        have h197 := p031f (e20 f w) h9 h277
        have h24 := p130t (e48 f w) h99 h203
        have h151 := p032t (e92 f w) h51 h197
        have h166 := p032f (e15 f w) h24 h206
        have h145 := p012f (e51 f w) h24 h114
        have h231 := p013f (e51 f w) h24 h114
        have h47 := p230f (e61 f w) h151 h206
        have h129 := p231f (e61 f w) h151 h206
        have h233 := p023t (e7 f w) h51 h166
        have h71 := p031t (e8 f w) h47 h231
        have h46 := p130t (e26 f w) h129 h203
        have h212 := p021f (e9 f w) h9 h233
        have h178 := p132f (e6 f w) h71 h224
        have h180 := p132t (e49 f w) h99 h212
        branch (f 42576)
          (fun h33 => node569 f w h33 h46 h86 h180 h212 h243)
          (fun h33 => node570 f w h33 h145 h154 h178 h187))
       (fun h277 => have h99 := p031t (e19 f w) h41 h277
        have h231 := p032t (e29 f w) h8 h277
        have h71 := p231f (e8 f w) h187 h231
        have h24 := p130f (e51 f w) h114 h231
        have h145 := p132f (e51 f w) h114 h231
        have h178 := p012t (e6 f w) h51 h71
        have h168 := p032t (e48 f w) h24 h203
        have h20 := p230t (e91 f w) h145 h243
        have h180 := p012f (e49 f w) h20 h99
        branch (f 42576)
          (fun h33 => node572 f w h33 h86 h138 h178 h203 h276)
          (fun h33 => node573 f w h33 h168 h180 h271 h277)))

lemma node575 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h74 : f 169476 = false) (h148 : f 76308 = false) (h206 : f 76068 = true) (h223 : f 164964 = false) (h271 : f 68004 = false) : False :=
  have h72 := p031f (e25 f w) h51 h223
  have h166 := p012f (e7 f w) h51 h74
  have h24 := p230t (e15 f w) h166 h206
  have h97 := p231t (e15 f w) h166 h206
  have h229 := p023f (e16 f w) h24 h148
  have h46 := p130f (e28 f w) h97 h271
  Bool.noConfusion (h46.symm.trans (p130t (e17 f w) h72 h229))

lemma node576 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h51 : f 42384 = true) (h74 : f 169476 = false) (h148 : f 76308 = false) (h190 : f 168996 = true) (h203 : f 100644 = true) (h206 : f 76068 = true) (h223 : f 164964 = false) (h241 : f 37476 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h112 := p031t (e13 f w) h51 h190
  have h155 := p032t (e13 f w) h51 h190
  have h24 := p120f (e16 f w) h112 h148
  have h229 := p123f (e16 f w) h112 h148
  have h97 := p031t (e15 f w) h24 h206
  have h166 := p032t (e15 f w) h24 h206
  have h99 := p031t (e48 f w) h24 h203
  have h46 := p130f (e28 f w) h97 h271
  have h132 := p132f (e28 f w) h97 h271
  have h233 := p123f (e7 f w) h74 h166
  have h47 := p130f (e21 f w) h99 h271
  have h72 := p031t (e17 f w) h46 h229
  have h129 := p031t (e26 f w) h46 h203
  have h264 := p023t (e30 f w) h51 h132
  have h151 := p032t (e61 f w) h47 h206
  have h180 := p132f (e25 f w) h72 h223
  have h40 := p120f (e27 f w) h129 h155
  have h212 := p123f (e27 f w) h129 h155
  have h231 := p032f (e10 f w) h0 h264
  have h75 := p031t (e44 f w) h40 h241
  have h20 := p230t (e49 f w) h180 h212
  have h261 := p123t (e9 f w) h212 h233
  have h121 := p021f (e88 f w) h20 h148
  have h196 := p013t (e33 f w) h51 h121
  have h277 := p013f (e29 f w) h8 h196
  branch (f 168036)
    (fun h220 => have h175 := p132f (e250 f w) h75 h220
     have h142 := p132f (e178 f w) h112 h220
     have h60 := p230t (e252 f w) h175 h231
     have h95 := p231t (e243 f w) h142 h276
     Bool.noConfusion (h95.symm.trans (p031f (e197 f w) h60 h261)))
    (fun h220 => have h136 := p132t (e40 f w) h121 h220
     have h207 := p231t (e196 f w) h220 h277
     have h95 := p231f (e197 f w) h136 h261
     have h48 := p230f (e198 f w) h151 h207
     Bool.noConfusion (h48.symm.trans (p120t (e199 f w) h95 h132)))

lemma node581 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h91 : f 165444 = false) (h187 : f 68244 = false) (h190 : f 168996 = false) (h206 : f 76068 = false) (h271 : f 68004 = true) : False :=
  have h132 := p012f (e30 f w) h51 h91
  have h112 := p031f (e13 f w) h51 h190
  have h46 := p230t (e28 f w) h132 h271
  have h97 := p231t (e28 f w) h132 h271
  have h229 := p023f (e17 f w) h46 h187
  have h24 := p130f (e15 f w) h97 h206
  Bool.noConfusion (h24.symm.trans (p130t (e16 f w) h112 h229))

lemma node582 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h51 : f 42384 = true) (h91 : f 165444 = false) (h187 : f 68244 = false) (h190 : f 168996 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h223 : f 164964 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h271 : f 68004 = true) : False :=
  have h72 := p031t (e25 f w) h51 h223
  have h180 := p032t (e25 f w) h51 h223
  have h46 := p120f (e17 f w) h72 h187
  have h229 := p123f (e17 f w) h72 h187
  have h97 := p031t (e28 f w) h46 h271
  have h132 := p032t (e28 f w) h46 h271
  have h129 := p031t (e26 f w) h46 h203
  have h24 := p130f (e15 f w) h97 h206
  have h166 := p132f (e15 f w) h97 h206
  have h264 := p123f (e30 f w) h91 h132
  have h47 := p130f (e61 f w) h129 h206
  have h99 := p031t (e48 f w) h24 h203
  have h112 := p031t (e16 f w) h24 h229
  have h233 := p023t (e7 f w) h51 h166
  have h131 := p032t (e21 f w) h47 h271
  have h20 := p120f (e49 f w) h99 h180
  have h212 := p123f (e49 f w) h99 h180
  have h155 := p132f (e13 f w) h112 h190
  have h261 := p023f (e9 f w) h9 h233
  have h121 := p031t (e88 f w) h20 h241
  have h231 := p132t (e10 f w) h212 h264
  have h40 := p230t (e27 f w) h155 h212
  have h71 := p231f (e8 f w) h187 h231
  have h75 := p021f (e44 f w) h40 h187
  have h178 := p012t (e6 f w) h51 h71
  have h215 := p123f (e50 f w) h97 h178
  branch (f 168036)
    (fun h220 => have h184 := p132f (e182 f w) h72 h220
     have h136 := p132f (e40 f w) h121 h220
     have h78 := p231t (e184 f w) h184 h243
     have h60 := p230t (e197 f w) h136 h261
     Bool.noConfusion (h60.symm.trans (p130f (e252 f w) h78 h231)))
    (fun h220 => have h175 := p132t (e250 f w) h75 h220
     have h272 := p123t (e251 f w) h215 h220
     have h78 := p231f (e252 f w) h175 h231
     have h48 := p230f (e254 f w) h131 h272
     Bool.noConfusion (h48.symm.trans (p120t (e255 f w) h78 h166)))

lemma node586 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = true) (h74 : f 169476 = false) (h174 : f 41364 = false) (h223 : f 164964 = false) (h224 : f 140388 = false) (h241 : f 37476 = true) : False :=
  have h68 := p120f (e120 f w) h74 h174
  have h79 := p231f (e137 f w) h174 h224
  have h73 := p031t (e133 f w) h68 h241
  have h181 := p012t (e136 f w) h41 h79
  Bool.noConfusion (h181.symm.trans (p132f (e135 f w) h73 h223))

lemma node592 (f : Nat → Bool) (w : Law f) (h74 : f 169476 = false) (h183 : f 25236 = false) (h200 : f 140580 = false) (h217 : f 84516 = true) (h224 : f 140388 = false) (h234 : f 41316 = true) (h243 : f 25188 = true) : False :=
  have h73 := p231f (e134 f w) h183 h224
  have h44 := p120f (e165 f w) h74 h183
  have h31 := p230f (e240 f w) h183 h200
  have h67 := p130t (e282 f w) h73 h243
  have h156 := p032t (e153 f w) h44 h217
  have h101 := p031t (e239 f w) h31 h234
  Bool.noConfusion (h101.symm.trans (p021f (e166 f w) h67 h156))

lemma node593 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h41 : f 156816 = true) (h123 : f 136836 = false) (h148 : f 76308 = false) (h174 : f 41364 = true) (h183 : f 25236 = true) (h187 : f 68244 = false) (h206 : f 76068 = true) (h218 : f 72228 = true) (h227 : f 100452 = true) (h243 : f 25188 = true) (h247 : f 68196 = true) (h259 : f 84132 = true) : False :=
  have h44 := p230t (e165 f w) h183 h247
  have h35 := p230t (e141 f w) h183 h206
  have h80 := p231t (e141 f w) h183 h206
  have h23 := p230t (e313 f w) h183 h218
  have h156 := p012f (e153 f w) h44 h123
  have h61 := p120f (e125 f w) h80 h148
  have h101 := p231t (e166 f w) h156 h206
  have h121 := p231t (e127 f w) h156 h218
  have h127 := p021t (e264 f w) h41 h156
  have h70 := p031t (e129 f w) h61 h243
  have h170 := p032t (e129 f w) h61 h243
  have h79 := p021t (e137 f w) h61 h174
  have h105 := p021t (e312 f w) h61 h156
  have h14 := p120f (e233 f w) h101 h187
  have h142 := p012f (e314 f w) h23 h127
  have h10 := p120f (e217 f w) h121 h170
  have h184 := p012f (e152 f w) h44 h79
  have h268 := p023t (e249 f w) h14 h183
  have h78 := p231t (e184 f w) h184 h243
  have h181 := p132f (e311 f w) h105 h268
  have h56 := p230t (e279 f w) h181 h227
  have h75 := p231t (e163 f w) h181 h247
  have h13 := p230t (e315 f w) h181 h259
  have h163 := p012f (e281 f w) h56 h78
  have h49 := p120f (e139 f w) h75 h170
  branch (f 137604)
    (fun h114 => have h252 := p013f (e226 f w) h13 h114
     have h52 := p230t (e316 f w) h142 h252
     have h136 := p032t (e317 f w) h61 h252
     have h182 := p012f (e189 f w) h52 h70
     have h225 := p023f (e318 f w) h35 h136
     Bool.noConfusion (h225.symm.trans (p023t (e319 f w) h49 h182)))
    (fun h114 => have h179 := p012t (e154 f w) h10 h114
     have h258 := p013t (e154 f w) h10 h114
     have h36 := p120f (e320 f w) h80 h179
     have h209 := p031f (e321 f w) h9 h258
     Bool.noConfusion (h209.symm.trans (p023t (e322 f w) h36 h163)))

lemma node587 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h148 : f 76308 = false) (h174 : f 41364 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h191 : f 156708 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h223 : f 164964 = false) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h253 : f 148644 = false) (h255 : f 136356 = false) (h271 : f 68004 = true) (h276 : f 21156 = true) : False :=
  branch (f 100452)
    (fun h227 => have h68 := p130f (e120 f w) h74 h227
     have h73 := p031t (e133 f w) h68 h241
     have h100 := p031t (e122 f w) h68 h203
     have h156 := p032t (e122 f w) h68 h203
     have h183 := p132f (e134 f w) h73 h224
     have h181 := p132f (e135 f w) h73 h223
     have h15 := p120f (e60 f w) h100 h187
     have h101 := p231t (e215 f w) h181 h271
     have h105 := p021t (e311 f w) h15 h181
     have h31 := p120f (e239 f w) h101 h148
     have h200 := p123f (e312 f w) h105 h156
     Bool.noConfusion (h200.symm.trans (p023t (e240 f w) h31 h183)))
    (fun h227 => have h4 := p230t (e121 f w) h227 h276
     have h200 := p231t (e121 f w) h227 h276
     have h247 := p012f (e123 f w) h4 h191
     have h218 := p031f (e124 f w) h4 h253
     have h234 := p032f (e124 f w) h4 h253
     branch (f 24996)
       (fun h267 => have h61 := p230f (e125 f w) h148 h267
        have h80 := p231f (e125 f w) h148 h267
        have h5 := p130f (e244 f w) h190 h267
        have h70 := p031t (e129 f w) h61 h243
        have h183 := p132t (e141 f w) h80 h206
        have h230 := p032t (e97 f w) h5 h276
        Bool.noConfusion (h230.symm.trans (p123f (e131 f w) h70 h183)))
       (fun h267 => have h5 := p230t (e244 f w) h247 h267
        have h213 := p231t (e58 f w) h227 h267
        have h217 := p031f (e162 f w) h5 h255
        have h259 := p013f (e140 f w) h8 h213
        have h123 := p231t (e277 f w) h174 h259
        branch (f 25236)
          (fun h183 => node592 f w h74 h183 h200 h217 h224 h234 h243)
          (fun h183 => node593 f w h9 h41 h123 h148 h174 h183 h187 h206 h218 h227 h243 h247 h259)))

lemma node551 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = true) : False :=
  branch (f 68004)
    (fun h271 => have h191 := p031f (e45 f w) h9 h271
     branch (f 76068)
       (fun h206 => have h253 := p013f (e4 f w) h0 h206
        branch (f 105024)
          (fun h8 => node554 f w h8 h9 h41 h74 h91 h148 h187 h191 h203 h206 h224 h241 h253 h271 h276)
          (fun h8 => node561 f w h0 h8 h9 h41 h74 h187 h191 h203 h206 h224 h243 h253 h255 h271 h276))
       (fun h206 => have h8 := p130t (e24 f w) h206 h276
        have h223 := p132t (e24 f w) h206 h276
        have h190 := p031f (e5 f w) h8 h271
        branch (f 42384)
          (fun h51 => node575 f w h51 h74 h148 h206 h223 h271)
          (fun h51 => node576 f w h0 h8 h51 h74 h148 h190 h203 h206 h223 h241 h271 h276)))
    (fun h271 => have h8 := p230t (e5 f w) h243 h271
     have h190 := p231t (e5 f w) h243 h271
     have h191 := p231t (e45 f w) h241 h271
     branch (f 76068)
       (fun h206 => have h223 := p012f (e24 f w) h8 h206
        branch (f 42384)
          (fun h51 => node581 f w h51 h91 h187 h190 h206 h271)
          (fun h51 => node582 f w h9 h51 h91 h187 h190 h203 h206 h223 h241 h243 h271))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        have h223 := p132t (e24 f w) h206 h276
        branch (f 41364)
          (fun h174 => node586 f w h41 h74 h174 h223 h224 h241)
          (fun h174 => node587 f w h8 h9 h41 h74 h148 h174 h187 h190 h191 h203 h206 h223 h224 h241 h243 h253 h255 h271 h276)))

lemma node351 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h74 : f 169476 = false) (h203 : f 100644 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) : False :=
  branch (f 156816)
    (fun h41 => have h187 := p012f (e1 f w) h41 h74
     branch (f 21156)
       (fun h276 => have h91 := p031f (e2 f w) h41 h276
        have h148 := p032f (e2 f w) h41 h276
        branch (f 140388)
          (fun h224 => node354 f w h0 h41 h74 h91 h187 h203 h224 h243 h276)
          (fun h224 => node367 f w h0 h41 h74 h91 h148 h187 h203 h224 h243 h255 h276))
       (fun h276 => have h9 := p130t (e3 f w) h203 h276
        have h224 := p132t (e3 f w) h203 h276
        branch (f 165444)
          (fun h91 => node379 f w h0 h9 h41 h74 h91 h187 h203 h224 h243 h255 h276)
          (fun h91 => node400 f w h0 h9 h41 h74 h91 h187 h203 h224 h243 h276)))
    (fun h41 => have h187 := p032t (e1 f w) h41 h243
     branch (f 21156)
       (fun h276 => branch (f 165444)
          (fun h91 => node427 f w h0 h41 h74 h91 h187 h203 h243 h255 h276)
          (fun h91 => node490 f w h0 h41 h74 h91 h187 h203 h243 h255 h276))
       (fun h276 => have h91 := p031t (e2 f w) h41 h276
        have h148 := p032t (e2 f w) h41 h276
        have h9 := p130t (e3 f w) h203 h276
        have h224 := p132t (e3 f w) h203 h276
        branch (f 37476)
          (fun h241 => node546 f w h0 h9 h74 h91 h148 h187 h203 h224 h241 h243 h276)
          (fun h241 => node551 f w h0 h9 h41 h74 h91 h148 h187 h203 h224 h241 h243 h255 h276)))

lemma node602 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h40 : f 169104 = true) (h41 : f 156816 = false) (h51 : f 42384 = false) (h91 : f 165444 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h203 : f 100644 = true) (h224 : f 140388 = false) (h253 : f 148644 = true) (h255 : f 136356 = false) (h271 : f 68004 = false) : False :=
  have h178 := p032f (e6 f w) h51 h224
  have h85 := p031f (e11 f w) h51 h255
  have h139 := p032f (e11 f w) h51 h255
  have h47 := p120t (e32 f w) h85 h148
  have h261 := p123t (e32 f w) h85 h148
  have h97 := p021t (e14 f w) h40 h139
  have h277 := p023t (e14 f w) h40 h139
  have h99 := p031f (e21 f w) h47 h271
  have h232 := p032f (e62 f w) h8 h261
  have h132 := p132f (e28 f w) h97 h271
  have h138 := p032f (e19 f w) h41 h277
  have h24 := p130t (e48 f w) h99 h203
  have h264 := p123t (e30 f w) h91 h132
  have h86 := p231t (e12 f w) h138 h253
  have h212 := p031f (e10 f w) h0 h264
  have h180 := p132t (e49 f w) h99 h212
  branch (f 42576)
    (fun h33 => have h82 := p021f (e95 f w) h33 h180
     have h30 := p130t (e177 f w) h82 h203
     have h189 := p132t (e177 f w) h82 h203
     have h169 := p012f (e323 f w) h30 h86
     have h76 := p021f (e176 f w) h41 h189
     Bool.noConfusion (h76.symm.trans (p231t (e324 f w) h169 h232)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h94 := p031t (e69 f w) h33 h190
     have h29 := p120f (e52 f w) h81 h187
     have h170 := p012f (e71 f w) h24 h94
     Bool.noConfusion (h170.symm.trans (p012t (e174 f w) h29 h85)))

lemma node605 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = false) (h51 : f 42384 = true) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = true) (h223 : f 164964 = true) : False :=
  have h72 := p031t (e25 f w) h51 h223
  have h154 := p032t (e68 f w) h51 h191
  have h46 := p120f (e17 f w) h72 h187
  have h129 := p021f (e31 f w) h41 h154
  Bool.noConfusion (h129.symm.trans (p031t (e26 f w) h46 h203))

lemma node607 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h40 : f 169104 = true) (h51 : f 42384 = false) (h91 : f 165444 = true) (h190 : f 168996 = false) (h255 : f 136356 = false) (h271 : f 68004 = false) : False :=
  have h139 := p032f (e11 f w) h51 h255
  have h155 := p032f (e13 f w) h51 h190
  have h97 := p021t (e14 f w) h40 h139
  have h212 := p023t (e27 f w) h40 h155
  have h132 := p132f (e28 f w) h97 h271
  have h264 := p013f (e10 f w) h0 h212
  Bool.noConfusion (h264.symm.trans (p123t (e30 f w) h91 h132))

lemma node608 (f : Nat → Bool) (w : Law f) (h40 : f 169104 = true) (h41 : f 156816 = false) (h51 : f 42384 = true) (h91 : f 165444 = true) (h253 : f 148644 = true) (h271 : f 68004 = false) : False :=
  have h138 := p032t (e12 f w) h51 h253
  have h132 := p012t (e30 f w) h51 h91
  have h277 := p023f (e19 f w) h41 h138
  have h97 := p231f (e28 f w) h132 h271
  Bool.noConfusion (h97.symm.trans (p031t (e14 f w) h40 h277))

lemma node599 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = false) : False :=
  have h40 := p230f (e44 f w) h187 h241
  have h253 := p023f (e4 f w) h0 h241
  branch (f 68004)
    (fun h271 => have h191 := p231f (e45 f w) h241 h271
     branch (f 105024)
       (fun h8 => have h190 := p031f (e5 f w) h8 h271
        have h223 := p032f (e24 f w) h8 h276
        branch (f 42384)
          (fun h51 => node602 f w h0 h8 h40 h41 h51 h91 h148 h187 h190 h203 h224 h253 h255 h271)
          (fun h51 => node605 f w h41 h51 h187 h191 h203 h223))
       (fun h8 => have h190 := p021t (e5 f w) h8 h243
        branch (f 42384)
          (fun h51 => node607 f w h0 h40 h51 h91 h190 h255 h271)
          (fun h51 => node608 f w h40 h41 h51 h91 h253 h271)))
    (fun h271 => have h8 := p230t (e5 f w) h243 h271
     have h190 := p231t (e5 f w) h243 h271
     have h223 := p032f (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h85 := p031f (e11 f w) h51 h255
        have h139 := p032f (e11 f w) h51 h255
        have h112 := p031f (e13 f w) h51 h190
        have h155 := p032f (e13 f w) h51 h190
        have h261 := p123t (e32 f w) h85 h148
        have h97 := p021t (e14 f w) h40 h139
        have h24 := p120t (e16 f w) h112 h148
        have h212 := p023t (e27 f w) h40 h155
        have h166 := p012f (e15 f w) h24 h97
        have h233 := p132f (e9 f w) h212 h261
        Bool.noConfusion (h233.symm.trans (p123t (e7 f w) h74 h166)))
       (fun h51 => have h72 := p031t (e25 f w) h51 h223
        have h138 := p032t (e12 f w) h51 h253
        have h229 := p123f (e17 f w) h72 h187
        have h277 := p023f (e19 f w) h41 h138
        Bool.noConfusion (h277.symm.trans (p023t (e20 f w) h9 h229))))

lemma node616 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h47 : f 156048 = false) (h86 : f 141636 = false) (h178 : f 148116 = false) (h212 : f 99876 = true) (h241 : f 37476 = true) : False :=
  have h200 := p023f (e39 f w) h33 h178
  have h160 := p012f (e114 f w) h33 h86
  have h259 := p123t (e66 f w) h200 h241
  have h87 := p231t (e115 f w) h160 h212
  Bool.noConfusion (h87.symm.trans (p031f (e325 f w) h47 h259))

lemma node617 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h33 : f 42576 = true) (h85 : f 166212 = true) (h131 : f 170004 = true) (h154 : f 164436 = true) (h277 : f 67236 = false) : False :=
  have h161 := p012t (e34 f w) h33 h85
  have h238 := p023t (e89 f w) h33 h131
  have h115 := p231f (e107 f w) h161 h277
  have h192 := p021f (e90 f w) h8 h238
  Bool.noConfusion (h192.symm.trans (p123t (e109 f w) h115 h154))

lemma node612 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = false) (h91 : f 165444 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h241 : f 37476 = true) (h255 : f 136356 = false) (h276 : f 21156 = false) : False :=
  have h20 := p230t (e88 f w) h148 h241
  have h121 := p231t (e88 f w) h148 h241
  have h191 := p021t (e45 f w) h9 h241
  have h271 := p023t (e45 f w) h9 h241
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     have h223 := p032f (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h85 := p031f (e11 f w) h51 h255
        have h114 := p031f (e68 f w) h51 h191
        have h152 := p012f (e33 f w) h51 h121
        have h47 := p120t (e32 f w) h85 h148
        have h261 := p123t (e32 f w) h85 h148
        have h46 := p230t (e26 f w) h152 h203
        have h231 := p023f (e8 f w) h47 h187
        have h145 := p032f (e18 f w) h46 h261
        Bool.noConfusion (h145.symm.trans (p132t (e51 f w) h114 h231)))
       (fun h51 => have h72 := p031t (e25 f w) h51 h223
        have h180 := p032t (e25 f w) h51 h223
        have h132 := p012t (e30 f w) h51 h91
        have h155 := p032t (e13 f w) h51 h190
        have h46 := p120f (e17 f w) h72 h187
        have h229 := p123f (e17 f w) h72 h187
        have h212 := p023f (e49 f w) h20 h180
        have h97 := p231f (e28 f w) h132 h271
        have h129 := p031t (e26 f w) h46 h203
        have h277 := p023t (e20 f w) h9 h229
        have h40 := p120f (e27 f w) h129 h155
        have h154 := p012f (e31 f w) h41 h129
        have h215 := p013f (e31 f w) h41 h129
        have h138 := p032f (e19 f w) h41 h277
        have h139 := p012t (e14 f w) h40 h97
        have h178 := p132t (e50 f w) h97 h215
        have h86 := p021t (e12 f w) h51 h138
        have h85 := p231f (e11 f w) h139 h255
        have h47 := p120t (e32 f w) h85 h148
        have h131 := p032f (e21 f w) h47 h271
        branch (f 42576)
          (fun h33 => node616 f w h33 h47 h86 h178 h212 h241)
          (fun h33 => node617 f w h8 h33 h85 h131 h154 h277)))
    (fun h8 => branch (f 42384)
       (fun h51 => have h85 := p031f (e11 f w) h51 h255
        have h196 := p013f (e33 f w) h51 h121
        have h47 := p120t (e32 f w) h85 h148
        have h231 := p012t (e29 f w) h8 h196
        Bool.noConfusion (h231.symm.trans (p023f (e8 f w) h47 h187)))
       (fun h51 => have h132 := p012t (e30 f w) h51 h91
        have h264 := p013t (e30 f w) h51 h91
        have h46 := p230f (e28 f w) h132 h271
        have h231 := p032f (e10 f w) h0 h264
        have h152 := p032t (e26 f w) h46 h203
        have h196 := p021t (e29 f w) h8 h231
        Bool.noConfusion (h196.symm.trans (p123f (e33 f w) h121 h152))))

lemma node622 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h224 : f 140388 = true) (h241 : f 37476 = false) (h243 : f 25188 = true) (h255 : f 136356 = false) : False :=
  have h40 := p230f (e44 f w) h187 h241
  have h271 := p023f (e45 f w) h9 h241
  have h190 := p231t (e5 f w) h243 h271
  branch (f 42384)
    (fun h51 => have h85 := p031f (e11 f w) h51 h255
     have h155 := p032f (e13 f w) h51 h190
     have h261 := p123t (e32 f w) h85 h148
     have h212 := p023t (e27 f w) h40 h155
     Bool.noConfusion (h212.symm.trans (p031f (e9 f w) h9 h261)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h233 := p013t (e7 f w) h51 h74
     have h47 := p120f (e8 f w) h71 h187
     have h261 := p023f (e9 f w) h9 h233
     Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148)))

lemma node628 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h51 : f 42384 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h255 : f 136356 = false) : False :=
  have h85 := p031f (e11 f w) h51 h255
  have h196 := p013f (e33 f w) h51 h121
  have h47 := p120t (e32 f w) h85 h148
  have h231 := p012t (e29 f w) h8 h196
  Bool.noConfusion (h231.symm.trans (p023f (e8 f w) h47 h187))

lemma node629 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h233 := p013t (e7 f w) h51 h74
  have h47 := p120f (e8 f w) h71 h187
  have h261 := p023f (e9 f w) h9 h233
  Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))

lemma node631 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h223 := p032f (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h85 := p031f (e11 f w) h51 h255
     have h139 := p032f (e11 f w) h51 h255
     have h152 := p012f (e33 f w) h51 h121
     have h196 := p013f (e33 f w) h51 h121
     have h47 := p120t (e32 f w) h85 h148
     have h261 := p123t (e32 f w) h85 h148
     have h46 := p230t (e26 f w) h152 h203
     have h129 := p231t (e26 f w) h152 h203
     have h71 := p021f (e8 f w) h47 h187
     have h231 := p023f (e8 f w) h47 h187
     have h145 := p032f (e18 f w) h46 h261
     have h97 := p031f (e28 f w) h46 h271
     have h132 := p032f (e28 f w) h46 h271
     have h154 := p012f (e31 f w) h41 h129
     have h178 := p132t (e6 f w) h71 h224
     have h277 := p123t (e29 f w) h196 h231
     have h123 := p231t (e91 f w) h145 h243
     have h40 := p120t (e14 f w) h97 h139
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h200 := p023f (e39 f w) h33 h178
        have h188 := p132t (e110 f w) h81 h206
        have h259 := p123t (e66 f w) h200 h241
        have h73 := p021f (e326 f w) h46 h188
        have h174 := p132f (e277 f w) h123 h259
        have h183 := p132t (e134 f w) h73 h224
        have h78 := p231t (e275 f w) h174 h223
        Bool.noConfusion (h78.symm.trans (p021f (e172 f w) h40 h183)))
       (fun h33 => have h161 := p012t (e34 f w) h33 h85
        have h240 := p023t (e35 f w) h33 h132
        have h115 := p231f (e107 f w) h161 h277
        have h192 := p021f (e37 f w) h9 h240
        Bool.noConfusion (h192.symm.trans (p123t (e109 f w) h115 h154))))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h233 := p013t (e7 f w) h51 h74
     have h47 := p120f (e8 f w) h71 h187
     have h261 := p023f (e9 f w) h9 h233
     Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148)))

lemma node636 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h9 : f 92736 = false) (h74 : f 169476 = true) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h224 : f 140388 = true) (h255 : f 136356 = false) : False :=
  branch (f 42384)
    (fun h51 => have h85 := p031f (e11 f w) h51 h255
     have h196 := p013f (e33 f w) h51 h121
     have h47 := p120t (e32 f w) h85 h148
     have h231 := p012t (e29 f w) h8 h196
     Bool.noConfusion (h231.symm.trans (p023f (e8 f w) h47 h187)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h233 := p013t (e7 f w) h51 h74
     have h47 := p120f (e8 f w) h71 h187
     have h261 := p023f (e9 f w) h9 h233
     Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148)))

lemma node625 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = false) : False :=
  have h121 := p231t (e88 f w) h148 h241
  branch (f 68004)
    (fun h271 => branch (f 76068)
       (fun h206 => have h8 := p130f (e24 f w) h206 h276
        branch (f 42384)
          (fun h51 => node628 f w h8 h51 h121 h148 h187 h255)
          (fun h51 => node629 f w h9 h51 h74 h148 h187 h224))
       (fun h206 => branch (f 105024)
          (fun h8 => node631 f w h8 h9 h41 h74 h121 h148 h187 h203 h206 h224 h241 h243 h255 h271 h276)
          (fun h8 => node636 f w h8 h9 h74 h121 h148 h187 h224 h255)))
    (fun h271 => have h190 := p231t (e5 f w) h243 h271
     branch (f 42384)
       (fun h51 => have h112 := p031f (e13 f w) h51 h190
        have h152 := p012f (e33 f w) h51 h121
        have h229 := p123t (e16 f w) h112 h148
        have h46 := p230t (e26 f w) h152 h203
        Bool.noConfusion (h46.symm.trans (p230f (e17 f w) h187 h229)))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h233 := p013t (e7 f w) h51 h74
        have h47 := p120f (e8 f w) h71 h187
        have h261 := p023f (e9 f w) h9 h233
        Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))))

lemma node644 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h241 : f 37476 = false) (h255 : f 136356 = false) (h276 : f 21156 = true) : False :=
  have h40 := p230f (e44 f w) h187 h241
  have h191 := p021f (e45 f w) h9 h241
  have h271 := p023f (e45 f w) h9 h241
  have h145 := p032t (e46 f w) h40 h276
  branch (f 42384)
    (fun h51 => have h85 := p031f (e11 f w) h51 h255
     have h132 := p012f (e30 f w) h51 h91
     have h261 := p123t (e32 f w) h85 h148
     have h46 := p230t (e28 f w) h132 h271
     Bool.noConfusion (h46.symm.trans (p230f (e18 f w) h145 h261)))
    (fun h51 => have h233 := p013t (e7 f w) h51 h74
     have h154 := p032t (e68 f w) h51 h191
     have h212 := p021f (e9 f w) h9 h233
     have h129 := p021f (e31 f w) h41 h154
     Bool.noConfusion (h129.symm.trans (p031t (e27 f w) h40 h212)))

lemma node650 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h41 : f 156816 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h255 : f 136356 = false) : False :=
  have h223 := p012f (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h85 := p031f (e11 f w) h51 h255
     have h152 := p012f (e33 f w) h51 h121
     have h47 := p120t (e32 f w) h85 h148
     have h129 := p231t (e26 f w) h152 h203
     Bool.noConfusion (h129.symm.trans (p031f (e61 f w) h47 h206)))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h154 := p032t (e68 f w) h51 h191
     have h46 := p120f (e17 f w) h72 h187
     have h129 := p021f (e31 f w) h41 h154
     Bool.noConfusion (h129.symm.trans (p031t (e26 f w) h46 h203)))

lemma node653 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = true) (h41 : f 156816 = false) (h74 : f 169476 = true) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h253 : f 148644 = true) (h255 : f 136356 = false) : False :=
  branch (f 42384)
    (fun h51 => have h85 := p031f (e11 f w) h51 h255
     have h196 := p013f (e33 f w) h51 h121
     have h47 := p120t (e32 f w) h85 h148
     have h231 := p012t (e29 f w) h8 h196
     Bool.noConfusion (h231.symm.trans (p023f (e8 f w) h47 h187)))
    (fun h51 => have h166 := p012t (e7 f w) h51 h74
     have h138 := p032t (e12 f w) h51 h253
     have h24 := p230f (e15 f w) h166 h206
     have h99 := p021f (e19 f w) h41 h138
     Bool.noConfusion (h99.symm.trans (p031t (e48 f w) h24 h203)))

lemma node657 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h51 : f 42384 = false) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h255 : f 136356 = false) : False :=
  have h85 := p031f (e11 f w) h51 h255
  have h264 := p013f (e30 f w) h51 h91
  have h47 := p120t (e32 f w) h85 h148
  have h261 := p123t (e32 f w) h85 h148
  have h231 := p023f (e8 f w) h47 h187
  have h212 := p031f (e9 f w) h9 h261
  Bool.noConfusion (h212.symm.trans (p231t (e10 f w) h231 h264))

lemma node658 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h20 : f 173136 = false) (h41 : f 156816 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h241 : f 37476 = true) (h271 : f 68004 = false) : False :=
  have h166 := p012t (e7 f w) h51 h74
  have h233 := p013t (e7 f w) h51 h74
  have h154 := p032t (e68 f w) h51 h191
  have h261 := p023f (e9 f w) h9 h233
  have h129 := p021f (e31 f w) h41 h154
  have h215 := p023f (e31 f w) h41 h154
  have h47 := p230t (e32 f w) h148 h261
  have h85 := p231t (e32 f w) h148 h261
  have h46 := p130t (e26 f w) h129 h203
  have h71 := p021f (e8 f w) h47 h187
  have h231 := p023f (e8 f w) h47 h187
  have h132 := p032f (e28 f w) h46 h271
  have h178 := p012t (e6 f w) h51 h71
  branch (f 42576)
    (fun h33 => have h200 := p023f (e39 f w) h33 h178
     have h161 := p012f (e34 f w) h33 h85
     have h259 := p123t (e66 f w) h200 h241
     have h87 := p231t (e36 f w) h161 h215
     Bool.noConfusion (h87.symm.trans (p031f (e325 f w) h47 h259)))
    (fun h33 => have h94 := p031t (e69 f w) h33 h190
     have h240 := p023t (e35 f w) h33 h132
     have h182 := p012f (e327 f w) h20 h94
     have h70 := p231f (e328 f w) h166 h240
     Bool.noConfusion (h70.symm.trans (p231t (e189 f w) h182 h231)))

lemma node647 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = true) : False :=
  have h20 := p230t (e88 f w) h148 h241
  have h121 := p231t (e88 f w) h148 h241
  branch (f 68004)
    (fun h271 => have h191 := p031f (e45 f w) h9 h271
     branch (f 76068)
       (fun h206 => have h253 := p013f (e4 f w) h0 h206
        branch (f 105024)
          (fun h8 => node650 f w h8 h41 h121 h148 h187 h191 h203 h206 h255)
          (fun h8 => node653 f w h8 h41 h74 h121 h148 h187 h203 h206 h253 h255))
       (fun h206 => have h8 := p130t (e24 f w) h206 h276
        have h190 := p031f (e5 f w) h8 h271
        branch (f 42384)
          (fun h51 => node657 f w h9 h51 h91 h148 h187 h255)
          (fun h51 => node658 f w h9 h20 h41 h51 h74 h148 h187 h190 h191 h203 h241 h271)))
    (fun h271 => have h190 := p231t (e5 f w) h243 h271
     branch (f 42384)
       (fun h51 => have h132 := p012f (e30 f w) h51 h91
        have h112 := p031f (e13 f w) h51 h190
        have h46 := p230t (e28 f w) h132 h271
        have h229 := p123t (e16 f w) h112 h148
        Bool.noConfusion (h229.symm.trans (p023f (e17 f w) h46 h187)))
       (fun h51 => have h233 := p013t (e7 f w) h51 h74
        have h212 := p021f (e9 f w) h9 h233
        have h261 := p023f (e9 f w) h9 h233
        have h47 := p230t (e32 f w) h148 h261
        have h71 := p021f (e8 f w) h47 h187
        have h231 := p023f (e8 f w) h47 h187
        have h178 := p012t (e6 f w) h51 h71
        have h264 := p123t (e10 f w) h212 h231
        have h97 := p021f (e50 f w) h20 h178
        have h132 := p132f (e30 f w) h91 h264
        Bool.noConfusion (h132.symm.trans (p132t (e28 f w) h97 h271))))

lemma node665 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h224 : f 140388 = false) (h241 : f 37476 = false) (h243 : f 25188 = true) : False :=
  have h40 := p230f (e44 f w) h187 h241
  have h20 := p230f (e88 f w) h148 h241
  have h271 := p023f (e45 f w) h9 h241
  have h253 := p023f (e4 f w) h0 h241
  have h190 := p231t (e5 f w) h243 h271
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h155 := p032f (e13 f w) h51 h190
     have h215 := p023t (e50 f w) h20 h178
     have h129 := p021t (e27 f w) h40 h155
     Bool.noConfusion (h129.symm.trans (p031f (e31 f w) h41 h215)))
    (fun h51 => have h233 := p013t (e7 f w) h51 h74
     have h138 := p032t (e12 f w) h51 h253
     have h212 := p021f (e9 f w) h9 h233
     have h99 := p021f (e19 f w) h41 h138
     Bool.noConfusion (h99.symm.trans (p031t (e49 f w) h20 h212)))

lemma node674 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h46 : f 168336 = false) (h86 : f 141636 = false) (h180 : f 135828 = false) (h212 : f 99876 = true) (h243 : f 25188 = true) : False :=
  have h199 := p023f (e95 f w) h33 h180
  have h160 := p012f (e114 f w) h33 h86
  have h260 := p123t (e168 f w) h199 h243
  have h87 := p231t (e115 f w) h160 h212
  Bool.noConfusion (h87.symm.trans (p031f (e72 f w) h46 h260))

lemma node675 (f : Nat → Bool) (w : Law f) (h24 : f 172368 = false) (h33 : f 42576 = true) (h85 : f 166212 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h94 := p031t (e69 f w) h33 h190
  have h29 := p120f (e52 f w) h81 h187
  have h170 := p012f (e71 f w) h24 h94
  Bool.noConfusion (h170.symm.trans (p012t (e174 f w) h29 h85))

lemma node671 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) (h255 : f 136356 = false) (h271 : f 68004 = false) : False :=
  have h190 := p031f (e5 f w) h8 h271
  have h223 := p012f (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h178 := p032f (e6 f w) h51 h224
     have h85 := p031f (e11 f w) h51 h255
     have h139 := p032f (e11 f w) h51 h255
     branch (f 156048)
       (fun h47 => have h99 := p031f (e21 f w) h47 h271
        have h129 := p031f (e61 f w) h47 h206
        have h24 := p130t (e48 f w) h99 h203
        have h46 := p130t (e26 f w) h129 h203
        have h97 := p031f (e15 f w) h24 h206
        have h166 := p032f (e15 f w) h24 h206
        have h72 := p021f (e17 f w) h46 h187
        have h277 := p123t (e14 f w) h97 h139
        have h233 := p123t (e7 f w) h74 h166
        have h180 := p132t (e25 f w) h72 h223
        have h138 := p032f (e19 f w) h41 h277
        have h212 := p021f (e9 f w) h9 h233
        have h86 := p231t (e12 f w) h138 h253
        branch (f 42576)
          (fun h33 => node674 f w h33 h46 h86 h180 h212 h243)
          (fun h33 => node675 f w h24 h33 h85 h178 h187 h190))
       (fun h47 => have h231 := p013t (e8 f w) h47 h71
        have h261 := p013t (e32 f w) h47 h85
        have h277 := p023f (e29 f w) h8 h231
        have h233 := p032f (e9 f w) h9 h261
        have h97 := p231t (e14 f w) h139 h277
        have h166 := p132t (e7 f w) h74 h233
        Bool.noConfusion (h166.symm.trans (p132f (e15 f w) h97 h206))))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h154 := p032t (e68 f w) h51 h191
     have h46 := p120f (e17 f w) h72 h187
     have h129 := p021f (e31 f w) h41 h154
     Bool.noConfusion (h129.symm.trans (p031t (e26 f w) h46 h203)))

lemma node678 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h187 : f 68244 = false) (h203 : f 100644 = true) (h206 : f 76068 = false) (h224 : f 140388 = false) (h253 : f 148644 = true) (h255 : f 136356 = false) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h223 := p032t (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h180 := p032f (e25 f w) h51 h223
     have h139 := p032f (e11 f w) h51 h255
     branch (f 156048)
       (fun h47 => have h231 := p023f (e8 f w) h47 h187
        have h129 := p031f (e61 f w) h47 h206
        have h196 := p021t (e29 f w) h8 h231
        have h152 := p132t (e26 f w) h129 h203
        Bool.noConfusion (h152.symm.trans (p032f (e33 f w) h51 h196)))
       (fun h47 => have h231 := p013t (e8 f w) h47 h71
        have h212 := p021f (e10 f w) h0 h231
        have h264 := p023f (e10 f w) h0 h231
        have h99 := p231t (e49 f w) h180 h212
        have h132 := p132t (e30 f w) h91 h264
        have h277 := p013f (e19 f w) h41 h99
        have h97 := p231f (e28 f w) h132 h271
        Bool.noConfusion (h97.symm.trans (p231t (e14 f w) h139 h277))))
    (fun h51 => have h166 := p012t (e7 f w) h51 h74
     have h138 := p032t (e12 f w) h51 h253
     have h24 := p230f (e15 f w) h166 h206
     have h99 := p021f (e19 f w) h41 h138
     Bool.noConfusion (h99.symm.trans (p031t (e48 f w) h24 h203)))

lemma node684 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h51 : f 42384 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h223 : f 164964 = false) (h224 : f 140388 = false) (h253 : f 148644 = false) (h255 : f 136356 = false) (h271 : f 68004 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h180 := p032f (e25 f w) h51 h223
  have h139 := p032f (e11 f w) h51 h255
  have h86 := p031f (e12 f w) h51 h253
  branch (f 156048)
    (fun h47 => have h261 := p023f (e32 f w) h47 h148
     have h99 := p031f (e21 f w) h47 h271
     have h46 := p130t (e18 f w) h86 h261
     have h212 := p123t (e49 f w) h99 h180
     have h132 := p032f (e28 f w) h46 h271
     have h264 := p013f (e10 f w) h0 h212
     Bool.noConfusion (h264.symm.trans (p123t (e30 f w) h91 h132)))
    (fun h47 => have h231 := p013t (e8 f w) h47 h71
     have h277 := p023f (e29 f w) h8 h231
     have h264 := p023f (e10 f w) h0 h231
     have h97 := p231t (e14 f w) h139 h277
     have h132 := p132t (e30 f w) h91 h264
     Bool.noConfusion (h132.symm.trans (p132f (e28 f w) h97 h271)))

lemma node687 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = false) (h51 : f 42384 = true) (h91 : f 165444 = true) (h191 : f 156708 = true) (h203 : f 100644 = true) (h271 : f 68004 = false) : False :=
  have h132 := p012t (e30 f w) h51 h91
  have h154 := p032t (e68 f w) h51 h191
  have h46 := p230f (e28 f w) h132 h271
  have h129 := p021f (e31 f w) h41 h154
  Bool.noConfusion (h129.symm.trans (p031t (e26 f w) h46 h203))

lemma node690 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = false) (h51 : f 42384 = false) (h74 : f 169476 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h191 : f 156708 = false) (h206 : f 76068 = false) (h224 : f 140388 = false) (h255 : f 136356 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h85 := p031f (e11 f w) h51 h255
  have h139 := p032f (e11 f w) h51 h255
  have h155 := p032f (e13 f w) h51 h190
  have h114 := p031f (e68 f w) h51 h191
  branch (f 156048)
    (fun h47 => have h231 := p023f (e8 f w) h47 h187
     have h129 := p031f (e61 f w) h47 h206
     have h24 := p130t (e51 f w) h114 h231
     have h212 := p123t (e27 f w) h129 h155
     have h166 := p032f (e15 f w) h24 h206
     have h233 := p012f (e9 f w) h9 h212
     Bool.noConfusion (h233.symm.trans (p123t (e7 f w) h74 h166)))
    (fun h47 => have h231 := p013t (e8 f w) h47 h71
     have h261 := p013t (e32 f w) h47 h85
     have h277 := p023f (e29 f w) h8 h231
     have h233 := p032f (e9 f w) h9 h261
     have h97 := p231t (e14 f w) h139 h277
     have h166 := p132t (e7 f w) h74 h233
     Bool.noConfusion (h166.symm.trans (p132f (e15 f w) h97 h206)))

lemma node693 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = true) (h74 : f 169476 = true) (h187 : f 68244 = false) (h206 : f 76068 = false) (h223 : f 164964 = true) (h271 : f 68004 = true) : False :=
  have h72 := p031t (e25 f w) h51 h223
  have h166 := p012t (e7 f w) h51 h74
  have h46 := p120f (e17 f w) h72 h187
  have h97 := p231f (e15 f w) h166 h206
  Bool.noConfusion (h97.symm.trans (p031t (e28 f w) h46 h271))

lemma node698 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h97 : f 39492 = true) (h131 : f 170004 = false) (h166 : f 149652 = false) (h178 : f 148116 = true) (h190 : f 168996 = false) (h191 : f 156708 = false) (h196 : f 168228 = true) (h261 : f 22692 = true) : False :=
  have h94 := p031f (e69 f w) h33 h190
  have h172 := p032f (e57 f w) h33 h191
  have h110 := p021f (e89 f w) h33 h131
  have h27 := p130t (e329 f w) h94 h196
  have h32 := p120t (e108 f w) h97 h172
  have h179 := p132t (e330 f w) h110 h261
  have h200 := p023f (e53 f w) h27 h166
  have h81 := p021f (e331 f w) h32 h179
  Bool.noConfusion (h81.symm.trans (p231t (e39 f w) h178 h200))

lemma node699 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h33 : f 42576 = true) (h86 : f 141636 = true) (h129 : f 23172 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h211 := p013t (e114 f w) h33 h86
  have h29 := p120f (e52 f w) h81 h187
  have h230 := p012f (e126 f w) h0 h211
  Bool.noConfusion (h230.symm.trans (p013t (e332 f w) h29 h129))

lemma node701 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h40 : f 169104 = false) (h74 : f 169476 = true) (h190 : f 168996 = false) (h206 : f 76068 = true) (h231 : f 26724 = true) (h262 : f 147876 = false) : False :=
  have h173 := p032f (e69 f w) h33 h190
  have h69 := p120t (e82 f w) h74 h173
  have h76 := p231t (e159 f w) h173 h231
  have h81 := p031f (e85 f w) h69 h262
  have h188 := p012f (e208 f w) h40 h76
  Bool.noConfusion (h188.symm.trans (p132t (e110 f w) h81 h206))

lemma node702 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h40 : f 169104 = false) (h86 : f 141636 = true) (h151 : f 165972 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h211 := p013t (e114 f w) h33 h86
  have h207 := p123f (e52 f w) h81 h187
  have h128 := p031f (e151 f w) h40 h211
  Bool.noConfusion (h128.symm.trans (p231t (e198 f w) h151 h207))

lemma node695 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h51 : f 42384 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = false) (h191 : f 156708 = false) (h206 : f 76068 = true) (h223 : f 164964 = false) (h224 : f 140388 = false) (h253 : f 148644 = false) (h255 : f 136356 = false) (h271 : f 68004 = true) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h178 := p032f (e6 f w) h51 h224
  have h180 := p032f (e25 f w) h51 h223
  have h85 := p031f (e11 f w) h51 h255
  have h139 := p032f (e11 f w) h51 h255
  have h86 := p031f (e12 f w) h51 h253
  have h138 := p032f (e12 f w) h51 h253
  have h114 := p031f (e68 f w) h51 h191
  branch (f 156048)
    (fun h47 => have h231 := p023f (e8 f w) h47 h187
     have h261 := p023f (e32 f w) h47 h148
     have h24 := p130t (e51 f w) h114 h231
     have h145 := p132t (e51 f w) h114 h231
     have h46 := p130t (e18 f w) h86 h261
     have h229 := p023f (e16 f w) h24 h148
     branch (f 67236)
       (fun h277 => have h99 := p031f (e19 f w) h41 h277
        have h196 := p031f (e29 f w) h8 h277
        have h20 := p120t (e49 f w) h99 h180
        have h212 := p123t (e49 f w) h99 h180
        have h131 := p132t (e21 f w) h99 h271
        have h121 := p021f (e88 f w) h20 h148
        have h264 := p013f (e10 f w) h0 h212
        have h233 := p012f (e9 f w) h9 h212
        have h152 := p132t (e33 f w) h121 h196
        have h132 := p132t (e30 f w) h91 h264
        have h166 := p132t (e7 f w) h74 h233
        have h129 := p021f (e26 f w) h46 h152
        have h97 := p021f (e28 f w) h46 h132
        branch (f 42576)
          (fun h33 => node698 f w h33 h97 h131 h166 h178 h190 h191 h196 h261)
          (fun h33 => node699 f w h0 h33 h86 h129 h178 h187))
       (fun h277 => have h40 := p230t (e14 f w) h139 h277
        have h99 := p231t (e19 f w) h138 h277
        have h197 := p231t (e20 f w) h229 h277
        have h92 := p021f (e46 f w) h40 h145
        have h131 := p012f (e21 f w) h47 h99
        have h151 := p032f (e92 f w) h51 h197
        have h262 := p123t (e23 f w) h92 h131
        branch (f 42576)
          (fun h33 => node701 f w h33 h40 h74 h190 h206 h231 h262)
          (fun h33 => node702 f w h33 h40 h86 h151 h178 h187)))
    (fun h47 => have h231 := p013t (e8 f w) h47 h71
     have h261 := p013t (e32 f w) h47 h85
     have h131 := p032t (e21 f w) h47 h271
     have h196 := p021f (e29 f w) h8 h231
     have h277 := p023f (e29 f w) h8 h231
     have h233 := p032f (e9 f w) h9 h261
     have h232 := p032f (e62 f w) h8 h261
     have h92 := p021f (e23 f w) h51 h131
     have h40 := p230t (e14 f w) h139 h277
     have h97 := p231t (e14 f w) h139 h277
     have h166 := p132t (e7 f w) h74 h233
     have h75 := p021f (e44 f w) h40 h187
     have h24 := p120f (e15 f w) h97 h166
     have h168 := p132t (e47 f w) h75 h232
     branch (f 42576)
       (fun h33 => have h94 := p031f (e69 f w) h33 h190
        have h205 := p013t (e71 f w) h24 h94
        have h27 := p130t (e329 f w) h94 h196
        have h82 := p231f (e73 f w) h187 h205
        have h199 := p023f (e260 f w) h27 h168
        Bool.noConfusion (h199.symm.trans (p123t (e95 f w) h82 h180)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h199 := p023t (e95 f w) h33 h180
        have h213 := p013t (e34 f w) h33 h85
        have h29 := p120f (e52 f w) h81 h187
        have h207 := p123f (e52 f w) h81 h187
        have h2 := p130f (e333 f w) h199 h261
        have h259 := p013f (e140 f w) h8 h213
        have h170 := p012t (e174 f w) h29 h85
        have h25 := p130t (e54 f w) h92 h207
        have h201 := p031t (e334 f w) h2 h259
        Bool.noConfusion (h201.symm.trans (p023f (e335 f w) h25 h170))))

lemma node710 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = false) (h46 : f 168336 = false) (h51 : f 42384 = true) (h139 : f 156180 = false) (h276 : f 21156 = true) (h277 : f 67236 = false) : False :=
  have h40 := p230f (e14 f w) h139 h277
  have h138 := p032f (e19 f w) h41 h277
  have h145 := p032t (e46 f w) h40 h276
  have h86 := p021t (e12 f w) h51 h138
  Bool.noConfusion (h86.symm.trans (p021f (e18 f w) h46 h145))

lemma node711 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h24 : f 172368 = false) (h46 : f 168336 = false) (h51 : f 42384 = true) (h85 : f 166212 = true) (h97 : f 39492 = true) (h155 : f 139860 = false) (h166 : f 149652 = false) (h178 : f 148116 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h212 : f 99876 = true) (h253 : f 148644 = false) (h277 : f 67236 = true) : False :=
  have h40 := p130t (e14 f w) h97 h277
  have h75 := p021f (e44 f w) h40 h187
  have h129 := p021f (e27 f w) h40 h155
  have h168 := p012t (e47 f w) h51 h75
  have h152 := p132t (e26 f w) h129 h203
  have h99 := p021f (e48 f w) h24 h168
  have h20 := p130t (e49 f w) h99 h212
  have h138 := p132t (e19 f w) h99 h277
  have h86 := p231f (e12 f w) h138 h253
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h172 := p032f (e57 f w) h33 h191
     have h188 := p132t (e110 f w) h81 h206
     have h228 := p123t (e336 f w) h75 h172
     Bool.noConfusion (h228.symm.trans (p023f (e326 f w) h46 h188)))
    (fun h33 => have h213 := p013t (e34 f w) h33 h85
     have h211 := p013t (e114 f w) h33 h86
     have h37 := p230f (e337 f w) h166 h213
     have h183 := p032f (e132 f w) h20 h213
     have h260 := p013f (e211 f w) h9 h211
     have h208 := p013t (e338 f w) h37 h86
     have h109 := p231t (e339 f w) h183 h260
     Bool.noConfusion (h109.symm.trans (p231f (e340 f w) h152 h208)))

lemma node706 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h253 : f 148644 = false) (h255 : f 136356 = false) (h271 : f 68004 = true) (h276 : f 21156 = true) : False :=
  have h166 := p012t (e7 f w) h51 h74
  have h233 := p013t (e7 f w) h51 h74
  have h264 := p013t (e30 f w) h51 h91
  have h212 := p021f (e9 f w) h9 h233
  have h261 := p023f (e9 f w) h9 h233
  have h231 := p032f (e10 f w) h0 h264
  branch (f 156048)
    (fun h47 => have h71 := p021f (e8 f w) h47 h187
     have h85 := p021f (e32 f w) h47 h148
     have h178 := p012t (e6 f w) h51 h71
     have h139 := p012t (e11 f w) h51 h85
     branch (f 39492)
       (fun h97 => have h215 := p123f (e50 f w) h97 h178
        have h24 := p120f (e15 f w) h97 h166
        have h40 := p120f (e14 f w) h97 h139
        have h232 := p132t (e62 f w) h215 h261
        have h168 := p032t (e48 f w) h24 h203
        have h75 := p031t (e44 f w) h40 h241
        Bool.noConfusion (h75.symm.trans (p231f (e47 f w) h168 h232)))
       (fun h97 => have h24 := p130t (e15 f w) h97 h206
        have h46 := p130t (e28 f w) h97 h271
        have h112 := p021f (e16 f w) h24 h148
        have h155 := p012t (e13 f w) h51 h112
        branch (f 67236)
          (fun h277 => node710 f w h41 h46 h51 h139 h276 h277)
          (fun h277 => node711 f w h9 h24 h46 h51 h85 h97 h155 h166 h178 h187 h191 h203 h206 h212 h253 h277)))
    (fun h47 => have h71 := p031t (e8 f w) h47 h231
     have h85 := p031t (e32 f w) h47 h261
     have h99 := p031t (e21 f w) h47 h271
     have h129 := p031t (e61 f w) h47 h206
     have h178 := p132f (e6 f w) h71 h224
     have h139 := p132f (e11 f w) h85 h255
     have h277 := p013f (e19 f w) h41 h99
     have h215 := p013f (e31 f w) h41 h129
     have h40 := p230t (e14 f w) h139 h277
     have h97 := p231t (e14 f w) h139 h277
     have h20 := p230t (e50 f w) h178 h215
     have h155 := p012f (e27 f w) h40 h129
     have h24 := p120f (e15 f w) h97 h166
     have h180 := p012f (e49 f w) h20 h99
     have h112 := p021t (e13 f w) h51 h155
     have h145 := p032t (e51 f w) h24 h231
     have h72 := p021t (e25 f w) h51 h180
     have h229 := p123f (e16 f w) h112 h148
     have h92 := p021f (e46 f w) h40 h145
     have h197 := p231t (e20 f w) h229 h277
     branch (f 42576)
       (fun h33 => have h161 := p012f (e34 f w) h33 h85
        have h100 := p031f (e70 f w) h33 h233
        have h55 := p120t (e202 f w) h74 h161
        have h183 := p132t (e171 f w) h100 h271
        have h184 := p012f (e182 f w) h55 h72
        have h78 := p021f (e172 f w) h40 h183
        Bool.noConfusion (h78.symm.trans (p231t (e184 f w) h184 h243)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h82 := p021t (e95 f w) h33 h180
        have h207 := p123f (e52 f w) h81 h187
        have h141 := p132f (e190 f w) h82 h264
        have h25 := p130t (e54 f w) h92 h207
        have h98 := p231t (e246 f w) h141 h276
        Bool.noConfusion (h98.symm.trans (p031f (e341 f w) h25 h197))))

lemma node668 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = true) (h224 : f 140388 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) (h276 : f 21156 = true) : False :=
  branch (f 68004)
    (fun h271 => have h191 := p031f (e45 f w) h9 h271
     branch (f 76068)
       (fun h206 => have h253 := p013f (e4 f w) h0 h206
        branch (f 105024)
          (fun h8 => node671 f w h8 h9 h41 h74 h187 h191 h203 h206 h224 h243 h253 h255 h271)
          (fun h8 => node678 f w h0 h8 h41 h74 h91 h187 h203 h206 h224 h253 h255 h271 h276))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        have h8 := p130t (e24 f w) h206 h276
        have h223 := p132t (e24 f w) h206 h276
        branch (f 42384)
          (fun h51 => node684 f w h0 h8 h51 h91 h148 h223 h224 h253 h255 h271)
          (fun h51 => node687 f w h41 h51 h91 h191 h203 h271)))
    (fun h271 => have h8 := p230t (e5 f w) h243 h271
     have h190 := p231t (e5 f w) h243 h271
     have h191 := p231t (e45 f w) h241 h271
     branch (f 76068)
       (fun h206 => have h223 := p012f (e24 f w) h8 h206
        branch (f 42384)
          (fun h51 => node690 f w h8 h9 h51 h74 h187 h190 h191 h206 h224 h255)
          (fun h51 => node693 f w h51 h74 h187 h206 h223 h271))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        have h223 := p132t (e24 f w) h206 h276
        branch (f 42384)
          (fun h51 => node695 f w h0 h8 h9 h41 h51 h74 h91 h148 h187 h190 h191 h206 h223 h224 h253 h255 h271)
          (fun h51 => node706 f w h0 h9 h41 h51 h74 h91 h148 h187 h191 h203 h206 h224 h241 h243 h253 h255 h271 h276)))

lemma node596 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h74 : f 169476 = true) (h203 : f 100644 = true) (h243 : f 25188 = true) (h255 : f 136356 = false) : False :=
  have h41 := p130t (e1 f w) h74 h243
  have h187 := p132t (e1 f w) h74 h243
  branch (f 21156)
    (fun h276 => have h91 := p031f (e2 f w) h41 h276
     have h148 := p032f (e2 f w) h41 h276
     branch (f 140388)
       (fun h224 => have h9 := p230f (e3 f w) h224 h276
        branch (f 37476)
          (fun h241 => node599 f w h0 h9 h41 h74 h91 h148 h187 h203 h224 h241 h243 h255 h276)
          (fun h241 => node612 f w h0 h9 h41 h91 h148 h187 h203 h241 h255 h276))
       (fun h224 => have h9 := p120t (e3 f w) h203 h224
        branch (f 37476)
          (fun h241 => node622 f w h9 h74 h148 h187 h224 h241 h243 h255)
          (fun h241 => node625 f w h9 h41 h74 h148 h187 h203 h224 h241 h243 h255 h276)))
    (fun h276 => have h9 := p130t (e3 f w) h203 h276
     have h224 := p132t (e3 f w) h203 h276
     branch (f 165444)
       (fun h91 => have h148 := p012f (e2 f w) h41 h91
        branch (f 37476)
          (fun h241 => node644 f w h9 h41 h74 h91 h148 h187 h241 h255 h276)
          (fun h241 => node647 f w h0 h9 h41 h74 h91 h148 h187 h203 h241 h243 h255 h276))
       (fun h91 => have h148 := p132t (e2 f w) h91 h276
        branch (f 37476)
          (fun h241 => node665 f w h0 h9 h41 h74 h148 h187 h224 h241 h243)
          (fun h241 => node668 f w h0 h9 h41 h74 h91 h148 h187 h203 h224 h241 h243 h255 h276)))

lemma node724 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h206 : f 76068 = true) (h271 : f 68004 = false) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h233 := p013f (e7 f w) h51 h74
  have h97 := p231t (e15 f w) h166 h206
  have h212 := p021t (e9 f w) h9 h233
  have h132 := p132f (e28 f w) h97 h271
  have h264 := p013f (e10 f w) h0 h212
  Bool.noConfusion (h264.symm.trans (p123t (e30 f w) h91 h132))

lemma node725 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h41 : f 156816 = false) (h51 : f 42384 = true) (h91 : f 165444 = true) (h190 : f 168996 = true) (h206 : f 76068 = true) (h253 : f 148644 = true) (h271 : f 68004 = false) : False :=
  have h138 := p032t (e12 f w) h51 h253
  have h132 := p012t (e30 f w) h51 h91
  have h112 := p031t (e13 f w) h51 h190
  have h277 := p023f (e19 f w) h41 h138
  have h97 := p231f (e28 f w) h132 h271
  have h229 := p032t (e20 f w) h9 h277
  have h24 := p130t (e15 f w) h97 h206
  Bool.noConfusion (h24.symm.trans (p130f (e16 f w) h112 h229))

lemma node727 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h74 : f 169476 = false) (h187 : f 68244 = true) (h206 : f 76068 = true) (h223 : f 164964 = false) (h271 : f 68004 = false) : False :=
  have h72 := p031f (e25 f w) h51 h223
  have h166 := p012f (e7 f w) h51 h74
  have h46 := p120t (e17 f w) h72 h187
  have h97 := p231t (e15 f w) h166 h206
  Bool.noConfusion (h97.symm.trans (p031f (e28 f w) h46 h271))

lemma node728 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h41 : f 156816 = false) (h51 : f 42384 = true) (h91 : f 165444 = true) (h253 : f 148644 = true) : False :=
  have h138 := p032t (e12 f w) h51 h253
  have h264 := p013t (e30 f w) h51 h91
  have h277 := p023f (e19 f w) h41 h138
  have h231 := p032f (e10 f w) h0 h264
  Bool.noConfusion (h231.symm.trans (p032t (e29 f w) h8 h277))

lemma node731 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h72 : f 157956 = false) (h97 : f 39492 = false) (h190 : f 168996 = false) (h231 : f 26724 = true) (h232 : f 164196 = true) (h264 : f 135588 = true) : False :=
  have h94 := p031f (e69 f w) h33 h190
  have h173 := p032f (e69 f w) h33 h190
  have h130 := p132t (e342 f w) h94 h264
  have h67 := p230t (e159 f w) h173 h231
  have h54 := p120f (e343 f w) h97 h130
  have h165 := p012f (e344 f w) h67 h72
  Bool.noConfusion (h165.symm.trans (p032t (e345 f w) h54 h232))

lemma node732 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h139 : f 156180 = false) (h178 : f 148116 = true) (h243 : f 25188 = true) (h276 : f 21156 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h200 := p023t (e39 f w) h33 h178
  have h268 := p123f (e181 f w) h81 h139
  have h4 := p130f (e121 f w) h200 h276
  Bool.noConfusion (h4.symm.trans (p230t (e247 f w) h243 h268))

lemma node721 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h187 : f 68244 = true) (h203 : f 100644 = false) (h241 : f 37476 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h206 := p021f (e4 f w) h0 h241
  have h253 := p023f (e4 f w) h0 h241
  branch (f 68004)
    (fun h271 => branch (f 105024)
       (fun h8 => have h190 := p031f (e5 f w) h8 h271
        branch (f 42384)
          (fun h51 => node724 f w h0 h9 h51 h74 h91 h206 h271)
          (fun h51 => node725 f w h9 h41 h51 h91 h190 h206 h253 h271))
       (fun h8 => have h223 := p012t (e24 f w) h8 h206
        branch (f 42384)
          (fun h51 => node727 f w h51 h74 h187 h206 h223 h271)
          (fun h51 => node728 f w h0 h8 h41 h51 h91 h253)))
    (fun h271 => have h8 := p230t (e5 f w) h243 h271
     have h190 := p231t (e5 f w) h243 h271
     have h191 := p031t (e45 f w) h9 h271
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h233 := p013f (e7 f w) h51 h74
        have h114 := p031f (e68 f w) h51 h191
        have h24 := p230t (e15 f w) h166 h206
        have h97 := p231t (e15 f w) h166 h206
        have h212 := p021t (e9 f w) h9 h233
        have h261 := p023t (e9 f w) h9 h233
        have h99 := p031f (e48 f w) h24 h203
        have h231 := p012f (e10 f w) h0 h212
        have h264 := p013f (e10 f w) h0 h212
        have h232 := p032f (e62 f w) h8 h261
        have h47 := p130t (e21 f w) h99 h271
        have h71 := p231t (e8 f w) h187 h231
        have h145 := p132t (e51 f w) h114 h231
        have h85 := p031f (e32 f w) h47 h261
        have h178 := p012f (e6 f w) h51 h71
        have h46 := p230f (e18 f w) h145 h261
        have h139 := p132t (e11 f w) h85 h255
        have h72 := p021t (e17 f w) h46 h187
        branch (f 42576)
          (fun h33 => node731 f w h33 h72 h97 h190 h231 h232 h264)
          (fun h33 => node732 f w h33 h139 h178 h243 h276))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h138 := p032t (e12 f w) h51 h253
        have h264 := p013t (e30 f w) h51 h91
        have h99 := p021f (e19 f w) h41 h138
        have h212 := p031f (e10 f w) h0 h264
        have h47 := p130t (e21 f w) h99 h271
        have h261 := p013t (e9 f w) h9 h212
        Bool.noConfusion (h261.symm.trans (p013f (e32 f w) h47 h85))))

lemma node734 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h74 : f 169476 = false) (h187 : f 68244 = true) (h241 : f 37476 = true) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h40 := p230t (e44 f w) h187 h241
  have h191 := p021t (e45 f w) h9 h241
  have h92 := p031f (e46 f w) h40 h276
  have h145 := p032f (e46 f w) h40 h276
  branch (f 42384)
    (fun h51 => have h233 := p013f (e7 f w) h51 h74
     have h114 := p031f (e68 f w) h51 h191
     have h212 := p021t (e9 f w) h9 h233
     have h231 := p123t (e51 f w) h114 h145
     Bool.noConfusion (h231.symm.trans (p012f (e10 f w) h0 h212)))
    (fun h51 => have h139 := p032t (e11 f w) h51 h255
     have h262 := p013t (e23 f w) h51 h92
     have h277 := p023f (e14 f w) h40 h139
     have h229 := p032f (e22 f w) h0 h262
     Bool.noConfusion (h229.symm.trans (p032t (e20 f w) h9 h277)))

lemma node741 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = false) (h74 : f 169476 = false) (h187 : f 68244 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h241 : f 37476 = false) (h253 : f 148644 = true) (h271 : f 68004 = false) : False :=
  have h191 := p231f (e45 f w) h241 h271
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h233 := p013f (e7 f w) h51 h74
     have h231 := p123t (e8 f w) h71 h187
     have h212 := p021t (e9 f w) h9 h233
     Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231)))
    (fun h51 => have h138 := p032t (e12 f w) h51 h253
     have h154 := p032t (e68 f w) h51 h191
     have h277 := p023f (e19 f w) h41 h138
     have h129 := p021f (e31 f w) h41 h154
     have h229 := p032t (e20 f w) h9 h277
     have h47 := p130t (e61 f w) h129 h206
     have h262 := p023f (e22 f w) h0 h229
     have h131 := p032f (e21 f w) h47 h271
     Bool.noConfusion (h131.symm.trans (p032t (e23 f w) h51 h262)))

lemma node744 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = false) (h74 : f 169476 = false) (h187 : f 68244 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) (h255 : f 136356 = true) (h271 : f 68004 = true) (h276 : f 21156 = true) : False :=
  have h191 := p031t (e45 f w) h9 h271
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h233 := p013f (e7 f w) h51 h74
     have h231 := p123t (e8 f w) h71 h187
     have h212 := p021t (e9 f w) h9 h233
     Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231)))
    (fun h51 => have h85 := p031t (e11 f w) h51 h255
     have h139 := p032t (e11 f w) h51 h255
     have h138 := p032t (e12 f w) h51 h253
     have h99 := p021f (e19 f w) h41 h138
     have h277 := p023f (e19 f w) h41 h138
     have h47 := p130t (e21 f w) h99 h271
     have h197 := p031t (e20 f w) h9 h277
     have h229 := p032t (e20 f w) h9 h277
     have h261 := p013f (e32 f w) h47 h85
     have h215 := p021f (e22 f w) h0 h229
     have h212 := p031t (e9 f w) h9 h261
     have h233 := p032t (e9 f w) h9 h261
     have h232 := p132t (e62 f w) h215 h261
     have h231 := p012f (e10 f w) h0 h212
     have h166 := p132f (e7 f w) h74 h233
     have h71 := p231t (e8 f w) h187 h231
     have h24 := p230t (e15 f w) h166 h206
     have h97 := p231t (e15 f w) h166 h206
     have h178 := p132f (e6 f w) h71 h224
     have h112 := p031f (e16 f w) h24 h229
     have h40 := p120f (e14 f w) h97 h139
     have h155 := p012t (e13 f w) h51 h112
     have h145 := p032t (e46 f w) h40 h276
     have h129 := p231f (e27 f w) h155 h212
     have h114 := p021f (e51 f w) h24 h145
     branch (f 42576)
       (fun h33 => have h161 := p012f (e34 f w) h33 h85
        have h172 := p032f (e57 f w) h33 h191
        have h87 := p231t (e36 f w) h161 h215
        have h257 := p123t (e59 f w) h129 h172
        Bool.noConfusion (h257.symm.trans (p123f (e175 f w) h87 h139)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h200 := p023t (e39 f w) h33 h178
        have h184 := p132f (e193 f w) h81 h197
        have h274 := p123f (e346 f w) h200 h229
        have h78 := p231t (e184 f w) h184 h243
        have h165 := p132t (e223 f w) h114 h274
        Bool.noConfusion (h165.symm.trans (p132f (e345 f w) h78 h232))))

lemma node750 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h187 : f 68244 = true) (h224 : f 140388 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h233 := p013f (e7 f w) h51 h74
  have h231 := p123t (e8 f w) h71 h187
  have h212 := p021t (e9 f w) h9 h233
  Bool.noConfusion (h212.symm.trans (p021f (e10 f w) h0 h231))

lemma node751 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h40 : f 169104 = false) (h51 : f 42384 = true) (h187 : f 68244 = true) (h224 : f 140388 = false) (h255 : f 136356 = true) (h271 : f 68004 = false) : False :=
  have h139 := p032t (e11 f w) h51 h255
  have h97 := p021f (e14 f w) h40 h139
  have h277 := p023f (e14 f w) h40 h139
  have h229 := p032t (e20 f w) h9 h277
  have h215 := p021f (e22 f w) h0 h229
  have h262 := p023f (e22 f w) h0 h229
  have h178 := p132t (e50 f w) h97 h215
  have h131 := p032t (e23 f w) h51 h262
  have h71 := p231f (e6 f w) h178 h224
  have h47 := p230f (e21 f w) h131 h271
  Bool.noConfusion (h47.symm.trans (p120t (e8 f w) h71 h187))

lemma node754 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h51 : f 42384 = false) (h74 : f 169476 = false) (h91 : f 165444 = false) (h187 : f 68244 = true) (h190 : f 168996 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h223 : f 164964 = false) (h241 : f 37476 = false) (h255 : f 136356 = true) : False :=
  have h72 := p031f (e25 f w) h51 h223
  have h180 := p032f (e25 f w) h51 h223
  have h166 := p012f (e7 f w) h51 h74
  have h132 := p012f (e30 f w) h51 h91
  have h155 := p032f (e13 f w) h51 h190
  have h46 := p120t (e17 f w) h72 h187
  have h229 := p123t (e17 f w) h72 h187
  have h24 := p230t (e15 f w) h166 h206
  have h97 := p231t (e15 f w) h166 h206
  have h129 := p031f (e26 f w) h46 h203
  have h197 := p021f (e20 f w) h9 h229
  have h277 := p023f (e20 f w) h9 h229
  have h215 := p021f (e22 f w) h0 h229
  have h99 := p031f (e48 f w) h24 h203
  have h40 := p120t (e27 f w) h129 h155
  have h20 := p120t (e49 f w) h99 h180
  have h138 := p132t (e19 f w) h99 h277
  have h139 := p012f (e14 f w) h40 h97
  have h178 := p012f (e50 f w) h20 h97
  have h85 := p231t (e11 f w) h139 h255
  branch (f 42576)
    (fun h33 => have h161 := p012f (e34 f w) h33 h85
     have h173 := p032f (e69 f w) h33 h190
     have h87 := p231t (e36 f w) h161 h215
     have h254 := p123t (e83 f w) h129 h173
     Bool.noConfusion (h254.symm.trans (p123f (e347 f w) h87 h138)))
    (fun h33 => have h200 := p023t (e39 f w) h33 h178
     have h240 := p023t (e35 f w) h33 h132
     have h3 := p120f (e66 f w) h200 h241
     have h254 := p023f (e270 f w) h0 h240
     Bool.noConfusion (h254.symm.trans (p013t (e271 f w) h3 h197)))

lemma node757 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = false) (h51 : f 42384 = true) (h187 : f 68244 = true) (h191 : f 156708 = true) (h203 : f 100644 = false) (h223 : f 164964 = false) (h224 : f 140388 = true) (h241 : f 37476 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) (h271 : f 68004 = true) : False :=
  have h178 := p032t (e6 f w) h51 h224
  have h86 := p031t (e12 f w) h51 h253
  have h138 := p032t (e12 f w) h51 h253
  have h154 := p032t (e68 f w) h51 h191
  have h99 := p021f (e19 f w) h41 h138
  have h215 := p023f (e31 f w) h41 h154
  branch (f 39492)
    (fun h97 => have h20 := p120f (e50 f w) h97 h178
     have h180 := p012t (e49 f w) h20 h99
     have h145 := p032t (e91 f w) h20 h243
     have h72 := p231f (e25 f w) h180 h223
     have h46 := p120f (e18 f w) h86 h145
     Bool.noConfusion (h46.symm.trans (p120t (e17 f w) h72 h187)))
    (fun h97 => have h20 := p130t (e50 f w) h97 h215
     have h46 := p130t (e28 f w) h97 h271
     have h121 := p031f (e88 f w) h20 h241
     have h152 := p032f (e26 f w) h46 h203
     Bool.noConfusion (h152.symm.trans (p012t (e33 f w) h51 h121)))

lemma node761 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h20 : f 173136 = false) (h40 : f 169104 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h75 : f 157188 = false) (h91 : f 165444 = false) (h121 : f 149124 = false) (h145 : f 100884 = false) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = false) (h224 : f 140388 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h92 := p021f (e46 f w) h40 h145
  have h123 := p021f (e91 f w) h20 h145
  branch (f 42384)
    (fun h51 => have h166 := p012f (e7 f w) h51 h74
     have h233 := p013f (e7 f w) h51 h74
     have h168 := p012f (e47 f w) h51 h75
     have h264 := p013f (e30 f w) h51 h91
     have h196 := p013f (e33 f w) h51 h121
     branch (f 99876)
       (fun h212 => have h231 := p012f (e10 f w) h0 h212
        have h47 := p230t (e8 f w) h187 h231
        have h277 := p123t (e29 f w) h196 h231
        have h97 := p031f (e14 f w) h40 h277
        have h197 := p031f (e20 f w) h9 h277
        have h206 := p123t (e15 f w) h97 h166
        have h151 := p132t (e92 f w) h123 h197
        Bool.noConfusion (h151.symm.trans (p032f (e61 f w) h47 h206)))
       (fun h212 => have h231 := p132t (e10 f w) h212 h264
        have h261 := p123t (e9 f w) h212 h233
        have h24 := p230f (e51 f w) h145 h231
        have h86 := p231f (e18 f w) h145 h261
        have h206 := p023t (e15 f w) h24 h166
        have h99 := p021t (e48 f w) h24 h168
        have h253 := p013f (e4 f w) h0 h206
        have h138 := p012f (e19 f w) h41 h99
        Bool.noConfusion (h138.symm.trans (p132t (e12 f w) h86 h253))))
    (fun h51 => have h178 := p032t (e6 f w) h51 h224
     have h85 := p031t (e11 f w) h51 h255
     have h131 := p012t (e23 f w) h51 h92
     have h262 := p013t (e23 f w) h51 h92
     have h97 := p021f (e50 f w) h20 h178
     have h229 := p032f (e22 f w) h0 h262
     have h46 := p230t (e17 f w) h187 h229
     have h72 := p231t (e17 f w) h187 h229
     have h24 := p230t (e16 f w) h148 h229
     have h86 := p021f (e18 f w) h46 h145
     have h261 := p023f (e18 f w) h46 h145
     have h231 := p023f (e51 f w) h24 h145
     have h253 := p013t (e12 f w) h51 h86
     have h47 := p230t (e32 f w) h148 h261
     have h206 := p031f (e4 f w) h0 h253
     have h271 := p023f (e21 f w) h47 h131
     have h223 := p132t (e24 f w) h206 h276
     have h132 := p132t (e28 f w) h97 h271
     have h180 := p132f (e25 f w) h72 h223
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h109 := p021f (e35 f w) h33 h132
        have h29 := p120t (e52 f w) h81 h187
        have h170 := p132t (e173 f w) h109 h276
        Bool.noConfusion (h170.symm.trans (p012f (e174 f w) h29 h85)))
       (fun h33 => have h82 := p021t (e95 f w) h33 h180
        have h211 := p013t (e114 f w) h33 h86
        have h30 := p130f (e177 f w) h82 h203
        have h128 := p031f (e151 f w) h40 h211
        Bool.noConfusion (h128.symm.trans (p031t (e206 f w) h30 h231))))

lemma node771 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h20 : f 173136 = false) (h24 : f 172368 = false) (h51 : f 42384 = false) (h75 : f 157188 = false) (h131 : f 170004 = true) (h187 : f 68244 = true) (h197 : f 155940 = true) (h203 : f 100644 = false) (h212 : f 99876 = true) (h224 : f 140388 = true) (h231 : f 26724 = false) (h261 : f 22692 = false) (h262 : f 147876 = true) (h276 : f 21156 = true) (h277 : f 67236 = true) : False :=
  have h99 := p031f (e48 f w) h24 h203
  have h180 := p132t (e49 f w) h99 h212
  have h138 := p132t (e19 f w) h99 h277
  have h47 := p120t (e21 f w) h99 h131
  have h271 := p123t (e21 f w) h99 h131
  have h223 := p023f (e25 f w) h51 h180
  have h86 := p021f (e12 f w) h51 h138
  have h71 := p031f (e8 f w) h47 h231
  have h85 := p031f (e32 f w) h47 h261
  have h191 := p031f (e45 f w) h9 h271
  have h206 := p231t (e24 f w) h223 h276
  have h178 := p132t (e6 f w) h71 h224
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h207 := p123t (e52 f w) h81 h187
     have h69 := p130t (e85 f w) h81 h262
     have h96 := p031f (e210 f w) h24 h207
     have h172 := p012f (e336 f w) h69 h75
     Bool.noConfusion (h172.symm.trans (p132t (e57 f w) h96 h191)))
    (fun h33 => have h161 := p012t (e34 f w) h33 h85
     have h211 := p013t (e114 f w) h33 h86
     have h25 := p230f (e56 f w) h161 h206
     have h98 := p031f (e234 f w) h20 h211
     Bool.noConfusion (h98.symm.trans (p031t (e341 f w) h25 h197)))

lemma node774 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h20 : f 173136 = false) (h24 : f 172368 = true) (h40 : f 169104 = false) (h41 : f 156816 = false) (h51 : f 42384 = false) (h75 : f 157188 = false) (h91 : f 165444 = false) (h145 : f 100884 = true) (h148 : f 76308 = true) (h166 : f 149652 = true) (h168 : f 137364 = true) (h187 : f 68244 = true) (h212 : f 99876 = true) (h215 : f 75300 = true) (h229 : f 39012 = false) (h233 : f 139620 = true) (h255 : f 136356 = true) (h277 : f 67236 = true) : False :=
  have h97 := p021t (e15 f w) h24 h166
  have h206 := p023t (e15 f w) h24 h166
  have h99 := p021t (e48 f w) h24 h168
  have h112 := p021t (e16 f w) h24 h148
  have h114 := p021t (e51 f w) h24 h145
  have h178 := p012f (e50 f w) h20 h97
  have h139 := p012f (e14 f w) h40 h97
  have h253 := p013f (e4 f w) h0 h206
  have h223 := p012f (e24 f w) h8 h206
  have h180 := p012f (e49 f w) h20 h99
  have h138 := p012f (e19 f w) h41 h99
  have h155 := p012f (e13 f w) h51 h112
  have h191 := p013f (e68 f w) h51 h114
  have h85 := p231t (e11 f w) h139 h255
  have h72 := p231t (e25 f w) h180 h223
  have h86 := p231t (e12 f w) h138 h253
  have h129 := p231t (e27 f w) h155 h212
  have h46 := p130f (e17 f w) h72 h229
  branch (f 42576)
    (fun h33 => have h161 := p012f (e34 f w) h33 h85
     have h31 := p230t (e36 f w) h161 h215
     have h14 := p230t (e107 f w) h161 h277
     have h216 := p013f (e187 f w) h31 h86
     have h254 := p013f (e83 f w) h14 h129
     have h22 := p230t (e348 f w) h187 h216
     have h219 := p231t (e349 f w) h233 h254
     Bool.noConfusion (h219.symm.trans (p013f (e350 f w) h22 h91)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h172 := p032t (e57 f w) h33 h191
     have h188 := p132f (e110 f w) h81 h206
     have h228 := p123f (e336 f w) h75 h172
     Bool.noConfusion (h228.symm.trans (p023t (e326 f w) h46 h188)))

lemma node778 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h85 : f 166212 = false) (h86 : f 141636 = false) (h152 : f 141396 = true) (h166 : f 149652 = true) (h212 : f 99876 = false) (h241 : f 37476 = true) : False :=
  have h213 := p013f (e34 f w) h33 h85
  have h211 := p013f (e114 f w) h33 h86
  have h37 := p230t (e337 f w) h166 h213
  have h106 := p231t (e351 f w) h152 h211
  have h163 := p012f (e338 f w) h37 h86
  have h68 := p130f (e352 f w) h106 h212
  Bool.noConfusion (h68.symm.trans (p230t (e133 f w) h163 h241))

lemma node779 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h33 : f 42576 = true) (h151 : f 165972 = true) (h190 : f 168996 = true) (h203 : f 100644 = false) (h233 : f 139620 = true) : False :=
  have h94 := p031t (e69 f w) h33 h190
  have h100 := p031t (e70 f w) h33 h233
  have h214 := p013f (e327 f w) h20 h94
  have h68 := p130f (e122 f w) h100 h203
  Bool.noConfusion (h68.symm.trans (p230t (e353 f w) h151 h214))

lemma node782 (f : Nat → Bool) (w : Law f) (h47 : f 156048 = false) (h85 : f 166212 = false) (h131 : f 170004 = false) (h145 : f 100884 = true) (h151 : f 165972 = false) (h241 : f 37476 = true) (h277 : f 67236 = true) : False :=
  have h261 := p013f (e32 f w) h47 h85
  have h99 := p021f (e21 f w) h47 h131
  have h206 := p023f (e61 f w) h47 h151
  have h86 := p231t (e18 f w) h145 h261
  have h138 := p132t (e19 f w) h99 h277
  have h253 := p123t (e4 f w) h206 h241
  Bool.noConfusion (h253.symm.trans (p123f (e12 f w) h86 h138))

lemma node783 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h20 : f 173136 = false) (h47 : f 156048 = true) (h51 : f 42384 = true) (h74 : f 169476 = false) (h85 : f 166212 = false) (h97 : f 39492 = true) (h131 : f 170004 = false) (h145 : f 100884 = true) (h148 : f 76308 = true) (h178 : f 148116 = false) (h187 : f 68244 = true) (h229 : f 39012 = false) (h276 : f 21156 = true) : False :=
  have h231 := p023t (e8 f w) h47 h187
  have h261 := p023t (e32 f w) h47 h148
  have h212 := p021f (e10 f w) h0 h231
  have h264 := p023f (e10 f w) h0 h231
  have h233 := p032f (e9 f w) h9 h261
  have h132 := p032t (e30 f w) h51 h264
  branch (f 68004)
    (fun h271 => have h46 := p230f (e28 f w) h132 h271
     have h99 := p231f (e21 f w) h131 h271
     have h191 := p031f (e45 f w) h9 h271
     have h72 := p021t (e17 f w) h46 h187
     have h86 := p021t (e18 f w) h46 h145
     have h180 := p132t (e49 f w) h99 h212
     have h114 := p031t (e68 f w) h51 h191
     have h223 := p123f (e25 f w) h72 h180
     have h24 := p130f (e51 f w) h114 h231
     have h8 := p230t (e24 f w) h223 h276
     have h190 := p031f (e5 f w) h8 h271
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h109 := p021f (e35 f w) h33 h132
        have h29 := p120t (e52 f w) h81 h187
        have h170 := p132t (e173 f w) h109 h276
        Bool.noConfusion (h170.symm.trans (p012f (e174 f w) h29 h85)))
       (fun h33 => have h94 := p031t (e69 f w) h33 h190
        have h173 := p032t (e69 f w) h33 h190
        have h214 := p013f (e327 f w) h20 h94
        have h226 := p123f (e82 f w) h74 h173
        have h259 := p123t (e354 f w) h214 h233
        have h147 := p032t (e355 f w) h24 h226
        Bool.noConfusion (h147.symm.trans (p132f (e356 f w) h86 h259))))
    (fun h271 => have h46 := p130t (e28 f w) h97 h271
     have h99 := p031t (e21 f w) h47 h271
     have h72 := p031f (e17 f w) h46 h229
     have h180 := p012f (e49 f w) h20 h99
     Bool.noConfusion (h180.symm.trans (p012t (e25 f w) h51 h72)))

lemma node789 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h47 : f 156048 = false) (h85 : f 166212 = false) (h178 : f 148116 = false) (h215 : f 75300 = true) (h241 : f 37476 = true) : False :=
  have h200 := p023f (e39 f w) h33 h178
  have h161 := p012f (e34 f w) h33 h85
  have h259 := p123t (e66 f w) h200 h241
  have h87 := p231t (e36 f w) h161 h215
  Bool.noConfusion (h87.symm.trans (p031f (e325 f w) h47 h259))

lemma node790 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h24 : f 172368 = false) (h33 : f 42576 = true) (h132 : f 157716 = true) (h190 : f 168996 = true) (h206 : f 76068 = false) (h231 : f 26724 = true) : False :=
  have h94 := p031t (e69 f w) h33 h190
  have h240 := p023t (e35 f w) h33 h132
  have h182 := p012f (e327 f w) h20 h94
  have h205 := p013f (e71 f w) h24 h94
  have h122 := p031f (e357 f w) h20 h240
  have h52 := p230t (e189 f w) h182 h231
  have h150 := p132t (e358 f w) h122 h205
  Bool.noConfusion (h150.symm.trans (p032f (e359 f w) h52 h206))

lemma node768 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h20 : f 173136 = false) (h40 : f 169104 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h75 : f 157188 = false) (h91 : f 165444 = false) (h121 : f 149124 = false) (h145 : f 100884 = true) (h148 : f 76308 = true) (h187 : f 68244 = true) (h203 : f 100644 = false) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h92 := p231t (e46 f w) h145 h276
  have h123 := p231t (e91 f w) h145 h243
  branch (f 42384)
    (fun h51 => have h166 := p012f (e7 f w) h51 h74
     have h233 := p013f (e7 f w) h51 h74
     have h168 := p012f (e47 f w) h51 h75
     have h232 := p013f (e47 f w) h51 h75
     have h131 := p012f (e23 f w) h51 h92
     have h262 := p013f (e23 f w) h51 h92
     have h152 := p012f (e33 f w) h51 h121
     have h196 := p013f (e33 f w) h51 h121
     have h151 := p012f (e92 f w) h51 h123
     have h197 := p013f (e92 f w) h51 h123
     branch (f 39012)
       (fun h229 => have h277 := p023f (e20 f w) h9 h229
        have h215 := p021f (e22 f w) h0 h229
        have h8 := p130t (e29 f w) h196 h277
        have h231 := p132t (e29 f w) h196 h277
        have h261 := p123t (e62 f w) h215 h232
        have h212 := p021f (e10 f w) h0 h231
        branch (f 172368)
          (fun h24 => node771 f w h9 h20 h24 h51 h75 h131 h187 h197 h203 h212 h224 h231 h261 h262 h276 h277)
          (fun h24 => node774 f w h0 h8 h20 h24 h40 h41 h51 h75 h91 h145 h148 h166 h168 h187 h212 h215 h229 h233 h255 h277))
       (fun h229 => have h46 := p230t (e17 f w) h187 h229
        have h72 := p231t (e17 f w) h187 h229
        have h24 := p230t (e16 f w) h148 h229
        have h112 := p231t (e16 f w) h148 h229
        have h277 := p123t (e20 f w) h197 h229
        have h129 := p031f (e26 f w) h46 h203
        have h180 := p012f (e25 f w) h51 h72
        have h99 := p031f (e48 f w) h24 h203
        have h190 := p013f (e13 f w) h51 h112
        have h139 := p032f (e14 f w) h40 h277
        have h138 := p032f (e19 f w) h41 h277
        have h206 := p123t (e61 f w) h129 h151
        have h212 := p123t (e49 f w) h99 h180
        have h85 := p231t (e11 f w) h139 h255
        have h253 := p013f (e4 f w) h0 h206
        have h86 := p231t (e12 f w) h138 h253
        branch (f 42576)
          (fun h33 => node778 f w h33 h85 h86 h152 h166 h212 h241)
          (fun h33 => node779 f w h20 h33 h151 h190 h203 h233)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h178 := p032t (e6 f w) h51 h224
     have h85 := p031t (e11 f w) h51 h255
     have h139 := p032t (e11 f w) h51 h255
     have h97 := p021f (e50 f w) h20 h178
     have h215 := p023f (e50 f w) h20 h178
     have h277 := p023f (e14 f w) h40 h139
     branch (f 39012)
       (fun h229 => have h197 := p021f (e20 f w) h9 h229
        have h262 := p023f (e22 f w) h0 h229
        have h151 := p032t (e92 f w) h51 h197
        have h131 := p032t (e23 f w) h51 h262
        branch (f 156048)
          (fun h47 => node782 f w h47 h85 h131 h145 h151 h241 h277)
          (fun h47 => node783 f w h0 h9 h20 h47 h51 h74 h85 h97 h131 h145 h148 h178 h187 h229 h276))
       (fun h229 => have h46 := p230t (e17 f w) h187 h229
        have h24 := p230t (e16 f w) h148 h229
        have h197 := p231t (e20 f w) h229 h277
        have h262 := p123t (e22 f w) h215 h229
        have h129 := p031f (e26 f w) h46 h203
        have h99 := p031f (e48 f w) h24 h203
        have h151 := p132f (e92 f w) h123 h197
        have h131 := p132f (e23 f w) h92 h262
        have h47 := p120t (e61 f w) h129 h151
        have h206 := p123t (e61 f w) h129 h151
        have h271 := p123t (e21 f w) h99 h131
        have h231 := p013f (e8 f w) h47 h71
        have h132 := p032f (e28 f w) h46 h271
        have h8 := p230t (e29 f w) h231 h277
        have h190 := p031f (e5 f w) h8 h271
        branch (f 42576)
          (fun h33 => node789 f w h33 h47 h85 h178 h215 h241)
          (fun h33 => node790 f w h20 h24 h33 h132 h190 h206 h231)))

lemma node738 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h91 : f 165444 = false) (h187 : f 68244 = true) (h203 : f 100644 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h148 := p012f (e2 f w) h41 h91
  branch (f 140388)
    (fun h224 => have h9 := p120f (e3 f w) h203 h224
     branch (f 37476)
       (fun h241 => have h206 := p021f (e4 f w) h0 h241
        have h253 := p023f (e4 f w) h0 h241
        branch (f 68004)
          (fun h271 => node741 f w h0 h9 h41 h74 h187 h206 h224 h241 h253 h271)
          (fun h271 => node744 f w h0 h9 h41 h74 h187 h206 h224 h243 h253 h255 h271 h276))
       (fun h241 => have h40 := p230t (e44 f w) h187 h241
        have h271 := p023t (e45 f w) h9 h241
        branch (f 42384)
          (fun h51 => node750 f w h0 h9 h51 h74 h187 h224)
          (fun h51 => node751 f w h0 h9 h40 h51 h187 h224 h255 h271)))
    (fun h224 => have h9 := p230t (e3 f w) h224 h276
     branch (f 37476)
       (fun h241 => have h191 := p021f (e45 f w) h9 h241
        have h271 := p023f (e45 f w) h9 h241
        have h206 := p021f (e4 f w) h0 h241
        have h253 := p023f (e4 f w) h0 h241
        have h190 := p231t (e5 f w) h243 h271
        have h223 := p132t (e24 f w) h206 h276
        branch (f 42384)
          (fun h51 => node754 f w h0 h9 h51 h74 h91 h187 h190 h203 h206 h223 h241 h255)
          (fun h51 => node757 f w h41 h51 h187 h191 h203 h223 h224 h241 h243 h253 h271))
       (fun h241 => have h40 := p230t (e44 f w) h187 h241
        have h75 := p231t (e44 f w) h187 h241
        have h20 := p230t (e88 f w) h148 h241
        have h121 := p231t (e88 f w) h148 h241
        branch (f 100884)
          (fun h145 => node761 f w h0 h9 h20 h40 h41 h74 h75 h91 h121 h145 h148 h187 h203 h224 h255 h276)
          (fun h145 => node768 f w h0 h9 h20 h40 h41 h74 h75 h91 h121 h145 h148 h187 h203 h224 h241 h243 h255 h276)))

lemma node797 (f : Nat → Bool) (w : Law f) (h40 : f 169104 = false) (h123 : f 136836 = false) (h187 : f 68244 = true) (h203 : f 100644 = false) (h206 : f 76068 = true) (h223 : f 164964 = false) (h241 : f 37476 = false) (h255 : f 136356 = true) : False :=
  have h75 := p031f (e44 f w) h40 h241
  branch (f 42384)
    (fun h51 => have h72 := p031f (e25 f w) h51 h223
     have h151 := p012f (e92 f w) h51 h123
     have h46 := p120t (e17 f w) h72 h187
     have h129 := p231t (e61 f w) h151 h206
     Bool.noConfusion (h129.symm.trans (p031f (e26 f w) h46 h203)))
    (fun h51 => have h168 := p012t (e47 f w) h51 h75
     have h139 := p032t (e11 f w) h51 h255
     have h24 := p230f (e48 f w) h168 h203
     have h97 := p021f (e14 f w) h40 h139
     Bool.noConfusion (h97.symm.trans (p031t (e15 f w) h24 h206)))

lemma node800 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h40 : f 169104 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h190 : f 168996 = false) (h203 : f 100644 = false) (h223 : f 164964 = false) (h255 : f 136356 = true) : False :=
  branch (f 42384)
    (fun h51 => have h72 := p031f (e25 f w) h51 h223
     have h155 := p032f (e13 f w) h51 h190
     have h46 := p120t (e17 f w) h72 h187
     have h129 := p021t (e27 f w) h40 h155
     Bool.noConfusion (h129.symm.trans (p031f (e26 f w) h46 h203)))
    (fun h51 => have h85 := p031t (e11 f w) h51 h255
     have h264 := p013t (e30 f w) h51 h91
     have h47 := p120f (e32 f w) h85 h148
     have h231 := p032f (e10 f w) h0 h264
     Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187)))

lemma node807 (f : Nat → Bool) (w : Law f) (h24 : f 172368 = false) (h40 : f 169104 = false) (h51 : f 42384 = false) (h148 : f 76308 = false) (h187 : f 68244 = true) (h190 : f 168996 = true) (h203 : f 100644 = false) : False :=
  have h99 := p031f (e48 f w) h24 h203
  have h112 := p021f (e16 f w) h24 h148
  have h229 := p023f (e16 f w) h24 h148
  have h155 := p132t (e13 f w) h112 h190
  have h72 := p231t (e17 f w) h187 h229
  have h212 := p023f (e27 f w) h40 h155
  have h180 := p012f (e25 f w) h51 h72
  Bool.noConfusion (h180.symm.trans (p132t (e49 f w) h99 h212))

lemma node808 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h24 : f 172368 = true) (h91 : f 165444 = true) (h166 : f 149652 = true) (h168 : f 137364 = true) (h187 : f 68244 = true) (h271 : f 68004 = false) : False :=
  have h97 := p021t (e15 f w) h24 h166
  have h99 := p021t (e48 f w) h24 h168
  have h132 := p132f (e28 f w) h97 h271
  have h47 := p130f (e21 f w) h99 h271
  have h264 := p123t (e30 f w) h91 h132
  have h231 := p023t (e8 f w) h47 h187
  Bool.noConfusion (h231.symm.trans (p032f (e10 f w) h0 h264))

lemma node804 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h40 : f 169104 = false) (h74 : f 169476 = false) (h75 : f 157188 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = false) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h168 := p012f (e47 f w) h51 h75
        branch (f 172368)
          (fun h24 => node807 f w h24 h40 h51 h148 h187 h190 h203)
          (fun h24 => node808 f w h0 h24 h91 h166 h168 h187 h271))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h264 := p013t (e30 f w) h51 h91
        have h47 := p120f (e32 f w) h85 h148
        have h231 := p032f (e10 f w) h0 h264
        Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187))))
    (fun h8 => have h223 := p032t (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h72 := p031f (e25 f w) h51 h223
        have h232 := p013f (e47 f w) h51 h75
        have h229 := p123t (e17 f w) h72 h187
        have h215 := p021t (e62 f w) h8 h232
        Bool.noConfusion (h215.symm.trans (p021f (e22 f w) h0 h229)))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h264 := p013t (e30 f w) h51 h91
        have h47 := p120f (e32 f w) h85 h148
        have h231 := p032f (e10 f w) h0 h264
        Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187))))

lemma node816 (f : Nat → Bool) (w : Law f) (h24 : f 172368 = false) (h40 : f 169104 = false) (h41 : f 156816 = false) (h51 : f 42384 = false) (h148 : f 76308 = false) (h154 : f 164436 = true) (h187 : f 68244 = true) (h190 : f 168996 = false) (h203 : f 100644 = false) (h206 : f 76068 = false) (h223 : f 164964 = true) (h271 : f 68004 = true) : False :=
  have h97 := p031f (e15 f w) h24 h206
  have h99 := p031f (e48 f w) h24 h203
  have h229 := p023f (e16 f w) h24 h148
  have h46 := p130t (e28 f w) h97 h271
  have h132 := p132t (e28 f w) h97 h271
  have h47 := p130t (e21 f w) h99 h271
  have h72 := p231t (e17 f w) h187 h229
  have h129 := p031f (e26 f w) h46 h203
  have h85 := p021f (e32 f w) h47 h148
  have h261 := p023f (e32 f w) h47 h148
  have h180 := p012f (e25 f w) h51 h72
  have h215 := p123t (e31 f w) h129 h154
  have h20 := p120t (e49 f w) h99 h180
  have h178 := p032f (e50 f w) h20 h215
  branch (f 42576)
    (fun h33 => have h173 := p032f (e69 f w) h33 h190
     have h109 := p021f (e35 f w) h33 h132
     have h77 := p231t (e100 f w) h173 h223
     have h182 := p132t (e360 f w) h109 h261
     Bool.noConfusion (h182.symm.trans (p012f (e102 f w) h40 h77)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h213 := p013t (e34 f w) h33 h85
     have h30 := p130f (e110 f w) h81 h206
     have h127 := p031f (e264 f w) h41 h213
     Bool.noConfusion (h127.symm.trans (p031t (e266 f w) h30 h229)))

lemma node819 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h24 : f 172368 = true) (h40 : f 169104 = false) (h112 : f 149892 = true) (h148 : f 76308 = false) (h166 : f 149652 = true) (h232 : f 164196 = true) (h255 : f 136356 = true) : False :=
  have h97 := p021t (e15 f w) h24 h166
  have h229 := p013t (e16 f w) h24 h112
  have h139 := p012f (e14 f w) h40 h97
  have h215 := p021f (e22 f w) h0 h229
  have h85 := p231t (e11 f w) h139 h255
  have h261 := p123t (e62 f w) h215 h232
  Bool.noConfusion (h261.symm.trans (p123f (e32 f w) h85 h148))

lemma node813 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h40 : f 169104 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h75 : f 157188 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = true) (h203 : f 100644 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h271 : f 68004 = true) (h276 : f 21156 = true) : False :=
  have h8 := p230t (e5 f w) h243 h271
  have h190 := p231t (e5 f w) h243 h271
  have h191 := p231t (e45 f w) h241 h271
  branch (f 76068)
    (fun h206 => have h223 := p012f (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h232 := p013f (e47 f w) h51 h75
        have h112 := p031f (e13 f w) h51 h190
        have h154 := p032f (e68 f w) h51 h191
        branch (f 172368)
          (fun h24 => node816 f w h24 h40 h41 h51 h148 h154 h187 h190 h203 h206 h223 h271)
          (fun h24 => node819 f w h0 h24 h40 h112 h148 h166 h232 h255))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h264 := p013t (e30 f w) h51 h91
        have h47 := p120f (e32 f w) h85 h148
        have h231 := p032f (e10 f w) h0 h264
        Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187))))
    (fun h206 => have h223 := p132t (e24 f w) h206 h276
     branch (f 42384)
       (fun h51 => have h72 := p031f (e25 f w) h51 h223
        have h166 := p012f (e7 f w) h51 h74
        have h229 := p123t (e17 f w) h72 h187
        have h24 := p230t (e15 f w) h166 h206
        Bool.noConfusion (h24.symm.trans (p230f (e16 f w) h148 h229)))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h264 := p013t (e30 f w) h51 h91
        have h47 := p120f (e32 f w) h85 h148
        have h231 := p032f (e10 f w) h0 h264
        Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187))))

lemma node791 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = false) (h91 : f 165444 = true) (h187 : f 68244 = true) (h203 : f 100644 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h148 := p132t (e2 f w) h91 h276
  branch (f 140388)
    (fun h224 => have h9 := p120f (e3 f w) h203 h224
     branch (f 42384)
       (fun h51 => have h71 := p031f (e6 f w) h51 h224
        have h233 := p013f (e7 f w) h51 h74
        have h47 := p120t (e8 f w) h71 h187
        have h261 := p023t (e9 f w) h9 h233
        Bool.noConfusion (h261.symm.trans (p023f (e32 f w) h47 h148)))
       (fun h51 => have h85 := p031t (e11 f w) h51 h255
        have h264 := p013t (e30 f w) h51 h91
        have h47 := p120f (e32 f w) h85 h148
        have h231 := p032f (e10 f w) h0 h264
        Bool.noConfusion (h231.symm.trans (p023t (e8 f w) h47 h187))))
    (fun h224 => have h9 := p230t (e3 f w) h224 h276
     branch (f 37476)
       (fun h241 => have h20 := p230f (e88 f w) h148 h241
        have h271 := p023f (e45 f w) h9 h241
        have h206 := p021f (e4 f w) h0 h241
        have h123 := p031t (e91 f w) h20 h243
        have h190 := p231t (e5 f w) h243 h271
        have h223 := p132t (e24 f w) h206 h276
        branch (f 169104)
          (fun h40 => node797 f w h40 h123 h187 h203 h206 h223 h241 h255)
          (fun h40 => node800 f w h0 h40 h91 h148 h187 h190 h203 h223 h255))
       (fun h241 => have h40 := p230t (e44 f w) h187 h241
        have h75 := p231t (e44 f w) h187 h241
        branch (f 68004)
          (fun h271 => node804 f w h0 h40 h74 h75 h91 h148 h187 h203 h255 h271 h276)
          (fun h271 => node813 f w h0 h40 h41 h74 h75 h91 h148 h187 h203 h241 h243 h255 h271 h276)))

lemma node829 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h75 : f 157188 = true) (h203 : f 100644 = false) (h206 : f 76068 = true) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h233 := p013f (e7 f w) h51 h74
  have h24 := p230t (e15 f w) h166 h206
  have h261 := p023t (e9 f w) h9 h233
  have h168 := p032f (e48 f w) h24 h203
  have h232 := p032f (e62 f w) h8 h261
  Bool.noConfusion (h232.symm.trans (p123t (e47 f w) h75 h168))

lemma node830 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h51 : f 42384 = true) (h75 : f 157188 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h232 := p013t (e47 f w) h51 h75
  have h47 := p120f (e8 f w) h71 h187
  have h261 := p023f (e62 f w) h8 h232
  Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))

lemma node832 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = true) (h41 : f 156816 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h223 : f 164964 = false) (h241 : f 37476 = false) (h255 : f 136356 = true) : False :=
  have h180 := p032f (e25 f w) h51 h223
  have h166 := p012f (e7 f w) h51 h74
  have h233 := p013f (e7 f w) h51 h74
  have h112 := p031f (e13 f w) h51 h190
  have h24 := p230t (e15 f w) h166 h206
  have h97 := p231t (e15 f w) h166 h206
  have h212 := p021t (e9 f w) h9 h233
  have h229 := p123t (e16 f w) h112 h148
  have h99 := p031f (e48 f w) h24 h203
  have h168 := p032f (e48 f w) h24 h203
  have h215 := p021f (e22 f w) h0 h229
  have h20 := p120t (e49 f w) h99 h180
  have h138 := p012t (e19 f w) h41 h99
  have h277 := p013t (e19 f w) h41 h99
  have h178 := p012f (e50 f w) h20 h97
  have h86 := p021f (e12 f w) h51 h138
  have h139 := p132f (e14 f w) h97 h277
  have h197 := p231f (e20 f w) h229 h277
  have h85 := p231t (e11 f w) h139 h255
  branch (f 42576)
    (fun h33 => have h161 := p012f (e34 f w) h33 h85
     have h213 := p013f (e34 f w) h33 h85
     have h87 := p231t (e36 f w) h161 h215
     have h259 := p013t (e140 f w) h8 h213
     have h254 := p123f (e347 f w) h87 h138
     have h3 := p230f (e66 f w) h241 h259
     Bool.noConfusion (h3.symm.trans (p130t (e271 f w) h197 h254)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h160 := p012t (e114 f w) h33 h86
     have h29 := p120f (e52 f w) h81 h187
     have h87 := p231f (e115 f w) h160 h212
     Bool.noConfusion (h87.symm.trans (p021t (e81 f w) h29 h168)))

lemma node835 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = true) (h75 : f 157188 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = true) (h253 : f 148644 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h168 := p012t (e47 f w) h51 h75
  have h86 := p031t (e12 f w) h51 h253
  have h47 := p120f (e8 f w) h71 h187
  have h231 := p123f (e8 f w) h71 h187
  have h24 := p230f (e48 f w) h168 h203
  have h261 := p023t (e32 f w) h47 h148
  have h145 := p032t (e51 f w) h24 h231
  Bool.noConfusion (h145.symm.trans (p132f (e18 f w) h86 h261))

lemma node838 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h121 : f 149124 = false) : False :=
  have h233 := p013f (e7 f w) h51 h74
  have h196 := p013f (e33 f w) h51 h121
  have h212 := p021t (e9 f w) h9 h233
  have h231 := p012t (e29 f w) h8 h196
  Bool.noConfusion (h231.symm.trans (p012f (e10 f w) h0 h212))

lemma node839 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h51 : f 42384 = true) (h91 : f 165444 = false) (h187 : f 68244 = false) (h223 : f 164964 = true) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h178 := p032t (e6 f w) h51 h224
  have h72 := p031t (e25 f w) h51 h223
  have h180 := p032t (e25 f w) h51 h223
  have h231 := p123f (e8 f w) h71 h187
  have h97 := p021f (e50 f w) h20 h178
  have h46 := p120f (e17 f w) h72 h187
  have h212 := p023f (e49 f w) h20 h180
  have h132 := p012t (e28 f w) h46 h97
  have h264 := p123t (e10 f w) h212 h231
  Bool.noConfusion (h264.symm.trans (p123f (e30 f w) h91 h132))

lemma node841 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h253 : f 148644 = false) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h138 := p032f (e12 f w) h51 h253
  have h24 := p230t (e15 f w) h166 h206
  have h99 := p021t (e19 f w) h41 h138
  Bool.noConfusion (h99.symm.trans (p031f (e48 f w) h24 h203))

lemma node842 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h20 : f 173136 = false) (h41 : f 156816 = true) (h51 : f 42384 = true) (h74 : f 169476 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h178 := p032t (e6 f w) h51 h224
  have h47 := p120f (e8 f w) h71 h187
  have h231 := p123f (e8 f w) h71 h187
  have h97 := p021f (e50 f w) h20 h178
  have h215 := p023f (e50 f w) h20 h178
  have h24 := p130t (e15 f w) h97 h206
  have h166 := p132t (e15 f w) h97 h206
  have h154 := p032t (e31 f w) h41 h215
  have h99 := p031f (e48 f w) h24 h203
  have h233 := p123f (e7 f w) h74 h166
  have h114 := p231f (e68 f w) h154 h191
  have h131 := p012t (e21 f w) h47 h99
  have h212 := p021t (e9 f w) h9 h233
  have h145 := p132t (e51 f w) h114 h231
  have h180 := p032f (e49 f w) h20 h212
  have h123 := p021f (e91 f w) h20 h145
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h238 := p023f (e89 f w) h33 h131
     have h30 := p130t (e110 f w) h81 h206
     have h189 := p032t (e176 f w) h41 h238
     Bool.noConfusion (h189.symm.trans (p032f (e177 f w) h30 h203)))
    (fun h33 => have h82 := p021t (e95 f w) h33 h180
     have h221 := p013t (e116 f w) h33 h123
     have h28 := p120f (e73 f w) h82 h187
     have h175 := p132f (e293 f w) h74 h221
     Bool.noConfusion (h175.symm.trans (p012t (e80 f w) h28 h99)))

lemma node826 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = false) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h148 := p132f (e2 f w) h91 h276
  branch (f 37476)
    (fun h241 => have h75 := p231f (e44 f w) h187 h241
     have h206 := p021f (e4 f w) h0 h241
     have h253 := p023f (e4 f w) h0 h241
     branch (f 105024)
       (fun h8 => branch (f 42384)
          (fun h51 => node829 f w h8 h9 h51 h74 h75 h203 h206)
          (fun h51 => node830 f w h8 h51 h75 h148 h187 h224))
       (fun h8 => have h190 := p021t (e5 f w) h8 h243
        have h223 := p012t (e24 f w) h8 h206
        branch (f 42384)
          (fun h51 => node832 f w h0 h8 h9 h41 h51 h74 h148 h187 h190 h203 h206 h223 h241 h255)
          (fun h51 => node835 f w h51 h75 h148 h187 h203 h224 h253)))
    (fun h241 => have h20 := p230t (e88 f w) h148 h241
     have h121 := p231t (e88 f w) h148 h241
     have h191 := p021t (e45 f w) h9 h241
     branch (f 76068)
       (fun h206 => have h8 := p130f (e24 f w) h206 h276
        have h223 := p132f (e24 f w) h206 h276
        branch (f 42384)
          (fun h51 => node838 f w h0 h8 h9 h51 h74 h121)
          (fun h51 => node839 f w h20 h51 h91 h187 h223 h224))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        branch (f 42384)
          (fun h51 => node841 f w h41 h51 h74 h203 h206 h253)
          (fun h51 => node842 f w h9 h20 h41 h51 h74 h187 h191 h203 h206 h224)))

lemma node851 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = false) : False :=
  have h233 := p013f (e7 f w) h51 h74
  have h114 := p031f (e68 f w) h51 h191
  have h154 := p032f (e68 f w) h51 h191
  have h212 := p021t (e9 f w) h9 h233
  have h261 := p023t (e9 f w) h9 h233
  have h129 := p021t (e31 f w) h41 h154
  have h215 := p023t (e31 f w) h41 h154
  have h231 := p012f (e10 f w) h0 h212
  have h47 := p230f (e32 f w) h148 h261
  have h85 := p231f (e32 f w) h148 h261
  have h46 := p130f (e26 f w) h129 h203
  have h229 := p012f (e22 f w) h0 h215
  have h24 := p130t (e51 f w) h114 h231
  have h145 := p132t (e51 f w) h114 h231
  have h71 := p031t (e8 f w) h47 h231
  have h72 := p031t (e17 f w) h46 h229
  have h99 := p031f (e48 f w) h24 h203
  have h168 := p032f (e48 f w) h24 h203
  have h178 := p012f (e6 f w) h51 h71
  have h131 := p012t (e21 f w) h47 h99
  branch (f 42576)
    (fun h33 => have h94 := p031f (e69 f w) h33 h190
     have h173 := p032f (e69 f w) h33 h190
     have h110 := p021f (e89 f w) h33 h131
     have h238 := p023f (e89 f w) h33 h131
     have h279 := p013t (e99 f w) h41 h94
     have h67 := p230t (e159 f w) h173 h231
     have h43 := p230f (e361 f w) h145 h279
     have h156 := p032f (e166 f w) h67 h206
     have h186 := p032t (e230 f w) h43 h238
     have h53 := p120t (e362 f w) h110 h156
     Bool.noConfusion (h53.symm.trans (p120f (e363 f w) h72 h186)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h161 := p012t (e34 f w) h33 h85
     have h29 := p120f (e52 f w) h81 h187
     have h87 := p231f (e36 f w) h161 h215
     Bool.noConfusion (h87.symm.trans (p021t (e81 f w) h29 h168)))

lemma node854 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h264 := p013t (e30 f w) h51 h91
  have h261 := p123f (e32 f w) h85 h148
  have h212 := p031f (e10 f w) h0 h264
  Bool.noConfusion (h212.symm.trans (p031t (e9 f w) h9 h261))

lemma node856 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h253 : f 148644 = false) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h138 := p032f (e12 f w) h51 h253
  have h24 := p230t (e15 f w) h166 h206
  have h99 := p021t (e19 f w) h41 h138
  Bool.noConfusion (h99.symm.trans (p031f (e48 f w) h24 h203))

lemma node857 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h264 := p013t (e30 f w) h51 h91
  have h261 := p123f (e32 f w) h85 h148
  have h212 := p031f (e10 f w) h0 h264
  Bool.noConfusion (h212.symm.trans (p031t (e9 f w) h9 h261))

lemma node845 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = false) : False :=
  have h148 := p012t (e2 f w) h41 h91
  branch (f 37476)
    (fun h241 => have h20 := p230f (e88 f w) h148 h241
     have h121 := p231f (e88 f w) h148 h241
     have h206 := p021f (e4 f w) h0 h241
     have h123 := p031t (e91 f w) h20 h243
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h197 := p013f (e92 f w) h51 h123
        have h24 := p230t (e15 f w) h166 h206
        have h229 := p012t (e20 f w) h9 h197
        Bool.noConfusion (h229.symm.trans (p023f (e16 f w) h24 h148)))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h152 := p012t (e33 f w) h51 h121
        have h47 := p120f (e8 f w) h71 h187
        have h129 := p231f (e26 f w) h152 h203
        Bool.noConfusion (h129.symm.trans (p031t (e61 f w) h47 h206))))
    (fun h241 => have h191 := p021t (e45 f w) h9 h241
     branch (f 76068)
       (fun h206 => have h8 := p130f (e24 f w) h206 h276
        have h190 := p021t (e5 f w) h8 h243
        branch (f 42384)
          (fun h51 => node851 f w h0 h9 h41 h51 h74 h148 h187 h190 h191 h203 h206)
          (fun h51 => node854 f w h0 h9 h51 h91 h148 h255))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        branch (f 42384)
          (fun h51 => node856 f w h41 h51 h74 h203 h206 h253)
          (fun h51 => node857 f w h0 h9 h51 h91 h148 h255)))

lemma node865 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = true) (h41 : f 156816 = true) (h74 : f 169476 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h206 : f 76068 = false) (h255 : f 136356 = true) (h271 : f 68004 = false) : False :=
  have h190 := p031f (e5 f w) h8 h271
  have h223 := p012f (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h233 := p013f (e7 f w) h51 h74
     have h154 := p032f (e68 f w) h51 h191
     have h261 := p023t (e9 f w) h9 h233
     have h215 := p023t (e31 f w) h41 h154
     Bool.noConfusion (h215.symm.trans (p031f (e62 f w) h8 h261)))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h85 := p031t (e11 f w) h51 h255
     have h139 := p032t (e11 f w) h51 h255
     have h112 := p031t (e13 f w) h51 h190
     have h229 := p123f (e17 f w) h72 h187
     have h261 := p123f (e32 f w) h85 h148
     have h24 := p120f (e16 f w) h112 h148
     have h277 := p023t (e20 f w) h9 h229
     have h233 := p032t (e9 f w) h9 h261
     have h97 := p231f (e14 f w) h139 h277
     have h166 := p132f (e7 f w) h74 h233
     Bool.noConfusion (h166.symm.trans (p012t (e15 f w) h24 h97)))

lemma node868 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = true) (h41 : f 156816 = true) (h74 : f 169476 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h224 : f 140388 = false) (h241 : f 37476 = true) (h255 : f 136356 = true) : False :=
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h233 := p013f (e7 f w) h51 h74
     have h212 := p021t (e9 f w) h9 h233
     have h261 := p023t (e9 f w) h9 h233
     have h231 := p012f (e10 f w) h0 h212
     have h47 := p230f (e32 f w) h148 h261
     Bool.noConfusion (h47.symm.trans (p130t (e8 f w) h71 h231)))
    (fun h51 => have h85 := p031t (e11 f w) h51 h255
     have h139 := p032t (e11 f w) h51 h255
     have h47 := p120f (e32 f w) h85 h148
     have h261 := p123f (e32 f w) h85 h148
     have h212 := p031t (e9 f w) h9 h261
     have h215 := p031t (e62 f w) h8 h261
     have h231 := p012f (e10 f w) h0 h212
     have h229 := p012f (e22 f w) h0 h215
     have h71 := p031t (e8 f w) h47 h231
     have h277 := p023t (e29 f w) h8 h231
     have h178 := p132f (e6 f w) h71 h224
     have h40 := p230f (e14 f w) h139 h277
     have h97 := p231f (e14 f w) h139 h277
     have h75 := p031t (e44 f w) h40 h241
     have h20 := p120t (e50 f w) h97 h178
     have h121 := p021f (e88 f w) h20 h148
     branch (f 42576)
       (fun h33 => have h213 := p013f (e34 f w) h33 h85
        have h172 := p032f (e57 f w) h33 h191
        have h156 := p032t (e264 f w) h41 h213
        have h68 := p230t (e157 f w) h172 h229
        Bool.noConfusion (h68.symm.trans (p230f (e122 f w) h156 h203)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h220 := p013t (e40 f w) h33 h121
        have h29 := p120f (e52 f w) h81 h187
        have h175 := p132f (e250 f w) h75 h220
        Bool.noConfusion (h175.symm.trans (p012t (e297 f w) h29 h97))))

lemma node874 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h253 : f 148644 = false) : False :=
  have h166 := p012f (e7 f w) h51 h74
  have h138 := p032f (e12 f w) h51 h253
  have h24 := p230t (e15 f w) h166 h206
  have h99 := p021t (e19 f w) h41 h138
  Bool.noConfusion (h99.symm.trans (p031f (e48 f w) h24 h203))

lemma node875 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h51 : f 42384 = true) (h148 : f 76308 = false) (h190 : f 168996 = true) (h206 : f 76068 = true) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h155 := p032t (e13 f w) h51 h190
  have h47 := p120f (e32 f w) h85 h148
  have h261 := p123f (e32 f w) h85 h148
  have h129 := p031t (e61 f w) h47 h206
  have h212 := p031t (e9 f w) h9 h261
  Bool.noConfusion (h212.symm.trans (p123f (e27 f w) h129 h155))

lemma node859 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h9 := p120f (e3 f w) h203 h224
  branch (f 37476)
    (fun h241 => have h75 := p231f (e44 f w) h187 h241
     have h20 := p230f (e88 f w) h148 h241
     have h121 := p231f (e88 f w) h148 h241
     have h206 := p021f (e4 f w) h0 h241
     have h123 := p031t (e91 f w) h20 h243
     have h8 := p130t (e24 f w) h206 h276
     branch (f 42384)
       (fun h51 => have h178 := p032f (e6 f w) h51 h224
        have h197 := p013f (e92 f w) h51 h123
        have h215 := p023t (e50 f w) h20 h178
        have h229 := p012t (e20 f w) h9 h197
        Bool.noConfusion (h229.symm.trans (p012f (e22 f w) h0 h215)))
       (fun h51 => have h168 := p012t (e47 f w) h51 h75
        have h196 := p013t (e33 f w) h51 h121
        have h99 := p231f (e48 f w) h168 h203
        have h277 := p013f (e29 f w) h8 h196
        Bool.noConfusion (h277.symm.trans (p013t (e19 f w) h41 h99))))
    (fun h241 => have h191 := p021t (e45 f w) h9 h241
     have h271 := p023t (e45 f w) h9 h241
     branch (f 76068)
       (fun h206 => branch (f 105024)
          (fun h8 => node865 f w h8 h9 h41 h74 h148 h187 h191 h206 h255 h271)
          (fun h8 => node868 f w h0 h8 h9 h41 h74 h148 h187 h191 h203 h224 h241 h255))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        have h8 := p130t (e24 f w) h206 h276
        have h190 := p031f (e5 f w) h8 h271
        branch (f 42384)
          (fun h51 => node874 f w h41 h51 h74 h203 h206 h253)
          (fun h51 => node875 f w h9 h51 h148 h190 h206 h255)))

lemma node891 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h41 : f 156816 = true) (h85 : f 166212 = false) (h86 : f 141636 = false) (h166 : f 149652 = true) (h203 : f 100644 = false) (h241 : f 37476 = true) : False :=
  have h213 := p013f (e34 f w) h33 h85
  have h37 := p230t (e337 f w) h166 h213
  have h156 := p032t (e264 f w) h41 h213
  have h163 := p012f (e338 f w) h37 h86
  have h68 := p230f (e122 f w) h156 h203
  Bool.noConfusion (h68.symm.trans (p230t (e133 f w) h163 h241))

lemma node892 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h155 : f 139860 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) (h206 : f 76068 = false) (h232 : f 164196 = true) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h101 := p031t (e369 f w) h33 h232
  have h207 := p123f (e52 f w) h81 h187
  have h67 := p130f (e166 f w) h101 h206
  Bool.noConfusion (h67.symm.trans (p230t (e65 f w) h155 h207))

lemma node885 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h51 : f 42384 = false) (h74 : f 169476 = false) (h97 : f 39492 = false) (h148 : f 76308 = false) (h166 : f 149652 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h206 : f 76068 = false) (h223 : f 164964 = true) (h224 : f 140388 = true) (h233 : f 139620 = true) (h241 : f 37476 = true) (h264 : f 135588 = true) (h271 : f 68004 = false) : False :=
  have h24 := p130f (e15 f w) h97 h206
  have h46 := p130f (e28 f w) h97 h271
  branch (f 39012)
    (fun h229 => have h72 := p231f (e17 f w) h187 h229
     have h197 := p021f (e20 f w) h9 h229
     have h277 := p023f (e20 f w) h9 h229
     have h215 := p021f (e22 f w) h0 h229
     have h180 := p132t (e25 f w) h72 h223
     have h99 := p031t (e19 f w) h41 h277
     have h129 := p031t (e31 f w) h41 h215
     have h20 := p120f (e49 f w) h99 h180
     have h212 := p123f (e49 f w) h99 h180
     have h152 := p132f (e26 f w) h129 h203
     have h178 := p032t (e50 f w) h20 h215
     have h261 := p123t (e9 f w) h212 h233
     have h85 := p231f (e32 f w) h148 h261
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h200 := p023f (e39 f w) h33 h178
        have h184 := p132t (e193 f w) h81 h197
        have h259 := p123t (e66 f w) h200 h241
        have h210 := p123f (e364 f w) h97 h184
        have h111 := p231f (e365 f w) h180 h259
        Bool.noConfusion (h111.symm.trans (p231t (e366 f w) h152 h210)))
       (fun h33 => have h161 := p012t (e34 f w) h33 h85
        have h55 := p120f (e202 f w) h74 h161
        have h124 := p231f (e367 f w) h161 h271
        have h184 := p012t (e182 f w) h55 h72
        have h210 := p013t (e368 f w) h41 h124
        Bool.noConfusion (h210.symm.trans (p123f (e364 f w) h97 h184))))
    (fun h229 => have h72 := p031t (e17 f w) h46 h229
     have h112 := p031t (e16 f w) h24 h229
     have h180 := p012f (e25 f w) h51 h72
     have h155 := p012f (e13 f w) h51 h112
     branch (f 99876)
       (fun h212 => have h231 := p012f (e10 f w) h0 h212
        have h261 := p013f (e9 f w) h9 h212
        have h114 := p031t (e51 f w) h24 h231
        have h86 := p031t (e18 f w) h46 h261
        have h154 := p012f (e68 f w) h51 h114
        have h129 := p021t (e31 f w) h41 h154
        have h215 := p023t (e31 f w) h41 h154
        have h47 := p130f (e61 f w) h129 h206
        have h178 := p132f (e50 f w) h97 h215
        have h232 := p012f (e62 f w) h8 h215
        have h85 := p031t (e32 f w) h47 h261
        branch (f 42576)
          (fun h33 => node891 f w h33 h41 h85 h86 h166 h203 h241)
          (fun h33 => node892 f w h33 h155 h178 h187 h206 h232))
       (fun h212 => have h20 := p230t (e49 f w) h180 h212
        have h231 := p132t (e10 f w) h212 h264
        have h178 := p012f (e50 f w) h20 h97
        have h71 := p231f (e8 f w) h187 h231
        Bool.noConfusion (h71.symm.trans (p231t (e6 f w) h178 h224))))

lemma node894 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h51 : f 42384 = false) (h97 : f 39492 = true) (h132 : f 157716 = true) (h148 : f 76308 = false) (h166 : f 149652 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h203 : f 100644 = false) (h223 : f 164964 = true) (h243 : f 25188 = true) (h264 : f 135588 = true) : False :=
  have h24 := p120t (e15 f w) h97 h166
  have h46 := p120t (e28 f w) h97 h132
  have h99 := p031f (e48 f w) h24 h203
  have h112 := p021f (e16 f w) h24 h148
  have h72 := p021f (e17 f w) h46 h187
  have h129 := p031f (e26 f w) h46 h203
  have h152 := p032f (e26 f w) h46 h203
  have h277 := p013t (e19 f w) h41 h99
  have h155 := p132t (e13 f w) h112 h190
  have h180 := p132t (e25 f w) h72 h223
  have h215 := p013t (e31 f w) h41 h129
  have h196 := p031f (e29 f w) h8 h277
  have h231 := p032f (e29 f w) h8 h277
  have h197 := p031f (e20 f w) h9 h277
  have h121 := p231t (e33 f w) h152 h196
  have h212 := p231t (e10 f w) h231 h264
  have h20 := p120f (e88 f w) h121 h148
  have h40 := p230f (e27 f w) h155 h212
  have h178 := p012t (e50 f w) h20 h97
  have h139 := p012t (e14 f w) h40 h97
  have h85 := p021f (e11 f w) h51 h139
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h199 := p023f (e95 f w) h33 h180
     have h39 := p130t (e193 f w) h81 h197
     have h260 := p123t (e168 f w) h199 h243
     have h80 := p021f (e370 f w) h39 h180
     have h144 := p032f (e72 f w) h46 h260
     Bool.noConfusion (h144.symm.trans (p132t (e272 f w) h80 h264)))
    (fun h33 => have h161 := p012t (e34 f w) h33 h85
     have h240 := p023t (e35 f w) h33 h132
     have h31 := p230f (e36 f w) h161 h215
     have h192 := p021f (e37 f w) h9 h240
     Bool.noConfusion (h192.symm.trans (p013t (e38 f w) h31 h99)))

lemma node898 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = true) (h46 : f 168336 = true) (h47 : f 156048 = true) (h74 : f 169476 = false) (h138 : f 168468 = false) (h139 : f 156180 = false) (h178 : f 148116 = false) (h190 : f 168996 = true) (h191 : f 156708 = true) (h206 : f 76068 = false) (h241 : f 37476 = true) (h261 : f 22692 = true) (h276 : f 21156 = true) (h277 : f 67236 = false) : False :=
  have h40 := p230f (e14 f w) h139 h277
  have h99 := p231f (e19 f w) h138 h277
  have h75 := p031t (e44 f w) h40 h241
  have h92 := p031t (e46 f w) h40 h276
  have h131 := p012t (e21 f w) h47 h99
  have h262 := p123f (e23 f w) h92 h131
  branch (f 42576)
    (fun h33 => have h200 := p023f (e39 f w) h33 h178
     have h238 := p023f (e89 f w) h33 h131
     have h239 := p132t (e117 f w) h200 h261
     have h189 := p032t (e176 f w) h41 h238
     Bool.noConfusion (h189.symm.trans (p132f (e203 f w) h75 h239)))
    (fun h33 => have h173 := p032t (e69 f w) h33 h190
     have h172 := p032t (e57 f w) h33 h191
     have h69 := p120f (e82 f w) h74 h173
     have h228 := p123f (e336 f w) h75 h172
     have h81 := p031t (e85 f w) h69 h262
     have h188 := p032t (e326 f w) h46 h228
     Bool.noConfusion (h188.symm.trans (p132f (e110 f w) h81 h206)))

lemma node901 (f : Nat → Bool) (w : Law f) (h24 : f 172368 = true) (h41 : f 156816 = true) (h72 : f 157956 = false) (h74 : f 169476 = false) (h85 : f 166212 = false) (h91 : f 165444 = false) (h178 : f 148116 = false) (h180 : f 135828 = false) (h190 : f 168996 = true) (h229 : f 39012 = true) (h231 : f 26724 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h261 : f 22692 = true) (h277 : f 67236 = true) : False :=
  have h99 := p031t (e19 f w) h41 h277
  have h196 := p231t (e29 f w) h231 h277
  have h20 := p120f (e49 f w) h99 h180
  have h212 := p123f (e49 f w) h99 h180
  have h121 := p031t (e88 f w) h20 h241
  have h264 := p123t (e10 f w) h212 h231
  have h233 := p132t (e9 f w) h212 h261
  have h132 := p132f (e30 f w) h91 h264
  have h166 := p132f (e7 f w) h74 h233
  branch (f 42576)
    (fun h33 => have h200 := p023f (e39 f w) h33 h178
     have h136 := p012f (e40 f w) h33 h121
     have h27 := p230t (e53 f w) h166 h200
     have h30 := p230t (e266 f w) h136 h229
     have h204 := p013f (e55 f w) h27 h91
     have h171 := p012f (e207 f w) h30 h85
     Bool.noConfusion (h171.symm.trans (p032t (e371 f w) h24 h204)))
    (fun h33 => have h94 := p031t (e69 f w) h33 h190
     have h173 := p032t (e69 f w) h33 h190
     have h164 := p132f (e329 f w) h94 h196
     have h31 := p120f (e38 f w) h99 h173
     have h67 := p230t (e282 f w) h164 h243
     have h242 := p023t (e372 f w) h31 h132
     Bool.noConfusion (h242.symm.trans (p013f (e344 f w) h67 h72)))

lemma node906 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h41 : f 156816 = true) (h51 : f 42384 = false) (h155 : f 139860 = true) (h187 : f 68244 = false) (h229 : f 39012 = false) (h271 : f 68004 = false) : False :=
  have h46 := p230f (e17 f w) h187 h229
  have h277 := p023f (e20 f w) h9 h229
  have h262 := p023f (e22 f w) h0 h229
  have h99 := p031t (e19 f w) h41 h277
  have h138 := p032t (e19 f w) h41 h277
  have h231 := p032t (e29 f w) h8 h277
  have h131 := p132f (e21 f w) h99 h271
  have h86 := p021f (e12 f w) h51 h138
  have h212 := p021f (e10 f w) h0 h231
  have h92 := p231t (e23 f w) h131 h262
  have h145 := p012t (e18 f w) h46 h86
  have h40 := p230t (e27 f w) h155 h212
  Bool.noConfusion (h40.symm.trans (p120f (e46 f w) h92 h145))

lemma node907 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h51 : f 42384 = false) (h72 : f 157956 = true) (h112 : f 149892 = true) (h155 : f 139860 = true) (h180 : f 135828 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h203 : f 100644 = false) (h206 : f 76068 = false) (h229 : f 39012 = true) (h255 : f 136356 = true) : False :=
  have h46 := p130t (e17 f w) h72 h229
  have h24 := p130t (e16 f w) h112 h229
  have h129 := p031f (e26 f w) h46 h203
  have h99 := p031f (e48 f w) h24 h203
  have h168 := p032f (e48 f w) h24 h203
  have h40 := p120t (e27 f w) h129 h155
  have h212 := p123t (e27 f w) h129 h155
  have h215 := p013t (e31 f w) h41 h129
  have h20 := p120t (e49 f w) h99 h180
  have h138 := p012t (e19 f w) h41 h99
  have h277 := p013t (e19 f w) h41 h99
  have h231 := p012f (e10 f w) h0 h212
  have h178 := p032f (e50 f w) h20 h215
  have h86 := p021f (e12 f w) h51 h138
  have h139 := p032f (e14 f w) h40 h277
  have h85 := p231t (e11 f w) h139 h255
  branch (f 42576)
    (fun h33 => have h213 := p013f (e34 f w) h33 h85
     have h173 := p032f (e69 f w) h33 h190
     have h156 := p032t (e264 f w) h41 h213
     have h67 := p230t (e159 f w) h173 h231
     Bool.noConfusion (h67.symm.trans (p230f (e166 f w) h156 h206)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h160 := p012t (e114 f w) h33 h86
     have h29 := p120f (e52 f w) h81 h187
     have h87 := p231f (e115 f w) h160 h212
     Bool.noConfusion (h87.symm.trans (p021t (e81 f w) h29 h168)))

lemma node882 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = false) (h206 : f 76068 = false) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h253 := p013f (e4 f w) h0 h206
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     have h223 := p012f (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h166 := p012f (e7 f w) h51 h74
        have h233 := p013f (e7 f w) h51 h74
        have h132 := p012f (e30 f w) h51 h91
        have h264 := p013f (e30 f w) h51 h91
        branch (f 39492)
          (fun h97 => node885 f w h0 h8 h9 h41 h51 h74 h97 h148 h166 h187 h203 h206 h223 h224 h233 h241 h264 h271)
          (fun h97 => node894 f w h8 h9 h41 h51 h97 h132 h148 h166 h187 h190 h203 h223 h243 h264))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h178 := p032t (e6 f w) h51 h224
        have h72 := p031t (e25 f w) h51 h223
        have h180 := p032t (e25 f w) h51 h223
        have h85 := p031t (e11 f w) h51 h255
        have h139 := p032t (e11 f w) h51 h255
        have h138 := p032t (e12 f w) h51 h253
        have h112 := p031t (e13 f w) h51 h190
        have h47 := p120f (e8 f w) h71 h187
        have h231 := p123f (e8 f w) h71 h187
        have h46 := p120f (e17 f w) h72 h187
        have h229 := p123f (e17 f w) h72 h187
        have h261 := p123f (e32 f w) h85 h148
        have h24 := p120f (e16 f w) h112 h148
        branch (f 67236)
          (fun h277 => node898 f w h41 h46 h47 h74 h138 h139 h178 h190 h191 h206 h241 h261 h276 h277)
          (fun h277 => node901 f w h24 h41 h72 h74 h85 h91 h178 h180 h190 h229 h231 h241 h243 h261 h277)))
    (fun h8 => have h190 := p021t (e5 f w) h8 h243
     have h223 := p032t (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h72 := p031f (e25 f w) h51 h223
        have h180 := p032f (e25 f w) h51 h223
        have h112 := p031f (e13 f w) h51 h190
        have h155 := p032f (e13 f w) h51 h190
        branch (f 39012)
          (fun h229 => node906 f w h0 h8 h9 h41 h51 h155 h187 h229 h271)
          (fun h229 => node907 f w h0 h41 h51 h72 h112 h155 h180 h187 h190 h203 h206 h229 h255))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h85 := p031t (e11 f w) h51 h255
        have h139 := p032t (e11 f w) h51 h255
        have h138 := p032t (e12 f w) h51 h253
        have h114 := p031t (e68 f w) h51 h191
        have h231 := p123f (e8 f w) h71 h187
        have h261 := p123f (e32 f w) h85 h148
        have h277 := p023t (e29 f w) h8 h231
        have h232 := p032t (e62 f w) h8 h261
        have h40 := p230f (e14 f w) h139 h277
        have h99 := p231f (e19 f w) h138 h277
        have h75 := p031t (e44 f w) h40 h241
        have h145 := p032t (e46 f w) h40 h276
        have h168 := p132f (e47 f w) h75 h232
        have h24 := p120f (e51 f w) h114 h145
        Bool.noConfusion (h24.symm.trans (p120t (e48 f w) h99 h168))))

lemma node911 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = true) (h74 : f 169476 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h253 := p123t (e4 f w) h206 h241
  have h8 := p130t (e24 f w) h206 h276
  have h190 := p031f (e5 f w) h8 h271
  branch (f 42384)
    (fun h51 => have h166 := p012f (e7 f w) h51 h74
     have h138 := p032f (e12 f w) h51 h253
     have h24 := p230t (e15 f w) h166 h206
     have h99 := p021t (e19 f w) h41 h138
     Bool.noConfusion (h99.symm.trans (p031f (e48 f w) h24 h203)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h85 := p031t (e11 f w) h51 h255
     have h112 := p031t (e13 f w) h51 h190
     have h155 := p032t (e13 f w) h51 h190
     have h47 := p120f (e8 f w) h71 h187
     have h261 := p123f (e32 f w) h85 h148
     have h24 := p120f (e16 f w) h112 h148
     have h129 := p031t (e61 f w) h47 h206
     have h166 := p032t (e15 f w) h24 h206
     have h212 := p123f (e27 f w) h129 h155
     have h233 := p123f (e7 f w) h74 h166
     Bool.noConfusion (h233.symm.trans (p132t (e9 f w) h212 h261)))

lemma node915 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h41 : f 156816 = true) (h91 : f 165444 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = false) (h224 : f 140388 = true) (h271 : f 68004 = true) : False :=
  have h223 := p012f (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h132 := p012f (e30 f w) h51 h91
     have h154 := p032f (e68 f w) h51 h191
     have h46 := p230t (e28 f w) h132 h271
     have h129 := p021t (e31 f w) h41 h154
     Bool.noConfusion (h129.symm.trans (p031f (e26 f w) h46 h203)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h72 := p031t (e25 f w) h51 h223
     have h180 := p032t (e25 f w) h51 h223
     have h47 := p120f (e8 f w) h71 h187
     have h231 := p123f (e8 f w) h71 h187
     have h46 := p120f (e17 f w) h72 h187
     have h99 := p031t (e21 f w) h47 h271
     have h132 := p032t (e28 f w) h46 h271
     have h212 := p123f (e49 f w) h99 h180
     have h264 := p123f (e30 f w) h91 h132
     Bool.noConfusion (h264.symm.trans (p123t (e10 f w) h212 h231)))

lemma node918 (f : Nat → Bool) (w : Law f) (h41 : f 156816 = true) (h74 : f 169476 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h271 : f 68004 = true) : False :=
  have h253 := p123t (e4 f w) h206 h241
  branch (f 42384)
    (fun h51 => have h166 := p012f (e7 f w) h51 h74
     have h138 := p032f (e12 f w) h51 h253
     have h24 := p230t (e15 f w) h166 h206
     have h99 := p021t (e19 f w) h41 h138
     Bool.noConfusion (h99.symm.trans (p031f (e48 f w) h24 h203)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h178 := p032t (e6 f w) h51 h224
     have h47 := p120f (e8 f w) h71 h187
     have h231 := p123f (e8 f w) h71 h187
     have h99 := p031t (e21 f w) h47 h271
     have h24 := p130f (e48 f w) h99 h203
     have h97 := p031t (e15 f w) h24 h206
     have h114 := p031t (e51 f w) h24 h231
     have h215 := p123f (e50 f w) h97 h178
     have h154 := p132f (e68 f w) h114 h191
     Bool.noConfusion (h154.symm.trans (p032t (e31 f w) h41 h215)))

lemma node876 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = true) (h74 : f 169476 = false) (h91 : f 165444 = false) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h9 := p230t (e3 f w) h224 h276
  branch (f 37476)
    (fun h241 => have h75 := p231f (e44 f w) h187 h241
     have h20 := p230f (e88 f w) h148 h241
     have h271 := p023f (e45 f w) h9 h241
     have h206 := p021f (e4 f w) h0 h241
     have h223 := p132t (e24 f w) h206 h276
     branch (f 42384)
       (fun h51 => have h180 := p032f (e25 f w) h51 h223
        have h166 := p012f (e7 f w) h51 h74
        have h99 := p021t (e49 f w) h20 h180
        have h24 := p230t (e15 f w) h166 h206
        Bool.noConfusion (h24.symm.trans (p130f (e48 f w) h99 h203)))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h168 := p012t (e47 f w) h51 h75
        have h47 := p120f (e8 f w) h71 h187
        have h99 := p231f (e48 f w) h168 h203
        Bool.noConfusion (h99.symm.trans (p031t (e21 f w) h47 h271))))
    (fun h241 => branch (f 68004)
       (fun h271 => have h191 := p031f (e45 f w) h9 h271
        branch (f 76068)
          (fun h206 => node882 f w h0 h9 h41 h74 h91 h148 h187 h191 h203 h206 h224 h241 h243 h255 h271 h276)
          (fun h206 => node911 f w h41 h74 h148 h187 h203 h206 h224 h241 h255 h271 h276))
       (fun h271 => have h8 := p230t (e5 f w) h243 h271
        have h191 := p231t (e45 f w) h241 h271
        branch (f 76068)
          (fun h206 => node915 f w h8 h41 h91 h187 h191 h203 h206 h224 h271)
          (fun h206 => node918 f w h41 h74 h187 h191 h203 h206 h224 h241 h271)))

lemma node718 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h74 : f 169476 = false) (h203 : f 100644 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) : False :=
  branch (f 156816)
    (fun h41 => have h187 := p012f (e1 f w) h41 h74
     branch (f 21156)
       (fun h276 => have h91 := p031f (e2 f w) h41 h276
        have h9 := p130f (e3 f w) h203 h276
        branch (f 37476)
          (fun h241 => node721 f w h0 h9 h41 h74 h91 h187 h203 h241 h243 h255 h276)
          (fun h241 => node734 f w h0 h9 h74 h187 h241 h255 h276))
       (fun h276 => branch (f 165444)
          (fun h91 => node738 f w h0 h41 h74 h91 h187 h203 h243 h255 h276)
          (fun h91 => node791 f w h0 h41 h74 h91 h187 h203 h243 h255 h276)))
    (fun h41 => have h187 := p032t (e1 f w) h41 h243
     branch (f 21156)
       (fun h276 => have h9 := p130f (e3 f w) h203 h276
        have h224 := p132f (e3 f w) h203 h276
        branch (f 165444)
          (fun h91 => node826 f w h0 h9 h41 h74 h91 h187 h203 h224 h243 h255 h276)
          (fun h91 => node845 f w h0 h9 h41 h74 h91 h187 h203 h224 h243 h255 h276))
       (fun h276 => have h91 := p031t (e2 f w) h41 h276
        have h148 := p032t (e2 f w) h41 h276
        branch (f 140388)
          (fun h224 => node859 f w h0 h41 h74 h148 h187 h203 h224 h243 h255 h276)
          (fun h224 => node876 f w h0 h41 h74 h91 h148 h187 h203 h224 h243 h255 h276)))

lemma node930 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h154 : f 164436 = true) (h178 : f 148116 = false) (h232 : f 164196 = false) (h262 : f 147876 = true) : False :=
  have h81 := p021f (e39 f w) h33 h178
  have h200 := p023f (e39 f w) h33 h178
  have h142 := p132t (e85 f w) h81 h262
  have h103 := p231t (e41 f w) h154 h200
  Bool.noConfusion (h103.symm.trans (p231f (e237 f w) h142 h232))

lemma node931 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h154 : f 164436 = true) (h180 : f 135828 = true) (h187 : f 68244 = false) (h191 : f 156708 = true) (h229 : f 39012 = false) : False :=
  have h82 := p021t (e95 f w) h33 h180
  have h172 := p032t (e57 f w) h33 h191
  have h205 := p123f (e73 f w) h82 h187
  have h68 := p230f (e157 f w) h172 h229
  Bool.noConfusion (h68.symm.trans (p230t (e374 f w) h154 h205))

lemma node924 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h40 : f 169104 = true) (h41 : f 156816 = false) (h74 : f 169476 = true) (h75 : f 157188 = true) (h91 : f 165444 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = false) (h243 : f 25188 = true) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h191 := p231f (e45 f w) h241 h271
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     branch (f 37284)
       (fun h265 => have h101 := p231f (e233 f w) h187 h265
        have h244 := p032f (e241 f w) h8 h265
        have h156 := p132t (e166 f w) h101 h206
        have h267 := p023t (e219 f w) h9 h244
        have h68 := p230f (e122 f w) h156 h203
        have h227 := p032f (e58 f w) h0 h267
        Bool.noConfusion (h227.symm.trans (p013t (e120 f w) h68 h74)))
       (fun h265 => have h133 := p132t (e373 f w) h91 h265
        have h4 := p130t (e123 f w) h191 h265
        have h32 := p230f (e167 f w) h133 h241
        have h227 := p032f (e121 f w) h4 h276
        have h95 := p031t (e130 f w) h32 h190
        have h68 := p130t (e120 f w) h74 h227
        have h45 := p130f (e243 f w) h95 h276
        have h156 := p032f (e122 f w) h68 h203
        have h181 := p012t (e163 f w) h45 h75
        have h101 := p231t (e166 f w) h156 h206
        Bool.noConfusion (h101.symm.trans (p231f (e215 f w) h181 h271))))
    (fun h8 => have h190 := p021t (e5 f w) h8 h243
     have h223 := p012t (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h180 := p032f (e25 f w) h51 h223
        have h112 := p031f (e13 f w) h51 h190
        have h155 := p032f (e13 f w) h51 h190
        have h24 := p120t (e16 f w) h112 h148
        have h229 := p123t (e16 f w) h112 h148
        have h129 := p021t (e27 f w) h40 h155
        have h212 := p023t (e27 f w) h40 h155
        have h168 := p032f (e48 f w) h24 h203
        have h215 := p021f (e22 f w) h0 h229
        have h262 := p023f (e22 f w) h0 h229
        have h154 := p012f (e31 f w) h41 h129
        have h264 := p013f (e10 f w) h0 h212
        have h232 := p123t (e47 f w) h75 h168
        have h132 := p132t (e30 f w) h91 h264
        have h97 := p231f (e28 f w) h132 h271
        have h178 := p132t (e50 f w) h97 h215
        branch (f 42576)
          (fun h33 => node930 f w h33 h154 h178 h232 h262)
          (fun h33 => node931 f w h33 h154 h180 h187 h191 h229))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h154 := p032t (e68 f w) h51 h191
        have h47 := p120f (e8 f w) h71 h187
        have h129 := p021f (e31 f w) h41 h154
        Bool.noConfusion (h129.symm.trans (p031t (e61 f w) h47 h206))))

lemma node933 (f : Nat → Bool) (w : Law f) (h40 : f 169104 = true) (h75 : f 157188 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = true) (h243 : f 25188 = true) (h271 : f 68004 = true) (h276 : f 21156 = false) : False :=
  have h8 := p230t (e5 f w) h243 h271
  have h190 := p231t (e5 f w) h243 h271
  have h223 := p032f (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h112 := p031f (e13 f w) h51 h190
     have h155 := p032f (e13 f w) h51 h190
     have h24 := p120t (e16 f w) h112 h148
     have h229 := p123t (e16 f w) h112 h148
     have h129 := p021t (e27 f w) h40 h155
     have h212 := p023t (e27 f w) h40 h155
     have h99 := p031f (e48 f w) h24 h203
     have h168 := p032f (e48 f w) h24 h203
     have h46 := p230f (e17 f w) h187 h229
     have h72 := p231f (e17 f w) h187 h229
     have h47 := p130t (e21 f w) h99 h271
     have h232 := p123t (e47 f w) h75 h168
     have h97 := p031t (e28 f w) h46 h271
     have h132 := p032t (e28 f w) h46 h271
     have h180 := p132t (e25 f w) h72 h223
     have h151 := p012f (e61 f w) h47 h129
     have h261 := p023f (e62 f w) h8 h232
     have h20 := p230f (e49 f w) h180 h212
     have h85 := p231t (e32 f w) h148 h261
     have h86 := p031t (e18 f w) h46 h261
     have h121 := p021t (e88 f w) h20 h148
     have h139 := p012f (e11 f w) h51 h85
     have h277 := p023t (e14 f w) h40 h139
     branch (f 168036)
       (fun h220 => have h136 := p132f (e40 f w) h121 h220
        have h207 := p231f (e196 f w) h220 h277
        have h95 := p231t (e197 f w) h136 h261
        have h48 := p230t (e198 f w) h151 h207
        Bool.noConfusion (h48.symm.trans (p120f (e199 f w) h95 h132)))
       (fun h220 => have h55 := p130t (e182 f w) h72 h220
        have h142 := p132t (e178 f w) h112 h220
        have h141 := p012f (e200 f w) h55 h86
        have h43 := p120f (e375 f w) h97 h142
        Bool.noConfusion (h43.symm.trans (p120t (e376 f w) h99 h141))))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h232 := p013t (e47 f w) h51 h75
     have h47 := p120f (e8 f w) h71 h187
     have h261 := p023f (e62 f w) h8 h232
     Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148)))

lemma node939 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h206 : f 76068 = false) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h276 : f 21156 = false) : False :=
  have h253 := p013f (e4 f w) h0 h206
  have h8 := p130f (e24 f w) h206 h276
  have h190 := p021t (e5 f w) h8 h243
  branch (f 42384)
    (fun h51 => have h112 := p031f (e13 f w) h51 h190
     have h196 := p013f (e33 f w) h51 h121
     have h24 := p120t (e16 f w) h112 h148
     have h229 := p123t (e16 f w) h112 h148
     have h231 := p012t (e29 f w) h8 h196
     have h277 := p013t (e29 f w) h8 h196
     have h97 := p031f (e15 f w) h24 h206
     have h46 := p230f (e17 f w) h187 h229
     have h215 := p021f (e22 f w) h0 h229
     have h132 := p012t (e28 f w) h46 h97
     have h232 := p012t (e62 f w) h8 h215
     have h75 := p031f (e47 f w) h51 h232
     branch (f 168036)
       (fun h220 => have h136 := p132f (e40 f w) h121 h220
        have h5 := p230f (e196 f w) h220 h277
        have h88 := p231t (e256 f w) h136 h253
        have h268 := p023t (e98 f w) h5 h241
        Bool.noConfusion (h268.symm.trans (p123f (e205 f w) h88 h132)))
       (fun h220 => have h175 := p132t (e250 f w) h75 h220
        have h142 := p132t (e178 f w) h112 h220
        have h78 := p231f (e252 f w) h175 h231
        have h45 := p230f (e243 f w) h142 h276
        Bool.noConfusion (h45.symm.trans (p130t (e184 f w) h78 h243))))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h138 := p032t (e12 f w) h51 h253
     have h231 := p123f (e8 f w) h71 h187
     have h277 := p023f (e19 f w) h41 h138
     Bool.noConfusion (h277.symm.trans (p023t (e29 f w) h8 h231)))

lemma node947 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h9 : f 92736 = true) (h20 : f 173136 = false) (h41 : f 156816 = false) (h51 : f 42384 = false) (h74 : f 169476 = true) (h86 : f 141636 = true) (h91 : f 165444 = true) (h114 : f 137604 = true) (h138 : f 168468 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h223 : f 164964 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h271 : f 68004 = false) (h276 : f 21156 = false) (h277 : f 67236 = false) : False :=
  have h99 := p031f (e19 f w) h41 h277
  have h231 := p032f (e29 f w) h8 h277
  have h24 := p130t (e51 f w) h114 h231
  have h145 := p132t (e51 f w) h114 h231
  have h168 := p032f (e48 f w) h24 h203
  have h40 := p230f (e46 f w) h145 h276
  have h75 := p031t (e44 f w) h40 h241
  have h232 := p013f (e47 f w) h51 h75
  branch (f 39492)
    (fun h97 => have h178 := p012f (e50 f w) h20 h97
     have h215 := p013f (e50 f w) h20 h97
     have h166 := p012f (e15 f w) h24 h97
     have h71 := p231t (e6 f w) h178 h224
     have h261 := p123t (e62 f w) h215 h232
     have h233 := p123t (e7 f w) h74 h166
     have h47 := p120f (e8 f w) h71 h187
     have h212 := p231f (e9 f w) h233 h261
     have h131 := p012t (e21 f w) h47 h99
     have h180 := p132t (e49 f w) h99 h212
     branch (f 42576)
       (fun h33 => have h82 := p021f (e95 f w) h33 h180
        have h199 := p023f (e95 f w) h33 h180
        have h268 := p123t (e96 f w) h82 h138
        have h89 := p231t (e260 f w) h168 h199
        Bool.noConfusion (h89.symm.trans (p231f (e289 f w) h131 h268)))
       (fun h33 => have h200 := p023t (e39 f w) h33 h178
        have h160 := p012t (e114 f w) h33 h86
        have h227 := p132f (e121 f w) h200 h276
        have h26 := p230f (e305 f w) h160 h203
        Bool.noConfusion (h26.symm.trans (p230t (e306 f w) h138 h227))))
    (fun h97 => have h166 := p132t (e15 f w) h97 h206
     have h139 := p012t (e14 f w) h40 h97
     have h233 := p023f (e7 f w) h51 h166
     have h85 := p021f (e11 f w) h51 h139
     have h212 := p021t (e9 f w) h9 h233
     have h261 := p023t (e9 f w) h9 h233
     have h47 := p120t (e32 f w) h85 h148
     have h180 := p032f (e49 f w) h20 h212
     have h264 := p013f (e10 f w) h0 h212
     have h215 := p031f (e62 f w) h8 h261
     have h131 := p032f (e21 f w) h47 h271
     have h72 := p231t (e25 f w) h180 h223
     have h132 := p132t (e30 f w) h91 h264
     have h178 := p132t (e50 f w) h97 h215
     have h229 := p123f (e17 f w) h72 h187
     branch (f 42576)
       (fun h33 => have h81 := p021f (e39 f w) h33 h178
        have h172 := p032f (e57 f w) h33 h191
        have h30 := p130t (e110 f w) h81 h206
        have h68 := p230t (e157 f w) h172 h229
        have h113 := p021f (e377 f w) h30 h132
        have h156 := p032f (e122 f w) h68 h203
        Bool.noConfusion (h156.symm.trans (p132t (e214 f w) h113 h190)))
       (fun h33 => have h82 := p021t (e95 f w) h33 h180
        have h110 := p021t (e89 f w) h33 h131
        have h28 := p120f (e73 f w) h82 h187
        have h167 := p132f (e232 f w) h110 h276
        Bool.noConfusion (h167.symm.trans (p012t (e75 f w) h28 h86))))

lemma node954 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h20 : f 173136 = false) (h138 : f 168468 = true) (h187 : f 68244 = false) (h223 : f 164964 = true) (h277 : f 67236 = true) : False :=
  have h99 := p231t (e19 f w) h138 h277
  have h229 := p032t (e20 f w) h9 h277
  have h180 := p012f (e49 f w) h20 h99
  have h72 := p231f (e17 f w) h187 h229
  Bool.noConfusion (h72.symm.trans (p231t (e25 f w) h180 h223))

lemma node959 (f : Nat → Bool) (w : Law f) (h75 : f 157188 = false) (h154 : f 164436 = true) (h178 : f 148116 = false) (h220 : f 168036 = false) (h231 : f 26724 = true) (h271 : f 68004 = false) : False :=
  have h175 := p132f (e250 f w) h75 h220
  have h216 := p231f (e179 f w) h220 h271
  have h78 := p231t (e252 f w) h175 h231
  have h42 := p230t (e284 f w) h154 h216
  Bool.noConfusion (h42.symm.trans (p120f (e186 f w) h78 h178))

lemma node960 (f : Nat → Bool) (w : Law f) (h72 : f 157956 = true) (h132 : f 157716 = false) (h138 : f 168468 = true) (h196 : f 168228 = false) (h220 : f 168036 = true) : False :=
  have h55 := p130t (e182 f w) h72 h220
  have h184 := p132t (e182 f w) h72 h220
  have h268 := p023f (e205 f w) h55 h132
  have h82 := p231f (e201 f w) h184 h196
  Bool.noConfusion (h82.symm.trans (p231t (e96 f w) h138 h268))

lemma node944 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h20 : f 173136 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = false) : False :=
  have h253 := p123t (e4 f w) h206 h241
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     have h223 := p032f (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h86 := p031f (e12 f w) h51 h253
        have h138 := p032f (e12 f w) h51 h253
        have h114 := p031f (e68 f w) h51 h191
        branch (f 67236)
          (fun h277 => node947 f w h0 h8 h9 h20 h41 h51 h74 h86 h91 h114 h138 h148 h187 h190 h191 h203 h206 h223 h224 h241 h271 h276 h277)
          (fun h277 => node954 f w h9 h20 h138 h187 h223 h277))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h178 := p032t (e6 f w) h51 h224
        have h47 := p120f (e8 f w) h71 h187
        have h97 := p021f (e50 f w) h20 h178
        have h261 := p023t (e32 f w) h47 h148
        have h24 := p130t (e15 f w) h97 h206
        have h232 := p032f (e62 f w) h8 h261
        have h168 := p032f (e48 f w) h24 h203
        Bool.noConfusion (h168.symm.trans (p032t (e47 f w) h51 h232))))
    (fun h8 => have h190 := p021t (e5 f w) h8 h243
     have h223 := p012t (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h180 := p032f (e25 f w) h51 h223
        have h112 := p031f (e13 f w) h51 h190
        have h196 := p013f (e33 f w) h51 h121
        have h24 := p120t (e16 f w) h112 h148
        have h231 := p012t (e29 f w) h8 h196
        have h99 := p031f (e48 f w) h24 h203
        have h212 := p021f (e10 f w) h0 h231
        Bool.noConfusion (h212.symm.trans (p123t (e49 f w) h99 h180)))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h178 := p032t (e6 f w) h51 h224
        have h139 := p032t (e11 f w) h51 h255
        have h132 := p012t (e30 f w) h51 h91
        have h264 := p013t (e30 f w) h51 h91
        have h47 := p120f (e8 f w) h71 h187
        have h231 := p123f (e8 f w) h71 h187
        have h212 := p031f (e10 f w) h0 h264
        have h129 := p031t (e61 f w) h47 h206
        have h196 := p021t (e29 f w) h8 h231
        have h277 := p023t (e29 f w) h8 h231
        have h154 := p012f (e31 f w) h41 h129
        have h40 := p230f (e14 f w) h139 h277
        have h99 := p031f (e19 f w) h41 h277
        have h138 := p032f (e19 f w) h41 h277
        have h75 := p031t (e44 f w) h40 h241
        have h180 := p132t (e49 f w) h99 h212
        have h72 := p231f (e25 f w) h180 h223
        branch (f 168036)
          (fun h220 => node959 f w h75 h154 h178 h220 h231 h271)
          (fun h220 => node960 f w h72 h132 h138 h196 h220)))

lemma node969 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h40 : f 169104 = true) (h41 : f 156816 = false) (h51 : f 42384 = false) (h71 : f 170244 = true) (h97 : f 39492 = false) (h121 : f 149124 = true) (h131 : f 170004 = true) (h178 : f 148116 = true) (h180 : f 135828 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h203 : f 100644 = false) (h215 : f 75300 = true) (h253 : f 148644 = true) (h255 : f 136356 = true) (h277 : f 67236 = false) : False :=
  have h139 := p132f (e14 f w) h97 h277
  have h99 := p031f (e19 f w) h41 h277
  have h138 := p032f (e19 f w) h41 h277
  have h196 := p031f (e29 f w) h8 h277
  have h85 := p231t (e11 f w) h139 h255
  have h47 := p120t (e21 f w) h99 h131
  have h86 := p231t (e12 f w) h138 h253
  have h152 := p132t (e33 f w) h121 h196
  have h129 := p231f (e26 f w) h152 h203
  have h155 := p012t (e27 f w) h40 h129
  have h154 := p132t (e31 f w) h129 h215
  have h112 := p021f (e13 f w) h51 h155
  branch (f 42576)
    (fun h33 => have h161 := p012f (e34 f w) h33 h85
     have h211 := p013f (e114 f w) h33 h86
     have h244 := p123t (e170 f w) h71 h161
     have h128 := p031t (e151 f w) h40 h211
     have h79 := p031f (e136 f w) h41 h244
     have h42 := p120f (e284 f w) h128 h154
     Bool.noConfusion (h42.symm.trans (p120t (e103 f w) h79 h180)))
    (fun h33 => have h81 := p021t (e39 f w) h33 h178
     have h94 := p031t (e69 f w) h33 h190
     have h29 := p120f (e52 f w) h81 h187
     have h133 := p012f (e93 f w) h47 h94
     Bool.noConfusion (h133.symm.trans (p012t (e94 f w) h29 h112)))

lemma node972 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h40 : f 169104 = true) (h41 : f 156816 = false) (h51 : f 42384 = false) (h72 : f 157956 = true) (h148 : f 76308 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h206 : f 76068 = true) (h215 : f 75300 = true) (h241 : f 37476 = false) (h264 : f 135588 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) (h277 : f 67236 = true) : False :=
  have h139 := p032t (e14 f w) h40 h277
  have h197 := p031t (e20 f w) h9 h277
  have h85 := p021f (e11 f w) h51 h139
  have h151 := p032f (e92 f w) h51 h197
  have h47 := p120t (e32 f w) h85 h148
  have h129 := p231t (e61 f w) h151 h206
  have h231 := p023f (e8 f w) h47 h187
  have h154 := p012f (e31 f w) h41 h129
  have h212 := p231t (e10 f w) h231 h264
  have h155 := p132f (e27 f w) h129 h212
  have h112 := p231t (e13 f w) h155 h190
  branch (f 168036)
    (fun h220 => have h142 := p132f (e178 f w) h112 h220
     have h216 := p231f (e179 f w) h220 h271
     have h95 := p231t (e243 f w) h142 h276
     have h42 := p230t (e284 f w) h154 h216
     Bool.noConfusion (h42.symm.trans (p120f (e101 f w) h95 h139)))
    (fun h220 => have h184 := p132t (e182 f w) h72 h220
     have h3 := p120t (e251 f w) h215 h220
     have h44 := p230f (e152 f w) h184 h241
     have h249 := p012f (e271 f w) h3 h197
     Bool.noConfusion (h249.symm.trans (p023t (e378 f w) h44 h178)))

lemma node966 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = true) (h20 : f 173136 = false) (h40 : f 169104 = true) (h41 : f 156816 = false) (h75 : f 157188 = true) (h91 : f 165444 = false) (h92 : f 140868 = false) (h145 : f 100884 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h191 : f 156708 = true) (h203 : f 100644 = false) (h206 : f 76068 = true) (h223 : f 164964 = false) (h224 : f 140388 = false) (h241 : f 37476 = false) (h253 : f 148644 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h121 := p031f (e88 f w) h20 h241
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h178 := p032f (e6 f w) h51 h224
     have h72 := p031f (e25 f w) h51 h223
     have h180 := p032f (e25 f w) h51 h223
     have h264 := p013f (e30 f w) h51 h91
     have h131 := p012f (e23 f w) h51 h92
     branch (f 39492)
       (fun h97 => have h215 := p013f (e50 f w) h20 h97
        branch (f 67236)
          (fun h277 => node969 f w h8 h40 h41 h51 h71 h97 h121 h131 h178 h180 h187 h190 h203 h215 h253 h255 h277)
          (fun h277 => node972 f w h9 h40 h41 h51 h72 h148 h178 h187 h190 h206 h215 h241 h264 h271 h276 h277))
       (fun h97 => have h215 := p123t (e50 f w) h97 h178
        have h24 := p130t (e15 f w) h97 h206
        have h154 := p032f (e31 f w) h41 h215
        have h114 := p021f (e51 f w) h24 h145
        Bool.noConfusion (h114.symm.trans (p231t (e68 f w) h154 h191))))
    (fun h51 => have h168 := p012t (e47 f w) h51 h75
     have h232 := p013t (e47 f w) h51 h75
     have h24 := p230f (e48 f w) h168 h203
     have h261 := p023f (e62 f w) h8 h232
     have h97 := p031t (e15 f w) h24 h206
     have h47 := p230t (e32 f w) h148 h261
     have h178 := p012f (e50 f w) h20 h97
     have h71 := p021f (e8 f w) h47 h187
     Bool.noConfusion (h71.symm.trans (p021t (e6 f w) h51 h178)))

lemma node977 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = true) (h20 : f 173136 = true) (h41 : f 156816 = false) (h191 : f 156708 = true) (h206 : f 76068 = true) (h224 : f 140388 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) : False :=
  have h123 := p031t (e91 f w) h20 h243
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h151 := p012f (e92 f w) h51 h123
     have h215 := p023t (e50 f w) h20 h178
     have h129 := p231t (e61 f w) h151 h206
     Bool.noConfusion (h129.symm.trans (p031f (e31 f w) h41 h215)))
    (fun h51 => have h138 := p032t (e12 f w) h51 h253
     have h154 := p032t (e68 f w) h51 h191
     have h277 := p023f (e19 f w) h41 h138
     have h129 := p021f (e31 f w) h41 h154
     have h197 := p031t (e20 f w) h9 h277
     have h151 := p132t (e61 f w) h129 h206
     Bool.noConfusion (h151.symm.trans (p132f (e92 f w) h123 h197)))

lemma node981 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h40 : f 169104 = true) (h75 : f 157188 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h203 : f 100644 = false) (h241 : f 37476 = false) (h271 : f 68004 = true) : False :=
  have h121 := p031f (e88 f w) h20 h241
  branch (f 42384)
    (fun h51 => have h132 := p012f (e30 f w) h51 h91
     have h112 := p031f (e13 f w) h51 h190
     have h46 := p230t (e28 f w) h132 h271
     have h229 := p123t (e16 f w) h112 h148
     Bool.noConfusion (h229.symm.trans (p023f (e17 f w) h46 h187)))
    (fun h51 => have h168 := p012t (e47 f w) h51 h75
     have h152 := p012t (e33 f w) h51 h121
     have h24 := p230f (e48 f w) h168 h203
     have h129 := p231f (e26 f w) h152 h203
     have h112 := p021t (e16 f w) h24 h148
     have h155 := p012t (e27 f w) h40 h129
     Bool.noConfusion (h155.symm.trans (p132f (e13 f w) h112 h190)))

lemma node984 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h20 : f 173136 = true) (h40 : f 169104 = true) (h41 : f 156816 = false) (h75 : f 157188 = true) (h92 : f 140868 = false) (h145 : f 100884 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h203 : f 100644 = false) (h224 : f 140388 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) (h271 : f 68004 = true) (h276 : f 21156 = true) : False :=
  have h123 := p031t (e91 f w) h20 h243
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h155 := p032f (e13 f w) h51 h190
     have h215 := p023t (e50 f w) h20 h178
     have h129 := p021t (e27 f w) h40 h155
     Bool.noConfusion (h129.symm.trans (p031f (e31 f w) h41 h215)))
    (fun h51 => have h168 := p012t (e47 f w) h51 h75
     have h232 := p013t (e47 f w) h51 h75
     have h86 := p031t (e12 f w) h51 h253
     have h138 := p032t (e12 f w) h51 h253
     have h24 := p230f (e48 f w) h168 h203
     have h99 := p231f (e48 f w) h168 h203
     have h46 := p120f (e18 f w) h86 h145
     have h277 := p023f (e19 f w) h41 h138
     have h112 := p021t (e16 f w) h24 h148
     have h229 := p023t (e16 f w) h24 h148
     have h132 := p032t (e28 f w) h46 h271
     have h197 := p031t (e20 f w) h9 h277
     have h72 := p231f (e17 f w) h187 h229
     have h262 := p023f (e22 f w) h0 h229
     have h151 := p132f (e92 f w) h123 h197
     branch (f 168036)
       (fun h220 => have h142 := p132f (e178 f w) h112 h220
        have h81 := p231t (e85 f w) h142 h262
        have h95 := p231t (e243 f w) h142 h276
        have h207 := p123f (e52 f w) h81 h187
        have h48 := p120f (e199 f w) h95 h132
        Bool.noConfusion (h48.symm.trans (p230t (e198 f w) h151 h207)))
       (fun h220 => have h55 := p130t (e182 f w) h72 h220
        have h207 := p231t (e196 f w) h220 h277
        have h164 := p032f (e301 f w) h55 h232
        have h25 := p130f (e54 f w) h92 h207
        Bool.noConfusion (h25.symm.trans (p120t (e302 f w) h99 h164))))

lemma node994 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h155 : f 139860 = true) (h180 : f 135828 = false) (h233 : f 139620 = false) (h264 : f 135588 = true) : False :=
  have h82 := p021f (e95 f w) h33 h180
  have h199 := p023f (e95 f w) h33 h180
  have h141 := p132t (e190 f w) h82 h264
  have h103 := p231t (e191 f w) h155 h199
  Bool.noConfusion (h103.symm.trans (p231f (e192 f w) h141 h233))

lemma node995 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h155 : f 139860 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h231 : f 26724 = false) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h173 := p032t (e69 f w) h33 h190
  have h207 := p123f (e52 f w) h81 h187
  have h67 := p230f (e159 f w) h173 h231
  Bool.noConfusion (h67.symm.trans (p230t (e65 f w) h155 h207))

lemma node991 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h9 : f 92736 = true) (h20 : f 173136 = false) (h74 : f 169476 = true) (h91 : f 165444 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h191 : f 156708 = false) (h206 : f 76068 = false) (h224 : f 140388 = false) (h271 : f 68004 = false) : False :=
  have h190 := p031f (e5 f w) h8 h271
  have h223 := p012f (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h178 := p032f (e6 f w) h51 h224
     have h264 := p013f (e30 f w) h51 h91
     have h154 := p032f (e68 f w) h51 h191
     have h152 := p012f (e33 f w) h51 h121
     branch (f 26724)
       (fun h231 => have h47 := p230f (e8 f w) h187 h231
        have h277 := p023f (e29 f w) h8 h231
        have h212 := p021f (e10 f w) h0 h231
        have h85 := p021t (e32 f w) h47 h148
        have h261 := p023t (e32 f w) h47 h148
        have h229 := p032t (e20 f w) h9 h277
        have h233 := p012t (e9 f w) h9 h212
        have h139 := p012f (e11 f w) h51 h85
        have h215 := p031f (e62 f w) h8 h261
        have h72 := p231f (e17 f w) h187 h229
        have h40 := p230t (e14 f w) h139 h277
        have h129 := p231t (e31 f w) h154 h215
        have h180 := p132t (e25 f w) h72 h223
        have h155 := p012f (e27 f w) h40 h129
        branch (f 42576)
          (fun h33 => node994 f w h33 h155 h180 h233 h264)
          (fun h33 => node995 f w h33 h155 h178 h187 h190 h231))
       (fun h231 => have h47 := p130t (e8 f w) h71 h231
        have h212 := p231t (e10 f w) h231 h264
        have h129 := p031f (e61 f w) h47 h206
        have h180 := p032f (e49 f w) h20 h212
        have h46 := p120t (e26 f w) h129 h152
        have h72 := p231t (e25 f w) h180 h223
        Bool.noConfusion (h72.symm.trans (p021f (e17 f w) h46 h187))))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h166 := p012t (e7 f w) h51 h74
     have h229 := p123f (e17 f w) h72 h187
     have h24 := p230f (e15 f w) h166 h206
     Bool.noConfusion (h24.symm.trans (p230t (e16 f w) h148 h229)))

lemma node998 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h41 : f 156816 = false) (h74 : f 169476 = true) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h206 : f 76068 = false) (h224 : f 140388 = false) (h243 : f 25188 = true) (h253 : f 148644 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h190 := p021t (e5 f w) h8 h243
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h112 := p031f (e13 f w) h51 h190
     have h24 := p120t (e16 f w) h112 h148
     have h229 := p123t (e16 f w) h112 h148
     have h97 := p031f (e15 f w) h24 h206
     have h215 := p021f (e22 f w) h0 h229
     Bool.noConfusion (h215.symm.trans (p123t (e50 f w) h97 h178)))
    (fun h51 => have h166 := p012t (e7 f w) h51 h74
     have h139 := p032t (e11 f w) h51 h255
     have h138 := p032t (e12 f w) h51 h253
     have h24 := p230f (e15 f w) h166 h206
     have h99 := p021f (e19 f w) h41 h138
     have h277 := p023f (e19 f w) h41 h138
     have h112 := p021t (e16 f w) h24 h148
     have h229 := p023t (e16 f w) h24 h148
     have h196 := p031t (e29 f w) h8 h277
     have h46 := p230f (e17 f w) h187 h229
     have h72 := p231f (e17 f w) h187 h229
     have h215 := p021f (e22 f w) h0 h229
     have h262 := p023f (e22 f w) h0 h229
     have h152 := p132f (e33 f w) h121 h196
     have h232 := p012t (e62 f w) h8 h215
     have h92 := p031t (e23 f w) h51 h262
     have h129 := p021t (e26 f w) h46 h152
     have h154 := p012f (e31 f w) h41 h129
     branch (f 168036)
       (fun h220 => have h142 := p132f (e178 f w) h112 h220
        have h216 := p231f (e179 f w) h220 h271
        have h95 := p231t (e243 f w) h142 h276
        have h42 := p230t (e284 f w) h154 h216
        Bool.noConfusion (h42.symm.trans (p120f (e101 f w) h95 h139)))
       (fun h220 => have h55 := p130t (e182 f w) h72 h220
        have h207 := p231t (e196 f w) h220 h277
        have h164 := p032f (e301 f w) h55 h232
        have h25 := p130f (e54 f w) h92 h207
        Bool.noConfusion (h25.symm.trans (p120t (e302 f w) h99 h164))))

lemma node1004 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h91 : f 165444 = false) (h121 : f 149124 = false) (h187 : f 68244 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = false) (h253 : f 148644 = false) (h255 : f 136356 = true) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h86 := p031f (e12 f w) h51 h253
  have h132 := p012f (e30 f w) h51 h91
  have h196 := p013f (e33 f w) h51 h121
  branch (f 168336)
    (fun h46 => have h229 := p023f (e17 f w) h46 h187
     have h129 := p031f (e26 f w) h46 h203
     have h197 := p021t (e20 f w) h9 h229
     have h151 := p132t (e61 f w) h129 h206
     Bool.noConfusion (h151.symm.trans (p032f (e92 f w) h51 h197)))
    (fun h46 => have h261 := p013t (e18 f w) h46 h86
     have h97 := p021t (e28 f w) h46 h132
     branch (f 26724)
       (fun h231 => have h47 := p230f (e8 f w) h187 h231
        have h277 := p023f (e29 f w) h8 h231
        have h151 := p032t (e61 f w) h47 h206
        have h197 := p031t (e20 f w) h9 h277
        Bool.noConfusion (h197.symm.trans (p023f (e92 f w) h51 h151)))
       (fun h231 => have h47 := p130t (e8 f w) h71 h231
        have h277 := p123t (e29 f w) h196 h231
        have h85 := p031f (e32 f w) h47 h261
        have h139 := p132f (e14 f w) h97 h277
        Bool.noConfusion (h139.symm.trans (p132t (e11 f w) h85 h255))))

lemma node1009 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = true) (h20 : f 173136 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) (h203 : f 100644 = false) (h206 : f 76068 = true) (h241 : f 37476 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h166 := p012t (e7 f w) h51 h74
  have h85 := p031t (e11 f w) h51 h255
  have h139 := p032t (e11 f w) h51 h255
  have h155 := p032t (e13 f w) h51 h190
  branch (f 172368)
    (fun h24 => have h97 := p021f (e15 f w) h24 h166
     have h168 := p032f (e48 f w) h24 h203
     have h232 := p023t (e47 f w) h51 h168
     have h215 := p021f (e62 f w) h8 h232
     have h261 := p023f (e62 f w) h8 h232
     have h178 := p132t (e50 f w) h97 h215
     have h47 := p230t (e32 f w) h148 h261
     have h212 := p031t (e9 f w) h9 h261
     have h180 := p032f (e49 f w) h20 h212
     branch (f 42576)
       (fun h33 => have h200 := p023f (e39 f w) h33 h178
        have h161 := p012f (e34 f w) h33 h85
        have h259 := p123t (e66 f w) h200 h241
        have h87 := p231t (e36 f w) h161 h215
        Bool.noConfusion (h87.symm.trans (p031f (e325 f w) h47 h259)))
       (fun h33 => have h82 := p021t (e95 f w) h33 h180
        have h199 := p023t (e95 f w) h33 h180
        have h28 := p120f (e73 f w) h82 h187
        have h103 := p231f (e191 f w) h155 h199
        Bool.noConfusion (h103.symm.trans (p021t (e43 f w) h28 h148))))
    (fun h24 => have h97 := p031t (e15 f w) h24 h206
     have h229 := p023t (e16 f w) h24 h148
     have h178 := p012f (e50 f w) h20 h97
     have h277 := p123f (e14 f w) h97 h139
     have h72 := p231f (e17 f w) h187 h229
     have h180 := p012t (e25 f w) h51 h72
     branch (f 42576)
       (fun h33 => have h199 := p023f (e95 f w) h33 h180
        have h161 := p012f (e34 f w) h33 h85
        have h230 := p132t (e97 f w) h199 h276
        have h25 := p230t (e56 f w) h161 h206
        Bool.noConfusion (h25.symm.trans (p230f (e267 f w) h139 h230)))
       (fun h33 => have h81 := p021t (e39 f w) h33 h178
        have h200 := p023t (e39 f w) h33 h178
        have h149 := p132f (e292 f w) h81 h271
        have h88 := p231f (e53 f w) h166 h200
        Bool.noConfusion (h88.symm.trans (p231t (e298 f w) h149 h277))))

lemma node963 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h9 := p120f (e3 f w) h203 h224
  branch (f 37476)
    (fun h241 => have h40 := p230f (e44 f w) h187 h241
     have h75 := p231f (e44 f w) h187 h241
     have h206 := p021f (e4 f w) h0 h241
     have h253 := p023f (e4 f w) h0 h241
     have h92 := p031t (e46 f w) h40 h276
     have h145 := p032t (e46 f w) h40 h276
     have h8 := p130t (e24 f w) h206 h276
     have h223 := p132t (e24 f w) h206 h276
     branch (f 68004)
       (fun h271 => have h190 := p031f (e5 f w) h8 h271
        have h191 := p231f (e45 f w) h241 h271
        branch (f 173136)
          (fun h20 => node966 f w h8 h9 h20 h40 h41 h75 h91 h92 h145 h148 h187 h190 h191 h203 h206 h223 h224 h241 h253 h255 h271 h276)
          (fun h20 => node977 f w h9 h20 h41 h191 h206 h224 h243 h253))
       (fun h271 => have h190 := p231t (e5 f w) h243 h271
        branch (f 173136)
          (fun h20 => node981 f w h20 h40 h75 h91 h148 h187 h190 h203 h241 h271)
          (fun h20 => node984 f w h0 h9 h20 h40 h41 h75 h92 h145 h148 h187 h190 h203 h224 h243 h253 h271 h276)))
    (fun h241 => have h20 := p230t (e88 f w) h148 h241
     have h121 := p231t (e88 f w) h148 h241
     have h191 := p021t (e45 f w) h9 h241
     have h271 := p023t (e45 f w) h9 h241
     branch (f 76068)
       (fun h206 => have h253 := p013f (e4 f w) h0 h206
        branch (f 105024)
          (fun h8 => node991 f w h0 h8 h9 h20 h74 h91 h121 h148 h187 h191 h206 h224 h271)
          (fun h8 => node998 f w h0 h8 h41 h74 h121 h148 h187 h206 h224 h243 h253 h255 h271 h276))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        have h8 := p130t (e24 f w) h206 h276
        have h190 := p031f (e5 f w) h8 h271
        branch (f 42384)
          (fun h51 => node1004 f w h8 h9 h51 h91 h121 h187 h203 h206 h224 h253 h255)
          (fun h51 => node1009 f w h8 h9 h20 h51 h74 h148 h187 h190 h203 h206 h241 h255 h271 h276)))

lemma node1025 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h46 : f 168336 = false) (h51 : f 42384 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h223 : f 164964 = true) : False :=
  have h72 := p021f (e17 f w) h46 h187
  have h229 := p023f (e17 f w) h46 h187
  have h129 := p031f (e26 f w) h46 h203
  have h180 := p132t (e25 f w) h72 h223
  have h112 := p231t (e16 f w) h148 h229
  have h212 := p023f (e49 f w) h20 h180
  have h155 := p012f (e13 f w) h51 h112
  Bool.noConfusion (h155.symm.trans (p132t (e27 f w) h129 h212))

lemma node1026 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h46 : f 168336 = true) (h74 : f 169476 = true) (h132 : f 157716 = true) (h148 : f 76308 = true) (h152 : f 141396 = true) (h206 : f 76068 = false) : False :=
  have h97 := p021t (e28 f w) h46 h132
  have h129 := p021t (e26 f w) h46 h152
  have h166 := p132f (e15 f w) h97 h206
  have h47 := p130f (e61 f w) h129 h206
  have h233 := p123t (e7 f w) h74 h166
  have h261 := p023t (e32 f w) h47 h148
  Bool.noConfusion (h261.symm.trans (p023f (e9 f w) h9 h233))

lemma node1022 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h20 : f 173136 = false) (h74 : f 169476 = true) (h91 : f 165444 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h206 : f 76068 = false) (h224 : f 140388 = true) (h243 : f 25188 = true) : False :=
  branch (f 105024)
    (fun h8 => have h223 := p012f (e24 f w) h8 h206
     branch (f 42384)
       (fun h51 => have h132 := p012f (e30 f w) h51 h91
        have h152 := p012f (e33 f w) h51 h121
        branch (f 168336)
          (fun h46 => node1025 f w h20 h46 h51 h148 h187 h203 h223)
          (fun h46 => node1026 f w h9 h46 h74 h132 h148 h152 h206))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h233 := p013t (e7 f w) h51 h74
        have h47 := p120f (e8 f w) h71 h187
        have h261 := p023f (e9 f w) h9 h233
        Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))))
    (fun h8 => have h190 := p021t (e5 f w) h8 h243
     branch (f 42384)
       (fun h51 => have h112 := p031f (e13 f w) h51 h190
        have h196 := p013f (e33 f w) h51 h121
        have h229 := p123t (e16 f w) h112 h148
        have h277 := p013t (e29 f w) h8 h196
        Bool.noConfusion (h277.symm.trans (p023f (e20 f w) h9 h229)))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h233 := p013t (e7 f w) h51 h74
        have h47 := p120f (e8 f w) h71 h187
        have h261 := p023f (e9 f w) h9 h233
        Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))))

lemma node1034 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h47 : f 156048 = false) (h85 : f 166212 = false) (h178 : f 148116 = false) (h215 : f 75300 = true) (h241 : f 37476 = true) : False :=
  have h200 := p023f (e39 f w) h33 h178
  have h161 := p012f (e34 f w) h33 h85
  have h259 := p123t (e66 f w) h200 h241
  have h87 := p231t (e36 f w) h161 h215
  Bool.noConfusion (h87.symm.trans (p031f (e325 f w) h47 h259))

lemma node1035 (f : Nat → Bool) (w : Law f) (h24 : f 172368 = false) (h33 : f 42576 = true) (h86 : f 141636 = true) (h180 : f 135828 = true) (h187 : f 68244 = false) (h191 : f 156708 = true) : False :=
  have h82 := p021t (e95 f w) h33 h180
  have h96 := p031t (e57 f w) h33 h191
  have h28 := p120f (e73 f w) h82 h187
  have h167 := p012f (e210 f w) h24 h96
  Bool.noConfusion (h167.symm.trans (p012t (e75 f w) h28 h86))

lemma node1031 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h20 : f 173136 = false) (h74 : f 169476 = true) (h91 : f 165444 = false) (h121 : f 149124 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h276 : f 21156 = true) : False :=
  have h253 := p123t (e4 f w) h206 h241
  have h223 := p132t (e24 f w) h206 h276
  branch (f 42384)
    (fun h51 => have h72 := p031f (e25 f w) h51 h223
     have h180 := p032f (e25 f w) h51 h223
     have h86 := p031f (e12 f w) h51 h253
     have h132 := p012f (e30 f w) h51 h91
     have h196 := p013f (e33 f w) h51 h121
     branch (f 168336)
       (fun h46 => have h229 := p023f (e17 f w) h46 h187
        have h129 := p031f (e26 f w) h46 h203
        have h24 := p230t (e16 f w) h148 h229
        have h47 := p130t (e61 f w) h129 h206
        have h99 := p031f (e48 f w) h24 h203
        have h71 := p021f (e8 f w) h47 h187
        have h212 := p123t (e49 f w) h99 h180
        have h178 := p132t (e6 f w) h71 h224
        have h261 := p013f (e9 f w) h9 h212
        have h215 := p023f (e50 f w) h20 h178
        have h85 := p231t (e32 f w) h148 h261
        branch (f 42576)
          (fun h33 => node1034 f w h33 h47 h85 h178 h215 h241)
          (fun h33 => node1035 f w h24 h33 h86 h180 h187 h191))
       (fun h46 => have h229 := p013t (e17 f w) h46 h72
        have h97 := p021t (e28 f w) h46 h132
        have h277 := p023f (e20 f w) h9 h229
        have h178 := p012f (e50 f w) h20 h97
        have h231 := p132t (e29 f w) h196 h277
        have h71 := p231t (e6 f w) h178 h224
        Bool.noConfusion (h71.symm.trans (p231f (e8 f w) h187 h231))))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h233 := p013t (e7 f w) h51 h74
     have h47 := p120f (e8 f w) h71 h187
     have h261 := p023f (e9 f w) h9 h233
     Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148)))

lemma node1039 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = false) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h271 : f 68004 = true) : False :=
  have h132 := p012f (e30 f w) h51 h91
  have h112 := p031f (e13 f w) h51 h190
  have h46 := p230t (e28 f w) h132 h271
  have h229 := p123t (e16 f w) h112 h148
  Bool.noConfusion (h229.symm.trans (p023f (e17 f w) h46 h187))

lemma node1040 (f : Nat → Bool) (w : Law f) (h9 : f 92736 = false) (h51 : f 42384 = true) (h74 : f 169476 = true) (h148 : f 76308 = true) (h187 : f 68244 = false) (h224 : f 140388 = true) : False :=
  have h71 := p031t (e6 f w) h51 h224
  have h233 := p013t (e7 f w) h51 h74
  have h47 := p120f (e8 f w) h71 h187
  have h261 := p023f (e9 f w) h9 h233
  Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))

lemma node1016 (f : Nat → Bool) (w : Law f) (h74 : f 169476 = true) (h91 : f 165444 = false) (h148 : f 76308 = true) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = true) (h243 : f 25188 = true) (h276 : f 21156 = true) : False :=
  have h9 := p230t (e3 f w) h224 h276
  branch (f 37476)
    (fun h241 => have h271 := p023f (e45 f w) h9 h241
     have h190 := p231t (e5 f w) h243 h271
     branch (f 42384)
       (fun h51 => have h132 := p012f (e30 f w) h51 h91
        have h112 := p031f (e13 f w) h51 h190
        have h46 := p230t (e28 f w) h132 h271
        have h229 := p123t (e16 f w) h112 h148
        Bool.noConfusion (h229.symm.trans (p023f (e17 f w) h46 h187)))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h233 := p013t (e7 f w) h51 h74
        have h47 := p120f (e8 f w) h71 h187
        have h261 := p023f (e9 f w) h9 h233
        Bool.noConfusion (h261.symm.trans (p023t (e32 f w) h47 h148))))
    (fun h241 => have h20 := p230t (e88 f w) h148 h241
     have h121 := p231t (e88 f w) h148 h241
     branch (f 68004)
       (fun h271 => have h191 := p031f (e45 f w) h9 h271
        branch (f 76068)
          (fun h206 => node1022 f w h9 h20 h74 h91 h121 h148 h187 h203 h206 h224 h243)
          (fun h206 => node1031 f w h9 h20 h74 h91 h121 h148 h187 h191 h203 h206 h224 h241 h276))
       (fun h271 => have h190 := p231t (e5 f w) h243 h271
        branch (f 42384)
          (fun h51 => node1039 f w h51 h91 h148 h187 h190 h271)
          (fun h51 => node1040 f w h9 h51 h74 h148 h187 h224)))

lemma node1045 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = true) (h41 : f 156816 = false) (h51 : f 42384 = false) (h123 : f 136836 = false) (h206 : f 76068 = true) (h224 : f 140388 = false) : False :=
  have h178 := p032f (e6 f w) h51 h224
  have h151 := p012f (e92 f w) h51 h123
  have h215 := p023t (e50 f w) h20 h178
  have h129 := p231t (e61 f w) h151 h206
  Bool.noConfusion (h129.symm.trans (p031f (e31 f w) h41 h215))

lemma node1046 (f : Nat → Bool) (w : Law f) (h51 : f 42384 = true) (h75 : f 157188 = true) (h91 : f 165444 = true) (h203 : f 100644 = false) (h206 : f 76068 = true) (h271 : f 68004 = false) : False :=
  have h168 := p012t (e47 f w) h51 h75
  have h132 := p012t (e30 f w) h51 h91
  have h24 := p230f (e48 f w) h168 h203
  have h97 := p231f (e28 f w) h132 h271
  Bool.noConfusion (h97.symm.trans (p031t (e15 f w) h24 h206))

lemma node1048 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = true) (h40 : f 169104 = true) (h41 : f 156816 = false) (h51 : f 42384 = false) (h190 : f 168996 = false) (h224 : f 140388 = false) : False :=
  have h178 := p032f (e6 f w) h51 h224
  have h155 := p032f (e13 f w) h51 h190
  have h215 := p023t (e50 f w) h20 h178
  have h129 := p021t (e27 f w) h40 h155
  Bool.noConfusion (h129.symm.trans (p031f (e31 f w) h41 h215))

lemma node1049 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h20 : f 173136 = true) (h51 : f 42384 = true) (h75 : f 157188 = true) (h91 : f 165444 = true) (h203 : f 100644 = false) : False :=
  have h168 := p012t (e47 f w) h51 h75
  have h264 := p013t (e30 f w) h51 h91
  have h99 := p231f (e48 f w) h168 h203
  have h212 := p031f (e10 f w) h0 h264
  Bool.noConfusion (h212.symm.trans (p013t (e49 f w) h20 h99))

lemma node1055 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h40 : f 169104 = true) (h86 : f 141636 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h229 : f 39012 = true) : False :=
  have h211 := p013f (e114 f w) h33 h86
  have h172 := p032f (e57 f w) h33 h191
  have h156 := p032t (e151 f w) h40 h211
  have h68 := p230t (e157 f w) h172 h229
  Bool.noConfusion (h68.symm.trans (p230f (e122 f w) h156 h203))

lemma node1056 (f : Nat → Bool) (w : Law f) (h24 : f 172368 = false) (h33 : f 42576 = true) (h85 : f 166212 = true) (h178 : f 148116 = true) (h187 : f 68244 = false) (h190 : f 168996 = true) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h94 := p031t (e69 f w) h33 h190
  have h29 := p120f (e52 f w) h81 h187
  have h170 := p012f (e71 f w) h24 h94
  Bool.noConfusion (h170.symm.trans (p012t (e174 f w) h29 h85))

lemma node1052 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h9 : f 92736 = true) (h41 : f 156816 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = false) (h224 : f 140388 = false) (h253 : f 148644 = true) (h271 : f 68004 = false) : False :=
  have h190 := p031f (e5 f w) h8 h271
  have h223 := p012f (e24 f w) h8 h206
  branch (f 42384)
    (fun h51 => have h71 := p031f (e6 f w) h51 h224
     have h178 := p032f (e6 f w) h51 h224
     have h114 := p031f (e68 f w) h51 h191
     branch (f 156048)
       (fun h47 => have h231 := p023f (e8 f w) h47 h187
        have h85 := p021f (e32 f w) h47 h148
        have h261 := p023f (e32 f w) h47 h148
        have h24 := p130t (e51 f w) h114 h231
        have h212 := p031t (e9 f w) h9 h261
        have h112 := p021f (e16 f w) h24 h148
        have h229 := p023f (e16 f w) h24 h148
        have h155 := p132t (e13 f w) h112 h190
        have h277 := p023t (e20 f w) h9 h229
        have h40 := p230f (e27 f w) h155 h212
        have h138 := p032f (e19 f w) h41 h277
        have h86 := p231t (e12 f w) h138 h253
        branch (f 42576)
          (fun h33 => node1055 f w h33 h40 h86 h191 h203 h229)
          (fun h33 => node1056 f w h24 h33 h85 h178 h187 h190))
       (fun h47 => have h231 := p013t (e8 f w) h47 h71
        have h277 := p023f (e29 f w) h8 h231
        have h264 := p023f (e10 f w) h0 h231
        have h229 := p032t (e20 f w) h9 h277
        have h132 := p132t (e30 f w) h91 h264
        have h215 := p021f (e22 f w) h0 h229
        have h97 := p231f (e28 f w) h132 h271
        Bool.noConfusion (h97.symm.trans (p231t (e50 f w) h178 h215))))
    (fun h51 => have h72 := p031t (e25 f w) h51 h223
     have h138 := p032t (e12 f w) h51 h253
     have h229 := p123f (e17 f w) h72 h187
     have h277 := p023f (e19 f w) h41 h138
     Bool.noConfusion (h277.symm.trans (p023t (e20 f w) h9 h229)))

lemma node1059 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h224 : f 140388 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h190 := p021t (e5 f w) h8 h243
  have h223 := p032t (e24 f w) h8 h276
  branch (f 42384)
    (fun h51 => have h178 := p032f (e6 f w) h51 h224
     have h72 := p031f (e25 f w) h51 h223
     have h155 := p032f (e13 f w) h51 h190
     have h114 := p031f (e68 f w) h51 h191
     branch (f 39012)
       (fun h229 => have h24 := p230f (e16 f w) h148 h229
        have h215 := p021f (e22 f w) h0 h229
        have h231 := p013t (e51 f w) h24 h114
        have h97 := p231t (e50 f w) h178 h215
        have h264 := p023f (e10 f w) h0 h231
        have h132 := p132f (e28 f w) h97 h271
        Bool.noConfusion (h132.symm.trans (p132t (e30 f w) h91 h264)))
       (fun h229 => have h46 := p130t (e17 f w) h72 h229
        have h132 := p032f (e28 f w) h46 h271
        have h129 := p031f (e26 f w) h46 h203
        have h264 := p123t (e30 f w) h91 h132
        have h212 := p123t (e27 f w) h129 h155
        Bool.noConfusion (h212.symm.trans (p031f (e10 f w) h0 h264))))
    (fun h51 => have h85 := p031t (e11 f w) h51 h255
     have h264 := p013t (e30 f w) h51 h91
     have h261 := p123f (e32 f w) h85 h148
     have h212 := p031f (e10 f w) h0 h264
     Bool.noConfusion (h212.symm.trans (p031t (e9 f w) h9 h261)))

lemma node1065 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = true) (h51 : f 42384 = false) (h148 : f 76308 = false) (h206 : f 76068 = true) (h224 : f 140388 = false) (h253 : f 148644 = false) (h271 : f 68004 = false) : False :=
  have h71 := p031f (e6 f w) h51 h224
  have h86 := p031f (e12 f w) h51 h253
  branch (f 156048)
    (fun h47 => have h261 := p023f (e32 f w) h47 h148
     have h46 := p130t (e18 f w) h86 h261
     have h233 := p032t (e9 f w) h9 h261
     have h97 := p031f (e28 f w) h46 h271
     have h166 := p032f (e7 f w) h51 h233
     Bool.noConfusion (h166.symm.trans (p132t (e15 f w) h97 h206)))
    (fun h47 => have h231 := p013t (e8 f w) h47 h71
     have h151 := p032t (e61 f w) h47 h206
     have h277 := p023f (e29 f w) h8 h231
     have h197 := p023f (e92 f w) h51 h151
     Bool.noConfusion (h197.symm.trans (p031t (e20 f w) h9 h277)))

lemma node1068 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = true) (h51 : f 42384 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h255 : f 136356 = true) : False :=
  have h85 := p031t (e11 f w) h51 h255
  have h264 := p013t (e30 f w) h51 h91
  have h261 := p123f (e32 f w) h85 h148
  have h212 := p031f (e10 f w) h0 h264
  Bool.noConfusion (h212.symm.trans (p031t (e9 f w) h9 h261))

lemma node1042 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h9 := p120f (e3 f w) h203 h224
  branch (f 37476)
    (fun h241 => have h40 := p230f (e44 f w) h187 h241
     have h75 := p231f (e44 f w) h187 h241
     have h20 := p230f (e88 f w) h148 h241
     have h206 := p021f (e4 f w) h0 h241
     have h123 := p031t (e91 f w) h20 h243
     branch (f 68004)
       (fun h271 => branch (f 42384)
          (fun h51 => node1045 f w h20 h41 h51 h123 h206 h224)
          (fun h51 => node1046 f w h51 h75 h91 h203 h206 h271))
       (fun h271 => have h190 := p231t (e5 f w) h243 h271
        branch (f 42384)
          (fun h51 => node1048 f w h20 h40 h41 h51 h190 h224)
          (fun h51 => node1049 f w h0 h20 h51 h75 h91 h203)))
    (fun h241 => have h191 := p021t (e45 f w) h9 h241
     have h271 := p023t (e45 f w) h9 h241
     branch (f 76068)
       (fun h206 => have h253 := p013f (e4 f w) h0 h206
        branch (f 105024)
          (fun h8 => node1052 f w h0 h8 h9 h41 h91 h148 h187 h191 h203 h206 h224 h253 h271)
          (fun h8 => node1059 f w h0 h8 h9 h91 h148 h191 h203 h224 h243 h255 h271 h276))
       (fun h206 => have h253 := p123t (e4 f w) h206 h241
        have h8 := p130t (e24 f w) h206 h276
        branch (f 42384)
          (fun h51 => node1065 f w h8 h9 h51 h148 h206 h224 h253 h271)
          (fun h51 => node1068 f w h0 h9 h51 h91 h148 h255)))

lemma node1072 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h74 : f 169476 = true) (h123 : f 136836 = false) (h178 : f 148116 = false) (h229 : f 39012 = false) (h271 : f 68004 = true) : False :=
  have h81 := p021f (e39 f w) h33 h178
  have h221 := p013f (e116 f w) h33 h123
  have h59 := p130t (e292 f w) h81 h271
  have h175 := p132t (e293 f w) h74 h221
  Bool.noConfusion (h175.symm.trans (p032f (e294 f w) h59 h229))

lemma node1073 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = true) (h154 : f 164436 = true) (h180 : f 135828 = true) (h187 : f 68244 = false) (h191 : f 156708 = true) (h229 : f 39012 = false) : False :=
  have h82 := p021t (e95 f w) h33 h180
  have h172 := p032t (e57 f w) h33 h191
  have h205 := p123f (e73 f w) h82 h187
  have h68 := p230f (e157 f w) h172 h229
  Bool.noConfusion (h68.symm.trans (p230t (e374 f w) h154 h205))

lemma node1080 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h174 : f 41364 = false) (h187 : f 68244 = false) (h190 : f 168996 = true) (h191 : f 156708 = true) (h223 : f 164964 = true) (h224 : f 140388 = true) (h227 : f 100452 = false) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h68 := p230f (e120 f w) h174 h227
  have h213 := p021f (e58 f w) h0 h227
  have h267 := p023f (e58 f w) h0 h227
  have h73 := p031t (e133 f w) h68 h241
  have h5 := p130t (e244 f w) h190 h267
  have h3 := p230t (e245 f w) h223 h267
  have h218 := p231t (e245 f w) h223 h267
  branch (f 25236)
    (fun h183 => have h49 := p120f (e134 f w) h73 h183
     have h23 := p230f (e313 f w) h183 h218
     have h156 := p032t (e148 f w) h49 h191
     have h127 := p031t (e314 f w) h23 h241
     Bool.noConfusion (h127.symm.trans (p021f (e264 f w) h41 h156)))
    (fun h183 => have h49 := p230t (e134 f w) h183 h224
     have h20 := p230t (e132 f w) h183 h213
     have h95 := p231t (e132 f w) h183 h213
     have h113 := p231t (e213 f w) h183 h255
     have h32 := p120f (e130 f w) h95 h174
     have h133 := p032t (e167 f w) h32 h241
     have h92 := p021f (e218 f w) h49 h133
     have h40 := p130t (e46 f w) h92 h276
     have h145 := p132t (e46 f w) h92 h276
     have h75 := p021f (e44 f w) h40 h187
     have h123 := p021f (e91 f w) h20 h145
     have h167 := p132t (e216 f w) h123 h267
     branch (f 41316)
       (fun h234 => have h50 := p230f (e138 f w) h167 h234
        have h170 := p032f (e139 f w) h49 h234
        have h181 := p032t (e135 f w) h50 h223
        have h70 := p231t (e129 f w) h170 h243
        Bool.noConfusion (h70.symm.trans (p231f (e279 f w) h181 h227)))
       (fun h234 => have h50 := p130t (e138 f w) h74 h234
        have h170 := p132t (e139 f w) h75 h234
        have h259 := p123t (e140 f w) h213 h234
        have h181 := p012f (e135 f w) h50 h73
        have h156 := p012f (e214 f w) h50 h113
        have h200 := p031f (e66 f w) h3 h259
        have h199 := p023t (e379 f w) h32 h181
        have h61 := p230t (e312 f w) h156 h200
        have h230 := p012f (e97 f w) h5 h199
        have h70 := p021f (e129 f w) h61 h170
        Bool.noConfusion (h70.symm.trans (p231t (e131 f w) h183 h230))))

lemma node1085 (f : Nat → Bool) (w : Law f) (h74 : f 169476 = true) (h91 : f 165444 = true) (h174 : f 41364 = false) (h190 : f 168996 = true) (h191 : f 156708 = true) (h203 : f 100644 = false) (h223 : f 164964 = true) (h224 : f 140388 = true) (h227 : f 100452 = true) (h243 : f 25188 = true) (h276 : f 21156 = true) : False :=
  have h68 := p130t (e120 f w) h74 h227
  have h4 := p230t (e121 f w) h227 h276
  have h200 := p231t (e121 f w) h227 h276
  have h100 := p031f (e122 f w) h68 h203
  have h156 := p032f (e122 f w) h68 h203
  have h50 := p230t (e214 f w) h156 h190
  have h49 := p230t (e148 f w) h156 h191
  branch (f 25236)
    (fun h183 => have h73 := p021f (e134 f w) h49 h183
     have h31 := p230f (e240 f w) h183 h200
     have h181 := p132t (e135 f w) h73 h223
     have h67 := p130t (e282 f w) h73 h243
     have h98 := p031t (e242 f w) h31 h191
     have h133 := p032t (e269 f w) h31 h243
     have h230 := p023f (e164 f w) h67 h174
     have h211 := p123f (e234 f w) h98 h181
     have h265 := p023f (e373 f w) h50 h133
     Bool.noConfusion (h265.symm.trans (p123t (e126 f w) h211 h230)))
    (fun h183 => have h73 := p231t (e134 f w) h183 h224
     have h247 := p123t (e165 f w) h74 h183
     have h218 := p123t (e313 f w) h91 h183
     have h18 := p120t (e171 f w) h100 h183
     have h181 := p012f (e135 f w) h50 h73
     have h265 := p023f (e123 f w) h4 h247
     have h234 := p012f (e124 f w) h4 h218
     have h259 := p023f (e277 f w) h18 h174
     have h70 := p231t (e279 f w) h181 h227
     have h133 := p132t (e373 f w) h91 h265
     have h167 := p132t (e138 f w) h74 h234
     have h32 := p130t (e128 f w) h100 h234
     have h110 := p231t (e315 f w) h181 h259
     have h63 := p120f (e274 f w) h70 h167
     have h31 := p120f (e269 f w) h110 h133
     have h199 := p023t (e380 f w) h63 h156
     have h83 := p021t (e240 f w) h31 h183
     Bool.noConfusion (h83.symm.trans (p031f (e379 f w) h32 h199)))

lemma node1089 (f : Nat → Bool) (w : Law f) (h10 : f 173328 = false) (h13 : f 108816 = false) (h80 : f 173124 = true) (h114 : f 137604 = false) (h142 : f 140820 = true) (h145 : f 100884 = false) (h268 : f 132516 = true) : False :=
  have h179 := p012f (e154 f w) h10 h114
  have h252 := p013f (e226 f w) h13 h114
  have h231 := p123f (e51 f w) h114 h145
  have h36 := p120t (e320 f w) h80 h179
  have h87 := p231t (e316 f w) h142 h252
  have h209 := p231t (e381 f w) h231 h268
  Bool.noConfusion (h209.symm.trans (p013f (e322 f w) h36 h87))

lemma node1090 (f : Nat → Bool) (w : Law f) (h61 : f 149136 = false) (h75 : f 157188 = true) (h114 : f 137604 = true) (h116 : f 76164 = false) (h141 : f 165396 = true) (h211 : f 149028 = true) : False :=
  have h221 := p123t (e382 f w) h114 h141
  have h150 := p132t (e383 f w) h114 h211
  have h177 := p032f (e384 f w) h61 h221
  have h62 := p120f (e385 f w) h116 h150
  Bool.noConfusion (h62.symm.trans (p120t (e386 f w) h75 h177))

lemma node1093 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = true) (h9 : f 92736 = false) (h41 : f 156816 = false) (h51 : f 42384 = false) (h180 : f 135828 = true) (h187 : f 68244 = false) (h191 : f 156708 = true) (h224 : f 140388 = true) (h229 : f 39012 = false) : False :=
  have h46 := p230f (e17 f w) h187 h229
  have h277 := p023f (e20 f w) h9 h229
  have h215 := p021f (e22 f w) h0 h229
  have h262 := p023f (e22 f w) h0 h229
  have h196 := p031t (e29 f w) h8 h277
  have h231 := p032t (e29 f w) h8 h277
  have h232 := p012t (e62 f w) h8 h215
  have h152 := p032f (e33 f w) h51 h196
  have h71 := p231f (e8 f w) h187 h231
  have h129 := p021t (e26 f w) h46 h152
  have h178 := p132t (e6 f w) h71 h224
  have h154 := p012f (e31 f w) h41 h129
  branch (f 42576)
    (fun h33 => have h81 := p021f (e39 f w) h33 h178
     have h200 := p023f (e39 f w) h33 h178
     have h142 := p132t (e85 f w) h81 h262
     have h103 := p231t (e41 f w) h154 h200
     Bool.noConfusion (h103.symm.trans (p231f (e237 f w) h142 h232)))
    (fun h33 => have h82 := p021t (e95 f w) h33 h180
     have h172 := p032t (e57 f w) h33 h191
     have h205 := p123f (e73 f w) h82 h187
     have h68 := p230f (e157 f w) h172 h229
     Bool.noConfusion (h68.symm.trans (p230t (e374 f w) h154 h205)))

lemma node1096 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h72 : f 157956 = true) (h91 : f 165444 = true) (h155 : f 139860 = true) (h203 : f 100644 = false) (h229 : f 39012 = true) (h271 : f 68004 = false) : False :=
  have h46 := p130t (e17 f w) h72 h229
  have h132 := p032f (e28 f w) h46 h271
  have h129 := p031f (e26 f w) h46 h203
  have h264 := p123t (e30 f w) h91 h132
  have h212 := p123t (e27 f w) h129 h155
  Bool.noConfusion (h212.symm.trans (p031f (e10 f w) h0 h264))

lemma node1077 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = false) (h206 : f 76068 = false) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h253 := p013f (e4 f w) h0 h206
  branch (f 105024)
    (fun h8 => have h190 := p031f (e5 f w) h8 h271
     have h223 := p012f (e24 f w) h8 h206
     branch (f 41364)
       (fun h174 => branch (f 100452)
          (fun h227 => node1080 f w h0 h41 h74 h174 h187 h190 h191 h223 h224 h227 h241 h243 h255 h276)
          (fun h227 => node1085 f w h74 h91 h174 h190 h191 h203 h223 h224 h227 h243 h276))
       (fun h174 => have h68 := p120t (e120 f w) h74 h174
        have h227 := p123t (e120 f w) h74 h174
        have h61 := p230t (e137 f w) h174 h224
        have h79 := p231t (e137 f w) h174 h224
        have h194 := p123t (e273 f w) h91 h174
        have h31 := p230t (e242 f w) h174 h191
        have h98 := p231t (e242 f w) h174 h191
        have h127 := p231t (e278 f w) h174 h255
        have h128 := p231t (e248 f w) h174 h253
        have h100 := p031f (e122 f w) h68 h203
        have h156 := p032f (e122 f w) h68 h203
        have h267 := p023f (e58 f w) h0 h227
        have h80 := p021f (e125 f w) h61 h148
        have h181 := p012f (e136 f w) h41 h79
        have h244 := p013f (e136 f w) h41 h79
        have h234 := p023f (e239 f w) h31 h148
        have h49 := p230t (e148 f w) h156 h191
        have h116 := p231t (e148 f w) h156 h191
        have h73 := p231t (e135 f w) h181 h223
        have h10 := p230t (e146 f w) h181 h253
        have h145 := p132t (e128 f w) h100 h234
        have h4 := p230t (e124 f w) h234 h253
        have h183 := p012f (e134 f w) h49 h73
        have h163 := p012f (e133 f w) h68 h73
        have h268 := p013f (e247 f w) h4 h194
        have h44 := p120t (e165 f w) h74 h183
        have h40 := p230t (e172 f w) h183 h244
        have h23 := p120t (e313 f w) h91 h183
        have h13 := p230t (e221 f w) h163 h267
        have h141 := p012f (e246 f w) h44 h98
        have h75 := p021f (e44 f w) h40 h187
        have h211 := p013f (e151 f w) h40 h128
        have h142 := p012f (e314 f w) h23 h127
        branch (f 137604)
          (fun h114 => node1089 f w h10 h13 h80 h114 h142 h145 h268)
          (fun h114 => node1090 f w h61 h75 h114 h116 h141 h211)))
    (fun h8 => have h190 := p021t (e5 f w) h8 h243
     have h223 := p032t (e24 f w) h8 h276
     branch (f 42384)
       (fun h51 => have h72 := p031f (e25 f w) h51 h223
        have h180 := p032f (e25 f w) h51 h223
        have h155 := p032f (e13 f w) h51 h190
        branch (f 39012)
          (fun h229 => node1093 f w h0 h8 h9 h41 h51 h180 h187 h191 h224 h229)
          (fun h229 => node1096 f w h0 h72 h91 h155 h203 h229 h271))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h138 := p032t (e12 f w) h51 h253
        have h231 := p123f (e8 f w) h71 h187
        have h277 := p023f (e19 f w) h41 h138
        Bool.noConfusion (h277.symm.trans (p023t (e29 f w) h8 h231))))

lemma node1102 (f : Nat → Bool) (w : Law f) (h33 : f 42576 = false) (h72 : f 157956 = true) (h74 : f 169476 = true) (h75 : f 157188 = false) (h97 : f 39492 = false) (h191 : f 156708 = true) (h196 : f 168228 = false) (h206 : f 76068 = true) (h253 : f 148644 = false) (h255 : f 136356 = true) : False :=
  branch (f 168036)
    (fun h220 => have h175 := p132f (e250 f w) h75 h220
     have h221 := p123t (e293 f w) h74 h175
     have h88 := p231t (e79 f w) h175 h191
     have h135 := p032f (e116 f w) h33 h221
     have h69 := p130f (e256 f w) h88 h253
     Bool.noConfusion (h69.symm.trans (p230t (e387 f w) h135 h255)))
    (fun h220 => have h184 := p132t (e182 f w) h72 h220
     have h278 := p123t (e183 f w) h206 h220
     have h210 := p123f (e364 f w) h97 h184
     have h7 := p130f (e388 f w) h196 h278
     Bool.noConfusion (h7.symm.trans (p130t (e389 f w) h210 h255)))

lemma node1105 (f : Nat → Bool) (w : Law f) (h20 : f 173136 = false) (h33 : f 42576 = true) (h86 : f 141636 = true) (h131 : f 170004 = true) (h148 : f 76308 = false) (h178 : f 148116 = true) : False :=
  have h81 := p021t (e39 f w) h33 h178
  have h211 := p013t (e114 f w) h33 h86
  have h272 := p123f (e104 f w) h81 h148
  have h98 := p031f (e234 f w) h20 h211
  Bool.noConfusion (h98.symm.trans (p231t (e254 f w) h131 h272))

lemma node1098 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h191 : f 156708 = true) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h255 : f 136356 = true) (h271 : f 68004 = false) (h276 : f 21156 = true) : False :=
  have h253 := p123t (e4 f w) h206 h241
  have h8 := p130t (e24 f w) h206 h276
  have h223 := p132t (e24 f w) h206 h276
  branch (f 42384)
    (fun h51 => have h72 := p031f (e25 f w) h51 h223
     have h180 := p032f (e25 f w) h51 h223
     have h86 := p031f (e12 f w) h51 h253
     have h138 := p032f (e12 f w) h51 h253
     branch (f 168336)
       (fun h46 => have h97 := p031f (e28 f w) h46 h271
        have h132 := p032f (e28 f w) h46 h271
        have h24 := p130t (e15 f w) h97 h206
        have h264 := p123t (e30 f w) h91 h132
        have h99 := p031f (e48 f w) h24 h203
        have h212 := p031f (e10 f w) h0 h264
        Bool.noConfusion (h212.symm.trans (p123t (e49 f w) h99 h180)))
       (fun h46 => have h229 := p013t (e17 f w) h46 h72
        have h261 := p013t (e18 f w) h46 h86
        have h24 := p230f (e16 f w) h148 h229
        have h277 := p023f (e20 f w) h9 h229
        have h47 := p230f (e32 f w) h148 h261
        have h212 := p031f (e9 f w) h9 h261
        have h232 := p032f (e62 f w) h8 h261
        have h97 := p031t (e15 f w) h24 h206
        have h99 := p231t (e19 f w) h138 h277
        have h129 := p031t (e61 f w) h47 h206
        have h20 := p230t (e49 f w) h180 h212
        have h168 := p132f (e48 f w) h99 h203
        have h131 := p132f (e21 f w) h99 h271
        have h152 := p132f (e26 f w) h129 h203
        have h178 := p012f (e50 f w) h20 h97
        have h121 := p021f (e88 f w) h20 h148
        have h75 := p231t (e47 f w) h168 h232
        have h196 := p123t (e33 f w) h121 h152
        branch (f 42576)
          (fun h33 => node1102 f w h33 h72 h74 h75 h97 h191 h196 h206 h253 h255)
          (fun h33 => node1105 f w h20 h33 h86 h131 h148 h178)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h154 := p032t (e68 f w) h51 h191
     have h47 := p120f (e8 f w) h71 h187
     have h129 := p021f (e31 f w) h41 h154
     Bool.noConfusion (h129.symm.trans (p031t (e61 f w) h47 h206)))

lemma node1112 (f : Nat → Bool) (w : Law f) (h91 : f 165444 = true) (h121 : f 149124 = false) (h187 : f 68244 = false) (h203 : f 100644 = false) (h220 : f 168036 = false) (h253 : f 148644 = true) (h271 : f 68004 = true) : False :=
  have h136 := p132f (e40 f w) h121 h220
  have h88 := p231t (e256 f w) h136 h253
  have h250 := p123t (e310 f w) h91 h136
  have h216 := p123f (e348 f w) h88 h187
  have h2 := p130f (e390 f w) h203 h250
  Bool.noConfusion (h2.symm.trans (p130t (e179 f w) h216 h271))

lemma node1113 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h72 : f 157956 = true) (h166 : f 149652 = true) (h178 : f 148116 = false) (h220 : f 168036 = true) (h277 : f 67236 = true) : False :=
  have h55 := p130t (e182 f w) h72 h220
  have h207 := p231t (e196 f w) h220 h277
  have h70 := p021f (e307 f w) h55 h178
  have h240 := p012f (e270 f w) h0 h207
  Bool.noConfusion (h240.symm.trans (p123t (e328 f w) h70 h166))

lemma node1108 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h187 : f 68244 = false) (h190 : f 168996 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = false) (h224 : f 140388 = true) (h271 : f 68004 = true) : False :=
  have h253 := p013f (e4 f w) h0 h206
  branch (f 42384)
    (fun h51 => have h112 := p031f (e13 f w) h51 h190
     have h155 := p032f (e13 f w) h51 h190
     have h114 := p031f (e68 f w) h51 h191
     have h154 := p032f (e68 f w) h51 h191
     branch (f 172368)
       (fun h24 => have h97 := p031f (e15 f w) h24 h206
        have h166 := p032f (e15 f w) h24 h206
        have h46 := p130t (e28 f w) h97 h271
        have h233 := p123t (e7 f w) h74 h166
        have h129 := p031f (e26 f w) h46 h203
        have h212 := p021f (e9 f w) h9 h233
        Bool.noConfusion (h212.symm.trans (p123t (e27 f w) h129 h155)))
       (fun h24 => have h229 := p013t (e16 f w) h24 h112
        have h231 := p013t (e51 f w) h24 h114
        have h46 := p230f (e17 f w) h187 h229
        have h72 := p231f (e17 f w) h187 h229
        have h277 := p023f (e20 f w) h9 h229
        have h215 := p021f (e22 f w) h0 h229
        have h71 := p231f (e8 f w) h187 h231
        have h196 := p021f (e29 f w) h8 h231
        have h97 := p031t (e28 f w) h46 h271
        have h129 := p231t (e31 f w) h154 h215
        have h178 := p132t (e6 f w) h71 h224
        have h166 := p132f (e15 f w) h97 h206
        have h152 := p132f (e26 f w) h129 h203
        have h121 := p231t (e33 f w) h152 h196
        branch (f 168036)
          (fun h220 => node1112 f w h91 h121 h187 h203 h220 h253 h271)
          (fun h220 => node1113 f w h0 h72 h166 h178 h220 h277)))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h138 := p032t (e12 f w) h51 h253
     have h47 := p120f (e8 f w) h71 h187
     have h99 := p021f (e19 f w) h41 h138
     Bool.noConfusion (h99.symm.trans (p031t (e21 f w) h47 h271)))

lemma node1115 (f : Nat → Bool) (w : Law f) (h8 : f 105024 = false) (h9 : f 92736 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h190 : f 168996 = false) (h191 : f 156708 = false) (h203 : f 100644 = false) (h206 : f 76068 = true) (h224 : f 140388 = true) (h241 : f 37476 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h271 : f 68004 = true) (h276 : f 21156 = true) : False :=
  have h253 := p123t (e4 f w) h206 h241
  have h223 := p132t (e24 f w) h206 h276
  branch (f 42384)
    (fun h51 => have h72 := p031f (e25 f w) h51 h223
     have h86 := p031f (e12 f w) h51 h253
     have h112 := p031f (e13 f w) h51 h190
     have h155 := p032f (e13 f w) h51 h190
     have h154 := p032f (e68 f w) h51 h191
     branch (f 39012)
       (fun h229 => have h46 := p230f (e17 f w) h187 h229
        have h261 := p013t (e18 f w) h46 h86
        have h97 := p031t (e28 f w) h46 h271
        have h85 := p231f (e32 f w) h148 h261
        have h212 := p031f (e9 f w) h9 h261
        have h139 := p132t (e11 f w) h85 h255
        have h40 := p230t (e27 f w) h155 h212
        Bool.noConfusion (h40.symm.trans (p120f (e14 f w) h97 h139)))
       (fun h229 => have h46 := p130t (e17 f w) h72 h229
        have h24 := p130t (e16 f w) h112 h229
        have h129 := p031f (e26 f w) h46 h203
        have h168 := p032f (e48 f w) h24 h203
        have h40 := p120t (e27 f w) h129 h155
        have h215 := p123t (e31 f w) h129 h154
        have h75 := p021f (e44 f w) h40 h187
        have h232 := p012f (e62 f w) h8 h215
        Bool.noConfusion (h232.symm.trans (p123t (e47 f w) h75 h168))))
    (fun h51 => have h71 := p031t (e6 f w) h51 h224
     have h178 := p032t (e6 f w) h51 h224
     have h233 := p013t (e7 f w) h51 h74
     have h139 := p032t (e11 f w) h51 h255
     have h47 := p120f (e8 f w) h71 h187
     have h212 := p021f (e9 f w) h9 h233
     have h99 := p031t (e21 f w) h47 h271
     have h129 := p031t (e61 f w) h47 h206
     have h24 := p130f (e48 f w) h99 h203
     have h168 := p132f (e48 f w) h99 h203
     have h138 := p012f (e19 f w) h41 h99
     have h277 := p013f (e19 f w) h41 h99
     have h152 := p132f (e26 f w) h129 h203
     have h97 := p031t (e15 f w) h24 h206
     have h75 := p021t (e47 f w) h51 h168
     have h232 := p023t (e47 f w) h51 h168
     have h86 := p021t (e12 f w) h51 h138
     have h121 := p021t (e33 f w) h51 h152
     have h20 := p120f (e50 f w) h97 h178
     have h40 := p120f (e14 f w) h97 h139
     have h180 := p032t (e49 f w) h20 h212
     have h155 := p032t (e27 f w) h40 h212
     have h72 := p231f (e25 f w) h180 h223
     branch (f 168036)
       (fun h220 => have h175 := p132f (e250 f w) h75 h220
        have h136 := p132f (e40 f w) h121 h220
        have h221 := p123t (e293 f w) h74 h175
        have h250 := p123t (e310 f w) h91 h136
        have h184 := p132f (e238 f w) h71 h221
        have h55 := p130f (e200 f w) h86 h250
        Bool.noConfusion (h55.symm.trans (p120t (e182 f w) h72 h184)))
       (fun h220 => have h55 := p130t (e182 f w) h72 h220
        have h207 := p231t (e196 f w) h220 h277
        have h164 := p032f (e301 f w) h55 h232
        have h67 := p230f (e65 f w) h155 h207
        Bool.noConfusion (h67.symm.trans (p230t (e282 f w) h164 h243))))

lemma node1069 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h41 : f 156816 = false) (h74 : f 169476 = true) (h91 : f 165444 = true) (h148 : f 76308 = false) (h187 : f 68244 = false) (h203 : f 100644 = false) (h224 : f 140388 = true) (h243 : f 25188 = true) (h255 : f 136356 = true) (h276 : f 21156 = true) : False :=
  have h9 := p230t (e3 f w) h224 h276
  branch (f 37476)
    (fun h241 => have h40 := p230f (e44 f w) h187 h241
     have h75 := p231f (e44 f w) h187 h241
     have h20 := p230f (e88 f w) h148 h241
     have h191 := p021f (e45 f w) h9 h241
     have h271 := p023f (e45 f w) h9 h241
     have h206 := p021f (e4 f w) h0 h241
     have h92 := p031t (e46 f w) h40 h276
     have h123 := p031t (e91 f w) h20 h243
     have h190 := p231t (e5 f w) h243 h271
     have h223 := p132t (e24 f w) h206 h276
     branch (f 42384)
       (fun h51 => have h180 := p032f (e25 f w) h51 h223
        have h131 := p012f (e23 f w) h51 h92
        have h112 := p031f (e13 f w) h51 h190
        have h155 := p032f (e13 f w) h51 h190
        have h99 := p021t (e49 f w) h20 h180
        have h47 := p230t (e21 f w) h131 h271
        have h129 := p021t (e27 f w) h40 h155
        have h24 := p130f (e48 f w) h99 h203
        have h71 := p021f (e8 f w) h47 h187
        have h154 := p012f (e31 f w) h41 h129
        have h229 := p013t (e16 f w) h24 h112
        have h178 := p132t (e6 f w) h71 h224
        branch (f 42576)
          (fun h33 => node1072 f w h33 h74 h123 h178 h229 h271)
          (fun h33 => node1073 f w h33 h154 h180 h187 h191 h229))
       (fun h51 => have h71 := p031t (e6 f w) h51 h224
        have h168 := p012t (e47 f w) h51 h75
        have h47 := p120f (e8 f w) h71 h187
        have h99 := p231f (e48 f w) h168 h203
        Bool.noConfusion (h99.symm.trans (p031t (e21 f w) h47 h271))))
    (fun h241 => branch (f 68004)
       (fun h271 => have h191 := p031f (e45 f w) h9 h271
        branch (f 76068)
          (fun h206 => node1077 f w h0 h9 h41 h74 h91 h148 h187 h191 h203 h206 h224 h241 h243 h255 h271 h276)
          (fun h206 => node1098 f w h0 h9 h41 h74 h91 h148 h187 h191 h203 h206 h224 h241 h255 h271 h276))
       (fun h271 => have h8 := p230t (e5 f w) h243 h271
        have h190 := p231t (e5 f w) h243 h271
        have h191 := p231t (e45 f w) h241 h271
        branch (f 76068)
          (fun h206 => node1108 f w h0 h8 h9 h41 h74 h91 h187 h190 h191 h203 h206 h224 h271)
          (fun h206 => node1115 f w h8 h9 h41 h74 h91 h148 h187 h190 h191 h203 h206 h224 h241 h243 h255 h271 h276)))

lemma node921 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) (h74 : f 169476 = true) (h203 : f 100644 = false) (h243 : f 25188 = true) (h255 : f 136356 = true) : False :=
  have h41 := p130t (e1 f w) h74 h243
  have h187 := p132t (e1 f w) h74 h243
  branch (f 21156)
    (fun h276 => have h91 := p031f (e2 f w) h41 h276
     have h148 := p032f (e2 f w) h41 h276
     have h9 := p130f (e3 f w) h203 h276
     have h224 := p132f (e3 f w) h203 h276
     branch (f 37476)
       (fun h241 => have h40 := p230f (e44 f w) h187 h241
        have h75 := p231f (e44 f w) h187 h241
        have h206 := p021f (e4 f w) h0 h241
        branch (f 68004)
          (fun h271 => node924 f w h0 h9 h40 h41 h74 h75 h91 h148 h187 h203 h206 h224 h241 h243 h271 h276)
          (fun h271 => node933 f w h40 h75 h148 h187 h203 h224 h243 h271 h276))
       (fun h241 => have h20 := p230t (e88 f w) h148 h241
        have h121 := p231t (e88 f w) h148 h241
        have h191 := p021t (e45 f w) h9 h241
        have h271 := p023t (e45 f w) h9 h241
        branch (f 76068)
          (fun h206 => node939 f w h0 h41 h121 h148 h187 h206 h224 h241 h243 h276)
          (fun h206 => node944 f w h0 h9 h20 h41 h74 h91 h121 h148 h187 h191 h203 h206 h224 h241 h243 h255 h271 h276)))
    (fun h276 => branch (f 165444)
       (fun h91 => have h148 := p012f (e2 f w) h41 h91
        branch (f 140388)
          (fun h224 => node963 f w h0 h41 h74 h91 h148 h187 h203 h224 h243 h255 h276)
          (fun h224 => node1016 f w h74 h91 h148 h187 h203 h224 h243 h276))
       (fun h91 => have h148 := p132t (e2 f w) h91 h276
        branch (f 140388)
          (fun h224 => node1042 f w h0 h41 h91 h148 h187 h203 h224 h243 h255 h276)
          (fun h224 => node1069 f w h0 h41 h74 h91 h148 h187 h203 h224 h243 h255 h276)))

lemma node1 (f : Nat → Bool) (w : Law f) (h0 : f 173376 = false) : False :=
  branch (f 25188)
    (fun h243 => have h203 := p021f (e0 f w) h0 h243
     have h255 := p023f (e0 f w) h0 h243
     branch (f 169476)
       (fun h74 => have h41 := p130f (e1 f w) h74 h243
        have h187 := p132f (e1 f w) h74 h243
        branch (f 21156)
          (fun h276 => node4 f w h0 h41 h74 h187 h203 h243 h255 h276)
          (fun h276 => node81 f w h0 h41 h74 h187 h203 h243 h255 h276))
       (fun h74 => branch (f 156816)
          (fun h41 => node103 f w h0 h41 h74 h203 h243 h255)
          (fun h41 => node166 f w h0 h41 h74 h203 h243 h255)))
    (fun h243 => branch (f 136356)
       (fun h255 => have h203 := p031f (e0 f w) h0 h255
        branch (f 169476)
          (fun h74 => node351 f w h0 h74 h203 h243 h255)
          (fun h74 => node596 f w h0 h74 h203 h243 h255))
       (fun h255 => have h203 := p231t (e0 f w) h243 h255
        branch (f 169476)
          (fun h74 => node718 f w h0 h74 h203 h243 h255)
          (fun h74 => node921 f w h0 h74 h203 h243 h255)))

end PlaneCertificate

open PlaneCertificate

theorem OMA.solution : OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1.H1 := by
  intro g
  by_contra bad
  let f := fun n => g (row n) == !(g (row 173376))
  have w : Law f := by
    intro a b c d h
    apply PlaneCertificate.count (fun i => g (lines a b c d i)) (!(g (row 173376)))
    exact fun t hb => bad ⟨lines a b c d, plane h, t, hb⟩
  have h0 : f 173376 = false := by unfold f; cases g (row 173376) <;> rfl
  exact node1 f w h0
