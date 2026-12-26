import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Excluding two points of degree seven and two of degree five from the penalty

A test function that is flat enough gives every directed edge of the triangulation a
charge. Charges on the two sides of an edge cancel, an edge on the boundary pays for
its own, and the charges in a triangle are at most its excess area. This bounds the
test function. For a zigzag of four triangles, the values next to the zigzag are
chosen from its angles, and the total contradicts the area bound.

The estimates follow drdedge/erdos-oler-lean and Wang, Yue and Zeng, arXiv:2612.21789v1
(withdrawn). The finite form was prepared with AI assistance (Claude Code).
-/

namespace ZigCharge
open Finset

section Darts
variable {n : ℕ}

def Gd (F : Finset (Fin n × Fin n × Fin n)) (x y z : Fin n) : Prop :=
  (x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F

lemma Gd.rot {F : Finset (Fin n × Fin n × Fin n)} {x y z : Fin n} (h : Gd F x y z) :
    Gd F y z x := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

variable {F : Finset (Fin n × Fin n × Fin n)}
  (hN : ∀ x y : Fin n, #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1)
  (hne : ∀ x y z, Gd F x y z → x ≠ y)

include hN in
lemma same {x y : Fin n} {t t' : Fin n × Fin n × Fin n} (h : t ∈ F) (h' : t' ∈ F)
    (e : (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
    (e' : (x, y) ∈ [(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)]) : t = t' :=
  Finset.card_le_one.mp (hN x y) _ (mem_filter.mpr ⟨h, e⟩) _ (mem_filter.mpr ⟨h', e'⟩)

include hN hne in
lemma uniq {x y z z' : Fin n} (h : Gd F x y z) (h' : Gd F x y z') : z = z' := by
  have a := hne _ _ _ h
  have b := hne _ _ _ h.rot
  have c := hne _ _ _ h.rot.rot
  rcases h with h | h | h <;> rcases h' with h' | h' | h' <;>
    have e := same hN (x := x) (y := y) h h' (by simp) (by simp) <;>
    simp only [Prod.mk.injEq] at e <;> grind

/-- A sum over the directed edges, each with the third corner of its triangle. -/
lemma dart_sum (φ : Fin n → Fin n → Fin n → ℝ) [DecidablePred fun e : Fin n × Fin n × Fin n =>
      Gd F e.1 e.2.1 e.2.2]
    (hN : ∀ x y : Fin n, #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1)
    (hne : ∀ x y z, Gd F x y z → x ≠ y) :
    ∑ t ∈ F, (φ t.1 t.2.1 t.2.2 + φ t.2.1 t.2.2 t.1 + φ t.2.2 t.1 t.2.1) =
      ∑ e ∈ univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2),
        φ e.1 e.2.1 e.2.2 := by
  classical
  let r : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.1, t.2.2, t.1)
  let r' : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.2, t.1, t.2.1)
  have ir : Function.Injective r := fun a b h => by
    simp only [r, Prod.mk.injEq] at h; exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
  have ir' : Function.Injective r' := fun a b h => by
    simp only [r', Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
  have d1 : Disjoint F (F.image r) := by
    rw [Finset.disjoint_left]
    rintro t h h'
    obtain ⟨⟨a, b, c⟩, hs, rfl⟩ := mem_image.mp h'
    have e := same hN (x := a) (y := b) hs h (by simp) (by simp [r])
    simp only [r, Prod.mk.injEq] at e
    exact hne a b c (Or.inl hs) e.1
  have d2 : Disjoint (F ∪ F.image r) (F.image r') := by
    rw [Finset.disjoint_left]
    rintro t h h'
    obtain ⟨⟨a, b, c⟩, hs, rfl⟩ := mem_image.mp h'
    rcases mem_union.mp h with h | h
    · have e := same hN (x := a) (y := b) hs h (by simp) (by simp [r'])
      simp only [r', Prod.mk.injEq] at e
      exact hne a b c (Or.inl hs) e.2.1.symm
    · obtain ⟨⟨a', b', c'⟩, hs', e'⟩ := mem_image.mp h
      simp only [r, r', Prod.mk.injEq] at e'
      have e := same hN (x := a) (y := b) hs hs' (by simp) (by simp [e'.2.1, e'.2.2])
      simp only [Prod.mk.injEq] at e
      exact hne a b c (Or.inl hs) (e.1.trans e'.2.2)
  have hu : univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2) =
      (F ∪ F.image r) ∪ F.image r' := by
    ext ⟨x, y, z⟩
    rw [mem_filter]
    simp only [mem_univ, true_and, mem_union, mem_image, r, r', Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨_, _, _, h, rfl, rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨_, _, _, h, rfl, rfl, rfl⟩)
    · rintro ((h | ⟨a, b, c, h, rfl, rfl, rfl⟩) | ⟨a, b, c, h, rfl, rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  rw [hu, sum_union d2, sum_union d1, sum_image ir.injOn, sum_image ir'.injOn, sum_add_distrib,
    sum_add_distrib]

/-- Charges that cancel along inner edges are paid by the boundary. -/
theorem pairing {m : ℕ} [NeZero m] (c : ZMod m → Fin n) (φ : Fin n → Fin n → Fin n → ℝ)
    (l : Fin n → Fin n → ℝ) [DecidablePred fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2]
    (hN : ∀ x y : Fin n, #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1)
    (hne : ∀ x y z, Gd F x y z → x ≠ y)
    (hl : ∀ i, 0 ≤ l (c i) (c (i + 1)))
    (h1 : ∀ x y z t, Gd F x y z → Gd F y x t → 0 ≤ φ x y z + φ y x t)
    (h2 : ∀ x y z, Gd F x y z → (∀ t, ¬ Gd F y x t) → -l x y ≤ φ x y z)
    (hb : ∀ x y z, Gd F x y z → (∀ t, ¬ Gd F y x t) → ∃ i, x = c i ∧ y = c (i + 1)) :
    -∑ i, l (c i) (c (i + 1)) ≤
      ∑ e ∈ univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2),
        φ e.1 e.2.1 e.2.2 := by
  classical
  set D := univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2) with hD
  have mD : ∀ {e}, e ∈ D ↔ Gd F e.1 e.2.1 e.2.2 := by simp [hD]
  let o : Fin n → Fin n → Fin n := fun x y => if h : ∃ t, Gd F x y t then h.choose else x
  have ho : ∀ {x y t}, Gd F x y t → o x y = t := fun {x y t} h => by
    have h' : ∃ t, Gd F x y t := ⟨t, h⟩
    simp only [o, dif_pos h']
    exact uniq hN hne h'.choose_spec h
  let P : Fin n × Fin n × Fin n → Prop := fun e => ∃ t, Gd F e.2.1 e.1 t
  let R : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun e => (e.2.1, e.1, o e.2.1 e.1)
  have hR : ∀ e ∈ D.filter P, R e ∈ D.filter P := fun e he => by
    obtain ⟨he, t, ht⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mD.mpr ?_, e.2.2, mD.mp he⟩
    change Gd F e.2.1 e.1 (o e.2.1 e.1)
    rwa [ho ht]
  have hRR : ∀ e ∈ D.filter P, R (R e) = e := fun e he => by
    have := ho (mD.mp (mem_filter.mp he).1)
    change (e.1, e.2.1, o e.1 e.2.1) = e
    rw [this]
  have s1 : 0 ≤ ∑ e ∈ D.filter P, φ e.1 e.2.1 e.2.2 := by
    have h := Finset.sum_nbij' (s := D.filter P) (t := D.filter P) (f := fun e => φ e.1 e.2.1 e.2.2)
      (g := fun e => φ (R e).1 (R e).2.1 (R e).2.2) R R hR hR hRR hRR
      (fun e he => by rw [hRR e he])
    have h' : 0 ≤ ∑ e ∈ D.filter P, (φ e.1 e.2.1 e.2.2 + φ (R e).1 (R e).2.1 (R e).2.2) :=
      sum_nonneg fun e he => h1 _ _ _ _ (mD.mp (mem_filter.mp he).1)
        (mD.mp (mem_filter.mp (hR e he)).1)
    rw [sum_add_distrib] at h'
    linarith
  let I : Fin n × Fin n × Fin n → ZMod m := fun e =>
    if h : ∃ i, e.1 = c i ∧ e.2.1 = c (i + 1) then h.choose else 0
  have hI : ∀ e ∈ D.filter (¬ P ·), e.1 = c (I e) ∧ e.2.1 = c (I e + 1) := fun e he => by
    obtain ⟨he, hp⟩ := mem_filter.mp he
    have h := hb _ _ _ (mD.mp he) fun t ht => hp ⟨t, ht⟩
    simp only [I, dif_pos h]
    exact h.choose_spec
  have s2 : -∑ i, l (c i) (c (i + 1)) ≤ ∑ e ∈ D.filter (¬ P ·), φ e.1 e.2.1 e.2.2 := by
    have inj : Set.InjOn I (D.filter (¬ P ·) : Set (Fin n × Fin n × Fin n)) := by
      intro e he e' he' h
      have a := hI e he
      have b := hI e' he'
      have x1 : e.1 = e'.1 := by rw [a.1, b.1, h]
      have x2 : e.2.1 = e'.2.1 := by rw [a.2, b.2, h]
      have g1 := mD.mp (mem_filter.mp (mem_coe.mp he)).1
      have g2 := mD.mp (mem_filter.mp (mem_coe.mp he')).1
      rw [← x1, ← x2] at g2
      exact Prod.ext x1 (Prod.ext x2 (uniq hN hne g1 g2))
    have h := sum_image (f := fun i => l (c i) (c (i + 1))) inj
    have h' : ∑ i ∈ (D.filter (¬ P ·)).image I, l (c i) (c (i + 1)) ≤
        ∑ i, l (c i) (c (i + 1)) := sum_le_univ_sum_of_nonneg hl
    have h'' : ∑ e ∈ D.filter (¬ P ·), -φ e.1 e.2.1 e.2.2 ≤
        ∑ e ∈ D.filter (¬ P ·), l (c (I e)) (c (I e + 1)) := sum_le_sum fun e he => by
      obtain ⟨a, b⟩ := hI e he
      rw [← a, ← b]
      have := h2 _ _ _ (mD.mp (mem_filter.mp he).1) fun t ht => (mem_filter.mp he).2 ⟨t, ht⟩
      linarith
    rw [sum_neg_distrib] at h''
    linarith
  rw [← sum_filter_add_sum_filter_not D P]
  linarith

end Darts

section Estimates
open Real
def LL (x y z a : ℝ) : Prop :=
  1 ≤ x ∧ 0 < a ∧ x = y + z - 2 * √(y * z) * cos (a * π / 180) ∧ x < 4 * sin (a * π / 180) ^ 2
def VV (x y z a b d : ℝ) : Prop := LL x y z a ∧ LL y z x b ∧ LL z x y d ∧ a + b + d = 180
noncomputable def BB (x y z : ℝ) : ℝ := 100 * (√(4 * y * z - (y + z - x) ^ 2) / √3 - 1)
lemma LL.swap {x y z a : ℝ} (h : LL x y z a) : LL x z y a := by
  unfold LL at *; rw [mul_comm z y, add_comm z y]; exact h
lemma VV.rot {x y z a b d : ℝ} (h : VV x y z a b d) : VV y z x b d a :=
  ⟨h.2.1, h.2.2.1, h.1, by linarith [h.2.2.2]⟩
lemma VV.swap {x y z a b d : ℝ} (h : VV x y z a b d) : VV y x z b a d :=
  ⟨h.2.1.swap, h.1.swap, h.2.2.1.swap, by linarith [h.2.2.2]⟩
lemma BB_rot (x y z : ℝ) : BB x y z = BB y z x := by unfold BB; congr 4; ring
lemma BB_swap (x y z : ℝ) : BB x y z = BB y x z := by unfold BB; congr 4; ring
/-- A long boundary edge pays for its charge. -/
lemma pay {d p : ℝ} (hd : 1 ≤ d) (hp : |p| ≤ 45 * min 1 (max (d ^ 2 - 2) 0)) :
    0 ≤ 15 * min (d ^ 2 - 1) 1 ∧ -(100 * (d - 1)) ≤ p - 15 * min (d ^ 2 - 1) 1 := by
  have h := (abs_le.mp hp).1
  constructor
  · have : 0 ≤ min (d ^ 2 - 1) 1 := le_min (by nlinarith) zero_le_one
    linarith
  · rcases le_total (d ^ 2) 2 with h2 | h2
    · rw [max_eq_right (by linarith), min_eq_right (by norm_num)] at h
      have := min_le_left (d ^ 2 - 1) 1
      nlinarith
    · have h1 : 7 / 5 ≤ d := by nlinarith
      have := min_le_right (d ^ 2 - 1) 1
      rw [max_eq_left (by linarith)] at h
      rcases le_total (d ^ 2) 3 with h3 | h3
      · have := min_le_right 1 (d ^ 2 - 2)
        have : d ≤ 9 / 5 := by nlinarith
        nlinarith
      · have := min_le_left 1 (d ^ 2 - 2)
        have : 17 / 10 ≤ d := by nlinarith
        linarith
end Estimates
end ZigCharge

namespace ZigCharge
open Finset Real
section Main
variable {n : ℕ} (F : Finset (Fin n × Fin n × Fin n)) (d : Fin n → Fin n → ℝ)
  (g : Fin n → Fin n → Fin n → ℝ) (p : ℝ → ℝ → ℝ) (f : Fin n → ℝ)
def Pd (x y z : Fin n) : ℝ := p (d x y ^ 2) (g z x y)
noncomputable def Hd (x y : Fin n) : ℝ := 15 * min (d x y ^ 2 - 1) 1
def FS (x y z : Fin n) : ℝ := f x * (60 - g x y z) + f y * (60 - g y z x) + f z * (60 - g z x y)
/-- The usual charge of a directed edge. -/
noncomputable def CH (x y z : Fin n) : ℝ :=
  (1 - max (f x + f y - 2 * f z) 0) * Hd d x y + Pd d g p x y z
/-- The finite configuration with its angles. -/
structure Conf {m : ℕ} [NeZero m] (c : ZMod m → Fin n) (H : ℝ) : Prop where
  hs : ∀ x y, d x y = d y x
  h0 : ∀ x y, 0 ≤ d x y
  hx : ∀ x, d x x = 0
  edges : ∀ x y : Fin n,
      #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1 ∧
      #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} +
        #{i | y = c i ∧ x = c (i + 1)} =
      #{t ∈ F | (y, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} +
        #{i | x = c i ∧ y = c (i + 1)}
  face : ∀ x y z, Gd F x y z →
      VV (d y z ^ 2) (d z x ^ 2) (d x y ^ 2) (g x y z) (g y z x) (g z x y)
  pair : ∀ x y z t, Gd F x y z → Gd F y x t → g z x y + g t y x ≤ 180
  one : ∀ i, 1 ≤ d (c i) (c (i + 1))
  link : ∀ i, d (c i) (c (i + 1)) - 1 ≤ 2 * (2 - √3) * H
  area : ∑ t ∈ F, BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2) +
      100 * ∑ i, (d (c i) (c (i + 1)) - 1) + 200 * (√3 - 1) * H < 200
def PairEst : Prop := ∀ u v z m n e : ℝ, VV u v z m n e → ∀ b d D : ℝ,
  ((∃ x y a, VV x y z a b d ∧ d + e ≤ 180 ∧ D = BB x y z - p x a + 15 * min (x - 1) 1) ∨
    b = 60 ∧ d = 120 ∧ D = 110 * (√z - 1)) →
  5 / 3 * (e - 60) + (if min d e > 60 then 2 / 3 else 0) * (b + m - 120) + p v n + p u m ≤
    D + BB u v z
/-- The properties of the penalty. -/
structure Pen : Prop where
  bound : ∀ u v z m n e : ℝ, VV u v z m n e → |p u m| ≤ 45 * min 1 (max (u - 2) 0)
  ppair : ∀ u v z m n e : ℝ, VV u v z m n e → ∀ r t f g h, VV r t u f g h → m + h ≤ 180 →
    0 ≤ p u m + p u h
  pface : ∀ u v z m n e : ℝ, VV u v z m n e → ∀ i j k : ℝ, j + k - 2 * i ≤ 2 →
    k + i - 2 * j ≤ 2 → i + j - 2 * k ≤ 2 →
    (i * (60 - m) + (1 - max (j + k - 2 * i) 0) * (15 * min (u - 1) 1) + p u m) +
    (j * (60 - n) + (1 - max (k + i - 2 * j) 0) * (15 * min (v - 1) 1) + p v n) +
    (k * (60 - e) + (1 - max (i + j - 2 * k) 0) * (15 * min (z - 1) 1) + p z e) ≤ BB u v z
  est : PairEst p
variable {F d g p f} {m : ℕ} [NeZero m] {c : ZMod m → Fin n} {H : ℝ}
lemma Conf.hN (K : Conf F d g c H) (x y : Fin n) :
    #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1 := (K.edges x y).1
lemma Conf.d1 (K : Conf F d g c H) {x y z : Fin n} (h : Gd F x y z) : 1 ≤ d x y := by
  have := (K.face x y z h).2.2.1.1
  have := K.h0 x y
  nlinarith
lemma Conf.hne (K : Conf F d g c H) (x y z : Fin n) (h : Gd F x y z) : x ≠ y := by
  rintro rfl
  have := K.d1 h
  rw [K.hx] at this; linarith
lemma Conf.hHs (K : Conf F d g c H) (x y : Fin n) : Hd d x y = Hd d y x := by unfold Hd; rw [K.hs]
lemma Conf.hP (K : Conf F d g c H) (P : Pen p) {x y z : Fin n} (h : Gd F x y z) : 0 ≤ Hd d x y ∧
    -(100 * (d x y - 1)) ≤ Pd d g p x y z - Hd d x y :=
  pay (K.d1 h) (P.bound _ _ _ _ _ _ (K.face _ _ _ h).rot.rot)
lemma Conf.pp (K : Conf F d g c H) (P : Pen p) {x y z t : Fin n} (h : Gd F x y z)
    (h' : Gd F y x t) : 0 ≤ Pd d g p x y z + Pd d g p y x t := by
  have w := K.face _ _ _ h'
  rw [K.hs y x] at w
  have := P.ppair _ _ _ _ _ _ (K.face _ _ _ h).rot.rot _ _ _ _ _ w (K.pair _ _ _ _ h h')
  unfold Pd
  rwa [K.hs y x]
lemma Conf.pf (K : Conf F d g c H) (P : Pen p) {x y z : Fin n} (h : Gd F x y z)
    (a1 : f y + f z - 2 * f x ≤ 2) (a2 : f z + f x - 2 * f y ≤ 2) (a3 : f x + f y - 2 * f z ≤ 2) :
    FS g f x y z + CH d g p f x y z + CH d g p f y z x + CH d g p f z x y ≤
      BB (d x y ^ 2) (d y z ^ 2) (d z x ^ 2) := by
  have := P.pface _ _ _ _ _ _ (K.face _ _ _ h) _ _ _ a1 a2 a3
  rw [BB_rot]
  unfold FS CH Pd Hd
  linarith
/-- Charges that cancel and are paid by the boundary bound the test function. -/
theorem Conf.core (K : Conf F d g c H) (C : Fin n → Fin n → Fin n → ℝ) (R : ℝ)
    (c1 : ∀ x y z t, Gd F x y z → Gd F y x t → 0 ≤ C x y z + C y x t)
    (c2 : ∀ x y z, Gd F x y z → -(100 * (d x y - 1)) ≤ C x y z)
    (total : ∑ t ∈ F, (FS g f t.1 t.2.1 t.2.2 + C t.1 t.2.1 t.2.2 +
      C t.2.1 t.2.2 t.1 + C t.2.2 t.1 t.2.1 -
      BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2)) ≤ R) :
    ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 + 140 * H < 200 + R := by
  classical
  have hN := K.hN
  have hne := K.hne
  have edges := K.edges
  have hb : ∀ x y z, Gd F x y z → (∀ t, ¬ Gd F y x t) → ∃ i, x = c i ∧ y = c (i + 1) := by
    intro x y z h h'
    have a : 0 < #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} := by
      rw [Finset.card_pos]
      rcases h with h | h | h
      · exact ⟨_, mem_filter.mpr ⟨h, by simp⟩⟩
      · exact ⟨_, mem_filter.mpr ⟨h, by simp⟩⟩
      · exact ⟨_, mem_filter.mpr ⟨h, by simp⟩⟩
    have b : #{t ∈ F | (y, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b, e⟩ ht hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h' _ (Or.inl ht)
      · exact h' _ (Or.inr (Or.inr ht))
      · exact h' _ (Or.inr (Or.inl ht))
    have e := (edges x y).2
    rw [b] at e
    have : 0 < #{i | x = c i ∧ y = c (i + 1)} := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp this
    exact ⟨i, (mem_filter.mp hi).2⟩
  have d1' : ∀ i, 0 ≤ 100 * (d (c i) (c (i + 1)) - 1) := fun i => by linarith [K.one i]
  have paid : - (100 * ∑ i, (d (c i) (c (i + 1)) - 1)) ≤
      ∑ e ∈ univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2),
        C e.1 e.2.1 e.2.2 := by
    have := pairing c C (fun x y => 100 * (d x y - 1)) hN hne d1' c1
      (fun x y z h _ => c2 x y z h) hb
    rwa [← Finset.mul_sum] at this
  rw [← dart_sum C hN hne] at paid
  have e : ∑ t ∈ F, (FS g f t.1 t.2.1 t.2.2 + C t.1 t.2.1 t.2.2 +
      C t.2.1 t.2.2 t.1 + C t.2.2 t.1 t.2.1 -
      BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2)) =
      ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 + ∑ t ∈ F, (C t.1 t.2.1 t.2.2 +
        C t.2.1 t.2.2 t.1 + C t.2.2 t.1 t.2.1) -
        ∑ t ∈ F, BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e] at total
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 ≤ √3 := Real.sqrt_nonneg 3
  have l3 : 1.732 ≤ √3 := by nlinarith
  have u3 : √3 ≤ 1.7321 := by nlinarith
  have H0 : 0 ≤ H := by
    have a := K.link 0
    have b := d1' 0
    by_contra hc
    push Not at hc
    nlinarith
  have := K.area
  nlinarith
/-- The bound for a test function, up to the edges on which it is steep. -/
theorem budget (K : Conf F d g c H) (P : Pen p) (hf : ∀ x y z, Gd F x y z → f x + f y - 2 * f z ≤ 2) :
    ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 + 140 * H < 200 + 15 * ({q : Fin n × Fin n | ∃ z t,
      Gd F q.1 q.2 z ∧ Gd F q.2 q.1 t ∧ 1 < f q.1 + f q.2 - f z - f t}.ncard : ℝ) := by
  classical
  set V : Set (Fin n × Fin n) := {q : Fin n × Fin n | ∃ z t,
      Gd F q.1 q.2 z ∧ Gd F q.2 q.1 t ∧ 1 < f q.1 + f q.2 - f z - f t} with hV
  let I : Fin n → Fin n → Fin n → ℝ := fun x y _ => if (x, y) ∈ V then 15 else 0
  have i0 : ∀ x y z, 0 ≤ I x y z := fun x y z => by simp only [I]; split_ifs <;> norm_num
  have hh : ∀ x y z, Gd F x y z → 0 ≤ Hd d x y ∧ Hd d x y ≤ 15 := fun x y z h =>
    ⟨(K.hP P h).1, by unfold Hd; linarith [min_le_right (d x y ^ 2 - 1) 1]⟩
  refine K.core (fun x y z => CH d g p f x y z + I x y z) _ (fun x y z t h h' => ?_)
    (fun x y z h => ?_) ?_
  · have a := hh _ _ _ h
    have q1 := hf _ _ _ h
    have q2 := hf _ _ _ h'
    have hp := K.pp P h h'
    have m1 : max (f x + f y - 2 * f z) 0 ≤ 2 := max_le q1 (by norm_num)
    have m2 : max (f y + f x - 2 * f t) 0 ≤ 2 := max_le q2 (by norm_num)
    unfold CH
    rw [K.hHs y x]
    by_cases hv : 1 < f x + f y - f z - f t
    · have v1 : (x, y) ∈ V := ⟨z, t, h, h', hv⟩
      have v2 : (y, x) ∈ V := ⟨t, z, h', h, by linarith⟩
      simp only [I, if_pos v1, if_pos v2]
      nlinarith
    · have : max (f x + f y - 2 * f z) 0 + max (f y + f x - 2 * f t) 0 ≤ 2 := by
        rcases max_cases (f x + f y - 2 * f z) 0 with ⟨q, -⟩ | ⟨q, -⟩ <;>
        rcases max_cases (f y + f x - 2 * f t) 0 with ⟨q', -⟩ | ⟨q', -⟩ <;> rw [q, q'] <;>
        linarith
      have := mul_nonneg (sub_nonneg.mpr this) a.1
      have := i0 x y z
      have := i0 y x t
      linarith
  · obtain ⟨a, b⟩ := K.hP P h
    have q : max (f x + f y - 2 * f z) 0 ≤ 2 := max_le (hf _ _ _ h) (by norm_num)
    have := mul_nonneg (sub_nonneg.mpr q) a
    have := i0 x y z
    unfold CH
    linarith
  · have e : ∑ t ∈ F, (I t.1 t.2.1 t.2.2 + I t.2.1 t.2.2 t.1 + I t.2.2 t.1 t.2.1) ≤
        15 * (V.ncard : ℝ) := by
      rw [dart_sum I K.hN K.hne, ← Finset.sum_filter_add_sum_filter_not _
        (fun e : Fin n × Fin n × Fin n => (e.1, e.2.1) ∈ V)]
      rw [Finset.sum_congr rfl (g := fun _ => (15 : ℝ)) fun e he => if_pos (mem_filter.mp he).2,
        Finset.sum_eq_zero (s := Finset.filter (fun e : Fin n × Fin n × Fin n =>
          ¬ (e.1, e.2.1) ∈ V) _) fun e he => if_neg (mem_filter.mp he).2, sum_const, nsmul_eq_mul,
        add_zero, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Nat.cast_le.mpr ?_
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (t := V) (fun e : Fin n × Fin n × Fin n => (e.1, e.2.1)) (fun e he => ?_)
        (fun e he e' he' h => ?_) (Set.toFinite V)
      · exact (mem_filter.mp (mem_coe.mp he)).2
      · have g1 := (mem_filter.mp (mem_filter.mp (mem_coe.mp he)).1).2
        have g2 := (mem_filter.mp (mem_filter.mp (mem_coe.mp he')).1).2
        simp only [Prod.mk.injEq] at h
        rw [← h.1, ← h.2] at g2
        exact Prod.ext h.1 (Prod.ext h.2 (uniq K.hN K.hne g1 g2))
    refine le_trans ?_ e
    refine Finset.sum_le_sum fun t ht => ?_
    have h : Gd F t.1 t.2.1 t.2.2 := Or.inl ht
    have := K.pf P (f := f) h (hf _ _ _ h.rot) (hf _ _ _ h.rot.rot) (hf _ _ _ h)
    linarith
noncomputable def pick (a b : ℝ) : ℝ := if min a b > 60 then 1 else 5 / 3
lemma pick_or (a b : ℝ) : pick a b = 1 ∨ pick a b = 5 / 3 := by unfold pick; split_ifs <;> simp
/-- The estimate for two triangles with a common side. -/
lemma bwd (K : Conf F d g c H) (P : Pen p) {X a b e : Fin n} (h : Gd F X a b) (h' : Gd F X b e)
    (fX : f X = 5 / 3) (fa : f a = 5 / 3) (fb : f b = pick (g a b X) (g e X b)) (fe : f e = 0) :
    FS g f X a b + FS g f X b e + Pd d g p a b X - Hd d a b + Pd d g p b e X + Pd d g p e X b ≤
      BB (d X a ^ 2) (d a b ^ 2) (d b X ^ 2) + BB (d X b ^ 2) (d b e ^ 2) (d e X ^ 2) := by
  have face := K.face
  have hs := K.hs
  have pair := K.pair
  have est := P.est
  have v1 := face _ _ _ h
  have v2 := face _ _ _ h'
  have s1 := v1.2.2.2
  have s2 := v2.2.2.2
  rw [hs b X] at v1
  have k := est _ _ _ _ _ _ v2.swap _ _ _ (Or.inl ⟨_, _, _, v1.rot.swap.rot.rot,
    by linarith [pair _ _ _ _ h' h.rot.rot], rfl⟩)
  have b1 : BB (d a b ^ 2) (d X a ^ 2) (d X b ^ 2) = BB (d X a ^ 2) (d a b ^ 2) (d X b ^ 2) :=
    BB_swap _ _ _
  have b2 : BB (d e X ^ 2) (d b e ^ 2) (d X b ^ 2) = BB (d X b ^ 2) (d b e ^ 2) (d e X ^ 2) := by
    rw [BB_swap, ← BB_rot]
  rw [b1, b2] at k
  unfold FS Pd Hd
  rw [fX, fa, fb, fe]
  unfold pick
  rw [hs b X]
  split_ifs at k ⊢ <;> linarith
/-- The directed edges of the zigzag, each with its triangle. -/
def zig (X Y U A W B : Fin n) : List (Fin n × Fin n × Fin n) :=
  [(X, Y, U), (Y, U, X), (U, X, Y), (X, U, A), (U, A, X), (A, X, U),
    (Y, X, W), (X, W, Y), (W, Y, X), (Y, W, B), (W, B, Y), (B, Y, W)]
set_option maxHeartbeats 2000000 in
/-- A zigzag of four triangles is impossible. -/
theorem zigzag (K : Conf F d g c H) (P : Pen p) {X Y U A W B : Fin n}
    (nd : [X, Y, U, A, W, B].Nodup) (h1 : Gd F X Y U) (h2 : Gd F X U A) (h3 : Gd F Y X W)
    (h4 : Gd F Y W B) (sum : 200 ≤ ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 + 140 * H)
    (fX : f X = 5 / 3) (fY : f Y = 5 / 3) (fU : f U = pick (g Y U X) (g A X U)) (fA : f A = 0)
    (fW : f W = pick (g X W Y) (g B Y W)) (fB : f B = 0)
    (tri : ∀ x y z t, Gd F x y z → (x, y, z) ∉ zig X Y U A W B → f x + f y - 2 * f z ≤ 2 ∧
      (Gd F y x t → (y, x, t) ∉ zig X Y U A W B → f x + f y - f z - f t ≤ 1) ∧
      (Gd F y x t → (y, x, t) ∈ zig X Y U A W B →
        f x + f y - 2 * f z ≤ if (y, x) ∈ [(Y, U), (X, W)] then 0 else 1)) : False := by
  classical
  have hN := K.hN
  have hne := K.hne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at nd
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := nd
  have un := @uniq n F hN hne
  let C : Fin n → Fin n → Fin n → ℝ := fun x y z =>
    if (x, y, z) ∈ zig X Y U A W B then
      if (x, y) ∈ [(X, Y), (Y, X), (X, U), (U, X), (Y, W), (W, Y)] then 0
      else Pd d g p x y z - if (x, y) ∈ [(Y, U), (X, W)] then Hd d x y else 0
    else CH d g p f x y z
  have zr : ∀ {x y z}, (x, y, z) ∈ zig X Y U A W B → (y, z, x) ∈ zig X Y U A W B := by
    intro x y z h
    simp only [zig, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [zig]
  have half : ∀ x y z t, Gd F x y z → Gd F y x t → (x, y, z) ∉ zig X Y U A W B →
      (y, x, t) ∈ zig X Y U A W B → 0 ≤ C x y z + C y x t := by
    intro x y z t h h' a b
    have q := (tri x y z t h a).2.2 h' b
    have hp := K.pp P h h'
    have hh := (K.hP P h).1
    have ni : (y, x) ∉ [(X, Y), (Y, X), (X, U), (U, X), (Y, W), (W, Y)] := by
      intro hm
      apply a
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [un h h3]; simp [zig]
      · rw [un h h1]; simp [zig]
      · rw [un h h1.rot.rot]; simp [zig]
      · rw [un h h2]; simp [zig]
      · rw [un h h3.rot.rot]; simp [zig]
      · rw [un h h4]; simp [zig]
    simp only [C, if_neg a, if_pos b, if_neg ni]
    unfold CH
    rw [K.hHs y x]
    split_ifs at q ⊢
    · rw [max_eq_right q]; linarith
    · have : max (f x + f y - 2 * f z) 0 ≤ 1 := max_le q zero_le_one
      have := mul_nonneg (sub_nonneg.mpr this) hh
      linarith
  have key := K.core (f := f) C 0 (fun x y z t h h' => ?_) (fun x y z h => ?_) ?_
  · linarith
  · by_cases a : (x, y, z) ∈ zig X Y U A W B
    · by_cases b : (y, x, t) ∈ zig X Y U A W B
      · have i1 : (x, y) ∈ [(X, Y), (Y, X), (X, U), (U, X), (Y, W), (W, Y)] ∧
            (y, x) ∈ [(X, Y), (Y, X), (X, U), (U, X), (Y, W), (W, Y)] := by
          simp only [zig, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at a
          rcases a with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          first
          | (constructor <;> simp; done)
          | (exfalso; simp [zig, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, Ne.symm n1,
              Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7, Ne.symm n8,
              Ne.symm n9, Ne.symm n10, Ne.symm n11, Ne.symm n12, Ne.symm n13, Ne.symm n14,
              Ne.symm n15] at b)
        simp only [C, if_pos a, if_pos b, if_pos i1.1, if_pos i1.2, add_zero, le_refl]
      · rw [add_comm]; exact half y x t z h' h b a
    · by_cases b : (y, x, t) ∈ zig X Y U A W B
      · exact half x y z t h h' a b
      · have q1 := (tri x y z t h a).1
        have q2 := (tri y x t z h' b).1
        have q3 := (tri x y z t h a).2.1 h' b
        have hp := K.pp P h h'
        have hh := (K.hP P h).1
        simp only [C, if_neg a, if_neg b]
        unfold CH
        rw [K.hHs y x]
        have : max (f x + f y - 2 * f z) 0 + max (f y + f x - 2 * f t) 0 ≤ 2 := by
          rcases max_cases (f x + f y - 2 * f z) 0 with ⟨q, -⟩ | ⟨q, -⟩ <;>
          rcases max_cases (f y + f x - 2 * f t) 0 with ⟨q', -⟩ | ⟨q', -⟩ <;> rw [q, q'] <;>
          linarith
        have := mul_nonneg (sub_nonneg.mpr this) hh
        linarith
  · obtain ⟨a, b⟩ := K.hP P h
    have := K.d1 h
    simp only [C]
    split_ifs with h5 h6 h7
    · linarith
    · linarith
    · linarith
    · have q : max (f x + f y - 2 * f z) 0 ≤ 2 := max_le (tri x y z z h h5).1 (by norm_num)
      have := mul_nonneg (sub_nonneg.mpr q) a
      unfold CH
      linarith
  · let Z : Fin n → Fin n → Fin n → ℝ := fun x y z =>
      FS g f x y z + C x y z + C y z x + C z x y - BB (d x y ^ 2) (d y z ^ 2) (d z x ^ 2)
    have Zr : ∀ x y z, Z x y z = Z y z x := fun x y z => by
      simp only [Z]; rw [BB_rot (d x y ^ 2)]; unfold FS; ring
    have rep : ∀ {x y z}, Gd F x y z → ∃ t ∈ F, (t = (x, y, z) ∨ t = (y, z, x) ∨ t = (z, x, y)) ∧
        Z t.1 t.2.1 t.2.2 = Z x y z := by
      rintro x y z (h | h | h)
      · exact ⟨_, h, Or.inl rfl, rfl⟩
      · exact ⟨_, h, Or.inr (Or.inl rfl), (Zr _ _ _).symm⟩
      · exact ⟨_, h, Or.inr (Or.inr rfl), Zr _ _ _⟩
    obtain ⟨t1, m1, e1, z1⟩ := rep h1
    obtain ⟨t2, m2, e2, z2⟩ := rep h2
    obtain ⟨t3, m3, e3, z3⟩ := rep h3
    obtain ⟨t4, m4, e4, z4⟩ := rep h4
    have d12 : t1 ≠ t2 := by rintro rfl; grind
    have d13 : t1 ≠ t3 := by rintro rfl; grind
    have d14 : t1 ≠ t4 := by rintro rfl; grind
    have d23 : t2 ≠ t3 := by rintro rfl; grind
    have d24 : t2 ≠ t4 := by rintro rfl; grind
    have d34 : t3 ≠ t4 := by rintro rfl; grind
    have sub : ({t1, t2, t3, t4} : Finset _) ⊆ F := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    change ∑ t ∈ F, Z t.1 t.2.1 t.2.2 ≤ 0
    rw [← Finset.sum_sdiff sub, Finset.sum_insert (by simp [d12, d13, d14]),
      Finset.sum_insert (by simp [d23, d24]), Finset.sum_insert (by simp [d34]),
      Finset.sum_singleton, z1, z2, z3, z4]
    have rest : ∑ t ∈ F \ {t1, t2, t3, t4}, Z t.1 t.2.1 t.2.2 ≤ 0 := by
      refine Finset.sum_nonpos fun t ht => ?_
      obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
      simp only [mem_insert, mem_singleton, not_or] at hn
      have h : Gd F t.1 t.2.1 t.2.2 := Or.inl ht
      have a : (t.1, t.2.1, t.2.2) ∉ zig X Y U A W B := by
        have sm : ∀ {x y : Fin n} {t' : Fin n × Fin n × Fin n}, t' ∈ F →
            (x, y) ∈ [(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)] →
            (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] → t = t' :=
          fun h h1 h2 => same hN ht h h2 h1
        intro hm
        have aux : ∀ {x y z : Fin n} {t' : Fin n × Fin n × Fin n}, t' ∈ F →
            (t' = (x, y, z) ∨ t' = (y, z, x) ∨ t' = (z, x, y)) →
            (t = (x, y, z) ∨ t = (y, z, x) ∨ t = (z, x, y)) → t = t' := by
          intro x y z t' h k k'
          refine sm (x := x) (y := y) h ?_ ?_
          · rcases k with rfl | rfl | rfl <;> simp
          · rcases k' with e | e | e <;> rw [e] <;> simp
        simp only [zig, List.mem_cons, List.not_mem_nil, or_false] at hm
        have k1 := fun k => hn.1 (aux m1 e1 k)
        have k2 := fun k => hn.2.1 (aux m2 e2 k)
        have k3 := fun k => hn.2.2.1 (aux m3 e3 k)
        have k4 := fun k => hn.2.2.2 (aux m4 e4 k)
        rcases hm with e | e | e | e | e | e | e | e | e | e | e | e
        · exact k1 (Or.inl e)
        · exact k1 (Or.inr (Or.inl e))
        · exact k1 (Or.inr (Or.inr e))
        · exact k2 (Or.inl e)
        · exact k2 (Or.inr (Or.inl e))
        · exact k2 (Or.inr (Or.inr e))
        · exact k3 (Or.inl e)
        · exact k3 (Or.inr (Or.inl e))
        · exact k3 (Or.inr (Or.inr e))
        · exact k4 (Or.inl e)
        · exact k4 (Or.inr (Or.inl e))
        · exact k4 (Or.inr (Or.inr e))
      have a' : (t.2.1, t.2.2, t.1) ∉ zig X Y U A W B := fun h => a (zr (zr h))
      have a'' : (t.2.2, t.1, t.2.1) ∉ zig X Y U A W B := fun h => a (zr h)
      have := K.pf P (f := f) h (tri _ _ _ t.1 h.rot a').1 (tri _ _ _ t.1 h.rot.rot a'').1
        (tri _ _ _ t.1 h a).1
      simp only [Z, C, if_neg a, if_neg a', if_neg a'']
      linarith
    have b1 := bwd K P h1 h2 fX fY fU fA
    have b2 := bwd K P h3 h4 fY fX fW fB
    have m1 : n ≠ n ∨ True := Or.inr trivial
    have k1 : C X Y U = 0 := by simp [C, zig]
    have k2 : C Y U X = Pd d g p Y U X - Hd d Y U := by
      simp [C, zig, Ne.symm n1, Ne.symm n2, Ne.symm n6, n1, n2, n6, n10, n11, n12, n8, n4, n7]
    have k3 : C U X Y = 0 := by simp [C, zig]
    have k4 : C X U A = 0 := by simp [C, zig]
    have k5 : C U A X = Pd d g p U A X := by
      simp [C, zig, Ne.symm n1, Ne.symm n2, Ne.symm n6, Ne.symm n3, Ne.symm n7, n1, n2, n6, n10,
        n11, n12, n13, n14]
    have k6 : C A X U = Pd d g p A X U := by
      simp [C, zig, Ne.symm n1, Ne.symm n2, Ne.symm n6, Ne.symm n3, Ne.symm n7, Ne.symm n10, n1,
        n2, n6, n10, n11, n12, n13, n14]
    have k7 : C Y X W = 0 := by simp [C, zig]
    have k8 : C X W Y = Pd d g p X W Y - Hd d X W := by
      simp [C, zig, Ne.symm n1, Ne.symm n2, Ne.symm n6, Ne.symm n4, Ne.symm n8, Ne.symm n11, n1,
        n2, n4, n8, n11]
    have k9 : C W Y X = 0 := by simp [C, zig]
    have k10 : C Y W B = 0 := by simp [C, zig]
    have k11 : C W B Y = Pd d g p W B Y := by
      simp [C, zig, Ne.symm n4, Ne.symm n5, Ne.symm n8, Ne.symm n9, Ne.symm n11, Ne.symm n12, n4,
        n5, n8, n9, n15]
    have k12 : C B Y W = Pd d g p B Y W := by
      simp [C, zig, Ne.symm n4, Ne.symm n5, Ne.symm n8, Ne.symm n9, Ne.symm n11, Ne.symm n12,
        Ne.symm n15, n4, n5, n8, n9, n15]
    simp only [Z, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12]
    linarith
end Main
end ZigCharge

namespace ZigCharge
open Finset Real
/-- Reversing the orientation. -/
lemma Conf.mirror {n m : ℕ} [NeZero m] {F : Finset (Fin n × Fin n × Fin n)} {d : Fin n → Fin n → ℝ}
    {g : Fin n → Fin n → Fin n → ℝ} {c : ZMod m → Fin n} {H : ℝ} (K : Conf F d g c H) :
    ∃ F' : Finset (Fin n × Fin n × Fin n), (∀ x y z, Gd F' x y z ↔ Gd F y x z) ∧
      Conf F' d (fun x y z => g x z y) (fun i => c (-i)) H ∧
      ∀ f, ∑ t ∈ F', FS (fun x y z => g x z y) f t.1 t.2.1 t.2.2 = ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 := by
  classical
  let r : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.1, t.1, t.2.2)
  have ir : Function.Injective r := fun a b h => by
    simp only [r, Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
  have mr : ∀ x y z, (x, y, z) ∈ F.image r ↔ (y, x, z) ∈ F := fun x y z => by
    rw [mem_image]
    constructor
    · rintro ⟨⟨a, b, e⟩, h, q⟩
      simp only [r, Prod.mk.injEq] at q
      obtain ⟨rfl, rfl, rfl⟩ := q
      exact h
    · exact fun h => ⟨_, h, rfl⟩
  have G : ∀ x y z, Gd (F.image r) x y z ↔ Gd F y x z := fun x y z => by
    unfold Gd; rw [mr, mr, mr]; tauto
  have cN : ∀ x y : Fin n,
      #{t ∈ F.image r | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} =
      #{t ∈ F | (y, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} := fun x y => by
    rw [filter_image, card_image_of_injective _ ir]
    congr 1
    refine filter_congr fun t _ => ?_
    simp only [r, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    tauto
  have cM : ∀ x y : Fin n, #{i : ZMod m | x = c (-i) ∧ y = c (-(i + 1))} =
      #{i : ZMod m | y = c i ∧ x = c (i + 1)} := fun x y => by
    refine card_nbij' (fun i => -(i + 1)) (fun i => -(i + 1)) ?_ ?_ ?_ ?_
    · intro i hi
      have h := (mem_filter.mp (mem_coe.mp hi)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h.2, ?_⟩)
      rw [h.1]; congr 1; ring
    · intro i hi
      have h := (mem_filter.mp (mem_coe.mp hi)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
      · rw [h.2]; congr 1; ring
      · rw [h.1]; congr 1; ring
    · intro i _; ring
    · intro i _; ring
  have sh : ∀ φ : ZMod m → ℝ, ∑ i, φ (-(i + 1)) = ∑ i, φ i := fun φ =>
    Equiv.sum_comp ((Equiv.addRight (1 : ZMod m)).trans (Equiv.neg _)) φ
  have lk : ∀ i : ZMod m, d (c (-i)) (c (-(i + 1))) = d (c (-(i + 1))) (c (-(i + 1) + 1)) := fun i => by
    rw [K.hs]; congr 2; ring
  refine ⟨F.image r, G, ⟨K.hs, K.h0, K.hx, fun x y => ?_, fun x y z h => ?_, fun x y z t h h' => ?_,
    fun i => ?_, fun i => ?_, ?_⟩, fun f => ?_⟩
  · have h1 := (K.edges y x)
    rw [cN, cN, cM, cM]
    exact ⟨h1.1, by omega⟩
  · have := (K.face _ _ _ ((G _ _ _).mp h)).swap
    rw [K.hs x z, K.hs z y, K.hs y x] at this
    exact this
  · have := K.pair _ _ _ _ ((G _ _ _).mp h) ((G _ _ _).mp h')
    exact this
  · rw [lk]; exact K.one _
  · rw [lk]; exact K.link _
  · have := K.area
    rw [sum_image ir.injOn]
    have e : ∑ i : ZMod m, (d (c (-i)) (c (-(i + 1))) - 1) = ∑ i, (d (c i) (c (i + 1)) - 1) := by
      rw [← sh fun i => d (c i) (c (i + 1)) - 1]
      exact sum_congr rfl fun i _ => by rw [lk]
    have e2 : ∑ t ∈ F, BB (d (r t).1 (r t).2.1 ^ 2) (d (r t).2.1 (r t).2.2 ^ 2)
        (d (r t).2.2 (r t).1 ^ 2) =
        ∑ t ∈ F, BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2) :=
      sum_congr rfl fun t _ => by
        change BB (d t.2.1 t.1 ^ 2) (d t.1 t.2.2 ^ 2) (d t.2.2 t.2.1 ^ 2) = _
        rw [K.hs t.2.1 t.1, K.hs t.1 t.2.2, K.hs t.2.2 t.2.1, BB_rot, BB_swap, ← BB_rot]
    rw [e, e2]
    exact this
  · rw [sum_image ir.injOn]
    exact sum_congr rfl fun t _ => by simp only [FS, r]; ring
end ZigCharge
set_option maxHeartbeats 1600000 in
open ZigCharge Finset Real in
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro m n _ q c F g H N M G d L V B S ⟨edges, face, pair, lk, area⟩ ⟨p, cert⟩
  have K : Conf F d g c H := ⟨fun x y => dist_comm _ _, fun x y => dist_nonneg, fun x => dist_self _,
    edges, face, pair, fun i => (lk i).1, fun i => (lk i).2, area⟩
  have P : Pen p := ⟨fun u v z m n e h => (cert u v z m n e h).1,
    fun u v z m n e h => (cert u v z m n e h).2.1, fun u v z m n e h => (cert u v z m n e h).2.2.1,
    fun u v z m n e h => (cert u v z m n e h).2.2.2⟩
  refine ⟨fun f hf => budget K P hf, ?_⟩
  intro X Y U A W B K' ⟨hK, nd, h1, h2, h3, h4⟩ fam
  have two : ∀ (F' : Finset (Fin n × Fin n × Fin n)) (g' : Fin n → Fin n → Fin n → ℝ)
      (c' : ZMod m → Fin n), Conf F' d g' c' H → (∀ x y z, Gd F' x y z ↔ K' x y z) →
      (∀ f, ∑ t ∈ F', FS g' f t.1 t.2.1 t.2.2 = ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2) → False := by
    intro F' g' c' K0 hG hS
    obtain ⟨f, sum, fX, fY, fU, fA, fW, fB, tri⟩ := fam
      ![pick (g' Y U X) (g' A X U), pick (g' X W Y) (g' B Y W)] (fun i => by
        fin_cases i <;> exact pick_or _ _)
    have E : ∀ x y z, ((x, y, z) ∉ zig X Y U A W B) ↔ ∀ s ∈ [(X, Y, U), (X, U, A), (Y, X, W), (Y, W, B)],
        (x, y, z) ≠ s ∧ (y, z, x) ≠ s ∧ (z, x, y) ≠ s := by
      intro x y z
      constructor
      · intro h s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;>
        exact ⟨fun e => h (by cases e; simp [zig]), fun e => h (by cases e; simp [zig]),
          fun e => h (by cases e; simp [zig])⟩
      · intro h hm
        have k1 := h (X, Y, U) (by simp)
        have k2 := h (X, U, A) (by simp)
        have k3 := h (Y, X, W) (by simp)
        have k4 := h (Y, W, B) (by simp)
        clear h
        simp only [zig, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with e | e | e | e | e | e | e | e | e | e | e | e
        · exact k1.1 e
        · exact k1.2.2 (by cases e; rfl)
        · exact k1.2.1 (by cases e; rfl)
        · exact k2.1 e
        · exact k2.2.2 (by cases e; rfl)
        · exact k2.2.1 (by cases e; rfl)
        · exact k3.1 e
        · exact k3.2.2 (by cases e; rfl)
        · exact k3.2.1 (by cases e; rfl)
        · exact k4.1 e
        · exact k4.2.2 (by cases e; rfl)
        · exact k4.2.1 (by cases e; rfl)
    refine zigzag (f := f) K0 P nd ((hG _ _ _).mpr h1) ((hG _ _ _).mpr h2) ((hG _ _ _).mpr h3)
      ((hG _ _ _).mpr h4) ?_ fX fY fU fA fW fB fun x y z t h hz => ?_
    · rw [hS]; exact sum
    · have k := tri x y z t ⟨(hG _ _ _).mp h, (E _ _ _).mp hz⟩
      refine ⟨k.1, fun h' hz' => k.2.1 ⟨(hG _ _ _).mp h', (E _ _ _).mp hz'⟩, fun h' hz' =>
        k.2.2 ((hG _ _ _).mp h') fun e => (E _ _ _).mpr e.2 hz'⟩
  rcases hK with rfl | rfl
  · exact two F g c K (fun x y z => Iff.rfl) fun f => rfl
  · obtain ⟨F', hG, K1, hS⟩ := K.mirror
    exact two F' _ _ K1 hG hS
