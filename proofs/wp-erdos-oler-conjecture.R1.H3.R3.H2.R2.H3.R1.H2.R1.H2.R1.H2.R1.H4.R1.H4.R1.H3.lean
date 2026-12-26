import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Erdős–Oler: the penalty excludes a triangle of three points of degree 7

Only the finite list of triangles is used. Every directed edge of a triangle gets a charge;
the two charges of an inner edge add up to something nonnegative, and the charge of a
boundary edge is paid by its length. The triangles away from the central one are bounded one
by one, the central triangle together with its three neighbours.

The estimates follow drdedge/erdos-oler-lean and Wang, Yue and Zeng, arXiv:2612.21789v1
(withdrawn). The finite form was prepared with AI assistance (Claude Code).
-/

namespace TriCharge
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
end TriCharge

namespace TriCharge
open Finset Real
section Main
variable {n : ℕ}
def SS (x y z u v t : Fin n) : Prop := 1 < #({u, v, t} ∩ {x, y, z} : Finset (Fin n))
instance (x y z u v t : Fin n) : Decidable (SS x y z u v t) := by unfold SS; infer_instance
lemma SS.rot {x y z u v t : Fin n} : SS x y z u v t ↔ SS x y z v t u := by
  unfold SS
  rw [show ({u, v, t} : Finset (Fin n)) = {v, t, u} by ext; simp; tauto]
lemma two_side {u v t x y z : Fin n} (h1 : u ≠ v) (h2 : v ≠ t) (h3 : t ≠ u) :
    SS x y z u v t ↔
      (u ∈ ({x, y, z} : Finset (Fin n)) ∧ v ∈ ({x, y, z} : Finset (Fin n))) ∨ (v ∈ ({x, y, z} : Finset (Fin n)) ∧ t ∈ ({x, y, z} : Finset (Fin n))) ∨ (t ∈ ({x, y, z} : Finset (Fin n)) ∧ u ∈ ({x, y, z} : Finset (Fin n))) := by
  unfold SS
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨a1, a2⟩ := Finset.mem_inter.mp ha
    obtain ⟨b1, b2⟩ := Finset.mem_inter.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at a1 b1
    rcases a1 with rfl | rfl | rfl <;> rcases b1 with rfl | rfl | rfl <;>
      first
        | exact (hab rfl).elim
        | exact Or.inl ⟨a2, b2⟩
        | exact Or.inl ⟨b2, a2⟩
        | exact Or.inr (Or.inl ⟨a2, b2⟩)
        | exact Or.inr (Or.inl ⟨b2, a2⟩)
        | exact Or.inr (Or.inr ⟨a2, b2⟩)
        | exact Or.inr (Or.inr ⟨b2, a2⟩)
  · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨u, mem_inter.mpr ⟨by simp, a⟩, v, mem_inter.mpr ⟨by simp, b⟩, h1⟩
    · exact ⟨v, mem_inter.mpr ⟨by simp, a⟩, t, mem_inter.mpr ⟨by simp, b⟩, h2⟩
    · exact ⟨t, mem_inter.mpr ⟨by simp, a⟩, u, mem_inter.mpr ⟨by simp, b⟩, h3⟩
variable (F : Finset (Fin n × Fin n × Fin n)) (d : Fin n → Fin n → ℝ)
  (g : Fin n → Fin n → Fin n → ℝ) (p : ℝ → ℝ → ℝ) (x y z : Fin n) (f : Fin n → ℝ)
def Pd (x y z : Fin n) : ℝ := p (d x y ^ 2) (g z x y)
noncomputable def Hd (x y : Fin n) : ℝ := 15 * min (d x y ^ 2 - 1) 1
def FS (x y z : Fin n) : ℝ := f x * (60 - g x y z) + f y * (60 - g y z x) + f z * (60 - g z x y)
/-- The charge of a directed edge. -/
noncomputable def CHG (u v t : Fin n) : ℝ :=
  if SS x y z u v t then
    (if u ∈ ({x, y, z} : Finset (Fin n)) ∧ v ∈ ({x, y, z} : Finset (Fin n)) then 0 else Pd d g p u v t)
  else (1 - max (f u + f v - 2 * f t) 0) * Hd d u v + Pd d g p u v t
/-- The four triangles with two corners among three given points. -/
lemma four_sum {a b e : Fin n} (Y : Fin n → Fin n → Fin n → ℝ) (hY : ∀ x y z, Y x y z = Y y z x)
    (hN : ∀ x y : Fin n, #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1)
    (hne : ∀ x y z, Gd F x y z → x ≠ y)
    (g1 : Gd F x y z) (g2 : Gd F y x a) (g3 : Gd F z y b) (g4 : Gd F x z e)
    (na : a ∉ ({x, y, z} : Finset (Fin n))) (nb : b ∉ ({x, y, z} : Finset (Fin n)))
    (ne : e ∉ ({x, y, z} : Finset (Fin n))) :
    ∑ t ∈ F with SS x y z t.1 t.2.1 t.2.2, Y t.1 t.2.1 t.2.2 =
      Y x y z + (Y y x a + (Y z y b + Y x z e)) := by
  classical
  have n1 := hne _ _ _ g1
  have n2 := hne _ _ _ g1.rot
  have n3 := hne _ _ _ g1.rot.rot
  let q : Fin 4 → Fin n × Fin n × Fin n := ![(x, y, z), (y, x, a), (z, y, b), (x, z, e)]
  have hq : ∀ i, Gd F (q i).1 (q i).2.1 (q i).2.2 := fun i => by
    fin_cases i; exacts [g1, g2, g3, g4]
  let T : Fin 4 → Fin n × Fin n × Fin n := fun i =>
    if ((q i).1, (q i).2.1, (q i).2.2) ∈ F then ((q i).1, (q i).2.1, (q i).2.2)
    else if ((q i).2.1, (q i).2.2, (q i).1) ∈ F then ((q i).2.1, (q i).2.2, (q i).1)
    else ((q i).2.2, (q i).1, (q i).2.1)
  have hT : ∀ i, T i ∈ F ∧ (T i = ((q i).1, (q i).2.1, (q i).2.2) ∨
      T i = ((q i).2.1, (q i).2.2, (q i).1) ∨ T i = ((q i).2.2, (q i).1, (q i).2.1)) := fun i => by
    simp only [T]
    split_ifs with h h'
    · exact ⟨h, Or.inl rfl⟩
    · exact ⟨h', Or.inr (Or.inl rfl)⟩
    · exact ⟨((hq i).resolve_left h).resolve_left h', Or.inr (Or.inr rfl)⟩
  have hYT : ∀ i, Y (T i).1 (T i).2.1 (T i).2.2 = Y (q i).1 (q i).2.1 (q i).2.2 := fun i => by
    rcases (hT i).2 with h | h | h <;> rw [h]
    · exact (hY _ _ _).symm
    · exact hY _ _ _
  have face : ∀ {t}, t ∈ F → t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := fun {t} ht =>
    have h : Gd F t.1 t.2.1 t.2.2 := Or.inl ht
    ⟨hne _ _ _ h, hne _ _ _ h.rot, hne _ _ _ h.rot.rot⟩
  have four : ∀ φ : Fin 4 → ℝ, ∑ i, φ i = φ 0 + (φ 1 + (φ 2 + φ 3)) := fun φ => by
    rw [Fin.sum_univ_four]; ring
  refine Eq.trans ?_ (four fun i => Y (q i).1 (q i).2.1 (q i).2.2)
  symm
  refine sum_nbij T (fun i _ => ?_) (fun i _ j _ h => ?_) (fun t ht => ?_) (fun i _ => (hYT i).symm)
  · refine mem_filter.mpr ⟨(hT i).1, ?_⟩
    have key : SS x y z (q i).1 (q i).2.1 (q i).2.2 := by
      have h := hq i
      rw [two_side (hne _ _ _ h) (hne _ _ _ h.rot) (hne _ _ _ h.rot.rot)]
      left
      fin_cases i <;> simp [q]
    rcases (hT i).2 with h | h | h <;> rw [h]
    · exact key
    · exact SS.rot.mp key
    · exact SS.rot.mpr key
  · have sets : ({(q i).1, (q i).2.1, (q i).2.2} : Finset (Fin n)) = {(q j).1, (q j).2.1, (q j).2.2} := by
      have e : ∀ i, ({(q i).1, (q i).2.1, (q i).2.2} : Finset (Fin n)) =
          {(T i).1, (T i).2.1, (T i).2.2} := fun i => by
        rcases (hT i).2 with h | h | h <;> rw [h] <;> ext <;> simp <;> tauto
      rw [e, e, h]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at na nb ne
    have hx := Finset.ext_iff.mp sets x
    have hy := Finset.ext_iff.mp sets y
    have hz := Finset.ext_iff.mp sets z
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [q] at hx hy hz; grind)
  · obtain ⟨hF, h⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h1, h2, h3⟩ := face hF
    rw [two_side h1 h2 h3] at h
    have key : ∀ u v, u ≠ v → u ∈ ({x, y, z} : Finset (Fin n)) → v ∈ ({x, y, z} : Finset (Fin n)) →
        (u, v) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] → t ∈ T '' (univ : Finset (Fin 4)) := by
      intro u v hu a1 a2 hm
      have go : ∀ i, (u, v) ∈ [((q i).1, (q i).2.1), ((q i).2.1, (q i).2.2), ((q i).2.2, (q i).1)] →
          t ∈ T '' (univ : Finset (Fin 4)) := fun i hi => by
        refine ⟨i, by simp, same hN (x := u) (y := v) (hT i).1 hF ?_ hm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
        rcases (hT i).2 with h | h | h <;> rw [h] <;> tauto
      simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2
      rcases a1 with rfl | rfl | rfl <;> rcases a2 with rfl | rfl | rfl
      · exact (hu rfl).elim
      · exact go 0 (by simp [q])
      · exact go 3 (by simp [q])
      · exact go 1 (by simp [q])
      · exact (hu rfl).elim
      · exact go 0 (by simp [q])
      · exact go 0 (by simp [q])
      · exact go 2 (by simp [q])
      · exact (hu rfl).elim
    rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact key _ _ h1 a1 a2 (by simp)
    · exact key _ _ h2 a1 a2 (by simp)
    · exact key _ _ h3 a1 a2 (by simp)
theorem core {m : ℕ} [NeZero m] (c : ZMod m → Fin n) (H : ℝ) {a b e : Fin n}
    (hs : ∀ x y, d x y = d y x) (h0 : ∀ x y, 0 ≤ d x y) (hx : ∀ x, d x x = 0)
    (edges : ∀ x y : Fin n,
      #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1 ∧
      #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} +
        #{i | y = c i ∧ x = c (i + 1)} =
      #{t ∈ F | (y, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} +
        #{i | x = c i ∧ y = c (i + 1)})
    (face : ∀ x y z, Gd F x y z →
      VV (d y z ^ 2) (d z x ^ 2) (d x y ^ 2) (g x y z) (g y z x) (g z x y))
    (one : ∀ i, 1 ≤ d (c i) (c (i + 1)))
    (link : ∀ i, d (c i) (c (i + 1)) - 1 ≤ 2 * (2 - √3) * H)
    (area : ∑ t ∈ F, BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2) +
      100 * ∑ i, (d (c i) (c (i + 1)) - 1) + 200 * (√3 - 1) * H < 200)
    (g1 : Gd F x y z) (g2 : Gd F y x a) (g3 : Gd F z y b) (g4 : Gd F x z e)
    (na : a ∉ ({x, y, z} : Finset (Fin n))) (nb : b ∉ ({x, y, z} : Finset (Fin n)))
    (ne : e ∉ ({x, y, z} : Finset (Fin n)))
    (tri : ∀ u v t, Gd F u v t → ¬ SS x y z u v t → f u + f v - 2 * f t ≤ 2 ∧
      ∀ r, Gd F v u r → if SS x y z v u r then f u + f v - 2 * f t ≤ 1 else
        f u + f v - f t - f r ≤ 1)
    (sum : 240 ≤ ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 + 140 * H)
    (bound : ∀ x y z, Gd F x y z → |Pd d g p x y z| ≤ 45 * min 1 (max (d x y ^ 2 - 2) 0))
    (ppair : ∀ x y z t, Gd F x y z → Gd F y x t → 0 ≤ Pd d g p x y z + Pd d g p y x t)
    (pface : ∀ x y z, Gd F x y z → f y + f z - 2 * f x ≤ 2 → f z + f x - 2 * f y ≤ 2 →
      f x + f y - 2 * f z ≤ 2 → FS g f x y z +
        ((1 - max (f x + f y - 2 * f z) 0) * Hd d x y + Pd d g p x y z) +
        ((1 - max (f y + f z - 2 * f x) 0) * Hd d y z + Pd d g p y z x) +
        ((1 - max (f z + f x - 2 * f y) 0) * Hd d z x + Pd d g p z x y) ≤
          BB (d x y ^ 2) (d y z ^ 2) (d z x ^ 2))
    (patch : FS g f x y z + (FS g f y x a + Pd d g p x a y + Pd d g p a y x) +
      (FS g f z y b + Pd d g p y b z + Pd d g p b z y) +
      (FS g f x z e + Pd d g p z e x + Pd d g p e x z) ≤
      BB (d x y ^ 2) (d y z ^ 2) (d z x ^ 2) + BB (d y x ^ 2) (d x a ^ 2) (d a y ^ 2) +
        BB (d z y ^ 2) (d y b ^ 2) (d b z ^ 2) + BB (d x z ^ 2) (d z e ^ 2) (d e x ^ 2) + 40) :
    False := by
  classical
  have hN := fun x y => (edges x y).1
  have d1 : ∀ x y z, Gd F x y z → 1 ≤ d x y := fun x y z h => by
    have := (face x y z h).2.2.1.1
    have := h0 x y
    nlinarith
  have hne : ∀ x y z, Gd F x y z → x ≠ y := by
    rintro x y z h rfl
    have := d1 _ _ _ h
    rw [hx] at this; linarith
  have hHs : ∀ x y, Hd d x y = Hd d y x := fun x y => by unfold Hd; rw [hs]
  have hP : ∀ x y z, Gd F x y z → 0 ≤ Hd d x y ∧
      -(100 * (d x y - 1)) ≤ Pd d g p x y z - Hd d x y := fun x y z h =>
    pay (d1 x y z h) (bound x y z h)
  have inS : ∀ {u v t}, Gd F u v t → u ∈ ({x, y, z} : Finset (Fin n)) →
      v ∈ ({x, y, z} : Finset (Fin n)) → SS x y z u v t := fun {u v t} h h1 h2 => by
    rw [two_side (hne _ _ _ h) (hne _ _ _ h.rot) (hne _ _ _ h.rot.rot)]
    exact Or.inl ⟨h1, h2⟩
  have half : ∀ u v t r, Gd F u v t → Gd F v u r → SS x y z v u r → ¬ SS x y z u v t →
      0 ≤ CHG d g p x y z f u v t + CHG d g p x y z f v u r := by
    intro u v t r h h' h1 h2
    have hp := ppair _ _ _ _ h h'
    have hh := (hP _ _ _ h).1
    have q := (tri u v t h h2).2 r h'
    rw [if_pos h1] at q
    unfold CHG
    rw [if_neg h2, if_pos h1, if_neg fun k => h2 (inS h k.2 k.1)]
    have : max (f u + f v - 2 * f t) 0 ≤ 1 := max_le q zero_le_one
    have := mul_nonneg (sub_nonneg.mpr this) hh
    linarith
  have c1 : ∀ u v t r, Gd F u v t → Gd F v u r →
      0 ≤ CHG d g p x y z f u v t + CHG d g p x y z f v u r := by
    intro u v t r h h'
    have hp := ppair _ _ _ _ h h'
    by_cases h1 : SS x y z u v t <;> by_cases h2 : SS x y z v u r
    · unfold CHG
      rw [if_pos h1, if_pos h2]
      by_cases k : u ∈ ({x, y, z} : Finset (Fin n)) ∧ v ∈ ({x, y, z} : Finset (Fin n))
      · rw [if_pos k, if_pos k.symm, add_zero]
      · rw [if_neg k, if_neg fun k' => k k'.symm]; exact hp
    · rw [add_comm]; exact half _ _ _ _ h' h h1 h2
    · exact half _ _ _ _ h h' h2 h1
    · have q := tri u v t h h1
      have q' := (tri v u r h' h2).1
      have w := q.2 r h'
      have qq := q.1
      rw [if_neg h2] at w
      have hh := (hP _ _ _ h).1
      unfold CHG
      rw [if_neg h1, if_neg h2, hHs v u]
      have : max (f u + f v - 2 * f t) 0 + max (f v + f u - 2 * f r) 0 ≤ 2 := by
        rcases max_cases (f u + f v - 2 * f t) 0 with ⟨q, -⟩ | ⟨q, -⟩ <;>
        rcases max_cases (f v + f u - 2 * f r) 0 with ⟨q', -⟩ | ⟨q', -⟩ <;> rw [q, q'] <;>
        linarith [qq]
      have := mul_nonneg (sub_nonneg.mpr this) hh
      linarith
  have c2 : ∀ u v t, Gd F u v t → -(100 * (d u v - 1)) ≤ CHG d g p x y z f u v t := by
    intro u v t h
    obtain ⟨a, b⟩ := hP _ _ _ h
    have := d1 _ _ _ h
    unfold CHG
    split_ifs with h1 h2 <;> try linarith
    have q : max (f u + f v - 2 * f t) 0 ≤ 2 := max_le (tri u v t h h1).1 (by norm_num)
    have := mul_nonneg (sub_nonneg.mpr q) a
    linarith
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
  have d1' : ∀ i, 0 ≤ 100 * (d (c i) (c (i + 1)) - 1) := fun i => by linarith [one i]
  have paid := pairing c (CHG d g p x y z f) (fun x y => 100 * (d x y - 1)) hN hne d1' c1
    (fun x y z h _ => c2 x y z h) hb
  rw [← Finset.mul_sum, ← dart_sum (CHG d g p x y z f) hN hne] at paid
  have total : ∑ t ∈ F, (FS g f t.1 t.2.1 t.2.2 + CHG d g p x y z f t.1 t.2.1 t.2.2 +
      CHG d g p x y z f t.2.1 t.2.2 t.1 + CHG d g p x y z f t.2.2 t.1 t.2.1 -
      BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2)) ≤ 40 := by
    rw [← sum_filter_add_sum_filter_not F fun t => SS x y z t.1 t.2.1 t.2.2]
    rw [four_sum F x y z (fun u v t => FS g f u v t + CHG d g p x y z f u v t +
      CHG d g p x y z f v t u + CHG d g p x y z f t u v -
      BB (d u v ^ 2) (d v t ^ 2) (d t u ^ 2)) (fun u v t => by
        rw [BB_rot (d u v ^ 2)]
        unfold FS; ring) hN hne g1 g2 g3 g4 na nb ne]
    have rest : ∑ t ∈ F with ¬ SS x y z t.1 t.2.1 t.2.2,
        (FS g f t.1 t.2.1 t.2.2 + CHG d g p x y z f t.1 t.2.1 t.2.2 +
        CHG d g p x y z f t.2.1 t.2.2 t.1 + CHG d g p x y z f t.2.2 t.1 t.2.1 -
        BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2)) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht => ?_
      obtain ⟨ht, a⟩ := mem_filter.mp ht
      have h : Gd F t.1 t.2.1 t.2.2 := Or.inl ht
      have a' := fun k => a (SS.rot.mpr k)
      have a'' := fun k => a' (SS.rot.mpr k)
      have := pface _ _ _ h (tri _ _ _ h.rot a').1 (tri _ _ _ h.rot.rot a'').1 (tri _ _ _ h a).1
      unfold CHG
      rw [if_neg a, if_neg a', if_neg a'']
      linarith
    have mx : x ∈ ({x, y, z} : Finset (Fin n)) := by simp
    have my : y ∈ ({x, y, z} : Finset (Fin n)) := by simp
    have mz : z ∈ ({x, y, z} : Finset (Fin n)) := by simp
    have zero : ∀ {u v t}, Gd F u v t → u ∈ ({x, y, z} : Finset (Fin n)) →
        v ∈ ({x, y, z} : Finset (Fin n)) → CHG d g p x y z f u v t = 0 := fun h h1 h2 => by
      unfold CHG; rw [if_pos (inS h h1 h2), if_pos ⟨h1, h2⟩]
    have ear : ∀ {u v t}, Gd F u v t → u ∈ ({x, y, z} : Finset (Fin n)) →
        v ∈ ({x, y, z} : Finset (Fin n)) → t ∉ ({x, y, z} : Finset (Fin n)) →
        CHG d g p x y z f v t u = Pd d g p v t u ∧ CHG d g p x y z f t u v = Pd d g p t u v :=
      fun h h1 h2 h3 => by
        have s1 := SS.rot.mp (inS h h1 h2)
        have s2 := SS.rot.mp s1
        unfold CHG
        rw [if_pos s1, if_pos s2, if_neg fun k => h3 k.2, if_neg fun k => h3 k.1]
        exact ⟨rfl, rfl⟩
    rw [zero g1 mx my, zero g1.rot my mz, zero g1.rot.rot mz mx, zero g2 my mx, zero g3 mz my,
      zero g4 mx mz, (ear g2 my mx na).1, (ear g2 my mx na).2, (ear g3 mz my nb).1,
      (ear g3 mz my nb).2, (ear g4 mx mz ne).1, (ear g4 mx mz ne).2]
    linarith
  have e : ∑ t ∈ F, (FS g f t.1 t.2.1 t.2.2 + CHG d g p x y z f t.1 t.2.1 t.2.2 +
      CHG d g p x y z f t.2.1 t.2.2 t.1 + CHG d g p x y z f t.2.2 t.1 t.2.1 -
      BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2)) =
      ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 + ∑ t ∈ F, (CHG d g p x y z f t.1 t.2.1 t.2.2 +
        CHG d g p x y z f t.2.1 t.2.2 t.1 + CHG d g p x y z f t.2.2 t.1 t.2.1) -
        ∑ t ∈ F, BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e] at total
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 ≤ √3 := Real.sqrt_nonneg 3
  have l3 : 1.732 ≤ √3 := by nlinarith
  have u3 : √3 ≤ 1.7321 := by nlinarith
  have H0 : 0 ≤ H := by
    have a := link 0
    have b := d1' 0
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith
end Main
end TriCharge
open TriCharge Finset Real in
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro m n _ q c F g H N M G d L V B ⟨edges, face, pair, lk, area⟩
    ⟨x, y, z, a, b, e, f, g1, g2, g3, g4, f1, f2, f3, f4, f5, f6, flat, sum⟩ ⟨p, cert⟩
  have hs : ∀ x y, d x y = d y x := fun x y => dist_comm _ _
  have h0 : ∀ x y, 0 ≤ d x y := fun x y => dist_nonneg
  have face' : ∀ x y z, Gd F x y z →
    VV (d y z ^ 2) (d z x ^ 2) (d x y ^ 2) (g x y z) (g y z x) (g z x y) := face
  have out : ∀ v, f v = 0 → v ∉ ({x, y, z} : Finset (Fin n)) := fun v hv hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · rw [f1] at hv; norm_num at hv
    · rw [f2] at hv; norm_num at hv
    · rw [f3] at hv; norm_num at hv
  refine core F d g p x y z f c H hs h0 (fun x => dist_self _) edges face' (fun i => (lk i).1)
    (fun i => (lk i).2) area g1 g2 g3 g4 (out _ f4) (out _ f5) (out _ f6) flat sum
    (fun x y z h => (cert _ _ _ _ _ _ (face' _ _ _ h).rot.rot).1)
    (fun x y z t h h' => ?_) (fun x y z h a1 a2 a3 => ?_) ?_
  · have w := face' _ _ _ h'
    rw [hs y x] at w
    have := (cert _ _ _ _ _ _ (face' _ _ _ h).rot.rot).2.1 _ _ _ _ _ w (pair _ _ _ _ h h')
    unfold Pd
    rwa [hs y x]
  · have := (cert _ _ _ _ _ _ (face' _ _ _ h)).2.2.1 _ _ _ a1 a2 a3
    rw [BB_rot]
    change _ ≤ BB _ _ _ at this
    unfold FS Pd Hd
    linarith
  · have v1 := face' _ _ _ g1
    have v2 := face' _ _ _ g2
    have v3 := face' _ _ _ g3
    have v4 := face' _ _ _ g4
    have r1 : Gd F y z x := Gd.rot g1
    have r2 : Gd F z x y := Gd.rot r1
    have p1 : g x y z + g b z y ≤ 180 := pair _ _ _ _ r1 g3
    have p2 : g y z x + g e x z ≤ 180 := pair _ _ _ _ r2 g4
    have p3 : g z x y + g a y x ≤ 180 := pair _ _ _ _ g1 g2
    have s1 := v1.2.2.2
    have s2 := v2.2.2.2
    have s3 := v3.2.2.2
    have s4 := v4.2.2.2
    rw [hs z y] at v3
    rw [hs x z] at v4
    rw [hs y x] at v2
    have key := (cert _ _ _ _ _ _ v1).2.2.2 _ _ _ ⟨_, _, _, _, _, v3, p1, rfl⟩
      ⟨_, _, _, _, _, v4, p2, rfl⟩ ⟨_, _, _, _, _, v2, p3, rfl⟩
    change _ - BB _ _ _ + (_ - BB _ _ _) + (_ - BB _ _ _) ≤ BB _ _ _ + 40 at key
    have b0 := BB_rot (d x y ^ 2) (d y z ^ 2) (d z x ^ 2)
    have b1 := BB_rot (d y z ^ 2) (d y b ^ 2) (d b z ^ 2)
    have b2 := BB_rot (d z x ^ 2) (d z e ^ 2) (d e x ^ 2)
    have b3 := BB_rot (d x y ^ 2) (d x a ^ 2) (d a y ^ 2)
    unfold FS Pd
    rw [f1, f2, f3, f4, f5, f6, hs z y, hs x z, hs y x]
    linarith
