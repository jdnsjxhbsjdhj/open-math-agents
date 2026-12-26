import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
A large valid set would have a center with at least nine arrows.
-/

-- Credit: @bigdegenenergy
-- Adapted from Robert Renneson, with proofs developed by GPT-6.3 Astra.
-- https://github.com/sidequestbob/fonollosa-minimum-modulus
-- SPDX-License-Identifier: Apache-2.0

namespace OddExchangeDensity

-- Adapted from FormalLayers.Linear.lean
section
namespace FormalLayers

open Finset
variable {R : Type}

noncomputable section
open Classical


def unitRow (r : R) : R → ℝ := fun i => if r = i then 1 else 0



def Supported (f : (R → ℝ) → ℝ) : Prop :=
  ∃ S : Finset R, ∀ T : Finset R, S ⊆ T → ∀ w : R → ℝ,
    f w = ∑ r ∈ T, w r * f (unitRow r)

theorem Supported.zero : Supported (fun _ : R → ℝ => (0 : ℝ)) := by
  exact ⟨∅, by simp⟩

theorem Supported.add {f g : (R → ℝ) → ℝ} (hf : Supported f) (hg : Supported g) :
    Supported (fun w => f w + g w) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun T h w => ?_⟩
  simp only [mul_add, sum_add_distrib]
  exact congrArg₂ (· + ·) (hs T (subset_trans subset_union_left h) w)
    (ht T (subset_trans subset_union_right h) w)

theorem Supported.sum {ι : Type} (s : List ι) (f : ι → (R → ℝ) → ℝ)
    (hf : ∀ i, Supported (f i)) :
    Supported (fun w => (s.map fun i => f i w).sum) := by
  induction s with
  | nil => exact Supported.zero
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf i).add ih

end


structure Term (R : Type) where
  row : R
  numerator : ℤ
  denominator : ℕ := 1

abbrev Col (R : Type) := List (Term R)

def floorTerm (w : R → ℤ) (t : Term R) : ℤ :=
  (t.numerator * w t.row) / (t.denominator : ℤ)

def floorCol (w : R → ℤ) : Col R → ℤ
  | [] => 0
  | t :: ts => floorTerm w t + floorCol w ts

end FormalLayers
end

-- Adapted from FormalLayers.Blocks.lean
section
namespace FormalLayers

def quad {α : Type} [Ring α] (c b a y : α) : α := c + b*y + a*(y*(y-1))

def quadBound (c b a : ℤ) (stop : ℕ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then c
  else
    let k := (2*a-1-b) / (2*a)
    if 0 ≤ a ∧ b+2*a*(k-1) ≤ 0 ∧ 0 ≤ b+2*a*k then quad c b a k
    else c + min 0 b*stop + min 0 a*(stop*stop)

variable {R V : Type}


inductive Block (R V : Type) where
  | scalar (var : V) (column : Col R)
  | run (start count : ℕ) (var : ℕ → V) (constant linear quadratic : Col R)

def Block.lower (w : R → ℤ) : Block R V → ℤ
  | .scalar _ c => min 0 (floorCol w c)
  | .run start count _ c b a =>
    count * min 0 (quadBound (floorCol w c) (floorCol w b) (floorCol w a) (start+count))

end FormalLayers
end

-- Adapted from FormalLayers.Profile.lean
section
namespace FormalLayers


def pairs (n : ℕ) : ℕ := n*(n-1)/2

inductive Limit where
  | separation | twos | threes | mass | slope | proper | properSep | endpoint | joint
  deriving Repr

inductive Row where
  | total | helpers | orderThree
  | cap (m j : ℤ) (kind : Limit)
  | rank (t r : ℕ)
  | siblings | domain
  | triangle | isolated | last (j : ℕ)
  | five | six | together
  | small | noneSix | oneSix | excludeFive | pathMin | pathMax | four | three
  | opposite (s : ℕ) | middle
  | support (s : ℕ) | plain (s : ℕ) | triple (s : ℕ)
  | moment (s i : ℕ)
  | vacant (s x : ℕ) | growth (s : ℕ) | uses (s : ℕ)
  | complement (k : ℕ) | deletion (k : ℕ)
  | tail7x | tail7y | tail10a | tail10b | tail10c | tail12
  deriving Repr

def Row.eqn : Row → Bool
  | .total | .helpers | .rank .. | .plain .. | .triple .. | .moment .. | .uses .. => true
  | _ => false

abbrev C := Col Row
def e (row : Row) (num : ℤ) (den : ℕ := 1) : Term Row := ⟨row, num, den⟩

def incidences (n : ℕ) (i4 i5 i6 : ℤ) : C :=
  let d : ℤ := pairs n
  let six := d*i6
  [e .five i5, e .six i6] ++
  (if n ≤ 13 then [e .together (6*i5+5*i6)] else []) ++
  (if n ≤ 9 then [e .noneSix i6] else []) ++
  (if n ≤ 14 then [e .oneSix i6] else []) ++
  (if n ≤ 12 then [e .excludeFive i5, e .excludeFive (5*↑(n/5)*i6) 6] else []) ++
  (if 10 ≤ n ∧ n ≤ 12 then
    [e .pathMin (↑(12-n)*six) 6, e .pathMax (-2*six) 6] else []) ++
  (if n = 10 then
    [e .four (d*i4), e .four (8*six) 6, e .three (27*six) 6,
     e .tail10a (4*six) (6*2^n), e .tail10b (10*six) (6*2^n),
     e .tail10c (8*six) (6*2^n)] else []) ++
  (if n = 12 then [e .tail12 (36*six) (6*2^n)] else [])


def massAllowed (m j : ℤ) (t r : ℕ) : Prop :=
  r ≥ 2 ∧ (t ≠ 0 ∨ (j ≠ -2 ∧ r ≥ j.toNat ∧ ¬(m = 0 ∧ j = 1)))

instance (m j : ℤ) (t r : ℕ) : Decidable (massAllowed m j t r) := by
  unfold massAllowed
  infer_instance

end FormalLayers
end

-- Adapted from Research.lean
section
namespace Research

namespace Modulus
open Finset

def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}

end Modulus
end Research
end

-- Adapted from ExchangePacking.lean
section
namespace Research.Modulus
open Finset


theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  classical
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]


theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {v w : Multiset (ZMod N)} (hvA : v ≤ A.val) (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = v.card) (hs : w.sum = v.sum) : w = v := by
  classical
  let rest := A.val-v
  have ht : v+rest=A.val := by rw [add_comm]; exact tsub_add_cancel_of_le hvA
  have hin : ∀ x ∈ w+rest, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hw _ hx
    · exact Multiset.mem_of_le (Multiset.sub_le_self ..) hx
  apply add_right_cancel (b:=rest)
  rw [ht]
  apply word_eq_of_valid hv hin
  · change (w+rest).card = A.val.card
    rw [← ht, Multiset.card_add, Multiset.card_add, hlen]
  · rw [← ht, Multiset.sum_add, Multiset.sum_add, hs]

end Research.Modulus
end

-- Adapted from FormalCuts.Words.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def wordVal (w : Multiset G) : G × ℕ := (w.sum, w.card)

def Supported (A : Finset G) (w : Multiset G) : Prop :=
  ∀ x ∈ w, x ∈ A

def UniqueSums (A : Finset G) : Prop :=
  ∀ {v w : Multiset G}, v ≤ A.val → Supported A w → wordVal v = wordVal w → v = w

theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Research.Modulus.Valid A) : UniqueSums A := by
  intro v w hsub hw h
  exact (Research.Modulus.subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm).symm

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

omit [DecidableEq G] in
lemma val_cons_word (a : G) (w : Multiset G) :
    wordVal (a ::ₘ w) = wordVal w + (a,1) := by
  ext <;> simp [wordVal, add_comm]

omit [DecidableEq G] in
lemma val_add_word (w v : Multiset G) : wordVal (w+v) = wordVal w + wordVal v := by
  simp [wordVal, Prod.mk_add_mk]

lemma val_complement (h : S ⊆ A) :
    wordVal (A\S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff h
  · exact card_sdiff_add_card_eq_card h

section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx

lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)

end

omit [DecidableEq G] in
lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)

def stamp (S : Finset G) (b : G) : G × ℕ := wordVal S.val + (b,1)

def pivots (A : Finset G) (z : G × ℕ) : Finset G :=
  A.filter fun b => ∃ S : Finset G, S ⊆ A ∧ b ∈ S ∧ stamp S b = z

def Used (A : Finset G) (a : G) (z : G × ℕ) : Prop :=
  ∃ w : Multiset G, Supported A w ∧ wordVal (a ::ₘ w) = z

lemma used_of_mem (hw : Supported A w) (ha : a ∈ w) : Used A a (wordVal w) := by
  refine ⟨w.erase a, ?_, by rw [Multiset.cons_erase ha]⟩
  exact fun x hx => hw x (Multiset.mem_of_le (Multiset.erase_le ..) hx)

lemma pivot_self (hs : S ⊆ A) (hb : b ∈ S) : b ∈ pivots A (stamp S b) :=
  mem_filter.mpr ⟨hs hb, S, hs, hb, rfl⟩

omit [DecidableEq G] in
lemma stamp_represented (hs : S ⊆ A) (hb : b ∈ S) :
    ∃ w, Supported A w ∧ wordVal w = stamp S b :=
  ⟨b ::ₘ S.val, (Supported.of_sub hs).cons (hs hb), val_cons_word ..⟩

omit [DecidableEq G] in
lemma stamp_not_subset (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (hw : w ≤ A.val) : wordVal w ≠ stamp S b := by
  intro e
  have eq := hv hw ((Supported.of_sub hs).cons (hs hb)) (e.trans (val_cons_word ..).symm)
  have hn := Multiset.nodup_of_le hw A.nodup
  rw [eq] at hn
  exact (Multiset.nodup_cons.mp hn).1 hb

def marks (A : Finset G) : Finset (Σ _ : Finset G, G) :=
  A.powerset.sigma fun S => S

def stamps (A : Finset G) : Finset (G × ℕ) :=
  (marks A).image fun m => stamp m.1 m.2

lemma mem_stamps : z ∈ stamps A ↔ ∃ S : Finset G, S ⊆ A ∧ ∃ b ∈ S, stamp S b = z := by
  constructor
  · intro h
    obtain ⟨⟨S,b⟩,hm,e⟩ := mem_image.mp h
    obtain ⟨hs,hb⟩ := mem_sigma.mp hm
    exact ⟨S,mem_powerset.mp hs,b,hb,e⟩
  · rintro ⟨S,hs,b,hb,rfl⟩
    exact mem_image.mpr ⟨⟨S,b⟩, mem_sigma.mpr ⟨mem_powerset.mpr hs,hb⟩,rfl⟩

end
end FormalCuts
end

-- Adapted from FormalCuts.Prices.lean
section
namespace FormalCuts

noncomputable section

def mu : ℝ := 968/100
def weight : ℝ := 57/10
def target : ℝ := 461/100

def V (x u : ℝ) : ℝ :=
  596/100 - 16*x + 33/2*x^2 + u*(-146/10 + 10*x + 5*x^2)

def A (x y : ℝ) : ℝ :=
  2196/100 - 65/2*(x+y) + 33/2*(x^2 + x*y + y^2)

def B (x : ℝ) : ℝ := (1-x)*(-146/10 + 10*x + 5*x^2)

def Q (x y u t : ℝ) : ℝ :=
  (x^2 - x*y + y - t)*V x u + (y^2 - x*y + x - t)*V y (-u)

def H (x y u : ℝ) : ℝ :=
  (x-y)*((1-x)*V x u - (1-y)*V y (-u))

def corr (x y t i : ℝ) : ℝ := (x-t)*(i-x) - (1-x)*(y-t)

def G4 (x y : ℝ) : ℝ := 40 * A x y - (B x + B y)^2

def G5 (x y u t : ℝ) : ℝ :=
  (1-t)^2 + (1/50 + (1+u)*x) *
  ((1-t)*(mu*t + weight*u^2 - target + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2)

def G4pos : Prop := ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ G4 x y

def G5pos : Prop := ∀ x y u t : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    -1 ≤ u → u ≤ 1 → 0 ≤ t → t ≤ 1/2 → 0 ≤ G5 x y u t

theorem hdecomp (x y u : ℝ) :
    H x y u = - A x y * (x-y)^2 + u*(x-y)*(B x+B y) := by
  unfold H A B V
  ring

theorem hbound (x y u : ℝ) (hp : 0 ≤ G4 x y) : H x y u ≤ 10*u^2 := by
  have he : 40*(10*u^2 - H x y u) =
      (20*u-(x-y)*(B x+B y))^2 + G4 x y*(x-y)^2 := by
    rw [hdecomp]
    unfold G4
    ring
  have h : 0 ≤ (20*u-(x-y)*(B x+B y))^2 + G4 x y*(x-y)^2 := by positivity
  linarith only [he, h]

theorem correction (x y u t i : ℝ) :
    i * H x y u - (1-i) * Q x y u t =
    V x u * corr x y t i + V y (-u) * corr y x t i := by
  unfold H Q corr
  ring

def slack (u t : ℝ) : ℝ := mu*t + weight*u^2 - target

def extra (x y u t : ℝ) : ℝ :=
    (1-t)*(slack u t + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2

def price (x y u e : ℝ) : ℝ := (e + max ((1+u)*x) ((1-u)*y))⁻¹

theorem price_pos {x y u e : ℝ} (hx : 0 ≤ x) (hu : -1 ≤ u) (he : 0 < e) :
    0 < price x y u e := by
  have hm : 0 ≤ max ((1+u)*x) ((1-u)*y) :=
    le_trans (mul_nonneg (by linarith : 0 ≤ 1+u) hx) (le_max_left _ _)
  unfold price
  positivity

theorem extra_swap (x y u t : ℝ) : extra y x (-u) t = extra x y u t := by
  unfold extra slack Q
  rw [neg_neg]
  ring

theorem nonedge_one {x y u t e : ℝ} (hx : 0 ≤ x) (hu : -1 ≤ u) (he : 0 < e)
    (he' : e ≤ 1/50) (hg : 0 ≤ G5 x y u t) :
    0 ≤ (1-t)^2 * (e+(1+u)*x)⁻¹ + extra x y u t := by
  have h : 0 ≤ (1+u)*x := mul_nonneg (by linarith) hx
  have hd : 0 < e+(1+u)*x := by positivity
  have hD : 0 < 1/50+(1+u)*x := by positivity
  have hi : 1 ≤ (1/50+(1+u)*x)*(e+(1+u)*x)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hd]
    linarith
  have hh := mul_le_mul_of_nonneg_left hi (sq_nonneg (1-t))
  apply nonneg_of_mul_nonneg_right _ hD
  change 0 ≤ (1-t)^2 + (1/50+(1+u)*x) * extra x y u t at hg
  linarith only [hh, hg]

theorem nonedge (hp : G5pos) {x y u t e : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1/50) :
    0 ≤ (1-t)^2 * price x y u e + extra x y u t := by
  unfold price
  rcases le_total ((1-u)*y) ((1+u)*x) with h | h
  · rw [max_eq_left h]
    exact nonedge_one hx hu he he' (hp x y u t hx hx' hy hy' hu hu' ht ht')
  · rw [max_eq_right h, sub_eq_add_neg, ← extra_swap x y u t]
    exact nonedge_one hy (by linarith) he he'
      (hp y x (-u) t hy hy' hx hx' (by linarith) (by linarith) ht ht')

def coeff (u t : ℝ) : ℝ := 20*(1-2*t)*u^2 - (1-t)*slack u t

def term (x y u t i : ℝ) : ℝ := V x u * corr x y t i

theorem price_certificate (hp : G4pos) (hq : G5pos) {x y u t i e : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1/50) (hi : 0 ≤ i) (hi' : i ≤ 1) :
    0 ≤ (1-t)^2 * ((1-i)*price x y u e + slack u t) +
        coeff u t * (i-t) -
        2*(1-2*t)*(1-t) * (term x y u t i + term y x (-u) t i) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hi')
    (nonedge hq hx hx' hy hy' hu hu' ht ht' he he')
  have hv : 0 ≤ 1-2*t := by linarith
  have h2 := mul_nonneg
    (by have : 0 ≤ 1-t := by linarith
        positivity : 0 ≤ 2*(1-2*t)*(1-t)*i)
    (sub_nonneg.mpr (hbound x y u (hp x y hx hx' hy hy')))
  unfold term
  rw [← correction]
  unfold coeff
  unfold extra at h1
  linarith only [h1,h2]

open Finset
variable {α β : Type*} [Fintype α] [Fintype β]

theorem term_sum_zero (f : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (u t : ℝ)
    (hr : ∀ a, ∑ b, f a b = Fintype.card β * x a)
    (hm : ∑ b, y b = Fintype.card β * t) :
    ∑ a, ∑ b, term (x a) (y b) u t (f a b) = 0 := by
  apply sum_eq_zero
  intro a _
  simp only [term, corr, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, hr, hm, sub_self, mul_zero]



theorem graph_of_signs (hp : G4pos) (hq : G5pos)
    (f : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (u t e : ℝ)
    (hx : ∀ a, 0 ≤ x a) (hx' : ∀ a, x a ≤ 1) (hy : ∀ b, 0 ≤ y b) (hy' : ∀ b, y b ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t)
    (he : 0 < e) (he' : e ≤ 1/50)
    (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1)
    (hr : ∀ a, ∑ b, f a b = Fintype.card β * x a)
    (hc : ∀ b, ∑ a, f a b = Fintype.card α * y b)
    (hm : ∑ b, y b = Fintype.card β * t)
    (hm' : ∑ a, x a = Fintype.card α * t) :
    0 ≤ ∑ a, ∑ b, ((1-f a b)*price (x a) (y b) u e + slack u t) := by
  by_cases ht' : t ≤ 1/2
  · have hI : ∑ a, ∑ b, (f a b - t) = 0 := by
      simp only [sum_sub_distrib, hr, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hm']
      ring
    have hT := term_sum_zero f x y u t hr hm
    have hT' := term_sum_zero (fun b a => f a b) y x (-u) t hc hm'
    rw [sum_comm] at hT'
    have hz : 0 ≤ ∑ a, ∑ b, ((1-t)^2 * ((1-f a b)*price (x a) (y b) u e + slack u t) +
        coeff u t * (f a b-t) -
        2*(1-2*t)*(1-t) * (term (x a) (y b) u t (f a b) + term (y b) (x a) (-u) t (f a b))) := by
      apply sum_nonneg
      intro a _
      apply sum_nonneg
      intro b _
      exact price_certificate hp hq (hx a) (hx' a) (hy b) (hy' b)
        hu hu' ht ht' he he' (hf a b) (hf' a b)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hT, hT',
      add_zero, mul_zero, sub_zero] at hz
    simp only [sum_sub_distrib] at hI
    rw [hI, mul_zero, add_zero] at hz
    rw [show (∑ a, ∑ b, ((1-f a b)*price (x a) (y b) u e + slack u t)) =
      (∑ a, ∑ b, (1-f a b)*price (x a) (y b) u e) + (∑ _a : α, ∑ _b : β, slack u t)
      by simp only [sum_add_distrib]]
    apply nonneg_of_mul_nonneg_right hz
    have : 0 < 1-t := by linarith
    positivity
  · have h : 0 ≤ slack u t := by
      unfold slack mu weight target
      linarith [sq_nonneg u]
    exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr (hf' a b)) (price_pos (hx a) hu he).le) h

end
end FormalCuts
end

-- Adapted from FormalCuts.BaseGraph.lean
section
namespace FormalCuts
open Finset
noncomputable section

def cost (n l r : ℝ) : ℝ := n / (2 * (1 + max l r))

def imbalance (r s : ℝ) : ℝ := (s-r)/(r+s)

lemma weight_cost {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (l k : ℝ) :
    price (l/s) (k/r) (imbalance r s) (2/(r+s)) = cost (r+s) l k := by
  have hn : 0 < r+s := by positivity
  have hL : (1 + imbalance r s) * (l / s) = 2/(r+s)*l := by
    unfold imbalance
    field_simp
    ring
  have hR : (1 - imbalance r s) * (k / r) = 2/(r+s)*k := by
    unfold imbalance
    field_simp
    ring
  unfold price cost
  rw [hL, hR, ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2/(r+s)),
      ← mul_one_add, mul_inv, inv_div, div_eq_mul_inv (r+s) (2 * _), mul_inv]
  ring

variable {α β : Type*} [Fintype α] [Fintype β]

theorem finite_graph_bound (hp : G4pos) (hq : G5pos)
    (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1)
    {r s : ℝ} (er : r = Fintype.card α) (es : s = Fintype.card β)
    (hr : 0 < r) (hs : 0 < s) (hn : 100 ≤ r+s) :
    r*s*(target - weight*(imbalance r s)^2) ≤
      ∑ a, ∑ b, ((1-f a b)*cost (r+s) (∑ j, f a j) (∑ i, f i b) + mu * f a b) := by
  let L : α → ℝ := fun a => ∑ j, f a j
  let R : β → ℝ := fun b => ∑ i, f i b
  let x : α → ℝ := fun a => L a / s
  let y : β → ℝ := fun b => R b / r
  let t := (∑ a, L a)/(r*s)
  have nx (a) : 0 ≤ x a := div_nonneg (sum_nonneg fun b _ => hf a b) hs.le
  have ny (b) : 0 ≤ y b := div_nonneg (sum_nonneg fun a _ => hf a b) hr.le
  have ux (a) : x a ≤ 1 := by
    apply (div_le_one hs).mpr
    calc
      _ ≤ ∑ _ : β, (1 : ℝ) := sum_le_sum fun b _ => hf' a b
      _ = s := by simp [es]
  have uy (b) : y b ≤ 1 := by
    apply (div_le_one hr).mpr
    calc
      _ ≤ ∑ _ : α, (1 : ℝ) := sum_le_sum fun a _ => hf' a b
      _ = r := by simp [er]
  have un : -1 ≤ imbalance r s := by
    apply (le_div_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have up : imbalance r s ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have nt : 0 ≤ t := div_nonneg
    (sum_nonneg fun a _ => sum_nonneg fun b _ => hf a b) (by positivity)
  have re (a) : (∑ b, f a b) = Fintype.card β * x a := by
    rw [← es]
    change L a = s * (L a / s)
    field_simp
  have ce (b) : (∑ a, f a b) = Fintype.card α * y b := by
    rw [← er]
    change R b = r * (R b / r)
    field_simp
  have ym : (∑ b, y b) = Fintype.card β * t := by
    simp only [y, t, ← sum_div, R, L, ← es]
    rw [sum_comm]
    field_simp
  have xm : (∑ a, x a) = Fintype.card α * t := by
    simp only [x, t, ← sum_div, ← er]
    field_simp
  have hc : 2/(r+s) ≤ 1/50 := by
    apply (div_le_iff₀ (by positivity : 0 < r+s)).mpr
    linarith
  have h := graph_of_signs hp hq f x y (imbalance r s) t (2/(r+s))
    nx ux ny uy un up nt (by positivity) hc hf hf' re ce ym xm
  have ht : r*s*t = ∑ a, ∑ b, f a b := by
    change r*s*((∑ a, L a)/(r*s)) = ∑ a, L a
    field_simp
  simp only [x, y, L, R, weight_cost hr hs, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← er, ← es, slack] at h
  simp only [sum_add_distrib, ← mul_sum]
  rw [← ht]
  linarith only [h]

theorem graph_finset_of_signs (hp : G4pos) (hq : G5pos)
    {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β → ℝ) (hf : ∀ a ∈ S, ∀ b ∈ T, 0 ≤ f a b)
    (hf' : ∀ a ∈ S, ∀ b ∈ T, f a b ≤ 1) (n : ℝ)
    (he : n = S.card + (T.card : ℝ)) (hn : 100 ≤ n) :
    S.card*T.card*(target - weight*(imbalance S.card T.card)^2) ≤
      ∑ a ∈ S, ∑ b ∈ T, ((1-f a b)*cost n (∑ j ∈ T, f a j) (∑ i ∈ S, f i b) + mu * f a b) := by
  subst n
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  rcases T.eq_empty_or_nonempty with h' | h'
  · simp [h']
  have hr : 0 < (S.card : ℝ) := by exact_mod_cast h.card_pos
  have hs : 0 < (T.card : ℝ) := by exact_mod_cast h'.card_pos
  have hb := finite_graph_bound hp hq (fun a : S => fun b : T => f a b)
    (fun a b => hf a a.property b b.property) (fun a b => hf' a a.property b b.property)
    (by simp) (by simp) hr hs hn
  simp only [Finset.univ_eq_attach] at hb
  refine le_trans hb (le_of_eq ?_)
  conv => rhs; rw [← Finset.sum_attach S]
  refine sum_congr rfl fun a _ => ?_
  conv => rhs; rw [← Finset.sum_attach T]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_attach T (f a), Finset.sum_attach S (fun i => f i b)]

end
end FormalCuts
end

-- Adapted from FormalCuts.Bernstein.lean
section
namespace FormalCuts

variable {X : Type}

noncomputable def step (r : Bool) (z : ℝ) : ℝ := if r then (1+z)/2 else z/2

theorem cover {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1) :
    ∃ r : Bool, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ z = step r w := by
  by_cases h0 : z ≤ 1/2
  · exact ⟨false, 2*z, by linarith, by linarith, by simp [step]⟩
  · exact ⟨true, 2*z-1, by linarith, by linarith, by simp [step]⟩


set_option maxHeartbeats 1500000 in
abbrev C3 (X : Type) := X × X × X × X

set_option maxHeartbeats 1500000 in
def lift3 (f : X → X) (p : C3 X) : C3 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2)

set_option maxHeartbeats 1500000 in
def check3 (positive : X → Bool) (p : C3 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2

set_option maxHeartbeats 1500000 in
def half3 [AddCommMonoid X] (r : Bool) (p : C3 X) : C3 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2,
      (8 : ℕ) • p.2.2.2)
  else
    ((8 : ℕ) • p.1,
      (12 : ℕ) • p.1 + (4 : ℕ) • p.2.1,
      (6 : ℕ) • p.1 + (4 : ℕ) • p.2.1 + (2 : ℕ) • p.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2)

set_option maxHeartbeats 1500000 in
noncomputable def ev3 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C3 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^3 +
    g p.2.1 * z^1 * (1-z)^2 +
    g p.2.2.1 * z^2 * (1-z)^1 +
    g p.2.2.2 * z^3
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

set_option maxHeartbeats 1500000 in
theorem ev3_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C3 X) (hp : check3 positive p = true) :
    0 ≤ ev3 g z p := by
  simp only [check3, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

set_option maxHeartbeats 1500000 in
theorem ev3_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C3 X) :
    ev3 g z (lift3 f p) = k * ev3 g' z p := by
  simp only [lift3, ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

set_option maxHeartbeats 1500000 in
theorem ev3_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C3 X) :
    ev3 g z (half3 r p) = 8 * ev3 g (step r z) p := by
  cases r <;>
    simp only [ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half3, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end


set_option maxHeartbeats 1500000 in
abbrev C4 (X : Type) := X × X × X × X × X

set_option maxHeartbeats 1500000 in
def lift4 (f : X → X) (p : C4 X) : C4 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2)

set_option maxHeartbeats 1500000 in
def check4 (positive : X → Bool) (p : C4 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2

set_option maxHeartbeats 1500000 in
def half4 [AddCommMonoid X] (r : Bool) (p : C4 X) : C4 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2)
  else
    ((16 : ℕ) • p.1,
      (32 : ℕ) • p.1 + (8 : ℕ) • p.2.1,
      (24 : ℕ) • p.1 + (12 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1,
      (8 : ℕ) • p.1 + (6 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (2 : ℕ) • p.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2)

set_option maxHeartbeats 1500000 in
noncomputable def ev4 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C4 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^4 +
    g p.2.1 * z^1 * (1-z)^3 +
    g p.2.2.1 * z^2 * (1-z)^2 +
    g p.2.2.2.1 * z^3 * (1-z)^1 +
    g p.2.2.2.2 * z^4
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

set_option maxHeartbeats 1500000 in
theorem ev4_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C4 X) (hp : check4 positive p = true) :
    0 ≤ ev4 g z p := by
  simp only [check4, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

set_option maxHeartbeats 1500000 in
theorem ev4_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C4 X) :
    ev4 g z (lift4 f p) = k * ev4 g' z p := by
  simp only [lift4, ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

set_option maxHeartbeats 1500000 in
theorem ev4_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C4 X) :
    ev4 g z (half4 r p) = 16 * ev4 g (step r z) p := by
  cases r <;>
    simp only [ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half4, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end


set_option maxHeartbeats 1500000 in
abbrev C5 (X : Type) := X × X × X × X × X × X

set_option maxHeartbeats 1500000 in
def lift5 (f : X → X) (p : C5 X) : C5 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2.1,
      f p.2.2.2.2.2)

set_option maxHeartbeats 1500000 in
def check5 (positive : X → Bool) (p : C5 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2

set_option maxHeartbeats 1500000 in
def half5 [AddCommMonoid X] (r : Bool) (p : C5 X) : C5 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2.1 + (10 : ℕ) • p.2.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2.1 + (40 : ℕ) • p.2.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2,
      (32 : ℕ) • p.2.2.2.2.2)
  else
    ((32 : ℕ) • p.1,
      (80 : ℕ) • p.1 + (16 : ℕ) • p.2.1,
      (80 : ℕ) • p.1 + (32 : ℕ) • p.2.1 + (8 : ℕ) • p.2.2.1,
      (40 : ℕ) • p.1 + (24 : ℕ) • p.2.1 + (12 : ℕ) • p.2.2.1 + (4 : ℕ) • p.2.2.2.1,
      (10 : ℕ) • p.1 + (8 : ℕ) • p.2.1 + (6 : ℕ) • p.2.2.1 + (4 : ℕ) • p.2.2.2.1 + (2 : ℕ) • p.2.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2)

set_option maxHeartbeats 1500000 in
noncomputable def ev5 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C5 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^5 +
    g p.2.1 * z^1 * (1-z)^4 +
    g p.2.2.1 * z^2 * (1-z)^3 +
    g p.2.2.2.1 * z^3 * (1-z)^2 +
    g p.2.2.2.2.1 * z^4 * (1-z)^1 +
    g p.2.2.2.2.2 * z^5
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

set_option maxHeartbeats 1500000 in
theorem ev5_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C5 X) (hp : check5 positive p = true) :
    0 ≤ ev5 g z p := by
  simp only [check5, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have hq5 := h _ h5
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

set_option maxHeartbeats 1500000 in
theorem ev5_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C5 X) :
    ev5 g z (lift5 f p) = k * ev5 g' z p := by
  simp only [lift5, ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

set_option maxHeartbeats 1500000 in
theorem ev5_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C5 X) :
    ev5 g z (half5 r p) = 32 * ev5 g (step r z) p := by
  cases r <;>
    simp only [ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half5, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end


set_option maxHeartbeats 1500000 in
abbrev C6 (X : Type) := X × X × X × X × X × X × X

set_option maxHeartbeats 1500000 in
def lift6 (f : X → X) (p : C6 X) : C6 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2.1,
      f p.2.2.2.2.2.1,
      f p.2.2.2.2.2.2)

set_option maxHeartbeats 1500000 in
def check6 (positive : X → Bool) (p : C6 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2.1 && positive p.2.2.2.2.2.2

set_option maxHeartbeats 1500000 in
def half6 [AddCommMonoid X] (r : Bool) (p : C6 X) : C6 X :=
  if r then
    (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + p.2.2.2.2.2.2,
      (2 : ℕ) • p.2.1 + (4 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (8 : ℕ) • p.2.2.2.2.1 + (10 : ℕ) • p.2.2.2.2.2.1 + (12 : ℕ) • p.2.2.2.2.2.2,
      (4 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (24 : ℕ) • p.2.2.2.2.1 + (40 : ℕ) • p.2.2.2.2.2.1 + (60 : ℕ) • p.2.2.2.2.2.2,
      (8 : ℕ) • p.2.2.2.1 + (32 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2.1 + (160 : ℕ) • p.2.2.2.2.2.2,
      (16 : ℕ) • p.2.2.2.2.1 + (80 : ℕ) • p.2.2.2.2.2.1 + (240 : ℕ) • p.2.2.2.2.2.2,
      (32 : ℕ) • p.2.2.2.2.2.1 + (192 : ℕ) • p.2.2.2.2.2.2,
      (64 : ℕ) • p.2.2.2.2.2.2)
  else
    ((64 : ℕ) • p.1,
      (192 : ℕ) • p.1 + (32 : ℕ) • p.2.1,
      (240 : ℕ) • p.1 + (80 : ℕ) • p.2.1 + (16 : ℕ) • p.2.2.1,
      (160 : ℕ) • p.1 + (80 : ℕ) • p.2.1 + (32 : ℕ) • p.2.2.1 + (8 : ℕ) • p.2.2.2.1,
      (60 : ℕ) • p.1 + (40 : ℕ) • p.2.1 + (24 : ℕ) • p.2.2.1 + (12 : ℕ) • p.2.2.2.1 + (4 : ℕ) • p.2.2.2.2.1,
      (12 : ℕ) • p.1 + (10 : ℕ) • p.2.1 + (8 : ℕ) • p.2.2.1 + (6 : ℕ) • p.2.2.2.1 + (4 : ℕ) • p.2.2.2.2.1 + (2 : ℕ) • p.2.2.2.2.2.1,
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + p.2.2.2.2.2.2)

set_option maxHeartbeats 1500000 in
noncomputable def ev6 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C6 X →+ ℝ where
  toFun p :=
    g p.1 * (1-z)^6 +
    g p.2.1 * z^1 * (1-z)^5 +
    g p.2.2.1 * z^2 * (1-z)^4 +
    g p.2.2.2.1 * z^3 * (1-z)^3 +
    g p.2.2.2.2.1 * z^4 * (1-z)^2 +
    g p.2.2.2.2.2.1 * z^5 * (1-z)^1 +
    g p.2.2.2.2.2.2 * z^6
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

section
variable [AddCommMonoid X]

set_option maxHeartbeats 1500000 in
theorem ev6_check {positive : X → Bool} {g : X →+ ℝ}
    (h : ∀ a, positive a = true → 0 ≤ g a)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (p : C6 X) (hp : check6 positive p = true) :
    0 ≤ ev6 g z p := by
  simp only [check6, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hq0 := h _ h0
  have hq1 := h _ h1
  have hq2 := h _ h2
  have hq3 := h _ h3
  have hq4 := h _ h4
  have hq5 := h _ h5
  have hq6 := h _ h6
  have : 0 ≤ 1-z := sub_nonneg.mpr hz'
  simp only [ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  positivity

set_option maxHeartbeats 1500000 in
theorem ev6_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C6 X) :
    ev6 g z (lift6 f p) = k * ev6 g' z p := by
  simp only [lift6, ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring

set_option maxHeartbeats 1500000 in
theorem ev6_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C6 X) :
    ev6 g z (half6 r p) = 64 * ev6 g (step r z) p := by
  cases r <;>
    simp only [ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half6, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end

end FormalCuts
end

-- Adapted from FormalCuts.Two.lean
section
namespace FormalCuts.Two


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
abbrev Net := (C6 (C6 ℤ))
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
noncomputable def evaluate (x y : ℝ) : Net →+ ℝ := (ev6 (ev6 (Int.castAddHom ℝ) y) x)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
def positive : Net → Bool := (check6 (check6 (fun z : ℤ => decide (0 ≤ z))))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private theorem cast_pos (z : ℤ) (h : decide (0 ≤ z) = true) :
    0 ≤ Int.castAddHom ℝ z := by
  have hz : 0 ≤ z := of_decide_eq_true h
  change 0 ≤ (z : ℝ)
  exact_mod_cast hz

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
inductive Tree where
  | leaf
  | cut0 (l r : Tree)
  | cut1 (l r : Tree)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
def verify : Tree → Net → Bool
  | .leaf, p => positive p
  | .cut0 l r, p => verify l ((half6 false) p) && verify r ((half6 true) p)
  | .cut1 l r, p => verify l ((lift6 (half6 false)) p) && verify r ((lift6 (half6 true)) p)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private theorem map0 (w y : ℝ) (b : Bool) (p : Net) :
    evaluate w y ((half6 b) p) =
    64 * evaluate (step b w) y p :=
  (ev6_half (ev6 (Int.castAddHom ℝ) y) w b) p

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private theorem map1 (x w : ℝ) (b : Bool) (p : Net) :
    evaluate x w ((lift6 (half6 b)) p) =
    64 * evaluate x (step b w) p :=
  (ev6_lift (ev6 (Int.castAddHom ℝ) w) (ev6 (Int.castAddHom ℝ) (step b w)) (half6 b) 64 x (ev6_half (Int.castAddHom ℝ) w b)) p

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem correct (tree : Tree) (p : Net) (h : verify tree p = true)
    (x y : ℝ) (h0 : 0 ≤ x) (h0' : x ≤ 1)
    (h1 : 0 ≤ y) (h1' : y ≤ 1) :
    0 ≤ evaluate x y p := by
  induction tree generalizing p x y with
  | leaf => exact (ev6_check (ev6_check cast_pos h1 h1') h0 h0') p h
  | cut0 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h0 h0'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 64)
      rw [← map0]
      cases b
      · exact il _ h.1 w y hw hw' h1 h1'
      · exact ir _ h.2 w y hw hw' h1 h1'
  | cut1 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h1 h1'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 64)
      rw [← map1]
      cases b
      · exact il _ h.1 x w h0 h0' hw hw'
      · exact ir _ h.2 x w h0 h0' hw hw'

end FormalCuts.Two
end

-- Adapted from FormalCuts.SignTwo.lean
section
namespace FormalCuts.Two


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly0 : (C6 ℤ) :=
    (644, 7280, 20811, 22174, 10321, 3578, 631)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly0 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly0 =
    644 + (-1150)*y^3 + (-5929)*y^2 + 3416*y + (-625)*y^6 + (-1250)*y^5 + 5525*y^4 := by
  norm_num [poly0, ev6] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly1 : (C6 ℤ) :=
    (7280, 50418, 113466, 94534, 30936, 16224, 5744)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly1 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly1 =
    7280 + (-750)*y^3 + (-29424)*y^2 + 6738*y + (-3750)*y^6 + (-7500)*y^5 + 33150*y^4 := by
  norm_num [poly1, ev6] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly2 : (C6 ℤ) :=
    (20811, 113466, 195730, 76730, -38820, 13876, 16976)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly2 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly2 =
    20811 + 12250*y^3 + (-59435)*y^2 + (-11400)*y + (-9375)*y^6 + (-18750)*y^5 + 82875*y^4 := by
  norm_num [poly2, ev6] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly3 : (C6 ℤ) :=
    (22174, 94534, 76730, -162690, -225220, -20076, 25584)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly3 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly3 =
    22174 + 32250*y^3 + (-63330)*y^2 + (-38510)*y + (-12500)*y^6 + (-25000)*y^5 + 110500*y^4 := by
  norm_num [poly3, ev6] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly4 : (C6 ℤ) :=
    (10321, 30936, -38820, -225220, -205320, -1764, 28396)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly4 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly4 =
    10321 + 33000*y^3 + (-38685)*y^2 + (-30990)*y + (-9375)*y^6 + (-18750)*y^5 + 82875*y^4 := by
  norm_num [poly4, ev6] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly5 : (C6 ℤ) :=
    (3578, 16224, 13876, -20076, -1764, 45052, 21760)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly5 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly5 =
    3578 + 15100*y^3 + (-13574)*y^2 + (-5244)*y + (-3750)*y^6 + (-7500)*y^5 + 33150*y^4 := by
  norm_num [poly5, ev6] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly6 : (C6 ℤ) :=
    (631, 5744, 16976, 25584, 28396, 21760, 6460)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly6 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly6 =
    631 + 2500*y^3 + (-2279)*y^2 + 1958*y + (-625)*y^6 + (-1250)*y^5 + 5525*y^4 := by
  norm_num [poly6, ev6] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly : (C6 (C6 ℤ)) :=
    (poly0, poly1, poly2, poly3, poly4, poly5, poly6)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly (x y : ℝ) :
    (ev6 (ev6 (Int.castAddHom ℝ) y) x) poly =
    25 * G4 x y := by
  change (ev6 (Int.castAddHom ℝ) y) poly0 * (1-x)^6 +
      (ev6 (Int.castAddHom ℝ) y) poly1 * x^1 * (1-x)^5 +
      (ev6 (Int.castAddHom ℝ) y) poly2 * x^2 * (1-x)^4 +
      (ev6 (Int.castAddHom ℝ) y) poly3 * x^3 * (1-x)^3 +
      (ev6 (Int.castAddHom ℝ) y) poly4 * x^4 * (1-x)^2 +
      (ev6 (Int.castAddHom ℝ) y) poly5 * x^5 * (1-x)^1 +
      (ev6 (Int.castAddHom ℝ) y) poly6 * x^6 = _
  rw [eq_poly0, eq_poly1, eq_poly2, eq_poly3, eq_poly4, eq_poly5, eq_poly6]
  unfold G4 A B
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def witness : Tree :=
    (.cut0 (.cut1 .leaf (.cut1 .leaf .leaf)) (.cut1 (.cut0 .leaf .leaf) (.cut0 (.cut1 (.cut0 (.cut1 .leaf .leaf) .leaf) .leaf) .leaf)))

set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
theorem certified : verify witness poly = true := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem sign : G4pos := by
  intro x y hx hx' hy hy'
  have h := correct _ _ certified x y hx hx' hy hy'
  unfold evaluate at h
  rw [eq_poly] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 25)

end FormalCuts.Two
end

-- Adapted from FormalCuts.Four.lean
section
namespace FormalCuts.Four


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
abbrev Net := (C5 (C4 (C3 (C3 ℤ))))
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
noncomputable def evaluate (x y a v : ℝ) : Net →+ ℝ := (ev5 (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) x)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def positive : Net → Bool := (check5 (check4 (check3 (check3 (fun z : ℤ => decide (0 ≤ z))))))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem cast_pos (z : ℤ) (h : decide (0 ≤ z) = true) :
    0 ≤ Int.castAddHom ℝ z := by
  have hz : 0 ≤ z := of_decide_eq_true h
  change 0 ≤ (z : ℝ)
  exact_mod_cast hz

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
inductive Tree where
  | leaf
  | cut0 (l r : Tree)
  | cut1 (l r : Tree)
  | cut2 (l r : Tree)
  | cut3 (l r : Tree)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
noncomputable def verify : Tree → Net → Bool
  | .leaf, p => positive p
  | .cut0 l r, p => verify l ((half5 false) p) && verify r ((half5 true) p)
  | .cut1 l r, p => verify l ((lift5 (half4 false)) p) && verify r ((lift5 (half4 true)) p)
  | .cut2 l r, p => verify l ((lift5 (lift4 (half3 false))) p) && verify r ((lift5 (lift4 (half3 true))) p)
  | .cut3 l r, p => verify l ((lift5 (lift4 (lift3 (half3 false)))) p) && verify r ((lift5 (lift4 (lift3 (half3 true)))) p)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem map0 (w y a v : ℝ) (b : Bool) (p : Net) :
    evaluate w y a v ((half5 b) p) =
    32 * evaluate (step b w) y a v p :=
  (ev5_half (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) w b) p

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem map1 (x w a v : ℝ) (b : Bool) (p : Net) :
    evaluate x w a v ((lift5 (half4 b)) p) =
    16 * evaluate x (step b w) a v p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) w) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) (step b w)) (half4 b) 16 x (ev4_half (ev3 (ev3 (Int.castAddHom ℝ) v) a) w b)) p

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem map2 (x y w v : ℝ) (b : Bool) (p : Net) :
    evaluate x y w v ((lift5 (lift4 (half3 b))) p) =
    8 * evaluate x y (step b w) v p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) w) y) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) (step b w)) y) (lift4 (half3 b)) 8 x (ev4_lift (ev3 (ev3 (Int.castAddHom ℝ) v) w) (ev3 (ev3 (Int.castAddHom ℝ) v) (step b w)) (half3 b) 8 y (ev3_half (ev3 (Int.castAddHom ℝ) v) w b))) p

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem map3 (x y a w : ℝ) (b : Bool) (p : Net) :
    evaluate x y a w ((lift5 (lift4 (lift3 (half3 b)))) p) =
    8 * evaluate x y a (step b w) p :=
  (ev5_lift (ev4 (ev3 (ev3 (Int.castAddHom ℝ) w) a) y) (ev4 (ev3 (ev3 (Int.castAddHom ℝ) (step b w)) a) y) (lift4 (lift3 (half3 b))) 8 x (ev4_lift (ev3 (ev3 (Int.castAddHom ℝ) w) a) (ev3 (ev3 (Int.castAddHom ℝ) (step b w)) a) (lift3 (half3 b)) 8 y (ev3_lift (ev3 (Int.castAddHom ℝ) w) (ev3 (Int.castAddHom ℝ) (step b w)) (half3 b) 8 a (ev3_half (Int.castAddHom ℝ) w b)))) p

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem correct (tree : Tree) (p : Net) (h : verify tree p = true)
    (x y a v : ℝ) (h0 : 0 ≤ x) (h0' : x ≤ 1)
    (h1 : 0 ≤ y) (h1' : y ≤ 1)
    (h2 : 0 ≤ a) (h2' : a ≤ 1)
    (h3 : 0 ≤ v) (h3' : v ≤ 1) :
    0 ≤ evaluate x y a v p := by
  induction tree generalizing p x y a v with
  | leaf => exact (ev5_check (ev4_check (ev3_check (ev3_check cast_pos h3 h3') h2 h2') h1 h1') h0 h0') p h
  | cut0 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h0 h0'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 32)
      rw [← map0]
      cases b
      · exact il _ h.1 w y a v hw hw' h1 h1' h2 h2' h3 h3'
      · exact ir _ h.2 w y a v hw hw' h1 h1' h2 h2' h3 h3'
  | cut1 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h1 h1'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
      rw [← map1]
      cases b
      · exact il _ h.1 x w a v h0 h0' hw hw' h2 h2' h3 h3'
      · exact ir _ h.2 x w a v h0 h0' hw hw' h2 h2' h3 h3'
  | cut2 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h2 h2'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 8)
      rw [← map2]
      cases b
      · exact il _ h.1 x y w v h0 h0' h1 h1' hw hw' h3 h3'
      · exact ir _ h.2 x y w v h0 h0' h1 h1' hw hw' h3 h3'
  | cut3 l r il ir =>
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨b, w, hw, hw', hstep⟩ := cover h3 h3'
      rw [hstep]
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 8)
      rw [← map3]
      cases b
      · exact il _ h.1 x y a w h0 h0' h1 h1' h2 h2' hw hw'
      · exact ir _ h.2 x y a w h0 h0' h1 h1' h2 h2' hw hw'

end FormalCuts.Four
end

-- Adapted from FormalCuts.SignFour.lean
section
namespace FormalCuts.Four


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly000 : (C3 ℤ) :=
    (3093, 11196, 17129, 10218)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly000 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly000 =
    4016*v^2 + 1917*v + 1192*v^3 + 3093 := by
  norm_num [poly000, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly001 : (C3 ℤ) :=
    (6999, 32468, 47987, 26094)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly001 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly001 =
    4048*v^2 + 11471*v + 3576*v^3 + 6999 := by
  norm_num [poly001, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly002 : (C3 ℤ) :=
    (6999, 32468, 47987, 26094)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly002 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly002 =
    4048*v^2 + 11471*v + 3576*v^3 + 6999 := by
  norm_num [poly002, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly003 : (C3 ℤ) :=
    (3093, 11196, 17129, 10218)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly003 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly003 =
    4016*v^2 + 1917*v + 1192*v^3 + 3093 := by
  norm_num [poly003, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly00 : (C3 (C3 ℤ)) :=
    (poly000, poly001, poly002, poly003)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly00 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly00 =
    8000*a^2*v^2 + (-5720)*a^2*v + (-8000)*a*v^2 + 5720*a*v + 4016*v^2 + 1917*v + 1192*v^3 + 2280*a^2 + (-2280)*a + 3093 := by
  change (ev3 (Int.castAddHom ℝ) v) poly000 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly001 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly002 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly003 * a^3 = _
  rw [eq_poly000, eq_poly001, eq_poly002, eq_poly003]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly010 : (C3 ℤ) :=
    (12372, 49496, 82052, 49096)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly010 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly010 =
    20176*v^2 + 12380*v + 4168*v^3 + 12372 := by
  norm_num [poly010, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly011 : (C3 ℤ) :=
    (27996, 140168, 219036, 117368)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly011 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly011 =
    22688*v^2 + 56180*v + 10504*v^3 + 27996 := by
  norm_num [poly011, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly012 : (C3 ℤ) :=
    (27996, 136328, 205516, 105688)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly012 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly012 =
    16848*v^2 + 52340*v + 8504*v^3 + 27996 := by
  norm_num [poly012, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly013 : (C3 ℤ) :=
    (12372, 45656, 68532, 37416)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly013 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly013 =
    14336*v^2 + 8540*v + 2168*v^3 + 12372 := by
  norm_num [poly013, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly01 : (C3 (C3 ℤ)) :=
    (poly010, poly011, poly012, poly013)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly01 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly01 =
    32000*a^2*v^2 + (-22880)*a^2*v + (-37840)*a*v^2 + 19040*a*v + 20176*v^2 + 12380*v + 4168*v^3 + (-2000)*a*v^3 + 9120*a^2 + (-9120)*a + 12372 := by
  change (ev3 (Int.castAddHom ℝ) v) poly010 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly011 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly012 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly013 * a^3 = _
  rw [eq_poly010, eq_poly011, eq_poly012, eq_poly013]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly020 : (C3 ℤ) :=
    (18558, 77434, 133898, 82524)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly020 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly020 =
    34704*v^2 + 21760*v + 7502*v^3 + 18558 := by
  norm_num [poly020, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly021 : (C3 ℤ) :=
    (41994, 220902, 360254, 196852)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly021 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly021 =
    44432*v^2 + 94920*v + 15506*v^3 + 41994 := by
  norm_num [poly021, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly022 : (C3 ℤ) :=
    (41994, 216222, 339214, 173492)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly022 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly022 =
    32752*v^2 + 90240*v + 8506*v^3 + 41994 := by
  norm_num [poly022, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly023 : (C3 ℤ) :=
    (18558, 72754, 112858, 59164)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly023 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly023 =
    23024*v^2 + 17080*v + 502*v^3 + 18558 := by
  norm_num [poly023, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly02 : (C3 (C3 ℤ)) :=
    (poly020, poly021, poly022, poly023)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly02 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly02 =
    48000*a^2*v^2 + (-34320)*a^2*v + (-59680)*a*v^2 + 29640*a*v + 34704*v^2 + 21760*v + 7502*v^3 + (-7000)*a*v^3 + 13680*a^2 + (-13680)*a + 18558 := by
  change (ev3 (Int.castAddHom ℝ) v) poly020 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly021 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly022 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly023 * a^3 = _
  rw [eq_poly020, eq_poly021, eq_poly022, eq_poly023]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly030 : (C3 ℤ) :=
    (12372, 49964, 86556, 56232)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly030 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly030 =
    23744*v^2 + 12848*v + 7268*v^3 + 12372 := by
  norm_num [poly030, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly031 : (C3 ℤ) :=
    (27996, 143572, 232548, 130776)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly031 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly031 =
    29392*v^2 + 59584*v + 13804*v^3 + 27996 := by
  norm_num [poly031, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly032 : (C3 ℤ) :=
    (27996, 141732, 219028, 111096)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly032 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly032 =
    19552*v^2 + 57744*v + 5804*v^3 + 27996 := by
  norm_num [poly032, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly033 : (C3 ℤ) :=
    (12372, 48124, 73036, 36552)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly033 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly033 =
    13904*v^2 + 11008*v + (-732)*v^3 + 12372 := by
  norm_num [poly033, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly03 : (C3 (C3 ℤ)) :=
    (poly030, poly031, poly032, poly033)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly03 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly03 =
    32000*a^2*v^2 + (-22880)*a^2*v + (-41840)*a*v^2 + 21040*a*v + 23744*v^2 + 12848*v + 7268*v^3 + (-8000)*a*v^3 + 9120*a^2 + (-9120)*a + 12372 := by
  change (ev3 (Int.castAddHom ℝ) v) poly030 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly031 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly032 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly033 * a^3 = _
  rw [eq_poly030, eq_poly031, eq_poly032, eq_poly033]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly040 : (C3 ℤ) :=
    (3093, 15130, 30481, 21186)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly040 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly040 =
    9500*v^2 + 5851*v + 2742*v^3 + 3093 := by
  norm_num [poly040, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly041 : (C3 ℤ) :=
    (6999, 41270, 76043, 46998)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly041 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly041 =
    14500*v^2 + 20273*v + 5226*v^3 + 6999 := by
  norm_num [poly041, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly042 : (C3 ℤ) :=
    (6999, 38270, 64043, 34998)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly042 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly042 =
    8500*v^2 + 17273*v + 2226*v^3 + 6999 := by
  norm_num [poly042, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly043 : (C3 ℤ) :=
    (3093, 12130, 18481, 9186)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly043 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly043 =
    3500*v^2 + 2851*v + (-258)*v^3 + 3093 := by
  norm_num [poly043, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly04 : (C3 (C3 ℤ)) :=
    (poly040, poly041, poly042, poly043)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly04 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly04 =
    8000*a^2*v^2 + (-5720)*a^2*v + (-14000)*a*v^2 + 2720*a*v + 9500*v^2 + 5851*v + 2742*v^3 + (-3000)*a*v^3 + 2280*a^2 + (-2280)*a + 3093 := by
  change (ev3 (Int.castAddHom ℝ) v) poly040 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly041 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly042 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly043 * a^3 = _
  rw [eq_poly040, eq_poly041, eq_poly042, eq_poly043]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly0 : (C4 (C3 (C3 ℤ))) :=
    (poly00, poly01, poly02, poly03, poly04)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly0 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly0 =
    8000*a^2*v^2 + (-5720)*a^2*v + (-8000)*a*v^2 + 5720*a*v + (-5840)*y*a*v^2 + (-3840)*y*a*v + 4016*v^2 + 1917*v + 4112*y*v^2 + 4712*y*v + (-4000)*y^3*a*v^2 + (-4000)*y^3*a*v + 5840*y^2*a*v^2 + 6840*y^2*a*v + 1192*v^3 + (-2000)*y^4*a*v^2 + (-2000)*y^4*a*v + (-1200)*y^3*v^2 + (-1200)*y^3*v + (-1000)*y^2*a*v^3 + (-1728)*y^2*v^2 + (-3878)*y^2*v + (-2000)*y*a*v^3 + 2280*a^2 + (-2280)*a + 4300*y^4*v^2 + 4300*y^4*v + 2150*y^2*v^3 + (-600)*y*v^3 + 3093 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly00 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly01 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly02 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly03 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly04 * y^4 = _
  rw [eq_poly00, eq_poly01, eq_poly02, eq_poly03, eq_poly04]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly100 : (C3 ℤ) :=
    (15465, 56852, 85661, 47634)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly100 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly100 =
    18352*v^2 + 10457*v + 3360*v^3 + 15465 := by
  norm_num [poly100, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly101 : (C3 ℤ) :=
    (94295, 38396, -33597, 153582)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly101 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly101 =
    172496*v^2 + (-244489)*v + 131280*v^3 + 94295 := by
  norm_num [poly101, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly102 : (C3 ℤ) :=
    (-74405, -200164, -647177, -268938)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly102 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly102 =
    (-470064)*v^2 + 23051*v + 252480*v^3 + (-74405) := by
  norm_num [poly102, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly103 : (C3 ℤ) :=
    (74765, -69708, -187919, 81114)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly103 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly103 =
    175792*v^2 + (-294003)*v + 124560*v^3 + 74765 := by
  norm_num [poly103, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly10 : (C3 (C3 ℤ)) :=
    (poly100, poly101, poly102, poly103)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly10 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly10 =
    (-760000)*a^2*v^2 + 543400*a^2*v + 117440*a*v^2 + (-275860)*a*v + 18352*v^2 + 10457*v + 121200*a*v^3 + 3360*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-216600)*a^2 + 47900*a + 15465 := by
  change (ev3 (Int.castAddHom ℝ) v) poly100 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly101 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly102 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly103 * a^3 = _
  rw [eq_poly100, eq_poly101, eq_poly102, eq_poly103]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly110 : (C3 ℤ) :=
    (61860, 242184, 383972, 214088)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly110 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly110 =
    85184*v^2 + 56604*v + 10440*v^3 + 61860 := by
  norm_num [poly110, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly111 : (C3 ℤ) :=
    (377180, 649912, 1275596, 1448984)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly111 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly111 =
    1107312*v^2 + (-481628)*v + 446120*v^3 + 377180 := by
  norm_num [poly111, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly112 : (C3 ℤ) :=
    (-297620, -236328, -1244724, -645096)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly112 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly112 =
    (-1664928)*v^2 + 656532*v + 660920*v^3 + (-297620) := by
  norm_num [poly112, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly113 : (C3 ℤ) :=
    (299060, -196056, -776348, -55992)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly113 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly113 =
    512944*v^2 + (-1093236)*v + 225240*v^3 + 299060 := by
  norm_num [poly113, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly11 : (C3 (C3 ℤ)) :=
    (poly110, poly111, poly112, poly113)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly11 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly11 =
    (-3624000)*a^2*v^2 + 1789600*a^2*v + 851760*a*v^2 + (-651440)*a*v + 85184*v^2 + 56604*v + 414800*a*v^3 + 10440*v^3 + (-200000)*a^2*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-866400)*a^2 + 191600*a + 61860 := by
  change (ev3 (Int.castAddHom ℝ) v) poly110 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly111 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly112 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly113 * a^3 = _
  rw [eq_poly110, eq_poly111, eq_poly112, eq_poly113]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly120 : (C3 ℤ) :=
    (92790, 371550, 607030, 350180)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly120 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly120 =
    142300*v^2 + 93180*v + 21910*v^3 + 92790 := by
  norm_num [poly120, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly121 : (C3 ℤ) :=
    (565770, 1326090, 3090810, 3123420)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly121 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly121 =
    2135940*v^2 + (-371220)*v + 792930*v^3 + 565770 := by
  norm_num [poly121, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly122 : (C3 ℤ) :=
    (-446430, 431130, 318530, 261100)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly122 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly122 =
    (-1883020)*v^2 + 1770420*v + 820130*v^3 + (-446430) := by
  norm_num [poly122, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly123 : (C3 ℤ) :=
    (448590, 148590, -125250, 223860)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly123 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly123 =
    923340*v^2 + (-1197180)*v + 49110*v^3 + 448590 := by
  norm_num [poly123, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly12 : (C3 (C3 ℤ)) :=
    (poly120, poly121, poly122, poly123)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly12 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly12 =
    (-5728000)*a^2*v^2 + 2792400*a^2*v + 1709040*a*v^2 + (-650760)*a*v + 142300*v^2 + 93180*v + 727200*a*v^3 + 21910*v^3 + (-700000)*a^2*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1299600)*a^2 + 287400*a + 92790 := by
  change (ev3 (Int.castAddHom ℝ) v) poly120 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly121 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly122 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly123 * a^3 = _
  rw [eq_poly120, eq_poly121, eq_poly122, eq_poly123]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly130 : (C3 ℤ) :=
    (61860, 233656, 373888, 228032)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly130 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly130 =
    92156*v^2 + 48076*v + 25940*v^3 + 61860 := by
  norm_num [poly130, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly131 : (C3 ℤ) :=
    (377180, 687128, 1713744, 2176416)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly131 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly131 =
    1471028*v^2 + (-444412)*v + 772620*v^3 + 377180 := by
  norm_num [poly131, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly132 : (C3 ℤ) :=
    (-297620, 63688, -338176, -32064)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly132 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly132 =
    (-1358412)*v^2 + 956548*v + 667420*v^3 + (-297620) := by
  norm_num [poly132, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly133 : (C3 ℤ) :=
    (299060, 58216, -318032, -156448)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly133 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly133 =
    462716*v^2 + (-838964)*v + (-79260)*v^3 + 299060 := by
  norm_num [poly133, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly13 : (C3 (C3 ℤ)) :=
    (poly130, poly131, poly132, poly133)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly13 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly13 =
    (-4024000)*a^2*v^2 + 1989600*a^2*v + 1194560*a*v^2 + (-588640)*a*v + 92156*v^2 + 48076*v + 694800*a*v^3 + 25940*v^3 + (-800000)*a^2*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-866400)*a^2 + 191600*a + 61860 := by
  change (ev3 (Int.castAddHom ℝ) v) poly130 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly131 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly132 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly133 * a^3 = _
  rw [eq_poly130, eq_poly131, eq_poly132, eq_poly133]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly140 : (C3 ℤ) :=
    (15465, 68938, 129669, 87306)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly140 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly140 =
    38188*v^2 + 22543*v + 11110*v^3 + 15465 := by
  norm_num [poly140, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly141 : (C3 ℤ) :=
    (94295, 457054, 1385627, 1317398)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly141 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly141 =
    754404*v^2 + 174169*v + 294530*v^3 + 94295 := by
  norm_num [poly141, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly142 : (C3 ℤ) :=
    (-74405, 300894, 859247, 739678)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly142 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly142 =
    34244*v^2 + 524109*v + 255730*v^3 + (-74405) := by
  norm_num [poly142, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly143 : (C3 ℤ) :=
    (74765, 24778, -56711, -34414)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly143 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly143 =
    118028*v^2 + (-199517)*v + (-27690)*v^3 + 74765 := by
  norm_num [poly143, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly14 : (C3 (C3 ℤ)) :=
    (poly140, poly141, poly142, poly143)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly14 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly14 =
    (-1360000)*a^2*v^2 + 243400*a^2*v + 639840*a*v^2 + 106540*a*v + 38188*v^2 + 22543*v + 261200*a*v^3 + 11110*v^3 + (-300000)*a^2*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-216600)*a^2 + 47900*a + 15465 := by
  change (ev3 (Int.castAddHom ℝ) v) poly140 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly141 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly142 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly143 * a^3 = _
  rw [eq_poly140, eq_poly141, eq_poly142, eq_poly143]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly1 : (C4 (C3 (C3 ℤ))) :=
    (poly10, poly11, poly12, poly13, poly14)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly1 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly1 =
    (-760000)*a^2*v^2 + 543400*a^2*v + 117440*a*v^2 + (-275860)*a*v + (-584000)*y*a^2*v^2 + (-384000)*y*a^2*v + 382000*y*a*v^2 + 452000*y*a*v + 18352*v^2 + 10457*v + 11776*y*v^2 + 14776*y*v + 121200*a*v^3 + (-400000)*y^3*a^2*v^2 + (-400000)*y^3*a^2*v + (-138000)*y^3*a*v^2 + (-138000)*y^3*a*v + 584000*y^2*a^2*v^2 + 684000*y^2*a^2*v + (-141600)*y^2*a*v^2 + (-351600)*y^2*a*v + 3360*v^3 + (-200000)*y^4*a^2*v^2 + (-200000)*y^4*a^2*v + 420000*y^4*a*v^2 + 420000*y^4*a*v + (-10300)*y^3*v^2 + (-10300)*y^3*v + (-100000)*y^2*a^2*v^3 + 210000*y^2*a*v^3 + (-3140)*y^2*v^2 + (-13890)*y^2*v + (-200000)*y*a^2*v^3 + (-70000)*y*a*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-216600)*a^2 + 47900*a + 21500*y^4*v^2 + 21500*y^4*v + 10750*y^2*v^3 + (-3000)*y*v^3 + 15465 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly10 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly11 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly12 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly13 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly14 * y^4 = _
  rw [eq_poly10, eq_poly11, eq_poly12, eq_poly13, eq_poly14]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly200 : (C3 ℤ) :=
    (30930, 118410, 181390, 96580)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly200 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly200 =
    37360*v^2 + 25620*v + 2670*v^3 + 30930 := by
  norm_num [poly200, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly201 : (C3 ℤ) :=
    (307190, -81850, -602070, 20780)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly201 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly201 =
    483200*v^2 + (-1003420)*v + 233810*v^3 + 307190 := by
  norm_num [poly201, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly202 : (C3 ℤ) :=
    (-367610, -571730, -1722310, -858580)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly202 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly202 =
    (-1681680)*v^2 + 531100*v + 659610*v^3 + (-367610) := by
  norm_num [poly202, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly203 : (C3 ℤ) :=
    (268130, 76530, 421150, 1041220)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly203 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly203 =
    1072480*v^2 + (-727860)*v + 428470*v^3 + 268130 := by
  norm_num [poly203, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly20 : (C3 (C3 ℤ)) :=
    (poly200, poly201, poly202, poly203)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly20 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly20 =
    (-2536000)*a^2*v^2 + 2614800*a^2*v + 371120*a*v^2 + (-1080280)*a*v + 37360*v^2 + 25620*v + 200000*a^2*v^3 + 225800*a*v^3 + 2670*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-889200)*a^2 + 214400*a + 30930 := by
  change (ev3 (Int.castAddHom ℝ) v) poly200 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly201 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly202 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly203 * a^3 = _
  rw [eq_poly200, eq_poly201, eq_poly202, eq_poly203]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly210 : (C3 ℤ) :=
    (123720, 493124, 778012, 413288)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly210 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly210 =
    162924*v^2 + 121964*v + 4680*v^3 + 123720 := by
  norm_num [poly210, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly211 : (C3 ℤ) :=
    (1228760, 697052, 387076, 1576024)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly211 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly211 =
    2679252*v^2 + (-2989228)*v + 657240*v^3 + 1228760 := by
  norm_num [poly211, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly212 : (C3 ℤ) :=
    (-1470440, -1832468, -6863884, -5201416)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly212 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly212 =
    (-7610268)*v^2 + 2578852*v + 1300440*v^3 + (-1470440) := by
  norm_num [poly212, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly213 : (C3 ℤ) :=
    (1072520, -244396, -1032948, 931848)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly213 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly213 =
    2673404*v^2 + (-3461956)*v + 647880*v^3 + 1072520 := by
  norm_num [poly213, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly21 : (C3 (C3 ℤ)) :=
    (poly210, poly211, poly212, poly213)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly21 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly21 =
    (-12480000)*a^2*v^2 + 8923200*a^2*v + 2190480*a*v^2 + (-3355120)*a*v + 162924*v^2 + 121964*v + 643200*a*v^3 + 4680*v^3 + 12800000*a^3*v^2 + (-9152000)*a^3*v + 3648000*a^3 + (-3556800)*a^2 + 857600*a + 123720 := by
  change (ev3 (Int.castAddHom ℝ) v) poly210 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly211 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly212 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly213 * a^3 = _
  rw [eq_poly210, eq_poly211, eq_poly212, eq_poly213]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly220 : (C3 ℤ) :=
    (185580, 752132, 1216856, 669824)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly220 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly220 =
    269332*v^2 + 195392*v + 19520*v^3 + 185580 := by
  norm_num [poly220, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly221 : (C3 ℤ) :=
    (1843140, 1607116, 2762728, 4482112)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly221 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly221 =
    5077916*v^2 + (-3922304)*v + 1483360*v^3 + 1843140 := by
  norm_num [poly221, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly222 : (C3 ℤ) :=
    (-2205660, -1030964, -5785112, -5651648)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly222 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly222 =
    (-10340164)*v^2 + 5586016*v + 1308160*v^3 + (-2205660) := by
  norm_num [poly222, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly223 : (C3 ℤ) :=
    (1608780, 802052, 829016, 1480064)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly223 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly223 =
    4051252*v^2 + (-4024288)*v + (-155680)*v^3 + 1608780 := by
  norm_num [poly223, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly22 : (C3 (C3 ℤ)) :=
    (poly220, poly221, poly222, poly223)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly22 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly22 =
    (-19688000)*a^2*v^2 + 14016800*a^2*v + 4269920*a*v^2 + (-4508480)*a*v + 269332*v^2 + 195392*v + (-1600000)*a^2*v^3 + 1424800*a*v^3 + 19520*v^3 + 19200000*a^3*v^2 + (-13728000)*a^3*v + 5472000*a^3 + (-5335200)*a^2 + 1286400*a + 185580 := by
  change (ev3 (Int.castAddHom ℝ) v) poly220 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly221 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly222 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly223 * a^3 = _
  rw [eq_poly220, eq_poly221, eq_poly222, eq_poly223]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly230 : (C3 ℤ) :=
    (123720, 469332, 737636, 427704)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly230 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly230 =
    170132*v^2 + 98172*v + 35680*v^3 + 123720 := by
  norm_num [poly230, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly231 : (C3 ℤ) :=
    (1228760, -233924, -1132852, 2260072)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly231 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly231 =
    3021276*v^2 + (-3920204)*v + 1930240*v^3 + 1228760 := by
  norm_num [poly231, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly232 : (C3 ℤ) :=
    (-1470440, -2223044, -7982612, -5876568)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly232 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly232 =
    (-7947844)*v^2 + 2188276*v + 1353440*v^3 + (-1470440) := by
  norm_num [poly232, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly233 : (C3 ℤ) :=
    (1072520, 272212, -672124, -412936)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly233 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly233 =
    2001012*v^2 + (-2945348)*v + (-541120)*v^3 + 1072520 := by
  norm_num [poly233, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly23 : (C3 (C3 ℤ)) :=
    (poly230, poly231, poly232, poly233)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly23 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly23 =
    (-13480000)*a^2*v^2 + 10323200*a^2*v + 2510880*a*v^2 + (-4214720)*a*v + 170132*v^2 + 98172*v + (-2400000)*a^2*v^3 + 1823200*a*v^3 + 35680*v^3 + 12800000*a^3*v^2 + (-9152000)*a^3*v + 3648000*a^3 + (-3556800)*a^2 + 857600*a + 123720 := by
  change (ev3 (Int.castAddHom ℝ) v) poly230 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly231 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly232 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly233 * a^3 = _
  rw [eq_poly230, eq_poly231, eq_poly232, eq_poly233]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly240 : (C3 ℤ) :=
    (30930, 134914, 246402, 160588)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly240 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly240 =
    69364*v^2 + 42124*v + 18170*v^3 + 30930 := by
  norm_num [poly240, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly241 : (C3 ℤ) :=
    (307190, 766862, 2580566, 2991204)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly241 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly241 =
    1968412*v^2 + (-154708)*v + 870310*v^3 + 307190 := by
  norm_num [poly241, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly242 : (C3 ℤ) :=
    (-367610, 276182, 847926, 890244)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly242 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly242 =
    (-807268)*v^2 + 1379012*v + 686110*v^3 + (-367610) := by
  norm_num [poly242, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly243 : (C3 ℤ) :=
    (268130, 92234, -126238, -116372)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly243 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly243 =
    493684*v^2 + (-712156)*v + (-166030)*v^3 + 268130 := by
  norm_num [poly243, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly24 : (C3 (C3 ℤ)) :=
    (poly240, poly241, poly242, poly243)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly24 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly24 =
    (-4536000)*a^2*v^2 + 1814800*a^2*v + 1760320*a*v^2 + (-281080)*a*v + 69364*v^2 + 42124*v + (-1000000)*a^2*v^3 + 815800*a*v^3 + 18170*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-889200)*a^2 + 214400*a + 30930 := by
  change (ev3 (Int.castAddHom ℝ) v) poly240 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly241 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly242 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly243 * a^3 = _
  rw [eq_poly240, eq_poly241, eq_poly242, eq_poly243]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly2 : (C4 (C3 (C3 ℤ))) :=
    (poly20, poly21, poly22, poly23, poly24)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly2 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly2 =
    (-2536000)*a^2*v^2 + 2614800*a^2*v + 371120*a*v^2 + (-1080280)*a*v + (-2336000)*y*a^2*v^2 + (-1536000)*y*a^2*v + 706000*y*a*v^2 + 966000*y*a*v + 37360*v^2 + 25620*v + 13484*y*v^2 + 19484*y*v + 200000*a^2*v^3 + 225800*a*v^3 + (-1400000)*y^3*a^2*v^2 + (-1400000)*y^3*a^2*v + (-942000)*y^3*a*v^2 + (-942000)*y^3*a*v + 2536000*y^2*a^2*v^2 + 2936000*y^2*a^2*v + (-74800)*y^2*a*v^2 + (-924800)*y^2*a*v + 2670*v^3 + (-800000)*y^4*a^2*v^2 + (-800000)*y^4*a^2*v + 1700000*y^4*a*v^2 + 1700000*y^4*a*v + (-29200)*y^3*v^2 + (-29200)*y^3*v + (-400000)*y^2*a^2*v^3 + 850000*y^2*a*v^3 + 4720*y^2*v^2 + (-16780)*y^2*v + (-800000)*y*a^2*v^3 + (-260000)*y*a*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-889200)*a^2 + 214400*a + 43000*y^4*v^2 + 43000*y^4*v + 21500*y^2*v^3 + (-6000)*y*v^3 + 30930 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly20 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly21 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly22 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly23 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly24 * y^4 = _
  rw [eq_poly20, eq_poly21, eq_poly22, eq_poly23, eq_poly24]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly300 : (C3 ℤ) :=
    (30930, 120878, 185894, 95716)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly300 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly300 =
    36928*v^2 + 28088*v + (-230)*v^3 + 30930 := by
  norm_num [poly300, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly301 : (C3 ℤ) :=
    (425790, 133354, -155958, 200988)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly301 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly301 =
    854704*v^2 + (-1144016)*v + 64510*v^3 + 425790 := by
  norm_num [poly301, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly302 : (C3 ℤ) :=
    (-586410, -288726, -771598, -239572)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly302 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly302 =
    (-1953376)*v^2 + 1470504*v + 829710*v^3 + (-586410) := by
  norm_num [poly302, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly303 : (C3 ℤ) :=
    (386730, 370798, 1610254, 2391156)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly303 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly303 =
    2028848*v^2 + (-789392)*v + 764970*v^3 + 386730 := by
  norm_num [poly303, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly30 : (C3 (C3 ℤ)) :=
    (poly300, poly301, poly302, poly303)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly30 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly30 =
    (-3552000)*a^2*v^2 + 3842800*a^2*v + 743920*a*v^2 + (-1228280)*a*v + 36928*v^2 + 28088*v + 700000*a^2*v^3 + 65200*a*v^3 + (-230)*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1345200)*a^2 + 333000*a + 30930 := by
  change (ev3 (Int.castAddHom ℝ) v) poly300 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly301 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly302 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly303 * a^3 = _
  rw [eq_poly300, eq_poly301, eq_poly302, eq_poly303]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly310 : (C3 ℤ) :=
    (123720, 498128, 781424, 400096)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly310 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly310 =
    156328*v^2 + 126968*v + (-6920)*v^3 + 123720 := by
  norm_num [poly310, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly311 : (C3 ℤ) :=
    (1703160, 1472864, 1796512, 1886848)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly311 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly311 =
    3960264*v^2 + (-3636616)*v + (-139960)*v^3 + 1703160 := by
  norm_num [poly311, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly312 : (C3 ℤ) :=
    (-2345640, -1823856, -7071248, -6252192)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly312 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly312 =
    (-10460456)*v^2 + 5213064*v + 1340840*v^3 + (-2345640) := by
  norm_num [poly312, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly313 : (C3 ℤ) :=
    (1546920, -110592, 73664, 3205056)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly313 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly313 =
    4935608*v^2 + (-4751352)*v + 1473880*v^3 + 1546920 := by
  norm_num [poly313, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly31 : (C3 (C3 ℤ)) :=
    (poly310, poly311, poly312, poly313)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly31 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly31 =
    (-17912000)*a^2*v^2 + 12867200*a^2*v + 3491280*a*v^2 + (-4017520)*a*v + 156328*v^2 + 126968*v + 1600000*a^2*v^3 + (-119200)*a*v^3 + (-6920)*v^3 + 19200000*a^3*v^2 + (-13728000)*a^3*v + 5472000*a^3 + (-5380800)*a^2 + 1332000*a + 123720 := by
  change (ev3 (Int.castAddHom ℝ) v) poly310 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly311 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly312 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly313 * a^3 = _
  rw [eq_poly310, eq_poly311, eq_poly312, eq_poly313]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly320 : (C3 ℤ) :=
    (185580, 763336, 1233068, 657432)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly320 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly320 =
    263136*v^2 + 206596*v + 2120*v^3 + 185580 := by
  norm_num [poly320, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly321 : (C3 ℤ) :=
    (2554740, 3004728, 5828564, 5916136)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly321 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly321 =
    7483328*v^2 + (-4659492)*v + 537560*v^3 + 2554740 := by
  norm_num [poly321, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly322 : (C3 ℤ) :=
    (-3518460, -245352, -4078076, -6282424)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly322 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly322 =
    (-14142752)*v^2 + 10310028*v + 1068760*v^3 + (-3518460) := by
  norm_num [poly322, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly323 : (C3 ℤ) :=
    (2320380, 1545256, 3566428, 4874872)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly323 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly323 =
    7437056*v^2 + (-5415884)*v + 533320*v^3 + 2320380 := by
  norm_num [poly323, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly32 : (C3 (C3 ℤ)) :=
    (poly320, poly321, poly322, poly323)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly32 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly32 =
    (-28320000)*a^2*v^2 + 20248800*a^2*v + 6693920*a*v^2 + (-5279280)*a*v + 263136*v^2 + 206596*v + 531200*a*v^3 + 2120*v^3 + 28800000*a^3*v^2 + (-20592000)*a^3*v + 8208000*a^3 + (-8071200)*a^2 + 1998000*a + 185580 := by
  change (ev3 (Int.castAddHom ℝ) v) poly320 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly321 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly322 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly323 * a^3 = _
  rw [eq_poly320, eq_poly321, eq_poly322, eq_poly323]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly330 : (C3 ℤ) :=
    (123720, 478000, 752040, 421840)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly330 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly330 =
    167200*v^2 + 106840*v + 24080*v^3 + 123720 := by
  norm_num [poly330, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly331 : (C3 ℤ) :=
    (1703160, -27120, -810440, 2672880)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly331 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly331 =
    4353280*v^2 + (-5136600)*v + 1753040*v^3 + 1703160 := by
  norm_num [poly331, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly332 : (C3 ℤ) :=
    (-2345640, -2163440, -7997000, -6745360)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly332 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly332 =
    (-10707040)*v^2 + 4873480*v + 1433840*v^3 + (-2345640) := by
  norm_num [poly332, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly333 : (C3 ℤ) :=
    (1546920, 1029680, 1725480, 1947600)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly333 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly333 =
    4306880*v^2 + (-3611080)*v + (-295120)*v^3 + 1546920 := by
  norm_num [poly333, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly33 : (C3 (C3 ℤ)) :=
    (poly330, poly331, poly332, poly333)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly33 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly33 =
    (-18912000)*a^2*v^2 + 15467200*a^2*v + 3851680*a*v^2 + (-5457120)*a*v + 167200*v^2 + 106840*v + (-2000000)*a^2*v^3 + 1680800*a*v^3 + 24080*v^3 + 19200000*a^3*v^2 + (-13728000)*a^3*v + 5472000*a^3 + (-5380800)*a^2 + 1332000*a + 123720 := by
  change (ev3 (Int.castAddHom ℝ) v) poly330 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly331 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly332 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly333 * a^3 = _
  rw [eq_poly330, eq_poly331, eq_poly332, eq_poly333]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly340 : (C3 ℤ) :=
    (30930, 134914, 243502, 154788)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly340 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly340 =
    66464*v^2 + 42124*v + 15270*v^3 + 30930 := by
  norm_num [poly340, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly341 : (C3 ℤ) :=
    (425790, 996662, 3380466, 3820604)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly341 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly341 =
    2664512*v^2 + (-280708)*v + 1011010*v^3 + 425790 := by
  norm_num [poly341, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly342 : (C3 ℤ) :=
    (-586410, 595782, 1928426, 1622444)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly342 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly342 =
    (-1022368)*v^2 + 2355012*v + 876210*v^3 + (-586410) := by
  norm_num [poly342, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly343 : (C3 ℤ) :=
    (386730, 406034, 831462, 692628)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly343 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly343 =
    1179584*v^2 + (-754156)*v + (-119530)*v^3 + 386730 := by
  norm_num [poly343, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly34 : (C3 (C3 ℤ)) :=
    (poly340, poly341, poly342, poly343)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly34 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly34 =
    (-6152000)*a^2*v^2 + 3042800*a^2*v + 2465120*a*v^2 + (-407080)*a*v + 66464*v^2 + 42124*v + (-1100000)*a^2*v^3 + 965200*a*v^3 + 15270*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1345200)*a^2 + 333000*a + 30930 := by
  change (ev3 (Int.castAddHom ℝ) v) poly340 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly341 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly342 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly343 * a^3 = _
  rw [eq_poly340, eq_poly341, eq_poly342, eq_poly343]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly3 : (C4 (C3 (C3 ℤ))) :=
    (poly30, poly31, poly32, poly33, poly34)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly3 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly3 =
    (-3552000)*a^2*v^2 + 3842800*a^2*v + 743920*a*v^2 + (-1228280)*a*v + (-3704000)*y*a^2*v^2 + (-2504000)*y*a^2*v + 515600*y*a*v^2 + 895600*y*a*v + 36928*v^2 + 28088*v + 8616*y*v^2 + 14616*y*v + 700000*a^2*v^3 + 65200*a*v^3 + (-1800000)*y^3*a^2*v^2 + (-1800000)*y^3*a^2*v + (-2038000)*y^3*a*v^2 + (-2038000)*y^3*a*v + 4104000*y^2*a^2*v^2 + 4704000*y^2*a^2*v + 683600*y^2*a*v^2 + (-596400)*y^2*a*v + (-230)*v^3 + (-1200000)*y^4*a^2*v^2 + (-1200000)*y^4*a^2*v + 2560000*y^4*a*v^2 + 2560000*y^4*a*v + (-37800)*y^3*v^2 + (-37800)*y^3*v + (-600000)*y^2*a^2*v^3 + 1280000*y^2*a*v^3 + 15720*y^2*v^2 + (-5780)*y^2*v + (-1200000)*y*a^2*v^3 + (-380000)*y*a*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1345200)*a^2 + 333000*a + 43000*y^4*v^2 + 43000*y^4*v + 21500*y^2*v^3 + (-6000)*y*v^3 + 30930 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly30 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly31 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly32 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly33 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly34 * y^4 = _
  rw [eq_poly30, eq_poly31, eq_poly32, eq_poly33, eq_poly34]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly400 : (C3 ℤ) :=
    (15465, 60254, 91517, 45738)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly400 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly400 =
    17404*v^2 + 13859*v + (-990)*v^3 + 15465 := by
  norm_num [poly400, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly401 : (C3 ℤ) :=
    (272195, -7598, -413329, -198706)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly401 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly401 =
    418452*v^2 + (-824183)*v + (-65170)*v^3 + 272195 := by
  norm_num [poly401, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly402 : (C3 ℤ) :=
    (-402605, -454358, -1092209, -367826)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly402 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly402 =
    (-1391308)*v^2 + 753457*v + 672630*v^3 + (-402605) := by
  norm_num [poly402, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly403 : (C3 ℤ) :=
    (252665, 61494, 772637, 1700618)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly403 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly403 =
    1407644*v^2 + (-696501)*v + 736810*v^3 + 252665 := by
  norm_num [poly403, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly40 : (C3 (C3 ℤ)) :=
    (poly400, poly401, poly402, poly403)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly40 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly40 =
    (-2176000)*a^2*v^2 + 2443400*a^2*v + 366240*a*v^2 + (-865760)*a*v + 17404*v^2 + 13859*v + 800000*a^2*v^3 + (-62200)*a*v^3 + (-990)*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-900600)*a^2 + 225800*a + 15465 := by
  change (ev3 (Int.castAddHom ℝ) v) poly400 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly401 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly402 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly403 * a^3 = _
  rw [eq_poly400, eq_poly401, eq_poly402, eq_poly403]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly410 : (C3 ℤ) :=
    (61860, 247340, 382040, 189600)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly410 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly410 =
    72940*v^2 + 61760*v + (-6960)*v^3 + 61860 := by
  norm_num [poly410, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly411 : (C3 ℤ) :=
    (1088780, 478980, -384200, -294080)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly411 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly411 =
    1924180*v^2 + (-2787360)*v + (-519680)*v^3 + 1088780 := by
  norm_num [poly411, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly412 : (C3 ℤ) :=
    (-1610420, -2953660, -9086520, -6361760)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly412 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly412 =
    (-8010460)*v^2 + 1877600*v + 1381520*v^3 + (-1610420) := by
  norm_num [poly412, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly413 : (C3 ℤ) :=
    (1010660, -1393300, -2880280, 1417920)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly413 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly413 =
    2938300*v^2 + (-4425280)*v + 1894240*v^3 + 1010660 := by
  norm_num [poly413, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly41 : (C3 (C3 ℤ)) :=
    (poly410, poly411, poly412, poly413)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly41 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly41 =
    (-11640000)*a^2*v^2 + 7637600*a^2*v + 1705360*a*v^2 + (-2972640)*a*v + 72940*v^2 + 61760*v + 2400000*a^2*v^3 + (-498800)*a*v^3 + (-6960)*v^3 + 12800000*a^3*v^2 + (-9152000)*a^3*v + 3648000*a^3 + (-3602400)*a^2 + 903200*a + 61860 := by
  change (ev3 (Int.castAddHom ℝ) v) poly410 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly411 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly412 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly413 * a^3 = _
  rw [eq_poly410, eq_poly411, eq_poly412, eq_poly413]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly420 : (C3 ℤ) :=
    (92790, 383106, 615598, 321092)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly420 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly420 =
    127756*v^2 + 104736*v + (-4190)*v^3 + 92790 := by
  norm_num [poly420, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly421 : (C3 ℤ) :=
    (1633170, 1631358, 2661114, 2382156)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly421 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly421 =
    4297908*v^2 + (-3268152)*v + (-280770)*v^3 + 1633170 := by
  norm_num [poly421, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly422 : (C3 ℤ) :=
    (-2415630, -2509002, -8486566, -6942164)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly422 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly422 =
    (-10715452)*v^2 + 4737888*v + 1451030*v^3 + (-2415630) := by
  norm_num [poly422, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly423 : (C3 ℤ) :=
    (1515990, -1069254, -2372082, 1940772)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly423 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly423 =
    4314396*v^2 + (-5617224)*v + 1727610*v^3 + 1515990 := by
  norm_num [poly423, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly42 : (C3 (C3 ℤ)) :=
    (poly420, poly421, poly422, poly423)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly42 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly42 =
    (-18928000)*a^2*v^2 + 11588400*a^2*v + 3914640*a*v^2 + (-3582360)*a*v + 127756*v^2 + 104736*v + 2000000*a^2*v^3 + (-268200)*a*v^3 + (-4190)*v^3 + 19200000*a^3*v^2 + (-13728000)*a^3*v + 5472000*a^3 + (-5403600)*a^2 + 1354800*a + 92790 := by
  change (ev3 (Int.castAddHom ℝ) v) poly420 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly421 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly422 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly423 * a^3 = _
  rw [eq_poly420, eq_poly421, eq_poly422, eq_poly423]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly430 : (C3 ℤ) :=
    (61860, 242008, 381544, 209936)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly430 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly430 =
    83108*v^2 + 56428*v + 8540*v^3 + 61860 := by
  norm_num [poly430, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly431 : (C3 ℤ) :=
    (1088780, -56216, -733288, 1148528)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly431 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly431 =
    2645484*v^2 + (-3322556)*v + 736820*v^3 + 1088780 := by
  norm_num [poly431, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly432 : (C3 ℤ) :=
    (-1610420, -2608056, -7983208, -5537552)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly432 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly432 =
    (-7598356)*v^2 + 2223204*v + 1448020*v^3 + (-1610420) := by
  norm_num [poly432, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly433 : (C3 ℤ) :=
    (1010660, -517832, -1428376, 819856)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly433 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly433 =
    2639268*v^2 + (-3549812)*v + 719740*v^3 + 1010660 := by
  norm_num [poly433, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly43 : (C3 (C3 ℤ)) :=
    (poly430, poly431, poly432, poly433)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly43 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly43 =
    (-12640000)*a^2*v^2 + 9037600*a^2*v + 2396160*a*v^2 + (-3491840)*a*v + 83108*v^2 + 56428*v + 711200*a*v^3 + 8540*v^3 + 12800000*a^3*v^2 + (-9152000)*a^3*v + 3648000*a^3 + (-3602400)*a^2 + 903200*a + 61860 := by
  change (ev3 (Int.castAddHom ℝ) v) poly430 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly431 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly432 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly433 * a^3 = _
  rw [eq_poly430, eq_poly431, eq_poly432, eq_poly433]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly440 : (C3 ℤ) :=
    (15465, 67488, 120969, 75706)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly440 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly440 =
    32388*v^2 + 21093*v + 6760*v^3 + 15465 := by
  norm_num [poly440, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly441 : (C3 ℤ) :=
    (272195, 573504, 1958227, 2219998)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly441 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly441 =
    1627804*v^2 + (-243081)*v + 563080*v^3 + 272195 := by
  norm_num [poly441, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly442 : (C3 ℤ) :=
    (-402605, 86144, 562547, 779678)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly442 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly442 =
    (-817556)*v^2 + 1293959*v + 705880*v^3 + (-402605) := by
  norm_num [poly442, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly443 : (C3 ℤ) :=
    (252665, 28128, 85289, 459386)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly443 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly443 =
    787028*v^2 + (-729867)*v + 149560*v^3 + 252665 := by
  norm_num [poly443, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly44 : (C3 (C3 ℤ)) :=
    (poly440, poly441, poly442, poly443)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly44 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly44 =
    (-3976000)*a^2*v^2 + 1843400*a^2*v + 1530640*a*v^2 + (-306360)*a*v + 32388*v^2 + 21093*v + (-400000)*a^2*v^3 + 542800*a*v^3 + 6760*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-900600)*a^2 + 225800*a + 15465 := by
  change (ev3 (Int.castAddHom ℝ) v) poly440 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly441 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly442 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly443 * a^3 = _
  rw [eq_poly440, eq_poly441, eq_poly442, eq_poly443]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly4 : (C4 (C3 (C3 ℤ))) :=
    (poly40, poly41, poly42, poly43, poly44)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly4 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly4 =
    (-2176000)*a^2*v^2 + 2443400*a^2*v + 366240*a*v^2 + (-865760)*a*v + (-2936000)*y*a^2*v^2 + (-2136000)*y*a^2*v + 240400*y*a*v^2 + 490400*y*a*v + 17404*v^2 + 13859*v + 3324*y*v^2 + 6324*y*v + 800000*a^2*v^3 + (-62200)*a*v^3 + (-1000000)*y^3*a^2*v^2 + (-1000000)*y^3*a^2*v + (-1782000)*y^3*a*v^2 + (-1782000)*y^3*a*v + 2936000*y^2*a^2*v^2 + 3336000*y^2*a^2*v + 996000*y^2*a*v^2 + 141000*y^2*a*v + (-990)*v^3 + (-800000)*y^4*a^2*v^2 + (-800000)*y^4*a^2*v + 1710000*y^4*a*v^2 + 1710000*y^4*a*v + (-23200)*y^3*v^2 + (-23200)*y^3*v + (-400000)*y^2*a^2*v^3 + 855000*y^2*a*v^3 + 13360*y^2*v^2 + 2610*y^2*v + (-800000)*y*a^2*v^3 + (-250000)*y*a*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-900600)*a^2 + 225800*a + 21500*y^4*v^2 + 21500*y^4*v + 10750*y^2*v^3 + (-3000)*y*v^3 + 15465 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly40 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly41 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly42 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly43 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly44 * y^4 = _
  rw [eq_poly40, eq_poly41, eq_poly42, eq_poly43, eq_poly44]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly500 : (C3 ℤ) :=
    (3093, 12130, 18481, 9186)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly500 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly500 =
    3500*v^2 + 2851*v + (-258)*v^3 + 3093 := by
  norm_num [poly500, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly501 : (C3 ℤ) :=
    (66299, 1270, -87857, -46402)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly501 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly501 =
    108500*v^2 + (-197627)*v + (-23574)*v^3 + 66299 := by
  norm_num [poly501, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly502 : (C3 ℤ) :=
    (-102401, 155270, 632243, 628198)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly502 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly502 =
    14500*v^2 + 462473*v + 253626*v^3 + (-102401) := by
  norm_num [poly502, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly503 : (C3 ℤ) :=
    (62393, 278130, 1078581, 1139786)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly503 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly503 =
    709500*v^2 + 90951*v + 276942*v^3 + 62393 := by
  norm_num [poly503, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly50 : (C3 (C3 ℤ)) :=
    (poly500, poly501, poly502, poly503)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly50 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly50 =
    (-192000)*a^2*v^2 + 866280*a^2*v + 98000*a*v^2 + (-206180)*a*v + 3500*v^2 + 2851*v + 300000*a^2*v^3 + (-22800)*a*v^3 + (-258)*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-225720)*a^2 + 57020*a + 3093 := by
  change (ev3 (Int.castAddHom ℝ) v) poly500 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly501 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly502 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly503 * a^3 = _
  rw [eq_poly500, eq_poly501, eq_poly502, eq_poly503]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly510 : (C3 ℤ) :=
    (12372, 49648, 76708, 37800)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly510 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly510 =
    14528*v^2 + 12532*v + (-1632)*v^3 + 12372 := by
  norm_num [poly510, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly511 : (C3 ℤ) :=
    (265196, 113424, -90196, -96520)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly511 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly511 =
    478544*v^2 + (-682164)*v + (-158096)*v^3 + 265196 := by
  norm_num [poly511, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly512 : (C3 ℤ) :=
    (-409604, 50384, 491084, 719800)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly512 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly512 =
    (-838496)*v^2 + 1279196*v + 688704*v^3 + (-409604) := by
  norm_num [poly512, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly513 : (C3 ℤ) :=
    (249572, 434608, 2017988, 2678120)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly513 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly513 =
    1897488*v^2 + (-314108)*v + 845168*v^3 + 249572 := by
  norm_num [poly513, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly51 : (C3 (C3 ℤ)) :=
    (poly510, poly511, poly512, poly513)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly51 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly51 =
    (-1752000)*a^2*v^2 + 2681120*a^2*v + 434960*a*v^2 + (-719760)*a*v + 14528*v^2 + 12532*v + 1000000*a^2*v^3 + (-153200)*a*v^3 + (-1632)*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-902880)*a^2 + 228080*a + 12372 := by
  change (ev3 (Int.castAddHom ℝ) v) poly510 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly511 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly512 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly513 * a^3 = _
  rw [eq_poly510, eq_poly511, eq_poly512, eq_poly513]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly520 : (C3 ℤ) :=
    (18558, 77786, 126254, 65828)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly520 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly520 =
    26356*v^2 + 22112*v + (-1198)*v^3 + 18558 := by
  norm_num [poly520, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly521 : (C3 ℤ) :=
    (397794, 508558, 1004722, 781564)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly521 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly521 =
    1180988*v^2 + (-684824)*v + (-112394)*v^3 + 397794 := by
  norm_num [poly521, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly522 : (C3 ℤ) :=
    (-614406, 450478, 1707082, 1521004)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly522 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly522 =
    (-1037092)*v^2 + 2293696*v + 878806*v^3 + (-614406) := by
  norm_num [poly522, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly523 : (C3 ℤ) :=
    (374358, 691706, 2868614, 3541268)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly523 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly523 =
    2608276*v^2 + (-431368)*v + 990002*v^3 + 374358 := by
  norm_num [poly523, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly52 : (C3 (C3 ℤ)) :=
    (poly520, poly521, poly522, poly523)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly52 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly52 =
    (-3320000)*a^2*v^2 + 3729680*a^2*v + 1101920*a*v^2 + (-751160)*a*v + 26356*v^2 + 22112*v + 1100000*a^2*v^3 + (-108800)*a*v^3 + (-1198)*v^3 + 4800000*a^3*v^2 + (-3432000)*a^3*v + 1368000*a^3 + (-1354320)*a^2 + 342120*a + 18558 := by
  change (ev3 (Int.castAddHom ℝ) v) poly520 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly521 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly522 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly523 * a^3 = _
  rw [eq_poly520, eq_poly521, eq_poly522, eq_poly523]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly530 : (C3 ℤ) :=
    (12372, 49648, 79808, 44000)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly530 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly530 =
    17628*v^2 + 12532*v + 1468*v^3 + 12372 := by
  norm_num [poly530, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly531 : (C3 ℤ) :=
    (265196, 113424, 223104, 530080)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly531 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly531 =
    791844*v^2 + (-682164)*v + 155204*v^3 + 265196 := by
  norm_num [poly531, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly532 : (C3 ℤ) :=
    (-409604, 50384, 508384, 754400)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly532 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly532 =
    (-821196)*v^2 + 1279196*v + 706004*v^3 + (-409604) := by
  norm_num [poly532, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly533 : (C3 ℤ) :=
    (249572, 434608, 1725088, 2092320)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly533 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly533 =
    1604588*v^2 + (-314108)*v + 552268*v^3 + 249572 := by
  norm_num [poly533, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly53 : (C3 (C3 ℤ)) :=
    (poly530, poly531, poly532, poly533)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly53 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly53 =
    (-2352000)*a^2*v^2 + 2681120*a^2*v + 738960*a*v^2 + (-719760)*a*v + 17628*v^2 + 12532*v + 400000*a^2*v^3 + 150800*a*v^3 + 1468*v^3 + 3200000*a^3*v^2 + (-2288000)*a^3*v + 912000*a^3 + (-902880)*a^2 + 228080*a + 12372 := by
  change (ev3 (Int.castAddHom ℝ) v) poly530 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly531 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly532 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly533 * a^3 = _
  rw [eq_poly530, eq_poly531, eq_poly532, eq_poly533]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly540 : (C3 ℤ) :=
    (3093, 13680, 24681, 15386)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly540 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly540 =
    6600*v^2 + 4401*v + 1292*v^3 + 3093 := by
  norm_num [poly540, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly541 : (C3 ℤ) :=
    (66299, 157920, 538743, 580198)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly541 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly541 =
    421800*v^2 + (-40977)*v + 133076*v^3 + 66299 := by
  norm_num [poly541, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly542 : (C3 ℤ) :=
    (-102401, 163920, 666843, 662798)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly542 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly542 =
    31800*v^2 + 471123*v + 262276*v^3 + (-102401) := by
  norm_num [poly542, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly543 : (C3 ℤ) :=
    (62393, 131680, 492781, 553986)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly543 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly543 =
    416600*v^2 + (-55499)*v + 130492*v^3 + 62393 := by
  norm_num [poly543, ev3] <;> ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly54 : (C3 (C3 ℤ)) :=
    (poly540, poly541, poly542, poly543)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly54 (a v : ℝ) :
    (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly54 =
    (-792000)*a^2*v^2 + 566280*a^2*v + 402000*a*v^2 + (-54180)*a*v + 6600*v^2 + 4401*v + 129200*a*v^3 + 1292*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-225720)*a^2 + 57020*a + 3093 := by
  change (ev3 (Int.castAddHom ℝ) v) poly540 * (1-a)^3 +
      (ev3 (Int.castAddHom ℝ) v) poly541 * a^1 * (1-a)^2 +
      (ev3 (Int.castAddHom ℝ) v) poly542 * a^2 * (1-a)^1 +
      (ev3 (Int.castAddHom ℝ) v) poly543 * a^3 = _
  rw [eq_poly540, eq_poly541, eq_poly542, eq_poly543]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly5 : (C4 (C3 (C3 ℤ))) :=
    (poly50, poly51, poly52, poly53, poly54)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly5 (y a v : ℝ) :
    (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly5 =
    (-192000)*a^2*v^2 + 866280*a^2*v + 98000*a*v^2 + (-206180)*a*v + (-984000)*y*a^2*v^2 + (-784000)*y*a^2*v + 42960*y*a*v^2 + 104960*y*a*v + 3500*v^2 + 2851*v + 528*y*v^2 + 1128*y*v + 300000*a^2*v^3 + (-22800)*a*v^3 + (-200000)*y^3*a^2*v^2 + (-200000)*y^3*a^2*v + (-552000)*y^3*a*v^2 + (-552000)*y^3*a*v + 784000*y^2*a^2*v^2 + 884000*y^2*a^2*v + 385040*y^2*a*v^2 + 171040*y^2*a*v + (-258)*v^3 + (-200000)*y^4*a^2*v^2 + (-200000)*y^4*a^2*v + 428000*y^4*a*v^2 + 428000*y^4*a*v + (-5500)*y^3*v^2 + (-5500)*y^3*v + (-100000)*y^2*a^2*v^3 + 214000*y^2*a*v^3 + 3772*y^2*v^2 + 1622*y^2*v + (-200000)*y*a^2*v^3 + (-62000)*y*a*v^3 + 800000*a^3*v^2 + (-572000)*a^3*v + 228000*a^3 + (-225720)*a^2 + 57020*a + 4300*y^4*v^2 + 4300*y^4*v + 2150*y^2*v^3 + (-600)*y*v^3 + 3093 := by
  change (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly50 * (1-y)^4 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly51 * y^1 * (1-y)^3 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly52 * y^2 * (1-y)^2 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly53 * y^3 * (1-y)^1 +
      (ev3 (ev3 (Int.castAddHom ℝ) v) a) poly54 * y^4 = _
  rw [eq_poly50, eq_poly51, eq_poly52, eq_poly53, eq_poly54]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def poly : (C5 (C4 (C3 (C3 ℤ)))) :=
    (poly0, poly1, poly2, poly3, poly4, poly5)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem eq_poly (x y a v : ℝ) :
    (ev5 (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) x) poly =
    10000 * G5 x y (2*a-1) ((1-v)/2) := by
  change (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly0 * (1-x)^5 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly1 * x^1 * (1-x)^4 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly2 * x^2 * (1-x)^3 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly3 * x^3 * (1-x)^2 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly4 * x^4 * (1-x)^1 +
      (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) poly5 * x^5 = _
  rw [eq_poly0, eq_poly1, eq_poly2, eq_poly3, eq_poly4, eq_poly5]
  unfold G5 Q V mu weight target
  ring


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def splitNet (axis : ℕ) (side : Bool) (p : Net) : Net :=
  match axis with
  | 0 => half5 side p
  | 1 => lift5 (half4 side) p
  | 2 => lift5 (lift4 (half3 side)) p
  | _ => lift5 (lift4 (lift3 (half3 side))) p

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootL : Net := splitNet 0 false poly

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLL : Net := splitNet 2 false certNetRootL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLL : Net := splitNet 1 false certNetRootLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLL : Net := splitNet 3 false certNetRootLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLL : Net := splitNet 2 false certNetRootLLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLL : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLL : verify certTreeRootLLLLL certNetRootLLLLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLR : Net := splitNet 2 true certNetRootLLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLRL : Net := splitNet 1 false certNetRootLLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLRLL : Net := splitNet 0 false certNetRootLLLLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLRLL : Tree := (.cut3 .leaf (.cut3 .leaf .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLRLL : verify certTreeRootLLLLRLL certNetRootLLLLRLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLRLR : Net := splitNet 0 true certNetRootLLLLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLRLRL : Net := splitNet 3 false certNetRootLLLLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLRLRL : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLRLRL : verify certTreeRootLLLLRLRL certNetRootLLLLRLRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLRLRR : Net := splitNet 3 true certNetRootLLLLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLRLRRL : Net := splitNet 0 false certNetRootLLLLRLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLRLRRL : Tree := (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut0 (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf .leaf)) .leaf))) (.cut3 .leaf (.cut2 .leaf (.cut1 .leaf .leaf)))) .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLRLRRL : verify certTreeRootLLLLRLRRL certNetRootLLLLRLRRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLRLRRR : Net := splitNet 0 true certNetRootLLLLRLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLRLRRR : Tree := (.cut2 .leaf (.cut3 .leaf (.cut1 .leaf .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLRLRRR : verify certTreeRootLLLLRLRRR certNetRootLLLLRLRRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLRLRR : Tree := .cut0 certTreeRootLLLLRLRRL certTreeRootLLLLRLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLRLRR : verify certTreeRootLLLLRLRR certNetRootLLLLRLRR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLLLLRLRRL, certOKRootLLLLRLRRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLRLR : Tree := .cut3 certTreeRootLLLLRLRL certTreeRootLLLLRLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLRLR : verify certTreeRootLLLLRLR certNetRootLLLLRLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLLLLRLRL, certOKRootLLLLRLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLRL : Tree := .cut0 certTreeRootLLLLRLL certTreeRootLLLLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLRL : verify certTreeRootLLLLRL certNetRootLLLLRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLLLLRLL, certOKRootLLLLRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLLRR : Net := splitNet 1 true certNetRootLLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLRR : Tree := (.cut0 .leaf .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLRR : verify certTreeRootLLLLRR certNetRootLLLLRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLLR : Tree := .cut1 certTreeRootLLLLRL certTreeRootLLLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLLR : verify certTreeRootLLLLR certNetRootLLLLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLLLLRL, certOKRootLLLLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLL : Tree := .cut2 certTreeRootLLLLL certTreeRootLLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLL : verify certTreeRootLLLL certNetRootLLLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLLLLL, certOKRootLLLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLLR : Net := splitNet 3 true certNetRootLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLLR : Tree := (.cut2 .leaf (.cut1 (.cut0 .leaf (.cut2 .leaf (.cut3 (.cut0 (.cut1 (.cut2 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)) .leaf) (.cut1 .leaf .leaf)) .leaf))) (.cut0 .leaf (.cut3 .leaf .leaf))))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLLR : verify certTreeRootLLLR certNetRootLLLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLL : Tree := .cut3 certTreeRootLLLL certTreeRootLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLL : verify certTreeRootLLL certNetRootLLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLLLL, certOKRootLLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLLR : Net := splitNet 1 true certNetRootLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLLR : Tree := (.cut3 .leaf .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLLR : verify certTreeRootLLR certNetRootLLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLL : Tree := .cut1 certTreeRootLLL certTreeRootLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLL : verify certTreeRootLL certNetRootLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLLL, certOKRootLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLR : Net := splitNet 2 true certNetRootL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRL : Net := splitNet 1 false certNetRootLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLL : Net := splitNet 3 false certNetRootLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLL : Net := splitNet 0 false certNetRootLRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLL : Tree := (.cut1 (.cut3 .leaf (.cut2 (.cut2 (.cut3 .leaf (.cut1 (.cut2 (.cut3 .leaf .leaf) .leaf) .leaf)) (.cut3 .leaf .leaf)) .leaf)) (.cut2 .leaf .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLL : verify certTreeRootLRLLL certNetRootLRLLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLR : Net := splitNet 0 true certNetRootLRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRL : Net := splitNet 3 false certNetRootLRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRL : Tree := (.cut2 .leaf .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRL : verify certTreeRootLRLLRL certNetRootLRLLRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRR : Net := splitNet 3 true certNetRootLRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRL : Net := splitNet 1 false certNetRootLRLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLL : Net := splitNet 2 false certNetRootLRLLRRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLL : Net := splitNet 2 false certNetRootLRLLRRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLL : Net := splitNet 0 false certNetRootLRLLRRLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLL : Net := splitNet 3 false certNetRootLRLLRRLLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLL : Tree := (.cut1 .leaf .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLL : verify certTreeRootLRLLRRLLLLL certNetRootLRLLRRLLLLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLR : Net := splitNet 3 true certNetRootLRLLRRLLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRL : Net := splitNet 1 false certNetRootLRLLRRLLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLL : Net := splitNet 0 false certNetRootLRLLRRLLLLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLLL : Net := splitNet 2 false certNetRootLRLLRRLLLLRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLLLL : Net := splitNet 3 false certNetRootLRLLRRLLLLRLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLLLL : Tree := (.cut1 (.cut0 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf)) .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLLLL : verify certTreeRootLRLLRRLLLLRLLLL certNetRootLRLLRRLLLLRLLLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLLLR : Net := splitNet 3 true certNetRootLRLLRRLLLLRLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLLLRL : Net := splitNet 1 false certNetRootLRLLRRLLLLRLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLLLRLL : Net := splitNet 0 false certNetRootLRLLRRLLLLRLLLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLLLRLL : Tree := (.cut2 (.cut3 (.cut1 (.cut2 (.cut0 .leaf (.cut3 .leaf .leaf)) (.cut0 .leaf .leaf)) .leaf) (.cut1 (.cut0 .leaf (.cut2 .leaf .leaf)) .leaf)) (.cut3 .leaf .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLLLRLL : verify certTreeRootLRLLRRLLLLRLLLRLL certNetRootLRLLRRLLLLRLLLRLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLLLRLR : Net := splitNet 0 true certNetRootLRLLRRLLLLRLLLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLLLRLR : Tree := (.cut2 (.cut1 (.cut3 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf)) (.cut3 (.cut0 .leaf .leaf) .leaf)) (.cut1 .leaf (.cut3 .leaf .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLLLRLR : verify certTreeRootLRLLRRLLLLRLLLRLR certNetRootLRLLRRLLLLRLLLRLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLLLRL : Tree := .cut0 certTreeRootLRLLRRLLLLRLLLRLL certTreeRootLRLLRRLLLLRLLLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLLLRL : verify certTreeRootLRLLRRLLLLRLLLRL certNetRootLRLLRRLLLLRLLLRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLLRLLLRLL, certOKRootLRLLRRLLLLRLLLRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLLLRR : Net := splitNet 1 true certNetRootLRLLRRLLLLRLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLLLRR : Tree := (.cut2 (.cut0 .leaf .leaf) (.cut0 .leaf (.cut3 .leaf .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLLLRR : verify certTreeRootLRLLRRLLLLRLLLRR certNetRootLRLLRRLLLLRLLLRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLLLR : Tree := .cut1 certTreeRootLRLLRRLLLLRLLLRL certTreeRootLRLLRRLLLLRLLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLLLR : verify certTreeRootLRLLRRLLLLRLLLR certNetRootLRLLRRLLLLRLLLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLLRLLLRL, certOKRootLRLLRRLLLLRLLLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLLL : Tree := .cut3 certTreeRootLRLLRRLLLLRLLLL certTreeRootLRLLRRLLLLRLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLLL : verify certTreeRootLRLLRRLLLLRLLL certNetRootLRLLRRLLLLRLLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLLRLLLL, certOKRootLRLLRRLLLLRLLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLLR : Net := splitNet 2 true certNetRootLRLLRRLLLLRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLLR : Tree := (.cut3 .leaf (.cut1 .leaf .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLLR : verify certTreeRootLRLLRRLLLLRLLR certNetRootLRLLRRLLLLRLLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLL : Tree := .cut2 certTreeRootLRLLRRLLLLRLLL certTreeRootLRLLRRLLLLRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLL : verify certTreeRootLRLLRRLLLLRLL certNetRootLRLLRRLLLLRLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLLRLLL, certOKRootLRLLRRLLLLRLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRLR : Net := splitNet 0 true certNetRootLRLLRRLLLLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRLR : Tree := (.cut2 (.cut3 (.cut1 .leaf .leaf) (.cut1 (.cut2 .leaf .leaf) (.cut2 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)))) (.cut3 .leaf .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRLR : verify certTreeRootLRLLRRLLLLRLR certNetRootLRLLRRLLLLRLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRL : Tree := .cut0 certTreeRootLRLLRRLLLLRLL certTreeRootLRLLRRLLLLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRL : verify certTreeRootLRLLRRLLLLRL certNetRootLRLLRRLLLLRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLLRLL, certOKRootLRLLRRLLLLRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRR : Net := splitNet 1 true certNetRootLRLLRRLLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRRL : Net := splitNet 2 false certNetRootLRLLRRLLLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRRL : Tree := (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf (.cut1 (.cut2 .leaf (.cut0 .leaf (.cut3 .leaf .leaf))) (.cut2 .leaf (.cut3 .leaf .leaf)))))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRRL : verify certTreeRootLRLLRRLLLLRRL certNetRootLRLLRRLLLLRRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLLRRR : Net := splitNet 2 true certNetRootLRLLRRLLLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRRR : Tree := (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf (.cut1 (.cut2 (.cut0 .leaf .leaf) .leaf) (.cut2 (.cut0 .leaf (.cut3 .leaf .leaf)) .leaf))))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRRR : verify certTreeRootLRLLRRLLLLRRR certNetRootLRLLRRLLLLRRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLRR : Tree := .cut2 certTreeRootLRLLRRLLLLRRL certTreeRootLRLLRRLLLLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLRR : verify certTreeRootLRLLRRLLLLRR certNetRootLRLLRRLLLLRR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLLRRL, certOKRootLRLLRRLLLLRRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLLR : Tree := .cut1 certTreeRootLRLLRRLLLLRL certTreeRootLRLLRRLLLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLLR : verify certTreeRootLRLLRRLLLLR certNetRootLRLLRRLLLLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLLRL, certOKRootLRLLRRLLLLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLL : Tree := .cut3 certTreeRootLRLLRRLLLLL certTreeRootLRLLRRLLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLL : verify certTreeRootLRLLRRLLLL certNetRootLRLLRRLLLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLLL, certOKRootLRLLRRLLLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLR : Net := splitNet 0 true certNetRootLRLLRRLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLRL : Net := splitNet 3 false certNetRootLRLLRRLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLRL : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLRL : verify certTreeRootLRLLRRLLLRL certNetRootLRLLRRLLLRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLRR : Net := splitNet 3 true certNetRootLRLLRRLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLRRL : Net := splitNet 1 false certNetRootLRLLRRLLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLRRL : Tree := (.cut2 .leaf .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLRRL : verify certTreeRootLRLLRRLLLRRL certNetRootLRLLRRLLLRRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLRRR : Net := splitNet 1 true certNetRootLRLLRRLLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLRRRL : Net := splitNet 2 false certNetRootLRLLRRLLLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLRRRL : Tree := (.cut3 .leaf (.cut0 (.cut1 (.cut2 .leaf .leaf) (.cut2 .leaf (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf .leaf)))) .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLRRRL : verify certTreeRootLRLLRRLLLRRRL certNetRootLRLLRRLLLRRRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLLRRRR : Net := splitNet 2 true certNetRootLRLLRRLLLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLRRRR : Tree := (.cut3 .leaf (.cut0 (.cut1 .leaf (.cut2 (.cut3 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)) .leaf)) .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLRRRR : verify certTreeRootLRLLRRLLLRRRR certNetRootLRLLRRLLLRRRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLRRR : Tree := .cut2 certTreeRootLRLLRRLLLRRRL certTreeRootLRLLRRLLLRRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLRRR : verify certTreeRootLRLLRRLLLRRR certNetRootLRLLRRLLLRRR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLRRRL, certOKRootLRLLRRLLLRRRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLRR : Tree := .cut1 certTreeRootLRLLRRLLLRRL certTreeRootLRLLRRLLLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLRR : verify certTreeRootLRLLRRLLLRR certNetRootLRLLRRLLLRR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLRRL, certOKRootLRLLRRLLLRRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLLR : Tree := .cut3 certTreeRootLRLLRRLLLRL certTreeRootLRLLRRLLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLLR : verify certTreeRootLRLLRRLLLR certNetRootLRLLRRLLLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLRL, certOKRootLRLLRRLLLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLL : Tree := .cut0 certTreeRootLRLLRRLLLL certTreeRootLRLLRRLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLL : verify certTreeRootLRLLRRLLL certNetRootLRLLRRLLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLLL, certOKRootLRLLRRLLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLLR : Net := splitNet 2 true certNetRootLRLLRRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLLR : Tree := (.cut0 (.cut3 .leaf (.cut1 .leaf .leaf)) .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLLR : verify certTreeRootLRLLRRLLR certNetRootLRLLRRLLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLL : Tree := .cut2 certTreeRootLRLLRRLLL certTreeRootLRLLRRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLL : verify certTreeRootLRLLRRLL certNetRootLRLLRRLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLLL, certOKRootLRLLRRLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRLR : Net := splitNet 2 true certNetRootLRLLRRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRLR : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRLR : verify certTreeRootLRLLRRLR certNetRootLRLLRRLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRL : Tree := .cut2 certTreeRootLRLLRRLL certTreeRootLRLLRRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRL : verify certTreeRootLRLLRRL certNetRootLRLLRRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRLL, certOKRootLRLLRRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRR : Net := splitNet 1 true certNetRootLRLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRL : Net := splitNet 2 false certNetRootLRLLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLL : Net := splitNet 2 false certNetRootLRLLRRRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLLL : Net := splitNet 0 false certNetRootLRLLRRRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLLL : Tree := (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut3 .leaf .leaf) .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLLL : verify certTreeRootLRLLRRRLLL certNetRootLRLLRRRLLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLLR : Net := splitNet 0 true certNetRootLRLLRRRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLLRL : Net := splitNet 1 false certNetRootLRLLRRRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLLRLL : Net := splitNet 3 false certNetRootLRLLRRRLLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLLRLL : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLLRLL : verify certTreeRootLRLLRRRLLRLL certNetRootLRLLRRRLLRLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLLRLR : Net := splitNet 3 true certNetRootLRLLRRRLLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLLRLRL : Net := splitNet 2 false certNetRootLRLLRRRLLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLLRLRL : Tree := (.cut0 (.cut3 .leaf (.cut1 (.cut0 .leaf .leaf) .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLLRLRL : verify certTreeRootLRLLRRRLLRLRL certNetRootLRLLRRRLLRLRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLLRLRR : Net := splitNet 2 true certNetRootLRLLRRRLLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLLRLRR : Tree := (.cut0 (.cut3 .leaf (.cut1 (.cut2 (.cut0 (.cut3 .leaf (.cut1 .leaf .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf))) .leaf) .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLLRLRR : verify certTreeRootLRLLRRRLLRLRR certNetRootLRLLRRRLLRLRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLLRLR : Tree := .cut2 certTreeRootLRLLRRRLLRLRL certTreeRootLRLLRRRLLRLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLLRLR : verify certTreeRootLRLLRRRLLRLR certNetRootLRLLRRRLLRLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRRLLRLRL, certOKRootLRLLRRRLLRLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLLRL : Tree := .cut3 certTreeRootLRLLRRRLLRLL certTreeRootLRLLRRRLLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLLRL : verify certTreeRootLRLLRRRLLRL certNetRootLRLLRRRLLRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRRLLRLL, certOKRootLRLLRRRLLRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLLRR : Net := splitNet 1 true certNetRootLRLLRRRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLLRR : Tree := (.cut2 .leaf .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLLRR : verify certTreeRootLRLLRRRLLRR certNetRootLRLLRRRLLRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLLR : Tree := .cut1 certTreeRootLRLLRRRLLRL certTreeRootLRLLRRRLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLLR : verify certTreeRootLRLLRRRLLR certNetRootLRLLRRRLLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRRLLRL, certOKRootLRLLRRRLLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLL : Tree := .cut0 certTreeRootLRLLRRRLLL certTreeRootLRLLRRRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLL : verify certTreeRootLRLLRRRLL certNetRootLRLLRRRLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRRLLL, certOKRootLRLLRRRLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRLR : Net := splitNet 2 true certNetRootLRLLRRRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRLR : Tree := (.cut0 .leaf (.cut3 .leaf (.cut1 .leaf .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRLR : verify certTreeRootLRLLRRRLR certNetRootLRLLRRRLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRL : Tree := .cut2 certTreeRootLRLLRRRLL certTreeRootLRLLRRRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRL : verify certTreeRootLRLLRRRL certNetRootLRLLRRRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRRLL, certOKRootLRLLRRRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLLRRRR : Net := splitNet 2 true certNetRootLRLLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRRR : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRRR : verify certTreeRootLRLLRRRR certNetRootLRLLRRRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRRR : Tree := .cut2 certTreeRootLRLLRRRL certTreeRootLRLLRRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRRR : verify certTreeRootLRLLRRR certNetRootLRLLRRR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRRL, certOKRootLRLLRRRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLRR : Tree := .cut1 certTreeRootLRLLRRL certTreeRootLRLLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLRR : verify certTreeRootLRLLRR certNetRootLRLLRR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRRL, certOKRootLRLLRRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLLR : Tree := .cut3 certTreeRootLRLLRL certTreeRootLRLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLLR : verify certTreeRootLRLLR certNetRootLRLLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLRL, certOKRootLRLLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLL : Tree := .cut0 certTreeRootLRLLL certTreeRootLRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLL : verify certTreeRootLRLL certNetRootLRLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLLL, certOKRootLRLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLR : Net := splitNet 3 true certNetRootLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRL : Net := splitNet 0 false certNetRootLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRL : Tree := (.cut1 (.cut2 (.cut2 (.cut1 (.cut2 .leaf .leaf) .leaf) .leaf) .leaf) (.cut2 .leaf .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRL : verify certTreeRootLRLRL certNetRootLRLRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRR : Net := splitNet 0 true certNetRootLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRL : Net := splitNet 2 false certNetRootLRLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLL : Net := splitNet 1 false certNetRootLRLRRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLLL : Net := splitNet 3 false certNetRootLRLRRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLLLL : Net := splitNet 2 false certNetRootLRLRRLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLLLLL : Net := splitNet 0 false certNetRootLRLRRLLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLLLLL : Tree := (.cut1 (.cut0 (.cut2 (.cut1 (.cut0 .leaf .leaf) .leaf) .leaf) (.cut2 (.cut1 .leaf .leaf) .leaf)) (.cut2 (.cut0 .leaf (.cut1 (.cut2 .leaf .leaf) .leaf)) (.cut0 .leaf (.cut1 .leaf (.cut2 .leaf .leaf)))))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLLLLL : verify certTreeRootLRLRRLLLLL certNetRootLRLRRLLLLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLLLLR : Net := splitNet 0 true certNetRootLRLRRLLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLLLLR : Tree := (.cut1 .leaf (.cut2 (.cut0 (.cut2 .leaf (.cut1 .leaf (.cut0 .leaf .leaf))) .leaf) (.cut0 (.cut2 (.cut1 .leaf .leaf) .leaf) .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLLLLR : verify certTreeRootLRLRRLLLLR certNetRootLRLRRLLLLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLLLL : Tree := .cut0 certTreeRootLRLRRLLLLL certTreeRootLRLRRLLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLLLL : verify certTreeRootLRLRRLLLL certNetRootLRLRRLLLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRLLLLL, certOKRootLRLRRLLLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLLLR : Net := splitNet 2 true certNetRootLRLRRLLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLLLR : Tree := (.cut0 .leaf .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLLLR : verify certTreeRootLRLRRLLLR certNetRootLRLRRLLLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLLL : Tree := .cut2 certTreeRootLRLRRLLLL certTreeRootLRLRRLLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLLL : verify certTreeRootLRLRRLLL certNetRootLRLRRLLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRLLLL, certOKRootLRLRRLLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLLR : Net := splitNet 3 true certNetRootLRLRRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLLR : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLLR : verify certTreeRootLRLRRLLR certNetRootLRLRRLLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLL : Tree := .cut3 certTreeRootLRLRRLLL certTreeRootLRLRRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLL : verify certTreeRootLRLRRLL certNetRootLRLRRLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRLLL, certOKRootLRLRRLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLR : Net := splitNet 1 true certNetRootLRLRRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLRL : Net := splitNet 2 false certNetRootLRLRRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLRLL : Net := splitNet 3 false certNetRootLRLRRLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLRLLL : Net := splitNet 0 false certNetRootLRLRRLRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLRLLL : Tree := (.cut1 (.cut3 (.cut2 .leaf .leaf) .leaf) .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLRLLL : verify certTreeRootLRLRRLRLLL certNetRootLRLRRLRLLL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLRLLR : Net := splitNet 0 true certNetRootLRLRRLRLL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLRLLRL : Net := splitNet 1 false certNetRootLRLRRLRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLRLLRL : Tree := (.cut3 (.cut2 (.cut0 (.cut3 (.cut1 (.cut0 .leaf .leaf) .leaf) .leaf) .leaf) (.cut0 (.cut1 (.cut2 (.cut0 .leaf .leaf) .leaf) (.cut3 (.cut2 .leaf .leaf) .leaf)) (.cut1 .leaf .leaf))) .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLRLLRL : verify certTreeRootLRLRRLRLLRL certNetRootLRLRRLRLLRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLRLLRR : Net := splitNet 1 true certNetRootLRLRRLRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLRLLRR : Tree := (.cut3 (.cut2 .leaf .leaf) .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLRLLRR : verify certTreeRootLRLRRLRLLRR certNetRootLRLRRLRLLRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLRLLR : Tree := .cut1 certTreeRootLRLRRLRLLRL certTreeRootLRLRRLRLLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLRLLR : verify certTreeRootLRLRRLRLLR certNetRootLRLRRLRLLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRLRLLRL, certOKRootLRLRRLRLLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLRLL : Tree := .cut0 certTreeRootLRLRRLRLLL certTreeRootLRLRRLRLLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLRLL : verify certTreeRootLRLRRLRLL certNetRootLRLRRLRLL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRLRLLL, certOKRootLRLRRLRLLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLRLR : Net := splitNet 3 true certNetRootLRLRRLRL

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLRLR : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLRLR : verify certTreeRootLRLRRLRLR certNetRootLRLRRLRLR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLRL : Tree := .cut3 certTreeRootLRLRRLRLL certTreeRootLRLRRLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLRL : verify certTreeRootLRLRRLRL certNetRootLRLRRLRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRLRLL, certOKRootLRLRRLRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRLRR : Net := splitNet 2 true certNetRootLRLRRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLRR : Tree := (.cut3 (.cut0 (.cut1 .leaf .leaf) (.cut3 (.cut1 .leaf .leaf) .leaf)) .leaf)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLRR : verify certTreeRootLRLRRLRR certNetRootLRLRRLRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRLR : Tree := .cut2 certTreeRootLRLRRLRL certTreeRootLRLRRLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRLR : verify certTreeRootLRLRRLR certNetRootLRLRRLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRLRL, certOKRootLRLRRLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRL : Tree := .cut1 certTreeRootLRLRRLL certTreeRootLRLRRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRL : verify certTreeRootLRLRRL certNetRootLRLRRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRLL, certOKRootLRLRRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRLRRR : Net := splitNet 2 true certNetRootLRLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRRR : Tree := .leaf

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRRR : verify certTreeRootLRLRRR certNetRootLRLRRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLRR : Tree := .cut2 certTreeRootLRLRRL certTreeRootLRLRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLRR : verify certTreeRootLRLRR certNetRootLRLRR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRRL, certOKRootLRLRRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRLR : Tree := .cut0 certTreeRootLRLRL certTreeRootLRLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRLR : verify certTreeRootLRLR certNetRootLRLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLRL, certOKRootLRLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRL : Tree := .cut3 certTreeRootLRLL certTreeRootLRLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRL : verify certTreeRootLRL certNetRootLRL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRLL, certOKRootLRLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootLRR : Net := splitNet 1 true certNetRootLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLRR : Tree := (.cut3 (.cut0 .leaf (.cut2 .leaf .leaf)) (.cut0 (.cut2 .leaf .leaf) (.cut2 (.cut2 .leaf .leaf) .leaf)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLRR : verify certTreeRootLRR certNetRootLRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootLR : Tree := .cut1 certTreeRootLRL certTreeRootLRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootLR : verify certTreeRootLR certNetRootLR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLRL, certOKRootLRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootL : Tree := .cut2 certTreeRootLL certTreeRootLR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootL : verify certTreeRootL certNetRootL = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootLL, certOKRootLR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootR : Net := splitNet 0 true poly

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootRL : Net := splitNet 2 false certNetRootR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootRL : Tree := (.cut1 (.cut2 (.cut3 .leaf .leaf) (.cut3 (.cut1 (.cut3 .leaf .leaf) .leaf) (.cut1 .leaf .leaf))) (.cut3 .leaf .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootRL : verify certTreeRootRL certNetRootRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootRR : Net := splitNet 2 true certNetRootR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootRRL : Net := splitNet 1 false certNetRootRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootRRL : Tree := (.cut3 (.cut3 .leaf (.cut2 (.cut1 (.cut2 .leaf .leaf) (.cut2 (.cut3 .leaf (.cut1 .leaf .leaf)) .leaf)) .leaf)) (.cut2 (.cut1 .leaf (.cut2 (.cut1 .leaf .leaf) .leaf)) .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootRRL : verify certTreeRootRRL certNetRootRRL = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private noncomputable def certNetRootRRR : Net := splitNet 1 true certNetRootRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootRRR : Tree := (.cut3 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootRRR : verify certTreeRootRRR certNetRootRRR = true := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootRR : Tree := .cut1 certTreeRootRRL certTreeRootRRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootRR : verify certTreeRootRR certNetRootRR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootRRL, certOKRootRRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRootR : Tree := .cut2 certTreeRootRL certTreeRootRR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRootR : verify certTreeRootR certNetRootR = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootRL, certOKRootRR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private def certTreeRoot : Tree := .cut0 certTreeRootL certTreeRootR

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem certOKRoot : verify certTreeRoot poly = true :=
  Bool.and_eq_true_iff.mpr ⟨certOKRootL, certOKRootR⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
def witness : Tree := certTreeRoot

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem certified : verify witness poly = true := certOKRoot

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem sign : G5pos := by
  intro x y u t hx hx' hy hy' hu hu' ht ht'
  have h := correct _ _ certified x y ((1+u)/2) (1-2*t) hx hx' hy hy'
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold evaluate at h
  rw [eq_poly, show 2*((1+u)/2)-1 = u by ring,
      show (1-(1-2*t))/2 = t by ring] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 10000)

end FormalCuts.Four
end

-- Adapted from FormalCuts.Graph.lean
section
namespace FormalCuts

open Finset
noncomputable section

theorem graph {α β : Type*} (S : Finset α) (T : Finset β)
    (I : α → β → Prop) [∀ a b, Decidable (I a b)] (n : ℝ)
    (he : n = S.card + (T.card : ℝ)) (hn : 100 ≤ n) :
    S.card*T.card*(target - weight*(((T.card : ℝ)-S.card)/n)^2) ≤
      ∑ a ∈ S, ∑ b ∈ T, (if I a b then mu else
        cost n (T.filter (I a)).card (S.filter (fun i => I i b)).card) := by
  let f (a : α) (b : β) : ℝ := if I a b then 1 else 0
  have hb := graph_finset_of_signs Two.sign Four.sign S T f
    (by intros; simp only [f]; split <;> norm_num)
    (by intros; simp only [f]; split <;> norm_num) n he hn
  unfold imbalance at hb
  rw [← he] at hb
  refine le_trans hb (le_of_eq ?_)
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [f, sum_boole]
  split <;> simp only [sub_self, sub_zero, zero_mul,
    one_mul, mul_one, mul_zero, add_zero, zero_add]

end
end FormalCuts
end

-- Adapted from FormalCuts.Moments.lean
section
namespace FormalCuts
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def diff (A S : Finset α) : ℝ := (A.card : ℝ) - 2*S.card

theorem flip (A : Finset α) (a : α) (ha : a ∉ A) (f : ℝ → ℝ) :
    ∑ S ∈ (insert a A).powerset, f (diff (insert a A) S) =
      ∑ S ∈ A.powerset, (f (diff A S + 1)+f (diff A S - 1)) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have h := notMem_of_mem_powerset_of_notMem hS ha
  simp only [diff, card_insert_of_notMem h, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring

theorem moment2 (A : Finset α) :
    ∑ S ∈ A.powerset, (diff A S)^2 = A.card * (2 : ℝ)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [diff]
  | @insert a A ha ih =>
    rw [flip A a ha (fun z => z^2)]
    calc
      _ = ∑ S ∈ A.powerset, (2*(diff A S)^2 + 2) := by
        exact sum_congr rfl fun S _ => by ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ih, sum_const, nsmul_eq_mul, card_powerset,
          card_insert_of_notMem ha, pow_succ]
        push_cast
        ring

theorem moment4 (A : Finset α) :
    ∑ S ∈ A.powerset, (diff A S)^4 =
    (3*(A.card : ℝ)^2-2*A.card) * (2:ℝ)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [diff]
  | @insert a A ha ih =>
    rw [flip A a ha (fun z => z^4)]
    calc
      _ = ∑ S ∈ A.powerset, (2*(diff A S)^4 + 12*(diff A S)^2 + 2) := by
        exact sum_congr rfl fun S _ => by ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ih, moment2, sum_const, nsmul_eq_mul,
          card_powerset, card_insert_of_notMem ha]
        rw [pow_succ (2:ℝ) A.card]
        push_cast
        ring

def total (A : Finset α) : ℝ :=
  A.card*((A.card : ℝ)-1) * (2:ℝ)^A.card/4

lemma totals (A : Finset α) (a b : ℝ) :
    ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*(a-b*(diff A S)^2) =
       total A*(a-b*(A.card-2 : ℝ)) := by
  calc
    _ = ∑ S ∈ A.powerset, (a*A.card^2/4 -
            ((a+b*A.card^2)/4)*(diff A S)^2 + (b/4)*(diff A S)^4) := by
      refine sum_congr rfl fun S hS => ?_
      have h := mem_powerset.mp hS
      rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
      unfold diff
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        moment2, moment4, sum_const, nsmul_eq_mul, card_powerset]
      unfold total
      push_cast
      ring

lemma complement_card (A S : Finset α) (h : S ∈ A.powerset) :
    (↑(A\S).card : ℝ) = A.card - (S.card : ℝ) := by
  have hh := mem_powerset.mp h
  rw [card_sdiff_of_subset hh, Nat.cast_sub (card_le_card hh)]

def cutTarget (A : Finset α) : ℝ :=
  target - weight*((A.card:ℝ)-2)/(A.card:ℝ)^2

theorem sum_cut_target (A : Finset α) :
    ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*
        (target - weight*(((↑(A\S).card : ℝ)-S.card)/(A.card:ℝ))^2) =
    total A * cutTarget A := by
  calc
    _ = ∑ S ∈ A.powerset, S.card*((A\S).card : ℝ)*
        (target - (weight/(A.card:ℝ)^2)*(diff A S)^2) := by
      refine sum_congr rfl fun S hS => ?_
      rw [complement_card A S hS]
      unfold diff
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [totals]
      unfold cutTarget
      ring

end
end FormalCuts
end

-- Adapted from FormalCuts.Aggregate.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α]

def sumCuts (A : Finset α) (f : Finset α → α → α → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, ∑ b ∈ S, ∑ a ∈ A\S, f S b a

def leftDeg (A : Finset α) (I : Finset α → α → α → Prop) (S : Finset α) (b : α) : ℕ :=
  ((A\S).filter (I S b)).card

def rightDeg (I : Finset α → α → α → Prop) (S : Finset α) (a : α) : ℕ :=
  (S.filter (fun b => I S b a)).card

def nonedgeCost (A : Finset α) (I : Finset α → α → α → Prop) (S : Finset α) (b a : α) : ℝ :=
  if I S b a then 0 else cost A.card (leftDeg A I S b) (rightDeg I S a)

def incidences (A : Finset α) (I : Finset α → α → α → Prop) : ℝ :=
  sumCuts A (fun S b a => if I S b a then 1 else 0)

lemma sumCuts_add (A : Finset α) (f g : Finset α → α → α → ℝ) :
    sumCuts A (fun S a b => f S a b + g S a b) = sumCuts A f + sumCuts A g := by
  simp only [sumCuts, sum_add_distrib]

lemma sumCuts_mul (A : Finset α) (f : Finset α → α → α → ℝ) (x : ℝ) :
    sumCuts A (fun S a b => x * f S a b) = x * sumCuts A f := by
  simp only [sumCuts, mul_sum]

theorem combined (A : Finset α) (I : Finset α → α → α → Prop)
    (hn : 100 ≤ A.card) :
    total A * cutTarget A ≤ sumCuts A (nonedgeCost A I) + mu * incidences A I := by
  rw [← sum_cut_target, incidences, ← sumCuts_mul, ← sumCuts_add]
  unfold sumCuts
  refine sum_le_sum fun S hS => ?_
  have eqn : (A.card : ℝ) = S.card + (↑(A\S).card : ℝ) := by
    rw [complement_card A S hS]; ring
  refine le_trans (graph S (A\S) (I S) _ eqn (by exact_mod_cast hn)) (le_of_eq ?_)
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases e : I S b a <;> simp [e, nonedgeCost, leftDeg, rightDeg]

theorem gap_at_100 (n : ℝ) (hn : 100 ≤ n) :
    2*n < (n-1)*(target-weight*(n-2)/n^2 - mu*(67/256)) := by
  have hn' : 0 < n := by linarith
  have h : (n-2)/n^2 ≤ 98/10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (n-100)]
  have hgap : 200/99 < target-weight*(n-2)/n^2 - mu*(67/256) := by
    unfold target weight mu
    rw [mul_div_assoc]
    linarith
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hgap (by linarith : 0 < n-1))
  linarith

omit [DecidableEq α] in
theorem excess (A : Finset α) (hn : 100 ≤ A.card) :
    (A.card : ℝ)^2 * 2^A.card / 2 + mu * (67/256 * total A) < total A * cutTarget A := by
  have hr : 100 ≤ (A.card : ℝ) := by exact_mod_cast hn
  have hh : 0 < (A.card : ℝ) * 2^A.card := by
    have hh : 0 < (A.card : ℝ) := by linarith
    positivity
  have h := mul_lt_mul_of_pos_left (gap_at_100 A.card hr) hh
  unfold total cutTarget
  linarith only [h]

theorem many_edges (A : Finset α) (I : Finset α → α → α → Prop)
    (hn : 100 ≤ A.card)
    (hc : sumCuts A (nonedgeCost A I) ≤ (A.card : ℝ)^2 * 2^A.card / 2) :
    67/256 * total A < incidences A I := by
  have hm : 0 < mu := by unfold mu; norm_num
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [combined A I hn, excess A hn, hc]

end
end FormalCuts
end

-- Adapted from FormalCuts.Edges.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

def edge (A S : Finset G) (b a : G) : Prop :=
  a ∈ pivots A (stamp S b)


lemma internal_pivot (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (ha : a ∈ S) (e : edge A S b a) : b = a := by
  obtain ⟨_,T,ht,hat,eq⟩ := mem_filter.mp e
  by_contra hba
  have hex : a ::ₘ (S.erase a).val = S.val := by
    rw [erase_val, Multiset.cons_erase ha]
  have h : wordVal T.val = stamp (S.erase a) b := by
    apply add_right_cancel (b := (a,1))
    change stamp T a = _
    rw [eq, stamp, stamp, add_right_comm _ (b,1), ← val_cons_word a, hex]
  exact stamp_not_subset hv ((erase_subset a S).trans hs)
    (mem_erase.mpr ⟨hba,hb⟩) (val_le_iff.mpr ht) h

lemma edge_flip (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
    (e : edge A S b a) : edge A (A\S) a b := by
  obtain ⟨_,T,ht,hat,eq⟩ := mem_filter.mp e
  have hbt : b ∉ T := by
    intro hbt
    have e' : edge A T a b := by rw [edge, eq]; exact pivot_self hs hb
    exact (mem_sdiff.mp ha).2 (internal_pivot hv ht hat hbt e' ▸ hb)
  refine mem_filter.mpr ⟨hs hb, A\T, sdiff_subset, mem_sdiff.mpr ⟨hs hb,hbt⟩, ?_⟩
  apply add_right_cancel (b := wordVal S.val)
  unfold stamp
  rw [add_right_comm (wordVal (A\S).val), val_complement hs, add_assoc,
    add_comm (b,1), ← show wordVal T.val + (a,1) = wordVal S.val + (b,1) from eq,
    ← add_assoc, val_complement ht]

lemma edge_flip_iff (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S) :
    edge A S b a ↔ edge A (A\S) a b := by
  refine ⟨edge_flip hv hs hb ha, fun g => ?_⟩
  have hb' : b ∈ A\(A\S) := by rwa [Finset.sdiff_sdiff_eq_self hs]
  simpa only [Finset.sdiff_sdiff_eq_self hs] using edge_flip hv sdiff_subset ha hb' g


lemma left_pivot_count (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) :
    (pivots A (stamp S b)).card = leftDeg A (edge A) S b + 1 := by
  unfold leftDeg
  have ei : (pivots A (stamp S b)).erase b = ((A\S).filter (edge A S b)) := by
    ext x
    rw [mem_erase,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hne,hx⟩
      exact ⟨⟨(mem_filter.mp hx).1,fun h => hne (internal_pivot hv hs hb h hx).symm⟩,hx⟩
    · rintro ⟨⟨_,h⟩,hx⟩
      exact ⟨fun e => h (e.symm ▸ hb),hx⟩
  rw [← ei,card_erase_add_one (pivot_self hs hb)]


lemma right_pivot_count (hv : UniqueSums A) (hs : S ⊆ A) (ha : a ∈ A\S) :
    (pivots A (stamp (A\S) a)).card = rightDeg (edge A) S a + 1 := by
  rw [left_pivot_count hv sdiff_subset ha, leftDeg,rightDeg,Finset.sdiff_sdiff_eq_self hs]
  congr 2
  exact filter_congr fun b hb => (edge_flip_iff hv hs hb ha).symm


lemma edge_of_used (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
    (ua : Used A a (stamp S b)) (ub : Used A b (stamp (A\S) a)) : edge A S b a := by
  obtain ⟨v,hvA,ev⟩ := ua
  obtain ⟨w,hwA,ew⟩ := ub
  have eq : v + w = A.val := by
    symm
    apply hv le_rfl (hvA.add hwA)
    rw [val_add_word]
    apply add_right_cancel (b := ((a,1) + (b,1) : G × ℕ))
    rw [add_add_add_comm (wordVal v), ← val_cons_word, ← val_cons_word, ev,ew,
      stamp,stamp, add_add_add_comm (wordVal S.val), add_comm (wordVal S.val),
      val_complement hs, add_comm (a,1)]
  have hvle : v ≤ A.val := eq ▸ Multiset.le_add_right v w
  have hnodup := Multiset.nodup_of_le hvle A.nodup
  have ha' := (mem_sdiff.mp ha).1
  have hav : a ∈ v := by
    by_contra h
    have hc : a ::ₘ v ≤ A.val := (Multiset.le_iff_subset
      (Multiset.nodup_cons.mpr ⟨h,hnodup⟩)).mpr fun x hx => hvA.cons ha' x hx
    exact stamp_not_subset hv hs hb hc ev
  exact mem_filter.mpr ⟨ha', ⟨v,hnodup⟩, val_le_iff.mp hvle, hav, (val_cons_word ..).symm.trans ev⟩

end
end FormalCuts
end

-- Adapted from FormalCuts.Index.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S P Q : Finset G} {a b : G}

def onPair (A : Finset G) (b a : G) :=
  A.powerset.filter (fun S => b ∈ S ∧ a ∉ S)

lemma sumCuts_by_pair (A : Finset G) (f : Finset G → G → G → ℝ) :
    sumCuts A f = ∑ b ∈ A, ∑ a ∈ A.erase b, ∑ S ∈ onPair A b a, f S b a := by
  let g (S : Finset G) (b a : G) := if b ∈ S ∧ a ∉ S then f S b a else 0
  have swap (S : Finset G) (hs : S ⊆ A) :
      ∑ b ∈ S, ∑ a ∈ A\S, f S b a = ∑ b ∈ A, ∑ a ∈ A.erase b, g S b a := by
    symm
    calc
      _ = ∑ b ∈ A with b ∈ S, ∑ a ∈ A.erase b, g S b a := by
        rw [sum_filter]
        refine sum_congr rfl fun b _ => ?_
        by_cases h : b ∈ S <;> simp [h,g]
      _ = _ := by
        have h : A.filter (fun b => b ∈ S) = S := by
          ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
        rw [h]
        refine sum_congr rfl fun b hb => ?_
        have e : (A.erase b).filter (fun a => a ∉ S) = A\S := by
          ext x
          simp only [mem_sdiff,mem_filter,mem_erase]
          exact ⟨fun h => ⟨h.1.2,h.2⟩,
            fun h => ⟨⟨fun xeq => h.2 (xeq.symm ▸ hb),h.1⟩,h.2⟩⟩
        rw [← e,sum_filter]
        simp only [g,hb,true_and]
  calc
    _ = ∑ S ∈ A.powerset, ∑ b ∈ A, ∑ a ∈ A.erase b, g S b a :=
      sum_congr rfl fun S h => swap S (mem_powerset.mp h)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      simp only [onPair, sum_filter,g]

def cylinder (A P Q : Finset G) :=
  A.powerset.filter (fun S => P ⊆ S ∧ Disjoint S Q)

theorem cylinder_card (hp : P ⊆ A) (hq : Q ⊆ A) (hd : Disjoint P Q) :
    (cylinder A P Q).card = 2^(A.card-(P.card+Q.card)) := by
  calc
    _ = (A\(P∪Q)).powerset.card := by
      refine card_bij' (fun S _ => S\P) (fun U _ => U∪P) ?_ ?_ ?_ ?_
      · intro S hs
        obtain ⟨hs,hp',hd'⟩ := mem_filter.mp hs
        refine mem_powerset.mpr ?_
        intro x hx
        obtain ⟨hx,hp''⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_powerset.mp hs hx, fun hm =>
          (mem_union.mp hm).elim hp'' (disjoint_left.mp hd' hx)⟩
      · intro U hu
        have h := mem_powerset.mp hu
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (h.trans sdiff_subset) hp),
          subset_union_right, disjoint_left.mpr ?_⟩
        intro x hx xq
        exact (mem_union.mp hx).elim (fun k => (mem_sdiff.mp (h k)).2 (mem_union_right P xq))
          (fun k => disjoint_left.mp hd k xq)
      · intro S hs
        exact sdiff_union_of_subset (mem_filter.mp hs).2.1
      · intro U hu
        have h := mem_powerset.mp hu
        ext x
        rw [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_right h.2, fun hx =>
          ⟨.inl hx,fun xp => (mem_sdiff.mp (h hx)).2 (mem_union_left Q xp)⟩⟩
    _ = _ := by
      rw [card_powerset, card_sdiff_of_subset (union_subset hp hq), card_union_of_disjoint hd]

lemma cylinder_onPair (A P Q : Finset G) (b a : G) :
    (onPair A b a).filter (fun S => P ⊆ S ∧ Disjoint S Q) = cylinder A (insert b P) (insert a Q) := by
  ext S
  simp only [onPair, cylinder, mem_filter, insert_subset_iff, disjoint_insert_right]
  tauto

end
end FormalCuts
end

-- Adapted from FormalRows.Uniform.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

open scoped Classical in
def ind (p : Prop) : ℚ := if p then 1 else 0

@[simp] theorem ind_true {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem ind_false {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p <;> simp [hp]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg q

section Mean
variable {Ω ι : Type*} [Fintype Ω]

def mean (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω

def prob (E : Ω → Prop) : ℚ := mean (fun ω => ind (E ω))

theorem mean_mono {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) (by positivity)

@[simp] theorem mean_const [Nonempty Ω] (q : ℚ) : mean (fun _ : Ω => q) = q := by
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ q hc]

theorem mean_sum (s : Finset ι) (f : ι → Ω → ℚ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

theorem mean_add (f g : Ω → ℚ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_mul (q : ℚ) (f : Ω → ℚ) :
    mean (fun ω => q * f ω) = q * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem prob_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by rw [show E = F from funext (fun ω => propext (h ω))]

theorem prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := mean_mono (fun ω => ind_mono (h ω))

theorem prob_nonneg (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob mean
  exact div_nonneg (sum_nonneg (fun _ _ => ind_nonneg _)) (by positivity)

@[simp] theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  simp [prob]

theorem prob_le_sum {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω → ∃ i ∈ s, F i ω) : prob E ≤ ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  apply mean_mono
  intro ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := h ω hω
    exact (ind_mono (fun _ => hF)).trans (single_le_sum (f := fun j => ind (F j ω))
      (fun _ _ => ind_nonneg _) hi)
  · rw [ind_false hω]
    exact sum_nonneg (fun _ _ => ind_nonneg _)

theorem prob_partition {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω ↔ ∃ i ∈ s, F i ω)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    prob E = ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  congr 1
  funext ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := (h ω).mp hω
    rw [sum_eq_single_of_mem i hi, ind_true hω, ind_true hF]
    intro j hj hji
    exact ind_false (fun hFj => hji (unique ω j hj i hi hFj hF))
  · rw [ind_false hω]
    exact (sum_eq_zero (fun i hi => ind_false (fun hFi => hω ((h ω).mpr ⟨i,hi,hFi⟩)))).symm

theorem prob_disjoint_sum_le [Nonempty Ω] (s : Finset ι) (F : ι → Ω → Prop)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    ∑ i ∈ s, prob (F i) ≤ 1 := by
  rw [← prob_partition (E := fun ω => ∃ i ∈ s, F i ω) s F (fun _ => Iff.rfl) unique,
    ← prob_true (Ω := Ω)]
  exact prob_mono fun _ _ => trivial

end Mean


abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

variable {α : Type*} [Fintype α] [DecidableEq α]

instance rankingNonempty (α : Type*) [Fintype α] : Nonempty (Ranking α) :=
  ⟨Fintype.equivFin α⟩

def flipAt (x y : α) (σ : Ranking α) : Ranking α := (Equiv.swap x y).trans σ

@[simp] theorem flipAt_apply (x y z : α) (σ : Ranking α) :
    flipAt x y σ z = σ (Equiv.swap x y z) := rfl

@[simp] theorem flipAt_twice (x y : α) (σ : Ranking α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext i
  simp

theorem prob_flip (x y : α) (E : Ranking α → Prop) :
    prob (fun σ => E (flipAt x y σ)) = prob E := by
  let e : Equiv.Perm (Ranking α) :=
    ⟨flipAt x y, flipAt x y, flipAt_twice x y, flipAt_twice x y⟩
  unfold prob mean
  exact congrArg (fun q : ℚ => q / Fintype.card (Ranking α))
    (Equiv.sum_comp e (fun σ => ind (E σ)))

omit [Fintype α] in
theorem swap_mem {x y : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) {z : α}
    (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
  by_cases h : z = x
  · simpa [h] using hy
  by_cases k : z = y
  · simpa [k] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne h k]

def Stable (S : Finset α) (E : Ranking α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ σ, E (flipAt x y σ) ↔ E σ

theorem Stable.mono {S T : Finset α} {E : Ranking α → Prop}
    (h : Stable S E) (ht : T ⊆ S) : Stable T E :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem Stable.and {S : Finset α} {E F : Ranking α → Prop}
    (he : Stable S E) (hf : Stable S F) : Stable S (fun σ => E σ ∧ F σ) :=
  fun x hx y hy σ => and_congr (he x hx y hy σ) (hf x hx y hy σ)


def Extreme (first : Bool) (σ : Ranking α) (S : Finset α) (x : α) : Prop :=
  ∀ y ∈ S, if first then σ x ≤ σ y else σ y ≤ σ x

omit [DecidableEq α] in
theorem extreme_exists (first : Bool) (σ : Ranking α) (S : Finset α) (hne : S.Nonempty) :
    ∃ x ∈ S, Extreme first σ S x := by
  cases first
  · simpa [Extreme] using S.exists_max_image (fun x => σ x) hne
  · simpa [Extreme] using S.exists_min_image (fun x => σ x) hne

omit [DecidableEq α] in
theorem extreme_unique {first : Bool} {σ : Ranking α} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (ex : Extreme first σ S x) (ey : Extreme first σ S y) :
    x = y := by
  have h := ex y hy
  have k := ey x hx
  apply σ.injective
  cases first <;> simp only [Bool.false_eq_true, if_false, if_true] at h k
  · exact le_antisymm k h
  · exact le_antisymm h k

theorem extreme_flip {first : Bool} {x y z : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S)
    (σ : Ranking α) :
    Extreme first (flipAt x y σ) S z ↔ Extreme first σ S (Equiv.swap x y z) := by
  constructor
  · intro h t ht
    simpa only [flipAt_apply, Equiv.swap_apply_self] using h _ (swap_mem hx hy ht)
  · intro h t ht
    exact h _ (swap_mem hx hy ht)

theorem extreme_stable {x : α} {S T : Finset α} (hT : T ⊆ S) (hx : x ∉ T)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hxz : x ≠ z := fun e => hx (e.symm ▸ hz)
  change Extreme first (flipAt y z σ) S x ↔ Extreme first σ S x
  rw [extreme_flip (hT hy) (hT hz), Equiv.swap_apply_of_ne_of_ne hxy hxz]

theorem extreme_stable_off {x : α} {S T : Finset α} (hx : x ∈ S) (hd : Disjoint T S)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have fixed (u : α) (hu : u ∈ S) : flipAt y z σ u = σ u := by
    have ne (v : α) (hv : v ∈ T) : u ≠ v :=
      fun h => disjoint_left.mp hd hv (h ▸ hu)
    rw [flipAt_apply, Equiv.swap_apply_of_ne_of_ne (ne y hy) (ne z hz)]
  unfold Extreme
  exact forall_congr' (fun u => forall_congr' (fun hu => by rw [fixed x hx, fixed u hu]))

theorem prob_extreme {S : Finset α} {x : α} {E : Ranking α → Prop}
    (he : Stable S E) (first : Bool) (hx : x ∈ S) :
    (S.card : ℚ) * prob (fun σ => E σ ∧ Extreme first σ S x) = prob E := by
  let F (u : α) (σ : Ranking α) := E σ ∧ Extreme first σ S u
  have same (y : α) (hy : y ∈ S) : prob (F y) = prob (F x) := by
    rw [← prob_flip x y (F y)]
    apply prob_congr
    intro σ
    unfold F
    rw [he x hx y hy, extreme_flip hx hy, Equiv.swap_apply_right]
  have partition := prob_partition (E := E) S F (by
    intro σ
    constructor
    · intro h
      obtain ⟨u,hu,hu'⟩ := extreme_exists first σ S ⟨x,hx⟩
      exact ⟨u,hu,h,hu'⟩
    · rintro ⟨u,_,h,_⟩
      exact h) (fun _ _ hi _ hj hf hg => extreme_unique hi hj hf.2 hg.2)
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul] at partition
  exact partition.symm

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Permutation.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def cost (p q : ℕ) : ℚ := 1 / ((p+q).choose p : ℚ)
def mass (p q : ℕ) : ℚ := 1 / (2 : ℚ)^(p+q)
def ratio (p q : ℕ) : ℚ := ((p+q).choose p : ℚ) / 2^(p+q)

theorem choose_pos (p q : ℕ) : (0 : ℚ) < (p+q).choose p := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)

theorem cost_pos (p q : ℕ) : 0 < cost p q :=
  div_pos one_pos (choose_pos p q)

theorem ratio_mul_cost (p q : ℕ) : ratio p q * cost p q = mass p q := by
  have hc := (choose_pos p q).ne'
  unfold ratio cost mass
  field_simp

variable {α ι : Type*}

def Crossing (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ P i, x ∈ Q j

theorem Crossing.mono {s t : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (ht : t ⊆ s) : Crossing t P Q :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem Crossing.symm {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) : Crossing s Q P := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h j hj i hi hne.symm
  exact ⟨x,hy,hx⟩

theorem Crossing.strip [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (U : Finset α)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ Q j → x ∉ U) :
    Crossing s (fun i => P i \ U) (fun i => Q i \ U) := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h i hi j hj hne
  have no := hu i hi j hj x hx hy
  exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩,mem_sdiff.mpr ⟨hy,no⟩⟩

variable [Fintype α]

def Sep (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, σ x < σ y

theorem Sep.mono {σ : Ranking α} {P Q P' Q' : Finset α}
    (h : Sep σ P Q) (hl : P' ⊆ P) (hr : Q' ⊆ Q) : Sep σ P' Q' :=
  fun x hx y hy => h x (hl hx) y (hr hy)

theorem Crossing.unique_sep {s : Finset ι} {P Q : ι → Finset α} (h : Crossing s P Q)
    (σ : Ranking α) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
    (h1 : Sep σ (P i) (Q i)) (h2 : Sep σ (P j) (Q j)) : i = j := by
  by_contra ne
  obtain ⟨x,hx,hy⟩ := h i hi j hj ne
  obtain ⟨y,hz,hw⟩ := h j hj i hi (Ne.symm ne)
  exact lt_asymm (h1 x hx y hw) (h2 y hz x hy)

variable [DecidableEq α]

theorem sep_stable {S P Q : Finset α} (hp : S ⊆ P ∨ Disjoint S P)
    (hq : S ⊆ Q ∨ Disjoint S Q) : Stable S (fun σ => Sep σ P Q) := by
  intro x hx y hy σ
  have good (A : Finset α) (ha : S ⊆ A ∨ Disjoint S A) {z : α} (hz : z ∈ A) :
      Equiv.swap x y z ∈ A := by
    rcases ha with h | h
    · exact swap_mem (h hx) (h hy) hz
    · have hne (u : α) (hu : u ∈ S) : z ≠ u :=
        fun e => disjoint_left.mp h hu (e ▸ hz)
      rwa [Equiv.swap_apply_of_ne_of_ne (hne _ hx) (hne _ hy)]
  have step (τ : Ranking α) (h : Sep τ P Q) : Sep (flipAt x y τ) P Q :=
    fun a ha b hb => h _ (good _ hp ha) _ (good _ hq hb)
  exact ⟨fun h => by simpa only [flipAt_twice] using step _ h, step σ⟩

private theorem sep_first_iff {σ : Ranking α} {P Q : Finset α} (hd : Disjoint P Q)
    (hne : P.Nonempty) :
    Sep σ P Q ↔ ∃ x ∈ P, Extreme true σ (P ∪ Q) x ∧ Sep σ (P.erase x) Q := by
  constructor
  · intro h
    obtain ⟨x,hx,hmin⟩ := P.exists_min_image (fun x => σ x) hne
    refine ⟨x,hx,?_,h.mono (erase_subset _ _) (Subset.refl _)⟩
    intro y hy
    simp only [if_true]
    rcases mem_union.mp hy with hy | hy
    · exact hmin y hy
    · exact (h x hx y hy).le
  · rintro ⟨x,hx,e,h⟩ a ha b hb
    by_cases hax : a = x
    · subst a
      have le : σ x ≤ σ b := e b (mem_union_right _ hb)
      exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ hb))
    · exact h a (mem_erase.mpr ⟨hax,ha⟩) b hb

private theorem choose_step {p : ℕ} (h : p ≠ 0) (q : ℕ) :
    (p : ℚ) * (p+q).choose p =
    ((p+q : ℕ) : ℚ) * (p-1+q).choose (p-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  norm_cast
  rw [Nat.succ_sub_one, Nat.succ_add, mul_comm, ← Nat.add_one_mul_choose_eq]

theorem prob_sep_mul_of_stable (P Q : Finset α) (E : Ranking α → Prop)
    (hd : Disjoint P Q) (hE : Stable (P ∪ Q) E) :
    ((P.card+Q.card).choose P.card : ℚ) * prob (fun σ => E σ ∧ Sep σ P Q) = prob E := by
  induction P using Finset.strongInductionOn generalizing E with
  | _ P ih =>
    by_cases hn : P = ∅
    · simp [hn, Sep]
    have hne := nonempty_iff_ne_empty.mpr hn
    have hc := card_pos.mpr hne
    let U := P ∪ Q
    let B (x : α) (σ : Ranking α) := E σ ∧ Extreme true σ U x
    let F (x : α) (σ : Ranking α) := B x σ ∧ Sep σ (P.erase x) Q
    have partition :
        prob (fun σ => E σ ∧ Sep σ P Q) = ∑ x ∈ P, prob (F x) := by
      apply prob_partition
      · intro σ
        rw [sep_first_iff hd hne]
        constructor
        · rintro ⟨e,x,hx,a,b⟩
          exact ⟨x,hx,⟨e,a⟩,b⟩
        · rintro ⟨x,hx,⟨e,a⟩,b⟩
          exact ⟨e,x,hx,a,b⟩
      · intro σ x hx y hy a b
        exact extreme_unique (mem_union_left _ hx) (mem_union_left _ hy) a.1.2 b.1.2
    have count (x : α) (hx : x ∈ P) :
        ((P.card+Q.card : ℕ) : ℚ) * (((P.card-1+Q.card).choose (P.card-1) : ℚ) *
          prob (F x)) = prob E := by
      have sub : P.erase x ∪ Q ⊆ U := union_subset_union (erase_subset _ _) (Subset.refl _)
      have off : x ∉ P.erase x ∪ Q := by simp [disjoint_left.mp hd hx]
      have stable : Stable (P.erase x ∪ Q) (B x) :=
        (hE.mono sub).and (extreme_stable sub off true)
      have h := ih (P.erase x) (erase_ssubset hx) (B x)
        (hd.mono_left (erase_subset _ _)) stable
      rw [card_erase_of_mem hx] at h
      unfold F
      rw [h, ← card_union_of_disjoint hd]
      exact prob_extreme hE true (mem_union_left _ hx)
    apply mul_left_cancel₀ (show (P.card : ℚ) ≠ 0 by positivity)
    rw [partition, ← mul_assoc, choose_step hc.ne', mul_assoc, mul_sum]
    simp_rw [mul_sum]
    rw [sum_congr rfl count, sum_const, nsmul_eq_mul]

theorem prob_sep (P Q : Finset α) (hd : Disjoint P Q) :
    prob (fun σ => Sep σ P Q) = cost P.card Q.card := by
  have h := prob_sep_mul_of_stable P Q (fun _ => True) hd (fun _ _ _ _ _ => Iff.rfl)
  simp only [true_and, prob_true] at h
  exact (eq_div_iff (choose_pos _ _).ne').mpr ((mul_comm _ _).trans h)

theorem bollobas {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    ∑ i ∈ s, cost (P i).card (Q i).card ≤ 1 := by
  calc
    _ = ∑ i ∈ s, prob (fun σ => Sep σ (P i) (Q i)) :=
      sum_congr rfl (fun i hi => (prob_sep _ _ (hd i hi)).symm)
    _ ≤ 1 := prob_disjoint_sum_le _ _ h.unique_sep

theorem mass_bound {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q)
    {c : ℚ} (hc : 0 ≤ c) (hr : ∀ i ∈ s, ratio (P i).card (Q i).card ≤ c) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost]
      exact mul_le_mul_of_nonneg_right (hr i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right hc (bollobas hd h)

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Ratios.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

theorem ratio_from {k : ℕ} {c : ℚ} (hc : 0 ≤ c)
    (base : (k.choose (k / 2) : ℚ) ≤ c * 2^k)
    {p q : ℕ} (size : k ≤ p + q) : ratio p q ≤ c := by
  have bound (n : ℕ) (hn : k ≤ n) : ∀ i : ℕ, (n.choose i : ℚ) ≤ c * 2^n := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro i
      exact (show (k.choose i : ℚ) ≤ k.choose (k/2) by
        exact_mod_cast Nat.choose_le_middle i k).trans base
    | succ n _ ih =>
      intro i
      rw [pow_succ]
      have h : 0 ≤ c * 2^n := by positivity
      cases i with
      | zero =>
        have hz := ih 0
        simp only [Nat.choose_zero_right, Nat.cast_one] at hz ⊢
        linarith
      | succ i =>
        rw [Nat.choose_succ_succ, Nat.cast_add]
        linarith [ih i, ih (i+1)]
  exact (div_le_iff₀ (by positivity : 0 < (2:ℚ)^(p+q))).mpr (bound _ size p)

theorem ratio_three {p q : ℕ} (h : 3 ≤ p+q) : ratio p q ≤ 3/8 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_five {p q : ℕ} (h : 5 ≤ p+q) : ratio p q ≤ 5/16 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_four_except {p q : ℕ} (h : 4 ≤ p+q) (no : ¬(p = 2 ∧ q = 2)) :
    ratio p q ≤ 5/16 := by
  by_cases big : 5 ≤ p+q
  · exact ratio_five big
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]

theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring


def interleave (p q i j : ℕ) : ℚ :=
  (((p+q).choose p : ℚ) * (i+j).choose i) / ((p+i+(q+j)).choose (p+i) : ℚ)

theorem interleave_cost (p q i j : ℕ) :
    cost (p+i) (q+j) = interleave p q i j * cost p q * cost i j := by
  have hp := (choose_pos p q).ne'
  have hi := (choose_pos i j).ne'
  have ha := (choose_pos (p+i) (q+j)).ne'
  unfold cost interleave
  field_simp

theorem interleave_bound {p q : ℕ} {c : ℚ}
    (hc : 0 ≤ c) (a : interleave p q 1 0 ≤ c) (b : interleave p q 0 1 ≤ c)
    {i j : ℕ} (h : 1 ≤ i+j) : interleave p q i j ≤ c := by
  have criterion (u v : ℕ) : interleave p q u v ≤ c ↔
      ((p+q).choose p : ℚ) * (u+v).choose u ≤ c * (p+u+(q+v)).choose (p+u) :=
    div_le_iff₀ (choose_pos (p+u) (q+v))
  rw [criterion] at a b ⊢
  induction i generalizing j with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero] at b ⊢
    exact b.trans (mul_le_mul_of_nonneg_left (by
      exact_mod_cast Nat.choose_le_choose p (show p+(q+1) ≤ p+(q+j) by omega)) hc)
  | succ i ih =>
    induction j with
    | zero =>
      simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one] at a ⊢
      rw [Nat.choose_symm_add (a:=p+1) (b:=q)] at a
      rw [Nat.choose_symm_add (a:=p+i.succ) (b:=q)]
      exact a.trans (mul_le_mul_of_nonneg_left (by
        exact_mod_cast Nat.choose_le_choose q (show p+1+q ≤ p+i.succ+q by omega)) hc)
    | succ j ihj =>
      have x := ih (j:=j+1) (by omega)
      have y := ihj (by omega)
      rw [show i.succ+j.succ = (i+j.succ).succ by omega,
          Nat.choose_succ_succ, Nat.cast_add, mul_add,
          show p+i.succ+(q+j.succ) = (p+i+(q+j.succ)).succ by omega,
          show p+i.succ = (p+i).succ by omega,
          Nat.choose_succ_succ, Nat.cast_add, mul_add]
      rw [show i.succ+j = i+j.succ by omega,
          show p+i.succ+(q+j) = p+i+(q+j.succ) by omega] at y
      exact add_le_add x y

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Fixed.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

structure Board (A : Finset (ZMod N)) : Prop where
  valid : Valid A
  double : ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y

def disp {G : Type*} [AddCommGroup G] (P Q : Finset G) : G := P.val.sum - Q.val.sum

structure Rows (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) : Prop where
  pos : ∀ i ∈ s, P i ⊆ A
  neg : ∀ i ∈ s, Q i ⊆ A
  disj : ∀ i ∈ s, Disjoint (P i) (Q i)
  inj : ∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j

structure Fixed (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Rows A s P Q where
  shift : ∀ i ∈ s, disp (P i) (Q i) = z

theorem Rows.mono (h : Rows A s P Q) (ht : t ⊆ s) : Rows A t P Q where
  pos i hi := h.pos i (ht hi)
  neg i hi := h.neg i (ht hi)
  disj i hi := h.disj i (ht hi)
  inj i hi j hj := h.inj i (ht hi) j (ht hj)

theorem Fixed.mono (h : Fixed A s P Q z) (ht : t ⊆ s) : Fixed A t P Q z where
  toRows := h.toRows.mono ht
  shift i hi := h.shift i (ht hi)

theorem Fixed.symm (h : Fixed A s P Q z) : Fixed A s Q P (-z) where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj eq eq' := h.inj i hi j hj eq' eq
  shift i hi := by rw [← h.shift i hi]; exact (neg_sub _ _).symm

theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm

theorem cross_of_disp (hv : Valid A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (size : L.card + T.card = S.card + R.card)
    (shift : disp L R = disp S T)
    (distinct : L = S → R = T → False) : ∃ x ∈ L, x ∈ T := by
  apply not_disjoint_iff.mp
  intro ht
  have sub : L.val + T.val ≤ A.val := by
    change (L.disjUnion T ht).val ≤ A.val
    apply val_le_iff.mpr
    intro x hx
    exact (mem_disjUnion.mp hx).elim (fun k => hL k) (fun k => hT k)
  have incl : ∀ x ∈ S.val + R.val, x ∈ A := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (fun k => hS k) (fun k => hR k)
  have eq : S.val + R.val = L.val + T.val := by
    apply subword_eq_of_valid hv sub incl
    · rw [Multiset.card_add, Multiset.card_add]
      exact size.symm
    · rw [Multiset.sum_add, Multiset.sum_add]
      exact (sub_eq_sub_iff_add_eq_add.mp shift).symm
  have ls : L = S := by
    ext x
    constructor
    · intro hx
      have hy : x ∈ S.val + R.val := eq.symm ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp hd hx)
    · intro hx
      have hy : x ∈ L.val + T.val := eq ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp he hx)
  rw [ls] at eq
  exact distinct ls (val_inj.mp (add_left_cancel eq))

theorem Fixed.crossing (h : Fixed A s P Q z) (hv : Valid A)
    (gain : ∀ i ∈ s, ∀ j ∈ s, (P i).card + (Q j).card = (P j).card + (Q i).card) :
    Crossing s P Q := by
  intro i hi j hj hne
  exact cross_of_disp hv (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (gain i hi j hj)
    ((h.shift i hi).trans (h.shift j hj).symm) (fun p q => hne (h.inj i hi j hj p q))

theorem Fixed.crossing_of_gain (h : Fixed A s P Q z) (hv : Valid A)
    {k : ℕ} (gain : ∀ i ∈ s, (P i).card = (Q i).card + k) :
    Crossing s P Q :=
  h.crossing hv (fun i hi j hj => by rw [gain i hi, gain j hj]; omega)

theorem Fixed.crossing_of_balanced (h : Fixed A s P Q z) (hv : Valid A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Crossing s P Q :=
  h.crossing_of_gain hv (k := 0) bal

theorem Board.difference (h : Board A) {x y u v : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hne : x ≠ y) (hne' : u ≠ v) (eq : x-y = u-v) : x = u ∧ y = v := by
  by_contra no
  have sep : Disjoint ({x} : Finset _) {y} := by simp [hne]
  have sep' : Disjoint ({u} : Finset _) {v} := by simp [hne']
  have diff : disp {x} {y} = disp {u} {v} := by simpa [disp, val_sum_id] using eq
  have neq : ({x} : Finset _) = {u} → ({y} : Finset _) = {v} → False :=
    fun p q => no ⟨singleton_inj.mp p, singleton_inj.mp q⟩
  have one := cross_of_disp h.valid (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv)
    sep sep' (by simp) diff neq
  have two := cross_of_disp h.valid (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    sep' sep (by simp) diff.symm (fun p q => neq p.symm q.symm)
  obtain rfl : x = v := by simpa using one
  obtain rfl : u = y := by simpa using two
  exact hne (h.double _ hx _ hy (sub_eq_sub_iff_add_eq_add.mp eq))

theorem Board.singleton_unique (h : Board A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (l : L.card = 1) (r : R.card = 1) (a : S.card = 1) (b : T.card = 1)
    (eq : disp L R = disp S T) : L = S ∧ R = T := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp l
  obtain ⟨y,rfl⟩ := card_eq_one.mp r
  obtain ⟨u,rfl⟩ := card_eq_one.mp a
  obtain ⟨v,rfl⟩ := card_eq_one.mp b
  simp only [singleton_subset_iff] at hL hR hS hT
  simp [disp] at eq
  obtain ⟨rfl,rfl⟩ := h.difference hL hR hS hT (by simpa using hd) (by simpa using he) eq
  exact ⟨rfl,rfl⟩

theorem Fixed.singleton_bound (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 1) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (hp i hi) (hq i hi) (hp j hj) (hq j hj)
    ((h.shift i hi).trans (h.shift j hj).symm)
  exact h.inj i hi j hj eq.1 eq.2

theorem disp_strip {G : Type*} [AddCommGroup G] [DecidableEq G]
    {L R X Y : Finset G} (hl : X ⊆ L) (hr : Y ⊆ R) :
    disp (L \ X) (R \ Y) = disp L R - disp X Y := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f := fun x => x) hl, ← sum_sdiff (f := fun x => x) hr]
  abel

theorem Fixed.strip (h : Fixed A s P Q z) {X Y : Finset (ZMod N)}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Fixed A s (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi), ← sdiff_union_of_subset (hx j hj), p])
    (by rw [← sdiff_union_of_subset (hy i hi), ← sdiff_union_of_subset (hy j hj), q])
  shift i hi := by
    rw [disp_strip (hx i hi) (hy i hi), h.shift i hi]

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalCuts.Exchange.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

open Research.Modulus.SignedRows
variable {P Q U V : Finset G}

def dblStamp (b : G) (U : Finset G) := wordVal U.val + (b+b,2)

structure Exterior (A : Finset G) (b a : G) (U : Finset G) : Prop where
  sub : U ⊆ A
  out_b : b ∉ U
  out_a : a ∉ U

structure ProperRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : Exterior A b a P
  neg : Exterior A b a Q
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q

def proper (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun t => ProperRow A b a t.1 t.2)

omit [DecidableEq G] in
lemma mem_proper {i : Finset G × Finset G} :
    i ∈ proper A b a ↔ ProperRow A b a i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos.sub, mem_powerset.mpr h.neg.sub⟩

omit [DecidableEq G] in
lemma dblStamp_iff :
    dblStamp b P = dblStamp a Q ↔
      P.card = Q.card ∧ b+b+P.val.sum = a+a+Q.val.sum := by
  simp only [dblStamp,wordVal, Prod.mk_add_mk, Prod.mk.injEq, add_left_inj]
  rw [and_comm, add_comm (b+b), add_comm (a+a)]
  rfl

omit [DecidableEq G] in
lemma ProperRow.balanced (h : ProperRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1

omit [DecidableEq G] in
lemma ProperRow.eq (h : ProperRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2

omit [DecidableEq G] in
lemma ProperRow.symm (h : ProperRow A b a P Q) : ProperRow A a b Q P :=
  ⟨⟨h.neg.sub,h.neg.out_a,h.neg.out_b⟩, ⟨h.pos.sub,h.pos.out_a,h.pos.out_b⟩,
    h.disj.symm,h.equal.symm⟩

theorem proper_fixed {M : ℕ} (D : Finset (ZMod M)) (x y : ZMod M) :
    Fixed D (proper D x y) Prod.fst Prod.snd ((y+y)-(x+x)) where
  pos _ hi := (mem_proper.mp hi).pos.sub
  neg _ hi := (mem_proper.mp hi).neg.sub
  disj _ hi := (mem_proper.mp hi).disj
  inj _ _ _ _ hp hq := Prod.ext hp hq
  shift i hi := by
    unfold disp
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (x+x)]
    exact (mem_proper.mp hi).eq

lemma stamp_to_dblStamp (hb : b ∈ S) : stamp S b = dblStamp b (S.erase b) := by
  have eq : b ::ₘ (S.erase b).val = S.val := by rw [erase_val, Multiset.cons_erase hb]
  unfold stamp dblStamp
  rw [← eq, val_cons_word, add_assoc]
  rfl

lemma cancel_masks (h : dblStamp b U = dblStamp a V) :
    dblStamp b (U\V) = dblStamp a (V\U) := by
  have hu := val_complement (A:=U) (S:=U∩V) inter_subset_left
  have hv := val_complement (A:=V) (S:=U∩V) inter_subset_right
  rw [sdiff_inter_self_left] at hu
  rw [sdiff_inter_self_right] at hv
  apply add_right_cancel (b:=wordVal (U∩V).val)
  unfold dblStamp
  rw [add_right_comm, hu, add_right_comm _ (a+a,2), hv]
  exact h

omit [AddCommGroup G] in
lemma Exterior.sdiff (h : Exterior A b a U) (V : Finset G) : Exterior A b a (U\V) :=
  ⟨sdiff_subset.trans h.sub, fun k => h.out_b (mem_sdiff.mp k).1,
    fun k => h.out_a (mem_sdiff.mp k).1⟩

lemma proper_of_edge (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∉ S)
    (e : edge A S b a) :
    ∃ i ∈ proper A b a, i.1 ⊆ S ∧ Disjoint S i.2 := by
  obtain ⟨_,T,ht,hat,eq⟩ := mem_filter.mp e
  have hbt : b ∉ T := by
    intro hbt
    have e' : edge A T a b := by rw [edge, eq]; exact pivot_self hs hb
    exact ha (internal_pivot hv ht hat hbt e' ▸ hb)
  let U := S.erase b
  let V := T.erase a
  have hu : Exterior A b a U :=
    ⟨(erase_subset b S).trans hs, notMem_erase b S, fun h => ha (mem_erase.mp h).2⟩
  have hv' : Exterior A b a V :=
    ⟨(erase_subset a T).trans ht, fun h => hbt (mem_erase.mp h).2, notMem_erase a T⟩
  have de : dblStamp b U = dblStamp a V := by
    rw [← stamp_to_dblStamp hb, ← stamp_to_dblStamp hat, eq]
  have hrow : ProperRow A b a (U\V) (V\U) := by
    refine ⟨hu.sdiff _, hv'.sdiff _, disjoint_left.mpr ?_, cancel_masks de⟩
    exact fun _ hx hx' => (mem_sdiff.mp hx).2 (mem_sdiff.mp hx').1
  refine ⟨(U\V,V\U),mem_proper.mpr hrow, sdiff_subset.trans (erase_subset ..),
    disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨xv,xu⟩ := mem_sdiff.mp hx'
  exact xu (mem_erase.mpr ⟨fun h => hv'.out_b (h ▸ xv),hx⟩)

lemma edge_of_proper (hs : S ⊆ A) (ha : a ∈ A\S) (hb : b ∈ S)
    (h : ProperRow A b a P Q) (hp : P ⊆ S) (hq : Disjoint S Q) : edge A S b a := by
  let B := insert b P
  let C := insert a Q
  have hB : B ⊆ S := insert_subset hb hp
  have hC : C ⊆ A := insert_subset (mem_sdiff.mp ha).1 h.neg.sub
  have hSC : Disjoint S C := disjoint_insert_right.mpr ⟨(mem_sdiff.mp ha).2,hq⟩
  have d : Disjoint (S\B) C := hSC.mono_left sdiff_subset
  have eq : stamp C a = stamp B b := by
    rw [stamp_to_dblStamp (S:=C) (mem_insert_self ..),
      stamp_to_dblStamp (S:=B) (mem_insert_self ..), erase_insert h.neg.out_a,
      erase_insert h.pos.out_b]
    exact h.equal.symm
  let T := (S\B).disjUnion C d
  have ht : T ⊆ A := by
    intro x hx
    exact (mem_disjUnion.mp hx).elim (fun k => hs (mem_sdiff.mp k).1) (fun k => hC k)
  refine mem_filter.mpr ⟨(mem_sdiff.mp ha).1,T,ht,
    mem_disjUnion.mpr (.inr (mem_insert_self ..)),?_⟩
  change wordVal ((S\B).val + C.val) + (a,1) = wordVal S.val + (b,1)
  unfold stamp at eq
  rw [val_add_word,add_assoc,eq,← add_assoc,val_complement hB]

lemma ProperRow.pinned (h : ProperRow A b a P Q) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.neg.out_b], h.pos.out_a,h.disj⟩

lemma row_count (h : ProperRow A b a P Q) (ha : a ∈ A.erase b) (hb : b ∈ A) :
    ((onPair A b a).filter (fun S => P ⊆ S ∧ Disjoint S Q)).card =
      2^(A.card-(P.card+Q.card+2)) := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rw [cylinder_onPair,cylinder_card (insert_subset hb h.pos.sub) (insert_subset ha h.neg.sub)
    (h.pinned hne), card_insert_of_notMem h.pos.out_b,card_insert_of_notMem h.neg.out_a]
  rw [show P.card+1+(Q.card+1) = P.card+Q.card+2 by omega]

lemma row_size (h : ProperRow A b a P Q) (ha : a ∈ A.erase b) (hb : b ∈ A) :
    P.card + Q.card + 2 ≤ A.card := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  have hn := card_le_card (union_subset (insert_subset hb h.pos.sub) (insert_subset ha h.neg.sub))
  rw [card_union_of_disjoint (h.pinned hne),card_insert_of_notMem h.pos.out_b,
    card_insert_of_notMem h.neg.out_a] at hn
  omega

end
end FormalCuts
end

-- Adapted from FormalLayers.Family.lean
section
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A P Q U V : Finset G} {a b : G} {t r : ℕ}

structure FullRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : P ⊆ A
  neg : Q ⊆ A
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q

omit [DecidableEq G] in
lemma FullRow.balanced (h : FullRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1

omit [DecidableEq G] in
lemma FullRow.eq (h : FullRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2

omit [DecidableEq G] in
lemma FullRow.symm (h : FullRow A b a P Q) : FullRow A a b Q P :=
  ⟨h.neg,h.pos,h.disj.symm,h.equal.symm⟩

omit [DecidableEq G] in
lemma wordVal_double (b : G) (P : Finset G) :
    wordVal (b ::ₘ b ::ₘ P.val) = dblStamp b P := by
  rw [val_cons_word, val_cons_word, add_assoc]
  rfl


lemma avoids_plain (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A) (hout : b ∉ U)
    (he : dblStamp b U = dblStamp a V) : b ∉ V := by
  intro hin
  have sub : b ::ₘ U.val ≤ A.val := by
    refine (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨hout,U.nodup⟩)).mpr ?_
    exact fun x hx => (FormalCuts.Supported.of_sub hu).cons hb x hx
  have sup := (((FormalCuts.Supported.of_sub ((erase_subset b V).trans hv')).cons ha).cons ha)
  have same : wordVal (b ::ₘ U.val) = wordVal (a ::ₘ a ::ₘ (V.erase b).val) := by
    apply add_right_cancel (b := (b,1))
    rw [← val_cons_word,wordVal_double,he,← val_cons_word,← wordVal_double]
    rw [Multiset.cons_swap b a,Multiset.cons_swap b a,erase_val,Multiset.cons_erase hin]
  have h := Multiset.nodup_of_le sub A.nodup
  rw [hv sub sup same] at h
  exact (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..)

lemma FullRow.out_b (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : b ∉ Q := by
  intro hin
  exact avoids_plain hv hb ha h.pos h.neg (fun k => disjoint_left.mp h.disj k hin) h.equal hin

lemma FullRow.out_a (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : a ∉ P := h.symm.out_b hv ha hb

def rowType (b a : G) (P Q : Finset G) : ℕ :=
  (if b ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0)

omit [AddCommGroup G] in
lemma card_insert_indicator (b : G) (P : Finset G) :
    (insert b P).card + (if b ∈ P then 1 else 0) = P.card + 1 := by
  by_cases hb : b ∈ P
  · simp [hb]
  · simp [hb]

lemma FullRow.pinned (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.out_b hv hb ha],h.out_a hv hb ha,h.disj⟩

lemma FullRow.size (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    2 * P.card + 2 ≤ A.card + rowType b a P Q := by
  have hh := card_le_card (union_subset (insert_subset hb h.pos) (insert_subset ha h.neg))
  rw [card_union_of_disjoint (h.pinned hv hb ha hne)] at hh
  have h1 := card_insert_indicator b P
  have h2 := card_insert_indicator a Q
  have h3 := h.balanced
  unfold rowType
  omega

end
end FormalLayers
end

-- Adapted from FormalCuts.Capacity.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

def baseVals (A : Finset G) (a : G) : Finset (G × ℕ) :=
  (A.erase a).powerset.image fun S => wordVal S.val

def unusedStamps (A : Finset G) (a : G) : Finset (G × ℕ) :=
  (stamps A).filter fun z => ¬ Used A a z

def offset (a : G) (z : G × ℕ) : G := z.1 - z.2 • a

lemma baseVals_size (hv : UniqueSums A) (ha : a ∈ A) :
    (baseVals A a).card = 2^(A.card-1) := by
  unfold baseVals
  rw [card_image_of_injOn, card_powerset, card_erase_of_mem ha]
  intro S hs T ht e
  exact same_subset hv ((mem_powerset.mp hs).trans (erase_subset a A))
    ((mem_powerset.mp ht).trans (erase_subset a A)) e

lemma baseVals_disjoint (hv : UniqueSums A) (a : G) :
    Disjoint (baseVals A a) (unusedStamps A a) := by
  refine disjoint_left.mpr ?_
  intro z hz h
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨T,ht,b,hb,e⟩ := mem_stamps.mp (mem_filter.mp h).1
  exact stamp_not_subset hv ht hb
    (val_le_iff.mpr ((mem_powerset.mp hs).trans (erase_subset a A))) e.symm

lemma unused_union (hv : UniqueSums A) (ha : a ∈ A)
    (hz : z ∈ baseVals A a ∪ unusedStamps A a) :
    (∃ w, Supported A w ∧ wordVal w = z) ∧ ¬ Used A a z := by
  rcases mem_union.mp hz with hb | hu
  · obtain ⟨S,hs,rfl⟩ := mem_image.mp hb
    have hs' := mem_powerset.mp hs
    have sub := hs'.trans (erase_subset a A)
    refine ⟨⟨S.val, Supported.of_sub sub,rfl⟩, ?_⟩
    rintro ⟨w,hw,h⟩
    have eq := hv (val_le_iff.mpr sub) (hw.cons ha) h.symm
    have am : a ∈ S.val := by rw [eq]; exact Multiset.mem_cons_self ..
    exact notMem_erase a A (hs' am)
  · obtain ⟨hz',hu⟩ := mem_filter.mp hu
    obtain ⟨S,hs,b,hb,rfl⟩ := mem_stamps.mp hz'
    exact ⟨stamp_represented hs hb,hu⟩

lemma offset_pad (ha : a ∈ A) {x y : G × ℕ} (e : offset a x = offset a y)
    (hw : ∃ w, Supported A w ∧ wordVal w = x) (lt : x.2 < y.2) : Used A a y := by
  obtain ⟨w,hw,rfl⟩ := hw
  change w.card < y.2 at lt
  have hw' : Supported A (Multiset.replicate (y.2-w.card) a) := by
    intro b hb
    rw [(Multiset.mem_replicate.mp hb).2]
    exact ha
  have mem : a ∈ w + Multiset.replicate (y.2-w.card) a :=
    Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩))
  have eq : wordVal (w + Multiset.replicate (y.2-w.card) a) = y := by
    ext
    · change w.sum - w.card • a = y.1 - y.2 • a at e
      change (w + _).sum = y.1
      have hs := congrArg (fun k : ℕ => k • a) (Nat.sub_add_cancel lt.le)
      simp only [add_nsmul] at hs
      rw [Multiset.sum_add, Multiset.sum_replicate, eq_sub_of_add_eq hs]
      rw [← sub_add_cancel y.1 (y.2 • a), ← e]
      abel
    · simp [wordVal, Nat.add_sub_of_le lt.le]
  exact eq ▸ used_of_mem (hw.add hw') mem

theorem offset_injective (hv : UniqueSums A) (ha : a ∈ A) :
    Set.InjOn (offset a) ↑(baseVals A a ∪ unusedStamps A a) := by
  intro x hx y hy e
  have px := unused_union hv ha hx
  have py := unused_union hv ha hy
  rcases lt_trichotomy x.2 y.2 with lt | eq | gt
  · exact (py.2 (offset_pad ha e px.1 lt)).elim
  · unfold offset at e
    rw [eq] at e
    exact Prod.ext (sub_left_inj.mp e) eq
  · exact (px.2 (offset_pad ha e.symm py.1 gt)).elim

theorem capacity [Fintype G] (hv : UniqueSums A) (ha : a ∈ A) :
    2^(A.card-1) + (unusedStamps A a).card ≤ Fintype.card G := by
  have h := card_le_univ ((baseVals A a ∪ unusedStamps A a).image (offset a))
  rwa [card_image_of_injOn (offset_injective hv ha), card_union_of_disjoint
    (baseVals_disjoint hv a), baseVals_size hv ha] at h

end
end FormalCuts
end

-- Adapted from FormalCuts.Charge.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

def stamped (m : Σ _ : Finset G, G) := stamp m.1 m.2

def charge (A : Finset G) (a : G) (z : G × ℕ) : ℝ :=
  if Used A a z then 0 else ((pivots A z).card : ℝ)⁻¹

lemma charge_nonneg (A : Finset G) (a : G) (z : G × ℕ) : 0 ≤ charge A a z := by
  unfold charge
  split_ifs <;> positivity

lemma charge_at (hv : UniqueSums A) (a : G) (hz : z ∈ stamps A) :
    (∑ m ∈ marks A with stamped m = z, charge A a (stamped m)) =
      if ¬ Used A a z then (1:ℝ) else 0 := by
  have hmap : ((marks A).filter (fun m => stamped m = z)).image (fun m => m.2) = pivots A z := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨S,b⟩,hm,rfl⟩ := mem_image.mp hx
      obtain ⟨hp,he⟩ := mem_filter.mp hm
      obtain ⟨hs,hb⟩ := mem_sigma.mp hp
      exact mem_filter.mpr ⟨mem_powerset.mp hs hb,S,mem_powerset.mp hs,hb,he⟩
    · intro hx
      obtain ⟨_,S,hs,hb,e⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨⟨S,x⟩,mem_filter.mpr
        ⟨mem_sigma.mpr ⟨mem_powerset.mpr hs,hb⟩,e⟩,rfl⟩
  have inj : Set.InjOn (fun m : Σ _ : Finset G, G => m.2)
      ↑((marks A).filter (fun m => stamped m = z)) := by
    rintro ⟨S,b⟩ hs ⟨T,c⟩ ht hbc
    change b = c at hbc
    subst c
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    obtain ⟨ht,hf⟩ := mem_filter.mp ht
    have e : wordVal S.val + (b,1) = wordVal T.val + (b,1) := he.trans hf.symm
    rw [same_subset (S:=S) (T:=T) hv (mem_powerset.mp (mem_sigma.mp hs).1)
      (mem_powerset.mp (mem_sigma.mp ht).1) (add_right_cancel e)]
  have card := (card_image_of_injOn inj).symm.trans (congrArg Finset.card hmap)
  calc
    _ = ∑ _m ∈ marks A with stamped _m = z, charge A a z := by
      exact sum_congr rfl fun _ hm => congrArg (charge A a) (mem_filter.mp hm).2
    _ = _ := by
      rw [sum_const,card,nsmul_eq_mul,charge]
      by_cases h : Used A a z
      · simp [h]
      · have cp : 0 < (pivots A z).card := by
          obtain ⟨S,hs,b,hb,rfl⟩ := mem_stamps.mp hz
          exact card_pos.mpr ⟨b, pivot_self hs hb⟩
        have np : ((pivots A z).card : ℝ) ≠ 0 := by positivity
        simp [h,np]

theorem charge_count (hv : UniqueSums A) (a : G) :
    (∑ S ∈ A.powerset, ∑ b ∈ S, charge A a (stamp S b)) = (unusedStamps A a).card := by
  calc
    _ = ∑ m ∈ marks A, charge A a (stamped m) := by
      rw [marks, sum_sigma]
      rfl
    _ = ∑ z ∈ stamps A, ∑ m ∈ marks A with stamped m = z, charge A a (stamped m) := by
      symm
      exact sum_fiberwise_of_maps_to (g:=stamped)
        (fun m hm => mem_image.mpr ⟨m,hm,rfl⟩) (fun m => charge A a (stamped m))
    _ = ∑ z ∈ stamps A, if ¬ Used A a z then (1:ℝ) else 0 :=
      sum_congr rfl fun _ hz => charge_at hv a hz
    _ = _ := by rw [← sum_filter,unusedStamps]; simp

end
end FormalCuts
end

-- Adapted from FormalCuts.Payment.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

lemma cost_le_max (n l r : ℕ) {x y : ℝ} (h : 0 ≤ x) (g : 0 ≤ y)
    (or' : ((l : ℝ) + 1)⁻¹ ≤ x ∨ ((r : ℝ) + 1)⁻¹ ≤ y) :
    cost n l r ≤ (n:ℝ) / 2 * (x+y) := by
  apply le_trans (b := (n:ℝ) / 2 * (1 + max (l:ℝ) (r:ℝ))⁻¹)
  · unfold cost
    simp only [div_eq_mul_inv, mul_inv_rev]
    exact le_of_eq (by ring)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases or' with hl | hr
  · have hh : (l:ℝ) + 1 ≤ 1 + max (l:ℝ) (r:ℝ) := by
      linarith [le_max_left (l:ℝ) (r:ℝ)]
    exact (inv_anti₀ (by positivity) hh).trans (hl.trans (le_add_of_nonneg_right g))
  · have hh : (r:ℝ) + 1 ≤ 1 + max (l:ℝ) (r:ℝ) := by
      linarith [le_max_right (l:ℝ) (r:ℝ)]
    exact (inv_anti₀ (by positivity) hh).trans (hr.trans (le_add_of_nonneg_left h))

lemma cost_pointwise (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S) :
    nonedgeCost A (edge A) S b a ≤ A.card / (2:ℝ) *
      (charge A a (stamp S b) + charge A b (stamp (A\S) a)) := by
  unfold nonedgeCost
  split_ifs with h
  · exact mul_nonneg (by positivity) (add_nonneg (charge_nonneg ..) (charge_nonneg ..))
  apply cost_le_max _ _ _ (charge_nonneg ..) (charge_nonneg ..)
  by_cases hu : Used A a (stamp S b)
  · right
    have hu' : ¬ Used A b (stamp (A\S) a) := fun hu' => h (edge_of_used hv hs hb ha hu hu')
    simp [charge, hu',right_pivot_count hv hs ha]
  · left
    simp [charge,hu,left_pivot_count hv hs hb]

omit [AddCommGroup G] in
lemma sumCuts_complement (A : Finset G) (f : Finset G → G → G → ℝ) :
    sumCuts A (fun S b a => f (A\S) a b) = sumCuts A f := by
  unfold sumCuts
  refine sum_bij' (fun S _ => A\S) (fun S _ => A\S)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs))
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)) ?_
  intro S hs
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs), sum_comm]

lemma one_side [Fintype G] (hv : UniqueSums A) :
    sumCuts A (fun S b a => charge A a (stamp S b)) ≤
      A.card * ((Fintype.card G:ℝ) - 2^(A.card-1)) := by
  calc
    _ ≤ ∑ S ∈ A.powerset, ∑ b ∈ S, ∑ a ∈ A, charge A a (stamp S b) := by
      refine sum_le_sum fun S _ => sum_le_sum fun b _ => ?_
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => charge_nonneg ..
    _ = ∑ a ∈ A, ∑ S ∈ A.powerset, ∑ b ∈ S, charge A a (stamp S b) := by
      rw [sum_comm (s:=A)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _a ∈ A, ((Fintype.card G:ℝ) - 2^(A.card-1)) := by
      refine sum_le_sum fun a ha => ?_
      rw [charge_count hv,le_sub_iff_add_le,add_comm]
      exact_mod_cast capacity hv ha
    _ = _ := by rw [sum_const,nsmul_eq_mul]


theorem cut_cost [Fintype G] (hv : UniqueSums A) :
    sumCuts A (nonedgeCost A (edge A)) ≤
      (A.card:ℝ)^2 * ((Fintype.card G:ℝ) - 2^(A.card-1)) := by
  let f : Finset G → G → G → ℝ := fun S b a => charge A a (stamp S b)
  calc
    _ ≤ sumCuts A (fun S b a => A.card / (2:ℝ) * (f S b a + f (A\S) a b)) := by
      exact sum_le_sum fun _ hs => sum_le_sum fun _ hb => sum_le_sum fun _ ha =>
        cost_pointwise hv (mem_powerset.mp hs) hb ha
    _ = A.card * sumCuts A f := by
      rw [sumCuts_mul, sumCuts_add, sumCuts_complement A f]; ring
    _ ≤ _ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_side hv) (by positivity)

theorem cut_density [Fintype G] (hv : UniqueSums A)
    (hn : 100 ≤ A.card) (hM : Fintype.card G ≤ 2^A.card) :
    67/256 * total A < incidences A (edge A) := by
  apply many_edges A (edge A) hn
  apply (cut_cost hv).trans
  have hn' : 2^A.card = 2^(A.card-1) * (2:ℝ) := by
    conv => lhs; rw [show A.card = A.card - 1 + 1 by omega, pow_succ]
  have hM' : (Fintype.card G:ℝ) ≤ 2^A.card := by exact_mod_cast hM
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem cyclic_cut_density {M : ℕ} [NeZero M] {B : Finset (ZMod M)}
    (hv : Research.Modulus.Valid B) (hn : 100 ≤ B.card) (hM : M ≤ 2^B.card) :
    67/256 * total B < incidences B (edge B) :=
  cut_density (unique_of_valid hv) hn (by rwa [ZMod.card])

end
end FormalCuts
end

-- Adapted from FormalCuts.Incidence.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical

variable {G : Type*} [DecidableEq G] {K : Type*} [AddCommMonoid K]

def overPairs (A : Finset G) (f : G → G → K) : K :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, f b a

variable [AddCommGroup G]
def properMass (A : Finset G) (b a : G) : ℚ :=
  ∑ i ∈ proper A b a, mass i.1.card i.2.card

variable {M : ℕ} {A S : Finset (ZMod M)} {b a : ZMod M}

lemma proper_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (proper A b a) Prod.fst Prod.snd :=
  (proper_fixed A b a).crossing_of_balanced hv (fun _ hi => (mem_proper.mp hi).balanced)

lemma edge_indicator (hv : Research.Modulus.Valid A)
    (ha : a ∈ A) (hs : S ∈ onPair A b a) :
    (if edge A S b a then (1:ℝ) else 0) =
      ∑ i ∈ proper A b a, if i.1 ⊆ S ∧ Disjoint S i.2 then 1 else 0 := by
  obtain ⟨hs,hb,has⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs
  split_ifs with h
  · obtain ⟨i,hi,hip,hiq⟩ := proper_of_edge (unique_of_valid hv) sub hb has h
    rw [sum_eq_single_of_mem i hi]
    · simp [hip,hiq]
    intro j hj ne
    rw [if_neg]
    rintro ⟨hjp,_⟩
    obtain ⟨x,hx,hx'⟩ := proper_cross hv b a j hj i hi ne
    exact disjoint_left.mp hiq (hjp hx) hx'
  · symm
    refine sum_eq_zero fun j hj => if_neg fun k => ?_
    exact h (edge_of_proper sub (mem_sdiff.mpr ⟨ha,has⟩) hb
      (mem_proper.mp hj) k.1 k.2)

lemma cylinder_mass (p q n : ℕ) (h : p+q+2 ≤ n) :
    (↑(2^(n-(p+q+2)):ℕ):ℝ) = 2^n / 4 * (mass p q : ℝ) := by
  have eq : (2:ℝ)^n = 2^(n-(p+q+2)) * (2^(p+q)*4) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add, ← pow_add, Nat.sub_add_cancel h]
  rw [eq, mass]
  push_cast
  field_simp

lemma cut_pair (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (∑ S ∈ onPair A b a, if edge A S b a then (1:ℝ) else 0) =
      2^A.card / 4 * (properMass A b a : ℝ) := by
  calc
    _ = ∑ S ∈ onPair A b a,
        ∑ i ∈ proper A b a, if i.1 ⊆ S ∧ Disjoint S i.2 then 1 else 0 :=
      sum_congr rfl fun _ hs => edge_indicator hv (mem_erase.mp ha).2 hs
    _ = _ := by
      rw [sum_comm, properMass, Rat.cast_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hr := mem_proper.mp hi
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, row_count hr ha hb]
      exact cylinder_mass _ _ _ (row_size hr ha hb)

theorem cut_exchange_identity (hv : Research.Modulus.Valid A) :
    incidences A (edge A) = 2^A.card / 4 * ((overPairs A (properMass A) : ℚ) : ℝ) := by
  rw [incidences, sumCuts_by_pair,overPairs,Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [Rat.cast_sum,mul_sum]
  exact sum_congr rfl fun _ ha => cut_pair hv hb ha

theorem many_exchanges [NeZero M] (hv : Research.Modulus.Valid A)
    (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    67/256 * ((A.card : ℚ)*(A.card-1)) < overPairs A (properMass A) := by
  have h := cyclic_cut_density hv hn hM
  rw [cut_exchange_identity hv,total] at h
  have h' : (67:ℝ)/256 * ((A.card : ℝ)*(A.card-1)) < ((overPairs A (properMass A) : ℚ) : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^A.card/4)
    linarith only [h]
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  exact h'

end
end FormalCuts
end

-- Adapted from FormalCuts.Helpers.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def matched (A : Finset (ZMod M)) (b c : ZMod M) : Prop :=
  ∃ u a : ZMod M, ProperRow A b c {u} {a}

def helpers (A : Finset (ZMod M)) (b a : ZMod M) : Finset (ZMod M) :=
  A.filter (fun u => ∃ c ∈ A.erase b, ProperRow A b c {u} {a})

lemma helper_iff : u ∈ helpers A b a ↔ ∃ c ∈ A.erase b, ProperRow A b c {u} {a} := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨c,hc,h⟩
  exact mem_filter.mpr ⟨h.pos.sub (mem_singleton_self u),c,hc,h⟩

lemma matched_flip : matched A b a ↔ matched A a b := by
  constructor <;> rintro ⟨x,y,h⟩ <;> exact ⟨y,x,h.symm⟩

lemma single_eq (h : ProperRow A b c {u} {a}) : b+b+u = c+c+a := by
  simpa using h.eq

lemma single_data (h : ProperRow A b c {u} {a}) :
    u ∈ A ∧ a ∈ A ∧ u ≠ b ∧ u ≠ c ∧ a ≠ b ∧ a ≠ c ∧ u ≠ a := by
  refine ⟨h.pos.sub (mem_singleton_self u),h.neg.sub (mem_singleton_self a),
    ?_,?_,?_,?_,?_⟩
  · exact fun e => h.pos.out_b (mem_singleton.mpr e.symm)
  · exact fun e => h.pos.out_a (mem_singleton.mpr e.symm)
  · exact fun e => h.neg.out_b (mem_singleton.mpr e.symm)
  · exact fun e => h.neg.out_a (mem_singleton.mpr e.symm)
  · simpa using h.disj

lemma helper_data (h : u ∈ helpers A b a) :
    u ∈ A ∧ a ∈ A ∧ u ≠ b ∧ a ≠ b ∧ u ≠ a := by
  obtain ⟨_,_,r⟩ := helper_iff.mp h
  obtain ⟨hu,ha,ub,_,ab,_,ua⟩ := single_data r
  exact ⟨hu,ha,ub,ab,ua⟩

lemma single_unique (board : Board A) {x y : ZMod M}
    (h : ProperRow A b c {u} {a}) (g : ProperRow A b c {x} {y}) :
    u = x ∧ a = y := by
  obtain ⟨hu,ha,_,_,_,_,ua⟩ := single_data h
  obtain ⟨hx,hy,_,_,_,_,xy⟩ := single_data g
  apply board.difference hu ha hx hy ua xy
  have hh := single_eq h
  have hg := single_eq g
  linear_combination hh - hg

lemma helper_unique (board : Board A) {d : ZMod M} (hc : c ∈ A) (hd : d ∈ A)
    (h : ProperRow A b c {u} {a}) (g : ProperRow A b d {u} {a}) : c = d := by
  apply board.double c hc d hd
  exact add_right_cancel ((single_eq h).symm.trans (single_eq g))

lemma impossible_twice {w v : Multiset (ZMod M)}
    (hv : Research.Modulus.Valid A) (hc : c ∈ A)
    (hw : Supported A w) (hs : w.Nodup) (hv' : Supported A v)
    (len : w.card = v.card + 2) (eq : w.sum = c + c + v.sum) : False := by
  have hsub : w ≤ A.val := (Multiset.le_iff_subset hs).mpr (fun {_} k => hw _ k)
  have he : wordVal w = wordVal (c ::ₘ c ::ₘ v) := by
    ext
    · simpa only [wordVal,Multiset.sum_cons,← add_assoc] using eq
    · simpa only [wordVal,Multiset.card_cons] using len
  have same := unique_of_valid hv hsub ((hv'.cons hc).cons hc) he
  rw [same] at hs
  exact (Multiset.nodup_cons.mp hs).1 (Multiset.mem_cons_self ..)


lemma helper_forced (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpers A b a ⊆ Q := by
  intro u hu
  obtain ⟨huA,haA,_,_,hua⟩ := helper_data hu
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  by_contra miss
  refine impossible_twice hv (mem_erase.mp hc).2
    (((Supported.of_sub h.neg.sub).cons haA).cons huA) ?_
    (Supported.of_sub h.pos.sub) ?_ ?_
  · simp [Multiset.nodup_cons, hua, miss, h.neg.out_a,Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def, h.balanced]
  · rw [Multiset.sum_cons,Multiset.sum_cons]
    linear_combination single_eq g - h.eq

lemma shared_helper (hv : Research.Modulus.Valid A)
    (hu : u ∈ helpers A b a) (hv' : v ∈ helpers A a b) : u = v := by
  obtain ⟨huA,haA,ub,ab,ua⟩ := helper_data hu
  obtain ⟨hvA,hbA,va,_,vb⟩ := helper_data hv'
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  obtain ⟨d,hd,f⟩ := helper_iff.mp hv'
  have emp : Supported A 0 := by intro x hx; simp at hx
  have hd' := (mem_erase.mp hd).2
  by_contra uv
  refine impossible_twice hv (mem_erase.mp hc).2
    ((((emp.cons hbA).cons haA).cons hvA).cons huA)
    ?_ ((emp.cons hd').cons hd') ?_ ?_
  · simp [uv,ua,ub,va,vb,ab]
  · simp
  · simp only [Multiset.sum_cons, Multiset.sum_zero]
    linear_combination single_eq g + single_eq f

lemma proper_one_sided (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpers A b a = ∅ ∨ helpers A a b = ∅ := by
  by_contra! hne
  obtain ⟨u,hu⟩ := hne.1
  obtain ⟨v,hv'⟩ := hne.2
  obtain rfl := shared_helper hv hu hv'
  exact disjoint_left.mp h.disj (helper_forced hv h.symm hv') (helper_forced hv h hu)

end
end FormalCuts
end

-- Adapted from FormalCuts.Balance.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma helper_total (board : Board A) (b : ZMod M) :
    (∑ a ∈ A.erase b, (helpers A b a).card) =
      ((A.erase b).filter (matched A b)).card := by
  let X := (A.erase b).sigma fun a => helpers A b a
  have pick : ∀ i ∈ X, ∃ c ∈ A.erase b, ProperRow A b c {i.2} {i.1} := by
    intro i hi
    exact helper_iff.mp (mem_sigma.mp hi).2
  choose f hf hg using pick
  rw [← card_sigma]
  apply card_bij f
  · intro i hi
    exact mem_filter.mpr ⟨hf i hi,i.2,i.1,hg i hi⟩
  · rintro ⟨a,u⟩ hi ⟨d,v⟩ hj eq
    have h := hg ⟨a,u⟩ hi
    rw [eq] at h
    obtain ⟨hu,ha⟩ : u = v ∧ a = d := single_unique board h (hg ⟨d,v⟩ hj)
    rw [hu,ha]
  · intro c hc
    obtain ⟨hc,u,a,r⟩ := mem_filter.mp hc
    have hal := mem_erase.mpr ⟨(single_data r).2.2.2.2.1,(single_data r).2.1⟩
    have h : (⟨a,u⟩ : Σ _ : ZMod M, ZMod M) ∈ X :=
      mem_sigma.mpr ⟨hal,helper_iff.mpr ⟨c,hc,r⟩⟩
    exact ⟨⟨a,u⟩,h,helper_unique board (mem_erase.mp (hf _ h)).2
      (mem_erase.mp hc).2 (hg _ h) r⟩

lemma overPairs_swap {G K : Type*} [DecidableEq G] [AddCommMonoid K]
    (D : Finset G) (f : G → G → K) :
    overPairs D (fun b a => f a b) = overPairs D f := by
  have he (b : G) : D.erase b = D.filter (fun a => a ≠ b) := by
    ext x; simp [and_comm]
  unfold overPairs
  simp only [he, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr ne_comm rfl rfl

def matchWeight (A : Finset (ZMod M)) (b a : ZMod M) : ℚ :=
  if matched A b a then 1 else 0

def helpCount (A : Finset (ZMod M)) (b a : ZMod M) : ℕ :=
  (helpers A b a).card + (helpers A a b).card

lemma helpCount_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    helpCount A b a = helpCount A a b := Nat.add_comm .. 

lemma helper_balance (board : Board A) :
    overPairs A (fun b a => (helpCount A b a : ℚ)) = 2 * overPairs A (matchWeight A) := by
  have h : overPairs A (fun b a => ((helpers A b a).card : ℚ)) = overPairs A (matchWeight A) := by
    unfold overPairs matchWeight
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← helper_total board, Nat.cast_sum]
  have g : overPairs A (fun b a => ((helpers A a b).card : ℚ)) = overPairs A (matchWeight A) :=
    (overPairs_swap A (fun b a => ((helpers A b a).card : ℚ))).trans h
  rw [two_mul, ← h]
  rw [← h] at g
  unfold overPairs helpCount at *
  simp only [Nat.cast_add,sum_add_distrib,g]

end
end FormalCuts
end

-- Adapted from FormalRows.Inversion.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def block (P : Finset α) (x y : α) : Finset α := insert y (P.erase x)

variable {P Q L R : Finset α} {x y : α}

theorem mem_block_iff {a : α} : a ∈ block P x y ↔ a = y ∨ a ≠ x ∧ a ∈ P := by
  simp [block]

@[simp] theorem mem_block (P : Finset α) (x y : α) : y ∈ block P x y :=
  mem_insert_self _ _

theorem block_subset (P : Finset α) {Q : Finset α} (hy : y ∈ Q) (x : α) :
    block P x y ⊆ P ∪ Q := by
  intro u hu
  rcases mem_block_iff.mp hu with rfl | ⟨_,h⟩
  · exact mem_union_right _ hy
  · exact mem_union_left _ h

theorem block_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    (block P x y).card = P.card := by
  have hn := disjoint_right.mp hd hy
  have hp := card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  rw [block, card_insert_of_notMem (by simp [hn]), card_erase_of_mem hx]
  omega

theorem block_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    Disjoint (block P x y) (block Q y x) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_block_iff.mp ha with rfl | ⟨hne,hp⟩ <;>
    rcases mem_block_iff.mp hb with e | ⟨hne',hq⟩
  · exact disjoint_left.mp hd hx (e ▸ hy)
  · exact hne' rfl
  · exact hne e
  · exact disjoint_left.mp hd hp hq

variable [Fintype α] {σ : Ranking α}


theorem prob_extremes {E : Ranking α → Prop} (hp : Stable P E) (hq : Stable Q E)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => (E σ ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      prob E / ((P.card : ℚ)*Q.card) := by
  have cp : (0:ℚ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  have cq : (0:ℚ) < Q.card := by exact_mod_cast card_pos.mpr (show Q.Nonempty from ⟨y,hy⟩)
  have one := prob_extreme hp false hx
  have two := prob_extreme (hq.and (extreme_stable_off hx hd.symm false)) true hy
  apply (eq_div_iff (mul_pos cp cq).ne').mpr
  rw [mul_comm, mul_assoc, two, one]


def Image (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop :=
  (Sep σ (block P x y) (block Q y x) ∧ Extreme false σ (block P x y) y) ∧
    Extreme true σ (block Q y x) x

theorem Image.mid (h : Image σ P Q x y) : σ y < σ x :=
  h.1.1 _ (mem_block _ _ _) _ (mem_block _ _ _)

theorem Image.left (h : Image σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x)
    (hd : Disjoint P Q) (hy : y ∈ Q) : σ a < σ y := by
  have le : σ a ≤ σ y := h.1.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd ha ((σ.injective eq).symm ▸ hy))

theorem Image.right (h : Image σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y)
    (hd : Disjoint P Q) (hx : x ∈ P) : σ x < σ a := by
  have le : σ x ≤ σ a := h.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ ha))

theorem prob_image (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => Image σ P Q x y) = cost P.card Q.card / ((P.card : ℚ)*Q.card) := by
  have hb := block_disjoint hd hx hy
  unfold Image
  rw [prob_extremes (sep_stable (Or.inl (Subset.refl _)) (Or.inr hb))
    (sep_stable (Or.inr hb.symm) (Or.inl (Subset.refl _))) hb (mem_block _ _ _) (mem_block _ _ _),
    prob_sep _ _ hb, block_card hd hx hy, block_card hd.symm hy hx]

theorem Image.pins {x' y' : α} (h : Image σ P Q x y)
    (h' : Image σ P Q x' y') (hx : x ∈ P) (hy : y ∈ Q)
    (hx' : x' ∈ P) (hy' : y' ∈ Q) (hd : Disjoint P Q) : x = x' ∧ y = y' := by
  constructor
  · by_contra ne
    exact lt_asymm ((h.left hx' (Ne.symm ne) hd hy).trans h.mid) ((h'.left hx ne hd hy').trans h'.mid)
  · by_contra ne
    exact lt_asymm (h.mid.trans (h.right hy' (Ne.symm ne) hd hx))
      (h'.mid.trans (h'.right hy ne hd hx'))

def Inverted (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, Image σ P Q x y

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Coverage.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]
variable {P Q L R : Finset α} {x y : α}


structure Fits (P Q : Finset α) (x y : α) (L R : Finset α) : Prop where
  pinL : y ∈ L
  pinR : x ∈ R
  sideL : ∀ a ∈ L, a ∈ P ∪ Q → a ∈ block P x y
  sideR : ∀ a ∈ R, a ∈ P ∪ Q → a ∈ block Q y x

theorem Fits.internal (h : Fits P Q x y L R)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0) :
    L ⊆ block P x y ∧ R ⊆ block Q y x := by
  obtain ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp e
  constructor
  · intro a ha
    apply h.sideL a ha
    by_contra no
    have := mem_sdiff.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp hl] at this
    exact notMem_empty _ this
  · intro a ha
    apply h.sideR a ha
    by_contra no
    have := mem_sdiff.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp hr] at this
    exact notMem_empty _ this

theorem Fits.exact_of_size (h : Fits P Q x y L R)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0)
    (hl : P.card ≤ L.card) (hr : Q.card ≤ R.card) :
    L = block P x y ∧ R = block Q y x := by
  exact ⟨eq_of_subset_of_card_le (h.internal e).1 ((block_card hd hx hy).le.trans hl),
    eq_of_subset_of_card_le (h.internal e).2 ((block_card hd.symm hy hx).le.trans hr)⟩

theorem fits_crossing {s : Finset ι} {U V : ι → Finset α}
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hc : Crossing s U V) (hf : ∀ i ∈ s, Fits P Q x y (U i) (V i)) :
    Crossing s (fun i => U i \ (P ∪ Q)) (fun i => V i \ (P ∪ Q)) := by
  apply hc.strip
  intro i hi j hj a ha hb hmem
  exact disjoint_left.mp (block_disjoint hd hx hy)
    ((hf i hi).sideL a ha hmem) ((hf j hj).sideR a hb hmem)

variable [Fintype α] {σ : Ranking α}

structure Gap (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop where
  disj : Disjoint P Q
  pos : x ∈ P
  neg : y ∈ Q
  img : Image σ P Q x y

theorem Gap.left (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x) :
    σ a < σ y := h.img.left ha hne h.disj h.neg

theorem Gap.right (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y) :
    σ x < σ a := h.img.right ha hne h.disj h.pos

theorem Gap.le_last (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) :
    σ a ≤ σ x := by
  by_cases e : a = x
  · rw [e]
  exact ((h.left ha e).trans h.img.mid).le

theorem Gap.first_le (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) :
    σ y ≤ σ a := by
  by_cases e : a = y
  · rw [e]
  exact (h.img.mid.trans (h.right ha e)).le

theorem Gap.outside (h : Gap σ P Q x y) {a : α} (l : σ y < σ a) (r : σ a < σ x) :
    a ∉ P ∪ Q := by
  intro hmem
  rcases mem_union.mp hmem with hp | hq
  · exact lt_asymm l (h.left hp (fun e => r.ne (congrArg σ e)))
  · exact lt_asymm r (h.right hq (fun e => l.ne (congrArg σ e.symm)))

theorem Gap.fits (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sort : ∀ a ∈ L, ∀ b ∈ R, a ∈ Q → b ∈ P → σ a < σ b) :
    Fits P Q x y L R := by
  obtain ⟨i,hi,hq⟩ := lc
  obtain ⟨j,hp,hj⟩ := rc
  have forceL (a : α) (ha : a ∈ L) (ha' : a ∈ Q) : a = y := by
    by_contra ne
    exact lt_asymm (h.right ha' ne) ((sort a ha j hj ha' hp).trans_le (h.le_last hp))
  have forceR (b : α) (hb : b ∈ R) (hb' : b ∈ P) : b = x := by
    by_contra ne
    exact lt_asymm (h.left hb' ne) ((h.first_le hq).trans_lt (sort i hi b hb hq hb'))
  have py : y ∈ L := forceL i hi hq ▸ hi
  have px : x ∈ R := forceR j hj hp ▸ hj
  refine ⟨py,px,?_,?_⟩
  · intro a ha hu
    apply mem_block_iff.mpr
    rcases mem_union.mp hu with hm | hm
    · exact Or.inr ⟨fun e => disjoint_left.mp hd ha (e.symm ▸ px),hm⟩
    · exact Or.inl (forceL _ ha hm)
  · intro b hb hu
    apply mem_block_iff.mpr
    rcases mem_union.mp hu with hm | hm
    · exact Or.inl (forceR _ hb hm)
    · exact Or.inr ⟨fun e => disjoint_right.mp hd hb (e.symm ▸ py),hm⟩

theorem Gap.fits_sep (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sep : Sep σ L R) : Fits P Q x y L R :=
  h.fits hd lc rc (fun a ha b hb _ _ => sep a ha b hb)

theorem Gap.fits_nested {a b : α} (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (left : σ y < σ b) (right : σ a < σ x) : Fits P Q x y L R := by
  have outsideA := h.outside (left.trans k.img.mid) right
  have outsideB := h.outside left (k.img.mid.trans right)
  apply h.fits k.disj lc rc
  intro u hu v hv uq vp
  have ua : u ≠ a := fun e => outsideA (mem_union_right _ (e ▸ uq))
  have vb : v ≠ b := fun e => outsideB (mem_union_left _ (e ▸ vp))
  exact ((k.left hu ua).trans k.img.mid).trans (k.right hv vb)

theorem Gap.merge (h : Gap σ P Q x y) (hl : y ∈ L) (hr : x ∈ R)
    (sep : Sep σ L R) :
    Sep σ (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) := by
  intro a ha b hb
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact h.img.1.1 a ha b hb
  · exact lt_of_le_of_lt (show σ a ≤ σ y from h.img.1.2 a ha)
      (sep y hl b (mem_sdiff.mp hb).1)
  · exact (sep a (mem_sdiff.mp ha).1 x hr).trans_le (show σ x ≤ σ b from h.img.2 b hb)
  · exact sep a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1

omit [Fintype α] in
theorem merged_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) :
    Disjoint (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact disjoint_left.mp (block_disjoint hd hx hy) ha hb
  · exact (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  · exact (mem_sdiff.mp ha).2 (by rw [union_comm]; exact block_subset _ hx _ hb)
  · exact disjoint_left.mp he (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1

omit [Fintype α] in
theorem merged_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) (L : Finset α) :
    (block P x y ∪ (L \ (P ∪ Q))).card = P.card + (L \ (P ∪ Q)).card := by
  have d : Disjoint (block P x y) (L \ (P ∪ Q)) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  rw [card_union_of_disjoint d, block_card hd hx hy]

theorem prob_pinned (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hp : P ⊆ L) (hq : Q ⊆ R) (he : Disjoint L R) :
    prob (fun σ => (Sep σ L R ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      cost L.card R.card / ((P.card : ℚ)*Q.card) := by
  rw [prob_extremes (sep_stable (Or.inl hp) (Or.inr (he.mono_left hp)))
    (sep_stable (Or.inr (he.symm.mono_left hq)) (Or.inl hq)) hd hx hy, prob_sep _ _ he]

theorem prob_image_sep_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) (hl : y ∈ L) (hr : x ∈ R) :
    prob (fun σ => Image σ P Q x y ∧ Sep σ L R) ≤
      prob (fun σ => Image σ P Q x y) *
      interleave P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card := by
  have d := merged_disjoint hd hx hy he
  let U := block P x y ∪ (L \ (P ∪ Q))
  let V := block Q y x ∪ (R \ (P ∪ Q))
  have p := prob_pinned (block_disjoint hd hx hy) (mem_block _ _ _) (mem_block _ _ _)
    (show block P x y ⊆ U from subset_union_left)
    (show block Q y x ⊆ V from subset_union_left) d
  calc
    _ ≤ prob (fun σ => (Sep σ U V ∧ Extreme false σ (block P x y) y) ∧
        Extreme true σ (block Q y x) x) := by
      apply prob_mono
      rintro σ ⟨img,sep⟩
      exact ⟨⟨(Gap.mk hd hx hy img).merge hl hr sep,img.1.2⟩,img.2⟩
    _ = _ := by
      rw [p, prob_image hd hx hy, block_card hd hx hy, block_card hd.symm hy hx]
      have v : V.card = Q.card + (R \ (P ∪ Q)).card := by
        simpa [V, union_comm Q P] using merged_card hd.symm hy hx R
      rw [v, show U.card = _ from merged_card hd hx hy L, interleave_cost]
      ring

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Intervals.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}

theorem Gap.compare (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (order : σ y ≤ σ b) :
    x = b ∨ σ a < σ x := by
  obtain ⟨t,ht,hr⟩ := cross
  have eq : t = x := by
    by_contra ne
    exact (h.left ht ne).not_ge (order.trans (k.first_le hr))
  subst t
  exact or_iff_not_imp_left.mpr (fun ne => k.right hr ne)

theorem Gap.left_ne (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (rev : ∃ t ∈ L, t ∈ Q) :
    σ y ≠ σ b := by
  intro eq
  have i := h.compare k cross eq.le
  have j := k.compare h rev eq.ge
  rcases i with e | e
  · exact h.img.mid.ne (eq.trans (congrArg σ e.symm))
  rcases j with f | f
  · exact k.img.mid.ne (eq.symm.trans (congrArg σ f.symm))
  exact lt_asymm e f

variable {s : Finset ι} {U V : ι → Finset α}

def Nested (σ : Ranking α) (P Q L R : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, ∃ a ∈ L, ∃ b ∈ R,
    Image σ P Q x y ∧ Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x

theorem first_gap (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → ∀ u v, Gap σ (U j) (V j) u v → σ y < σ v ∧ σ u < σ x := by
  classical
  let T := univ.filter (fun v => ∃ j ∈ s, ∃ u, Gap σ (U j) (V j) u v)
  have ex (i : ι) (hi : i ∈ s) : ∃ u v, Gap σ (U i) (V i) u v := by
    obtain ⟨u,hu,v,hv,img⟩ := active i hi
    exact ⟨u,v,hd _ hi,hu,hv,img⟩
  have nonempty : T.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨u,v,g⟩ := ex i hi
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,i,hi,u,g⟩⟩
  obtain ⟨y,hy,hmin⟩ := T.exists_min_image (fun v => σ v) nonempty
  obtain ⟨i,hi,x,h⟩ := (mem_filter.mp hy).2
  have earliest (j : ι) (hj : j ∈ s) (ne : j ≠ i) (u v : α)
      (g : Gap σ (U j) (V j) u v) : σ y < σ v :=
    lt_of_le_of_ne (hmin v (mem_filter.mpr ⟨mem_univ _,j,hj,u,g⟩))
      (h.left_ne g (cross i hi j hj ne.symm) (cross j hj i hi ne))
  refine ⟨i,hi,x,y,h,?_⟩
  intro j hj ne u v k
  have hj' := earliest j hj ne u v k
  refine ⟨hj',?_⟩
  rcases h.compare k (cross i hi j hj ne.symm) hj'.le with touch | inside
  · have card : 0 < ((s.erase i).erase j).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hj⟩), card_erase_of_mem hi]
      omega
    obtain ⟨l,hl⟩ := card_pos.mp card
    obtain ⟨lj,hl⟩ := mem_erase.mp hl
    obtain ⟨li,hl⟩ := mem_erase.mp hl
    obtain ⟨a,b,t⟩ := ex l hl
    have hl' := earliest l hl li a b t
    have ha : σ a < σ x := by
      rcases h.compare t (cross i hi l hl li.symm) hl'.le with e | r
      · exact False.elim ((t.left_ne k (cross l hl j hj lj) (cross j hj l hl lj.symm))
          (congrArg σ (e.symm.trans touch)))
      · exact r
    subst v
    rcases t.compare k (cross l hl j hj lj) (t.img.mid.trans ha).le with e | r
    · exact False.elim (ha.ne (congrArg σ e))
    · exact False.elim (lt_asymm ha (k.img.mid.trans r))
  · exact inside

theorem first_pins (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → y ∈ U j ∧ x ∈ V j ∧ Nested σ (U i) (V i) (U j) (V j) := by
  obtain ⟨i,hi,x,y,g,strict⟩ := first_gap σ hd cross active size
  refine ⟨i,hi,x,y,g,?_⟩
  intro j hj ne
  obtain ⟨a,ha,b,hb,img⟩ := active j hj
  have t := Gap.mk (hd j hj) ha hb img
  obtain ⟨l,r⟩ := strict j hj ne a b t
  have fit := g.fits_nested t (cross j hj i hi ne) (cross i hi j hj ne.symm) l r
  exact ⟨fit.pinL,fit.pinR,x,g.pos,y,g.neg,a,ha,b,hb,g.img,img,l,r⟩

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Multiplicity.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem disp_block {L R : Finset (ZMod N)} {x y : ZMod N}
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) = disp L R - ((x-y)+(x-y)) := by
  have hn := disjoint_right.mp hd hy
  have hm := disjoint_left.mp hd hx
  simp only [disp,val_sum_id,block]
  rw [sum_insert (by simp [hn]),sum_insert (by simp [hm]),
    sum_erase_eq_sub hx, sum_erase_eq_sub hy]
  abel

theorem Board.no_exact_swap (board : Board A)
    {L R : Finset (ZMod N)} {x y : ZMod N} (hL : L ⊆ A) (hR : R ⊆ A)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) ≠ disp L R := by
  intro eq
  rw [disp_block hd hx hy] at eq
  have he : x+x = y+y := by
    have hz : (x-y)+(x-y) = 0 := sub_eq_self.mp eq
    calc
      x+x = (x-y)+(x-y)+(y+y) := by abel
      _ = y+y := by rw [hz,zero_add]
  exact disjoint_left.mp hd hx ((board.double _ (hL hx) _ (hR hy) he).symm ▸ hy)

variable [NeZero N]

theorem Fixed.image_bound22 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 2) (hq : ∀ i ∈ s, (Q i).card = 2)
    (σ : Ranking (ZMod N)) (active : ∀ i ∈ s, Inverted σ (P i) (Q i)) :
    s.card ≤ 2 := by
  classical
  by_contra no
  have hc := h.crossing_of_balanced board.valid (fun i hi => (hp i hi).trans (hq i hi).symm)
  obtain ⟨i,hi,x,y,_,pins⟩ := first_pins σ h.disj hc active (by omega)
  have sub := erase_subset i s
  have low (j : ι) (hj : j ∈ s.erase i) : ({y} : Finset _) ⊆ P j :=
    singleton_subset_iff.mpr (pins j (sub hj) (mem_erase.mp hj).1).1
  have high (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ Q j :=
    singleton_subset_iff.mpr (pins j (sub hj) (mem_erase.mp hj).1).2.1
  have small := ((h.mono sub).strip low high).singleton_bound board (by
    intro j hj
    rw [card_sdiff_of_subset (low j hj),hp j (sub hj),card_singleton]) (by
    intro j hj
    rw [card_sdiff_of_subset (high j hj),hq j (sub hj),card_singleton])
  rw [card_erase_of_mem hi] at small
  omega

theorem double_half_inj {x y : ZMod N}
    (heq : x+x = y+y) (half : decide (x.val + x.val < N) = decide (y.val + y.val < N)) :
    x = y := by
  have h := congrArg ZMod.val heq
  rw [ZMod.val_add, ZMod.val_add] at h
  have lx := x.val_lt
  have ly := y.val_lt
  have cond : x.val+x.val < N ↔ y.val+y.val < N := by simpa using half
  apply ZMod.val_injective
  by_cases small : x.val+x.val < N
  · rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (cond.mp small)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (show N ≤ x.val+x.val by omega),
        Nat.mod_eq_sub_mod (show N ≤ y.val+y.val by omega),
        Nat.mod_eq_of_lt (show x.val+x.val-N < N by omega),
        Nat.mod_eq_of_lt (show y.val+y.val-N < N by omega)] at h
    omega

theorem Board.two_differences (board : Board A) {X Y : ι → ZMod N}
    (hx : ∀ i ∈ s, X i ∈ A) (hy : ∀ i ∈ s, Y i ∈ A)
    (hne : ∀ i ∈ s, X i ≠ Y i)
    (inj : ∀ i ∈ s, ∀ j ∈ s, X i = X j → Y i = Y j → i = j)
    (diff : ∀ i ∈ s, (X i-Y i)+(X i-Y i) = z) : s.card ≤ 2 := by
  let f (i : ι) := decide ((X i-Y i).val+(X i-Y i).val < N)
  have hf : Set.InjOn f (↑s : Set ι) := by
    intro i hi j hj same
    have eq := double_half_inj ((diff i hi).trans (diff j hj).symm) same
    have pair := board.difference (hx i hi) (hy i hi) (hx j hj) (hy j hj)
      (hne i hi) (hne j hj) eq
    exact inj i hi j hj pair.1 pair.2
  simpa using card_le_card_of_injOn (s:=s) (t:=(univ : Finset Bool)) f
    (fun _ _ => mem_univ _) hf

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Charging.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {Ω ι : Type*} [Fintype Ω]

theorem prob_split (E F : Ω → Prop) :
    prob (fun ω => E ω ∧ F ω) + prob (fun ω => E ω ∧ ¬ F ω) = prob E := by
  unfold prob
  rw [← mean_add]
  congr 1
  funext ω
  by_cases h : F ω <;> simp [h]

theorem sum_ind_eq (s : Finset ι) (G : ι → Prop) [DecidablePred G] :
    (∑ i ∈ s, ind (G i)) = ((s.filter G).card : ℚ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  by_cases h : G i <;> simp [h]

theorem prob_mult {s : Finset ι} {F : ι → Ω → Prop} (E : Ω → Prop) {k : ℕ}
    (cap : ∀ ω, ∀ t ⊆ s, (∀ i ∈ t, F i ω) → t.card ≤ k) :
    ∑ i ∈ s, prob (fun ω => F i ω ∧ E ω) ≤ (k:ℚ) * prob E := by
  classical
  unfold prob
  rw [← mean_sum, ← mean_mul]
  apply mean_mono
  intro ω
  by_cases h : E ω
  · simp only [h, and_true, ind_true, mul_one]
    rw [sum_ind_eq]
    exact_mod_cast cap ω _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
  · simp [h]

end

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {P Q : ι → Finset α}

def Covered (s : Finset ι) (P Q : ι → Finset α) (σ : Ranking α) : Prop :=
  ∃ i ∈ s, Sep σ (P i) (Q i)

def slack (s : Finset ι) (P Q : ι → Finset α) : ℚ :=
  1 - ∑ i ∈ s, cost (P i).card (Q i).card

theorem slack_eq (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    slack s P Q = prob (fun σ => ¬ Covered s P Q σ) := by
  have split := prob_split (fun _ => True) (Covered s P Q)
  simp only [true_and,prob_true] at split
  have eq : prob (Covered s P Q) = ∑ i ∈ s, cost (P i).card (Q i).card := by
    rw [prob_partition (E:=Covered s P Q) s (fun i σ => Sep σ (P i) (Q i)) (fun _ => Iff.rfl) hc.unique_sep]
    exact sum_congr rfl fun i hi => prob_sep _ _ (hd i hi)
  unfold slack
  rw [← eq, ← split]
  ring

theorem uncovered_bound (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    {k : ℕ} (cap : ∀ σ, ∀ u ⊆ t, (∀ i ∈ u, Inverted σ (P i) (Q i)) → u.card ≤ k) :
    ∑ i ∈ t, prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) ≤
      (k : ℚ) * slack s P Q := by
  rw [slack_eq hd hc]
  exact prob_mult _ cap

theorem image_covered {i : ι} {x y : α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    (hi : i ∈ s) (hx : x ∈ P i) (hy : y ∈ Q i)
    {c : ℚ} (cn : 0 ≤ c)
    (cap : ∀ j ∈ s, Fits (P i) (Q i) x y (P j) (Q j) →
      interleave (P i).card (Q i).card (P j \ (P i ∪ Q i)).card (Q j \ (P i ∪ Q i)).card ≤ c) :
    prob (fun σ => Image σ (P i) (Q i) x y ∧ Covered s P Q σ) ≤
      prob (fun σ => Image σ (P i) (Q i) x y) * c := by
  classical
  let U := P i ∪ Q i
  let T := s.filter (fun j => Fits (P i) (Q i) x y (P j) (Q j))
  have sub : T ⊆ s := filter_subset _ _
  have fit (j : ι) (hj : j ∈ T) := (mem_filter.mp hj).2
  have ext := fits_crossing (hd i hi) hx hy (hc.mono sub) fit
  have budget := bollobas (fun j hj => (hd j (sub hj)).mono sdiff_subset sdiff_subset) ext
  let E (σ : Ranking α) := Image σ (P i) (Q i) x y
  calc
    _ ≤ ∑ j ∈ T, prob (fun σ => E σ ∧ Sep σ (P j) (Q j)) := by
      apply prob_le_sum
      rintro σ ⟨img,j,hj,sep⟩
      have ne : i ≠ j := by
        intro eq
        subst j
        exact lt_asymm img.mid (sep x hx y hy)
      have good := (Gap.mk (hd i hi) hx hy img).fits_sep (hd j hj)
        (hc j hj i hi ne.symm) (hc i hi j hj ne) sep
      exact ⟨j,mem_filter.mpr ⟨hj,good⟩,img,sep⟩
    _ ≤ ∑ j ∈ T, prob E * c * cost (P j \ U).card (Q j \ U).card := by
      apply sum_le_sum
      intro j hj
      have f := fit j hj
      exact (prob_image_sep_le (hd i hi) hx hy (hd j (sub hj)) f.pinL f.pinR).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cap j (sub hj) f) (prob_nonneg E)) (cost_pos _ _).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (prob_nonneg E) cn) budget

theorem image_inverted_split {L R : Finset α} (d : Disjoint L R)
    (E : Ranking α → Prop) :
    prob (fun σ => Inverted σ L R ∧ E σ) =
      ∑ x ∈ L, ∑ y ∈ R, prob (fun σ => Image σ L R x y ∧ E σ) := by
  let F (x : α) (σ : Ranking α) := ∃ y ∈ R, Image σ L R x y ∧ E σ
  have left : prob (fun σ => Inverted σ L R ∧ E σ) = ∑ x ∈ L, prob (F x) := by
    apply prob_partition
    · intro σ
      constructor
      · rintro ⟨⟨x,hx,y,hy,h⟩,u⟩
        exact ⟨x,hx,y,hy,h,u⟩
      · rintro ⟨x,hx,y,hy,h,u⟩
        exact ⟨⟨x,hx,y,hy,h⟩,u⟩
    · rintro σ x hx u hu ⟨y,hy,h,_⟩ ⟨v,hv,h',_⟩
      exact (h.pins h' hx hy hu hv d).1
  rw [left]
  apply sum_congr rfl
  intro x hx
  exact prob_partition R (fun y σ => Image σ L R x y ∧ E σ) (fun _ => Iff.rfl)
    (fun _ _ hy _ hv h h' => (h.1.pins h'.1 hx hy hx hv d).2)


theorem one_image_charge {i : ι} (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (hc : Crossing s P Q) (hi : i ∈ s)
    (exception : α → α → Prop) {c : ℚ} (cn : 0 ≤ c)
    (a : interleave (P i).card (Q i).card 1 0 ≤ c)
    (b : interleave (P i).card (Q i).card 0 1 ≤ c)
    (ex : ∀ x ∈ P i, ∀ y ∈ Q i, ∀ j ∈ s, Fits (P i) (Q i) x y (P j) (Q j) →
      (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0 → exception x y) :
    (((P i).card : ℚ)*(Q i).card - ∑ x ∈ P i, ∑ y ∈ Q i, ind (exception x y)) *
        ((cost (P i).card (Q i).card / ((P i).card * ((Q i).card:ℚ))) * (1-c)) ≤
      prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
  have count : ((P i).card : ℚ)*(Q i).card - ∑ x ∈ P i, ∑ y ∈ Q i, ind (exception x y) =
      ∑ x ∈ P i, ∑ y ∈ Q i, (1 - ind (exception x y)) := by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [image_inverted_split (hd i hi) (fun σ => ¬ Covered s P Q σ),count,sum_mul]
  apply sum_le_sum
  intro x hx
  rw [sum_mul]
  apply sum_le_sum
  intro y hy
  by_cases bad : exception x y
  · rw [ind_true bad,sub_self,zero_mul]
    exact prob_nonneg _
  · rw [ind_false bad,sub_zero,one_mul,← prob_image (hd i hi) hx hy]
    have cap := image_covered hd hc hi hx hy cn (by
      intro j hj f
      apply interleave_bound cn a b
      exact Nat.one_le_iff_ne_zero.mpr (fun zero => bad (ex _ hx _ hy _ hj f zero)))
    have eq := prob_split (fun σ => Image σ (P i) (Q i) x y) (Covered s P Q)
    linarith

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Swaps.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] {L R : Finset α} {x y : α}

theorem block_undo (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    block (block L x y) y x = L := by
  have hn := disjoint_right.mp hd hy
  rw [block,block,erase_insert (by simp [hn]),insert_erase hx]

theorem block_endpoint (hd : Disjoint L R) {v : α} (hy : y ∈ R)
    (h : y ∈ block L x v) : y = v := by
  rcases mem_block_iff.mp h with e | ⟨_,h'⟩
  · exact e
  · exact False.elim (disjoint_left.mp hd h' hy)

def ExactSwap (L R U V : Finset α) (x y : α) : Prop :=
  U = block L x y ∧ V = block R y x

theorem ExactSwap.symm {U V : Finset α} (h : ExactSwap L R U V x y)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    ExactSwap U V L R y x := by
  rw [h.1,h.2]
  exact ⟨(block_undo hd hx hy).symm,(block_undo hd.symm hy hx).symm⟩

theorem ExactSwap.unique {U V : Finset α} {u v : α} (h : ExactSwap L R U V x y)
    (g : ExactSwap L R U V u v) (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    x = u ∧ y = v := by
  have h1 : x ∈ block R v u := by rw [← g.2,h.2]; exact mem_block _ _ _
  have h2 : y ∈ block L u v := by rw [← g.1,h.1]; exact mem_block _ _ _
  exact ⟨block_endpoint hd.symm hx h1,block_endpoint hd hy h2⟩

omit [DecidableEq α] in
theorem sum_pairs (P Q : Finset α) (f : α → α → Prop)
    [DecidablePred (fun a : α × α => f a.1 a.2)] :
    (∑ x ∈ P, ∑ y ∈ Q, ind (f x y)) =
      (((P ×ˢ Q).filter (fun a => f a.1 a.2) : Finset (α × α)).card : ℚ) := by
  classical
  rw [← sum_ind_eq,sum_product]

theorem swap_uniqueness_count (hd : Disjoint L R) (U V : Finset α) :
    ∑ x ∈ L, ∑ y ∈ R, ind (ExactSwap L R U V x y) ≤
      ind (∃ x ∈ L, ∃ y ∈ R, ExactSwap L R U V x y) := by
  classical
  by_cases e : ∃ x ∈ L, ∃ y ∈ R, ExactSwap L R U V x y
  · rw [ind_true e, sum_pairs]
    norm_cast
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hab,h⟩ := mem_filter.mp ha
    have pair := ExactSwap.unique h (mem_filter.mp hb).2 hd (mem_product.mp hab).1
      (mem_product.mp hab).2
    exact Prod.ext pair.1 pair.2
  · rw [ind_false e]
    apply le_of_eq
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
      ind_false (fun h => e ⟨x,hx,y,hy,h⟩)

section Cyclic
variable {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.reverse_swaps (h : Fixed A s P Q z) (board : Board A)
    (L R : Finset (ZMod N)) :
    ∑ i ∈ s, ind (∃ x ∈ P i, ∃ y ∈ Q i, ExactSwap (P i) (Q i) L R x y) ≤ 2 := by
  classical
  let T := s.filter (fun i => ∃ x ∈ P i, ∃ y ∈ Q i, ExactSwap (P i) (Q i) L R x y)
  rw [sum_ind_eq]
  norm_cast
  change T.card ≤ 2
  have good (i : ι) (hi : i ∈ T) :
      ∃ x y, x ∈ P i ∧ y ∈ Q i ∧ ExactSwap (P i) (Q i) L R x y := by
    obtain ⟨x,hx,y,hy,eq⟩ := (mem_filter.mp hi).2
    exact ⟨x,y,hx,hy,eq⟩
  choose! X Y good using good
  have sub : T ⊆ s := filter_subset _ _
  apply board.two_differences (X:=X) (Y:=Y) (z:=z-disp L R)
  · exact fun _ hi => h.pos _ (sub hi) (good _ hi).1
  · exact fun _ hi => h.neg _ (sub hi) (good _ hi).2.1
  · intro i hi eq
    exact disjoint_left.mp (h.disj _ (sub hi)) (good _ hi).1 (eq.symm ▸ (good _ hi).2.1)
  · intro i hi j hj a b
    obtain ⟨x,y,e⟩ := good i hi
    obtain ⟨u,v,f⟩ := good j hj
    have ei := e.symm (h.disj i (sub hi)) x y
    have ej := f.symm (h.disj j (sub hj)) u v
    exact h.inj i (sub hi) j (sub hj)
      (by rw [ei.1,ej.1,a,b]) (by rw [ei.2,ej.2,a,b])
  · intro i hi
    obtain ⟨x,y,e⟩ := good i hi
    rw [e.1,e.2,disp_block (h.disj _ (sub hi)) x y,h.shift _ (sub hi)]
    abel

theorem Fixed.exceptions (h : Fixed A s P Q z) (board : Board A)
    (t : Finset ι) :
    ∑ i ∈ s, ∑ x ∈ P i, ∑ y ∈ Q i,
      ind (∃ j ∈ t, ExactSwap (P i) (Q i) (P j) (Q j) x y) ≤ (t.card : ℚ) * 2 := by
  classical
  let F (i j : ι) (x y : ZMod N) := ExactSwap (P i) (Q i) (P j) (Q j) x y
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, ind (∃ x ∈ P i, ∃ y ∈ Q i, F i j x y) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ x ∈ P i, ∑ y ∈ Q i, ∑ j ∈ t, ind (F i j x y) := by
          apply sum_le_sum
          intro x hx
          apply sum_le_sum
          intro y hy
          by_cases e : ∃ j ∈ t, F i j x y
          · obtain ⟨j,hj,hf⟩ := e
            exact (ind_mono (fun _ => hf)).trans (single_le_sum (f:=fun a => ind (F i a x y))
              (fun _ _ => ind_nonneg _) hj)
          · exact (ind_false e).le.trans (sum_nonneg (fun _ _ => ind_nonneg _))
        _ = ∑ j ∈ t, ∑ x ∈ P i, ∑ y ∈ Q i, ind (F i j x y) := by
          simp_rw [sum_comm (s:=Q i) (t:=t)]
          rw [sum_comm]
        _ ≤ _ := sum_le_sum fun j _ => swap_uniqueness_count (h.disj _ hi) (P j) (Q j)
    _ ≤ _ := by
      rw [sum_comm]
      have c := sum_le_sum (s:=t) (fun j _ => h.reverse_swaps board (P j) (Q j))
      rw [sum_const,nsmul_eq_mul] at c
      exact c

end Cyclic
end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Small.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

def small22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card = 2 ∧ (Q i).card = 2)

theorem basic22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α)
    (large : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
    5/16 * (1 - slack s P Q) + ((small22 s P Q).card : ℚ) / 96 := by
  unfold slack small22
  rw [sub_sub_cancel, ← sum_ind_eq,mul_sum,sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases e : (P i).card = 2 ∧ (Q i).card = 2
  · rw [ind_true e, e.1, e.2]
    norm_num [mass,cost,Nat.choose]
  · rw [ind_false e,zero_div,add_zero,← ratio_mul_cost]
    exact mul_le_mul_of_nonneg_right (ratio_four_except (large i hi) e) (cost_pos _ _).le



theorem mass_s4 (h : Rows A s P Q) (board : Board A)
    (hc : Crossing s P Q) (large : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card)
    (hm : Fixed A t P Q z) (ht : t ⊆ small22 s P Q) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
      5/16 + (((small22 s P Q).card:ℚ) - t.card)/64 := by
  classical
  let V := small22 s P Q \ t
  have sub (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).1
  have pos (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).2.1
  have neg (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).2.2
  have upper := uncovered_bound (t:=t) (k:=2) h.disj hc (by
    intro σ u hu active
    exact (hm.mono hu).image_bound22 board (fun i hi => pos i (hu hi))
      (fun i hi => neg i (hu hi)) σ active)
  let bad (i : ι) (x y : ZMod N) := ∃ j ∈ V, ExactSwap (P i) (Q i) (P j) (Q j) x y
  let B (i : ι) := ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y)
  have lower (i : ι) (hi : i ∈ t) :
      (4 - B i) * (1/60) ≤
        prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
    have exc (x : ZMod N) (hx : x ∈ P i) (y : ZMod N) (hy : y ∈ Q i)
        (j : ι) (hj : j ∈ s) (f : Fits (P i) (Q i) x y (P j) (Q j))
        (empty : (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0) : bad i x y := by
      have u := card_le_card (f.internal empty).1
      have v := card_le_card (f.internal empty).2
      have d := hm.disj i hi
      rw [block_card d hx hy,pos i hi] at u
      rw [block_card d.symm hy hx,neg i hi] at v
      have sum := large j hj
      have a : (P j).card = 2 := by omega
      have b : (Q j).card = 2 := by omega
      have pair := f.exact_of_size d hx hy empty (by rw [pos i hi,a]) (by rw [neg i hi,b])
      refine ⟨j,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,a,b⟩,?_⟩,pair⟩
      intro hj'
      apply board.no_exact_swap (hm.pos i hi) (hm.neg i hi) d hx hy
      rw [← pair.1,← pair.2,hm.shift i hi,hm.shift j hj']
    have ch := one_image_charge h.disj hc (sub i hi) (bad i) (c:=3/5) (by norm_num)
      (by rw [pos i hi, neg i hi]; norm_num [interleave,Nat.choose])
      (by rw [pos i hi, neg i hi]; norm_num [interleave,Nat.choose]) exc
    rw [pos i hi, neg i hi] at ch
    unfold B
    norm_num [cost,Nat.choose] at ch
    exact ch
  have low := sum_le_sum lower
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at low
  have high : ∑ i ∈ t, B i ≤ (V.card : ℚ)*2 := hm.exceptions board V
  have vs : (V.card : ℚ) = (small22 s P Q).card - (t.card:ℚ) := by
    unfold V
    rw [card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]
  rw [vs] at high
  have mid := low.trans upper
  push_cast at mid
  linarith [basic22 s P Q large]

theorem Fixed.balanced_medium (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 5/16 := by
  have ht : small22 s P Q ⊆ s := filter_subset _ _
  have bound := mass_s4 h.toRows board (h.crossing_of_balanced board.valid bal) (fun i hi => by
    have := big i hi
    have := bal i hi
    omega) (h.mono ht) (Subset.refl _)
  simpa using bound

theorem sum_mass_strip {α : Type*} [DecidableEq α] {U V : ι → Finset α} {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ U i) (hy : ∀ i ∈ s, Y ⊆ V i) :
    ∑ i ∈ s, mass (U i).card (V i).card =
      mass X.card Y.card * ∑ i ∈ s, mass (U i \ X).card (V i \ Y).card := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mass_remove, card_sdiff_of_subset (hx i hi), card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]

theorem Fixed.balanced_strict (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (hz : z ≠ 0) :
    ∑ i ∈ s, mass (P i).card (Q i).card < 1/3 := by
  classical
  induction s using Finset.strongInductionOn generalizing P Q z with
  | _ s ih =>
    by_cases big : ∀ i ∈ s, 2 ≤ (P i).card
    · exact lt_of_le_of_lt (h.balanced_medium board bal big) (by norm_num)
    push Not at big
    obtain ⟨i,hi,lt⟩ := big
    have one : (P i).card = 1 := by
      by_contra no
      have zero : (P i).card = 0 := by omega
      have qzero := (bal i hi).symm.trans zero
      apply hz
      rw [← h.shift i hi,card_eq_zero.mp zero,card_eq_zero.mp qzero]
      simp [disp]
    have two := (bal i hi).symm.trans one
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    obtain ⟨y,hy⟩ := card_eq_one.mp two
    have neq : x ≠ y := by simpa [hx,hy] using h.disj i hi
    have pos := h.pos i hi (show x ∈ P i by simp [hx])
    have neg := h.neg i hi (show y ∈ Q i by simp [hy])
    have newz : z - disp {y} {x} ≠ 0 := by
      intro e
      rw [← h.shift i hi,hx,hy] at e
      simp only [disp] at e
      have d : x - y = y - x := by simpa using sub_eq_zero.mp e
      exact neq (board.double _ pos _ neg (sub_eq_sub_iff_add_eq_add.mp d))
    have cross := h.crossing_of_balanced board.valid bal
    have sub := erase_subset i s
    have lp (j : ι) (hj : j ∈ s.erase i) : ({y} : Finset _) ⊆ P j := by
      obtain ⟨a,ha,hy'⟩ := cross j (sub hj) i hi (mem_erase.mp hj).1
      have : a = y := by simpa [hy] using hy'
      exact singleton_subset_iff.mpr (this ▸ ha)
    have lq (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ Q j := by
      obtain ⟨a,hx',ha⟩ := cross i hi j (sub hj) (mem_erase.mp hj).1.symm
      have : a = x := by simpa [hx] using hx'
      exact singleton_subset_iff.mpr (this ▸ ha)
    have res := ih _ (erase_ssubset hi) ((h.mono sub).strip lp lq) (by
      intro j hj
      rw [card_sdiff_of_subset (lp j hj),card_sdiff_of_subset (lq j hj),
        bal j (sub hj),card_singleton,card_singleton]) newz
    rw [← add_sum_erase s _ hi,one,two,sum_mass_strip lp lq,card_singleton,card_singleton]
    rw [show mass 1 1 = 1/4 by norm_num [mass]]
    linarith

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Imbalance.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

private theorem adjacent_binom (q : ℕ) :
    (2*q+4).choose (q+1) ≤ 4 * (2*q+2).choose q := by
  have a := Nat.add_one_mul_choose_eq (2*q+3) q
  have b := Nat.choose_mul_succ_eq (2*q+2) q
  rw [show 2*q+2+1-q = q+3 by omega] at b
  have pos : 0 < (q+1)*(q+3) := by positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (2*q+4) * ((2*q+2).choose q * (2*q+3)) := by
      rw [← mul_assoc, ← a, mul_assoc (2*q+4), ← b]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right ((2*q+2).choose q)
        (show (2*q+4)*(2*q+3) ≤ 4*((q+1)*(q+3)) by nlinarith)
      convert h using 1 <;> ring

private theorem ratio_boundary (q : ℕ) :
    4 * (2*q+2).choose q ≤ 2^(2*q+2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 2*(q+1)+2 = 2*q+2+2 by omega, pow_add]
    calc
      _ ≤ 4 * (4 * (2*q+2).choose q) := Nat.mul_le_mul_left _ (adjacent_binom q)
      _ ≤ _ := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left 4 ih

theorem ratio_imbalance {p q : ℕ} (h : q+2 ≤ p) : ratio p q ≤ 1/4 := by
  have bound : 4 * (p+q).choose q ≤ 2^(p+q) := by
    induction p, h using Nat.le_induction with
    | base =>
      rw [show q+2+q = 2*q+2 by omega]
      exact ratio_boundary q
    | succ p hp ih =>
      rw [show p.succ+q = p+q+1 by omega, pow_succ]
      have a := Nat.choose_mul_succ_eq (p+q) q
      rw [show p+q+1-q = p+1 by omega] at a
      have step : (p+q+1).choose q ≤ (p+q).choose q * 2 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
        rw [← a, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact (Nat.mul_le_mul_left 4 step).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right 2 ih)
  unfold ratio
  rw [Nat.choose_symm_add]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ) < 4)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast bound

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalCuts.Orientation.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma proper_mass_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    properMass A b a = properMass A a b := by
  refine sum_bij' (fun t _ => t.swap) (fun t _ => t.swap)
    (fun _ h => mem_proper.mpr (mem_proper.mp h).symm)
    (fun _ h => mem_proper.mpr (mem_proper.mp h).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i _
  simp [mass,add_comm]

lemma proper_rank_pos (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (h : ProperRow A b a P Q) : 0 < P.card := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  by_contra! h'
  have he := h.eq
  rw [card_eq_zero.mp (by omega : P.card = 0),
    card_eq_zero.mp (by have := h.balanced; omega : Q.card = 0)] at he
  exact hne (board.double a ha b hb (by simpa using he.symm))

lemma unmatched_rank (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (no : ¬ matched A b a) (h : ProperRow A b a P Q) : 2 ≤ P.card := by
  have hp := proper_rank_pos board hb ha h
  by_contra! lo
  obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : P.card = 1)
  obtain ⟨y,hy⟩ := card_eq_one.mp (by have := h.balanced; omega : Q.card = 1)
  exact no ⟨x,y,hx ▸ hy ▸ h⟩

lemma proper_mass_third [NeZero M] (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    properMass A b a < 1/3 := by
  apply (proper_fixed A b a).balanced_strict board (fun _ hi => (mem_proper.mp hi).balanced)
  exact sub_ne_zero.mpr fun h => (mem_erase.mp ha).1
    (board.double a (mem_erase.mp ha).2 b hb h)

lemma helper_matched (hv : Research.Modulus.Valid A) (m : matched A b a)
    (hh : (helpers A b a).Nonempty) :
    properMass A b a = 1/4 ∧ (helpers A b a).card = 1 := by
  obtain ⟨x,y,h⟩ := m
  have hi : (({x},{y}) : Finset (ZMod M) × _) ∈ proper A b a := mem_proper.mpr h
  obtain ⟨u,hu⟩ := hh
  have he : helpers A b a = {y} := by
    refine Subset.antisymm (helper_forced hv h) (singleton_subset_iff.mpr ?_)
    exact (mem_singleton.mp (helper_forced hv h hu)) ▸ hu
  have ei : proper A b a = {({x},{y})} := by
    refine Subset.antisymm (fun j hj => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hi)
    by_contra ne
    obtain ⟨v,hv',hy⟩ := proper_cross hv _ _ j hj _ hi ne
    have mem : v ∈ helpers A b a := by rw [he]; exact hy
    exact disjoint_left.mp (mem_proper.mp hj).disj hv'
      (helper_forced hv (mem_proper.mp hj) mem)
  rw [properMass,ei,he]
  norm_num [mass]

lemma strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (cross : Crossing s P Q)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    Crossing s P (fun i => Q i \ H) := by
  intro i hi j hj ne
  obtain ⟨x,hx,hx'⟩ := cross i hi j hj ne
  exact ⟨x,hx,mem_sdiff.mpr ⟨hx',fun h => disjoint_left.mp (hd i hi) hx (fixed i hi h)⟩⟩

lemma mass_strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    ∑ i ∈ s, mass (P i).card (Q i).card =
      1 / 2^H.card * ∑ i ∈ s, mass (P i).card ((Q i)\H).card := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simpa only [add_zero, card_sdiff_add_card_eq_card (fixed i hi), mass, zero_add]
    using mass_remove (P i).card ((Q i)\H).card 0 H.card

def strippedPrice (k : ℕ) : ℚ := if k = 1 then 3/8 else 1/4

lemma helper_unmatched [NeZero M] (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (no : ¬ matched A b a) (hh : (helpers A b a).Nonempty) :
    properMass A b a ≤ 1 / 2^(helpers A b a).card * strippedPrice (helpers A b a).card := by
  let H := helpers A b a
  let s := proper A b a
  have hd : ∀ i ∈ s, Disjoint i.1 i.2 := fun _ h => (mem_proper.mp h).disj
  have fixed : ∀ i ∈ s, H ⊆ i.2 := fun _ h => helper_forced board.valid (mem_proper.mp h)
  rw [properMass, mass_strip_negative (P:=Prod.fst) (Q:=Prod.snd) H fixed]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := strip_negative hd (proper_cross board.valid b a) H fixed
  refine mass_bound (fun i hi => (hd i hi).mono_right sdiff_subset) hc ?_ ?_
  · unfold strippedPrice
    split_ifs <;> norm_num
  · intro i hi
    have hr := mem_proper.mp hi
    have hl := unmatched_rank board hb ha no hr
    have he := hr.balanced
    have hd' := card_sdiff_add_card_eq_card (fixed i hi)
    have hpos : 0 < H.card := card_pos.mpr hh
    change ratio i.1.card (i.2\H).card ≤ strippedPrice H.card
    unfold strippedPrice
    split_ifs with h
    · exact ratio_three (by omega)
    · exact ratio_imbalance (by omega)

end
end FormalCuts
end

-- Adapted from FormalCuts.Average.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def rowBound : ℚ := 67 / 256
def slope : ℚ := 1/3 - rowBound


def UnassistedBound (A : Finset (ZMod M)) : Prop :=
  ∀ b ∈ A, ∀ a ∈ A.erase b, ¬ matched A b a → helpCount A b a = 0 →
    properMass A b a ≤ rowBound

def FewHelpers (A : Finset (ZMod M)) : Prop :=
  ∀ b ∈ A, ∀ a ∈ A.erase b, (helpers A b a).card ≤ 7

lemma few_both (hv : Research.Modulus.Valid A) (few : FewHelpers A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) : helpCount A b a ≤ 7 := by
  obtain ⟨hne,ha'⟩ := mem_erase.mp ha
  have g := few b hb a ha
  have h := few a ha' b (mem_erase.mpr ⟨hne.symm,hb⟩)
  unfold helpCount
  by_cases u : (helpers A b a).Nonempty
  · by_cases v : (helpers A a b).Nonempty
    · obtain ⟨x,hx⟩ := u
      obtain ⟨y,hy⟩ := v
      have ex : helpers A b a ⊆ {y} := fun _ hz => mem_singleton.mpr (shared_helper hv hz hy)
      have ey : helpers A a b ⊆ {x} := fun _ hz => mem_singleton.mpr (shared_helper hv hx hz).symm
      have e := Nat.add_le_add (card_le_card ex) (card_le_card ey)
      simp only [card_singleton] at e
      omega
    · simpa [not_nonempty_iff_eq_empty.mp v] using g
  · simpa [not_nonempty_iff_eq_empty.mp u] using h

lemma stripped_bound (k : ℕ) (hk : k ≤ 7) (hpos : 0 < k) :
    1 / 2^k * strippedPrice k ≤ rowBound - slope * k / 2 := by
  interval_cases k <;> norm_num [rowBound,slope,strippedPrice]

lemma helper_active [NeZero M] (board : Board A) (few : FewHelpers A) (hb : b ∈ A)
    (ha : a ∈ A.erase b) (hh : (helpers A b a).Nonempty)
    (flip : helpers A a b = ∅) :
    properMass A b a ≤ rowBound + slope * (matchWeight A b a - helpCount A b a / 2) := by
  have limit := few b hb a ha
  rw [helpCount,flip,card_empty,add_zero,matchWeight]
  split_ifs with h
  · obtain ⟨price,k⟩ := helper_matched board.valid h hh
    rw [price,k]; norm_num [slope,rowBound]
  · have g := (helper_unmatched board hb ha h hh).trans (stripped_bound _ limit (card_pos.mpr hh))
    linarith

lemma pair_bound [NeZero M] (board : Board A) (few : FewHelpers A) (sharp : UnassistedBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) :
    properMass A b a ≤ rowBound + slope * (matchWeight A b a - helpCount A b a / 2) := by
  by_cases occ : (proper A b a).Nonempty
  · obtain ⟨i,hi⟩ := occ
    have either := proper_one_sided board.valid (mem_proper.mp hi)
    by_cases h : (helpers A b a).Nonempty
    · exact helper_active board few hb ha h (either.resolve_left h.ne_empty)
    have empty := not_nonempty_iff_eq_empty.mp h
    by_cases g : (helpers A a b).Nonempty
    · obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      have swap := helper_active board few ha' (mem_erase.mpr ⟨hne.symm,hb⟩) g empty
      rw [proper_mass_swap, helpCount_swap, matchWeight,matched_flip]
      exact swap
    have he : helpCount A b a = 0 := by simp [helpCount,empty,not_nonempty_iff_eq_empty.mp g]
    rw [matchWeight,he]
    split_ifs with m
    · have hq := proper_mass_third board hb ha
      norm_num [slope]
      linarith
    · simpa using sharp _ hb _ ha m he
  · have limit : (helpCount A b a : ℚ) ≤ 7 := by exact_mod_cast few_both board.valid few hb ha
    rw [properMass,not_nonempty_iff_eq_empty.mp occ,sum_empty,matchWeight]
    unfold slope rowBound
    split_ifs <;> linarith

lemma pair_rhs_sum (board : Board A) :
    overPairs A (fun b a => rowBound + slope * (matchWeight A b a - helpCount A b a / 2))
      = rowBound * ((A.card:ℚ)*(A.card-1)) := by
  have bal := helper_balance board
  have base : (∑ b ∈ A, ∑ _a ∈ A.erase b, rowBound) = rowBound * ((A.card:ℚ)*(A.card-1)) := by
    calc
      _ = ∑ _b ∈ A, ((A.card:ℚ)-1) * rowBound := by
        refine sum_congr rfl fun b hb => ?_
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem hb,Nat.cast_sub (card_pos.mpr ⟨b,hb⟩),
          Nat.cast_one]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  unfold overPairs at *
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_div,base,bal]
  ring

theorem average_upper [NeZero M] (board : Board A) (few : FewHelpers A) (sharp : UnassistedBound A) :
    overPairs A (properMass A) ≤ rowBound * ((A.card:ℚ)*(A.card-1)) := by
  rw [← pair_rhs_sum board]
  exact sum_le_sum fun _ hb => sum_le_sum fun _ ha => pair_bound board few sharp hb ha

theorem large_alternative [NeZero M] (board : Board A) (sharp : UnassistedBound A)
    (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    ∃ b ∈ A, ∃ a ∈ A.erase b, 8 ≤ (helpers A b a).card := by
  by_contra! h
  have few : FewHelpers A := fun _ hb _ ha => Nat.lt_succ_iff.mp (h _ hb _ ha)
  exact (many_exchanges board.valid hn hM).not_ge (average_upper board few sharp)

end
end FormalCuts
end

-- Adapted from FormalExchange.Data.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def step (c b : ZMod M) : ZMod M := b+b-c

def domain (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  A.filter fun b => step c b ∈ A

end
end FormalExchange
end

-- Adapted from FormalExchange.Full.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Inventory (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

end
end FormalExchange
end

-- Adapted from FormalExchange.Arrows.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def center (b a : ZMod M) := b+b-a

@[simp] lemma step_center (b a : ZMod M) : step (center b a) b = a := by
  unfold step center; abel

@[simp] lemma center_step (c b : ZMod M) : center b (step c b) = c := by
  unfold center step; abel

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)

lemma domain_input (hb : b ∈ A) (ha : a ∈ A) : b ∈ domain A (center b a) :=
  mem_domain.mpr ⟨hb,by rwa [step_center]⟩

lemma center_out (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    center b a ∉ A := by
  intro hc
  have eq : b - a = center b a - b := by unfold center; abel
  have neq : center b a ≠ b := by
    intro same
    rw [same,sub_self] at eq
    exact hne (sub_eq_zero.mp eq).symm
  exact hne (board.difference hb ha hc hb hne.symm neq eq).2

def others (A : Finset (ZMod M)) (b a : ZMod M) :=
  ((domain A (center b a)).erase b).erase a

def otherInputs (A : Finset (ZMod M)) (b a : ZMod M) :=
  (others A b a).filter (fun x => step (center b a) x ≠ b)

lemma mem_others : c ∈ others A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A := by
  rw [others, mem_erase,mem_erase,mem_domain]

lemma mem_otherInputs : c ∈ otherInputs A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A ∧ step (center b a) c ≠ b := by
  simp only [otherInputs,mem_filter,mem_others,and_assoc]

lemma properRow_single (hu : u ∈ A) (ha : a ∈ A)
    (ub : u ≠ b) (uc : u ≠ c) (ab : a ≠ b) (ac : a ≠ c) (ua : u ≠ a)
    (eq : b+b+u = c+c+a) : ProperRow A b c {u} {a} := by
  refine ⟨⟨singleton_subset_iff.mpr hu,by simp [ub.symm],by simp [uc.symm]⟩,
    ⟨singleton_subset_iff.mpr ha,by simp [ab.symm],by simp [ac.symm]⟩,
    by simp [ua], dblStamp_iff.mpr ⟨by simp,by simpa using eq⟩⟩

lemma helper_image (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    helpers A b a = (otherInputs A b a).image (step (center b a)) := by
  obtain ⟨ab,ha⟩ := mem_erase.mp ha
  ext u
  constructor
  · intro hu
    obtain ⟨c,hc,h⟩ := helper_iff.mp hu
    obtain ⟨hua,_,ub,_,_,ac,_⟩ := single_data h
    obtain ⟨cb,hc⟩ := mem_erase.mp hc
    have e : step (center b a) c = u := by
      unfold step center
      linear_combination - single_eq h
    exact mem_image.mpr ⟨c,mem_otherInputs.mpr
      ⟨ac.symm,cb,hc,by rwa [e],by rwa [e]⟩,e⟩
  · intro hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨ca,cb,hc,hu,ub⟩ := mem_otherInputs.mp hc
    have uc : step (center b a) c ≠ c := by
      intro h
      have e : c = center b a := by unfold step at h; linear_combination h
      exact center_out board hb ha ab (e ▸ hc)
    have ua : step (center b a) c ≠ a := fun e =>
      cb (step_inj board hc hb (e.trans (step_center b a).symm))
    exact helper_iff.mpr ⟨c,mem_erase.mpr ⟨cb,hc⟩,
      properRow_single hu ha ub uc ab ca.symm ua (by unfold step center; abel)⟩

theorem helper_card (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card = (otherInputs A b a).card := by
  rw [helper_image board hb ha]
  apply card_image_of_injOn
  intro c hc d hd e
  exact step_inj board (mem_otherInputs.mp hc).2.2.1 (mem_otherInputs.mp hd).2.2.1 e

lemma helper_size (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card + 1 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have sub : otherInputs A b a ⊆ (domain A (center b a)).erase b :=
    (filter_subset ..).trans (erase_subset ..)
  exact (Nat.add_le_add_right (card_le_card sub) 1).trans_eq
    (card_erase_add_one (domain_input hb (mem_erase.mp ha).2))

theorem nine_arrows [NeZero M] (board : Board A) (sharp : UnassistedBound A)
    (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    ∃ c : ZMod M, 9 ≤ (domain A c).card := by
  obtain ⟨b,hb,a,ha,hk⟩ := large_alternative board sharp hn hM
  exact ⟨center b a, (Nat.add_le_add_right hk 1).trans (helper_size board hb ha)⟩

end
end FormalExchange
end

-- Adapted from FormalExchange.Classes.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

end
end FormalExchange
end

-- Adapted from FormalLayers.ExchangeProfile.lean
section
namespace FormalLayers
open Finset
noncomputable section

end
end FormalLayers
end

-- Adapted from FormalExchange.Ranks.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

end
end FormalExchange
end

-- Adapted from FormalExchange.Weights.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {m j : ℤ}

end
end FormalExchange
end

-- Adapted from FormalExchange.Separation.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {m j : ℤ}

end
end FormalExchange
end

-- Adapted from FormalExchange.Totals.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {m j : ℤ}

end
end FormalExchange
end

-- Adapted from FormalRows.Gain.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalExchange.RowMass.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {s : Finset (Inventory M)}

end
end FormalExchange
end

-- Adapted from FormalExchange.Common.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {s : Finset (Inventory M)}
variable {j : ℤ}

end
end FormalExchange
end

-- Adapted from FormalExchange.Limits.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {j m : ℤ}

end
end FormalExchange
end

-- Adapted from FormalExchange.Balanced.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Side (M : ℕ) := Inventory M → Finset (ZMod M)

def atRank (s : Finset (Inventory M)) (P : Side M) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)


structure Sharp (A : Finset (ZMod M)) : Prop where
  twos : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) → (atRank s P 2).card ≤ 3
  bound : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) →
    (∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3/512 →
    (∑ i ∈ s, mass (P i).card (Q i).card) ≤
      67/256 + e - e * (atRank s P 2).card

lemma unassisted (board : Board A) (sharp : Sharp A) : UnassistedBound A := by
  intro b hb a ha no _
  have g := sharp.bound (proper_fixed A b a) (fun _ hi => (mem_proper.mp hi).balanced)
    (fun _ hi => unmatched_rank board hb ha no (mem_proper.mp hi)) 0 (.inl rfl)
  simpa [properMass,rowBound] using g

variable {s : Finset (Inventory M)} {U V : Side M} {z : ZMod M}

end
end FormalExchange
end
open Finset
noncomputable section
open scoped Classical

def arrows {N : ℕ} (A : Finset (ZMod N)) (c : ZMod N) : Finset (ZMod N) :=
  A.filter fun b => b + b - c ∈ A

def paths {N : ℕ} (A : Finset (ZMod N)) (c : ZMod N) : Finset (ZMod N) :=
  A.filter fun b =>
    b + b - c ∈ A ∧ (b + b - c) + (b + b - c) - c ∈ A

def NoChain {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
    (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False

def CenterBounds {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  (∀ c, (arrows A c).card ≤ 6) ∧
    (∀ c, (arrows A c).card = 6 → (paths A c).card ≤ 2)

def OtherCenter {N : ℕ} (A : Finset (ZMod N)) (d : ZMod N) : Prop :=
  let t := (arrows A d).card
  (t = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
    (t = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨ (t = 4 ∧ A.card = 10)

def CenterPair {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∃ c d : ZMod N, c ≠ d ∧ (arrows A c).card = 6 ∧ OtherCenter A d

/-- Balanced disjoint pairs with the same displacement obey the rank-two and mass bounds. -/
def SharpRows {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
    (∀ i ∈ s, P i ⊆ A) →
    (∀ i ∈ s, Q i ⊆ A) →
    (∀ i ∈ s, Disjoint (P i) (Q i)) →
    (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
    (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
    (∀ i ∈ s, (P i).card = (Q i).card) →
    let rankTwo := (s.filter fun i => (P i).card = 2).card
    rankTwo ≤ 3 ∧
      ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
        (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤
          67 / 256 + e - e * rankTwo)

end

open Finset Arxiv.«2607.08366»
open Research.Modulus Research.Modulus.SignedRows

private theorem oddBoard {N : ℕ} {A : Finset (ZMod N)}
    (odd : N % 2 = 1) (valid : IsValidMod A) : Board A := by
  constructor
  · intro m hm hs
    exact valid m hm (by simpa only [nsmul_eq_mul] using hs)
  · intro x _ y _ equal
    by_contra ne
    have e : -(x-y) = x-y := by
      rw [neg_eq_iff_add_eq_zero]
      linear_combination equal
    have h := ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr ne)
    omega

open FormalExchange

private theorem sharp_of_rows {N : ℕ} {A : Finset (ZMod N)} (h : SharpRows A) : Sharp A where
  twos fixed bal := (h _ _ _ _ fixed.pos fixed.neg fixed.disj fixed.inj fixed.shift bal).1
  bound fixed bal big e he := (h _ _ _ _ fixed.pos fixed.neg fixed.disj fixed.inj fixed.shift bal).2 big e he
private theorem largeCenter : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H2_R1.H3 := by
  intro N A odd size short valid _ sharp
  letI : NeZero N := ⟨by omega⟩
  have board := oddBoard odd valid
  exact nine_arrows board (unassisted board (sharp_of_rows sharp)) size (by omega)

end OddExchangeDensity

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H2_R1.H3 :=
  OddExchangeDensity.largeCenter
